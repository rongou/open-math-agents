import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2

/-!
# Anchored subset sums, holes from repeated triples, and extremal antipodal lifts

For any valid cyclic set of size n at least six, the modulus is at least
2^(n-1) + n(n-1) - 4. The loss of four disappears if doubling is injective
on the set. This packs the whole cube of subset sums of A without zero,
together with sums of the form 2a+b outside A and their reflections in
the total sum. A repeated triple meeting the cube can only hit the empty
or singleton levels. Two reflected triples cannot coincide because their
six terms would give a repeated representation of the total after padding.
The mixed double/triple and double/double versions also handle small sizes.

The reduction proves the conjectured bound through size six. In the
remaining non-antipodal branch it imposes the full quadratic gap. In the
antipodal branch the smaller cardinality satisfies the conjecture by strong
induction, so the half-modulus is at least the previous minimum. In
particular the antipodal branch is empty at powers of two. In other cases
its interval for the full modulus has width 2^floor(log2 n). An additional
obstruction rejects antipodal lifts whenever exchanging equally many copies
of two sites shifts a full-length rival sum by half the modulus.

The canonical projected set is also excluded throughout the non-power
range at its standard modulus, for every choice of lifts and odd affine
scale. Normalize the duplicated index to a and put s = floor(log2 m)
for the m-element projection. Exchanging 2^d copies at s-d for the same
number at m-d shifts the lifted sum by exactly one half-modulus. Splitting
powers of two supplies the other m+1-2^d sites while avoiding the anchor.
When a is s-1 or m-1 a single midpoint already gives a collision. The
only possible exception has a = s and m+1 a power of two.

The multiset uniqueness and repeated-triple cardinality estimates are
adapted from @jeongminl, PR #104818. The antipodal projection is due to
@connoranderson, PR #18714. The direct size-three check is from @oglesbyn,
the merged H2.R1 reduction. The merged parent provides @LordMike's
translation lemma.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R2
open Finset Arxiv.«2607.08366»
open scoped Pointwise
private lemma sum_card_eq_sum_deg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) := by
  classical
  have h1 : ∀ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, (if g ∈ F z then (1 : ℕ) else 0) := by
    intro z hz
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun hg => ⟨⟨z, hz, hg⟩, hg⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

private lemma sum_offDiag_inter_eq_sum_deg_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) * (#(A.filter fun z => g ∈ F z) - 1) := by
  classical
  have h1 : ∀ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, (if g ∈ F p.1 ∧ g ∈ F p.2 then (1 : ℕ) else 0) := by
    intro p hp
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hg1, hg2⟩ => ⟨⟨p.1, (Finset.mem_offDiag.1 hp).1, hg1⟩, hg1, hg2⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  let B := A.filter fun z => g ∈ F z
  have hcard : #(B.offDiag) = #B * (#B - 1) := by
    have := Finset.offDiag_card (s := B)
    have hmul : #B * #B - #B = #B * (#B - 1) := by
      cases hb : #B with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  rw [← hcard, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_offDiag, B]
  tauto

private lemma bonferroni_k3 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    2 * ∑ z ∈ A, #(F z) ≤ 2 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h2U : 2 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h2U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]; nlinarith

private lemma inter_le_shift {N : ℕ} (A : Finset (ZMod N)) (a a' : ZMod N) :
    #(A.image (fun b => b + 2 * a) ∩ A.image (fun b => b + 2 * a')) ≤
      #(A.filter fun b => b + (2 * a - 2 * a') ∈ A) := by
  classical
  apply Finset.card_le_card_of_injOn (fun g => g - 2 * a)
  · intro g hg
    rw [Finset.mem_coe, Finset.mem_inter] at hg
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hg.1
    obtain ⟨b', hb', hbb⟩ := Finset.mem_image.mp hg.2
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨by simpa using hb, ?_⟩
    have : b + 2 * a - 2 * a + (2 * a - 2 * a') = b' := by linear_combination -hbb
    rw [this]; exact hb'
  · intro x _ y _ h
    simpa using h

private lemma shift_count_zero {N : ℕ} {A : Finset (ZMod N)} {d : ZMod N} (hd : d ≠ 0)
    (h2d : 2 * d = 0) (inj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    #(A.filter fun b => b + d ∈ A) = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b hb hbd
  have := inj (Finset.mem_coe.mpr hb) (Finset.mem_coe.mpr hbd)
    (show 2 * b = 2 * (b + d) by linear_combination -h2d)
  exact hd (by linear_combination -this)

private lemma multiset_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (P : Multiset (ZMod N)) (hP : ∀ x ∈ P, x ∈ A)
    (Q : Finset (ZMod N)) (hQ : Q ⊆ A)
    (hcard : P.card = #Q) (hsum : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  classical
  let m : ZMod N → ℕ := fun x => 1 + P.count x - (if x ∈ Q then 1 else 0)
  have hle : ∀ x, (if x ∈ Q then 1 else 0) ≤ 1 + P.count x := fun x => by split_ifs <;> omega
  have hsum_count : ∑ x ∈ A, P.count x = P.card := by
    rw [← Multiset.toFinset_sum_count_eq P]
    symm
    apply Finset.sum_subset
    · intro x hx
      exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    simp
  have hm_card : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]
      have := hle x
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ind, hsum_count,
      Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hsum_P_mul : ∑ x ∈ A, (P.count x : ZMod N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : ZMod N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_count P).symm
    rw [← h1]
    symm
    apply Finset.sum_subset
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      rw [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))]
      simp
  have hsum_Q_mul : ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x = ∑ x ∈ Q, x := by
    have : ∀ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        if x ∈ Q then x else 0 := fun x _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hQ]
  have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∀ x ∈ A, (m x : ZMod N) * x + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        x + (P.count x : ZMod N) * x := by
      intro x _
      have hx : m x + (if x ∈ Q then 1 else 0) = 1 + P.count x := by
        dsimp only [m]; have := hle x; omega
      have hx' : ((m x : ZMod N) + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N)) =
          1 + (P.count x : ZMod N) := by
        have hcast := congrArg (Nat.cast (R := ZMod N)) hx
        simpa using hcast
      linear_combination x * hx'
    have h2 : ∑ x ∈ A, (m x : ZMod N) * x +
        ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        ∑ x ∈ A, x + ∑ x ∈ A, (P.count x : ZMod N) * x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    rw [hsum_Q_mul, hsum_P_mul, hsum] at h2
    linear_combination h2
  have hm1 := hv m hm_card hm_sum
  ext x
  by_cases hxA : x ∈ A
  · have hmx := hm1 x hxA
    dsimp only [m] at hmx
    by_cases hxQ : x ∈ Q
    · rw [if_pos hxQ] at hmx
      rw [Multiset.count_eq_one_of_mem Q.nodup hxQ]
      omega
    · rw [if_neg hxQ] at hmx
      rw [Multiset.count_eq_zero.2 hxQ]
      omega
  · have h1 : P.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hP x h))
    have h2 : Q.val.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hQ h))
    rw [h1, h2]

private lemma sidon_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hP : ∀ x ∈ ({a, b} : Multiset (ZMod N)), x ∈ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hQ : ({c, d} : Finset (ZMod N)) ⊆ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Multiset (ZMod N)).card = #({c, d} : Finset (ZMod N)) := by
    rw [Finset.card_pair hcd]; simp
  have hsum : ({a, b} : Multiset (ZMod N)).sum = ∑ x ∈ ({c, d} : Finset (ZMod N)), x := by
    rw [Finset.sum_pair hcd]; simp [heq]
  have hmeq := multiset_eq_of_valid hv {a, b} hP {c, d} hQ hcard hsum
  have hmem_a : a ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hmem_b : b ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hca : a = c ∨ a = d := by simpa using hmem_a
  have hcb : b = c ∨ b = d := by simpa using hmem_b
  rcases hca with rfl | rfl
  · left; exact ⟨rfl, by linear_combination heq⟩
  · right; exact ⟨rfl, by linear_combination heq⟩

private lemma uniq_diff {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) {a b c d : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (heq : a - b = c - d)
    (h2 : 2 * (a - b) ≠ 0) : a = c ∧ b = d := by
  have hsum : a + d = c + b := by linear_combination heq
  by_cases hcb : c = b
  · subst hcb
    exfalso
    by_cases had : a = d
    · subst had
      exact h2 (by linear_combination heq)
    · rcases sidon_of_valid hv hc hc ha hd had (by linear_combination -hsum) with
        ⟨h1, _⟩ | ⟨_, h1⟩
      · exact h2 (by rw [← h1, sub_self, mul_zero])
      · exact h2 (by rw [← h1, sub_self, mul_zero])
  · rcases sidon_of_valid hv ha hd hc hb hcb hsum with ⟨h1, h2'⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2'.symm⟩
    · exact absurd (by rw [h1, sub_self, mul_zero]) h2

private lemma shift_count_le_one {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) {d : ZMod N}
    (hd : 2 * d ≠ 0) : #(A.filter fun b => b + d ∈ A) ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro b1 h1 b2 h2
  rw [Finset.mem_filter] at h1 h2
  have := uniq_diff hv h1.2 h1.1 h2.2 h2.1 (by ring) (by rw [add_sub_cancel_left]; exact hd)
  exact this.2

private lemma lemma3_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (inj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    #A * (#A + 1) ≤ 2 * #(A.biUnion fun a => A.image (fun b => b + 2 * a)) := by
  classical
  have hb := bonferroni_k3 A (fun a => A.image (fun b => b + 2 * a))
  have hF : ∀ a ∈ A, #(A.image (fun b => b + 2 * a)) = #A := fun a _ =>
    Finset.card_image_of_injective _ (add_left_injective _)
  rw [Finset.sum_congr rfl hF, Finset.sum_const, smul_eq_mul] at hb
  have hpair : ∀ p ∈ A.offDiag,
      #(A.image (fun b => b + 2 * p.1) ∩ A.image (fun b => b + 2 * p.2)) ≤ 1 := by
    intro p hp
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hp
    refine (inter_le_shift A p.1 p.2).trans ?_
    have hd : 2 * p.1 - 2 * p.2 ≠ 0 := by
      intro h
      exact h12 (inj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2)
        (show 2 * p.1 = 2 * p.2 by linear_combination h))
    by_cases h2d : 2 * (2 * p.1 - 2 * p.2) = 0
    · rw [shift_count_zero hd h2d inj]; omega
    · exact shift_count_le_one hv h2d
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hoff : #A.offDiag + #A = #A * #A := by
    rw [Finset.offDiag_card]; exact Nat.sub_add_cancel (Nat.le_mul_self _)
  have e : #A * (#A + 1) = #A * #A + #A := by ring
  rw [e]
  generalize #A * #A = s at *
  omega

private lemma two_torsion_unique {N : ℕ} (hN : 0 < N) {x y : ZMod N} (hx : 2 * x = 0)
    (hy : 2 * y = 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) : x = y := by
  haveI : NeZero N := ⟨by omega⟩
  have key : ∀ z : ZMod N, 2 * z = 0 → z ≠ 0 → 2 * z.val = N := by
    intro z hz hz0
    have h1 : ((2 * z.val : ℕ) : ZMod N) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      exact hz
    obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hlt := ZMod.val_lt z
    have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz0 ((ZMod.val_eq_zero z).mp h))
    rcases j with _ | _ | j
    · omega
    · omega
    · nlinarith
  apply ZMod.val_injective
  have := key x hx hx0
  have := key y hy hy0
  omega

private lemma erase_partner {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (h : ¬ Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    ∃ c' ∈ A, Set.InjOn (fun x => 2 * x) ((A.erase c' : Finset (ZMod N)) : Set (ZMod N)) := by
  classical
  simp only [Set.InjOn, not_forall, exists_prop, Finset.mem_coe] at h
  obtain ⟨c, hc, c', hc', hcc, hne⟩ := h
  have hcc' : 2 * (c - c') = 0 := by linear_combination hcc
  have hcc0 : c - c' ≠ 0 := sub_ne_zero.mpr hne
  refine ⟨c', hc', ?_⟩
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_erase] at ha hb
  by_contra hab'
  have hab2 : 2 * (a - b) = 0 := by
    have hab'' : 2 * a = 2 * b := hab
    linear_combination hab''
  have heq := two_torsion_unique hN hab2 hcc' (sub_ne_zero.mpr hab') hcc0
  by_cases hbc : b = c
  · subst hbc
    exact ha.1 (by linear_combination heq + hcc')
  · rcases sidon_of_valid hv ha.2 hc' hb.2 hc hbc (by linear_combination heq) with
      ⟨h1, _⟩ | ⟨_, h1⟩
    · exact hab' h1
    · exact hb.1 h1.symm

private lemma shift_count_le_two {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) {d : ZMod N}
    (hd : d ≠ 0) : #(A.filter fun b => b + d ∈ A) ≤ 2 := by
  classical
  rcases (A.filter fun b => b + d ∈ A).eq_empty_or_nonempty with h | ⟨b1, hb1⟩
  · rw [h]; simp
  · have sub : (A.filter fun b => b + d ∈ A) ⊆ {b1, b1 + d} := by
      intro b2 hb2
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      push_neg at hne
      have m1 := Finset.mem_filter.mp hb1
      have m2 := Finset.mem_filter.mp hb2
      rcases sidon_of_valid hv m1.1 m2.2 m1.2 m2.1 (Ne.symm hne.2) (by ring) with
        ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hd (by linear_combination -h1)
      · exact hne.1 h1.symm
    calc #(A.filter fun b => b + d ∈ A) ≤ #({b1, b1 + d} : Finset (ZMod N)) :=
          Finset.card_le_card sub
      _ ≤ 2 := Finset.card_le_two

private lemma lemma3_gen {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A) :
    #A * (#A + 1) ≤ 2 * #(A.biUnion fun a => A.image (fun b => b + 2 * a)) + 4 := by
  classical
  by_cases inj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))
  · have := lemma3_inj hv inj; omega
  obtain ⟨c', hc', inj0⟩ := erase_partner hN hv inj
  set A0 := A.erase c' with hA0def
  have hA0 : #A0 + 1 = #A := Finset.card_erase_add_one hc'
  have hb := bonferroni_k3 A0 (fun a => A.image (fun b => b + 2 * a))
  have hF : ∀ a ∈ A0, #(A.image (fun b => b + 2 * a)) = #A := fun a _ =>
    Finset.card_image_of_injective _ (add_left_injective _)
  rw [Finset.sum_congr rfl hF, Finset.sum_const, smul_eq_mul] at hb
  have hsub : (A0.biUnion fun a => A.image (fun b => b + 2 * a)) ⊆
      (A.biUnion fun a => A.image (fun b => b + 2 * a)) :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.erase_subset _ _)
  have hR := Finset.card_le_card hsub
  have hpair : ∀ p ∈ A0.offDiag,
      #(A.image (fun b => b + 2 * p.1) ∩ A.image (fun b => b + 2 * p.2)) ≤
        1 + (if 2 * (2 * p.1 - 2 * p.2) = 0 then 1 else 0) := by
    intro p hp
    obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hp
    refine (inter_le_shift A p.1 p.2).trans ?_
    have hd : 2 * p.1 - 2 * p.2 ≠ 0 := by
      intro h
      exact h12 (inj0 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2)
        (show 2 * p.1 = 2 * p.2 by linear_combination h))
    by_cases h2d : 2 * (2 * p.1 - 2 * p.2) = 0
    · rw [if_pos h2d]; have := shift_count_le_two hv hd; omega
    · rw [if_neg h2d]; have := shift_count_le_one hv h2d; omega
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter] at hsum
  -- at most two ordered pairs have a difference of order four
  have hS : #(A0.offDiag.filter fun p => 2 * (2 * p.1 - 2 * p.2) = 0) ≤ 2 := by
    set S := A0.offDiag.filter fun p => 2 * (2 * p.1 - 2 * p.2) = 0
    rcases S.eq_empty_or_nonempty with h | ⟨q, hq⟩
    · rw [h]; simp
    · have key : ∀ p ∈ S, 2 * (p.1 - p.2) ≠ 0 ∧ 2 * (2 * (p.1 - p.2)) = 0 := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2, h12⟩ := Finset.mem_offDiag.mp hp1
        refine ⟨fun h => h12 (inj0 (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2)
          (show 2 * p.1 = 2 * p.2 by linear_combination h)), by linear_combination hp2⟩
      have img : S.image (fun p => p.1 - p.2) ⊆ {q.1 - q.2, -(q.1 - q.2)} := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨kp1, kp2⟩ := key p hp
        obtain ⟨kq1, kq2⟩ := key q hq
        have e2 : 2 * (p.1 - p.2) = 2 * (q.1 - q.2) := two_torsion_unique hN kp2 kq2 kp1 kq1
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases hpq : p.1 - p.2 - (q.1 - q.2) = 0
        · left; linear_combination hpq
        · right
          have e3 := two_torsion_unique hN
            (show 2 * (p.1 - p.2 - (q.1 - q.2)) = 0 by linear_combination e2) kq2 hpq kq1
          linear_combination e3 + kq2
      have injS : Set.InjOn (fun p : ZMod N × ZMod N => p.1 - p.2) (S : Set (ZMod N × ZMod N)) := by
        intro p hp p' hp' h
        have hpS := Finset.mem_coe.mp hp
        have hp'S := Finset.mem_coe.mp hp'
        obtain ⟨a1, a2, _⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hpS).1
        obtain ⟨b1, b2, _⟩ := Finset.mem_offDiag.mp (Finset.mem_filter.mp hp'S).1
        have := uniq_diff hv (Finset.mem_of_mem_erase a1) (Finset.mem_of_mem_erase a2)
          (Finset.mem_of_mem_erase b1) (Finset.mem_of_mem_erase b2) h (key p hpS).1
        exact Prod.ext this.1 this.2
      calc #S = #(S.image fun p => p.1 - p.2) := (Finset.card_image_of_injOn injS).symm
        _ ≤ #({q.1 - q.2, -(q.1 - q.2)} : Finset (ZMod N)) := Finset.card_le_card img
        _ ≤ 2 := Finset.card_le_two
  have hoff : #A0.offDiag + #A0 = #A0 * #A0 := by
    rw [Finset.offDiag_card]; exact Nat.sub_add_cancel (Nat.le_mul_self _)
  rw [← hA0] at hb ⊢
  have e1 : #A0 * (#A0 + 1) = #A0 * #A0 + #A0 := by ring
  have e2 : (#A0 + 1) * (#A0 + 1 + 1) = #A0 * #A0 + 3 * #A0 + 2 := by ring
  rw [e1] at hb
  rw [e2]
  generalize #A0 * #A0 = s at *
  omega

private lemma drep_three {N : ℕ} (A : Finset (ZMod N)) :
    ∀ x ∈ (A.biUnion fun a => A.image fun b => b + 2 * a), ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = 3 ∧ ¬ P.Nodup ∧ P.sum = x := by
  intro x hx
  obtain ⟨a, ha, hx'⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx'
  refine ⟨a ::ₘ a ::ₘ b ::ₘ 0, ?_, by simp, ?_, ?_⟩
  · intro c hc
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> assumption
  · intro hnd
    rw [Multiset.nodup_cons] at hnd
    exact hnd.1 (Multiset.mem_cons_self _ _)
  · simp only [Multiset.sum_cons, Multiset.sum_zero]; ring

private lemma finset_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    s.val.sum = ∑ x ∈ s, x :=
  Finset.sum_val s
/-- Padding by zero turns a bounded-length representation into one of the
exact size of a squarefree target. -/
private lemma pad_eq {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (h0 : 0 ∈ A)
    (P : Multiset (ZMod N)) (hp : ∀ x ∈ P, x ∈ A)
    (S : Finset (ZMod N)) (hs : S ⊆ A)
    (le : P.card ≤ S.card) (eq : P.sum = ∑ x ∈ S, x) :
    P + Multiset.replicate (S.card-P.card) 0 = S.val := by
  refine multiset_eq_of_valid hv _ ?_ S hs ?_ ?_
  · intro x hx
    rcases Multiset.mem_add.mp hx with h|h
    · exact hp x h
    · simpa [Multiset.eq_of_mem_replicate h] using h0
  · simp only [Multiset.card_add,Multiset.card_replicate]; omega
  · simpa using eq

private lemma anchored_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (h0 : 0 ∈ A) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) ↑(A.erase 0).powerset := by
  classical
  have side (S T : Finset (ZMod N)) (s : S ⊆ A.erase 0) (t : T ⊆ A.erase 0)
      (le : S.card ≤ T.card) (eq : ∑ x ∈ S,x = ∑ x ∈ T,x) : S = T := by
    have e := pad_eq hv h0 S.val (fun x hx => (erase_subset _ _) (s hx)) T (t.trans (erase_subset _ _))
      (by simpa using le) ((finset_val_sum S).trans eq)
    ext x
    by_cases zero : x = 0
    · subst x
      have ns : (0:ZMod N)∉S := fun h => (mem_erase.mp (s h)).1 rfl
      have nt : (0:ZMod N)∉T := fun h => (mem_erase.mp (t h)).1 rfl
      simp [ns,nt]
    · have hh := congrArg (fun M : Multiset (ZMod N) => x ∈ M) e
      simpa [Multiset.mem_replicate,zero] using Iff.of_eq hh
  intro S s T t eq
  rcases le_total S.card T.card with l|l
  · exact side S T (mem_powerset.mp s) (mem_powerset.mp t) l eq
  · exact (side T S (mem_powerset.mp t) (mem_powerset.mp s) l eq.symm).symm

private lemma reject_repetition {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (h0 : 0 ∈ A)
    {P : Multiset (ZMod N)} (hp : ∀ x ∈ P,x ∈ A) (rep : ¬ P.Nodup)
    {S : Finset (ZMod N)} (hs : S ⊆ A) (le : P.card ≤ S.card) (eq : P.sum=∑ x ∈ S,x) : False := by
  have e := pad_eq hv h0 P hp S hs le eq
  have h : P ≤ S.val := e ▸ Multiset.le_add_right P _
  exact rep (Multiset.nodup_of_le h S.nodup)

/-- A repeated triple can only hit the empty or singleton levels of the
anchored subset cube. -/
private lemma triple_small {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (h0 : 0 ∈ A)
    {S : Finset (ZMod N)} (s : S ⊆ A.erase 0) {x : ZMod N} (eq : ∑ a ∈ S,a = x)
    (hx : x ∈ A.biUnion fun a => A.image fun b => b+2*a) : x ∈ A := by
  classical
  obtain ⟨P,hp,sz,rep,psum⟩ := drep_three A x hx
  have z : (0:ZMod N)∉S := fun m => (mem_erase.mp (s m)).1 rfl
  have small : S.card ≤ 1 := by
    by_contra! big
    apply reject_repetition hv h0 hp rep (S:=insert 0 S) (insert_subset h0 (s.trans (erase_subset _ _)))
    · rw [card_insert_of_notMem z,sz]; omega
    · simpa [sum_insert z,eq] using psum
  rcases Nat.eq_zero_or_pos S.card with empty|pos
  · have e := card_eq_zero.mp empty
    simpa [← eq,e] using h0
  · obtain ⟨a,ha⟩ := card_eq_one.mp (show S.card = 1 by omega)
    have aA := (s.trans (erase_subset _ _)) (show a ∈ S by simp [ha])
    simpa [← eq,ha] using aA

private lemma double_small {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (h0 : 0 ∈ A)
    {S : Finset (ZMod N)} (s : S ⊆ A.erase 0) {x : ZMod N} (eq : ∑ a ∈ S, a = x)
    (hx : x ∈ A.image fun a => 2 * a) : x = 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  by_cases e : S = ∅
  · simpa [e] using eq.symm
  have z : (0 : ZMod N) ∉ S := fun h => (mem_erase.mp (s h)).1 rfl
  have pos : 0 < S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  exfalso
  refine reject_repetition hv h0 (P := a ::ₘ a ::ₘ 0) (S := insert 0 S) ?_ (by simp)
    (insert_subset h0 (s.trans (erase_subset _ _))) ?_ ?_
  · simpa using ha
  · rw [card_insert_of_notMem z]
    change 2 ≤ S.card+1
    omega
  · simp [sum_insert z, eq, two_mul]

/-- Pack two families of repeated sums into holes of the anchored subset cube,
reflecting the second family in the total sum. -/
private lemma pack_two {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hv : IsValidMod A) (h0 : 0 ∈ A) (X Y : Finset (ZMod N)) (k l : ℕ)
    (large : k + l ≤ A.card)
    (rx : ∀ x ∈ X, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k ∧ ¬P.Nodup ∧ P.sum = x)
    (ry : ∀ x ∈ Y, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = l ∧ P.sum = x)
    (ex : ∀ S ⊆ A.erase 0, (∑ a ∈ S, a) ∉ X) (ey : ∀ S ⊆ A.erase 0, (∑ a ∈ S, a) ∉ Y) :
    2^(A.card-1) + X.card + Y.card ≤ N := by
  classical
  let B := A.erase 0
  let U := B.powerset.image (fun S => ∑ a ∈ S, a)
  let total := ∑ a ∈ A, a
  let V := Y.image (fun g => total - g)
  have sc : U.card = 2^(A.card-1) := by
    rw [show U = B.powerset.image (fun S => ∑ a ∈ S,a) by rfl,
      card_image_of_injOn (anchored_inj hv h0),card_powerset,card_erase_of_mem h0]
  have dc : V.card = Y.card := card_image_of_injective _ sub_right_injective
  have du : Disjoint U X := by
    rw [disjoint_left]
    intro x ux dx
    obtain ⟨S, mem, rfl⟩ := mem_image.mp ux
    exact ex S (mem_powerset.mp mem) dx
  have sumB : ∑ a ∈ B,a = total := by
    simpa [B,total] using sum_erase_add A (fun a => a) h0
  have uv : Disjoint U V := by
    rw [disjoint_left]
    intro x ux vx
    obtain ⟨S, mem, eq⟩ := mem_image.mp ux
    obtain ⟨y, dy, e⟩ := mem_image.mp vx
    have cc := sum_sdiff (mem_powerset.mp mem) (f := fun a => a)
    have c : ∑ a ∈ B\S,a = y := by rw [sumB] at cc; linear_combination cc - eq + e
    exact ey (B\S) sdiff_subset (c.symm ▸ dy)
  have dv : Disjoint X V := by
    rw [disjoint_left]
    intro x dx vx
    obtain ⟨y, dy, e⟩ := mem_image.mp vx
    obtain ⟨P,hp,pc,rep,sp⟩ := rx x dx
    obtain ⟨Q,hq,qc,sq⟩ := ry y dy
    refine reject_repetition hv h0 (P:=P+Q) (S:=A) ?_ ?_ Subset.rfl ?_ ?_
    · intro a ha; exact (Multiset.mem_add.mp ha).elim (hp a) (hq a)
    · exact fun good => rep (Multiset.nodup_of_le (Multiset.le_add_right P Q) good)
    · simpa [pc,qc] using large
    · rw [Multiset.sum_add,sp,sq]
      change x+y = total
      linear_combination -e
  have c := card_le_univ ((U∪X)∪V)
  rwa [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨uv,dv⟩),
    card_union_of_disjoint du,dc,sc,ZMod.card] at c

private lemma packing_bounds {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hv : IsValidMod A) (h0 : 0 ∈ A) :
    let R := A.biUnion fun a => A.image fun b => b+2*a
    let D := A.image fun a => 2*a
    (6 ≤ A.card → 2^(A.card-1)+2*R.card ≤ N+2*A.card) ∧
    (5 ≤ A.card → 2^(A.card-1)+R.card+D.card ≤ N+A.card+1) ∧
    (4 ≤ A.card → 2^(A.card-1)+2*D.card ≤ N+2) := by
  classical
  dsimp only
  let R := A.biUnion fun a => A.image fun b => b+2*a
  let D := A.image fun a => 2*a
  let X := R\A
  let Y := D.erase 0
  have rx (x) (hx : x ∈ X) := drep_three A x (mem_sdiff.mp hx).1
  have ry (x) (hx : x ∈ Y) : ∃ P : Multiset (ZMod N),
      (∀ a ∈ P, a ∈ A) ∧ P.card = 2 ∧ ¬ P.Nodup ∧ P.sum = x := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_of_mem_erase hx)
    exact ⟨a ::ₘ a ::ₘ 0, by simpa using ha, by simp, by simp, by simp [two_mul]⟩
  have forget {k : ℕ} {x : ZMod N} (h : ∃ P : Multiset (ZMod N),
      (∀ a ∈ P, a ∈ A) ∧ P.card = k ∧ ¬P.Nodup ∧ P.sum = x) :
      ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k ∧ P.sum = x := by
    obtain ⟨P,hp,pc,_,ps⟩ := h
    exact ⟨P,hp,pc,ps⟩
  have ex : ∀ S ⊆ A.erase 0, (∑ a ∈ S,a) ∉ X := by
    intro S ss hm
    exact (mem_sdiff.mp hm).2 (triple_small hv h0 ss rfl (mem_sdiff.mp hm).1)
  have ey : ∀ S ⊆ A.erase 0, (∑ a ∈ S,a) ∉ Y := by
    intro S ss hm
    exact (mem_erase.mp hm).1 (double_small hv h0 ss rfl (mem_erase.mp hm).2)
  have cover : R ⊆ X ∪ A := by
    intro x hx
    by_cases ax : x ∈ A
    · exact mem_union_right _ ax
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ax⟩)
  have cr := (card_le_card cover).trans (card_union_le _ _)
  have hz : (0 : ZMod N) ∈ D := mem_image.mpr ⟨0,h0,by simp⟩
  have cd : Y.card+1 = D.card := card_erase_add_one hz
  change (6 ≤ A.card → 2^(A.card-1)+2*R.card ≤ N+2*A.card) ∧
    (5 ≤ A.card → 2^(A.card-1)+R.card+D.card ≤ N+A.card+1) ∧
    (4 ≤ A.card → 2^(A.card-1)+2*D.card ≤ N+2)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have c := pack_two hv h0 X X 3 3 h rx (fun x hx => forget (rx x hx)) ex ex
    omega
  · have c := pack_two hv h0 X Y 3 2 h rx (fun x hx => forget (ry x hx)) ex ey
    omega
  · have c := pack_two hv h0 Y Y 2 2 h ry (fun x hx => forget (ry x hx)) ey ey
    omega
private lemma mul_two_inj {N : ℕ} (hodd : N % 2 = 1) :
    Function.Injective (fun x : ZMod N => (2 : ZMod N) * x) := by
  have hcop : Nat.Coprime 2 N := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd)
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 hcop
  intro x y hxy
  exact hu.mul_left_cancel hxy

private lemma doubles_gen {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A) :
    #A ≤ #(A.image fun a => 2 * a) + 1 := by
  classical
  by_cases inj : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))
  · rw [Finset.card_image_of_injOn inj]; omega
  obtain ⟨c', hc', inj0⟩ := erase_partner hN hv inj
  have h1 := Finset.card_erase_add_one hc'
  have h2 : #((A.erase c').image fun a => 2 * a) ≤ #(A.image fun a => 2 * a) :=
    Finset.card_le_card (Finset.image_subset_image (Finset.erase_subset _ _))
  rw [Finset.card_image_of_injOn inj0] at h2
  omega

private theorem halves (M : ℕ) (hM : 0<M) (x : ZMod (2*M)) :
    2*x=0 ↔ x=0 ∨ x=(M : ZMod (2*M)) := by
  letI : NeZero (2*M) := ⟨by omega⟩
  have hh : (M : ZMod (2*M)).val = M := ZMod.val_cast_of_lt (by omega)
  rw [show 2*x=0 ↔ -x=x by rw [neg_eq_iff_add_eq_zero,two_mul x],ZMod.neg_eq_self_iff]
  constructor
  · rintro (e|e)
    · exact Or.inl e
    · right; apply ZMod.val_injective (n := 2*M); omega
  · rintro (rfl|rfl)
    · exact Or.inl rfl
    · exact Or.inr (by omega)

private theorem project_kernel (M : ℕ) (hM : 0 < M) (x : ZMod (2*M)) :
    ZMod.castHom (show M ∣ 2*M by exact dvd_mul_left _ _) (ZMod M) x = 0 →
      x=0 ∨ x=(M : ZMod (2*M)) := by
  letI : NeZero (2*M) := ⟨by omega⟩
  intro eqn
  have hval : (x.val : ZMod M) = 0 := by
    have e := congrArg (ZMod.castHom (show M ∣ 2*M by exact dvd_mul_left _ _) (ZMod M))
      (ZMod.natCast_zmod_val x)
    rw [map_natCast] at e
    exact e.trans eqn
  obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hval
  have bound := ZMod.val_lt x
  have small : j < 2 := by by_contra! h; nlinarith
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · left; exact (ZMod.val_eq_zero x).mp (by simpa using hj)
  · right; apply ZMod.val_injective (n := 2*M)
    rw [ZMod.val_cast_of_lt (by omega)]; simpa using hj

private theorem merge_pair (M : ℕ) (hM : 0<M) (A : Finset (ZMod (2*M)))
    (zA : 0∈A) (tA : (M : ZMod (2*M)) ∈ A) (valid : IsValidMod A) :
    ∃ B : Finset (ZMod M), #B=#A-1 ∧ B=(A.erase (M : ZMod (2*M))).image (ZMod.castHom (dvd_mul_left M 2) (ZMod M)) ∧
      Set.InjOn (ZMod.castHom (dvd_mul_left M 2) (ZMod M)) (A.erase (M : ZMod (2*M)) : Finset (ZMod (2*M))) ∧ IsValidMod B := by
  classical
  letI : NeZero (2*M) := ⟨by omega⟩
  let t : ZMod (2*M) := M
  let f := (ZMod.castHom (dvd_mul_left M 2) (ZMod M))
  let E := A.erase t
  have tne : t ≠ 0 := by
    have val : t.val=M := ZMod.val_cast_of_lt (by omega)
    intro he; rw [he,ZMod.val_zero] at val; omega
  have htA : t∈A := tA
  have size : #E=#A-1 := Finset.card_erase_of_mem tA
  have inj : Set.InjOn f (E : Set (ZMod (2*M))) := by
    intro x hx y hy e
    by_contra ne
    have xy := ((project_kernel M hM (x-y)) (by change f (x-y)=0; rw [map_sub,e,sub_self])).resolve_left (sub_ne_zero.mpr ne)
    have hx0 : x≠0 := by
      rintro rfl
      have hyf : f y=0 := by rw [← e,map_zero]
      exact (project_kernel M hM y hyf).elim (fun he => ne he.symm) (Finset.ne_of_mem_erase hy)
    have hy0 : y≠0 := by
      rintro rfl
      have hxf : f x=0 := by rw [e,map_zero]
      exact (project_kernel M hM x hxf).elim ne (Finset.ne_of_mem_erase hx)
    let D := A.erase 0
    have it : t∈D := Finset.mem_erase.mpr ⟨tne,tA⟩
    have ix : x∈D := Finset.mem_erase.mpr ⟨hx0,Finset.mem_of_mem_erase hx⟩
    have iy : y∈D := Finset.mem_erase.mpr ⟨hy0,Finset.mem_of_mem_erase hy⟩
    have hty : t≠y := Ne.symm (Finset.ne_of_mem_erase hy)
    have sp : ({t,y} : Finset _) ⊆ D := by
      intro u hu; simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl <;> assumption
    have collision := anchored_inj valid zA (Finset.mem_powerset.mpr sp)
      (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr ix))
      (by simpa [hty] using (show t+y=x by linear_combination -xy))
    have := congrArg Finset.card collision
    simp [hty] at this
  refine ⟨E.image f,(Finset.card_image_of_injOn inj).trans size,rfl,inj,?_⟩
  intro m cnt sum u hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  rw [Finset.sum_image inj,Finset.card_image_of_injOn inj] at cnt
  rw [Finset.sum_image inj,Finset.sum_image inj] at sum
  let w (a : ZMod (2*M)) := if a=t then 0 else m (f a)
  have wt : w t=0 := by simp [w]
  have wE (a : ZMod (2*M)) (ha : a∈E) : w a=m (f a) := if_neg (Finset.ne_of_mem_erase ha)
  have wc : (∑ a∈A,w a)=#E := by
    rw [← Finset.sum_erase_add _ _ htA,wt,add_zero]
    exact (Finset.sum_congr rfl wE).trans cnt
  have ws : (∑ a∈A,(w a : ZMod (2*M))*a) = ∑ a∈E,(m (f a) : ZMod (2*M))*a := by
    rw [← Finset.sum_erase_add _ _ htA,wt,Nat.cast_zero,zero_mul,add_zero]
    exact Finset.sum_congr rfl (fun a ha => by rw [wE a ha])
  let diff := (∑ a∈A,(w a : ZMod (2*M))*a) - ∑ a∈E,a
  have fd : f diff = 0 := by
    dsimp only [diff]; rw [ws,map_sub,map_sum,map_sum]
    simp only [map_mul,map_natCast,sum,sub_self]
  have lift (b : ZMod (2*M)) (hb : b∈A) (eqn : diff+b=t) :
      ∀ a∈A,w a + (if a=b then 1 else 0) = 1 := by
    apply valid
    · rw [Finset.sum_add_distrib,wc]
      have hpos := Finset.card_pos.mpr (show A.Nonempty from ⟨0,zA⟩)
      simp only [Finset.sum_ite_eq',hb,if_true,size]; omega
    · simp only [Nat.cast_add,add_mul,Finset.sum_add_distrib,Nat.cast_ite,Nat.cast_one,
        Nat.cast_zero,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',hb,if_true]
      have hfull : (∑ a∈E,a)+t = ∑ a∈A,a := Finset.sum_erase_add _ _ tA
      dsimp only [diff] at eqn
      linear_combination eqn+hfull
  rcases project_kernel M hM diff fd with eq0|eqt
  · have all := lift t tA (by rw [eq0,zero_add])
    have hxne := Finset.ne_of_mem_erase hx
    simpa [w,hx,hxne] using all x (Finset.mem_of_mem_erase hx)
  · have bad := lift 0 zA (by rw [eqt,add_zero]) t tA
    simp [w,E,tne] at bad

private lemma antipodal_normalize {M : ℕ} (hM : 0 < M) (A : Finset (ZMod (2 * M)))
    (hv : IsValidMod A) (h : ¬ Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M)))) :
    ∃ A' : Finset (ZMod (2 * M)), #A' = #A ∧ (0 : ZMod (2 * M)) ∈ A' ∧
      ((M : ℕ) : ZMod (2 * M)) ∈ A' ∧ IsValidMod A' := by
  classical
  simp only [Set.InjOn, not_forall, exists_prop, Finset.mem_coe] at h
  obtain ⟨a, ha, b, hb, e, hne⟩ := h
  have hroot : 2 * (b - a) = 0 := by linear_combination -e
  have half := ((halves M hM (b - a)).mp hroot).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  exact ⟨A.image (fun x => x - a), Finset.card_image_of_injective _ sub_left_injective,
    Finset.mem_image.mpr ⟨a, ha, sub_self a⟩, Finset.mem_image.mpr ⟨b, hb, half⟩,
    OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate A a hv⟩

/-- A valid set containing `0` and `M` modulo `2M` gives a valid set of one size less modulo `M`. -/
private lemma merge_descent {M : ℕ} (hM : 0 < M) (A : Finset (ZMod (2 * M)))
    (h0 : (0 : ZMod (2 * M)) ∈ A) (hM' : ((M : ℕ) : ZMod (2 * M)) ∈ A) (hv : IsValidMod A) :
    ∃ B : Finset (ZMod M), #B + 1 = #A ∧ IsValidMod B := by
  obtain ⟨B, hB, -, -, hvB⟩ := merge_pair M hM A h0 hM' hv
  have hpos : 0 < #A := Finset.card_pos.mpr ⟨0, h0⟩
  exact ⟨B, by omega, hvB⟩

private theorem tripleCollision {N : ℕ} [NeZero N]
    (coverage : ∀ a b : Fin N, a.val ≠ 0 → b.val ≠ 0 → a.val ≠ b.val →
      ∃ i j : Fin 4, i.val + j.val ≤ 3 ∧ (i.val ≠ 1 ∨ j.val ≠ 1) ∧
        (i.val * a.val + j.val * b.val) % N = (a.val + b.val) % N)
    (A : Finset (ZMod N)) (hA : A.card = 3) (h0 : 0 ∈ A) :
    ¬ IsValidMod A := by
  intro hv
  have hcard : (A.erase 0).card = 2 := by
    rw [Finset.card_erase_of_mem h0, hA]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hcard
  have hae : a ∈ A.erase 0 := by simp [he]
  have hbe : b ∈ A.erase 0 := by simp [he]
  have ha := Finset.ne_of_mem_erase hae
  have hb := Finset.ne_of_mem_erase hbe
  have hset : A = {0, a, b} := by
    rw [← Finset.insert_erase h0, he]
  obtain ⟨i, j, hcount, hne, hsum⟩ :=
    coverage ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩
      (fun h => ha ((ZMod.val_eq_zero a).mp h))
      (fun h => hb ((ZMod.val_eq_zero b).mp h))
      (fun h => hab (ZMod.val_injective N h))
  have heq : (i.val : ZMod N) * a + (j.val : ZMod N) * b = a + b := by
    have hcast := (ZMod.natCast_eq_natCast_iff' _ _ N).mpr hsum
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
  let m : ZMod N → ℕ :=
    fun u => if u = a then i.val else if u = b then j.val else 3 - (i.val + j.val)
  have h0not : (0 : ZMod N) ∉ ({a, b} : Finset (ZMod N)) := by
    simp [Ne.symm ha, Ne.symm hb]
  have hanot : a ∉ ({b} : Finset (ZMod N)) := by simp [hab]
  have hs : ∑ u ∈ A, m u = A.card := by
    rw [hA, hset, Finset.sum_insert h0not, Finset.sum_insert hanot, Finset.sum_singleton]
    simp [m, Ne.symm ha, Ne.symm hb, Ne.symm hab]
    omega
  have hw : ∑ u ∈ A, (m u : ZMod N) * u = ∑ u ∈ A, u := by
    rw [hset]
    simp only [Finset.sum_insert h0not, Finset.sum_insert hanot, Finset.sum_singleton]
    simpa [m, Ne.symm ha, Ne.symm hb, Ne.symm hab] using heq
  have hai : i.val = 1 := by simpa [m] using hv m hs hw a (Finset.mem_of_mem_erase hae)
  have hbj : j.val = 1 := by simpa [m, Ne.symm hab] using hv m hs hw b (Finset.mem_of_mem_erase hbe)
  exact hne.elim (fun h => h hai) (fun h => h hbj)

private theorem no_three_below_six {N : ℕ} (hlo : 4 ≤ N) (hhi : N < 6)
    (A : Finset (ZMod N)) (hA : A.card = 3) (h0 : 0 ∈ A) :
    ¬ IsValidMod A := by
  have hN : N = 4 ∨ N = 5 := by omega
  rcases hN with rfl | rfl
  · apply tripleCollision _ A hA h0
    decide +kernel
  · apply tripleCollision _ A hA h0
    decide +kernel


private lemma generated_below_full {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    (hv : IsValidMod A) (h0 : 0 ∈ A) (small : N < 2^A.card) :
    AddSubgroup.closure (A : Set (ZMod N)) = ⊤ := by
  classical
  let H := AddSubgroup.closure (A : Set (ZMod N))
  let U := (A.erase 0).powerset.image (fun S => ∑ x ∈ S,x)
  have uc : U.card = 2^(A.card-1) := by
    dsimp only [U]
    rw [card_image_of_injOn (anchored_inj hv h0),card_powerset,card_erase_of_mem h0]
  have sub : ∀ x ∈ U, x ∈ H := by
    intro x hx
    obtain ⟨S,ss,rfl⟩ := mem_image.mp hx
    exact H.sum_mem (fun a ha => AddSubgroup.subset_closure
      (Finset.mem_coe.mpr (mem_of_mem_erase (mem_powerset.mp ss ha))))
  apply eq_top_iff.mpr
  intro c _
  by_contra hc
  let V := U.image (fun x => x+c)
  have dis : Disjoint U V := by
    rw [disjoint_left]
    intro x hx hm
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
    have := H.sub_mem (sub _ hx) (sub _ hz)
    exact hc (by simpa using this)
  have vc : V.card = U.card := card_image_of_injective _ (add_left_injective c)
  have cc := card_le_univ (U ∪ V)
  rw [card_union_of_disjoint dis,vc,uc,ZMod.card] at cc
  have pos := card_pos.mpr (show A.Nonempty from ⟨0,h0⟩)
  have e : A.card - 1 + 1 = A.card := by omega
  rw [← e,pow_succ] at small
  omega

private lemma reanchor {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (pos : 0 < A.card) : ∃ B : Finset (ZMod N), B.card = A.card ∧ 0 ∈ B ∧ IsValidMod B := by
  obtain ⟨a,ha⟩ := card_pos.mp pos
  exact ⟨A.image (fun x => x-a),card_image_of_injective _ sub_left_injective,
    mem_image.mpr ⟨a,ha,sub_self a⟩,OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate A a hv⟩

private lemma five_bounds {N : ℕ} (pos : 0 < N) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (size : A.card = 5) : 27 ≤ N ∧ (N % 2 = 1 → 30 ≤ N) := by
  haveI : NeZero N := ⟨pos.ne'⟩
  obtain ⟨B,hb,h0,hvB⟩ := reanchor hv (by omega)
  have b : B.card = 5 := hb.trans size
  have p := (packing_bounds hvB h0).2.1 (by omega)
  have g := lemma3_gen pos hvB
  have d := doubles_gen pos hvB
  rw [b] at p g d
  constructor
  · omega
  · intro odd
    have inj := (mul_two_inj odd).injOn (s := (B : Set (ZMod N)))
    have i := lemma3_inj hvB inj
    rw [card_image_of_injOn inj,b] at p
    rw [b] at i
    omega

/-- Opposite sums with the same projection cannot both be made from a
full-length multiset avoiding the anchor zero. -/
private lemma no_exchange {M : ℕ} (pos : 0 < M) {A : Finset (ZMod (2*M))}
    (hv : IsValidMod A) (h0 : 0 ∈ A) (u v : ZMod (2*M))
    (hu : u ∈ A.erase 0) (hv' : v ∈ A.erase 0) (k : ℕ)
    (opp : (k : ZMod (2*M))*(v-u) = M) (P : Multiset (ZMod (2*M)))
    (hp : ∀ x ∈ P, x ∈ A.erase 0) (sz : P.card+k = A.card) :
    2*(P.sum+(k : ZMod (2*M))*u) ≠ 2*(∑ x ∈ A,x) := by
  intro eq
  let total := ∑ x ∈ A,x
  have no (b : ZMod (2*M)) (hb : b ∈ A.erase 0)
      (eb : P.sum+(k : ZMod (2*M))*b = total) : False := by
    let Q := P + Multiset.replicate k b
    have supp : ∀ x ∈ Q, x ∈ A.erase 0 := by
      intro x hx
      rcases Multiset.mem_add.mp hx with h|h
      · exact hp x h
      · simpa [Multiset.eq_of_mem_replicate h] using hb
    have same := multiset_eq_of_valid hv Q (fun x hx => mem_of_mem_erase (supp x hx)) A Subset.rfl
      (by simpa [Q] using sz) (by simpa [Q,nsmul_eq_mul,total] using eb)
    have inQ : 0 ∈ Q := same.symm ▸ h0
    exact (mem_erase.mp (supp 0 inQ)).1 rfl
  let δ := total - (P.sum+(k : ZMod (2*M))*u)
  have root : 2*δ = 0 := by dsimp [δ,total]; linear_combination -eq
  rcases (halves M pos δ).mp root with z|t
  · exact no u hu (sub_eq_zero.mp z).symm
  · apply no v hv'
    dsimp only [δ] at t
    linear_combination opp - t

namespace CanonicalCoins

private lemma ones_weight (L : List ℕ) (h : ∀ i ∈ L, i = 0) :
    (L.map (fun i => 2^i : ℕ → ℕ)).sum = L.length := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    have hj := h j (by simp)
    have ht := ih (fun i hi => h i (by simp [hi]))
    simp [hj,ht,Nat.add_comm]

private lemma split_once {a : ℕ} {L : List ℕ} (ha : ∀ i ∈ L, i < a)
    (more : L.length < (L.map (fun i : ℕ => 2^i)).sum) :
    ∃ K : List ℕ, K.length = L.length + 1 ∧
      (K.map (fun i : ℕ => 2^i)).sum = (L.map (fun i : ℕ => 2^i)).sum ∧
      ∀ i ∈ K, i < a := by
  have ex : ∃ j ∈ L, j ≠ 0 := by
    by_contra! h
    exact (Nat.ne_of_lt more) (ones_weight L h).symm
  obtain ⟨j,hj,hn⟩ := ex
  obtain ⟨u,v,eq⟩ := List.append_of_mem hj
  cases j with
  | zero => contradiction
  | succ k =>
    subst L
    refine ⟨u ++ k :: k :: v,by simp; omega,?_,?_⟩
    · simp [pow_succ]; omega
    · intro i hi
      simp only [List.mem_append,List.mem_cons] at hi
      rcases hi with h|(rfl|rfl|h)
      · exact ha i (by simp [h])
      · have := ha _ hj; omega
      · have := ha _ hj; omega
      · exact ha i (by simp [h])

private lemma range_weight (a : ℕ) :
    ((List.range a).map (fun i : ℕ => 2^i)).sum + 1 = 2^a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.range_succ,pow_succ]; simp; omega

/-- Every count between the popcount and the value of an all-ones binary
number is feasible using binary coins strictly below its leading power. -/
theorem all_counts (a t : ℕ) (lo : a ≤ t) (hi : t < 2^a) :
    ∃ L : List ℕ, L.length = t ∧ (L.map (fun i : ℕ => 2^i)).sum+1 = 2^a ∧
      ∀ i ∈ L, i < a := by
  induction t, lo using Nat.le_induction with
  | base => exact ⟨List.range a,List.length_range,range_weight a,fun _ h => List.mem_range.mp h⟩
  | succ t lo ih =>
    obtain ⟨L,len,sum,ha⟩ := ih (by omega)
    obtain ⟨K,kl,ks,kb⟩ := split_once ha (by omega)
    exact ⟨K,by omega,by omega,kb⟩

private lemma chain (lo r : ℕ) : ∃ L : List ℕ, L.length = r+1 ∧
    (L.map (fun i : ℕ => 2^i)).sum = 2^(lo+r) ∧ ∀ i ∈ L, lo ≤ i ∧ i ≤ lo+r := by
  induction r with
  | zero => exact ⟨[lo],by simp,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨L,len,sum,b⟩ := ih
    refine ⟨(lo+r)::L,by simp [len],?_,?_⟩
    · rw [← Nat.add_assoc,pow_succ]; simp [sum]; omega
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · omega
      · have := b i h; omega

private lemma high_block (j k : ℕ) :
    (((List.range k).map (fun i => j+i)).map (fun i : ℕ => 2^i)).sum+2^j = 2^(j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,← Nat.add_assoc,pow_succ]
    simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
    omega

private lemma twice_le_pow (s : ℕ) (h : 2 ≤ s) : 2*s ≤ 2^s := by
  induction s, h using Nat.le_induction with
  | base => decide
  | succ s h ih => rw [pow_succ]; omega

/-- The common coins for two opposite rivals. Each rival adds a block
of 2^d copies, at s-d or m-d. The two alternatives for the raw sum
differ by exactly one canonical modulus. -/
theorem common_coins (m s a : ℕ) (hs : 2 ≤ s) (lo : 2^s ≤ m) (hi : m < 2^(s+1))
    (ha : a < m) (ne₁ : a ≠ s-1) (ne₂ : a ≠ m-1)
    (exceptional : a ≠ s ∨ m+1 < 2^(s+1)) :
    ∃ d : ℕ, ∃ L : List ℕ, 1 ≤ d ∧ d ≤ s ∧ s-d ≠ a ∧ m-d ≠ a ∧
      L.length+2^d = m+1 ∧ (∀ i ∈ L, i < m ∧ i ≠ a) ∧
      ((L.map (fun i : ℕ => 2^i)).sum + 2^s + 1 = 2^m+2^a ∨
       (L.map (fun i : ℕ => 2^i)).sum + 1 = 2^a) := by
  have linear := twice_le_pow s hs
  by_cases low : a < s-1
  · obtain ⟨C,cl,cw,cb⟩ := chain (a+1) (s-(a+1))
    have left : a+1+(s-(a+1)) = s := by omega
    rw [left] at cw cb
    let H := (List.range (m-(s+1))).map (fun i => s+1+i)
    have hw := high_block (s+1) (m-(s+1))
    have right : s+1+(m-(s+1)) = m := by omega
    rw [right,pow_succ (2 : ℕ) s] at hw
    have aw := range_weight a
    refine ⟨1,List.range a ++ C ++ H,by decide,by omega,ne₁.symm,ne₂.symm,?_,?_,Or.inl ?_⟩
    · simp [H,cl]; omega
    · intro i h
      simp only [List.mem_append] at h
      rcases h with (h|h)|h
      · have := List.mem_range.mp h; omega
      · have := cb i h; omega
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        have := List.mem_range.mp hj
        omega
    · simp only [List.map_append,List.sum_append,H]
      omega
  by_cases big : s < a
  · have e : 2^(s+1) ≤ 2^a := Nat.pow_le_pow_right (by decide) big
    obtain ⟨L,lc,lw,lb⟩ := all_counts a (m-1) (by omega) (by omega)
    refine ⟨1,L,by decide,by omega,ne₁.symm,ne₂.symm,by omega,?_,Or.inr lw⟩
    intro i h
    have := lb i h; omega
  have anchor : a = s := by omega
  subst a
  have hlast : m+1 < 2^(s+1) := exceptional.resolve_left (by simp)
  have t : s ≤ 2^(s-1) := by
    have split : s-1+1 = s := by omega
    have p := (pow_succ (2:ℕ) (s-1))
    rw [split] at p
    omega
  have choose : ∃ d : ℕ, 1 ≤ d ∧ d ≤ s ∧ s-d ≠ s ∧ m-d ≠ s ∧
      s ≤ m+1-2^d ∧ m+1-2^d < 2^s ∧ 2^d ≤ m+1 := by
    have pp := pow_succ (2:ℕ) (s-1)
    rw [show s-1+1 = s by omega] at pp
    rw [pow_succ] at hlast
    by_cases threshold : 2^s+s-1 ≤ m
    · exact ⟨s,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨s-1,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  obtain ⟨d,dp,ds,dl,dh,ll,lh,ld⟩ := choose
  obtain ⟨L,lc,lw,lb⟩ := all_counts s (m+1-2^d) ll lh
  refine ⟨d,L,dp,ds,dl,dh,by omega,?_,Or.inr lw⟩
  intro i h
  have := lb i h; omega

end CanonicalCoins


private lemma lifted_list_sum {M a c m : ℕ} (f : ℕ → ZMod (2*M))
    (coords : ∀ i < m, 2*f i = 2*(c : ZMod (2*M))*((2:ZMod (2*M))^i-2^a))
    (L : List ℕ) (bound : ∀ i ∈ L, i < m) :
    2*(L.map f).sum = 2*(c : ZMod (2*M))*
      ((((L.map (fun i : ℕ => 2^i)).sum : ℕ) : ZMod (2*M)) -
        (L.length : ZMod (2*M))*2^a) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have tail := ih (fun t ht => bound t (by simp [ht]))
    have head := coords i (bound i (by simp))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    linear_combination head + tail

/-- An affine lift of the canonical projected set can have an antipodal
pair only at the exceptional binary size and exceptional duplicated index. -/
private lemma canonical_lift {M m s a c : ℕ} (hs : 2 ≤ s) (lo : 2^s ≤ m) (hi : m < 2^(s+1))
    (hm : M+2^s = 2^m) (pos : 0 < M) (ha : a < m) (odd : Odd c)
    {A : Finset (ZMod (2*M))} (hv : IsValidMod A) (h0 : 0 ∈ A) (ct : (M : ZMod (2*M)) ∈ A)
    (f : ℕ → ZMod (2*M)) (fa : f a = 0)
    (sites : ∀ i < m, i ≠ a → f i ∈ A.erase 0)
    (shape : A.val = (M : ZMod (2*M)) ::ₘ (↑((List.range m).map f) : Multiset (ZMod (2*M))))
    (coords : ∀ i < m, 2*f i = 2*(c : ZMod (2*M))*((2 : ZMod (2*M))^i-2^a)) :
    m+1 = 2^(s+1) ∧ a = s := by
  let G := ZMod (2*M)
  have linear := CanonicalCoins.twice_le_pow s hs
  have : NeZero (2*M) := ⟨by omega⟩
  have mz : (2:G)*(M:G) = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (ZMod.natCast_self (2*M))
  have mg : (M:G)+(2:G)^s = (2:G)^m := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun z : ℕ => (z:G)) hm
  have cm : (c:G)*(M:G) = M := by
    obtain ⟨j,hj⟩ := odd
    rw [hj,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linear_combination (j:G)*mz
  have opposite (d : ℕ) (hd : 1 ≤ d) (ds : d ≤ s) :
      (2:G)^d*(f (m-d)-f (s-d)) = M := by
    have fact : (2:G)^d = (2:G)^(d-1)*2 := by
      rw [← pow_succ,show d-1+1 = d by omega]
    have single (i : ℕ) (ii : i < m) :
        (2:G)^d*f i = (2:G)^d*(c:G)*((2:G)^i-2^a) := by
      rw [fact]; linear_combination (2:G)^(d-1)*coords i ii
    have w (z : ℕ) (zd : d ≤ z) : (2:G)^d * (2:G)^(z-d) = 2^z := by
      rw [← pow_add,show d+(z-d) = z by omega]
    calc
      (2:G)^d*(f (m-d)-f (s-d)) =
          (c:G)*((2:G)^d*(2:G)^(m-d)-(2:G)^d*(2:G)^(s-d)) := by
            linear_combination single (m-d) (by omega) - single (s-d) (by omega)
      _ = (c:G)*(M:G) := by rw [w m (by omega),w s ds]; congr 1; linear_combination -mg
      _ = _ := cm
  have nt : (M:G) ≠ 0 := by
    have v : (M : ZMod (2*M)).val = M := ZMod.val_cast_of_lt (by omega)
    intro h; rw [h,ZMod.val_zero] at v; omega
  have midpoint (b : G) (hb : b ∈ A) (mid : 2*b = M) : False := by
    refine reject_repetition hv h0 (P := b ::ₘ b ::ₘ 0) (S := {0,(M:G)}) ?_ (by simp)
      (insert_subset h0 (singleton_subset_iff.mpr ct)) ?_ ?_
    · simpa using hb
    · simp [nt.symm]
    · simpa [nt.symm,two_mul] using mid
  have near := opposite 1 (by decide) (by omega)
  rw [pow_one] at near
  have notL : a ≠ s-1 := by
    rintro rfl
    rw [fa,sub_zero] at near
    exact midpoint _ (mem_of_mem_erase (sites (m-1) (by omega) (by omega))) near
  have notH : a ≠ m-1 := by
    rintro rfl
    rw [fa,zero_sub] at near
    exact midpoint _ (mem_of_mem_erase (sites (s-1) (by omega) (by omega))) (by linear_combination -near - mz)
  by_contra fail
  have exc : a ≠ s ∨ m+1 < 2^(s+1) := by by_contra! h; exact fail ⟨by omega,h.1⟩
  obtain ⟨d,L,hd,ds,al,ah,len,bounds,raw⟩ := CanonicalCoins.common_coins m s a hs lo hi ha notL notH exc
  let P : Multiset G := ↑(L.map f)
  have supp : ∀ x ∈ P, x ∈ A.erase 0 := by
    intro x hx
    obtain ⟨i,ii,rfl⟩ := List.mem_map.mp (show x ∈ L.map f from hx)
    exact sites i (bounds i ii).1 (bounds i ii).2
  have card := congrArg Multiset.card shape
  have size : A.card = m+1 := by simpa using card
  have pc : P.card+2^d = A.card := by simpa [P,size] using len
  have opp : ((2^d : ℕ) : G)*(f (m-d)-f (s-d)) = M := by simpa using opposite d hd ds
  apply no_exchange pos hv h0 (f (s-d)) (f (m-d))
    (sites _ (by omega) al) (sites _ (by omega) ah) (2^d) opp P supp pc
  have ss := lifted_list_sum f coords L (fun i h => (bounds i h).1)
  have all := lifted_list_sum f coords (List.range m) (fun _ h => List.mem_range.mp h)
  have rangeSum := CanonicalCoins.range_weight m
  have rg : (((((List.range m).map (fun i : ℕ => 2^i)).sum : ℕ) : G)) + 1 = (2:G)^m := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun z : ℕ => (z:G)) rangeSum
  have lc : (L.length:G)+(2:G)^d = (m:G)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun z : ℕ => (z:G)) len
  have lowPower : (2:G)^d*(2:G)^(s-d) = (2:G)^s := by rw [← pow_add,show d+(s-d) = s by omega]
  have wt : 2*((((L.map (fun i : ℕ => 2^i)).sum : ℕ) : G)+(2:G)^s+1-(2:G)^m-(2:G)^a) = 0 := by
    rcases raw with r|r
    · have e : ((((L.map (fun i : ℕ => 2^i)).sum : ℕ) : G)+(2:G)^s+1 = (2:G)^m+(2:G)^a) := by
        simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun z : ℕ => (z:G)) r
      linear_combination 2*e
    · have e : ((((L.map (fun i : ℕ => 2^i)).sum : ℕ) : G)+1 = (2:G)^a) := by
        simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using congrArg (fun z : ℕ => (z:G)) r
      linear_combination 2*e+2*mg-mz
  rw [← finset_val_sum,shape,Multiset.sum_cons]
  change 2*((L.map f).sum+((2^d : ℕ):G)*f (s-d)) =
    2*((M:G)+((List.range m).map f).sum)
  rw [Nat.cast_pow,Nat.cast_ofNat]
  simp only [List.length_range] at all
  linear_combination ss + (2:G)^d * coords (s-d) (by omega) - all - mz +
    (c:G)*wt - 2*(c:G)*rg - 2*(c:G)*((2:G)^a)*lc + 2*(c:G)*lowPower

/-- The non-antipodal branch starts above the subset-cube bound by a
quadratic gap at every remaining cardinality. -/
def H1 : Prop :=
  ∀ n N : ℕ, 7 ≤ n → 2^(n-1)+n*(n-1) ≤ N → N < minModulus n →
    ∀ A : Finset (ZMod N), A.card = n → 0 ∈ A →
      AddSubgroup.closure (A : Set (ZMod N)) = ⊤ →
      Set.InjOn (fun x => 2*x) (A : Set (ZMod N)) → ¬ IsValidMod A

/-- Only the short interval above twice the previous minimum can support
an antipodal counterexample. A pair of opposite rival sums excludes a lift. -/
def H2 : Prop :=
  ∀ n M : ℕ, 7 ≤ n → minModulus (n-1) ≤ M → 2*M < minModulus n →
    ∀ A : Finset (ZMod (2*M)), A.card = n → 0 ∈ A → (M : ZMod (2*M)) ∈ A →
      AddSubgroup.closure (A : Set (ZMod (2*M))) = ⊤ →
      (∀ u ∈ A.erase 0, ∀ v ∈ A.erase 0, ∀ k : ℕ,
        (k : ZMod (2*M))*(v-u) = M → ∀ P : Multiset (ZMod (2*M)),
        (∀ x ∈ P, x ∈ A.erase 0) → P.card+k = n →
        2*(P.sum+(k : ZMod (2*M))*u) ≠ 2*(∑ x ∈ A,x)) →
      (∀ m s a c : ℕ, n = m+1 → 2 ≤ s → 2^s ≤ m → n < 2^(s+1) →
        M+2^s = 2^m → a < m → Odd c → ∀ f : ℕ → ZMod (2*M), f a = 0 →
        (∀ i < m, i ≠ a → f i ∈ A.erase 0) →
        A.val = (M : ZMod (2*M)) ::ₘ (↑((List.range m).map f) : Multiset (ZMod (2*M))) →
        (∀ i < m, 2*f i = 2*(c : ZMod (2*M))*((2 : ZMod (2*M))^i-2^a)) → False) →
      ¬ IsValidMod A

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2.H2 := by
  intro h1 h2 n N two cube small A size _ _ hv
  have lower (n : ℕ) :
      2 ≤ n → ∀ N : ℕ, 0 < N → ∀ A : Finset (ZMod N), A.card = n → IsValidMod A →
        minModulus n ≤ N := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro two N pos A size hvA
      by_contra! small
      haveI : NeZero N := ⟨pos.ne'⟩
      obtain ⟨B,b,h0,hv⟩ := reanchor hvA (by omega)
      have bn := b.trans size
      have cube := card_le_univ ((B.erase 0).powerset.image (fun S => ∑ x ∈ S,x))
      rw [card_image_of_injOn (anchored_inj hv h0),card_powerset,card_erase_of_mem h0,bn,ZMod.card] at cube
      by_cases five : n ≤ 5
      · rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl|rfl|rfl|rfl
        · change N < 2 at small; omega
        · exact no_three_below_six cube small B bn h0 hv
        · change N < 12 at small
          have p := (packing_bounds hv h0).2.2 (by omega)
          have d := doubles_gen pos hv
          rw [bn] at p d
          omega
        · change N < 28 at small
          obtain ⟨lo,odd⟩ := five_bounds pos hv bn
          have := odd (by omega)
          omega
      by_cases inj : Set.InjOn (fun x => 2*x) (B : Set (ZMod N))
      · have p := (packing_bounds hv h0).1 (by omega)
        have i := lemma3_inj hv inj
        rw [bn] at p i
        have e : n*(n-1)+n = n*n := by
          conv_rhs => rhs; rw [show n = n-1+1 by omega]
          simp [Nat.mul_add]
        rw [Nat.mul_add,Nat.mul_one] at i
        have bound : 2^(n-1)+n*(n-1) ≤ N := by omega
        by_cases six : n = 6
        · rw [six] at small bound
          change N < 60 at small
          omega
        exact h1 n N (by omega) bound small B bn h0
          (generated_below_full hv h0 (by rw [bn]; exact small.trans (minModulus_lt_two_pow n))) inj hv
      · have even : N % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one N with he|ho
          · exact he
          · exact (inj (mul_two_inj ho).injOn).elim
        obtain ⟨M,rfl⟩ : ∃ M, N = 2*M := ⟨N/2,by omega⟩
        have pm : 0 < M := by omega
        obtain ⟨C,cs,c0,ct,cv⟩ := antipodal_normalize pm B hv inj
        obtain ⟨D,ds,dv⟩ := merge_descent pm C c0 ct cv
        have dm : D.card = n-1 := by omega
        have ml := ih (n-1) (by omega) (by omega) M pm D dm dv
        by_cases six : n = 6
        · rw [six] at small bn dm
          change 2*M < 60 at small
          have p := (packing_bounds hv h0).1 (by omega)
          have g := lemma3_gen pos hv
          rw [bn] at p g
          obtain ⟨_,odd⟩ := five_bounds pm dv dm
          have := odd (by omega)
          omega
        have cn := cs.trans bn
        have cg := generated_below_full cv c0 (show 2*M < 2^C.card by rw [cn]; exact small.trans (minModulus_lt_two_pow n))
        exact h2 n M (by omega) ml small C cn c0 ct cg
          (fun u hu v hv' k opp P hp sz => no_exchange pm cv c0 u v hu hv' k opp P hp (sz.trans cn.symm)) (by
            intro m s a c count hs le hi hm ha oc f fa sites shape coords
            have r := canonical_lift hs le (by omega) hm pm ha oc cv c0 ct f fa sites shape coords
            omega) cv
  have pos : 0 < 2^(n-1) := by positivity
  exact (Nat.not_le_of_gt small) (lower n two N (pos.trans_le cube) A size hv)

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R2
