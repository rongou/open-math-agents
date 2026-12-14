import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H1_R1

/-!
Proof of Arxiv.2607.08366.min_modulus.R2.H2.R1.H2.R1.H1:
No valid 9-set exists modulo N with 256 <= N < 504, N.primeFactors.card = 3,
0 in A, closure A = top, and all pairwise differences non-units.
-/

namespace OMA.MinModulus3PrimeH1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

section Core

private lemma finset_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    s.val.sum = ∑ x ∈ s, x :=
  Finset.sum_val s

private lemma isValidMod_translate {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (c : ZMod N) : IsValidMod (A.image (fun x => x + c)) := by
  classical
  have hinj : Function.Injective (fun x : ZMod N => x + c) := fun a b h => by linear_combination h
  intro m hm_card hm_sum b hb
  rcases Finset.mem_image.1 hb with ⟨a0, ha0, rfl⟩
  rw [Finset.card_image_of_injective A hinj, Finset.sum_image (fun x _ y _ h => hinj h)] at hm_card
  rw [Finset.sum_image (fun x _ y _ h => hinj h),
    Finset.sum_image (fun x _ y _ h => hinj h)] at hm_sum
  have hsumA : ∑ a ∈ A, (m (a + c) : ZMod N) * a = ∑ a ∈ A, a := by
    have hcast : ∑ a ∈ A, (m (a + c) : ZMod N) = (#A : ZMod N) := by
      rw [← Nat.cast_sum, hm_card]
    have h1 : ∑ a ∈ A, (m (a + c) : ZMod N) * (a + c) =
        ∑ a ∈ A, (m (a + c) : ZMod N) * a + (#A : ZMod N) * c := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hcast]
    have h2 : ∑ a ∈ A, (a + c) = ∑ a ∈ A, a + (#A : ZMod N) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2] at hm_sum
    linear_combination hm_sum
  exact hv (fun a => m (a + c)) hm_card hsumA a0 ha0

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
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx; exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    simp
  have hm_card : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]; have := hle x; omega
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

private lemma subset_sum_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) (A.powersetCard k : Set (Finset (ZMod N))) := by
  intro S hS T hT hsum
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
  have hmeq := multiset_eq_of_valid hv S.val (fun x hx => hS.1 hx) T hT.1
    (by rw [Finset.card_val, hS.2, hT.2]) (by simpa using hsum)
  exact Finset.val_injective hmeq

private lemma card_powersetCard_sum {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    #((A.powersetCard k).image (fun S => ∑ x ∈ S, x)) = (#A).choose k := by
  rw [Finset.card_image_of_injOn (subset_sum_inj hv k), Finset.card_powersetCard]

private lemma sidon_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  let P : Multiset (ZMod N) := a ::ₘ b ::ₘ 0
  let Q : Finset (ZMod N) := {c, d}
  have hQsub : Q ⊆ A := by
    intro x hx; simp [Q] at hx; rcases hx with rfl | rfl <;> assumption
  have hQcard : #Q = 2 := Finset.card_pair hcd
  have hQsum : ∑ x ∈ Q, x = c + d := Finset.sum_pair hcd
  have hPmem : ∀ x ∈ P, x ∈ A := by
    intro x hx; simp [P] at hx; rcases hx with rfl | rfl <;> assumption
  have hmeq := multiset_eq_of_valid hv P hPmem Q hQsub (by simp [P, hQcard])
    (by simp [P, hQsum, heq])
  have haQ : a ∈ Q := by
    have : a ∈ Q.val := hmeq ▸ (by simp [P])
    exact this
  have hbQ : b ∈ Q := by
    have : b ∈ Q.val := hmeq ▸ (by simp [P])
    exact this
  have hab : a ≠ b := by
    intro h; subst h
    have hcnt := congrArg (Multiset.count a) hmeq
    have h2 : P.count a = 2 := by simp [P]
    have h1 : Q.val.count a ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup a
    omega
  simp [Q] at haQ hbQ
  rcases haQ with rfl | rfl <;> rcases hbQ with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

private lemma no_3ap {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {a b c : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (heq : a + b = 2 * c) : a = c ∧ b = c := by
  by_cases hab : a = b
  · subst hab
    have h : a = c := hinj2 ha hc (by linear_combination heq)
    exact ⟨h, h⟩
  · exfalso
    have h := sidon_of_valid hv hc hc ha hb hab (by linear_combination -heq)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)

private lemma diff_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c ∧ b = d := by
  have hsum : a + d = b + c := by linear_combination heq
  by_cases hbc : b = c
  · subst hbc
    have h3 := no_3ap hv hinj2 ha hd hb (by linear_combination hsum)
    exact absurd h3.1 hab
  · rcases sidon_of_valid hv ha hd hb hc hbc hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd h1 hab
    · exact ⟨h1, h2.symm⟩

private lemma pair_eq_of_mem_of_card_two {α : Type*} [DecidableEq α] {P : Finset α} {a : α}
    (hP : #P = 2) (ha : a ∈ P) : ∃ b, b ≠ a ∧ P = {a, b} := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < #P) a
  refine ⟨b, hba, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair hba.symm, hP]

private lemma no_two_plus_one_eq_three {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {z y : ZMod N} (hz : z ∈ A) (hy : y ∈ A) {Q : Finset (ZMod N)} (hQ : Q ∈ A.powersetCard 3) :
    2 * z + y ≠ ∑ x ∈ Q, x := by
  intro heq
  rw [Finset.mem_powersetCard] at hQ
  let P : Multiset (ZMod N) := z ::ₘ z ::ₘ y ::ₘ 0
  have hPmem : ∀ x ∈ P, x ∈ A := by
    intro x hx; simp [P] at hx; rcases hx with rfl | rfl <;> assumption
  have hmeq := multiset_eq_of_valid hv P hPmem Q hQ.1 (by simp [P, hQ.2])
    (by simp [P]; linear_combination heq)
  have hcnt := congrArg (Multiset.count z) hmeq
  have h2 : 2 ≤ P.count z := by simp [P]
  have h1 : Q.val.count z ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup z
  omega

private lemma no_two_plus_two_eq_four {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {z : ZMod N} (hz : z ∈ A) {P Q : Finset (ZMod N)}
    (hP : P ∈ A.powersetCard 2) (hQ : Q ∈ A.powersetCard 4) :
    2 * z + ∑ x ∈ P, x ≠ ∑ x ∈ Q, x := by
  intro heq
  rw [Finset.mem_powersetCard] at hP hQ
  let M : Multiset (ZMod N) := z ::ₘ z ::ₘ P.val
  have hMmem : ∀ x ∈ M, x ∈ A := by
    intro x hx; simp [M] at hx; rcases hx with rfl | hxP
    · exact hz
    · exact hP.1 hxP
  have hmeq := multiset_eq_of_valid hv M hMmem Q hQ.1 (by simp [M, hP.2, hQ.2])
    (by simp [M]; linear_combination heq)
  have hcnt := congrArg (Multiset.count z) hmeq
  have h2 : 2 ≤ M.count z := by simp [M]
  have h1 : Q.val.count z ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup z
  omega

private lemma no_two_plus_two_pair_eq_four {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {y1 y2 : ZMod N} (hy1 : y1 ∈ A) (hy2 : y2 ∈ A) {Q : Finset (ZMod N)}
    (hQ : Q ∈ A.powersetCard 4) :
    2 * y1 + 2 * y2 ≠ ∑ x ∈ Q, x := by
  intro heq
  rw [Finset.mem_powersetCard] at hQ
  let M : Multiset (ZMod N) := y1 ::ₘ y1 ::ₘ y2 ::ₘ y2 ::ₘ 0
  have hMmem : ∀ x ∈ M, x ∈ A := by
    intro x hx; simp [M] at hx; rcases hx with rfl | rfl <;> assumption
  have hmeq := multiset_eq_of_valid hv M hMmem Q hQ.1 (by simp [M, hQ.2])
    (by simp [M]; linear_combination heq)
  have hcnt := congrArg (Multiset.count y1) hmeq
  have h2 : 2 ≤ M.count y1 := by simp [M]
  have h1 : Q.val.count y1 ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup y1
  omega

private lemma no_four_mul_eq_four {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {z : ZMod N} (hz : z ∈ A) {Q : Finset (ZMod N)} (hQ : Q ∈ A.powersetCard 4) :
    4 * z ≠ ∑ x ∈ Q, x := by
  have := no_two_plus_two_pair_eq_four hv hz hz hQ
  intro h; exact this (by linear_combination h)

/-- If two pairs of 2-subsets of `A` have equal 4-sums and one side is disjoint, then the other
side is also disjoint and the two 4-unions coincide. -/
private lemma four_sum_eq_of_disjoint {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {P1 Q2 Q1 P2 : Finset (ZMod N)}
    (hP1 : P1 ∈ A.powersetCard 2) (hQ2 : Q2 ∈ A.powersetCard 2)
    (hQ1 : Q1 ∈ A.powersetCard 2) (hP2 : P2 ∈ A.powersetCard 2)
    (hdj : Disjoint P1 Q2)
    (hsum : ∑ x ∈ P1, x + ∑ x ∈ Q2, x = ∑ x ∈ Q1, x + ∑ x ∈ P2, x) :
    Disjoint Q1 P2 ∧ P1 ∪ Q2 = Q1 ∪ P2 := by
  classical
  rw [Finset.mem_powersetCard] at hP1 hQ2 hQ1 hP2
  let U := P1 ∪ Q2
  have hUsub : U ⊆ A := Finset.union_subset hP1.1 hQ2.1
  have hUcard : #U = 4 := by rw [Finset.card_union_of_disjoint hdj, hP1.2, hQ2.2]
  have hUsum : ∑ x ∈ U, x = ∑ x ∈ P1, x + ∑ x ∈ Q2, x := Finset.sum_union hdj
  let M : Multiset (ZMod N) := Q1.val + P2.val
  have hMmem : ∀ x ∈ M, x ∈ A := by
    intro x hx; rw [Multiset.mem_add] at hx
    rcases hx with hx | hx
    · exact hQ1.1 hx
    · exact hP2.1 hx
  have hmeq := multiset_eq_of_valid hv M hMmem U hUsub
    (by simp [M, hQ1.2, hP2.2, hUcard])
    (by simp [M, hUsum, hsum])
  have hnd : M.Nodup := hmeq ▸ U.nodup
  have hdj2 : Disjoint Q1 P2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hcnt := Multiset.nodup_iff_count_le_one.1 hnd x
    have h1 : 1 ≤ Q1.val.count x := Multiset.count_pos.2 hx1
    have h2 : 1 ≤ P2.val.count x := Multiset.count_pos.2 hx2
    have ha : M.count x = Q1.val.count x + P2.val.count x := Multiset.count_add x Q1.val P2.val
    omega
  refine ⟨hdj2, ?_⟩
  ext x
  have h1 : x ∈ U ↔ x ∈ U.val := Iff.rfl
  rw [h1, ← hmeq, Multiset.mem_add, Finset.mem_union]
  rfl

private lemma self_multiset_repr {N : ℕ} (A : Finset (ZMod N)) :
    ∀ x ∈ A, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = 1 ∧ P.sum = x := by
  intro x hx
  exact ⟨{x}, fun a ha => by rw [Multiset.mem_singleton.1 ha]; exact hx, by simp, by simp⟩

private lemma add_multiset_repr {N : ℕ} {A X Y : Finset (ZMod N)} {k1 k2 : ℕ}
    (hX : ∀ x ∈ X, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k1 ∧ P.sum = x)
    (hY : ∀ y ∈ Y, ∃ Q : Multiset (ZMod N), (∀ a ∈ Q, a ∈ A) ∧ Q.card = k2 ∧ Q.sum = y) :
    ∀ z ∈ X + Y, ∃ R : Multiset (ZMod N), (∀ a ∈ R, a ∈ A) ∧ R.card = k1 + k2 ∧ R.sum = z := by
  intro z hz
  rcases Finset.mem_add.1 hz with ⟨x, hx, y, hy, rfl⟩
  rcases hX x hx with ⟨P, hP, hPc, hPs⟩
  rcases hY y hy with ⟨Q, hQ, hQc, hQs⟩
  refine ⟨P + Q, ?_, by rw [Multiset.card_add, hPc, hQc], by rw [Multiset.sum_add, hPs, hQs]⟩
  intro a ha
  rw [Multiset.mem_add] at ha
  rcases ha with ha | ha
  · exact hP a ha
  · exact hQ a ha

private lemma complement_inter_le {N : ℕ} (hN : 0 < N) {A X Y : Finset (ZMod N)}
    (hv : IsValidMod A) {k1 k2 : ℕ} (hk : k1 + k2 = #A)
    (hX : ∀ x ∈ X, ∃ P : Multiset (ZMod N), (∀ a ∈ P, a ∈ A) ∧ P.card = k1 ∧ P.sum = x)
    (hY : ∀ y ∈ Y, ∃ Q : Multiset (ZMod N), (∀ a ∈ Q, a ∈ A) ∧ Q.card = k2 ∧ Q.sum = y) :
    #X + #Y ≤ N + (#A).choose k1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S := ∑ a ∈ A, a
  let Y' := Y.image (fun y => S - y)
  have hY'card : #Y' = #Y :=
    Finset.card_image_of_injective Y (fun a b hab => by linear_combination -hab)
  have huni : #(X ∪ Y') ≤ N := by
    calc #(X ∪ Y') ≤ Fintype.card (ZMod N) := Finset.card_le_univ _
      _ = N := ZMod.card N
  have hinter_sub : X ∩ Y' ⊆ (A.powersetCard k1).image (fun U => ∑ u ∈ U, u) := by
    intro x hx
    rcases Finset.mem_inter.1 hx with ⟨hxX, hxY'⟩
    rcases Finset.mem_image.1 hxY' with ⟨y, hyY, hyx⟩
    rcases hX x hxX with ⟨P, hP, hPc, hPs⟩
    rcases hY y hyY with ⟨Q, hQ, hQc, hQs⟩
    have hPQ : ∀ a ∈ P + Q, a ∈ A := by
      intro a ha; rw [Multiset.mem_add] at ha
      rcases ha with ha | ha
      · exact hP a ha
      · exact hQ a ha
    have hPQeq := multiset_eq_of_valid hv (P + Q) hPQ A (Finset.Subset.refl A)
      (by rw [Multiset.card_add, hPc, hQc, hk])
      (by rw [Multiset.sum_add, hPs, hQs]; linear_combination -hyx)
    have hPnd : P.Nodup := by
      have hPle : P ≤ A.val := by rw [← hPQeq]; exact Multiset.le_add_right P Q
      exact Multiset.nodup_of_le hPle A.nodup
    let U : Finset (ZMod N) := ⟨P, hPnd⟩
    have hUmem : U ∈ A.powersetCard k1 := by
      rw [Finset.mem_powersetCard]
      exact ⟨fun a ha => hP a ha, hPc⟩
    exact Finset.mem_image.2 ⟨U, hUmem, by rw [← finset_val_sum]; exact hPs⟩
  have hinter : #(X ∩ Y') ≤ (#A).choose k1 := by
    calc #(X ∩ Y') ≤ #((A.powersetCard k1).image (fun U => ∑ u ∈ U, u)) :=
          Finset.card_le_card hinter_sub
      _ = (#A).choose k1 := card_powersetCard_sum hv k1
  have hcu := Finset.card_union_add_card_inter X Y'
  omega

end Core

section UPairFour

private lemma pair_cross_properties {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {d : ZMod N} {P1 Q1 P2 Q2 : Finset (ZMod N)}
    (hP1 : P1 ∈ A.powersetCard 2) (hQ1 : Q1 ∈ A.powersetCard 2)
    (hP2 : P2 ∈ A.powersetCard 2) (hQ2 : Q2 ∈ A.powersetCard 2)
    (hdj1 : Disjoint P1 Q1) (hdj2 : Disjoint P2 Q2)
    (hs1 : ∑ x ∈ Q1, x - ∑ x ∈ P1, x = d)
    (hs2 : ∑ x ∈ Q2, x - ∑ x ∈ P2, x = d)
    (hne : (P1, Q1) ≠ (P2, Q2)) :
    P1 ≠ P2 ∧ Q1 ≠ Q2 ∧ ¬ Disjoint P1 Q2 ∧ ¬ Disjoint Q1 P2 ∧
    (Disjoint P1 P2 ∨ Disjoint Q1 Q2) := by
  classical
  have hP12 : P1 ≠ P2 := by
    intro h; subst h
    have hq : ∑ x ∈ Q1, x = ∑ x ∈ Q2, x := by linear_combination hs1 - hs2
    exact hne (Prod.ext rfl (subset_sum_inj hv 2 hQ1 hQ2 hq))
  have hQ12 : Q1 ≠ Q2 := by
    intro h; subst h
    have hp : ∑ x ∈ P1, x = ∑ x ∈ P2, x := by linear_combination hs2 - hs1
    exact hne (Prod.ext (subset_sum_inj hv 2 hP1 hP2 hp) rfl)
  have h4sum : ∑ x ∈ P1, x + ∑ x ∈ Q2, x = ∑ x ∈ Q1, x + ∑ x ∈ P2, x := by
    linear_combination hs2 - hs1
  have hcross1 : ¬ Disjoint P1 Q2 := by
    intro hd
    have ⟨_, heq⟩ := four_sum_eq_of_disjoint hv hP1 hQ2 hQ1 hP2 hd h4sum
    have hsub : P1 ⊆ P2 := by
      intro x hx
      have hxU : x ∈ Q1 ∪ P2 := heq ▸ Finset.mem_union_left Q2 hx
      rcases Finset.mem_union.1 hxU with hxq | hxp
      · exact absurd hxq (Finset.disjoint_left.1 hdj1 hx)
      · exact hxp
    have hpeq := Finset.eq_of_subset_of_card_le hsub
      (by rw [(Finset.mem_powersetCard.1 hP1).2, (Finset.mem_powersetCard.1 hP2).2])
    exact hP12 hpeq
  have hcross2 : ¬ Disjoint Q1 P2 := by
    intro hd
    have ⟨_, heq⟩ := four_sum_eq_of_disjoint hv hQ1 hP2 hP1 hQ2 hd h4sum.symm
    have hsub : Q1 ⊆ Q2 := by
      intro x hx
      have hxU : x ∈ P1 ∪ Q2 := heq ▸ Finset.mem_union_left P2 hx
      rcases Finset.mem_union.1 hxU with hxp | hxq
      · exact absurd hx (Finset.disjoint_left.1 hdj1 hxp)
      · exact hxq
    have hqeq := Finset.eq_of_subset_of_card_le hsub
      (by rw [(Finset.mem_powersetCard.1 hQ1).2, (Finset.mem_powersetCard.1 hQ2).2])
    exact hQ12 hqeq
  have hnoswap : Disjoint P1 P2 ∨ Disjoint Q1 Q2 := by
    by_contra h
    push Not at h
    rcases Finset.not_disjoint_iff.1 h.1 with ⟨a, ha1, ha2⟩
    rcases Finset.not_disjoint_iff.1 h.2 with ⟨u, hu1, hu2⟩
    obtain ⟨b, hba, hP1eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP1).2 ha1
    obtain ⟨c, hca, hP2eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP2).2 ha2
    obtain ⟨v, hvu, hQ1eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ1).2 hu1
    obtain ⟨w, hwu, hQ2eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ2).2 hu2
    have hcv : c = v := by
      rcases Finset.not_disjoint_iff.1 hcross2 with ⟨x, hxQ1, hxP2⟩
      rw [hQ1eq] at hxQ1; rw [hP2eq] at hxP2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxQ1 hxP2
      rcases hxQ1 with rfl | rfl
      · exact absurd (by rw [hP2eq]; simpa using hxP2) (Finset.disjoint_right.1 hdj2 hu2)
      · rcases hxP2 with rfl | rfl
        · exact absurd ha1 (Finset.disjoint_right.1 hdj1 (by rw [hQ1eq]; simp))
        · rfl
    have hbw : b = w := by
      rcases Finset.not_disjoint_iff.1 hcross1 with ⟨x, hxP1, hxQ2⟩
      rw [hP1eq] at hxP1; rw [hQ2eq] at hxQ2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxP1 hxQ2
      rcases hxP1 with rfl | rfl
      · exact absurd (by rw [hQ2eq]; simpa using hxQ2) (Finset.disjoint_left.1 hdj2 ha2)
      · rcases hxQ2 with rfl | rfl
        · exact absurd hu1 (Finset.disjoint_left.1 hdj1 (by rw [hP1eq]; simp))
        · rfl
    rw [hP1eq, hQ1eq, Finset.sum_pair hba.symm, Finset.sum_pair hvu.symm] at hs1
    rw [hP2eq, hQ2eq, Finset.sum_pair hca.symm, Finset.sum_pair hwu.symm] at hs2
    subst hcv; subst hbw
    have hbA : b ∈ A := (Finset.mem_powersetCard.1 hP1).1 (by rw [hP1eq]; simp)
    have hcA : c ∈ A := (Finset.mem_powersetCard.1 hP2).1 (by rw [hP2eq]; simp)
    have hbc : b = c := hinj2 hbA hcA (by linear_combination hs2 - hs1)
    subst hbc
    exact Finset.disjoint_left.1 hdj1 (show b ∈ P1 by rw [hP1eq]; simp) (by rw [hQ1eq]; simp)
  exact ⟨hP12, hQ12, hcross1, hcross2, hnoswap⟩

/-- If `2 * d = 0` and `d ≠ 0`, at most 2 ordered disjoint 2-subset pairs have difference `d`
(a single unordered pair `{P, Q}` and its reverse `(Q, P)`). -/
private lemma u_pair_le_two_of_two_mul_zero {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {d : ZMod N} (h2d : 2 * d = 0)
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ ∑ x ∈ p.2, x - ∑ x ∈ p.1, x = d) :
    #S ≤ 2 := by
  classical
  by_cases hempty : S = ∅
  · simp [hempty]
  obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.2 hempty
  have hsub : S ⊆ {p0, (p0.2, p0.1)} := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hneither
    push Not at hneither
    have h0 := hS p0 hp0
    have h1 := hS p hp
    have hci := pair_cross_properties hv hinj2 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
      h0.2.2.2 h1.2.2.2 hneither.1.symm
    have hsum_same : ∑ x ∈ p0.1, x + ∑ x ∈ p.1, x = ∑ x ∈ p0.2, x + ∑ x ∈ p.2, x := by
      linear_combination -h0.2.2.2 - h1.2.2.2 - h2d
    have hndP : ¬ Disjoint p0.1 p.1 := by
      intro hd
      have ⟨_, heq⟩ := four_sum_eq_of_disjoint hv h0.1 h1.1 h0.2.1 h1.2.1 hd hsum_same
      have hsub1 : p0.1 ⊆ p.2 := by
        intro x hx
        have hxU : x ∈ p0.2 ∪ p.2 := heq ▸ Finset.mem_union_left p.1 hx
        rcases Finset.mem_union.1 hxU with hxq | hxp
        · exact absurd hxq (Finset.disjoint_left.1 h0.2.2.1 hx)
        · exact hxp
      have heq1 : p0.1 = p.2 := Finset.eq_of_subset_of_card_le hsub1
        (by rw [(Finset.mem_powersetCard.1 h0.1).2, (Finset.mem_powersetCard.1 h1.2.1).2])
      have hsum2 : ∑ x ∈ p.1, x = ∑ x ∈ p0.2, x := by
        rw [← heq1] at hsum_same; linear_combination hsum_same
      have heq2 : p.1 = p0.2 := subset_sum_inj hv 2 h1.1 h0.2.1 hsum2
      exact hneither.2 (Prod.ext heq2 heq1.symm)
    have hndQ : ¬ Disjoint p0.2 p.2 := by
      intro hd
      have ⟨_, heq⟩ := four_sum_eq_of_disjoint hv h0.2.1 h1.2.1 h0.1 h1.1 hd hsum_same.symm
      have hsub1 : p0.2 ⊆ p.1 := by
        intro x hx
        have hxU : x ∈ p0.1 ∪ p.1 := heq ▸ Finset.mem_union_left p.2 hx
        rcases Finset.mem_union.1 hxU with hxp | hxq
        · exact absurd hx (Finset.disjoint_left.1 h0.2.2.1 hxp)
        · exact hxq
      have heq1 : p0.2 = p.1 := Finset.eq_of_subset_of_card_le hsub1
        (by rw [(Finset.mem_powersetCard.1 h0.2.1).2, (Finset.mem_powersetCard.1 h1.1).2])
      have hsum2 : ∑ x ∈ p.2, x = ∑ x ∈ p0.1, x := by
        rw [← heq1] at hsum_same; linear_combination -hsum_same
      have heq2 : p.2 = p0.1 := subset_sum_inj hv 2 h1.2.1 h0.1 hsum2
      exact hneither.2 (Prod.ext heq1.symm heq2)
    rcases hci.2.2.2.2 with hdP | hdQ
    · exact hndP hdP
    · exact hndQ hdQ
  calc #S ≤ #({p0, (p0.2, p0.1)} : Finset _) := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- Unconditional 4-pair bound for antipodal-free valid sets (no odd-modulus assumption!). -/
private lemma u_pair_le_four {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {d : ZMod N}
    (S : Finset (Finset (ZMod N) × Finset (ZMod N)))
    (hS : ∀ p ∈ S, p.1 ∈ A.powersetCard 2 ∧ p.2 ∈ A.powersetCard 2 ∧
      Disjoint p.1 p.2 ∧ ∑ x ∈ p.2, x - ∑ x ∈ p.1, x = d) :
    #S ≤ 4 := by
  classical
  by_cases h2d : 2 * d = 0
  · exact le_trans (u_pair_le_two_of_two_mul_zero hv hinj2 h2d S hS) (by decide)
  by_contra hgt
  have h5 : 5 ≤ #S := by omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.1 (by omega : 0 < #S)
  have h0 := hS p0 hp0
  obtain ⟨a, ha0⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 h0.1).2]; omega)
  obtain ⟨b, hba, hP0eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 h0.1).2 ha0
  obtain ⟨u, hu0⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 h0.2.1).2]; omega)
  obtain ⟨v, hvu, hQ0eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 h0.2.1).2 hu0
  have haA : a ∈ A := (Finset.mem_powersetCard.1 h0.1).1 ha0
  have hbA : b ∈ A := (Finset.mem_powersetCard.1 h0.1).1 (by rw [hP0eq]; simp)
  have huA : u ∈ A := (Finset.mem_powersetCard.1 h0.2.1).1 hu0
  have hvA : v ∈ A := (Finset.mem_powersetCard.1 h0.2.1).1 (by rw [hQ0eq]; simp)
  have hau : a ≠ u := fun h => Finset.disjoint_left.1 h0.2.2.1 ha0 (h ▸ hu0)
  have hav : a ≠ v := fun h => Finset.disjoint_left.1 h0.2.2.1 ha0 (by rw [h, hQ0eq]; simp)
  have hbu : b ≠ u := fun h => Finset.disjoint_left.1 h0.2.2.1 (by rw [hP0eq]; simp) (h ▸ hu0)
  have hbv : b ≠ v := fun h => Finset.disjoint_left.1 h0.2.2.1 (show b ∈ p0.1 by rw [hP0eq]; simp) (by rw [h, hQ0eq]; simp)
  let S' := S.erase p0
  have hS'card : 4 ≤ #S' := by rw [Finset.card_erase_of_mem hp0]; omega
  let SA := S'.filter fun p => ¬ Disjoint p.1 p0.1
  let SB := S'.filter fun p => Disjoint p.1 p0.1 ∧ ¬ Disjoint p.2 p0.2
  let SC := S'.filter fun p => Disjoint p.1 p0.1 ∧ Disjoint p.2 p0.2
  have hS'part : #SA + #SB + #SC = #S' := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S') (fun p => ¬ Disjoint p.1 p0.1)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := S'.filter fun p => Disjoint p.1 p0.1) (fun p => ¬ Disjoint p.2 p0.2)
    have e1 : (S'.filter fun p => ¬ ¬ Disjoint p.1 p0.1) = S'.filter fun p => Disjoint p.1 p0.1 :=
      Finset.filter_congr fun _ _ => not_not
    have e2 : ((S'.filter fun p => Disjoint p.1 p0.1).filter fun p => ¬ Disjoint p.2 p0.2) = SB := by
      ext p; simp [SB, and_assoc]
    have e3 : ((S'.filter fun p => Disjoint p.1 p0.1).filter fun p => ¬ ¬ Disjoint p.2 p0.2) = SC := by
      ext p; simp [SC, and_assoc]
    change #SA + #(S'.filter fun p => ¬ ¬ Disjoint p.1 p0.1) = #S' at h1
    rw [e1] at h1; rw [e2, e3] at h2; omega
  -- Helper: every p ∈ S' has cross-intersections with p0 and cannot equal (p0.2, p0.1)
  have hci0 : ∀ p ∈ S', p.1 ≠ p0.1 ∧ p.2 ≠ p0.2 ∧ ¬ Disjoint p0.1 p.2 ∧ ¬ Disjoint p0.2 p.1 ∧
      (Disjoint p0.1 p.1 ∨ Disjoint p0.2 p.2) := by
    intro p hp
    have hne : p0 ≠ p := (Finset.mem_erase.1 hp).1.symm
    have h1 := hS p (Finset.mem_erase.1 hp).2
    have h := pair_cross_properties hv hinj2 h0.1 h0.2.1 h1.1 h1.2.1 h0.2.2.1 h1.2.2.1
      h0.2.2.2 h1.2.2.2 hne
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  -- Shape of p ∈ SA: p.1 = {ap, up} (ap ∈ P0, up ∈ Q0), p.2 = {bp, xp} (bp ∈ P0 \ {ap}, xp ∉ P0 ∪ Q0)
  have hSA_shape : ∀ p ∈ SA,
      ∃ ap bp up xp, (ap = a ∧ bp = b ∨ ap = b ∧ bp = a) ∧ (up = u ∨ up = v) ∧
        xp ∉ p0.1 ∧ xp ∉ p0.2 ∧ p.1 = {ap, up} ∧ p.2 = {bp, xp} := by
    intro p hp
    have hpS' := (Finset.mem_filter.1 hp).1
    have hndP : ¬ Disjoint p.1 p0.1 := (Finset.mem_filter.1 hp).2
    have h1 := hS p (Finset.mem_erase.1 hpS').2
    have hc := hci0 p hpS'
    have hdjQ : Disjoint p.2 p0.2 := (hc.2.2.2.2.resolve_left (fun h => hndP h.symm)).symm
    rcases Finset.not_disjoint_iff.1 hndP with ⟨ap, hap1, hap0⟩
    rcases Finset.not_disjoint_iff.1 hc.2.2.2.1 with ⟨up, hup0, hup1⟩
    have hap_ne_up : ap ≠ up := fun h => Finset.disjoint_left.1 h0.2.2.1 hap0 (h ▸ hup0)
    have hp1eq : p.1 = {ap, up} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair hap_ne_up, (Finset.mem_powersetCard.1 h1.1).2]
    rcases Finset.not_disjoint_iff.1 hc.2.2.1 with ⟨bp, hbp0, hbp2⟩
    have hbp_ne_ap : bp ≠ ap := fun h => Finset.disjoint_left.1 h1.2.2.1 hap1 (h ▸ hbp2)
    obtain ⟨xp, hxp_ne, hp2eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 h1.2.1).2 hbp2
    have hxpP0 : xp ∉ p0.1 := by
      rw [hP0eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [hP0eq] at hap0 hbp0; simp only [Finset.mem_insert, Finset.mem_singleton] at hap0 hbp0
      rintro (rfl | rfl)
      · rcases hap0 with rfl | rfl
        · exact Finset.disjoint_left.1 h1.2.2.1 hap1 (by rw [hp2eq]; simp)
        · rcases hbp0 with rfl | rfl
          · exact hxp_ne rfl
          · exact hbp_ne_ap rfl
      · rcases hap0 with rfl | rfl
        · rcases hbp0 with rfl | rfl
          · exact hbp_ne_ap rfl
          · exact hxp_ne rfl
        · exact Finset.disjoint_left.1 h1.2.2.1 hap1 (by rw [hp2eq]; simp)
    have hxpQ0 : xp ∉ p0.2 := Finset.disjoint_left.1 hdjQ (by rw [hp2eq]; simp)
    refine ⟨ap, bp, up, xp, ?_, ?_, hxpP0, hxpQ0, hp1eq, hp2eq⟩
    · rw [hP0eq] at hap0 hbp0; simp only [Finset.mem_insert, Finset.mem_singleton] at hap0 hbp0
      rcases hap0 with rfl | rfl <;> rcases hbp0 with rfl | rfl
      · exact absurd rfl hbp_ne_ap
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hbp_ne_ap
    · rw [hQ0eq] at hup0; simpa using hup0
  -- Shape of q ∈ SB: q.2 = {aq, uq} (aq ∈ P0, uq ∈ Q0), q.1 = {vq, yq} (vq ∈ Q0 \ {uq}, yq ∉ P0 ∪ Q0)
  have hSB_shape : ∀ q ∈ SB,
      ∃ aq uq vq yq, (aq = a ∨ aq = b) ∧ (uq = u ∧ vq = v ∨ uq = v ∧ vq = u) ∧
        yq ∉ p0.1 ∧ yq ∉ p0.2 ∧ q.1 = {vq, yq} ∧ q.2 = {aq, uq} := by
    intro q hq
    have hqS' := (Finset.mem_filter.1 hq).1
    have hdjP : Disjoint q.1 p0.1 := (Finset.mem_filter.1 hq).2.1
    have hndQ : ¬ Disjoint q.2 p0.2 := (Finset.mem_filter.1 hq).2.2
    have h1 := hS q (Finset.mem_erase.1 hqS').2
    have hc := hci0 q hqS'
    rcases Finset.not_disjoint_iff.1 hc.2.2.1 with ⟨aq, haq0, haq2⟩
    rcases Finset.not_disjoint_iff.1 hndQ with ⟨uq, huq2, huq0⟩
    have haq_ne_uq : aq ≠ uq := fun h => Finset.disjoint_left.1 h0.2.2.1 haq0 (h ▸ huq0)
    have hq2eq : q.2 = {aq, uq} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · rw [Finset.card_pair haq_ne_uq, (Finset.mem_powersetCard.1 h1.2.1).2]
    rcases Finset.not_disjoint_iff.1 hc.2.2.2.1 with ⟨vq, hvq0, hvq1⟩
    have hvq_ne_uq : vq ≠ uq := fun h => Finset.disjoint_right.1 h1.2.2.1 huq2 (h ▸ hvq1)
    obtain ⟨yq, hyq_ne, hq1eq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 h1.1).2 hvq1
    have hyqQ0 : yq ∉ p0.2 := by
      rw [hQ0eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [hQ0eq] at huq0 hvq0; simp only [Finset.mem_insert, Finset.mem_singleton] at huq0 hvq0
      rintro (rfl | rfl)
      · rcases huq0 with rfl | rfl
        · exact Finset.disjoint_right.1 h1.2.2.1 huq2 (by rw [hq1eq]; simp)
        · rcases hvq0 with rfl | rfl
          · exact hyq_ne rfl
          · exact hvq_ne_uq rfl
      · rcases huq0 with rfl | rfl
        · rcases hvq0 with rfl | rfl
          · exact hvq_ne_uq rfl
          · exact hyq_ne rfl
        · exact Finset.disjoint_right.1 h1.2.2.1 huq2 (by rw [hq1eq]; simp)
    have hyqP0 : yq ∉ p0.1 := Finset.disjoint_left.1 hdjP (by rw [hq1eq]; simp)
    refine ⟨aq, uq, vq, yq, ?_, ?_, hyqP0, hyqQ0, hq1eq, hq2eq⟩
    · rw [hP0eq] at haq0; simpa using haq0
    · rw [hQ0eq] at huq0 hvq0; simp only [Finset.mem_insert, Finset.mem_singleton] at huq0 hvq0
      rcases huq0 with rfl | rfl <;> rcases hvq0 with rfl | rfl
      · exact absurd rfl hvq_ne_uq
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hvq_ne_uq
  -- #SA ≤ 2: at most one with a ∈ p.1 and at most one with b ∈ p.1
  have hSA_uniq : ∀ p1 ∈ SA, ∀ p2 ∈ SA, p1 ≠ p2 → (a ∈ p1.1 ∧ b ∈ p2.1) ∨ (b ∈ p1.1 ∧ a ∈ p2.1) := by
    intro p1 hp1 p2 hp2 hne
    obtain ⟨a1, b1, u1, x1, hab1, _, _, _, hp11, hp12⟩ := hSA_shape p1 hp1
    obtain ⟨a2, b2, u2, x2, hab2, _, _, _, hp21, hp22⟩ := hSA_shape p2 hp2
    have h1 := hS p1 (Finset.mem_erase.1 (Finset.mem_filter.1 hp1).1).2
    have h2 := hS p2 (Finset.mem_erase.1 (Finset.mem_filter.1 hp2).1).2
    have hci := pair_cross_properties hv hinj2 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
      h1.2.2.2 h2.2.2.2 hne
    rcases hab1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hab2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · rw [ha1] at hp11; rw [hb1] at hp12; rw [ha2] at hp21; rw [hb2] at hp22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact Finset.disjoint_left.1 hd (show a ∈ p1.1 by rw [hp11]; simp) (by rw [hp21]; simp)
      · exact Finset.disjoint_left.1 hd (show b ∈ p1.2 by rw [hp12]; simp) (by rw [hp22]; simp)
    · rw [ha1] at hp11; rw [ha2] at hp21
      exact Or.inl ⟨by rw [hp11]; simp, by rw [hp21]; simp⟩
    · rw [ha1] at hp11; rw [ha2] at hp21
      exact Or.inr ⟨by rw [hp11]; simp, by rw [hp21]; simp⟩
    · rw [ha1] at hp11; rw [hb1] at hp12; rw [ha2] at hp21; rw [hb2] at hp22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact Finset.disjoint_left.1 hd (show b ∈ p1.1 by rw [hp11]; simp) (by rw [hp21]; simp)
      · exact Finset.disjoint_left.1 hd (show a ∈ p1.2 by rw [hp12]; simp) (by rw [hp22]; simp)
  have hSA_le2 : #SA ≤ 2 := by
    by_contra h
    obtain ⟨p1, hp1, p2, hp2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SA)
    obtain ⟨p3, hp3⟩ := Finset.card_pos.1 (by
      have : #((SA.erase p1).erase p2) = #SA - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, hp2⟩),
          Finset.card_erase_of_mem hp1]; omega
      omega : 0 < #((SA.erase p1).erase p2))
    have h32 : p3 ≠ p2 := (Finset.mem_erase.1 hp3).1
    have h31 : p3 ≠ p1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).1
    have hp3S : p3 ∈ SA := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).2
    have h12' := hSA_uniq p1 hp1 p2 hp2 h12
    have h13' := hSA_uniq p1 hp1 p3 hp3S h31.symm
    have h23' := hSA_uniq p2 hp2 p3 hp3S h32.symm
    obtain ⟨a1, b1, _, _, hab1, _, _, _, hp11, _⟩ := hSA_shape p1 hp1
    obtain ⟨a2, b2, _, _, hab2, _, _, _, hp21, _⟩ := hSA_shape p2 hp2
    obtain ⟨a3, b3, _, _, hab3, _, _, _, hp31, _⟩ := hSA_shape p3 hp3S
    have hnotab : ∀ p ∈ SA, ¬ (a ∈ p.1 ∧ b ∈ p.1) := by
      intro p hp ⟨ha, hb⟩
      obtain ⟨ap, bp, up, _, habp, hup, _, _, hp1', _⟩ := hSA_shape p hp
      rw [hp1'] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases habp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hup with rfl | rfl
      · rcases hb with h | h; exact hba h; exact hbu h
      · rcases hb with h | h; exact hba h; exact hbv h
      · rcases ha with h | h; exact hba h.symm; exact hau h
      · rcases ha with h | h; exact hba h.symm; exact hav h
    rcases h12' with ⟨h1a, h2b⟩ | ⟨h1b, h2a⟩
    · rcases h13' with ⟨_, h3b⟩ | ⟨h1b, _⟩
      · rcases h23' with ⟨h2a, _⟩ | ⟨_, h3a⟩
        · exact hnotab p2 hp2 ⟨h2a, h2b⟩
        · exact hnotab p3 hp3S ⟨h3a, h3b⟩
      · exact hnotab p1 hp1 ⟨h1a, h1b⟩
    · rcases h13' with ⟨h1a, _⟩ | ⟨_, h3a⟩
      · exact hnotab p1 hp1 ⟨h1a, h1b⟩
      · rcases h23' with ⟨_, h3b⟩ | ⟨h2b, _⟩
        · exact hnotab p3 hp3S ⟨h3a, h3b⟩
        · exact hnotab p2 hp2 ⟨h2a, h2b⟩
  -- #SB ≤ 2: exact mirror of #SA ≤ 2
  have hSB_uniq : ∀ q1 ∈ SB, ∀ q2 ∈ SB, q1 ≠ q2 → (u ∈ q1.2 ∧ v ∈ q2.2) ∨ (v ∈ q1.2 ∧ u ∈ q2.2) := by
    intro q1 hq1 q2 hq2 hne
    obtain ⟨a1, u1, v1, y1, _, huv1, _, _, hq11, hq12⟩ := hSB_shape q1 hq1
    obtain ⟨a2, u2, v2, y2, _, huv2, _, _, hq21, hq22⟩ := hSB_shape q2 hq2
    have h1 := hS q1 (Finset.mem_erase.1 (Finset.mem_filter.1 hq1).1).2
    have h2 := hS q2 (Finset.mem_erase.1 (Finset.mem_filter.1 hq2).1).2
    have hci := pair_cross_properties hv hinj2 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
      h1.2.2.2 h2.2.2.2 hne
    rcases huv1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases huv2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
    · rw [hv1] at hq11; rw [hu1] at hq12; rw [hv2] at hq21; rw [hu2] at hq22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact Finset.disjoint_left.1 hd (show v ∈ q1.1 by rw [hq11]; simp) (by rw [hq21]; simp)
      · exact Finset.disjoint_left.1 hd (show u ∈ q1.2 by rw [hq12]; simp) (by rw [hq22]; simp)
    · rw [hu1] at hq12; rw [hu2] at hq22
      exact Or.inl ⟨by rw [hq12]; simp, by rw [hq22]; simp⟩
    · rw [hu1] at hq12; rw [hu2] at hq22
      exact Or.inr ⟨by rw [hq12]; simp, by rw [hq22]; simp⟩
    · rw [hv1] at hq11; rw [hu1] at hq12; rw [hv2] at hq21; rw [hu2] at hq22
      exfalso; rcases hci.2.2.2.2 with hd | hd
      · exact Finset.disjoint_left.1 hd (show u ∈ q1.1 by rw [hq11]; simp) (by rw [hq21]; simp)
      · exact Finset.disjoint_left.1 hd (show v ∈ q1.2 by rw [hq12]; simp) (by rw [hq22]; simp)
  have hSB_le2 : #SB ≤ 2 := by
    by_contra h
    obtain ⟨q1, hq1, q2, hq2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SB)
    obtain ⟨q3, hq3⟩ := Finset.card_pos.1 (by
      have : #((SB.erase q1).erase q2) = #SB - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, hq2⟩),
          Finset.card_erase_of_mem hq1]; omega
      omega : 0 < #((SB.erase q1).erase q2))
    have h32 : q3 ≠ q2 := (Finset.mem_erase.1 hq3).1
    have h31 : q3 ≠ q1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hq3).2).1
    have hq3S : q3 ∈ SB := (Finset.mem_erase.1 (Finset.mem_erase.1 hq3).2).2
    have h12' := hSB_uniq q1 hq1 q2 hq2 h12
    have h13' := hSB_uniq q1 hq1 q3 hq3S h31.symm
    have h23' := hSB_uniq q2 hq2 q3 hq3S h32.symm
    have hnotuv : ∀ q ∈ SB, ¬ (u ∈ q.2 ∧ v ∈ q.2) := by
      intro q hq ⟨hu, hvv⟩
      obtain ⟨aq, uq, _, _, haq, huvq, _, _, _, hq2'⟩ := hSB_shape q hq
      rw [hq2'] at hu hvv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hvv
      rcases huvq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases haq with rfl | rfl
      · rcases hvv with h | h; exact hav h.symm; exact hvu h
      · rcases hvv with h | h; exact hbv h.symm; exact hvu h
      · rcases hu with h | h; exact hau h.symm; exact hvu h.symm
      · rcases hu with h | h; exact hbu h.symm; exact hvu h.symm
    rcases h12' with ⟨h1u, h2v⟩ | ⟨h1v, h2u⟩
    · rcases h13' with ⟨_, h3v⟩ | ⟨h1v, _⟩
      · rcases h23' with ⟨h2u, _⟩ | ⟨_, h3u⟩
        · exact hnotuv q2 hq2 ⟨h2u, h2v⟩
        · exact hnotuv q3 hq3S ⟨h3u, h3v⟩
      · exact hnotuv q1 hq1 ⟨h1u, h1v⟩
    · rcases h13' with ⟨h1u, _⟩ | ⟨_, h3u⟩
      · exact hnotuv q1 hq1 ⟨h1u, h1v⟩
      · rcases h23' with ⟨_, h3v⟩ | ⟨h2v, _⟩
        · exact hnotuv q3 hq3S ⟨h3u, h3v⟩
        · exact hnotuv q2 hq2 ⟨h2u, h2v⟩
  -- Shape of two distinct elements in SC: forces unique outside elements swapped!
  have hSC_pair : ∀ c1 ∈ SC, ∀ c2 ∈ SC, c1 ≠ c2 →
      ∃ u1 a1 u2 a2 z1 z2, u1 ∈ p0.2 ∧ u2 ∈ p0.2 ∧ a1 ∈ p0.1 ∧ a2 ∈ p0.1 ∧
        z1 ∉ p0.1 ∧ z1 ∉ p0.2 ∧ z2 ∉ p0.1 ∧ z2 ∉ p0.2 ∧ z1 ≠ z2 ∧
        c1.1 = {u1, z1} ∧ c1.2 = {a1, z2} ∧ c2.1 = {u2, z2} ∧ c2.2 = {a2, z1} := by
    intro c1 hc1 c2 hc2 h12
    have hc1S' := (Finset.mem_filter.1 hc1).1
    have hc2S' := (Finset.mem_filter.1 hc2).1
    have hdj1P : Disjoint c1.1 p0.1 := (Finset.mem_filter.1 hc1).2.1
    have hdj1Q : Disjoint c1.2 p0.2 := (Finset.mem_filter.1 hc1).2.2
    have hdj2P : Disjoint c2.1 p0.1 := (Finset.mem_filter.1 hc2).2.1
    have hdj2Q : Disjoint c2.2 p0.2 := (Finset.mem_filter.1 hc2).2.2
    have h1 := hS c1 (Finset.mem_erase.1 hc1S').2
    have h2 := hS c2 (Finset.mem_erase.1 hc2S').2
    have hci12 := pair_cross_properties hv hinj2 h1.1 h1.2.1 h2.1 h2.2.1 h1.2.2.1 h2.2.2.1
      h1.2.2.2 h2.2.2.2 h12
    rcases Finset.not_disjoint_iff.1 (hci0 c1 hc1S').2.2.2.1 with ⟨u1, hu10, hu1c⟩
    rcases Finset.not_disjoint_iff.1 (hci0 c1 hc1S').2.2.1 with ⟨a1, ha10, ha1c⟩
    rcases Finset.not_disjoint_iff.1 (hci0 c2 hc2S').2.2.2.1 with ⟨u2, hu20, hu2c⟩
    rcases Finset.not_disjoint_iff.1 (hci0 c2 hc2S').2.2.1 with ⟨a2, ha20, ha2c⟩
    rcases Finset.not_disjoint_iff.1 hci12.2.2.1 with ⟨z1, hz1c1, hz1c2⟩
    rcases Finset.not_disjoint_iff.1 hci12.2.2.2.1 with ⟨z2, hz2c1, hz2c2⟩
    have hz1P : z1 ∉ p0.1 := Finset.disjoint_left.1 hdj1P hz1c1
    have hz1Q : z1 ∉ p0.2 := Finset.disjoint_left.1 hdj2Q hz1c2
    have hz2P : z2 ∉ p0.1 := Finset.disjoint_left.1 hdj2P hz2c2
    have hz2Q : z2 ∉ p0.2 := Finset.disjoint_left.1 hdj1Q hz2c1
    have hz12 : z1 ≠ z2 := fun h => Finset.disjoint_left.1 h1.2.2.1 hz1c1 (h ▸ hz2c1)
    have mk2 : ∀ {P : Finset (ZMod N)} {x y : ZMod N}, #P = 2 → x ∈ P → y ∈ P → x ≠ y → P = {x, y} := by
      intro P x y hP hx hy hxy
      symm; apply Finset.eq_of_subset_of_card_le
      · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
      · rw [Finset.card_pair hxy, hP]
    refine ⟨u1, a1, u2, a2, z1, z2, hu10, hu20, ha10, ha20, hz1P, hz1Q, hz2P, hz2Q, hz12, ?_, ?_, ?_, ?_⟩
    · exact mk2 (Finset.mem_powersetCard.1 h1.1).2 hu1c hz1c1 (fun h => hz1Q (h ▸ hu10))
    · exact mk2 (Finset.mem_powersetCard.1 h1.2.1).2 ha1c hz2c1 (fun h => hz2P (h ▸ ha10))
    · exact mk2 (Finset.mem_powersetCard.1 h2.1).2 hu2c hz2c2 (fun h => hz2Q (h ▸ hu20))
    · exact mk2 (Finset.mem_powersetCard.1 h2.2.1).2 ha2c hz1c2 (fun h => hz1P (h ▸ ha20))
  -- #SC ≤ 2
  have hSC_le2 : #SC ≤ 2 := by
    by_contra h
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SC)
    obtain ⟨c3, hc3⟩ := Finset.card_pos.1 (by
      have : #((SC.erase c1).erase c2) = #SC - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, hc2⟩),
          Finset.card_erase_of_mem hc1]; omega
      omega : 0 < #((SC.erase c1).erase c2))
    have h32 : c3 ≠ c2 := (Finset.mem_erase.1 hc3).1
    have h31 : c3 ≠ c1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hc3).2).1
    have hc3S : c3 ∈ SC := (Finset.mem_erase.1 (Finset.mem_erase.1 hc3).2).2
    obtain ⟨u1, a1, u2, a2, z1, z2, hu1, hu2, ha1, ha2, hz1P, hz1Q, hz2P, hz2Q, hz12,
      hc11, hc12, hc21, hc22⟩ := hSC_pair c1 hc1 c2 hc2 h12
    have h1 := hS c1 (Finset.mem_erase.1 (Finset.mem_filter.1 hc1).1).2
    have h2 := hS c2 (Finset.mem_erase.1 (Finset.mem_filter.1 hc2).1).2
    have h3 := hS c3 (Finset.mem_erase.1 (Finset.mem_filter.1 hc3S).1).2
    have hdj3P : Disjoint c3.1 p0.1 := (Finset.mem_filter.1 hc3S).2.1
    have hdj3Q : Disjoint c3.2 p0.2 := (Finset.mem_filter.1 hc3S).2.2
    have hci13 := pair_cross_properties hv hinj2 h1.1 h1.2.1 h3.1 h3.2.1 h1.2.2.1 h3.2.2.1
      h1.2.2.2 h3.2.2.2 h31.symm
    have hci23 := pair_cross_properties hv hinj2 h2.1 h2.2.1 h3.1 h3.2.1 h2.2.2.1 h3.2.2.1
      h2.2.2.2 h3.2.2.2 h32.symm
    -- z1 ∈ c3.2 (from ¬ Disjoint c1.1 c3.2) and z2 ∈ c3.1 (from ¬ Disjoint c1.2 c3.1)
    have hz1_c32 : z1 ∈ c3.2 := by
      rcases Finset.not_disjoint_iff.1 hci13.2.2.1 with ⟨x, hx1, hx3⟩
      rw [hc11] at hx1; simp at hx1
      rcases hx1 with rfl | rfl
      · exact absurd hu1 (Finset.disjoint_left.1 hdj3Q hx3)
      · exact hx3
    have hz2_c32 : z2 ∈ c3.2 := by
      rcases Finset.not_disjoint_iff.1 hci23.2.2.1 with ⟨x, hx2, hx3⟩
      rw [hc21] at hx2; simp at hx2
      rcases hx2 with rfl | rfl
      · exact absurd hu2 (Finset.disjoint_left.1 hdj3Q hx3)
      · exact hx3
    have hz2_c31 : z2 ∈ c3.1 := by
      rcases Finset.not_disjoint_iff.1 hci13.2.2.2.1 with ⟨x, hx1, hx3⟩
      rw [hc12] at hx1; simp at hx1
      rcases hx1 with rfl | rfl
      · exact absurd ha1 (Finset.disjoint_left.1 hdj3P hx3)
      · exact hx3
    exact Finset.disjoint_left.1 h3.2.2.1 hz2_c31 hz2_c32
  -- #SC ≥ 2 → #SA = 0
  have hSC2_noSA : 2 ≤ #SC → #SA = 0 := by
    intro hsc2
    by_contra hne0
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SC)
    obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < #SA)
    obtain ⟨u1, a1, u2, a2, z1, z2, hu1, hu2, _, _, _, _, _, _, hz12,
      hc11, _, hc21, _⟩ := hSC_pair c1 hc1 c2 hc2 h12
    obtain ⟨ap, bp, up, xp, habp, _, _, hxpQ, _, hp2eq⟩ := hSA_shape p hp
    have hbp0 : bp ∈ p0.1 := by
      rw [hP0eq]; rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have h1 := hS c1 (Finset.mem_erase.1 (Finset.mem_filter.1 hc1).1).2
    have h2 := hS c2 (Finset.mem_erase.1 (Finset.mem_filter.1 hc2).1).2
    have hpS := hS p (Finset.mem_erase.1 (Finset.mem_filter.1 hp).1).2
    have hne1' : c1 ≠ p := by
      intro h; subst h; exact (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hc1).2.1
    have hne2' : c2 ≠ p := by
      intro h; subst h; exact (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hc2).2.1
    have hci1p := pair_cross_properties hv hinj2 h1.1 h1.2.1 hpS.1 hpS.2.1 h1.2.2.1 hpS.2.2.1
      h1.2.2.2 hpS.2.2.2 hne1'
    have hci2p := pair_cross_properties hv hinj2 h2.1 h2.2.1 hpS.1 hpS.2.1 h2.2.2.1 hpS.2.2.1
      h2.2.2.2 hpS.2.2.2 hne2'
    have hxz1 : xp = z1 := by
      rcases Finset.not_disjoint_iff.1 hci1p.2.2.1 with ⟨x, hx1, hxp⟩
      rw [hc11] at hx1; rw [hp2eq] at hxp; simp at hx1 hxp
      rcases hx1 with rfl | rfl
      · rcases hxp with rfl | rfl
        · exact absurd hu1 (Finset.disjoint_left.1 h0.2.2.1 hbp0)
        · exact absurd hu1 hxpQ
      · rcases hxp with rfl | rfl
        · exact absurd hbp0 (Finset.disjoint_left.1 (Finset.mem_filter.1 hc1).2.1 (by rw [hc11]; simp))
        · exact rfl
    have hxz2 : xp = z2 := by
      rcases Finset.not_disjoint_iff.1 hci2p.2.2.1 with ⟨x, hx2, hxp⟩
      rw [hc21] at hx2; rw [hp2eq] at hxp; simp at hx2 hxp
      rcases hx2 with rfl | rfl
      · rcases hxp with rfl | rfl
        · exact absurd hu2 (Finset.disjoint_left.1 h0.2.2.1 hbp0)
        · exact absurd hu2 hxpQ
      · rcases hxp with rfl | rfl
        · exact absurd hbp0 (Finset.disjoint_left.1 (Finset.mem_filter.1 hc2).2.1 (by rw [hc21]; simp))
        · exact rfl
    exact hz12 (hxz1.symm.trans hxz2)
  -- #SC ≥ 2 → #SB = 0
  have hSC2_noSB : 2 ≤ #SC → #SB = 0 := by
    intro hsc2
    by_contra hne0
    obtain ⟨c1, hc1, c2, hc2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SC)
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (by omega : 0 < #SB)
    obtain ⟨_, a1, _, a2, z1, z2, _, _, ha1, ha2, _, _, _, _, hz12,
      _, hc12, _, hc22⟩ := hSC_pair c1 hc1 c2 hc2 h12
    obtain ⟨_, _, vq, yq, _, huvq, hyqP, _, hq1eq, _⟩ := hSB_shape q hq
    have hvq0 : vq ∈ p0.2 := by
      rw [hQ0eq]; rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have h1 := hS c1 (Finset.mem_erase.1 (Finset.mem_filter.1 hc1).1).2
    have h2 := hS c2 (Finset.mem_erase.1 (Finset.mem_filter.1 hc2).1).2
    have hqS := hS q (Finset.mem_erase.1 (Finset.mem_filter.1 hq).1).2
    have hne1' : c1 ≠ q := by
      intro h; subst h; exact (Finset.mem_filter.1 hq).2.2 (Finset.mem_filter.1 hc1).2.2
    have hne2' : c2 ≠ q := by
      intro h; subst h; exact (Finset.mem_filter.1 hq).2.2 (Finset.mem_filter.1 hc2).2.2
    have hci1q := pair_cross_properties hv hinj2 h1.1 h1.2.1 hqS.1 hqS.2.1 h1.2.2.1 hqS.2.2.1
      h1.2.2.2 hqS.2.2.2 hne1'
    have hci2q := pair_cross_properties hv hinj2 h2.1 h2.2.1 hqS.1 hqS.2.1 h2.2.2.1 hqS.2.2.1
      h2.2.2.2 hqS.2.2.2 hne2'
    have hyz2 : yq = z2 := by
      rcases Finset.not_disjoint_iff.1 hci1q.2.2.2.1 with ⟨x, hx1, hxq⟩
      rw [hc12] at hx1; rw [hq1eq] at hxq; simp at hx1 hxq
      rcases hx1 with rfl | rfl
      · rcases hxq with rfl | rfl
        · exact absurd hvq0 (Finset.disjoint_left.1 h0.2.2.1 ha1)
        · exact absurd ha1 hyqP
      · rcases hxq with rfl | rfl
        · exact absurd hvq0 (Finset.disjoint_left.1 (Finset.mem_filter.1 hc1).2.2 (by rw [hc12]; simp))
        · exact rfl
    have hyz1 : yq = z1 := by
      rcases Finset.not_disjoint_iff.1 hci2q.2.2.2.1 with ⟨x, hx2, hxq⟩
      rw [hc22] at hx2; rw [hq1eq] at hxq; simp at hx2 hxq
      rcases hx2 with rfl | rfl
      · rcases hxq with rfl | rfl
        · exact absurd hvq0 (Finset.disjoint_left.1 h0.2.2.1 ha2)
        · exact absurd ha2 hyqP
      · rcases hxq with rfl | rfl
        · exact absurd hvq0 (Finset.disjoint_left.1 (Finset.mem_filter.1 hc2).2.2 (by rw [hc22]; simp))
        · exact rfl
    exact hz12 (hyz1.symm.trans hyz2)
  -- Since #SA + #SB + #SC ≥ 4, #SA ≤ 2, #SB ≤ 2, #SC ≤ 2, and #SC ≥ 2 → #SA=#SB=0:
  -- We MUST have #SC ≤ 1, AND (#SA = 2 ∧ #SB = 2) ∨ (#SA = 2 ∧ #SB = 1 ∧ #SC = 1) ∨ (#SA = 1 ∧ #SB = 2 ∧ #SC = 1)!
  have hSC_le1 : #SC ≤ 1 := by
    by_contra h
    have hA0 := hSC2_noSA (by omega)
    have hB0 := hSC2_noSB (by omega)
    omega
  -- Common structural consequence of #SA = 2 ∧ #SB ≥ 1:
  have hSA2_SB1_kills : #SA = 2 → 1 ≤ #SB → #SB = 1 ∧ #SC = 0 := by
    intro hSA2 hSB1
    obtain ⟨p1, hp1, p2, hp2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SA)
    -- Swap p1, p2 if needed so a ∈ p1.1 and b ∈ p2.1
    obtain ⟨pa, hpa, pb, hpb, hab_ne, ha_pa, hb_pb⟩ :
        ∃ pa ∈ SA, ∃ pb ∈ SA, pa ≠ pb ∧ a ∈ pa.1 ∧ b ∈ pb.1 := by
      rcases hSA_uniq p1 hp1 p2 hp2 h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨p1, hp1, p2, hp2, h12, h1, h2⟩
      · exact ⟨p2, hp2, p1, hp1, h12.symm, h2, h1⟩
    obtain ⟨aa, ba, u1, x1, haba, hu1, hx1P, hx1Q, hpa1, hpa2⟩ := hSA_shape pa hpa
    obtain ⟨ab, bb, u2, x2, habb, hu2, hx2P, hx2Q, hpb1, hpb2⟩ := hSA_shape pb hpb
    have h_aa : aa = a ∧ ba = b := by
      rcases haba with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rw [hpa1] at ha_pa; simp at ha_pa
        rcases ha_pa with h | h
        · exact absurd h.symm hba
        · rcases hu1 with rfl | rfl
          · exact absurd h hau
          · exact absurd h hav
    have h_ab : ab = b ∧ bb = a := by
      rcases habb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hpb1] at hb_pb; simp at hb_pb
        rcases hb_pb with h | h
        · exact absurd h hba
        · rcases hu2 with rfl | rfl
          · exact absurd h hbu
          · exact absurd h hbv
      · exact ⟨rfl, rfl⟩
    rw [h_aa.1] at hpa1; rw [h_aa.2] at hpa2
    rw [h_ab.1] at hpb1; rw [h_ab.2] at hpb2
    have hpaS := hS pa (Finset.mem_erase.1 (Finset.mem_filter.1 hpa).1).2
    have hpbS := hS pb (Finset.mem_erase.1 (Finset.mem_filter.1 hpb).1).2
    -- Any q ∈ SB forces yq = x1 = x2!
    have hq_forces : ∀ q ∈ SB, ∃ aq uq vq, q.1 = {vq, x1} ∧ q.2 = {aq, uq} ∧
        ((aq = a ∧ uq = u2 ∧ vq = u1) ∨ (aq = b ∧ uq = u1 ∧ vq = u2)) := by
      intro q hq
      obtain ⟨aq, uq, vq, yq, haq, huvq, hyqP, hyqQ, hq1, hq2⟩ := hSB_shape q hq
      have hqS := hS q (Finset.mem_erase.1 (Finset.mem_filter.1 hq).1).2
      have hne_qa : pa ≠ q := by
        intro h; subst h; exact (Finset.mem_filter.1 hpa).2 (Finset.mem_filter.1 hq).2.1
      have hne_qb : pb ≠ q := by
        intro h; subst h; exact (Finset.mem_filter.1 hpb).2 (Finset.mem_filter.1 hq).2.1
      have hci_aq := pair_cross_properties hv hinj2 hpaS.1 hpaS.2.1 hqS.1 hqS.2.1 hpaS.2.2.1 hqS.2.2.1
        hpaS.2.2.2 hqS.2.2.2 hne_qa
      have hci_bq := pair_cross_properties hv hinj2 hpbS.1 hpbS.2.1 hqS.1 hqS.2.1 hpbS.2.2.1 hqS.2.2.1
        hpbS.2.2.2 hqS.2.2.2 hne_qb
      have hyx1 : yq = x1 := by
        rcases Finset.not_disjoint_iff.1 hci_aq.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpa2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd rfl hbv
            · exact absurd rfl hbu
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
          · exact rfl
      have hyx2 : yq = x2 := by
        rcases Finset.not_disjoint_iff.1 hci_bq.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpb2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd rfl hav
            · exact absurd rfl hau
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
          · exact rfl
      have hx12 : x1 = x2 := hyx1.symm.trans hyx2
      have hu12 : u1 ≠ u2 := by
        have hci_ab := pair_cross_properties hv hinj2 hpaS.1 hpaS.2.1 hpbS.1 hpbS.2.1 hpaS.2.2.1 hpbS.2.2.1
          hpaS.2.2.2 hpbS.2.2.2 hab_ne
        have hdj_p1 : Disjoint pa.1 pb.1 := hci_ab.2.2.2.2.resolve_right (fun hd =>
          Finset.disjoint_left.1 hd (show x1 ∈ pa.2 by rw [hpa2]; simp) (by rw [hpb2, ← hx12]; simp))
        intro h; exact Finset.disjoint_left.1 hdj_p1 (show u1 ∈ pa.1 by rw [hpa1]; simp) (by rw [hpb1, ← h]; simp)
      refine ⟨aq, uq, vq, by rw [← hyx1]; exact hq1, hq2, ?_⟩
      rcases haq with rfl | rfl
      · left
        have huq2 : uq = u2 := by
          rcases Finset.not_disjoint_iff.1 hci_bq.2.2.1 with ⟨x, hxp, hxq⟩
          rw [hpb1] at hxp; rw [hq2] at hxq; simp at hxp hxq
          rcases hxp with rfl | rfl
          · rcases hxq with rfl | rfl
            · exact absurd rfl hba
            · rcases huvq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hbu
              · exact absurd rfl hbv
          · rcases hxq with rfl | rfl
            · rcases hu2 with rfl | rfl
              · exact absurd rfl hau.symm
              · exact absurd rfl hav.symm
            · exact rfl
        have hvq1 : vq = u1 := by
          rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;>
          rcases huvq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd rfl hu12 | exact absurd huq2 hvu | exact absurd huq2 hvu.symm
        exact ⟨rfl, huq2, hvq1⟩
      · right
        have huq1 : uq = u1 := by
          rcases Finset.not_disjoint_iff.1 hci_aq.2.2.1 with ⟨x, hxp, hxq⟩
          rw [hpa1] at hxp; rw [hq2] at hxq; simp at hxp hxq
          rcases hxp with rfl | rfl
          · rcases hxq with rfl | rfl
            · exact absurd rfl hba.symm
            · rcases huvq with ⟨rfl, _⟩ | ⟨rfl, _⟩
              · exact absurd rfl hau
              · exact absurd rfl hav
          · rcases hxq with rfl | rfl
            · rcases hu1 with rfl | rfl
              · exact absurd rfl hbu.symm
              · exact absurd rfl hbv.symm
            · exact rfl
        have hvq2 : vq = u2 := by
          rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl <;>
          rcases huvq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> first | rfl | exact absurd rfl hu12 | exact absurd huq1 hvu | exact absurd huq1 hvu.symm
        exact ⟨rfl, huq1, hvq2⟩
    -- Obtain x1 = x2 and u1 ≠ u2 from the one q0 ∈ SB
    obtain ⟨q0, hq0⟩ := Finset.card_pos.1 (by omega : 0 < #SB)
    obtain ⟨_, _, _, _, _, hq0case⟩ := hq_forces q0 hq0
    have hx12 : x1 = x2 := by
      obtain ⟨_, _, _, yq, _, huvq, hyqP, _, hq1, _⟩ := hSB_shape q0 hq0
      have hqS := hS q0 (Finset.mem_erase.1 (Finset.mem_filter.1 hq0).1).2
      have hne_qa : pa ≠ q0 := fun h => (Finset.mem_filter.1 hpa).2 (h ▸ (Finset.mem_filter.1 hq0).2.1)
      have hne_qb : pb ≠ q0 := fun h => (Finset.mem_filter.1 hpb).2 (h ▸ (Finset.mem_filter.1 hq0).2.1)
      have hci_aq := pair_cross_properties hv hinj2 hpaS.1 hpaS.2.1 hqS.1 hqS.2.1 hpaS.2.2.1 hqS.2.2.1
        hpaS.2.2.2 hqS.2.2.2 hne_qa
      have hci_bq := pair_cross_properties hv hinj2 hpbS.1 hpbS.2.1 hqS.1 hqS.2.1 hpbS.2.2.1 hqS.2.2.1
        hpbS.2.2.2 hqS.2.2.2 hne_qb
      have hyx1 : yq = x1 := by
        rcases Finset.not_disjoint_iff.1 hci_aq.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpa2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hbv; exact absurd rfl hbu
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
            · exact absurd (by rw [hQ0eq]; simp) hx1Q
          · exact rfl
      have hyx2 : yq = x2 := by
        rcases Finset.not_disjoint_iff.1 hci_bq.2.2.2.1 with ⟨x, hxp, hxq⟩
        rw [hpb2] at hxp; rw [hq1] at hxq; simp at hxp hxq
        rcases hxp with rfl | rfl
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hav; exact absurd rfl hau
          · exact absurd (by rw [hP0eq]; simp) hyqP
        · rcases hxq with rfl | rfl
          · rcases huvq with ⟨_, rfl⟩ | ⟨_, rfl⟩
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
            · exact absurd (by rw [hQ0eq]; simp) hx2Q
          · exact rfl
      exact hyx1.symm.trans hyx2
    subst hx12
    have hu12 : u1 ≠ u2 := by
      have hci_ab := pair_cross_properties hv hinj2 hpaS.1 hpaS.2.1 hpbS.1 hpbS.2.1 hpaS.2.2.1 hpbS.2.2.1
        hpaS.2.2.2 hpbS.2.2.2 hab_ne
      have hdj_p1 : Disjoint pa.1 pb.1 := hci_ab.2.2.2.2.resolve_right (fun hd =>
        Finset.disjoint_left.1 hd (show x1 ∈ pa.2 by rw [hpa2]; simp) (by rw [hpb2]; simp))
      intro h; exact Finset.disjoint_left.1 hdj_p1 (show u1 ∈ pa.1 by rw [hpa1]; simp) (by rw [hpb1, ← h]; simp)
    -- Show #SB = 1 (if #SB = 2, then a + b + u1 + u2 = 4 * x1, contradicting no_four_mul_eq_four!)
    have hSB_eq1 : #SB = 1 := by
      by_contra hne1
      obtain ⟨q1, hq1, q2, hq2, hq12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SB)
      obtain ⟨a1, uq1, vq1, hq11, hq12', hcase1⟩ := hq_forces q1 hq1
      obtain ⟨a2, uq2, vq2, hq21, hq22', hcase2⟩ := hq_forces q2 hq2
      have hq1S := hS q1 (Finset.mem_erase.1 (Finset.mem_filter.1 hq1).1).2
      have hq2S := hS q2 (Finset.mem_erase.1 (Finset.mem_filter.1 hq2).1).2
      rcases hcase1 with ⟨ha1, huq1, hvq1⟩ | ⟨ha1, huq1, hvq1⟩ <;>
      rcases hcase2 with ⟨ha2, huq2, hvq2⟩ | ⟨ha2, huq2, hvq2⟩
      · rw [hvq1] at hq11; rw [ha1, huq1] at hq12'; rw [hvq2] at hq21; rw [ha2, huq2] at hq22'
        exact hq12 (Prod.ext (hq11.trans hq21.symm) (hq12'.trans hq22'.symm))
      · rw [hvq1] at hq11; rw [ha1, huq1] at hq12'; rw [hvq2] at hq21; rw [ha2, huq2] at hq22'
        have hsum_pa := hpaS.2.2.2
        have hsum_pb := hpbS.2.2.2
        have hsum_q1 := hq1S.2.2.2
        have hsum_q2 := hq2S.2.2.2
        have hau1 : a ≠ u1 := by rcases hu1 with rfl | rfl; exact hau; exact hav
        have hbu2 : b ≠ u2 := by rcases hu2 with rfl | rfl; exact hbu; exact hbv
        have hau2 : a ≠ u2 := by rcases hu2 with rfl | rfl; exact hau; exact hav
        have hbu1 : b ≠ u1 := by rcases hu1 with rfl | rfl; exact hbu; exact hbv
        have hbx1 : b ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have hax1 : a ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have hu1x1 : u1 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu1 with rfl | rfl <;> simp)
        have hu2x1 : u2 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu2 with rfl | rfl <;> simp)
        rw [hpa1, hpa2, Finset.sum_pair hau1, Finset.sum_pair hbx1] at hsum_pa
        rw [hpb1, hpb2, Finset.sum_pair hbu2, Finset.sum_pair hax1] at hsum_pb
        rw [hq11, hq12', Finset.sum_pair hu1x1, Finset.sum_pair hau2] at hsum_q1
        rw [hq21, hq22', Finset.sum_pair hu2x1, Finset.sum_pair hbu1] at hsum_q2
        have h4x : 4 * x1 = ∑ x ∈ p0.1 ∪ p0.2, x := by
          have hQ0' : p0.2 = {u1, u2} := by
            rw [hQ0eq]; rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
            · exact absurd rfl hu12
            · rfl
            · rw [Finset.pair_comm]
            · exact absurd rfl hu12
          rw [Finset.sum_union h0.2.2.1, hP0eq, hQ0', Finset.sum_pair hba.symm, Finset.sum_pair hu12]
          linear_combination hsum_pa + hsum_pb - hsum_q1 - hsum_q2
        have hx1A : x1 ∈ A := (Finset.mem_powersetCard.1 hpaS.2.1).1 (by rw [hpa2]; simp)
        have hU4 : p0.1 ∪ p0.2 ∈ A.powersetCard 4 := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.union_subset (Finset.mem_powersetCard.1 h0.1).1 (Finset.mem_powersetCard.1 h0.2.1).1,
            by rw [Finset.card_union_of_disjoint h0.2.2.1, (Finset.mem_powersetCard.1 h0.1).2,
              (Finset.mem_powersetCard.1 h0.2.1).2]⟩
        exact no_four_mul_eq_four hv hx1A hU4 h4x
      · rw [hvq1] at hq11; rw [ha1, huq1] at hq12'; rw [hvq2] at hq21; rw [ha2, huq2] at hq22'
        have hsum_pa := hpaS.2.2.2
        have hsum_pb := hpbS.2.2.2
        have hsum_q1 := hq1S.2.2.2
        have hsum_q2 := hq2S.2.2.2
        have hau1 : a ≠ u1 := by rcases hu1 with rfl | rfl; exact hau; exact hav
        have hbu2 : b ≠ u2 := by rcases hu2 with rfl | rfl; exact hbu; exact hbv
        have hau2 : a ≠ u2 := by rcases hu2 with rfl | rfl; exact hau; exact hav
        have hbu1 : b ≠ u1 := by rcases hu1 with rfl | rfl; exact hbu; exact hbv
        have hbx1 : b ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have hax1 : a ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        have hu1x1 : u1 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu1 with rfl | rfl <;> simp)
        have hu2x1 : u2 ≠ x1 := fun h => hx1Q (by rw [hQ0eq, ← h]; rcases hu2 with rfl | rfl <;> simp)
        rw [hpa1, hpa2, Finset.sum_pair hau1, Finset.sum_pair hbx1] at hsum_pa
        rw [hpb1, hpb2, Finset.sum_pair hbu2, Finset.sum_pair hax1] at hsum_pb
        rw [hq11, hq12', Finset.sum_pair hu2x1, Finset.sum_pair hbu1] at hsum_q1
        rw [hq21, hq22', Finset.sum_pair hu1x1, Finset.sum_pair hau2] at hsum_q2
        have h4x : 4 * x1 = ∑ x ∈ p0.1 ∪ p0.2, x := by
          have hQ0' : p0.2 = {u1, u2} := by
            rw [hQ0eq]; rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
            · exact absurd rfl hu12
            · rfl
            · rw [Finset.pair_comm]
            · exact absurd rfl hu12
          rw [Finset.sum_union h0.2.2.1, hP0eq, hQ0', Finset.sum_pair hba.symm, Finset.sum_pair hu12]
          linear_combination hsum_pa + hsum_pb - hsum_q1 - hsum_q2
        have hx1A : x1 ∈ A := (Finset.mem_powersetCard.1 hpaS.2.1).1 (by rw [hpa2]; simp)
        have hU4 : p0.1 ∪ p0.2 ∈ A.powersetCard 4 := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.union_subset (Finset.mem_powersetCard.1 h0.1).1 (Finset.mem_powersetCard.1 h0.2.1).1,
            by rw [Finset.card_union_of_disjoint h0.2.2.1, (Finset.mem_powersetCard.1 h0.1).2,
              (Finset.mem_powersetCard.1 h0.2.1).2]⟩
        exact no_four_mul_eq_four hv hx1A hU4 h4x
      · rw [hvq1] at hq11; rw [ha1, huq1] at hq12'; rw [hvq2] at hq21; rw [ha2, huq2] at hq22'
        exact hq12 (Prod.ext (hq11.trans hq21.symm) (hq12'.trans hq22'.symm))
    -- Show #SC = 0
    have hSC_eq0 : #SC = 0 := by
      by_contra hne0
      obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < #SC)
      have hcS' := (Finset.mem_filter.1 hc).1
      have hdjP : Disjoint c.1 p0.1 := (Finset.mem_filter.1 hc).2.1
      have hdjQ : Disjoint c.2 p0.2 := (Finset.mem_filter.1 hc).2.2
      have hcS := hS c (Finset.mem_erase.1 hcS').2
      have hne_ac : pa ≠ c := fun h => (Finset.mem_filter.1 hpa).2 (h ▸ hdjP)
      have hne_bc : pb ≠ c := fun h => (Finset.mem_filter.1 hpb).2 (h ▸ hdjP)
      have hci_ac := pair_cross_properties hv hinj2 hpaS.1 hpaS.2.1 hcS.1 hcS.2.1 hpaS.2.2.1 hcS.2.2.1
        hpaS.2.2.2 hcS.2.2.2 hne_ac
      have hci_bc := pair_cross_properties hv hinj2 hpbS.1 hpbS.2.1 hcS.1 hcS.2.1 hpbS.2.2.1 hcS.2.2.1
        hpbS.2.2.2 hcS.2.2.2 hne_bc
      have ha_c2 : a ∈ c.2 := by
        rcases Finset.not_disjoint_iff.1 hci_ac.2.2.1 with ⟨x, hxp, hxc⟩
        rw [hpa1] at hxp; simp at hxp
        rcases hxp with rfl | rfl
        · exact hxc
        · exact absurd (by rw [hQ0eq]; rcases hu1 with rfl | rfl <;> simp) (Finset.disjoint_left.1 hdjQ hxc)
      have hb_c2 : b ∈ c.2 := by
        rcases Finset.not_disjoint_iff.1 hci_bc.2.2.1 with ⟨x, hxp, hxc⟩
        rw [hpb1] at hxp; simp at hxp
        rcases hxp with rfl | rfl
        · exact hxc
        · exact absurd (by rw [hQ0eq]; rcases hu2 with rfl | rfl <;> simp) (Finset.disjoint_left.1 hdjQ hxc)
      have hc2eq : c.2 = {a, b} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hba.symm, (Finset.mem_powersetCard.1 hcS.2.1).2]
      have hx1_c1 : x1 ∈ c.1 := by
        rcases Finset.not_disjoint_iff.1 hci_ac.2.2.2.1 with ⟨x, hxp, hxc⟩
        rw [hpa2] at hxp; simp at hxp
        rcases hxp with rfl | rfl
        · exact absurd (by rw [hP0eq]; simp) (Finset.disjoint_left.1 hdjP hxc)
        · exact hxc
      have hx1A : x1 ∈ A := (Finset.mem_powersetCard.1 hpaS.2.1).1 (by rw [hpa2]; simp)
      rcases Finset.not_disjoint_iff.1 (hci0 c hcS').2.2.2.1 with ⟨w, hw0, hwc1⟩
      have hQ0' : p0.2 = {u1, u2} := by
        rw [hQ0eq]; rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
        · exact absurd rfl hu12
        · rfl
        · rw [Finset.pair_comm]
        · exact absurd rfl hu12
      rw [hQ0'] at hw0; simp at hw0
      rcases hw0 with hw1 | hw2
      · rw [hw1] at hwc1
        have hu1x1 : u1 ≠ x1 := fun h => hx1Q (by rw [hQ0', ← h]; simp)
        have hc1eq : c.1 = {u1, x1} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [Finset.card_pair hu1x1, (Finset.mem_powersetCard.1 hcS.1).2]
        have hsc := hcS.2.2.2
        have hsp := hpaS.2.2.2
        have hau1 : a ≠ u1 := by rcases hu1 with rfl | rfl; exact hau; exact hav
        have hbx1 : b ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        rw [hc1eq, hc2eq, Finset.sum_pair hu1x1, Finset.sum_pair hba.symm] at hsc
        rw [hpa1, hpa2, Finset.sum_pair hau1, Finset.sum_pair hbx1] at hsp
        have hax : a = x1 := hinj2 haA hx1A (by linear_combination hsc - hsp)
        exact hx1P (hax ▸ ha0)
      · rw [hw2] at hwc1
        have hu2x1 : u2 ≠ x1 := fun h => hx1Q (by rw [hQ0', ← h]; simp)
        have hc1eq : c.1 = {u2, x1} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [Finset.card_pair hu2x1, (Finset.mem_powersetCard.1 hcS.1).2]
        have hsc := hcS.2.2.2
        have hsp := hpbS.2.2.2
        have hbu2 : b ≠ u2 := by rcases hu2 with rfl | rfl; exact hbu; exact hbv
        have hax1 : a ≠ x1 := fun h => hx1P (by rw [hP0eq, ← h]; simp)
        rw [hc1eq, hc2eq, Finset.sum_pair hu2x1, Finset.sum_pair hba.symm] at hsc
        rw [hpb1, hpb2, Finset.sum_pair hbu2, Finset.sum_pair hax1] at hsp
        have hbx : b = x1 := hinj2 hbA hx1A (by linear_combination hsc - hsp)
        exact hx1P (by rw [hP0eq, ← hbx]; simp)
    exact ⟨hSB_eq1, hSC_eq0⟩
  -- Mirror: #SB = 2 ∧ #SA ≥ 1 → #SA = 1 ∧ #SC = 0
  have hSB2_SA1_kills : #SB = 2 → 1 ≤ #SA → #SA = 1 ∧ #SC = 0 := by
    intro hSB2 hSA1
    obtain ⟨q1, hq1, q2, hq2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #SB)
    obtain ⟨qu, hqu, qv, hqv, huv_ne, hu_qu, hv_qv⟩ :
        ∃ qu ∈ SB, ∃ qv ∈ SB, qu ≠ qv ∧ u ∈ qu.2 ∧ v ∈ qv.2 := by
      rcases hSB_uniq q1 hq1 q2 hq2 h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨q1, hq1, q2, hq2, h12, h1, h2⟩
      · exact ⟨q2, hq2, q1, hq1, h12.symm, h2, h1⟩
    obtain ⟨a1, uu, vu, y1, ha1, huvu, hy1P, hy1Q, hqu1, hqu2⟩ := hSB_shape qu hqu
    obtain ⟨a2, uv, vv, y2, ha2, huvv, hy2P, hy2Q, hqv1, hqv2⟩ := hSB_shape qv hqv
    have h_uu : uu = u ∧ vu = v := by
      rcases huvu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · rw [hqu2] at hu_qu; simp at hu_qu
        rcases hu_qu with h | h
        · rcases ha1 with rfl | rfl; exact absurd h.symm hau; exact absurd h.symm hbu
        · exact absurd h.symm hvu
    have h_uv : uv = v ∧ vv = u := by
      rcases huvv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hqv2] at hv_qv; simp at hv_qv
        rcases hv_qv with h | h
        · rcases ha2 with rfl | rfl; exact absurd h.symm hav; exact absurd h.symm hbv
        · exact absurd h hvu
      · exact ⟨rfl, rfl⟩
    rw [h_uu.2] at hqu1; rw [h_uu.1] at hqu2
    rw [h_uv.2] at hqv1; rw [h_uv.1] at hqv2
    have hquS := hS qu (Finset.mem_erase.1 (Finset.mem_filter.1 hqu).1).2
    have hqvS := hS qv (Finset.mem_erase.1 (Finset.mem_filter.1 hqv).1).2
    obtain ⟨p0', hp0'⟩ := Finset.card_pos.1 (by omega : 0 < #SA)
    obtain ⟨ap, bp, up, xp, habp, hup, hxpP, hxpQ, hp1, hp2⟩ := hSA_shape p0' hp0'
    have hpS := hS p0' (Finset.mem_erase.1 (Finset.mem_filter.1 hp0').1).2
    have hne_up : qu ≠ p0' := fun h => (Finset.mem_filter.1 hp0').2 (h ▸ (Finset.mem_filter.1 hqu).2.1)
    have hne_vp : qv ≠ p0' := fun h => (Finset.mem_filter.1 hp0').2 (h ▸ (Finset.mem_filter.1 hqv).2.1)
    have hci_up := pair_cross_properties hv hinj2 hquS.1 hquS.2.1 hpS.1 hpS.2.1 hquS.2.2.1 hpS.2.2.1
      hquS.2.2.2 hpS.2.2.2 hne_up
    have hci_vp := pair_cross_properties hv hinj2 hqvS.1 hqvS.2.1 hpS.1 hpS.2.1 hqvS.2.2.1 hpS.2.2.1
      hqvS.2.2.2 hpS.2.2.2 hne_vp
    have hxy1 : xp = y1 := by
      rcases Finset.not_disjoint_iff.1 hci_up.2.2.1 with ⟨x, hxq, hxp⟩
      rw [hqu1] at hxq; rw [hp2] at hxp; simp at hxq hxp
      rcases hxq with rfl | rfl
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hbv.symm; exact absurd rfl hav.symm
        · exact absurd (by rw [hQ0eq]; simp) hxpQ
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact absurd (by rw [hP0eq]; simp) hy1P
          · exact absurd (by rw [hP0eq]; simp) hy1P
        · exact rfl
    have hxy2 : xp = y2 := by
      rcases Finset.not_disjoint_iff.1 hci_vp.2.2.1 with ⟨x, hxq, hxp⟩
      rw [hqv1] at hxq; rw [hp2] at hxp; simp at hxq hxp
      rcases hxq with rfl | rfl
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact absurd rfl hbu.symm; exact absurd rfl hau.symm
        · exact absurd (by rw [hQ0eq]; simp) hxpQ
      · rcases hxp with rfl | rfl
        · rcases habp with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact absurd (by rw [hP0eq]; simp) hy2P
          · exact absurd (by rw [hP0eq]; simp) hy2P
        · exact rfl
    have hy12 : y1 = y2 := hxy1.symm.trans hxy2
    subst hy12
    have ha12 : a1 ≠ a2 := by
      have hci_uv := pair_cross_properties hv hinj2 hquS.1 hquS.2.1 hqvS.1 hqvS.2.1 hquS.2.2.1 hqvS.2.2.1
        hquS.2.2.2 hqvS.2.2.2 huv_ne
      have hdj_q2 : Disjoint qu.2 qv.2 := hci_uv.2.2.2.2.resolve_left (fun hd =>
        Finset.disjoint_left.1 hd (show y1 ∈ qu.1 by rw [hqu1]; simp) (by rw [hqv1]; simp))
      intro h; exact Finset.disjoint_left.1 hdj_q2 (show a1 ∈ qu.2 by rw [hqu2]; simp) (by rw [hqv2, ← h]; simp)
    have hSA_eq1 : #SA = 1 := by
      by_contra hne1
      have hA2 : #SA = 2 := by omega
      exact absurd (hSA2_SB1_kills hA2 (by omega)).1 (by omega)
    have hSC_eq0 : #SC = 0 := by
      by_contra hne0
      obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < #SC)
      have hcS' := (Finset.mem_filter.1 hc).1
      have hdjP : Disjoint c.1 p0.1 := (Finset.mem_filter.1 hc).2.1
      have hdjQ : Disjoint c.2 p0.2 := (Finset.mem_filter.1 hc).2.2
      have hcS := hS c (Finset.mem_erase.1 hcS').2
      have hne_uc : qu ≠ c := fun h => (Finset.mem_filter.1 hqu).2.2 (h ▸ hdjQ)
      have hne_vc : qv ≠ c := fun h => (Finset.mem_filter.1 hqv).2.2 (h ▸ hdjQ)
      have hci_uc := pair_cross_properties hv hinj2 hquS.1 hquS.2.1 hcS.1 hcS.2.1 hquS.2.2.1 hcS.2.2.1
        hquS.2.2.2 hcS.2.2.2 hne_uc
      have hci_vc := pair_cross_properties hv hinj2 hqvS.1 hqvS.2.1 hcS.1 hcS.2.1 hqvS.2.2.1 hcS.2.2.1
        hqvS.2.2.2 hcS.2.2.2 hne_vc
      have hu_c1 : u ∈ c.1 := by
        rcases Finset.not_disjoint_iff.1 hci_uc.2.2.2.1 with ⟨x, hxq, hxc⟩
        rw [hqu2] at hxq; simp at hxq
        rcases hxq with rfl | rfl
        · exact absurd (by rw [hP0eq]; rcases ha1 with rfl | rfl <;> simp) (Finset.disjoint_left.1 hdjP hxc)
        · exact hxc
      have hv_c1 : v ∈ c.1 := by
        rcases Finset.not_disjoint_iff.1 hci_vc.2.2.2.1 with ⟨x, hxq, hxc⟩
        rw [hqv2] at hxq; simp at hxq
        rcases hxq with rfl | rfl
        · exact absurd (by rw [hP0eq]; rcases ha2 with rfl | rfl <;> simp) (Finset.disjoint_left.1 hdjP hxc)
        · exact hxc
      have hc1eq : c.1 = {u, v} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hvu.symm, (Finset.mem_powersetCard.1 hcS.1).2]
      have hy1_c2 : y1 ∈ c.2 := by
        rcases Finset.not_disjoint_iff.1 hci_uc.2.2.1 with ⟨x, hxq, hxc⟩
        rw [hqu1] at hxq; simp at hxq
        rcases hxq with rfl | rfl
        · exact absurd (by rw [hQ0eq]; simp) (Finset.disjoint_left.1 hdjQ hxc)
        · exact hxc
      have hy1A : y1 ∈ A := (Finset.mem_powersetCard.1 hquS.1).1 (by rw [hqu1]; simp)
      rcases Finset.not_disjoint_iff.1 (hci0 c hcS').2.2.1 with ⟨w, hw0, hwc2⟩
      have hP0' : p0.1 = {a1, a2} := by
        rw [hP0eq]; rcases ha1 with rfl | rfl <;> rcases ha2 with rfl | rfl
        · exact absurd rfl ha12
        · rfl
        · rw [Finset.pair_comm]
        · exact absurd rfl ha12
      rw [hP0'] at hw0; simp at hw0
      rcases hw0 with hw1 | hw2
      · rw [hw1] at hwc2
        have ha1y1 : a1 ≠ y1 := fun h => hy1P (by rw [hP0', ← h]; simp)
        have hc2eq : c.2 = {a1, y1} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [Finset.card_pair ha1y1, (Finset.mem_powersetCard.1 hcS.2.1).2]
        have hsc := hcS.2.2.2
        have hsq := hquS.2.2.2
        have hvy1 : v ≠ y1 := fun h => hy1Q (by rw [hQ0eq, ← h]; simp)
        have ha1u : a1 ≠ u := by rcases ha1 with rfl | rfl; exact hau; exact hbu
        rw [hc1eq, hc2eq, Finset.sum_pair hvu.symm, Finset.sum_pair ha1y1] at hsc
        rw [hqu1, hqu2, Finset.sum_pair hvy1, Finset.sum_pair ha1u] at hsq
        have huy : u = y1 := hinj2 huA hy1A (by linear_combination hsq - hsc)
        exact hy1Q (huy ▸ hu0)
      · rw [hw2] at hwc2
        have ha2y1 : a2 ≠ y1 := fun h => hy1P (by rw [hP0', ← h]; simp)
        have hc2eq : c.2 = {a2, y1} := by
          symm; apply Finset.eq_of_subset_of_card_le
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · rw [Finset.card_pair ha2y1, (Finset.mem_powersetCard.1 hcS.2.1).2]
        have hsc := hcS.2.2.2
        have hsq := hqvS.2.2.2
        have huy1 : u ≠ y1 := fun h => hy1Q (by rw [hQ0eq, ← h]; simp)
        have ha2v : a2 ≠ v := by rcases ha2 with rfl | rfl; exact hav; exact hbv
        rw [hc1eq, hc2eq, Finset.sum_pair hvu.symm, Finset.sum_pair ha2y1] at hsc
        rw [hqv1, hqv2, Finset.sum_pair huy1, Finset.sum_pair ha2v] at hsq
        have hvy : v = y1 := hinj2 hvA hy1A (by linear_combination hsq - hsc)
        exact hy1Q (by rw [hQ0eq, ← hvy]; simp)
    exact ⟨hSA_eq1, hSC_eq0⟩
  -- Finish: #SA + #SB + #SC ≥ 4 with #SA ≤ 2, #SB ≤ 2, #SC ≤ 1 is now impossible!
  by_cases hA2 : #SA = 2
  · have hB1 : 1 ≤ #SB := by omega
    have hkill := hSA2_SB1_kills hA2 hB1
    omega
  · have hB2 : #SB = 2 := by omega
    have hA1 : 1 ≤ #SA := by omega
    have hkill := hSB2_SA1_kills hB2 hA1
    omega

end UPairFour

section Sum3AndSum4

private lemma sum_card_eq_sum_deg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) := by
  classical
  have h1 : ∀ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, (if g ∈ F z then (1 : ℕ) else 0) := by
    intro z hz
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_biUnion]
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
    rcases Finset.mem_offDiag.1 hp with ⟨hp1, _, _⟩
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_biUnion]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨p.1, hp1, h1⟩, h1, h2⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  let B := A.filter fun z => g ∈ F z
  have h2 : (A.offDiag.filter fun p => g ∈ F p.1 ∧ g ∈ F p.2) = B.offDiag := by
    ext p; simp only [Finset.mem_filter, Finset.mem_offDiag, B]; tauto
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, h2, Finset.offDiag_card]
  cases hc : #B with
  | zero => simp
  | succ k => simp [Nat.mul_succ]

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
  rcases m with _ | _ | m
  · simp
  · simp
  · simp only [Nat.add_sub_cancel]; nlinarith

private lemma bonferroni_k4 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    4 * ∑ z ∈ A, #(F z) ≤ 6 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h6U : 6 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 6 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h6U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | _ | _ | m
  · simp
  · simp
  · simp
  · simp only [Nat.add_sub_cancel]; nlinarith

private lemma mul_self_sub_self (n : ℕ) : n * n - n = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ k => simp [Nat.mul_succ]

private lemma card_sum3_bound {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    2 * (#A + (#A).choose 2 + (#A).choose 3) +
      #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      2 * #(A + A + A) := by
  classical
  let T : ZMod N → Finset (ZMod N) := fun z => A.image (fun a => 2 * z + a)
  let R3 := A.biUnion T
  let S3 := (A.powersetCard 3).image (fun P => ∑ x ∈ P, x)
  have hTcard : ∀ z ∈ A, #(T z) = #A := fun z _ =>
    Finset.card_image_of_injective A (fun a b hab => by linear_combination hab)
  have hS1 : ∑ z ∈ A, #(T z) = #A * #A := by
    rw [Finset.sum_congr rfl hTcard, Finset.sum_const, smul_eq_mul]
  let L_ord := A.offDiag.filter fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  have hLU : #L_ord + #U_ord = #A * (#A - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag)
      (fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v)
    change #L_ord + #U_ord = #A.offDiag at h1
    rw [Finset.offDiag_card, mul_self_sub_self] at h1
    exact h1
  have hinter_le : ∀ p ∈ A.offDiag, #(T p.1 ∩ T p.2) ≤
      if (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) then 1 else 0 := by
    intro p hp
    rcases Finset.mem_offDiag.1 hp with ⟨hp1, hp2, hne⟩
    split_ifs with hL
    · rw [Finset.card_le_one]
      intro g1 hg1 g2 hg2
      rcases Finset.mem_inter.1 hg1 with ⟨h11, h12⟩
      rcases Finset.mem_inter.1 hg2 with ⟨h21, h22⟩
      rcases Finset.mem_image.1 h11 with ⟨a1, ha1, rfl⟩
      rcases Finset.mem_image.1 h12 with ⟨b1, hb1, heq1⟩
      rcases Finset.mem_image.1 h21 with ⟨a2, ha2, rfl⟩
      rcases Finset.mem_image.1 h22 with ⟨b2, hb2, heq2⟩
      have hba1 : b1 - a1 = 2 * (p.1 - p.2) := by linear_combination heq1
      have hba2 : b2 - a2 = 2 * (p.1 - p.2) := by linear_combination heq2
      have hne_b1a1 : b1 ≠ a1 := by
        intro h; subst h
        exact hne (hinj2 hp1 hp2 (by linear_combination -hba1))
      have hdi := diff_inj hv hinj2 hb1 ha1 hb2 ha2 hne_b1a1 (by rw [hba1, hba2])
      rw [hdi.2]
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro g hg
      rcases Finset.mem_inter.1 hg with ⟨hg1, hg2⟩
      rcases Finset.mem_image.1 hg1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.1 hg2 with ⟨b, hb, heq⟩
      exact hL ⟨b, hb, a, ha, by linear_combination -heq⟩
  have hS2_le : ∑ p ∈ A.offDiag, #(T p.1 ∩ T p.2) ≤ #L_ord := by
    calc ∑ p ∈ A.offDiag, #(T p.1 ∩ T p.2)
        ≤ ∑ p ∈ A.offDiag, (if (∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) then (1 : ℕ) else 0) :=
          Finset.sum_le_sum hinter_le
      _ = #L_ord := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hbon := bonferroni_k3 A T
  rw [hS1] at hbon
  have hR3_2 : 2 * (#A + (#A).choose 2) + #U_ord ≤ 2 * #R3 := by
    have hch2 : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact (Nat.even_mul_pred_self #A).two_dvd
    have hsq : #A * #A = #A + #A * (#A - 1) := by
      cases hn : #A with
      | zero => simp
      | succ k => simp [Nat.mul_succ]; ring
    change 2 * (#A * #A) ≤ 2 * #R3 + _ at hbon
    omega
  have hdj : Disjoint R3 S3 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_biUnion.1 hg1 with ⟨z, hz, hgT⟩
    rcases Finset.mem_image.1 hgT with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨P, hP, hPsum⟩
    exact no_two_plus_one_eq_three hv hz hy hP hPsum.symm
  have hsub : R3 ∪ S3 ⊆ A + A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_biUnion.1 hg with ⟨z, hz, hgT⟩
      rcases Finset.mem_image.1 hgT with ⟨y, hy, rfl⟩
      exact Finset.mem_add.2 ⟨z + z, Finset.mem_add.2 ⟨z, hz, z, hz, rfl⟩, y, hy, by ring⟩
    · rcases Finset.mem_image.1 hg with ⟨P, hP, rfl⟩
      rw [Finset.mem_powersetCard] at hP
      obtain ⟨u, huP⟩ := Finset.card_pos.1 (by omega : 0 < #P)
      have hPe1 : #(P.erase u) = 2 := by rw [Finset.card_erase_of_mem huP, hP.2]
      obtain ⟨v, hvPe⟩ := Finset.card_pos.1 (by omega : 0 < #(P.erase u))
      obtain ⟨w, hwv, hPeeq⟩ := pair_eq_of_mem_of_card_two hPe1 hvPe
      have hvu : v ≠ u := (Finset.mem_erase.1 hvPe).1
      have hwu : w ≠ u := (Finset.mem_erase.1 (by rw [hPeeq]; simp)).1
      have hPeq : P = insert u {v, w} := by rw [← hPeeq, Finset.insert_erase huP]
      have hu_not : u ∉ ({v, w} : Finset (ZMod N)) := by simp [hvu.symm, hwu.symm]
      rw [hPeq, Finset.sum_insert hu_not, Finset.sum_pair hwv.symm]
      exact Finset.mem_add.2 ⟨u + v, Finset.mem_add.2 ⟨u, hP.1 huP, v, hP.1 (Finset.mem_erase.1 hvPe).2, rfl⟩,
        w, hP.1 (Finset.mem_erase.1 (by rw [hPeeq]; simp)).2, by ring⟩
  have hS3card : #S3 = (#A).choose 3 := card_powersetCard_sum hv 3
  have hcard_le : #R3 + #S3 ≤ #(A + A + A) := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  change 2 * (#A + (#A).choose 2 + (#A).choose 3) + #U_ord ≤ 2 * #(A + A + A)
  omega

private lemma card_inter_S_le_of_U {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {z1 z2 : ZMod N} (hz1 : z1 ∈ A) (hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤ 4 := by
  classical
  let d := 2 * (z1 - z2)
  have hd0 : d ≠ 0 := fun h => hne (hinj2 hz1 hz2 (by linear_combination h))
  let S_z1 := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let S_z2 := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Pairs := ((A.powersetCard 2).product (A.powersetCard 2)).filter fun pq =>
    ∑ x ∈ pq.2, x - ∑ x ∈ pq.1, x = d
  have hPairs_valid : ∀ pq ∈ Pairs, pq.1 ∈ A.powersetCard 2 ∧ pq.2 ∈ A.powersetCard 2 ∧
      Disjoint pq.1 pq.2 ∧ ∑ x ∈ pq.2, x - ∑ x ∈ pq.1, x = d := by
    intro pq hpq
    rcases Finset.mem_filter.1 hpq with ⟨hmem, hdiff⟩
    rcases Finset.mem_product.1 hmem with ⟨hP, hQ⟩
    refine ⟨hP, hQ, ?_, hdiff⟩
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    obtain ⟨p, hpx, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hxP
    obtain ⟨q, hqx, hQeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 hxQ
    rw [hPeq, hQeq, Finset.sum_pair hpx.symm, Finset.sum_pair hqx.symm] at hdiff
    have hpA : p ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
    have hqA : q ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq]; simp)
    exact hU ⟨q, hqA, p, hpA, by linear_combination -hdiff⟩
  have hsub : S_z1 ∩ S_z2 ⊆ Pairs.image (fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := by
    intro g hg
    rcases Finset.mem_inter.1 hg with ⟨h1, h2⟩
    rcases Finset.mem_image.1 h1 with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨Q, hQ, heq⟩
    refine Finset.mem_image.2 ⟨(P, Q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hP, hQ⟩, ?_⟩, rfl⟩
    dsimp [d]; linear_combination heq
  calc #(S_z1 ∩ S_z2) ≤ #(Pairs.image fun pq => 2 * z1 + ∑ x ∈ pq.1, x) := Finset.card_le_card hsub
    _ ≤ #Pairs := Finset.card_image_le
    _ ≤ 4 := u_pair_le_four hv hinj2 Pairs hPairs_valid

private lemma card_inter_S_le_of_L {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {z1 z2 : ZMod N} (hz1 : z1 ∈ A) (hz2 : z2 ∈ A) (hne : z1 ≠ z2)
    (hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (z1 - z2) = u - v) :
    #(((A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x) ∩
      ((A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x)) ≤ #A - 1 := by
  classical
  rcases hL with ⟨c0, hc0, a0, ha0, hca⟩
  have hca_ne : c0 ≠ a0 := fun h => hne (hinj2 hz1 hz2 (by rw [h] at hca; linear_combination hca))
  let S_z1 := (A.powersetCard 2).image fun P => 2 * z1 + ∑ x ∈ P, x
  let S_z2 := (A.powersetCard 2).image fun P => 2 * z2 + ∑ x ∈ P, x
  let Sh := (A.erase c0 |>.erase a0).image (fun x => 2 * z1 + a0 + x)
  let Rem := (S_z1 ∩ S_z2) \ Sh
  have hSh_le : #Sh ≤ #A - 2 := by
    calc #Sh ≤ #((A.erase c0).erase a0) := Finset.card_image_le
      _ = #A - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hca_ne.symm, ha0⟩),
          Finset.card_erase_of_mem hc0]
        omega
  have hRem_le : #Rem ≤ 1 := by
    rw [Finset.card_le_one]
    intro g1 hg1 g2 hg2
    have hmem_rem : ∀ g ∈ Rem, ∃ d ∈ A, ∃ b ∈ A, 2 * (c0 - a0) = d - b ∧ g = 2 * z1 + c0 + b := by
      intro g hg
      rcases Finset.mem_sdiff.1 hg with ⟨hinter, hnotSh⟩
      rcases Finset.mem_inter.1 hinter with ⟨h1, h2⟩
      rcases Finset.mem_image.1 h1 with ⟨P, hP, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨Q, hQ, heq⟩
      have hPQ_sum : ∑ x ∈ Q, x - ∑ x ∈ P, x = c0 - a0 := by linear_combination heq + hca
      have hdisj : Disjoint P Q := by
        rw [Finset.disjoint_left]
        intro x hxP hxQ
        obtain ⟨p, hpx, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hxP
        obtain ⟨q, hqx, hQeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 hxQ
        rw [hPeq, hQeq, Finset.sum_pair hpx.symm, Finset.sum_pair hqx.symm] at hPQ_sum
        have hpA : p ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
        have hqA : q ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq]; simp)
        have hdi := diff_inj hv hinj2 hqA hpA hc0 ha0
          (fun h => hca_ne (by linear_combination -hPQ_sum + h)) (by linear_combination hPQ_sum)
        have hx_ne_a0 : x ≠ a0 := hdi.2 ▸ hpx.symm
        have hx_ne_c0 : x ≠ c0 := hdi.1 ▸ hqx.symm
        have hxA : x ∈ A := (Finset.mem_powersetCard.1 hP).1 hxP
        have hx_in : x ∈ (A.erase c0).erase a0 :=
          Finset.mem_erase.2 ⟨hx_ne_a0, Finset.mem_erase.2 ⟨hx_ne_c0, hxA⟩⟩
        apply hnotSh
        refine Finset.mem_image.2 ⟨x, hx_in, ?_⟩
        rw [hPeq, Finset.sum_pair hpx.symm, hdi.2]; ring
      have hc0P : c0 ∈ P := by
        by_contra hc0nP
        have hP3 : insert c0 P ∈ A.powersetCard 3 := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.insert_subset hc0 (Finset.mem_powersetCard.1 hP).1,
            by rw [Finset.card_insert_of_notMem hc0nP, (Finset.mem_powersetCard.1 hP).2]⟩
        by_cases ha0Q : a0 ∈ Q
        · obtain ⟨d, hda, hQeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 ha0Q
          have hdA : d ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq]; simp)
          apply no_two_plus_one_eq_three hv ha0 hdA hP3
          rw [Finset.sum_insert hc0nP]
          rw [hQeq, Finset.sum_pair hda.symm] at hPQ_sum
          linear_combination hPQ_sum
        · have hQ3 : insert a0 Q ∈ A.powersetCard 3 := by
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.insert_subset ha0 (Finset.mem_powersetCard.1 hQ).1,
              by rw [Finset.card_insert_of_notMem ha0Q, (Finset.mem_powersetCard.1 hQ).2]⟩
          have h3eq := subset_sum_inj hv 3 hP3 hQ3 (by
            dsimp only; rw [Finset.sum_insert hc0nP, Finset.sum_insert ha0Q]; linear_combination -hPQ_sum)
          obtain ⟨p, hpP⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hP).2]; omega)
          have hpinQ : p ∈ insert a0 Q := h3eq ▸ Finset.mem_insert_of_mem hpP
          rw [Finset.mem_insert] at hpinQ
          rcases hpinQ with hpa0 | hpQ
          · obtain ⟨p2, hp2p, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hpP
            have hp2in : p2 ∈ insert a0 Q := h3eq ▸ Finset.mem_insert_of_mem (by rw [hPeq]; simp)
            rw [Finset.mem_insert] at hp2in
            rcases hp2in with h | hp2Q
            · exact hp2p (h.trans hpa0.symm)
            · exact Finset.disjoint_left.1 hdisj (by rw [hPeq]; simp) hp2Q
          · exact Finset.disjoint_left.1 hdisj hpP hpQ
      have ha0Q : a0 ∈ Q := by
        by_contra ha0nQ
        have hQ3 : insert a0 Q ∈ A.powersetCard 3 := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.insert_subset ha0 (Finset.mem_powersetCard.1 hQ).1,
            by rw [Finset.card_insert_of_notMem ha0nQ, (Finset.mem_powersetCard.1 hQ).2]⟩
        obtain ⟨b, hbc, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hc0P
        have hbA : b ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
        apply no_two_plus_one_eq_three hv hc0 hbA hQ3
        rw [Finset.sum_insert ha0nQ]
        rw [hPeq, Finset.sum_pair hbc.symm] at hPQ_sum
        linear_combination -hPQ_sum
      obtain ⟨b, hbc, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 hc0P
      obtain ⟨d, hda, hQeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 ha0Q
      have hbA : b ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
      have hdA : d ∈ A := (Finset.mem_powersetCard.1 hQ).1 (by rw [hQeq]; simp)
      rw [hPeq, hQeq, Finset.sum_pair hbc.symm, Finset.sum_pair hda.symm] at hPQ_sum
      refine ⟨d, hdA, b, hbA, by linear_combination -hPQ_sum, ?_⟩
      rw [hPeq, Finset.sum_pair hbc.symm]; ring
    rcases hmem_rem g1 hg1 with ⟨d1, hd1, b1, hb1, heq1, rfl⟩
    rcases hmem_rem g2 hg2 with ⟨d2, hd2, b2, hb2, heq2, rfl⟩
    have hd1b1 : d1 ≠ b1 := fun h => hca_ne (hinj2 hc0 ha0 (by rw [h] at heq1; linear_combination heq1))
    have hdi := diff_inj hv hinj2 hd1 hb1 hd2 hb2 hd1b1 (by rw [← heq1, ← heq2])
    rw [hdi.2]
  have hA2 : 2 ≤ #A := by
    rw [← Finset.card_pair hca_ne]
    exact Finset.card_le_card (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption)
  have hcu : #(S_z1 ∩ S_z2) ≤ #Sh + #Rem := by
    have hsub : S_z1 ∩ S_z2 ⊆ Sh ∪ Rem := by
      intro x hx; by_cases h : x ∈ Sh
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, h⟩)
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le Sh Rem)
  change #(S_z1 ∩ S_z2) ≤ #A - 1
  omega

private lemma card_sum4_bound {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hn5 : 5 ≤ #A) :
    6 * (#A + (#A).choose 2 + (#A).choose 3 + (#A).choose 4) +
      (#A - 5) * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤
      6 * #(A + A + A + A) + 6 * #A := by
  classical
  let S : ZMod N → Finset (ZMod N) := fun z => (A.powersetCard 2).image (fun P => 2 * z + ∑ x ∈ P, x)
  let R4 := A.biUnion S
  let S4 := (A.powersetCard 4).image (fun P => ∑ x ∈ P, x)
  have hScard : ∀ z ∈ A, #(S z) = (#A).choose 2 := fun z _ => by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_powersetCard 2 A
    · intro P hP Q hQ heq; exact subset_sum_inj hv 2 hP hQ (by linear_combination heq)
  have hS1 : 4 * ∑ z ∈ A, #(S z) = 2 * #A * #A * (#A - 1) := by
    rw [Finset.sum_congr rfl hScard, Finset.sum_const, smul_eq_mul]
    have hch2 : 2 * (#A).choose 2 = #A * (#A - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel']
      exact (Nat.even_mul_pred_self #A).two_dvd
    calc 4 * (#A * (#A).choose 2) = 2 * #A * (2 * (#A).choose 2) := by ring
      _ = 2 * #A * (#A * (#A - 1)) := by rw [hch2]
      _ = 2 * #A * #A * (#A - 1) := by ring
  let P_L : ZMod N × ZMod N → Prop := fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let L_ord := A.offDiag.filter P_L
  let U_ord := A.offDiag.filter (fun p => ¬ P_L p)
  have hLU : #L_ord + #U_ord = #A * (#A - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) P_L
    change #L_ord + #U_ord = #A.offDiag at h1
    rw [Finset.offDiag_card, mul_self_sub_self] at h1
    exact h1
  have hS2_le : ∑ p ∈ A.offDiag, #(S p.1 ∩ S p.2) ≤ (#A - 1) * #L_ord + 4 * #U_ord := by
    have hsplit := Finset.sum_filter_add_sum_filter_not A.offDiag P_L
      (f := fun p => #(S p.1 ∩ S p.2))
    rw [← hsplit]
    have hLsum : ∑ p ∈ L_ord, #(S p.1 ∩ S p.2) ≤ (#A - 1) * #L_ord := by
      calc ∑ p ∈ L_ord, #(S p.1 ∩ S p.2)
          ≤ ∑ _p ∈ L_ord, (#A - 1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_filter.1 hp with ⟨hpO, hL⟩
            rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
            exact card_inter_S_le_of_L hv hinj2 h1 h2 hne hL
        _ = (#A - 1) * #L_ord := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hUsum : ∑ p ∈ U_ord, #(S p.1 ∩ S p.2) ≤ 4 * #U_ord := by
      calc ∑ p ∈ U_ord, #(S p.1 ∩ S p.2)
          ≤ ∑ _p ∈ U_ord, 4 := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_filter.1 hp with ⟨hpO, hU⟩
            rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
            exact card_inter_S_le_of_U hv hinj2 h1 h2 hne hU
        _ = 4 * #U_ord := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact Nat.add_le_add hLsum hUsum
  have hbon := bonferroni_k4 A S
  rw [hS1] at hbon
  have hdj : Disjoint R4 S4 := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_biUnion.1 hg1 with ⟨z, hz, hgS⟩
    rcases Finset.mem_image.1 hgS with ⟨P, hP, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨Q, hQ, hQsum⟩
    exact no_two_plus_two_eq_four hv hz hP hQ hQsum.symm
  have hsub : R4 ∪ S4 ⊆ A + A + A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_biUnion.1 hg with ⟨z, hz, hgS⟩
      rcases Finset.mem_image.1 hgS with ⟨P, hP, rfl⟩
      obtain ⟨u, huP⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hP).2]; omega)
      obtain ⟨v, hvu, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 huP
      have huA : u ∈ A := (Finset.mem_powersetCard.1 hP).1 huP
      have hvA : v ∈ A := (Finset.mem_powersetCard.1 hP).1 (by rw [hPeq]; simp)
      rw [hPeq, Finset.sum_pair hvu.symm]
      have h1 : z + z ∈ A + A := Finset.mem_add.2 ⟨z, hz, z, hz, rfl⟩
      have h2 : z + z + u ∈ A + A + A := Finset.mem_add.2 ⟨z + z, h1, u, huA, rfl⟩
      exact Finset.mem_add.2 ⟨z + z + u, h2, v, hvA, by ring⟩
    · rcases Finset.mem_image.1 hg with ⟨Q, hQ, rfl⟩
      rw [Finset.mem_powersetCard] at hQ
      obtain ⟨a1, ha1⟩ := Finset.card_pos.1 (by omega : 0 < #Q)
      have hQ1 : #(Q.erase a1) = 3 := by rw [Finset.card_erase_of_mem ha1, hQ.2]
      obtain ⟨a2, ha2⟩ := Finset.card_pos.1 (by omega : 0 < #(Q.erase a1))
      have hQ2 : #((Q.erase a1).erase a2) = 2 := by
        rw [Finset.card_erase_of_mem ha2, hQ1]
      obtain ⟨a3, ha3⟩ := Finset.card_pos.1 (by omega : 0 < #((Q.erase a1).erase a2))
      obtain ⟨a4, h43, hQ2eq⟩ := pair_eq_of_mem_of_card_two hQ2 ha3
      have h21 : a2 ≠ a1 := (Finset.mem_erase.1 ha2).1
      have h32 : a3 ≠ a2 := (Finset.mem_erase.1 ha3).1
      have h31 : a3 ≠ a1 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha3).2).1
      have ha4m : a4 ∈ (Q.erase a1).erase a2 := by rw [hQ2eq]; simp
      have h42 : a4 ≠ a2 := (Finset.mem_erase.1 ha4m).1
      have h41 : a4 ≠ a1 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha4m).2).1
      have hQeq : Q = insert a1 (insert a2 {a3, a4}) := by
        rw [← hQ2eq, Finset.insert_erase ha2, Finset.insert_erase ha1]
      have hsumQ : ∑ x ∈ Q, x = a1 + a2 + a3 + a4 := by
        rw [hQeq, Finset.sum_insert (by simp [h21.symm, h31.symm, h41.symm]),
          Finset.sum_insert (by simp [h32.symm, h42.symm]), Finset.sum_pair h43.symm]
        ring
      rw [hsumQ]
      have hA1 : a1 ∈ A := hQ.1 ha1
      have hA2 : a2 ∈ A := hQ.1 (Finset.mem_erase.1 ha2).2
      have hA3 : a3 ∈ A := hQ.1 (Finset.mem_erase.1 (Finset.mem_erase.1 ha3).2).2
      have hA4 : a4 ∈ A := hQ.1 (Finset.mem_erase.1 (Finset.mem_erase.1 ha4m).2).2
      exact Finset.mem_add.2 ⟨a1 + a2 + a3,
        Finset.mem_add.2 ⟨a1 + a2, Finset.mem_add.2 ⟨a1, hA1, a2, hA2, rfl⟩, a3, hA3, rfl⟩,
        a4, hA4, rfl⟩
  have h4A : #R4 + (#A).choose 4 ≤ #(A + A + A + A) := by
    rw [← card_powersetCard_sum hv 4]
    change #R4 + #S4 ≤ #(A + A + A + A)
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  have hch2 : 2 * (#A).choose 2 = #A * (#A - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel']
    exact (Nat.even_mul_pred_self #A).two_dvd
  have hch3 : 6 * (#A).choose 3 = #A * (#A - 1) * (#A - 2) := by
    have h := Nat.choose_succ_right_eq #A 2
    have h2 := hch2
    nlinarith
  obtain ⟨m, hm⟩ : ∃ m, #A = m + 5 := ⟨#A - 5, by omega⟩
  rw [hm] at hLU hS2_le hbon h4A hch2 hch3 ⊢
  have h1 : m + 5 - 1 = m + 4 := by omega
  have h2 : m + 5 - 2 = m + 3 := by omega
  have h5 : m + 5 - 5 = m := by omega
  rw [h1] at hLU hS2_le hbon hch2 hch3
  rw [h2] at hch3
  rw [h5]
  nlinarith

end Sum3AndSum4

section BalancedUEdges

private lemma zmod_two_mul_val_mod_two {M : ℕ} (hM : 0 < M) (a b : ZMod (2 * M)) :
    (a + b).val % 2 = (a.val + b.val) % 2 := by
  have : NeZero (2 * M) := ⟨by omega⟩
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)]

private lemma zmod_two_mul_parity_zero {M : ℕ} (hM : 0 < M) (x : ZMod (2 * M)) :
    (2 * x).val % 2 = 0 := by
  have : 2 * x = x + x := two_mul x
  rw [this, zmod_two_mul_val_mod_two hM]
  omega

private lemma zmod_two_mul_M_eq_zero {M : ℕ} : (2 : ZMod (2 * M)) * (M : ZMod (2 * M)) = 0 := by
  calc (2 : ZMod (2 * M)) * (M : ZMod (2 * M))
      = ((2 * M : ℕ) : ZMod (2 * M)) := by push_cast; rfl
    _ = 0 := ZMod.natCast_self (2 * M)

private lemma zmod_two_mul_eq_iff {M : ℕ} (hM : 0 < M) (x y : ZMod (2 * M)) :
    2 * x = 2 * y ↔ x = y ∨ x = y + (M : ZMod (2 * M)) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  constructor
  · intro h
    have hz : (2 : ZMod (2 * M)) * (x - y) = 0 := by linear_combination h
    have hv0 : ((2 * (x - y).val : ℕ) : ZMod (2 * M)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]; exact hz
    have hdvd : 2 * M ∣ 2 * (x - y).val := (ZMod.natCast_eq_zero_iff _ _).1 hv0
    have hMdvd : M ∣ (x - y).val := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).1 hdvd
    have hlt : (x - y).val < 2 * M := ZMod.val_lt (x - y)
    rcases hMdvd with ⟨k, hk⟩
    have hk2 : k = 0 ∨ k = 1 := by
      rcases k with _ | _ | k
      · left; rfl
      · right; rfl
      · exfalso; nlinarith
    rcases hk2 with rfl | rfl
    · left
      have h0 : x - y = 0 := by
        apply ZMod.val_injective; simp [hk]
      linear_combination h0
    · right
      have hMval : (M : ZMod (2 * M)).val = M := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have h1 : x - y = (M : ZMod (2 * M)) := by
        apply ZMod.val_injective; rw [hk, mul_one, hMval]
      linear_combination h1
  · rintro (rfl | rfl)
    · rfl
    · linear_combination zmod_two_mul_M_eq_zero (M := M)

private lemma zmod_M_ne_zero {M : ℕ} (hM : 0 < M) : (M : ZMod (2 * M)) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff M (2 * M)).1 h
  have hle := Nat.le_of_dvd hM hd
  omega

private lemma even_card_of_swap_inv {N : ℕ} [NeZero N] (S : Finset (ZMod N × ZMod N))
    (hinv : ∀ p ∈ S, p.swap ∈ S ∧ p.swap ≠ p) : Even #S := by
  classical
  let S1 := S.filter fun p => p.1.val < p.2.val
  let S2 := S.filter fun p => p.2.val < p.1.val
  have hdj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have a1 := (Finset.mem_filter.1 h1).2; have a2 := (Finset.mem_filter.1 h2).2; omega
  have hcov : S1 ∪ S2 = S := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, S1, S2]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := fun heq => (hinv p hp).2 (Prod.ext heq.symm heq)
      have hvne : p.1.val ≠ p.2.val := fun hv => hne (ZMod.val_injective N hv)
      rcases lt_or_gt_of_ne hvne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have heq : S2 = S1.image Prod.swap := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_image, S1, S2]
    constructor
    · rintro ⟨hab, hlt⟩; exact ⟨(b, a), ⟨(hinv (a, b) hab).1, hlt⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hxy, hlt⟩, hsw⟩⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      exact ⟨(hinv (x, y) hxy).1, hlt⟩
  refine ⟨#S1, ?_⟩
  rw [← hcov, Finset.card_union_of_disjoint hdj, heq,
    Finset.card_image_of_injective S1 Prod.swap_injective]

/-- Any intersecting family of 2-subsets of a finite set either has cardinality <= 3 (triangle)
or all its members share a common vertex (star). -/
private lemma intersecting_pairs_star_or_le_three {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (h2 : ∀ E ∈ F, #E = 2)
    (hint : ∀ E1 ∈ F, ∀ E2 ∈ F, ¬ Disjoint E1 E2) :
    #F ≤ 3 ∨ ∃ w : α, ∀ E ∈ F, w ∈ E := by
  classical
  by_cases hle : #F ≤ 3
  · exact Or.inl hle
  right
  obtain ⟨E1, hE1, E2, hE2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #F)
  rcases Finset.not_disjoint_iff.1 (hint E1 hE1 E2 hE2) with ⟨w, hw1, hw2⟩
  obtain ⟨x1, hx1w, hE1eq⟩ := pair_eq_of_mem_of_card_two (h2 E1 hE1) hw1
  obtain ⟨x2, hx2w, hE2eq⟩ := pair_eq_of_mem_of_card_two (h2 E2 hE2) hw2
  have hx12 : x1 ≠ x2 := fun h => h12 (by rw [hE1eq, hE2eq, h])
  refine ⟨w, fun E hE => ?_⟩
  by_contra hwnE
  -- Since w ∉ E, E meets {w, x1} at x1 and {w, x2} at x2, so E = {x1, x2}
  have hx1E : x1 ∈ E := by
    rcases Finset.not_disjoint_iff.1 (hint E hE E1 hE1) with ⟨z, hzE, hz1⟩
    rw [hE1eq] at hz1; simp at hz1
    rcases hz1 with rfl | rfl
    · exact absurd hzE hwnE
    · exact hzE
  have hx2E : x2 ∈ E := by
    rcases Finset.not_disjoint_iff.1 (hint E hE E2 hE2) with ⟨z, hzE, hz2⟩
    rw [hE2eq] at hz2; simp at hz2
    rcases hz2 with rfl | rfl
    · exact absurd hzE hwnE
    · exact hzE
  have hEeq : E = {x1, x2} := by
    symm; apply Finset.eq_of_subset_of_card_le
    · intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
    · rw [Finset.card_pair hx12, h2 E hE]
  -- Now every member of F must meet {w, x1}, {w, x2}, {x1, x2}, so lies in {E1, E2, E}
  have hsub : F ⊆ {E1, E2, E} := by
    intro G hG
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hwG : w ∈ G
    · rcases Finset.not_disjoint_iff.1 (hint G hG E hE) with ⟨z, hzG, hzE⟩
      rw [hEeq] at hzE; simp at hzE
      rcases hzE with rfl | rfl
      · left; rw [hE1eq]; symm; apply Finset.eq_of_subset_of_card_le
        · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
        · rw [Finset.card_pair hx1w.symm, h2 G hG]
      · right; left; rw [hE2eq]; symm; apply Finset.eq_of_subset_of_card_le
        · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
        · rw [Finset.card_pair hx2w.symm, h2 G hG]
    · right; right
      have hx1G : x1 ∈ G := by
        rcases Finset.not_disjoint_iff.1 (hint G hG E1 hE1) with ⟨z, hzG, hz1⟩
        rw [hE1eq] at hz1; simp at hz1
        rcases hz1 with rfl | rfl; exact absurd hzG hwG; exact hzG
      have hx2G : x2 ∈ G := by
        rcases Finset.not_disjoint_iff.1 (hint G hG E2 hE2) with ⟨z, hzG, hz2⟩
        rw [hE2eq] at hz2; simp at hz2
        rcases hz2 with rfl | rfl; exact absurd hzG hwG; exact hzG
      rw [hEeq]; symm; apply Finset.eq_of_subset_of_card_le
      · intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption
      · rw [Finset.card_pair hx12, h2 G hG]
  have hle3 : #F ≤ 3 := le_trans (Finset.card_le_card hsub) (by
    calc #({E1, E2, E} : Finset _) ≤ #({E2, E} : Finset _) + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      _ = 3 := rfl)
  omega

/-- Any intersecting family of 2-subsets each meeting two disjoint 2-sets P, Q has size <= 2. -/
private lemma intersecting_k22_le_two {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (P Q : Finset α) (hP : #P = 2) (hQ : #Q = 2) (hdjPQ : Disjoint P Q)
    (h2 : ∀ E ∈ F, #E = 2)
    (hmeets : ∀ E ∈ F, ¬ Disjoint E P ∧ ¬ Disjoint E Q)
    (hint : ∀ E1 ∈ F, ∀ E2 ∈ F, ¬ Disjoint E1 E2) :
    #F ≤ 2 := by
  classical
  by_contra hgt
  obtain ⟨E1, hE1, E2, hE2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #F)
  obtain ⟨E3, hE3⟩ := Finset.card_pos.1 (by
    have : #((F.erase E1).erase E2) = #F - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, hE2⟩),
        Finset.card_erase_of_mem hE1]; omega
    omega : 0 < #((F.erase E1).erase E2))
  have h32 : E3 ≠ E2 := (Finset.mem_erase.1 hE3).1
  have h31 : E3 ≠ E1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hE3).2).1
  have hE3M : E3 ∈ F := (Finset.mem_erase.1 (Finset.mem_erase.1 hE3).2).2
  have hshape : ∀ E0 ∈ F, ∃ p ∈ P, ∃ q ∈ Q, E0 = {p, q} := by
    intro E0 hE0
    rcases Finset.not_disjoint_iff.1 (hmeets E0 hE0).1 with ⟨p, hpE, hpP⟩
    rcases Finset.not_disjoint_iff.1 (hmeets E0 hE0).2 with ⟨q, hqE, hqQ⟩
    have hpq : p ≠ q := fun h => Finset.disjoint_left.1 hdjPQ hpP (h ▸ hqQ)
    refine ⟨p, hpP, q, hqQ, ?_⟩
    symm; apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    · rw [Finset.card_pair hpq, h2 E0 hE0]
  obtain ⟨p1, hp1, q1, hq1, hE1eq⟩ := hshape E1 hE1
  obtain ⟨p2, hp2, q2, hq2, hE2eq⟩ := hshape E2 hE2
  obtain ⟨p3, hp3, q3, hq3, hE3eq⟩ := hshape E3 hE3M
  have hmeet : ∀ {pa qa pb qb}, pa ∈ P → qa ∈ Q → pb ∈ P → qb ∈ Q →
      ¬ Disjoint ({pa, qa} : Finset _) ({pb, qb} : Finset _) → pa = pb ∨ qa = qb := by
    intro pa qa pb qb hpa hqa hpb hqb hnd
    rcases Finset.not_disjoint_iff.1 hnd with ⟨x, hx1, hx2⟩
    simp at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · exact Or.inl rfl
    · exact absurd hqb (Finset.disjoint_left.1 hdjPQ hpa)
    · exact absurd hqa (Finset.disjoint_left.1 hdjPQ hpb)
    · exact Or.inr rfl
  have m12 := hmeet hp1 hq1 hp2 hq2 (hE1eq ▸ hE2eq ▸ hint E1 hE1 E2 hE2)
  have m13 := hmeet hp1 hq1 hp3 hq3 (hE1eq ▸ hE3eq ▸ hint E1 hE1 E3 hE3M)
  have m23 := hmeet hp2 hq2 hp3 hq3 (hE2eq ▸ hE3eq ▸ hint E2 hE2 E3 hE3M)
  have h3in2 : ∀ {S : Finset α}, #S = 2 →
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x = y ∨ x = z ∨ y = z := by
    intro S hS x hx y hy z hz
    obtain ⟨w, _, hSeq⟩ := pair_eq_of_mem_of_card_two hS hx
    rw [hSeq] at hy hz; simp at hy hz
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> tauto
  rcases m12 with hp12 | hq12
  · have hq12_ne : q1 ≠ q2 := fun h => h12 (by rw [hE1eq, hE2eq, hp12, h])
    rcases h3in2 hQ q1 hq1 q2 hq2 q3 hq3 with h | h | h
    · exact hq12_ne h
    · have hp31 : p3 ≠ p1 := fun hp => h31 (by rw [hE3eq, hE1eq, hp, h])
      rcases m23 with hp23 | hq23
      · exact hp31 (hp23.symm.trans hp12.symm)
      · exact hq12_ne (h.trans hq23.symm)
    · have hp32 : p3 ≠ p2 := fun hp => h32 (by rw [hE3eq, hE2eq, hp, h])
      rcases m13 with hp13 | hq13
      · exact hp32 (hp13.symm.trans hp12)
      · exact hq12_ne (hq13.trans h.symm)
  · have hp12_ne : p1 ≠ p2 := fun h => h12 (by rw [hE1eq, hE2eq, h, hq12])
    rcases h3in2 hP p1 hp1 p2 hp2 p3 hp3 with h | h | h
    · exact hp12_ne h
    · have hq31 : q3 ≠ q1 := fun hq => h31 (by rw [hE3eq, hE1eq, h, hq])
      rcases m23 with hp23 | hq23
      · exact hp12_ne (h.trans hp23.symm)
      · exact hq31 (hq23.symm.trans hq12.symm)
    · have hq32 : q3 ≠ q2 := fun hq => h32 (by rw [hE3eq, hE2eq, h, hq])
      rcases m13 with hp13 | hq13
      · exact hp12_ne (hp13.trans h.symm)
      · exact hq32 (hq13.symm.trans hq12)

private lemma nat_balanced_comb_bound (e o : ℕ) (he : 2 ≤ e) (heo : e ≤ o) (h5 : 5 ≤ e + o) :
    (e + o) * (e + o - 1) = e * (e - 1) + o * (o - 1) + 2 * e * o ∧
      max 9 (2 * o + 1) + (if e + o = 5 then 3 else 2 * (e + o) - 5) ≤ 2 * e * o := by
  constructor
  · have h1 : e * (e - 1) + e = e * e := by
      cases e with | zero => simp | succ k => simp [Nat.mul_succ]
    have h2 : o * (o - 1) + o = o * o := by
      cases o with | zero => simp | succ k => simp [Nat.mul_succ]
    have h3 : (e + o) * (e + o - 1) + (e + o) = (e + o) * (e + o) := by
      cases h : e + o with | zero => simp | succ k => simp [Nat.mul_succ]
    nlinarith
  · by_cases h5eq : e + o = 5
    · rw [if_pos h5eq]
      have : e = 2 ∧ o = 3 := by omega
      rcases this with ⟨rfl, rfl⟩
      norm_num
    · rw [if_neg h5eq]
      by_cases he2 : e = 2
      · subst he2
        have ho4 : 4 ≤ o := by omega
        rw [max_eq_right (by omega : 9 ≤ 2 * o + 1)]
        omega
      · have he3 : 3 ≤ e := by omega
        have ho3 : 3 ≤ o := by omega
        have hprod : 3 * o ≤ e * o := Nat.mul_le_mul_right o he3
        have hprod2 : 2 * e * o ≥ 2 * o + 2 * e + 2 * o := by nlinarith
        rcases le_total 9 (2 * o + 1) with h | h
        · rw [max_eq_right h]; omega
        · rw [max_eq_left h]; omega

/-- Balanced parity U-edge lower bound: every balanced antipodal-free valid n-set (n >= 6)
modulo an even N = 2M has U_ord >= 2n - 4. -/
private lemma balanced_U_ord_lower_bound {M : ℕ} (hM : 0 < M) {A : Finset (ZMod (2 * M))}
    (hv : IsValidMod A) (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M))))
    (hn5 : 5 ≤ #A)
    (he2 : 2 ≤ #(A.filter fun a => a.val % 2 = 0))
    (ho2 : 2 ≤ #(A.filter fun a => a.val % 2 = 1)) :
    (if #A = 5 then 4 else 2 * #A - 4) ≤
      #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  -- WLOG #(even) ≤ #(odd) by translating by 1 if needed
  wlog hle_eo : #(A.filter fun a => a.val % 2 = 0) ≤ #(A.filter fun a => a.val % 2 = 1) generalizing A
  · let A' := A.image (fun x => x + (1 : ZMod (2 * M)))
    have hinj1 : Function.Injective (fun x : ZMod (2 * M) => x + 1) := fun a b h => by linear_combination h
    have hcard' : #A' = #A := Finset.card_image_of_injective A hinj1
    have hv' : IsValidMod A' := isValidMod_translate hv 1
    have hinj2' : Set.InjOn (fun x => 2 * x) (A' : Set (ZMod (2 * M))) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.1 hy with ⟨b, hb, rfl⟩
      have hab := hinj2 ha hb (by linear_combination hxy)
      rw [hab]
    have hval1 : (1 : ZMod (2 * M)).val % 2 = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]
    have hsw0 : #(A'.filter fun a => a.val % 2 = 0) = #(A.filter fun a => a.val % 2 = 1) := by
      have : A'.filter (fun a => a.val % 2 = 0) = (A.filter fun a => a.val % 2 = 1).image (· + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image, A']
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hx0⟩
          refine ⟨a, ⟨ha, ?_⟩, rfl⟩
          rw [zmod_two_mul_val_mod_two hM] at hx0; omega
        · rintro ⟨a, ⟨ha, ha1⟩, rfl⟩
          refine ⟨⟨a, ha, rfl⟩, ?_⟩
          rw [zmod_two_mul_val_mod_two hM]; omega
      rw [this, Finset.card_image_of_injective _ hinj1]
    have hsw1 : #(A'.filter fun a => a.val % 2 = 1) = #(A.filter fun a => a.val % 2 = 0) := by
      have : A'.filter (fun a => a.val % 2 = 1) = (A.filter fun a => a.val % 2 = 0).image (· + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image, A']
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hx1⟩
          refine ⟨a, ⟨ha, ?_⟩, rfl⟩
          rw [zmod_two_mul_val_mod_two hM] at hx1; omega
        · rintro ⟨a, ⟨ha, ha0⟩, rfl⟩
          refine ⟨⟨a, ha, rfl⟩, ?_⟩
          rw [zmod_two_mul_val_mod_two hM]; omega
      rw [this, Finset.card_image_of_injective _ hinj1]
    have hUeq : #(A'.offDiag.filter fun p => ¬ ∃ u ∈ A', ∃ v ∈ A', 2 * (p.1 - p.2) = u - v) =
        #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
      have hbi : (A'.offDiag.filter fun p => ¬ ∃ u ∈ A', ∃ v ∈ A', 2 * (p.1 - p.2) = u - v) =
          (A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v).image
            (fun p => (p.1 + 1, p.2 + 1)) := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_image, A']
        constructor
        · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hne⟩, hU⟩
          refine ⟨(a, b), ⟨⟨ha, hb, fun h => hne (by dsimp at h; rw [h])⟩, ?_⟩, rfl⟩
          rintro ⟨u, hu, v, hvA, heq⟩
          exact hU ⟨u + 1, ⟨u, hu, rfl⟩, v + 1, ⟨v, hvA, rfl⟩, by linear_combination heq⟩
        · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb, hne⟩, hU⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h => hne (hinj1 h)⟩, ?_⟩
          rintro ⟨u, ⟨u0, hu0, rfl⟩, v, ⟨v0, hv0, rfl⟩, heq2⟩
          exact hU ⟨u0, hu0, v0, hv0, by linear_combination heq2⟩
      rw [hbi, Finset.card_image_of_injective _ (fun p q h =>
        Prod.ext (hinj1 (Prod.mk.inj h).1) (hinj1 (Prod.mk.inj h).2))]
    have hres := this hv' hinj2' (by omega) (by omega) (by omega) (by omega)
    rw [hcard', hUeq] at hres
    exact hres
  let E := A.filter fun a => a.val % 2 = 0
  let O := A.filter fun a => a.val % 2 = 1
  have hEO_dj : Disjoint E O := by
    rw [Finset.disjoint_left]; intro x h1 h2
    have a1 := (Finset.mem_filter.1 h1).2; have a2 := (Finset.mem_filter.1 h2).2; omega
  have hEO_cov : E ∪ O = A := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, E, O]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx; rcases Nat.mod_two_eq_zero_or_one x.val with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hEO_sum : #E + #O = #A := by rw [← Finset.card_union_of_disjoint hEO_dj, hEO_cov]
  let P_L : ZMod (2 * M) × ZMod (2 * M) → Prop :=
    fun p => ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  let L_ord := A.offDiag.filter P_L
  let U_ord := A.offDiag.filter (fun p => ¬ P_L p)
  have hLU : #L_ord + #U_ord = #A * (#A - 1) := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A.offDiag) P_L
    change #L_ord + #U_ord = #A.offDiag at h1
    rw [Finset.offDiag_card, mul_self_sub_self] at h1
    exact h1
  -- Even nonzero differences D_even = (E.offDiag ∪ O.offDiag).image (fun p => p.1 - p.2)
  let SameP := E.offDiag ∪ O.offDiag
  let D_even := SameP.image (fun p => p.1 - p.2)
  have hDeven_card : #D_even ≤ #E * (#E - 1) + #O * (#O - 1) := by
    calc #D_even ≤ #SameP := Finset.card_image_le
      _ ≤ #E.offDiag + #O.offDiag := Finset.card_union_le _ _
      _ = #E * (#E - 1) + #O * (#O - 1) := by
        rw [Finset.offDiag_card, Finset.offDiag_card]
        have h1 : #E * #E - #E = #E * (#E - 1) := by
          cases h : #E with
          | zero => simp
          | succ k => simp [Nat.mul_succ]
        have h2 : #O * #O - #O = #O * (#O - 1) := by
          cases h : #O with
          | zero => simp
          | succ k => simp [Nat.mul_succ]
        rw [h1, h2]
  -- Every p ∈ L_ord maps under f(p) = 2 * (p.1 - p.2) into D_even
  let f : ZMod (2 * M) × ZMod (2 * M) → ZMod (2 * M) := fun p => 2 * (p.1 - p.2)
  have hf_maps : ∀ p ∈ L_ord, f p ∈ D_even := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, ⟨u, hu, v, hvA, heq⟩⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨hp1, hp2, hne⟩
    have huv : u ≠ v := by
      intro h; subst h; exact hne (hinj2 hp1 hp2 (by linear_combination heq))
    have hpar : u.val % 2 = v.val % 2 := by
      have h1 : u = v + 2 * (p.1 - p.2) := by linear_combination -heq
      have h2 := zmod_two_mul_val_mod_two hM v (2 * (p.1 - p.2))
      have h3 := zmod_two_mul_parity_zero hM (p.1 - p.2)
      rw [← h1] at h2; omega
    refine Finset.mem_image.2 ⟨(u, v), ?_, heq.symm⟩
    rcases Nat.mod_two_eq_zero_or_one u.val with h0 | h1
    · exact Finset.mem_union_left _ (Finset.mem_offDiag.2
        ⟨Finset.mem_filter.2 ⟨hu, h0⟩, Finset.mem_filter.2 ⟨hvA, hpar.symm.trans h0⟩, huv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_offDiag.2
        ⟨Finset.mem_filter.2 ⟨hu, h1⟩, Finset.mem_filter.2 ⟨hvA, hpar.symm.trans h1⟩, huv⟩)
  -- Each fiber of f on L_ord has size ≤ 2
  have hfib_le2 : ∀ d ∈ D_even, #(L_ord.filter fun p => f p = d) ≤ 2 := by
    intro d _
    let Fib := L_ord.filter fun p => f p = d
    change #Fib ≤ 2
    by_contra hgt
    obtain ⟨p1, hp1, p2, hp2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < #Fib)
    obtain ⟨p3, hp3⟩ := Finset.card_pos.1 (by
      have : #((Fib.erase p1).erase p2) = #Fib - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h12.symm, hp2⟩),
          Finset.card_erase_of_mem hp1]; omega
      omega : 0 < #((Fib.erase p1).erase p2))
    have h32 : p3 ≠ p2 := (Finset.mem_erase.1 hp3).1
    have h31 : p3 ≠ p1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).1
    have hp3F : p3 ∈ Fib := (Finset.mem_erase.1 (Finset.mem_erase.1 hp3).2).2
    have hdiff_ne : ∀ q1 q2 : ZMod (2 * M) × ZMod (2 * M), q1 ∈ Fib → q2 ∈ Fib → q1 ≠ q2 →
        q1.1 - q1.2 ≠ q2.1 - q2.2 := by
      intro q1 q2 hq1 hq2 hne heq
      have o1 := Finset.mem_offDiag.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hq1).1).1
      have o2 := Finset.mem_offDiag.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hq2).1).1
      have hdi := diff_inj hv hinj2 o1.1 o1.2.1 o2.1 o2.2.1 o1.2.2 heq
      exact hne (Prod.ext hdi.1 hdi.2)
    have hf1 : f p1 = d := (Finset.mem_filter.1 hp1).2
    have hf2 : f p2 = d := (Finset.mem_filter.1 hp2).2
    have hf3 : f p3 = d := (Finset.mem_filter.1 hp3F).2
    have h12M : p2.1 - p2.2 = p1.1 - p1.2 + (M : ZMod (2 * M)) :=
      ((zmod_two_mul_eq_iff hM _ _).1 (hf2.trans hf1.symm)).resolve_left (hdiff_ne p2 p1 hp2 hp1 h12.symm)
    have h13M : p3.1 - p3.2 = p1.1 - p1.2 + (M : ZMod (2 * M)) :=
      ((zmod_two_mul_eq_iff hM _ _).1 (hf3.trans hf1.symm)).resolve_left (hdiff_ne p3 p1 hp3F hp1 h31)
    exact hdiff_ne p2 p3 hp2 hp3F h32.symm (h12M.trans h13M.symm)
  let T2 := D_even.filter fun d => #(L_ord.filter fun p => f p = d) = 2
  have hL_le_Deven_T2 : #L_ord ≤ #D_even + #T2 := by
    have hpart : #L_ord = ∑ d ∈ D_even, #(L_ord.filter fun p => f p = d) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hp => ⟨f p, hf_maps p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro d1 _ d2 _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hpart]
    have hle_sum : ∑ d ∈ D_even, #(L_ord.filter fun p => f p = d) ≤
        ∑ d ∈ D_even, (1 + if #(L_ord.filter fun p => f p = d) = 2 then (1 : ℕ) else 0) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have := hfib_le2 d hd
      split_ifs <;> omega
    calc ∑ d ∈ D_even, #(L_ord.filter fun p => f p = d)
        ≤ ∑ d ∈ D_even, (1 + if #(L_ord.filter fun p => f p = d) = 2 then (1 : ℕ) else 0) := hle_sum
      _ = #D_even + #T2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  -- Define Q_M = { (p1, p2) ∈ A.offDiag × A.offDiag : p1.1 + p2.2 = p2.1 + p1.2 + M }
  let Q_M := (A.offDiag ×ˢ A.offDiag).filter fun pq =>
    pq.1.1 + pq.2.2 = pq.2.1 + pq.1.2 + (M : ZMod (2 * M))
  have h2T2_le_QM : 2 * #T2 ≤ #Q_M := by
    let FibPairs : ZMod (2 * M) → Finset ((ZMod (2 * M) × ZMod (2 * M)) × (ZMod (2 * M) × ZMod (2 * M))) :=
      fun d => (L_ord.filter fun p => f p = d).offDiag
    have hcard_fp : ∀ d ∈ T2, #(FibPairs d) = 2 := by
      intro d hd
      have h2 : #(L_ord.filter fun p => f p = d) = 2 := (Finset.mem_filter.1 hd).2
      dsimp [FibPairs]; rw [Finset.offDiag_card, h2]
    have hdj_fp : Set.PairwiseDisjoint (T2 : Set (ZMod (2 * M))) FibPairs := by
      intro d1 _ d2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro pq h1 h2
      have hf1 : f pq.1 = d1 := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h1).1).2
      have hf2 : f pq.1 = d2 := (Finset.mem_filter.1 (Finset.mem_offDiag.1 h2).1).2
      exact hne (hf1.symm.trans hf2)
    have hsub_qm : T2.biUnion FibPairs ⊆ Q_M := by
      intro pq hpq
      rcases Finset.mem_biUnion.1 hpq with ⟨d, _, hmem⟩
      rcases Finset.mem_offDiag.1 hmem with ⟨hp1, hp2, hne⟩
      have h1O := (Finset.mem_filter.1 (Finset.mem_filter.1 hp1).1).1
      have h2O := (Finset.mem_filter.1 (Finset.mem_filter.1 hp2).1).1
      have hf1 : f pq.1 = d := (Finset.mem_filter.1 hp1).2
      have hf2 : f pq.2 = d := (Finset.mem_filter.1 hp2).2
      have hdiff_ne : pq.1.1 - pq.1.2 ≠ pq.2.1 - pq.2.2 := by
        intro heq
        have o1 := Finset.mem_offDiag.1 h1O
        have o2 := Finset.mem_offDiag.1 h2O
        have hdi := diff_inj hv hinj2 o1.1 o1.2.1 o2.1 o2.2.1 o1.2.2 heq
        exact hne (Prod.ext hdi.1 hdi.2)
      have hMdiff := ((zmod_two_mul_eq_iff hM _ _).1 (hf1.trans hf2.symm)).resolve_left hdiff_ne
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1O, h2O⟩, by linear_combination hMdiff⟩
    calc 2 * #T2 = ∑ _d ∈ T2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ d ∈ T2, #(FibPairs d) := (Finset.sum_congr rfl hcard_fp).symm
      _ = #(T2.biUnion FibPairs) := (Finset.card_biUnion hdj_fp).symm
      _ ≤ #Q_M := Finset.card_le_card hsub_qm
  -- Partition Q_M into Q0 (p1=q2 ∧ p2=q1), Q1a (p1=q2 ∧ p2≠q1), Q1b (p1≠q2 ∧ p2=q1), Q2 (p1≠q2 ∧ p2≠q1)
  let Q0 := Q_M.filter fun pq => pq.1.1 = pq.2.2 ∧ pq.2.1 = pq.1.2
  let Q1a := Q_M.filter fun pq => pq.1.1 = pq.2.2 ∧ pq.2.1 ≠ pq.1.2
  let Q1b := Q_M.filter fun pq => pq.1.1 ≠ pq.2.2 ∧ pq.2.1 = pq.1.2
  let Q2 := Q_M.filter fun pq => pq.1.1 ≠ pq.2.2 ∧ pq.2.1 ≠ pq.1.2
  have hQM_part : #Q_M = #Q0 + #Q1a + #Q1b + #Q2 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Q_M) (fun pq => pq.1.1 = pq.2.2)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := Q_M.filter fun pq => pq.1.1 = pq.2.2) (fun pq => pq.2.1 = pq.1.2)
    have h3 := Finset.card_filter_add_card_filter_not
      (s := Q_M.filter fun pq => pq.1.1 ≠ pq.2.2) (fun pq => pq.2.1 = pq.1.2)
    have e0 : ((Q_M.filter fun pq => pq.1.1 = pq.2.2).filter fun pq => pq.2.1 = pq.1.2) = Q0 := by
      ext pq; simp [Q0, and_assoc]
    have e1a : ((Q_M.filter fun pq => pq.1.1 = pq.2.2).filter fun pq => ¬ pq.2.1 = pq.1.2) = Q1a := by
      ext pq; simp [Q1a, and_assoc]
    have e1b : ((Q_M.filter fun pq => pq.1.1 ≠ pq.2.2).filter fun pq => pq.2.1 = pq.1.2) = Q1b := by
      ext pq; simp [Q1b, and_assoc]
    have e2 : ((Q_M.filter fun pq => pq.1.1 ≠ pq.2.2).filter fun pq => ¬ pq.2.1 = pq.1.2) = Q2 := by
      ext pq; simp [Q2, and_assoc]
    change #(Q_M.filter fun pq => pq.1.1 = pq.2.2) + #(Q_M.filter fun pq => pq.1.1 ≠ pq.2.2) = #Q_M at h1
    rw [e0, e1a] at h2; rw [e1b, e2] at h3; omega
  -- Bound #Q0 ≤ 2
  have hQ0_le2 : #Q0 ≤ 2 := by
    by_cases h0e : Q0 = ∅
    · simp [h0e]
    obtain ⟨r0, hr0⟩ := Finset.nonempty_iff_ne_empty.2 h0e
    have hsub : Q0 ⊆ {r0, (r0.2, r0.1)} := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h0eq := (Finset.mem_filter.1 (Finset.mem_filter.1 hr0).1).2
      have h0c := (Finset.mem_filter.1 hr0).2
      have h1eq := (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).2
      have h1c := (Finset.mem_filter.1 hr).2
      have h2eq : 2 * (r.1.1 - r.1.2) = 2 * (r0.1.1 - r0.1.2) := by
        rw [← h0c.1, h0c.2] at h0eq; rw [← h1c.1, h1c.2] at h1eq
        linear_combination h1eq - h0eq
      have hrO := Finset.mem_offDiag.1 (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hr).1).1).1
      have hr0O := Finset.mem_offDiag.1 (Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hr0).1).1).1
      rcases (zmod_two_mul_eq_iff hM _ _).1 h2eq with heq | heq
      · left
        have hdi := diff_inj hv hinj2 hrO.1 hrO.2.1 hr0O.1 hr0O.2.1 hrO.2.2 heq
        exact Prod.ext (Prod.ext hdi.1 hdi.2)
          (Prod.ext (by rw [h1c.2, h0c.2, hdi.2]) (by rw [← h1c.1, ← h0c.1, hdi.1]))
      · right
        have hrev : r.1.1 - r.1.2 = r0.1.2 - r0.1.1 := by
          rw [← h0c.1, h0c.2] at h0eq
          linear_combination heq + h0eq + zmod_two_mul_M_eq_zero (M := M)
        have hdi := diff_inj hv hinj2 hrO.1 hrO.2.1 hr0O.2.1 hr0O.1 hrO.2.2 hrev
        exact Prod.ext
          (Prod.ext (by dsimp; rw [h0c.2]; exact hdi.1) (by dsimp; rw [← h0c.1]; exact hdi.2))
          (Prod.ext (by dsimp; rw [h1c.2]; exact hdi.2) (by dsimp; rw [← h1c.1]; exact hdi.1))
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  -- Define MAP_E = { E ∈ A.powersetCard 2 : ∃ y ∈ A, y ∉ E ∧ 2 * y = ∑ x ∈ E, x + M }
  let MAP_E := (A.powersetCard 2).filter fun E => ∃ y ∈ A, y ∉ E ∧ 2 * y = ∑ x ∈ E, x + (M : ZMod (2 * M))
  -- #Q1a = #Q1b ≤ 2 * #MAP_E
  have hQ1a_le : #Q1a ≤ 2 * #MAP_E := by
    have hmap : ∀ pq ∈ Q1a, ({pq.2.1, pq.1.2} : Finset (ZMod (2 * M))) ∈ MAP_E := by
      intro pq hpq
      rcases Finset.mem_filter.1 hpq with ⟨hQM, heq1, hne2⟩
      rcases Finset.mem_filter.1 hQM with ⟨hprod, hsum⟩
      rcases Finset.mem_product.1 hprod with ⟨hO1, hO2⟩
      rcases Finset.mem_offDiag.1 hO1 with ⟨hp1, hq1, hne1⟩
      rcases Finset.mem_offDiag.1 hO2 with ⟨hp2, hq2, hne2'⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, Finset.card_pair hne2⟩,
        pq.1.1, hp1, ?_, ?_⟩
      · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by rw [heq1]; exact hne2'.symm, hne1⟩
      · rw [Finset.sum_pair hne2]; rw [← heq1] at hsum; linear_combination hsum
    have hpart : #Q1a = ∑ E ∈ MAP_E, #(Q1a.filter fun pq => ({pq.2.1, pq.1.2} : Finset _) = E) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext pq; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun h => ⟨{pq.2.1, pq.1.2}, hmap pq h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro E1 _ E2 _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro pq h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hpart]
    calc ∑ E ∈ MAP_E, #(Q1a.filter fun pq => ({pq.2.1, pq.1.2} : Finset _) = E)
        ≤ ∑ _E ∈ MAP_E, 2 := by
          refine Finset.sum_le_sum fun E hE => ?_
          rcases Finset.mem_filter.1 hE with ⟨hE2, y0, hy0A, _, hy0eq⟩
          obtain ⟨u1, hu1⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hE2).2]; omega)
          obtain ⟨u2, hu21, hEeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hE2).2 hu1
          have hsub : (Q1a.filter fun pq => ({pq.2.1, pq.1.2} : Finset _) = E) ⊆
              {((y0, u1), (u2, y0)), ((y0, u2), (u1, y0))} := by
            intro pq hpq
            rcases Finset.mem_filter.1 hpq with ⟨hQ1, hpair⟩
            rcases Finset.mem_filter.1 hQ1 with ⟨hQM, heq1, hne2⟩
            rcases Finset.mem_filter.1 hQM with ⟨hprod, hsum⟩
            have hp1A : pq.1.1 ∈ A := (Finset.mem_offDiag.1 (Finset.mem_product.1 hprod).1).1
            have hy_eq : pq.1.1 = y0 := by
              apply hinj2 hp1A hy0A
              rw [← heq1] at hsum
              have hsp : ∑ x ∈ E, x = pq.2.1 + pq.1.2 := by rw [← hpair, Finset.sum_pair hne2]
              linear_combination hsum - hsp - hy0eq
            have hm1 : pq.2.1 ∈ E := by rw [← hpair]; simp
            have hm2 : pq.1.2 ∈ E := by rw [← hpair]; simp
            rw [hEeq] at hm1 hm2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hm1 with hm1 | hm1 <;> rcases hm2 with hm2 | hm2
            · exact absurd (hm1.trans hm2.symm) hne2
            · right; exact Prod.ext (Prod.ext hy_eq hm2) (Prod.ext hm1 (heq1.symm.trans hy_eq))
            · left; exact Prod.ext (Prod.ext hy_eq hm2) (Prod.ext hm1 (heq1.symm.trans hy_eq))
            · exact absurd (hm1.trans hm2.symm) hne2
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      _ = 2 * #MAP_E := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hQ1b_eq : #Q1b = #Q1a := by
    have hsw : Q1b = Q1a.image Prod.swap := by
      ext ⟨p1, p2⟩
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Q1b, Q1a, Q_M]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, hsum⟩, hne1, heq2⟩
        refine ⟨(p2, p1), ⟨⟨⟨h2, h1⟩, ?_⟩, heq2, hne1⟩, rfl⟩
        linear_combination -hsum - zmod_two_mul_M_eq_zero (M := M)
      · rintro ⟨⟨q1, q2⟩, ⟨⟨⟨h1, h2⟩, hsum⟩, heq1, hne2⟩, hsw'⟩
        rcases Prod.mk.inj hsw' with ⟨rfl, rfl⟩
        refine ⟨⟨⟨h2, h1⟩, ?_⟩, hne2, heq1⟩
        linear_combination -hsum - zmod_two_mul_M_eq_zero (M := M)
    rw [hsw, Finset.card_image_of_injective Q1a Prod.swap_injective]
  -- Define MPairs = { (P, Q) ∈ A.powersetCard 2 × A.powersetCard 2 : Disjoint P Q ∧ ∑ Q - ∑ P = M }
  let MPairs := ((A.powersetCard 2) ×ˢ (A.powersetCard 2)).filter fun pq =>
    Disjoint pq.1 pq.2 ∧ ∑ x ∈ pq.2, x - ∑ x ∈ pq.1, x = (M : ZMod (2 * M))
  have hMP_le2 : #MPairs ≤ 2 :=
    u_pair_le_two_of_two_mul_zero hv hinj2 (zmod_two_mul_M_eq_zero (M := M)) MPairs (fun pq hpq => by
      rcases Finset.mem_filter.1 hpq with ⟨hprod, hdj, hsum⟩
      rcases Finset.mem_product.1 hprod with ⟨h1, h2⟩
      exact ⟨h1, h2, hdj, hsum⟩)
  -- Each pq ∈ Q2 maps to ({pq.2.1, pq.1.2}, {pq.1.1, pq.2.2}) ∈ MPairs, at most 4 per element of MPairs!
  have hQ2_le : #Q2 ≤ 4 * #MPairs := by
    have hmap : ∀ pq ∈ Q2, (({pq.2.1, pq.1.2} : Finset (ZMod (2 * M))),
        ({pq.1.1, pq.2.2} : Finset (ZMod (2 * M)))) ∈ MPairs := by
      intro pq hpq
      rcases Finset.mem_filter.1 hpq with ⟨hQM, hne1, hne2⟩
      rcases Finset.mem_filter.1 hQM with ⟨hprod, hsum⟩
      rcases Finset.mem_product.1 hprod with ⟨hO1, hO2⟩
      rcases Finset.mem_offDiag.1 hO1 with ⟨hp1, hq1, hne_1⟩
      rcases Finset.mem_offDiag.1 hO2 with ⟨hp2, hq2, hne_2⟩
      have hP : ({pq.2.1, pq.1.2} : Finset _) ∈ A.powersetCard 2 :=
        Finset.mem_powersetCard.2 ⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption,
          Finset.card_pair hne2⟩
      have hQ : ({pq.1.1, pq.2.2} : Finset _) ∈ A.powersetCard 2 :=
        Finset.mem_powersetCard.2 ⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption,
          Finset.card_pair hne1⟩
      have hdiff : ∑ x ∈ ({pq.1.1, pq.2.2} : Finset _), x - ∑ x ∈ ({pq.2.1, pq.1.2} : Finset _), x =
          (M : ZMod (2 * M)) := by
        rw [Finset.sum_pair hne1, Finset.sum_pair hne2]; linear_combination hsum
      have hdj : Disjoint ({pq.2.1, pq.1.2} : Finset _) ({pq.1.1, pq.2.2} : Finset _) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
        · have heq : pq.2.2 = pq.1.2 + (M : ZMod (2 * M)) := by rw [← h] at hsum; linear_combination hsum
          have h2eq : 2 * pq.2.2 = 2 * pq.1.2 := by
            linear_combination 2 * heq + zmod_two_mul_M_eq_zero (M := M)
          exact zmod_M_ne_zero hM (by rw [hinj2 hq2 hq1 h2eq] at heq; linear_combination -heq)
        · exact hne_2 h
        · exact hne_1 h.symm
        · have heq : pq.1.1 = pq.2.1 + (M : ZMod (2 * M)) := by rw [← h] at hsum; linear_combination hsum
          have h2eq : 2 * pq.1.1 = 2 * pq.2.1 := by
            linear_combination 2 * heq + zmod_two_mul_M_eq_zero (M := M)
          exact zmod_M_ne_zero hM (by rw [hinj2 hp1 hp2 h2eq] at heq; linear_combination -heq)
      exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hP, hQ⟩, hdj, hdiff⟩
    have hpart : #Q2 = ∑ PQ ∈ MPairs,
        #(Q2.filter fun pq => (({pq.2.1, pq.1.2} : Finset _), ({pq.1.1, pq.2.2} : Finset _)) = PQ) := by
      rw [← Finset.card_biUnion]
      · congr 1; ext pq; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun h => ⟨({pq.2.1, pq.1.2}, {pq.1.1, pq.2.2}), hmap pq h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro a _ b _ hne
        rw [Function.onFun, Finset.disjoint_left]; intro pq h1 h2
        exact hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    rw [hpart]
    calc ∑ PQ ∈ MPairs, #(Q2.filter fun pq => (({pq.2.1, pq.1.2} : Finset _), ({pq.1.1, pq.2.2} : Finset _)) = PQ)
        ≤ ∑ _PQ ∈ MPairs, 4 := by
          refine Finset.sum_le_sum fun PQ hPQ => ?_
          rcases Finset.mem_filter.1 hPQ with ⟨hprod, _, _⟩
          rcases Finset.mem_product.1 hprod with ⟨hP, hQ⟩
          obtain ⟨a1, ha1⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hP).2]; omega)
          obtain ⟨a2, _, hPeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hP).2 ha1
          obtain ⟨b1, hb1⟩ := Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hQ).2]; omega)
          obtain ⟨b2, _, hQeq⟩ := pair_eq_of_mem_of_card_two (Finset.mem_powersetCard.1 hQ).2 hb1
          have hsub : (Q2.filter fun pq => (({pq.2.1, pq.1.2} : Finset _), ({pq.1.1, pq.2.2} : Finset _)) = PQ) ⊆
              {((b1, a1), (a2, b2)), ((b1, a2), (a1, b2)), ((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} := by
            intro pq hpq
            rcases Finset.mem_filter.1 hpq with ⟨hQ2m, hpeq⟩
            rcases Finset.mem_filter.1 hQ2m with ⟨_, hne1, hne2⟩
            have h1 := (Prod.mk.inj hpeq).1
            have h2 := (Prod.mk.inj hpeq).2
            have ha_21 : pq.2.1 ∈ PQ.1 := by rw [← h1]; simp
            have ha_12 : pq.1.2 ∈ PQ.1 := by rw [← h1]; simp
            have hb_11 : pq.1.1 ∈ PQ.2 := by rw [← h2]; simp
            have hb_22 : pq.2.2 ∈ PQ.2 := by rw [← h2]; simp
            rw [hPeq] at ha_21 ha_12; rw [hQeq] at hb_11 hb_22
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha_21 ha_12 hb_11 hb_22 ⊢
            rcases hb_11 with hb11 | hb11 <;> rcases hb_22 with hb22 | hb22
            · exact absurd (hb11.trans hb22.symm) hne1
            · rcases ha_12 with ha12 | ha12 <;> rcases ha_21 with ha21 | ha21
              · exact absurd (ha21.trans ha12.symm) hne2
              · left; exact Prod.ext (Prod.ext hb11 ha12) (Prod.ext ha21 hb22)
              · right; left; exact Prod.ext (Prod.ext hb11 ha12) (Prod.ext ha21 hb22)
              · exact absurd (ha21.trans ha12.symm) hne2
            · rcases ha_12 with ha12 | ha12 <;> rcases ha_21 with ha21 | ha21
              · exact absurd (ha21.trans ha12.symm) hne2
              · right; right; left; exact Prod.ext (Prod.ext hb11 ha12) (Prod.ext ha21 hb22)
              · right; right; right; exact Prod.ext (Prod.ext hb11 ha12) (Prod.ext ha21 hb22)
              · exact absurd (ha21.trans ha12.symm) hne2
            · exact absurd (hb11.trans hb22.symm) hne1
          exact le_trans (Finset.card_le_card hsub) (by
            calc #({((b1, a1), (a2, b2)), ((b1, a2), (a1, b2)), ((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} : Finset _)
                ≤ #({((b1, a2), (a1, b2)), ((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} : Finset _) + 1 := Finset.card_insert_le _ _
              _ ≤ #({((b2, a1), (a2, b1)), ((b2, a2), (a1, b1))} : Finset _) + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
              _ ≤ 2 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1
              _ = 4 := rfl)
      _ = 4 * #MPairs := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- MAP_E is an intersecting family of 2-subsets!
  have hMAP_int : ∀ E1 ∈ MAP_E, ∀ E2 ∈ MAP_E, ¬ Disjoint E1 E2 := by
    intro E1 hE1 E2 hE2 hdj
    rcases Finset.mem_filter.1 hE1 with ⟨hE1_2, y1, hy1, _, heq1⟩
    rcases Finset.mem_filter.1 hE2 with ⟨hE2_2, y2, hy2, _, heq2⟩
    have hU4 : E1 ∪ E2 ∈ A.powersetCard 4 := by
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.union_subset (Finset.mem_powersetCard.1 hE1_2).1 (Finset.mem_powersetCard.1 hE2_2).1,
        by rw [Finset.card_union_of_disjoint hdj, (Finset.mem_powersetCard.1 hE1_2).2,
          (Finset.mem_powersetCard.1 hE2_2).2]⟩
    apply no_two_plus_two_pair_eq_four hv hy1 hy2 hU4
    rw [Finset.sum_union hdj]
    linear_combination heq1 + heq2 + zmod_two_mul_M_eq_zero (M := M)
  have hO3 : 3 ≤ #O := by
    change #E ≤ #O at hle_eo
    omega
  -- Bound #Q_M ≤ max 18 (2 + 4 * #O)
  have hQM_le : #Q_M ≤ max 18 (2 + 4 * #O) := by
    by_cases hMP0 : #MPairs = 0
    · -- Case B: MPairs = ∅, so #Q2 = 0; bound #MAP_E ≤ #O using intersecting_pairs_star_or_le_three
      have hQ2_0 : #Q2 = 0 := by omega
      have hMAP_le_O : #MAP_E ≤ #O := by
        rcases intersecting_pairs_star_or_le_three MAP_E
            (fun E hE => (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hE).1).2) hMAP_int with
          hle3 | ⟨w, hw⟩
        · omega
        · -- Every E ∈ MAP_E is {w, z} with z.val % 2 = (w.val + M) % 2
          let S_par := A.filter fun z => z.val % 2 = (w.val + M) % 2
          have hSpar_le : #S_par ≤ #O := by
            rcases Nat.mod_two_eq_zero_or_one (w.val + M) with h0 | h1
            · have : S_par = E := by ext z; simp [S_par, E, h0]
              rw [this]; exact hle_eo
            · have : S_par = O := by ext z; simp [S_par, O, h1]
              rw [this]
          have hsub : MAP_E ⊆ S_par.image (fun z => ({w, z} : Finset (ZMod (2 * M)))) := by
            intro E0 hE0
            rcases Finset.mem_filter.1 hE0 with ⟨hE0_2, y, _, _, heq⟩
            obtain ⟨z, hzw, hEeq⟩ := pair_eq_of_mem_of_card_two
              (Finset.mem_powersetCard.1 hE0_2).2 (hw E0 hE0)
            have hzA : z ∈ A := (Finset.mem_powersetCard.1 hE0_2).1 (by rw [hEeq]; simp)
            rw [hEeq, Finset.sum_pair hzw.symm] at heq
            have hpar : z.val % 2 = (w.val + M) % 2 := by
              have h0 := zmod_two_mul_parity_zero hM y
              rw [heq, zmod_two_mul_val_mod_two hM] at h0
              have h1 := zmod_two_mul_val_mod_two hM w z
              have hMval : (M : ZMod (2 * M)).val = M := by
                rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
              rw [hMval] at h0; omega
            exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨hzA, hpar⟩, hEeq.symm⟩
          calc #MAP_E ≤ #(S_par.image fun z => ({w, z} : Finset _)) := Finset.card_le_card hsub
            _ ≤ #S_par := Finset.card_image_le
            _ ≤ #O := hSpar_le
      have : #Q_M ≤ 2 + 4 * #O := by omega
      exact le_trans this (le_max_right _ _)
    · -- Case A: MPairs nonempty → #MAP_E ≤ 2 → #Q_M ≤ 2 + 8 + 8 = 18!
      obtain ⟨PQ, hPQ⟩ := Finset.card_pos.1 (by omega : 0 < #MPairs)
      rcases Finset.mem_filter.1 hPQ with ⟨hprod, hdjPQ, hsumPQ⟩
      rcases Finset.mem_product.1 hprod with ⟨hP2, hQ2'⟩
      have hMAP_meets : ∀ E0 ∈ MAP_E, ¬ Disjoint E0 PQ.1 ∧ ¬ Disjoint E0 PQ.2 := by
        intro E0 hE0
        rcases Finset.mem_filter.1 hE0 with ⟨hE0_2, y, hyA, _, heq⟩
        constructor
        · intro hdj
          have hU4 : E0 ∪ PQ.1 ∈ A.powersetCard 4 := by
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.union_subset (Finset.mem_powersetCard.1 hE0_2).1 (Finset.mem_powersetCard.1 hP2).1,
              by rw [Finset.card_union_of_disjoint hdj, (Finset.mem_powersetCard.1 hE0_2).2,
                (Finset.mem_powersetCard.1 hP2).2]⟩
          apply no_two_plus_two_eq_four hv hyA hQ2' hU4
          rw [Finset.sum_union hdj]
          linear_combination heq + hsumPQ + zmod_two_mul_M_eq_zero (M := M)
        · intro hdj
          have hU4 : E0 ∪ PQ.2 ∈ A.powersetCard 4 := by
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.union_subset (Finset.mem_powersetCard.1 hE0_2).1 (Finset.mem_powersetCard.1 hQ2').1,
              by rw [Finset.card_union_of_disjoint hdj, (Finset.mem_powersetCard.1 hE0_2).2,
                (Finset.mem_powersetCard.1 hQ2').2]⟩
          apply no_two_plus_two_eq_four hv hyA hP2 hU4
          rw [Finset.sum_union hdj]
          linear_combination heq - hsumPQ
      have hMAP_le2 : #MAP_E ≤ 2 :=
        intersecting_k22_le_two MAP_E PQ.1 PQ.2
          (Finset.mem_powersetCard.1 hP2).2 (Finset.mem_powersetCard.1 hQ2').2 hdjPQ
          (fun E hE => (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hE).1).2)
          hMAP_meets hMAP_int
      have : #Q_M ≤ 18 := by omega
      exact le_trans this (le_max_left _ _)
  -- Now #T2 ≤ max 9 (2 * #O + 1), so #U_ord ≥ 2 * #E * #O - max 9 (2 * #O + 1) ≥ 2 * #A - 5!
  have hT2_le : #T2 ≤ max 9 (2 * #O + 1) := by
    have : 2 * #T2 ≤ max 18 (2 + 4 * #O) := le_trans h2T2_le_QM hQM_le
    rcases le_total 18 (2 + 4 * #O) with h | h
    · rw [max_eq_right h] at this
      have : #T2 ≤ 2 * #O + 1 := by omega
      exact le_trans this (le_max_right _ _)
    · rw [max_eq_left h] at this
      have : #T2 ≤ 9 := by omega
      exact le_trans this (le_max_left _ _)
  have hU_ge_odd : (if #A = 5 then 3 else 2 * #A - 5) ≤ #U_ord := by
    have hnb := nat_balanced_comb_bound #E #O (by exact he2) (by exact hle_eo) (by omega)
    rw [hEO_sum] at hnb
    split_ifs at hnb ⊢ <;> omega
  -- Finally, U_ord is even, so odd lower bound bumps by 1!
  have hU_even : Even #U_ord := by
    apply even_card_of_swap_inv
    rintro ⟨a, b⟩ hp
    rcases Finset.mem_filter.1 hp with ⟨hpO, hUa⟩
    rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩, ?_⟩, ?_⟩
    · rintro ⟨u, hu, v, hvA, heq⟩
      exact hUa ⟨v, hvA, u, hu, by dsimp [Prod.swap] at heq; linear_combination -heq⟩
    · intro h; exact hne (Prod.mk.inj h).1.symm
  rcases hU_even with ⟨k, hk⟩
  change #U_ord = k + k at hk
  change (if #A = 5 then 4 else 2 * #A - 4) ≤ #U_ord
  split_ifs at hU_ge_odd ⊢ <;> omega

end BalancedUEdges

section AnalyticBounds

private lemma inj2_of_odd {N : ℕ} (hodd : N % 2 = 1) (A : Finset (ZMod N)) :
    Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)) := by
  have hcop : Nat.Coprime 2 N := (Nat.coprime_two_left).2 (Nat.odd_iff.2 hodd)
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 hcop
  intro x _ y _ hxy
  exact hu.mul_left_cancel hxy

private lemma card_sum2_bound {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) :
    #A + (#A).choose 2 ≤ #(A + A) := by
  classical
  let D := A.image (fun x => 2 * x)
  let P := (A.powersetCard 2).image (fun s => ∑ x ∈ s, x)
  have hDsub : D ⊆ A + A := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    exact Finset.mem_add.2 ⟨x, hx, x, hx, by ring⟩
  have hPsub : P ⊆ A + A := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨s, hs, rfl⟩
    rcases Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2 with ⟨a, b, hab, rfl⟩
    have hsub := (Finset.mem_powersetCard.1 hs).1
    rw [Finset.sum_pair hab]
    exact Finset.mem_add.2 ⟨a, hsub (by simp), b, hsub (by simp), rfl⟩
  have hdj : Disjoint D P := by
    rw [Finset.disjoint_left]
    intro y hyD hyP
    rcases Finset.mem_image.1 hyD with ⟨x, hxA, rfl⟩
    rcases Finset.mem_image.1 hyP with ⟨s, hs, hsum⟩
    rcases Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hs).2 with ⟨a, b, hab, rfl⟩
    have hsub := (Finset.mem_powersetCard.1 hs).1
    rw [Finset.sum_pair hab] at hsum
    have h := no_3ap hv hinj2 (hsub (by simp)) (hsub (by simp)) hxA hsum
    exact hab (h.1.trans h.2.symm)
  have hDcard : #D = #A := Finset.card_image_of_injOn hinj2
  have hPcard : #P = (#A).choose 2 := card_powersetCard_sum hv 2
  calc #A + (#A).choose 2 = #D + #P := by rw [hDcard, hPcard]
    _ = #(D ∪ P) := (Finset.card_union_of_disjoint hdj).symm
    _ ≤ #(A + A) := Finset.card_le_card (Finset.union_subset hDsub hPsub)

private lemma valid_af_bound_3 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (hcard : #A = 3) : 6 ≤ N := by
  have h2 := card_sum2_bound hv hinj2
  have hr1 := self_multiset_repr A
  have hr2 := add_multiset_repr hr1 hr1
  have hc := complement_inter_le hN hv (by omega : 1 + 2 = #A) hr1 hr2
  rw [hcard] at h2 hc; norm_num [Nat.choose] at h2 hc; omega

private lemma valid_af_bound_4 {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (hcard : #A = 4) : 14 ≤ N := by
  have h2 := card_sum2_bound hv hinj2
  have hr1 := self_multiset_repr A
  have hr2 := add_multiset_repr hr1 hr1
  have hc := complement_inter_le hN hv (by omega : 2 + 2 = #A) hr2 hr2
  rw [hcard] at h2 hc; norm_num [Nat.choose] at h2 hc; omega

private lemma valid_af_bound_5_U {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (hcard : #A = 5) :
    60 + #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤ 2 * N := by
  have h2 := card_sum2_bound hv hinj2
  have h3 := card_sum3_bound hv hinj2
  have hr1 := self_multiset_repr A
  have hr2 := add_multiset_repr hr1 hr1
  have hr3 := add_multiset_repr hr2 hr1
  have hc := complement_inter_le hN hv (by omega : 2 + 3 = #A) hr2 hr3
  rw [hcard] at h2 h3 hc
  have hc2 : (5 : ℕ).choose 2 = 10 := by decide
  have hc3 : (5 : ℕ).choose 3 = 10 := by decide
  rw [hc2] at h2 hc; rw [hc3] at h3
  omega

private lemma valid_af_bound_6_U {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (hcard : #A = 6) :
    62 + #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤ N := by
  have h3 := card_sum3_bound hv hinj2
  have hr1 := self_multiset_repr A
  have hr2 := add_multiset_repr hr1 hr1
  have hr3 := add_multiset_repr hr2 hr1
  have hc := complement_inter_le hN hv (by omega : 3 + 3 = #A) hr3 hr3
  rw [hcard] at h3 hc
  have hc2 : (6 : ℕ).choose 2 = 15 := by decide
  have hc3 : (6 : ℕ).choose 3 = 20 := by decide
  rw [hc2, hc3] at h3; rw [hc3] at hc
  omega

private lemma valid_af_bound_7_U {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (hcard : #A = 7) :
    714 + 5 * #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤ 6 * N := by
  have h3 := card_sum3_bound hv hinj2
  have h4 := card_sum4_bound hv hinj2 (by omega)
  have hr1 := self_multiset_repr A
  have hr2 := add_multiset_repr hr1 hr1
  have hr3 := add_multiset_repr hr2 hr1
  have hr4 := add_multiset_repr hr3 hr1
  have hc := complement_inter_le hN hv (by omega : 3 + 4 = #A) hr3 hr4
  rw [hcard] at h3 h4 hc
  have hc2 : (7 : ℕ).choose 2 = 21 := by decide
  have hc3 : (7 : ℕ).choose 3 = 35 := by decide
  have hc4 : (7 : ℕ).choose 4 = 35 := by decide
  rw [hc2, hc3] at h3; rw [hc2, hc3, hc4] at h4; rw [hc3] at hc
  omega

private lemma valid_af_bound_8_U {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (hcard : #A = 8) :
    238 + #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤ N := by
  have h4 := card_sum4_bound hv hinj2 (by omega)
  have hr1 := self_multiset_repr A
  have hr2 := add_multiset_repr hr1 hr1
  have hr3 := add_multiset_repr hr2 hr1
  have hr4 := add_multiset_repr hr3 hr1
  have hc := complement_inter_le hN hv (by omega : 4 + 4 = #A) hr4 hr4
  rw [hcard] at h4 hc
  have hc2 : (8 : ℕ).choose 2 = 28 := by decide
  have hc3 : (8 : ℕ).choose 3 = 56 := by decide
  have hc4 : (8 : ℕ).choose 4 = 70 := by decide
  rw [hc2, hc3, hc4] at h4; rw [hc4] at hc
  omega

private lemma valid_bal_af_bound {M : ℕ} (hM : 0 < M) {A : Finset (ZMod (2 * M))}
    (hv : IsValidMod A) (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M))))
    (he2 : 2 ≤ #(A.filter fun a => a.val % 2 = 0))
    (ho2 : 2 ≤ #(A.filter fun a => a.val % 2 = 1)) :
    (#A = 5 → 32 ≤ 2 * M) ∧ (#A = 6 → 70 ≤ 2 * M) ∧
    (#A = 7 → 128 ≤ 2 * M) ∧ (#A = 8 → 250 ≤ 2 * M) := by
  refine ⟨fun h5 => ?_, fun h6 => ?_, fun h7 => ?_, fun h8 => ?_⟩
  · have hU := balanced_U_ord_lower_bound hM hv hinj2 (by omega) he2 ho2
    have hb := valid_af_bound_5_U (by omega) hv hinj2 h5
    rw [h5] at hU; simp only [ite_true] at hU; omega
  · have hU := balanced_U_ord_lower_bound hM hv hinj2 (by omega) he2 ho2
    have hb := valid_af_bound_6_U (by omega) hv hinj2 h6
    rw [h6] at hU; simp only [show ¬(6 = 5) by decide, ite_false] at hU; omega
  · have hU := balanced_U_ord_lower_bound hM hv hinj2 (by omega) he2 ho2
    have hb := valid_af_bound_7_U (by omega) hv hinj2 h7
    rw [h7] at hU; simp only [show ¬(7 = 5) by decide, ite_false] at hU; omega
  · have hU := balanced_U_ord_lower_bound hM hv hinj2 (by omega) he2 ho2
    have hb := valid_af_bound_8_U (by omega) hv hinj2 h8
    rw [h8] at hU; simp only [show ¬(8 = 5) by decide, ite_false] at hU; omega

private lemma isValidMod_subset {N : ℕ} {A B : Finset (ZMod N)}
    (hv : IsValidMod A) (hBA : B ⊆ A) : IsValidMod B := by
  classical
  intro m hm_card hm_sum
  let m' : ZMod N → ℕ := fun x => if x ∈ B then m x else 1
  have hm'_card : ∑ x ∈ A, m' x = #A := by
    have hsplit : ∑ x ∈ A, m' x = ∑ x ∈ B, m' x + ∑ x ∈ A \ B, m' x := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hBA]
    rw [hsplit]
    have h1 : ∑ x ∈ B, m' x = ∑ x ∈ B, m x := Finset.sum_congr rfl fun x hx => if_pos hx
    have h2 : ∑ x ∈ A \ B, m' x = #(A \ B) := by
      have : ∀ x ∈ A \ B, m' x = 1 := fun x hx => if_neg (Finset.mem_sdiff.1 hx).2
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
    rw [h1, h2, hm_card, Finset.card_sdiff_of_subset hBA]
    have := Finset.card_le_card hBA
    omega
  have hm'_sum : ∑ x ∈ A, (m' x : ZMod N) * x = ∑ x ∈ A, x := by
    have hsplit1 : ∑ x ∈ A, (m' x : ZMod N) * x =
        ∑ x ∈ B, (m' x : ZMod N) * x + ∑ x ∈ A \ B, (m' x : ZMod N) * x := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hBA]
    have hsplit2 : ∑ x ∈ A, x = ∑ x ∈ B, x + ∑ x ∈ A \ B, x := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hBA]
    rw [hsplit1, hsplit2]
    have h1 : ∑ x ∈ B, (m' x : ZMod N) * x = ∑ x ∈ B, (m x : ZMod N) * x :=
      Finset.sum_congr rfl fun x hx => by simp [m', hx]
    have h2 : ∑ x ∈ A \ B, (m' x : ZMod N) * x = ∑ x ∈ A \ B, x :=
      Finset.sum_congr rfl fun x hx => by simp [m', (Finset.mem_sdiff.1 hx).2]
    rw [h1, h2, hm_sum]
  have hm'1 := hv m' hm'_card hm'_sum
  intro x hxB
  have := hm'1 x (hBA hxB)
  simpa [m', hxB] using this

end AnalyticBounds

section OnAxesReduction
private def Cross {α : Type} (f g h : α → ℕ) (u v : α) : Prop :=
  f u = f v ∧ g u ≠ g v ∧ h u ≠ h v

private def Axes {α : Type} (A : Finset α) (f g h : α → ℕ) : Prop :=
  ∃ a b c : ℕ, ∀ x ∈ A,
    (f x = a ∧ g x = b) ∨ (f x = a ∧ h x = c) ∨ (g x = b ∧ h x = c)

private def Four {α : Type} (A : Finset α) (f g h : α → ℕ) : Prop :=
  ∃ a a' b b' c c' : ℕ, ∀ x ∈ A,
    (f x = a ∧ g x = b ∧ h x = c) ∨
    (f x = a ∧ g x = b' ∧ h x = c') ∨
    (f x = a' ∧ g x = b ∧ h x = c') ∨
    (f x = a' ∧ g x = b' ∧ h x = c)

private theorem cross_exists {α : Type} (A : Finset α) (f g h : α → ℕ)
    {zero : α} (hz : zero ∈ A)
    (hf : ∃ u ∈ A, f u ≠ f zero) (hg : ∃ v ∈ A, g v ≠ g zero)
    (adj : ∀ u ∈ A, ∀ v ∈ A, f u = f v ∨ g u = g v ∨ h u = h v) :
    ∃ u ∈ A, ∃ v ∈ A, Cross f g h u v ∨ Cross g f h u v ∨ Cross h f g u v := by
  by_contra hex
  have no u (hu : u ∈ A) v (hv : v ∈ A) :
      ¬ (Cross f g h u v ∨ Cross g f h u v ∨ Cross h f g u v) :=
    fun hh => hex ⟨u,hu,v,hv,hh⟩
  obtain ⟨u,hu,huf⟩ := hf
  obtain ⟨v,hv,hvg⟩ := hg
  have hu0 := adj u hu zero hz
  have hv0 := adj v hv zero hz
  have hnu := no u hu zero hz
  have hnv := no v hv zero hz
  have huv := no u hu v hv
  simp only [Cross] at hnu hnv huv
  grind

private theorem shape_of_cross {α : Type} (A : Finset α) (f g h : α → ℕ)
    (adj : ∀ u ∈ A, ∀ v ∈ A, f u = f v ∨ g u = g v ∨ h u = h v)
    {u v : α} (hu : u ∈ A) (hv : v ∈ A)
    (hcross : Cross f g h u v) (hvar : ∃ w ∈ A, f w ≠ f u) :
    Axes A f g h ∨ Four A f g h := by
  obtain ⟨hfv,hg,hv'⟩ := hcross
  have off x (hx : x ∈ A) (hn : f x ≠ f u) :
      (g x = g u ∧ h x = h v) ∨ (g x = g v ∧ h x = h u) := by
    have hu' := adj x hx u hu
    have hv'' := adj x hx v hv
    grind
  have axes {b c : ℕ} {w : α} (hw : w ∈ A) (hfw : f w ≠ f u)
      (hgw : g w = b) (hhw : h w = c)
      (honly : ∀ x ∈ A, f x ≠ f u → g x = b ∧ h x = c) :
      Axes A f g h := by
    refine ⟨f u,b,c,?_⟩
    intro x hx
    by_cases hfx : f x = f u
    · have hwx := adj x hx w hw
      grind
    · exact Or.inr (Or.inr (honly x hx hfx))
  by_cases l : ∃ w ∈ A, f w ≠ f u ∧ g w = g u ∧ h w = h v
  · obtain ⟨w,hw,hfw,hgw,hhw⟩ := l
    by_cases r : ∃ z ∈ A, f z ≠ f u ∧ g z = g v ∧ h z = h u
    · obtain ⟨z,hz,hfz,hgz,hhz⟩ := r
      have hwz := adj w hw z hz
      have hsame : f w = f z := by grind
      refine Or.inr ⟨f u, f w, g u, g v, h u, h v, ?_⟩
      intro x hx
      have hxw := adj x hx w hw
      have hxz := adj x hx z hz
      by_cases hfx : f x = f u
      · grind
      · have hh := off x hx hfx
        grind
    · refine Or.inl (axes hw hfw hgw hhw ?_)
      intro x hx hnx
      rcases off x hx hnx with hl | hr
      · exact hl
      · exact (r ⟨x,hx,hnx,hr⟩).elim
  · obtain ⟨w,hw,hfw⟩ := hvar
    have honly (x : α) (hx : x ∈ A) (hfx : f x ≠ f u) :
        g x = g v ∧ h x = h u := by
      rcases off x hx hfx with h | h
      · exact (l ⟨x,hx,hfx,h⟩).elim
      · exact h
    exact Or.inl (axes hw hfw (honly w hw hfw).1 (honly w hw hfw).2 honly)

private def residue {N : ℕ} (p : ℕ) (a : ZMod N) : ℕ := a.val % p

private theorem nonconstant {N p : ℕ} [NeZero N] (hp : p.Prime) (hd : p ∣ N)
    {A : Finset (ZMod N)} (hA : AddSubgroup.closure (A : Set (ZMod N)) = ⊤) :
    ∃ x ∈ A, residue p x ≠ residue p (0 : ZMod N) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom hd (ZMod p)
  by_contra! hn
  have hker : (A : Set (ZMod N)) ⊆ f.toAddMonoidHom.ker := by
    intro a ha
    change f a = 0
    rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero]
    simpa [residue] using hn a ha
  have hsub : (⊤ : AddSubgroup (ZMod N)) ≤ f.toAddMonoidHom.ker :=
    hA ▸ (AddSubgroup.closure_le _).mpr hker
  have e := hsub (show (1 : ZMod N) ∈ (⊤ : AddSubgroup (ZMod N)) by simp)
  change f 1 = 0 at e
  exact one_ne_zero (by simpa only [map_one] using e)

private theorem residue_agree {N p : ℕ} [NeZero N] (hd : p ∣ N)
    {x y : ZMod N} (h : p ∣ (y-x).val) :
    residue p x = residue p y := by
  let f := ZMod.castHom hd (ZMod p)
  have hzero : f (y-x) = 0 := by
    rw [← ZMod.natCast_zmod_val (y-x), map_natCast, ZMod.natCast_eq_zero_iff]
    exact h
  have he : f x = f y := (sub_eq_zero.mp (by rwa [map_sub] at hzero)).symm
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast, map_natCast,
    ZMod.natCast_eq_natCast_iff'] at he
  exact he

private theorem sums_inj_of_valid {N : ℕ} {A : Finset (ZMod N)}
    (hv : IsValidMod A) {B C : Finset (ZMod N)} (hB : B ⊆ A) (hC : C ⊆ A)
    (hc : B.card = C.card) (he : ∑ b ∈ B, b = ∑ c ∈ C, c) : B = C := by
  classical
  let m (x : ZMod N) : ℕ := 1 + (if x ∈ B then 1 else 0) - (if x ∈ C then 1 else 0)
  have pick {R : Type} [AddCommMonoid R] (f : ZMod N → R)
      {D : Finset (ZMod N)} (hD : D ⊆ A) :
      (∑ x ∈ A, if x ∈ D then f x else 0) = ∑ x ∈ D, f x := by
    rw [← sum_filter]
    congr 1
    ext x
    exact mem_filter.trans ⟨And.right,fun hx => ⟨hD hx,hx⟩⟩
  have hcount (x : ZMod N) : m x + (if x ∈ C then 1 else 0) =
      1 + (if x ∈ B then 1 else 0) := by
    by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp [m,b,c]
  have hnum := sum_congr (show A = A from rfl) (fun x _ => hcount x)
  rw [sum_add_distrib,sum_add_distrib,pick (fun _ => 1) hC,pick (fun _ => 1) hB] at hnum
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,hc] at hnum
  have htotal : (∑ x ∈ A, m x) = A.card := by omega
  have hval (x : ZMod N) : (m x : ZMod N)*x + (if x ∈ C then x else 0) =
      x + (if x ∈ B then x else 0) := by
    by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp [m,b,c,two_mul]
  have hweighted := sum_congr (show A = A from rfl) (fun x _ => hval x)
  rw [sum_add_distrib,sum_add_distrib,pick (fun x => x) hC,pick (fun x => x) hB] at hweighted
  have hm := hv m htotal (add_right_cancel (by simpa only [id_eq,he] using hweighted))
  ext x
  constructor
  · intro hx
    by_contra hn
    have h := hm x (hB hx)
    simp [m,hx,hn] at h
  · intro hx
    by_contra hn
    have h := hm x (hC hx)
    simp [m,hx,hn] at h

private theorem four_binomials (a b c d : ℕ) (h : a+b+c+d=9) :
    18 ≤ a.choose (a/2)*b.choose (b/2)*c.choose (c/2)*d.choose (d/2) := by
  have verified : (List.range 10).all (fun a => (List.range 10).all (fun b =>
      (List.range 10).all (fun c => let d := 9-(a+b+c)
        !(decide (a+b+c ≤ 9)) ||
        decide (18 ≤ a.choose (a/2)*b.choose (b/2)*c.choose (c/2)*d.choose (d/2))))) = true := by
    decide +kernel
  have ha := List.all_eq_true.mp verified a (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha b (List.mem_range.mpr (by omega))
  have hh := List.all_eq_true.mp hb c (List.mem_range.mpr (by omega))
  simpa [show a+b+c ≤ 9 by omega,show 9-(a+b+c) = d by omega] using hh

private theorem prod_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : 30 ≤ p*q*r := by
  have small (s : ℕ) (hs : s.Prime) (h : s < 5) : s=2 ∨ s=3 := by
    have hl := hs.two_le
    interval_cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ((by decide : ¬ Nat.Prime 4) hs).elim
  have hmax : 5 ≤ p ∨ 5 ≤ q ∨ 5 ≤ r := by
    by_contra! h
    have h₁ := small p hp h.1
    have h₂ := small q hq h.2.1
    have h₃ := small r hr h.2.2
    omega
  have bound (x y z : ℕ) (hx : 5 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hne : y ≠ z) :
      30 ≤ x*y*z := by
    by_cases h : 3 ≤ y
    · exact Nat.mul_le_mul (Nat.mul_le_mul hx h) hz
    · exact Nat.mul_le_mul (Nat.mul_le_mul hx hy) (show 3 ≤ z by omega)
  rcases hmax with h | h | h
  · exact bound p q r h hq.two_le hr.two_le hqr
  · simpa [mul_comm q p] using bound q p r h hp.two_le hr.two_le hpr
  · simpa [mul_comm,mul_left_comm,mul_assoc] using bound r p q h hp.two_le hq.two_le hpq

private theorem invalid_four {N p q r : ℕ} [NeZero N]
    (hf : N.primeFactors = {p,q,r}) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hN : N < 504) {A : Finset (ZMod N)} (hA : A.card = 9)
    (hfour : Four A (residue p) (residue q) (residue r)) : ¬ IsValidMod A := by
  classical
  intro hv
  have fac (s : ℕ) (hs : s ∈ N.primeFactors) : s.Prime ∧ s∣N :=
    ⟨Nat.prime_of_mem_primeFactors hs,Nat.dvd_of_mem_primeFactors hs⟩
  obtain ⟨hp,dp⟩ := fac p (by simp [hf])
  obtain ⟨hq,dq⟩ := fac q (by simp [hf])
  obtain ⟨hr,dr⟩ := fac r (by simp [hf])
  let M := p*q*r
  have hM : 30 ≤ M := prod_three_primes hp hq hr hpq hpr hqr
  have hNM : N ≤ 17*M := by omega
  have cpq := (Nat.coprime_primes hp hq).mpr hpq
  have cpr := (Nat.coprime_primes hp hr).mpr hpr
  have cqr := (Nat.coprime_primes hq hr).mpr hqr
  have cprod : (p*q).Coprime r := Nat.Coprime.mul_left cpr cqr
  obtain ⟨a,a',b,b',c,c',hall⟩ := hfour
  let keys : Fin 4 → ℕ×ℕ×ℕ := ![(a,b,c),(a,b',c'),(a',b,c'),(a',b',c)]
  have cases (x : ZMod N) (hx : x∈A) :
      ∃ i : Fin 4, (residue p x,residue q x,residue r x) = keys i := by
    rcases hall x hx with h | h | h | h
    · exact ⟨0, by simpa [keys] using h⟩
    · exact ⟨1, by simpa [keys] using h⟩
    · exact ⟨2, by simpa [keys] using h⟩
    · exact ⟨3, by simpa [keys] using h⟩
  choose! label hlabel using cases
  let part (i : Fin 4) := A.filter (fun x => label x = i)
  have dis : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint part := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro x hx hy
    exact h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have cover : univ.biUnion part = A := by
    ext x
    simp [part]
  have sizes : ∑ i, (part i).card = 9 := by rw [← card_biUnion dis, cover,hA]
  let P := Fintype.piFinset (fun i : Fin 4 => (part i).powersetCard ((part i).card/2))
  have countP : P.card = ∏ i : Fin 4, Nat.choose (part i).card ((part i).card/2) := by
    rw [Fintype.card_piFinset]
    exact prod_congr rfl (fun i _ => card_powersetCard _ _)
  have many : 18 ≤ P.card := by
    have hs : (part 0).card+(part 1).card+(part 2).card+(part 3).card=9 := by
      simpa [Fin.sum_univ_succ,add_assoc] using sizes
    rw [countP]
    simpa [Fin.prod_univ_succ,mul_assoc] using four_binomials _ _ _ _ hs
  obtain ⟨base,hbase⟩ := card_pos.mp (by omega : 0<P.card)
  have choice {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) (i : Fin 4) :
      T i ⊆ part i ∧ (T i).card = (part i).card/2 :=
    mem_powersetCard.mp (Fintype.mem_piFinset.mp hT i)
  have disT {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) :
      ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint T := by
    intro i hi j hj hne
    exact (dis hi hj hne).mono (choice hT i).1 (choice hT j).1
  let combined (T : Fin 4 → Finset (ZMod N)) := univ.biUnion T
  have sub {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) : combined T ⊆ A := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp ((choice hT i).1 hi)).1
  have total {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) :
      (combined T).card = ∑ i : Fin 4, (part i).card/2 := by
    dsimp only [combined]
    rw [card_biUnion (disT hT)]
    exact sum_congr rfl (fun i _ => (choice hT i).2)
  have recover {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) (i : Fin 4) :
      (combined T).filter (fun x => label x=i) = T i := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp hx).1
      have hj' := (mem_filter.mp ((choice hT j).1 hj)).2
      have hji := hj'.symm.trans (mem_filter.mp hx).2
      rwa [← hji]
    · intro hx
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,
        (mem_filter.mp ((choice hT i).1 hx)).2⟩
  let s (T : Fin 4 → Finset (ZMod N)) := ∑ x ∈ combined T, x
  have projected {j : ℕ} (dj : j∣N) (f : Fin 4 → ℕ)
      (hc : ∀ x ∈ A, residue j x = f (label x))
      {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) :
      Nat.ModEq j (s T).val (s base).val := by
    let π := ZMod.castHom dj (ZMod j)
    have hom {U : Fin 4 → Finset (ZMod N)} (hU : U ∈ P) :
        π (s U) = ∑ i : Fin 4, ((part i).card/2) • (f i : ZMod j) := by
      dsimp only [s,combined]
      rw [map_sum,sum_biUnion (disT hU)]
      apply sum_congr rfl
      intro i _
      have values (x) (hx : x ∈ U i) : π x = (f i : ZMod j) := by
        obtain ⟨ha,hi⟩ := mem_filter.mp ((choice hU i).1 hx)
        have h := hc x ha
        rw [hi] at h
        rw [← ZMod.natCast_zmod_val x,map_natCast,← ZMod.natCast_mod x.val j]
        exact congrArg (Nat.cast : ℕ → ZMod j) h
      rw [sum_congr rfl values,sum_const,(choice hU i).2]
    have heq := (hom hT).trans (hom hbase).symm
    rw [← ZMod.natCast_zmod_val (s T),← ZMod.natCast_zmod_val (s base),
      map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff] at heq
    exact heq
  have folded {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) :
      Nat.ModEq M (s T).val (s base).val := by
    have pp := projected dp (fun i => (keys i).1)
      (fun x hx => congrArg Prod.fst (hlabel x hx)) hT
    have qq := projected dq (fun i => (keys i).2.1)
      (fun x hx => congrArg (fun t => t.2.1) (hlabel x hx)) hT
    have rr := projected dr (fun i => (keys i).2.2)
      (fun x hx => congrArg (fun t => t.2.2) (hlabel x hx)) hT
    exact (Nat.modEq_and_modEq_iff_modEq_mul cprod).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul cpq).mp ⟨pp,qq⟩,rr⟩
  have upper : P.card ≤ (range 17).card := by
    apply card_le_card_of_injOn (fun T => (s T).val/M)
    · intro T _
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0<M)).mpr
        ((ZMod.val_lt (s T)).trans_le hNM))
    · intro T hT U hU hq
      change (s T).val/M = (s U).val/M at hq
      have hm : (s T).val%M = (s U).val%M := (folded hT).trans (folded hU).symm
      have eq : s T = s U := by
        apply ZMod.val_injective N
        calc (s T).val = M*((s T).val/M)+(s T).val%M := (Nat.div_add_mod _ _).symm
          _ = M*((s U).val/M)+(s U).val%M := by rw [hq,hm]
          _ = (s U).val := Nat.div_add_mod _ _
      have same : combined T = combined U :=
        sums_inj_of_valid hv (sub hT) (sub hU) ((total hT).trans (total hU).symm) eq
      funext i
      rw [← recover hT i,← recover hU i,same]
  rw [card_range] at upper
  omega



private def OnAxes {α : Type} (A : Finset α) (f g h : α → ℕ) (a b c : ℕ) : Prop :=
  ∀ x ∈ A, (f x = a ∧ g x = b) ∨ (f x = a ∧ h x = c) ∨ (g x = b ∧ h x = c)

private lemma exists_sorted_three_primes {N : ℕ} (hcard : N.primeFactors.card = 3) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      p ∣ N ∧ q ∣ N ∧ r ∣ N ∧ N.primeFactors = {p, q, r} := by
  obtain ⟨a, b, c, hab, hac, hbc, hset⟩ := Finset.card_eq_three.mp hcard
  have mk_res : ∀ x y z : ℕ, x < y → y < z → N.primeFactors = {x, y, z} →
      ∃ p q r : ℕ, p < q ∧ q < r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
        p ∣ N ∧ q ∣ N ∧ r ∣ N ∧ N.primeFactors = {p, q, r} := by
    intro x y z hxy hyz hs
    have hx : x ∈ N.primeFactors := by simp [hs]
    have hy : y ∈ N.primeFactors := by simp [hs]
    have hz : z ∈ N.primeFactors := by simp [hs]
    exact ⟨x, y, z, hxy, hyz,
      Nat.prime_of_mem_primeFactors hx, Nat.prime_of_mem_primeFactors hy,
      Nat.prime_of_mem_primeFactors hz,
      Nat.dvd_of_mem_primeFactors hx, Nat.dvd_of_mem_primeFactors hy,
      Nat.dvd_of_mem_primeFactors hz, hs⟩
  have h1 : a < b ∨ b < a := Nat.lt_or_gt_of_ne hab
  have h2 : b < c ∨ c < b := Nat.lt_or_gt_of_ne hbc
  have h3 : a < c ∨ c < a := Nat.lt_or_gt_of_ne hac
  rcases h1 with hab' | hba'
  · rcases h2 with hbc' | hcb'
    · exact mk_res a b c hab' hbc' hset
    · rcases h3 with hac' | hca'
      · exact mk_res a c b hac' hcb' (by rw [hset]; ext t; simp only [mem_insert, mem_singleton]; tauto)
      · exact mk_res c a b hca' hab' (by rw [hset]; ext t; simp only [mem_insert, mem_singleton]; tauto)
  · rcases h3 with hac' | hca'
    · exact mk_res b a c hba' hac' (by rw [hset]; ext t; simp only [mem_insert, mem_singleton]; tauto)
    · rcases h2 with hbc' | hcb'
      · exact mk_res b c a hbc' hca' (by rw [hset]; ext t; simp only [mem_insert, mem_singleton]; tauto)
      · exact mk_res c b a hcb' hba' (by rw [hset]; ext t; simp only [mem_insert, mem_singleton]; tauto)

private lemma exists_crt_lift_three {N p q r : ℕ} [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (dp : p ∣ N) (dq : q ∣ N) (dr : r ∣ N)
    (a b c : ℕ) :
    ∃ z : ZMod N,
      ZMod.castHom dp (ZMod p) z = (a : ZMod p) ∧
      ZMod.castHom dq (ZMod q) z = (b : ZMod q) ∧
      ZMod.castHom dr (ZMod r) z = (c : ZMod r) := by
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have cpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).2 hpr
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 hqr
  have cpqr : Nat.Coprime (p * q) r := Nat.Coprime.mul_left cpr cqr
  have h1 := Nat.chineseRemainder cpq a b
  have h2 := Nat.chineseRemainder cpqr h1.val c
  refine ⟨(h2.val : ZMod N), ?_, ?_, ?_⟩
  · rw [map_natCast, ZMod.natCast_eq_natCast_iff]
    have h2p : h2.val ≡ h1.val [MOD p] := Nat.ModEq.of_mul_right q h2.property.1
    exact h2p.trans h1.property.1
  · rw [map_natCast, ZMod.natCast_eq_natCast_iff]
    have h2q : h2.val ≡ h1.val [MOD q] := Nat.ModEq.of_mul_left p h2.property.1
    exact h2q.trans h1.property.2
  · rw [map_natCast, ZMod.natCast_eq_natCast_iff]
    exact h2.property.2

private lemma castHom_eq_zero_iff_residue {N p : ℕ} [NeZero N] (hd : p ∣ N) (x : ZMod N) :
    ZMod.castHom hd (ZMod p) x = 0 ↔ residue p x = 0 := by
  nth_rw 1 [← ZMod.natCast_zmod_val x]
  rw [map_natCast, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  rfl

private lemma onAxes_translated {N : ℕ} (hlo : 256 ≤ N) (hhi : N < 504)
    (hn : N.primeFactors.card = 3) {A : Finset (ZMod N)} (hA : #A = 9)
    (hz : (0 : ZMod N) ∈ A) (hgen : AddSubgroup.closure (A : Set (ZMod N)) = ⊤)
    (hd : ∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) (hv : IsValidMod A) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧
      p ∣ N ∧ q ∣ N ∧ r ∣ N ∧ N.primeFactors = {p, q, r} ∧
      ∃ A' : Finset (ZMod N), #A' = 9 ∧ IsValidMod A' ∧
        (∀ x ∈ A',
          (residue p x = 0 ∧ residue q x = 0) ∨
          (residue p x = 0 ∧ residue r x = 0) ∨
          (residue q x = 0 ∧ residue r x = 0)) ∧
        (∃ x ∈ A', residue p x ≠ 0) ∧
        (∃ x ∈ A', residue q x ≠ 0) ∧
        (∃ x ∈ A', residue r x ≠ 0) := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨p, q, r, hpq, hqr, hp, hq, hr, dp, dq, dr, hset⟩ := exists_sorted_three_primes hn
  have hpr : p < r := lt_trans hpq hqr
  have hpq_ne : p ≠ q := ne_of_lt hpq
  have hpr_ne : p ≠ r := ne_of_lt hpr
  have hqr_ne : q ≠ r := ne_of_lt hqr
  have cover : ∀ {p1 q1 r1 : ℕ}, N.primeFactors = {p1, q1, r1} →
      ∀ x ∈ A, ∀ y ∈ A, residue p1 x = residue p1 y ∨
        residue q1 x = residue q1 y ∨ residue r1 x = residue r1 y := by
    intro p1 q1 r1 hs x hx y hy
    have hnu := hd x hx y hy
    rw [← ZMod.natCast_zmod_val (y - x), ZMod.isUnit_iff_coprime] at hnu
    obtain ⟨s, hsP, hsval, hsD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnu
    have sm := hsP.mem_primeFactors' hsD
    have eq := residue_agree hsD hsval
    rw [hs] at sm
    simp only [mem_insert, mem_singleton] at sm
    rcases sm with rfl | rfl | rfl
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr eq)
  have varied (s : ℕ) (hs : s ∈ N.primeFactors) :
      ∃ x ∈ A, residue s x ≠ residue s (0 : ZMod N) :=
    nonconstant (Nat.prime_of_mem_primeFactors hs) (Nat.dvd_of_mem_primeFactors hs) hgen
  have pvar := varied p (by simp [hset])
  have qvar := varied q (by simp [hset])
  have hAxes : ∃ a b c : ℕ, OnAxes A (residue p) (residue q) (residue r) a b c := by
    have finish : ∀ {p1 q1 r1 : ℕ}, p1 ≠ q1 → p1 ≠ r1 → q1 ≠ r1 →
        N.primeFactors = {p1, q1, r1} →
        ∀ {u v : ZMod N}, u ∈ A → v ∈ A →
        Cross (residue p1) (residue q1) (residue r1) u v →
        ∃ a1 b1 c1 : ℕ, OnAxes A (residue p1) (residue q1) (residue r1) a1 b1 c1 := by
      intro p1 q1 r1 h12 h13 h23 hs u v hu hvA hx
      have hnstar : ∃ a ∈ A, residue p1 a ≠ residue p1 u := by
        by_cases he : residue p1 u = residue p1 (0 : ZMod N)
        · simpa only [he] using varied p1 (by simp [hs])
        · exact ⟨0, hz, Ne.symm he⟩
      rcases shape_of_cross A (residue p1) (residue q1) (residue r1) (cover hs) hu hvA hx hnstar with h | h
      · exact h
      · exact (invalid_four hs h12 h13 h23 hhi hA h hv).elim
    obtain ⟨u, hu, v, hvA, h | h | h⟩ :=
      cross_exists A (residue p) (residue q) (residue r) hz pvar qvar (cover hset)
    · exact finish hpq_ne hpr_ne hqr_ne hset hu hvA h
    · have hs : N.primeFactors = {q, p, r} := by
        rw [hset]; ext t; simp only [mem_insert, mem_singleton]; tauto
      obtain ⟨b, a, c, hax⟩ := finish hpq_ne.symm hqr_ne hpr_ne hs hu hvA h
      refine ⟨a, b, c, fun x hx => ?_⟩
      rcases hax x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · have hs : N.primeFactors = {r, p, q} := by
        rw [hset]; ext t; simp only [mem_insert, mem_singleton]; tauto
      obtain ⟨c, a, b, hax⟩ := finish hpr_ne.symm hqr_ne.symm hpq_ne hs hu hvA h
      refine ⟨a, b, c, fun x hx => ?_⟩
      rcases hax x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inl ⟨h1, h2⟩
  obtain ⟨a, b, c, hax⟩ := hAxes
  obtain ⟨z0, hzp, hzq, hzr⟩ := exists_crt_lift_three hp hq hr hpq_ne hpr_ne hqr_ne dp dq dr a b c
  let A' := A.image (fun x => x - z0)
  have hA'card : #A' = 9 := by
    rw [Finset.card_image_of_injective _ (fun x y hxy => sub_left_inj.1 hxy), hA]
  have hA'valid : IsValidMod A' := by
    have : A' = A.image (fun x => x + (-z0)) := by
      ext y; simp [A', sub_eq_add_neg]
    rw [this]
    exact isValidMod_translate hv (-z0)
  have hres_eq : ∀ {s : ℕ} (ds : s ∣ N) (k : ℕ) (x : ZMod N),
      ZMod.castHom ds (ZMod s) z0 = (k : ZMod s) →
      (residue s (x - z0) = 0 ↔ ZMod.castHom ds (ZMod s) x = (k : ZMod s)) := by
    intro s ds k x hzk
    rw [← castHom_eq_zero_iff_residue ds, map_sub, hzk, sub_eq_zero]
  have hres_from_val : ∀ {s : ℕ} (ds : s ∣ N) (k : ℕ) (x : ZMod N),
      residue s x = k → ZMod.castHom ds (ZMod s) x = (k : ZMod s) := by
    intro s ds k x hrx
    rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_natCast_iff']
    change x.val % s = k at hrx
    rw [hrx, Nat.mod_eq_of_lt]
    rw [← hrx]
    exact Nat.mod_lt _ (Nat.pos_of_dvd_of_pos ds (by omega))
  have hnonconst_tr : ∀ {s : ℕ} (ds : s ∣ N) (hs : s ∈ N.primeFactors) (k : ℕ),
      ZMod.castHom ds (ZMod s) z0 = (k : ZMod s) → ∃ y ∈ A', residue s y ≠ 0 := by
    intro s ds hs k hzk
    obtain ⟨x, hxA, hrx⟩ := varied s hs
    by_cases h0 : residue s (0 - z0) = 0
    · refine ⟨x - z0, Finset.mem_image_of_mem _ hxA, ?_⟩
      intro hx0
      rw [hres_eq ds k 0 hzk] at h0
      rw [hres_eq ds k x hzk] at hx0
      have hcast : ZMod.castHom ds (ZMod s) x = ZMod.castHom ds (ZMod s) 0 := hx0.trans h0.symm
      rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val 0, map_natCast, map_natCast,
        ZMod.natCast_eq_natCast_iff'] at hcast
      exact hrx hcast
    · exact ⟨0 - z0, Finset.mem_image_of_mem _ hz, h0⟩
  refine ⟨p, q, r, hpq, hqr, hp, hq, hr, dp, dq, dr, hset, A', hA'card, hA'valid, ?_,
    hnonconst_tr dp (by simp [hset]) a hzp,
    hnonconst_tr dq (by simp [hset]) b hzq,
    hnonconst_tr dr (by simp [hset]) c hzr⟩
  intro y hy
  rcases Finset.mem_image.1 hy with ⟨x, hxA, rfl⟩
  rcases hax x hxA with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨(hres_eq dp a x hzp).2 (hres_from_val dp a x h1),
      (hres_eq dq b x hzq).2 (hres_from_val dq b x h2)⟩
  · exact Or.inr (Or.inl ⟨(hres_eq dp a x hzp).2 (hres_from_val dp a x h1),
      (hres_eq dr c x hzr).2 (hres_from_val dr c x h2)⟩)
  · exact Or.inr (Or.inr ⟨(hres_eq dq b x hzq).2 (hres_from_val dq b x h1),
      (hres_eq dr c x hzr).2 (hres_from_val dr c x h2)⟩)

end OnAxesReduction


section SubgroupAndDescent

private lemma isValidMod_mul_unit {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (u : (ZMod N)ˣ) : IsValidMod (A.image (fun x => (u : ZMod N) * x)) := by
  classical
  have hinj : Function.Injective (fun x : ZMod N => (u : ZMod N) * x) :=
    fun x y hxy => u.isUnit.mul_left_cancel hxy
  intro m hm_card hm_sum
  let m' : ZMod N → ℕ := fun x => m ((u : ZMod N) * x)
  have hm'_card : ∑ x ∈ A, m' x = #A := by
    have h1 := Finset.sum_image (s := A) (f := m) (g := fun x : ZMod N => (u : ZMod N) * x)
      (fun x _ y _ h => hinj h)
    have h2 := Finset.card_image_of_injective A hinj
    rw [h1, h2] at hm_card
    exact hm_card
  have hm'_sum : ∑ x ∈ A, (m' x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 := Finset.sum_image (s := A) (f := fun y : ZMod N => (m y : ZMod N) * y)
      (g := fun x : ZMod N => (u : ZMod N) * x) (fun x _ y _ h => hinj h)
    have h2 := Finset.sum_image (s := A) (f := fun y : ZMod N => y)
      (g := fun x : ZMod N => (u : ZMod N) * x) (fun x _ y _ h => hinj h)
    rw [h1, h2] at hm_sum
    have h3 : (u : ZMod N) * (∑ x ∈ A, (m' x : ZMod N) * x) =
        (u : ZMod N) * (∑ x ∈ A, x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ x ∈ A, (u : ZMod N) * ((m' x : ZMod N) * x)
          = ∑ x ∈ A, (m' x : ZMod N) * ((u : ZMod N) * x) :=
            Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x ∈ A, (u : ZMod N) * x := hm_sum
    exact u.isUnit.mul_left_cancel h3
  have hm'1 := hv m' hm'_card hm'_sum
  intro y hy
  rcases Finset.mem_image.1 hy with ⟨x, hxA, rfl⟩
  exact hm'1 x hxA

private lemma inj2_translate {N : ℕ} {A : Finset (ZMod N)}
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (t : ZMod N) :
    Set.InjOn (fun x => 2 * x) ((A.image (· + t)) : Set (ZMod N)) := by
  intro y1 hy1 y2 hy2 hEq
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hy1) with ⟨x1, hx1, rfl⟩
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hy2) with ⟨x2, hx2, rfl⟩
  have h1 : 2 * x1 = 2 * x2 := by linear_combination hEq
  rw [hinj2 (Finset.mem_coe.2 hx1) (Finset.mem_coe.2 hx2) h1]

private lemma inj2_mul_unit {N : ℕ} {A : Finset (ZMod N)}
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (u : (ZMod N)ˣ) :
    Set.InjOn (fun x => 2 * x) ((A.image (fun x => (u : ZMod N) * x)) : Set (ZMod N)) := by
  intro y1 hy1 y2 hy2 hEq
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hy1) with ⟨x1, hx1, rfl⟩
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hy2) with ⟨x2, hx2, rfl⟩
  have h1 : (u : ZMod N) * (2 * x1) = (u : ZMod N) * (2 * x2) := by linear_combination hEq
  have h2 : 2 * x1 = 2 * x2 := u.isUnit.mul_left_cancel h1
  rw [hinj2 (Finset.mem_coe.2 hx1) (Finset.mem_coe.2 hx2) h2]

private def divMap (d M : ℕ) {N : ℕ} (x : ZMod N) : ZMod M := ((x.val / d) : ZMod M)

private lemma divMap_val {N d M : ℕ} (hd : 0 < d) (hM : 0 < M) (hN : d * M = N)
    (x : ZMod N) : (divMap d M x).val = x.val / d := by
  let _ : NeZero N := ⟨by nlinarith⟩
  let _ : NeZero M := ⟨by omega⟩
  have hlt : x.val / d < M := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have hx : x.val < N := ZMod.val_lt x
    rw [mul_comm]
    omega
  simp only [divMap, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private lemma divMap_injOn {N d M : ℕ} (hd : 0 < d) (hM : 0 < M) (hN : d * M = N)
    {S : Finset (ZMod N)} (hdvd : ∀ x ∈ S, d ∣ x.val) :
    Set.InjOn (divMap d M) (S : Set (ZMod N)) := by
  let _ : NeZero N := ⟨by nlinarith⟩
  intro x hx y hy hxy
  have hval : (divMap d M x).val = (divMap d M y).val := congrArg ZMod.val hxy
  rw [divMap_val hd hM hN x, divMap_val hd hM hN y] at hval
  have hx' := Nat.mul_div_cancel' (hdvd x (Finset.mem_coe.1 hx))
  have hy' := Nat.mul_div_cancel' (hdvd y (Finset.mem_coe.1 hy))
  apply ZMod.val_injective N
  rw [← hx', ← hy', hval]

private lemma nat_mul_mod_eq_of_mod_eq {d M N a b : ℕ} (hN : d * M = N)
    (h : a % M = b % M) : (d * a) % N = (d * b) % N := by
  subst hN
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]

private lemma divMap_valid {N d M : ℕ} (hd : 0 < d) (hM : 0 < M) (hN : d * M = N)
    {S : Finset (ZMod N)} (hv : IsValidMod S) (hdvd : ∀ x ∈ S, d ∣ x.val) :
    IsValidMod (S.image (divMap d M)) := by
  classical
  let _ : NeZero N := ⟨by nlinarith⟩
  let _ : NeZero M := ⟨by omega⟩
  have hinj := divMap_injOn hd hM hN hdvd
  intro m hm_card hm_sum
  let m' : ZMod N → ℕ := fun x => m (divMap d M x)
  have hm'_card : ∑ x ∈ S, m' x = #S := by
    have h1 := Finset.sum_image (s := S) (f := m) (g := divMap d M) hinj
    have h2 := Finset.card_image_of_injOn hinj
    rw [h1, h2] at hm_card
    exact hm_card
  have hsum_eq_M : ∑ x ∈ S, (m' x : ZMod M) * divMap d M x = ∑ x ∈ S, divMap d M x := by
    have h1 := Finset.sum_image (s := S) (f := fun y : ZMod M => (m y : ZMod M) * y) (g := divMap d M) hinj
    have h2 := Finset.sum_image (s := S) (f := fun y : ZMod M => y) (g := divMap d M) hinj
    rw [h1, h2] at hm_sum
    exact hm_sum
  have hnat_mod : (∑ x ∈ S, m' x * (x.val / d)) % M = (∑ x ∈ S, (x.val / d)) % M := by
    have hcast : ((∑ x ∈ S, m' x * (x.val / d) : ℕ) : ZMod M) =
        ((∑ x ∈ S, (x.val / d) : ℕ) : ZMod M) := by
      push_cast
      simpa only [divMap] using hsum_eq_M
    exact (ZMod.natCast_eq_natCast_iff' _ _ M).1 hcast
  have hnat_mul : (∑ x ∈ S, m' x * x.val) % N = (∑ x ∈ S, x.val) % N := by
    have hL : ∑ x ∈ S, m' x * x.val = d * ∑ x ∈ S, m' x * (x.val / d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Nat.mul_div_cancel' (hdvd x hx)
      calc m' x * x.val = m' x * (d * (x.val / d)) := by rw [hx']
        _ = d * (m' x * (x.val / d)) := by ring
    have hR : ∑ x ∈ S, x.val = d * ∑ x ∈ S, (x.val / d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => (Nat.mul_div_cancel' (hdvd x hx)).symm
    rw [hL, hR]
    exact nat_mul_mod_eq_of_mod_eq hN hnat_mod
  have hm'_sum : ∑ x ∈ S, (m' x : ZMod N) * x = ∑ x ∈ S, x := by
    have hcast : ((∑ x ∈ S, m' x * x.val : ℕ) : ZMod N) = ((∑ x ∈ S, x.val : ℕ) : ZMod N) :=
      (ZMod.natCast_eq_natCast_iff' _ _ N).2 hnat_mul
    push_cast at hcast
    simpa only [ZMod.natCast_zmod_val] using hcast
  have hm'1 := hv m' hm'_card hm'_sum
  intro y hy
  rcases Finset.mem_image.1 hy with ⟨x, hxS, rfl⟩
  exact hm'1 x hxS

private lemma divMap_inj2 {N d M : ℕ} (hd : 0 < d) (hM : 0 < M) (hN : d * M = N)
    {S : Finset (ZMod N)} (hdvd : ∀ x ∈ S, d ∣ x.val)
    (hinj2 : Set.InjOn (fun x => 2 * x) (S : Set (ZMod N))) :
    Set.InjOn (fun y => 2 * y) ((S.image (divMap d M)) : Set (ZMod M)) := by
  let _ : NeZero N := ⟨by nlinarith⟩
  let _ : NeZero M := ⟨by omega⟩
  intro y1 hy1 y2 hy2 hEq
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hy1) with ⟨x1, hx1, rfl⟩
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hy2) with ⟨x2, hx2, rfl⟩
  have hcast : ((2 * (x1.val / d) : ℕ) : ZMod M) = ((2 * (x2.val / d) : ℕ) : ZMod M) := by
    push_cast; simpa only [divMap] using hEq
  have hmod : (2 * (x1.val / d)) % M = (2 * (x2.val / d)) % M :=
    (ZMod.natCast_eq_natCast_iff' _ _ M).1 hcast
  have hmodN : (2 * x1.val) % N = (2 * x2.val) % N := by
    have hx1' := Nat.mul_div_cancel' (hdvd x1 hx1)
    have hx2' := Nat.mul_div_cancel' (hdvd x2 hx2)
    have hL : 2 * x1.val = d * (2 * (x1.val / d)) := by
      calc 2 * x1.val = 2 * (d * (x1.val / d)) := by rw [hx1']
        _ = d * (2 * (x1.val / d)) := by ring
    have hR : 2 * x2.val = d * (2 * (x2.val / d)) := by
      calc 2 * x2.val = 2 * (d * (x2.val / d)) := by rw [hx2']
        _ = d * (2 * (x2.val / d)) := by ring
    rw [hL, hR]
    exact nat_mul_mod_eq_of_mod_eq hN hmod
  have h2 : (2 : ZMod N) * x1 = (2 : ZMod N) * x2 := by
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ N).2 hmodN
    push_cast at hc
    simpa only [ZMod.natCast_zmod_val] using hc
  rw [hinj2 (Finset.mem_coe.2 hx1) (Finset.mem_coe.2 hx2) h2]

private lemma zmod_castHom_eq_iff {M : ℕ} (hM : 0 < M) (x y : ZMod (2 * M)) :
    ZMod.castHom (dvd_mul_left M 2) (ZMod M) x = ZMod.castHom (dvd_mul_left M 2) (ZMod M) y ↔
      x = y ∨ x = y + (M : ZMod (2 * M)) := by
  let _ : NeZero (2 * M) := ⟨by omega⟩
  let _ : NeZero M := ⟨by omega⟩
  rw [← zmod_two_mul_eq_iff hM x y]
  constructor
  · intro h
    have h1 : x.val % M = y.val % M := by
      have hc : (x.val : ZMod M) = (y.val : ZMod M) := by
        rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast, map_natCast] at h
        exact h
      exact (ZMod.natCast_eq_natCast_iff' _ _ M).1 hc
    have h2 : (2 * x.val) % (2 * M) = (2 * y.val) % (2 * M) := by
      rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h1]
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ (2 * M)).2 h2
    push_cast at hc
    simpa only [ZMod.natCast_zmod_val] using hc
  · intro h
    have h2 : (2 * x.val) % (2 * M) = (2 * y.val) % (2 * M) := by
      have hc : ((2 * x.val : ℕ) : ZMod (2 * M)) = ((2 * y.val : ℕ) : ZMod (2 * M)) := by
        push_cast; simpa only [ZMod.natCast_zmod_val] using h
      exact (ZMod.natCast_eq_natCast_iff' _ _ (2 * M)).1 hc
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h2
    have h1 : x.val % M = y.val % M := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2) h2
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ M).2 h1
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast, map_natCast]
    exact hc

private lemma antipodal_descent {M : ℕ} (hM : 0 < M) {A : Finset (ZMod (2 * M))}
    (hv : IsValidMod A) (hnot : ¬ Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M)))) :
    ∃ a ∈ A, a + (M : ZMod (2 * M)) ∈ A ∧
      #((A.erase (a + (M : ZMod (2 * M)))).image (ZMod.castHom (dvd_mul_left M 2) (ZMod M))) = #A - 1 ∧
      IsValidMod ((A.erase (a + (M : ZMod (2 * M)))).image (ZMod.castHom (dvd_mul_left M 2) (ZMod M))) := by
  classical
  have hpair : ∃ a ∈ A, a + (M : ZMod (2 * M)) ∈ A := by
    unfold Set.InjOn at hnot
    push Not at hnot
    rcases hnot with ⟨x, hx, y, hy, h2, hne⟩
    rcases (zmod_two_mul_eq_iff hM x y).1 h2 with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨y, hy, hx⟩
  rcases hpair with ⟨a, ha, haM⟩
  let cast := ZMod.castHom (dvd_mul_left M 2) (ZMod M)
  let B := A.erase (a + (M : ZMod (2 * M)))
  have hMne : (M : ZMod (2 * M)) ≠ 0 := zmod_M_ne_zero hM
  have ha_ne : a ≠ a + (M : ZMod (2 * M)) := fun h => hMne (by linear_combination -h)
  have haB : a ∈ B := Finset.mem_erase.2 ⟨ha_ne, ha⟩
  have h2M : (2 : ZMod (2 * M)) * (M : ZMod (2 * M)) = 0 := zmod_two_mul_M_eq_zero
  have hinj : Set.InjOn cast (B : Set (ZMod (2 * M))) := by
    intro x hx y hy hxy
    have hxB := Finset.mem_coe.1 hx
    have hyB := Finset.mem_coe.1 hy
    rcases (zmod_castHom_eq_iff hM x y).1 hxy with rfl | hEq
    · rfl
    · exfalso
      by_cases hxa : x = a
      · have : y = a + (M : ZMod (2 * M)) := by linear_combination -hEq + hxa - h2M
        exact (Finset.mem_erase.1 hyB).1 this
      · have hsum : y + (a + (M : ZMod (2 * M))) = x + a := by rw [hEq]; ring
        rcases sidon_of_valid hv (Finset.mem_of_mem_erase hyB) haM
            (Finset.mem_of_mem_erase hxB) ha hxa hsum with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact ha_ne h2.symm
        · exact (Finset.mem_erase.1 hxB).1 h2.symm
  have hcard : #(B.image cast) = #A - 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem haM]
  refine ⟨a, ha, haM, hcard, ?_⟩
  intro m hm_card hm_sum
  have hBcard : #B = #A - 1 := Finset.card_erase_of_mem haM
  have hsum_mB : ∑ x ∈ B, m (cast x) = #B := by
    have h1 := Finset.sum_image (s := B) (f := m) (g := cast) hinj
    rw [h1, hcard] at hm_card
    omega
  have hsum_cast : ∑ x ∈ B, (m (cast x) : ZMod M) * cast x = ∑ x ∈ B, cast x := by
    have h1 := Finset.sum_image (s := B) (f := fun y : ZMod M => (m y : ZMod M) * y) (g := cast) hinj
    have h2 := Finset.sum_image (s := B) (f := fun y : ZMod M => y) (g := cast) hinj
    rw [h1, h2] at hm_sum
    exact hm_sum
  let diff : ZMod (2 * M) := ∑ x ∈ B, (m (cast x) : ZMod (2 * M)) * x - ∑ x ∈ B, x
  have hcast_diff : cast diff = 0 := by
    dsimp only [diff]
    rw [map_sub, map_sum, map_sum]
    have hL : ∑ x ∈ B, cast ((m (cast x) : ZMod (2 * M)) * x) =
        ∑ x ∈ B, (m (cast x) : ZMod M) * cast x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul, map_natCast]
    rw [hL, hsum_cast, sub_self]
  have hdiff_cases : diff = 0 ∨ diff = (M : ZMod (2 * M)) := by
    have h0 : ZMod.castHom (dvd_mul_left M 2) (ZMod M) diff =
        ZMod.castHom (dvd_mul_left M 2) (ZMod M) 0 := by
      rw [map_zero]; exact hcast_diff
    simpa using (zmod_castHom_eq_iff hM diff 0).1 h0
  have hA_split_nat : ∀ f : ZMod (2 * M) → ℕ, ∑ x ∈ A, f x = f (a + (M : ZMod (2 * M))) + ∑ x ∈ B, f x := by
    intro f
    exact (Finset.add_sum_erase A f haM).symm
  have hA_split_Z : ∀ f : ZMod (2 * M) → ZMod (2 * M),
      ∑ x ∈ A, f x = f (a + (M : ZMod (2 * M))) + ∑ x ∈ B, f x := by
    intro f
    exact (Finset.add_sum_erase A f haM).symm
  have hcard_pos : 1 ≤ #A := Finset.card_pos.2 ⟨a, ha⟩
  rcases hdiff_cases with hdiff0 | hdiffM
  · let m' : ZMod (2 * M) → ℕ := fun x => if x = a + (M : ZMod (2 * M)) then 1 else m (cast x)
    have hm'_card : ∑ x ∈ A, m' x = #A := by
      rw [hA_split_nat]
      have hB' : ∑ x ∈ B, m' x = ∑ x ∈ B, m (cast x) :=
        Finset.sum_congr rfl fun x hx => if_neg (Finset.mem_erase.1 hx).1
      rw [hB', hsum_mB]
      simp only [m', ite_true]
      omega
    have hm'_sum : ∑ x ∈ A, (m' x : ZMod (2 * M)) * x = ∑ x ∈ A, x := by
      rw [hA_split_Z (fun x => (m' x : ZMod (2 * M)) * x), hA_split_Z (fun x => x)]
      have hB' : ∑ x ∈ B, (m' x : ZMod (2 * M)) * x = ∑ x ∈ B, (m (cast x) : ZMod (2 * M)) * x :=
        Finset.sum_congr rfl fun x hx => by simp only [m', if_neg (Finset.mem_erase.1 hx).1]
      rw [hB']
      simp only [m', ite_true, Nat.cast_one, one_mul]
      linear_combination hdiff0
    have hm'1 := hv m' hm'_card hm'_sum
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hxB, rfl⟩
    have := hm'1 x (Finset.mem_of_mem_erase hxB)
    simpa only [m', if_neg (Finset.mem_erase.1 hxB).1] using this
  · exfalso
    by_cases hma0 : m (cast a) = 0
    · let m' : ZMod (2 * M) → ℕ :=
        fun x => if x = a + (M : ZMod (2 * M)) then 0 else if x = a then 1 else m (cast x)
      have hm'_card : ∑ x ∈ A, m' x = #A := by
        rw [hA_split_nat, ← Finset.add_sum_erase B m' haB]
        have hB' : ∑ x ∈ B.erase a, m' x = ∑ x ∈ B.erase a, m (cast x) :=
          Finset.sum_congr rfl fun x hx => by
            have hx1 : x ≠ a := (Finset.mem_erase.1 hx).1
            have hx2 : x ≠ a + (M : ZMod (2 * M)) := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hx)).1
            simp only [m', if_neg hx2, if_neg hx1]
        have hsum_er : ∑ x ∈ B.erase a, m (cast x) = #B := by
          have := Finset.add_sum_erase B (fun x => m (cast x)) haB
          omega
        rw [hB', hsum_er]
        simp only [m', ite_true, if_neg ha_ne]
        omega
      have hm'_sum : ∑ x ∈ A, (m' x : ZMod (2 * M)) * x = ∑ x ∈ A, x := by
        rw [hA_split_Z (fun x => (m' x : ZMod (2 * M)) * x), hA_split_Z (fun x => x),
          ← Finset.add_sum_erase B (fun x => (m' x : ZMod (2 * M)) * x) haB]
        have hB' : ∑ x ∈ B.erase a, (m' x : ZMod (2 * M)) * x =
            ∑ x ∈ B.erase a, (m (cast x) : ZMod (2 * M)) * x :=
          Finset.sum_congr rfl fun x hx => by
            have hx1 : x ≠ a := (Finset.mem_erase.1 hx).1
            have hx2 : x ≠ a + (M : ZMod (2 * M)) := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hx)).1
            simp only [m', if_neg hx2, if_neg hx1]
        have hsum_er : ∑ x ∈ B.erase a, (m (cast x) : ZMod (2 * M)) * x =
            ∑ x ∈ B, (m (cast x) : ZMod (2 * M)) * x := by
          have := Finset.add_sum_erase B (fun x => (m (cast x) : ZMod (2 * M)) * x) haB
          rw [hma0, Nat.cast_zero, zero_mul, zero_add] at this
          exact this
        rw [hB', hsum_er]
        simp only [m', ite_true, if_neg ha_ne, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, zero_add]
        linear_combination hdiffM
      have hm'1 := hv m' hm'_card hm'_sum (a + (M : ZMod (2 * M))) haM
      simp only [m', ite_true] at hm'1
      omega
    · have hma_pos : 1 ≤ m (cast a) := by omega
      let m' : ZMod (2 * M) → ℕ :=
        fun x => if x = a + (M : ZMod (2 * M)) then 2 else if x = a then m (cast a) - 1 else m (cast x)
      have hm'_card : ∑ x ∈ A, m' x = #A := by
        rw [hA_split_nat, ← Finset.add_sum_erase B m' haB]
        have hB' : ∑ x ∈ B.erase a, m' x = ∑ x ∈ B.erase a, m (cast x) :=
          Finset.sum_congr rfl fun x hx => by
            have hx1 : x ≠ a := (Finset.mem_erase.1 hx).1
            have hx2 : x ≠ a + (M : ZMod (2 * M)) := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hx)).1
            simp only [m', if_neg hx2, if_neg hx1]
        have hsum_er := Finset.add_sum_erase B (fun x => m (cast x)) haB
        rw [hB']
        simp only [m', ite_true, if_neg ha_ne]
        omega
      have hm'_sum : ∑ x ∈ A, (m' x : ZMod (2 * M)) * x = ∑ x ∈ A, x := by
        rw [hA_split_Z (fun x => (m' x : ZMod (2 * M)) * x), hA_split_Z (fun x => x),
          ← Finset.add_sum_erase B (fun x => (m' x : ZMod (2 * M)) * x) haB]
        have hB' : ∑ x ∈ B.erase a, (m' x : ZMod (2 * M)) * x =
            ∑ x ∈ B.erase a, (m (cast x) : ZMod (2 * M)) * x :=
          Finset.sum_congr rfl fun x hx => by
            have hx1 : x ≠ a := (Finset.mem_erase.1 hx).1
            have hx2 : x ≠ a + (M : ZMod (2 * M)) := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hx)).1
            simp only [m', if_neg hx2, if_neg hx1]
        have hsum_er := Finset.add_sum_erase B (fun x => (m (cast x) : ZMod (2 * M)) * x) haB
        have hcast_sub : ((m (cast a) - 1 : ℕ) : ZMod (2 * M)) = (m (cast a) : ZMod (2 * M)) - 1 := by
          rw [Nat.cast_sub hma_pos, Nat.cast_one]
        rw [hB']
        simp only [m', ite_true, if_neg ha_ne, Nat.cast_ofNat, hcast_sub]
        linear_combination hdiffM + hsum_er + h2M
      have hm'1 := hv m' hm'_card hm'_sum (a + (M : ZMod (2 * M))) haM
      simp only [m', ite_true] at hm'1
      omega

private lemma zmod_two_mul_add_odd_even {M : ℕ} (hM : 0 < M) (t : ℕ) (ht : t % 2 = 1)
    (x : ZMod (2 * M)) (hx : x.val % 2 = 1) :
    2 ∣ (x + (t : ZMod (2 * M))).val := by
  let _ : NeZero (2 * M) := ⟨by omega⟩
  rw [Nat.dvd_iff_mod_eq_zero, zmod_two_mul_val_mod_two hM x (t : ZMod (2 * M))]
  have ht' : ((t : ZMod (2 * M))).val % 2 = 1 := by
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd t (dvd_mul_right 2 M)]
    exact ht
  omega

private lemma unbalanced_descent_shift {M : ℕ} (hM : 0 < M) {A : Finset (ZMod (2 * M))}
    (hv : IsValidMod A) (t : ℕ) (ht : t % 2 = 1)
    (hunb : #(A.filter fun a => a.val % 2 = 0) ≤ 1 ∨ #(A.filter fun a => a.val % 2 = 1) ≤ 1) :
    ∃ A' : Finset (ZMod M), #A' = #A - 1 ∧ IsValidMod A' ∧
      (Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M))) →
        Set.InjOn (fun y => 2 * y) (A' : Set (ZMod M))) ∧
      (∀ y ∈ A', ∃ x ∈ A,
        (y = divMap 2 M x ∧ 2 ∣ x.val) ∨
        (y = divMap 2 M (x + (t : ZMod (2 * M))) ∧ 2 ∣ (x + (t : ZMod (2 * M))).val)) := by
  classical
  have hpart : #(A.filter fun a => a.val % 2 = 0) + #(A.filter fun a => a.val % 2 = 1) = #A := by
    have h1 := Finset.card_filter_add_card_filter_not (s := A) (p := fun a : ZMod (2 * M) => a.val % 2 = 0)
    have h2 : A.filter (fun a => ¬ a.val % 2 = 0) = A.filter (fun a => a.val % 2 = 1) := by
      ext a; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨ha, h⟩; exact ⟨ha, by omega⟩)
    rw [← h2]; exact h1
  rcases hunb with he1 | ho1
  · let O := A.filter fun a => a.val % 2 = 1
    have hO_ge : #A - 1 ≤ #O := by dsimp only [O]; omega
    obtain ⟨S0, hS0sub, hS0card⟩ := Finset.exists_subset_card_eq hO_ge
    let S := S0.image (· + (t : ZMod (2 * M)))
    have hS_sub : S ⊆ A.image (· + (t : ZMod (2 * M))) :=
      Finset.image_subset_image (hS0sub.trans (Finset.filter_subset _ _))
    have hScard : #S = #A - 1 := by
      rw [Finset.card_image_of_injective _ (fun x y h => add_right_cancel h), hS0card]
    have hSv : IsValidMod S := isValidMod_subset (isValidMod_translate hv (t : ZMod (2 * M))) hS_sub
    have hSdvd : ∀ z ∈ S, 2 ∣ z.val := by
      intro z hz
      rcases Finset.mem_image.1 hz with ⟨x, hx, rfl⟩
      exact zmod_two_mul_add_odd_even hM t ht x (Finset.mem_filter.1 (hS0sub hx)).2
    refine ⟨S.image (divMap 2 M), ?_, divMap_valid (by omega) hM rfl hSv hSdvd, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (divMap_injOn (by omega) hM rfl hSdvd), hScard]
    · intro hinj2
      exact divMap_inj2 (by omega) hM rfl hSdvd
        ((inj2_translate hinj2 (t : ZMod (2 * M))).mono (Finset.coe_subset.2 hS_sub))
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨z, hzS, rfl⟩
      rcases Finset.mem_image.1 hzS with ⟨x, hxS0, rfl⟩
      exact ⟨x, (Finset.mem_filter.1 (hS0sub hxS0)).1, Or.inr ⟨rfl, hSdvd _ hzS⟩⟩
  · let E := A.filter fun a => a.val % 2 = 0
    have hE_ge : #A - 1 ≤ #E := by dsimp only [E]; omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hE_ge
    have hSA : S ⊆ A := hSsub.trans (Finset.filter_subset _ _)
    have hSv : IsValidMod S := isValidMod_subset hv hSA
    have hSdvd : ∀ z ∈ S, 2 ∣ z.val := fun z hz =>
      Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hz)).2
    refine ⟨S.image (divMap 2 M), ?_, divMap_valid (by omega) hM rfl hSv hSdvd, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (divMap_injOn (by omega) hM rfl hSdvd), hScard]
    · intro hinj2
      exact divMap_inj2 (by omega) hM rfl hSdvd (hinj2.mono (Finset.coe_subset.2 hSA))
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨x, hxS, rfl⟩
      exact ⟨x, hSA hxS, Or.inl ⟨rfl, hSdvd x hxS⟩⟩

private def oddBound : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 7 | 4 => 15 | 5 => 31 | 6 => 63 | 7 => 119 | 8 => 239 | _ => 0

private def afBound : ℕ → ℕ
  | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 6 | 4 => 14 | 5 => 30 | 6 => 62 | 7 => 119 | 8 => 238 | _ => 0

private def balAfBound : ℕ → ℕ
  | 5 => 32 | 6 => 70 | 7 => 128 | 8 => 250 | _ => 0

private def canHoldAF : ℕ → ℕ → Bool → Bool
  | M, 0, _ => decide (1 ≤ M)
  | M, 1, _ => decide (1 ≤ M)
  | M, 2, _ => decide (2 ≤ M)
  | M, k + 3, kb =>
    if M % 2 == 1 then decide (oddBound (k + 3) ≤ M)
    else if k + 3 < 5 then decide (afBound (k + 3) ≤ M)
    else if kb then decide (balAfBound (k + 3) ≤ M)
    else decide (balAfBound (k + 3) ≤ M) || canHoldAF (M / 2) (k + 2) false

private def canHoldGen : ℕ → ℕ → Bool
  | M, 0 => decide (1 ≤ M)
  | M, 1 => decide (1 ≤ M)
  | M, 2 => decide (2 ≤ M)
  | M, k + 3 =>
    if M % 2 == 1 then decide (oddBound (k + 3) ≤ M)
    else canHoldGen (M / 2) (k + 2) ||
      (if k + 3 < 5 then decide (afBound (k + 3) ≤ M) else decide (balAfBound (k + 3) ≤ M))

private lemma af_lower_bound_le8 {M : ℕ} (hM : 0 < M) {A : Finset (ZMod M)}
    (hv : IsValidMod A) (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod M)))
    {k : ℕ} (hk : #A = k) (hk8 : k ≤ 8) : afBound k ≤ M := by
  let _ : NeZero M := ⟨by omega⟩
  have hleM : #A ≤ M := by simpa only [ZMod.card] using Finset.card_le_univ A
  match k with
  | 0 => simp only [afBound]; omega
  | 1 => simp only [afBound]; omega
  | 2 => simp only [afBound]; omega
  | 3 => exact valid_af_bound_3 hM hv hinj2 hk
  | 4 => exact valid_af_bound_4 hM hv hinj2 hk
  | 5 => have := valid_af_bound_5_U hM hv hinj2 hk; simp only [afBound]; omega
  | 6 => have := valid_af_bound_6_U hM hv hinj2 hk; simp only [afBound]; omega
  | 7 => have := valid_af_bound_7_U hM hv hinj2 hk; simp only [afBound]; omega
  | 8 => have := valid_af_bound_8_U hM hv hinj2 hk; simp only [afBound]; omega

private lemma odd_lower_bound_le8 {M : ℕ} (hM : 0 < M) (hodd : M % 2 = 1) {A : Finset (ZMod M)}
    (hv : IsValidMod A) {k : ℕ} (hk : #A = k) (hk8 : k ≤ 8) : oddBound k ≤ M := by
  have h1 := af_lower_bound_le8 hM hv (inj2_of_odd hodd A) hk hk8
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
    simp only [oddBound, afBound] at h1 ⊢; omega

private lemma bal_af_lower_bound {M : ℕ} (hM : 0 < M) {A : Finset (ZMod (2 * M))}
    (hv : IsValidMod A) (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M))))
    (he2 : 2 ≤ #(A.filter fun a => a.val % 2 = 0))
    (ho2 : 2 ≤ #(A.filter fun a => a.val % 2 = 1))
    {k : ℕ} (hk : #A = k) (hk5 : 5 ≤ k) (hk8 : k ≤ 8) : balAfBound k ≤ 2 * M := by
  have hb := valid_bal_af_bound hM hv hinj2 he2 ho2
  match k with
  | 5 => exact hb.1 hk
  | 6 => exact hb.2.1 hk
  | 7 => exact hb.2.2.1 hk
  | 8 => exact hb.2.2.2 hk

private lemma canHoldAF_sound : ∀ (k : ℕ), k ≤ 8 →
    ∀ {M : ℕ}, 0 < M → ∀ {A : Finset (ZMod M)}, IsValidMod A →
      Set.InjOn (fun x => 2 * x) (A : Set (ZMod M)) →
      #A = k → ∀ (kb : Bool),
      (kb = true → 2 ≤ #(A.filter fun a => a.val % 2 = 0) ∧
        2 ≤ #(A.filter fun a => a.val % 2 = 1)) →
      canHoldAF M k kb = true
  | 0, _, M, hM, _, _, _, _, _, _ => by simp [canHoldAF]; omega
  | 1, _, M, hM, _, _, _, _, _, _ => by simp [canHoldAF]; omega
  | 2, _, M, hM, A, _, _, hcard, _, _ => by
    let _ : NeZero M := ⟨by omega⟩
    have hleM : #A ≤ M := by simpa only [ZMod.card] using Finset.card_le_univ A
    simp [canHoldAF]; omega
  | k + 3, hk8, M, hM, A, hv, hinj2, hcard, kb, hkb => by
    unfold canHoldAF
    by_cases hodd : M % 2 = 1
    · simp only [hodd, beq_self_eq_true, ite_true, decide_eq_true_eq]
      exact odd_lower_bound_le8 hM hodd hv hcard hk8
    · have hne1 : (M % 2 == 1) = false := by
        rw [beq_eq_false_iff_ne]; exact hodd
      rw [hne1]
      simp only [Bool.false_eq_true, ite_false]
      by_cases hlt5 : k + 3 < 5
      · rw [if_pos hlt5, decide_eq_true_eq]
        exact af_lower_bound_le8 hM hv hinj2 hcard hk8
      · rw [if_neg hlt5]
        obtain ⟨M', rfl⟩ : ∃ M', M = 2 * M' := ⟨M / 2, by omega⟩
        have hM'pos : 0 < M' := by omega
        have hdiv : 2 * M' / 2 = M' := by omega
        cases kb with
        | true =>
          simp only [ite_true, decide_eq_true_eq]
          rcases hkb rfl with ⟨he2, ho2⟩
          exact bal_af_lower_bound hM'pos hv hinj2 he2 ho2 hcard (by omega) hk8
        | false =>
          simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true, decide_eq_true_eq]
          by_cases hbal : 2 ≤ #(A.filter fun a => a.val % 2 = 0) ∧
              2 ≤ #(A.filter fun a => a.val % 2 = 1)
          · exact Or.inl (bal_af_lower_bound hM'pos hv hinj2 hbal.1 hbal.2 hcard (by omega) hk8)
          · right
            have hunb : #(A.filter fun a => a.val % 2 = 0) ≤ 1 ∨
                #(A.filter fun a => a.val % 2 = 1) ≤ 1 := by omega
            obtain ⟨A', hA'c, hA'v, hA'inj2, _⟩ :=
              unbalanced_descent_shift hM'pos hv 1 (by decide) hunb
            rw [hdiv]
            exact canHoldAF_sound (k + 2) (by omega) hM'pos hA'v (hA'inj2 hinj2)
              (by omega) false (fun h => by cases h)

private lemma canHoldGen_sound : ∀ (k : ℕ), k ≤ 8 →
    ∀ {M : ℕ}, 0 < M → ∀ {A : Finset (ZMod M)}, IsValidMod A →
      #A = k → canHoldGen M k = true
  | 0, _, M, hM, _, _, _ => by simp [canHoldGen]; omega
  | 1, _, M, hM, _, _, _ => by simp [canHoldGen]; omega
  | 2, _, M, hM, A, _, hcard => by
    let _ : NeZero M := ⟨by omega⟩
    have hleM : #A ≤ M := by simpa only [ZMod.card] using Finset.card_le_univ A
    simp [canHoldGen]; omega
  | k + 3, hk8, M, hM, A, hv, hcard => by
    unfold canHoldGen
    by_cases hodd : M % 2 = 1
    · simp only [hodd, beq_self_eq_true, ite_true, decide_eq_true_eq]
      exact odd_lower_bound_le8 hM hodd hv hcard hk8
    · have hne1 : (M % 2 == 1) = false := by
        rw [beq_eq_false_iff_ne]; exact hodd
      rw [hne1]
      simp only [Bool.false_eq_true, ite_false, Bool.or_eq_true]
      obtain ⟨M', rfl⟩ : ∃ M', M = 2 * M' := ⟨M / 2, by omega⟩
      have hM'pos : 0 < M' := by omega
      have hdiv : 2 * M' / 2 = M' := by omega
      rw [hdiv]
      by_cases hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M')))
      · by_cases hlt5 : k + 3 < 5
        · right
          rw [if_pos hlt5, decide_eq_true_eq]
          exact af_lower_bound_le8 (by omega) hv hinj2 hcard hk8
        · by_cases hbal : 2 ≤ #(A.filter fun a => a.val % 2 = 0) ∧
              2 ≤ #(A.filter fun a => a.val % 2 = 1)
          · right
            rw [if_neg hlt5, decide_eq_true_eq]
            exact bal_af_lower_bound hM'pos hv hinj2 hbal.1 hbal.2 hcard (by omega) hk8
          · left
            have hunb : #(A.filter fun a => a.val % 2 = 0) ≤ 1 ∨
                #(A.filter fun a => a.val % 2 = 1) ≤ 1 := by omega
            obtain ⟨A', hA'c, hA'v, _, _⟩ :=
              unbalanced_descent_shift hM'pos hv 1 (by decide) hunb
            exact canHoldGen_sound (k + 2) (by omega) hM'pos hA'v (by omega)
      · left
        obtain ⟨_, _, _, hA'c, hA'v⟩ := antipodal_descent hM'pos hv hinj2
        exact canHoldGen_sound (k + 2) (by omega) hM'pos hA'v (by omega)

end SubgroupAndDescent

section BitPackedPackingKernel

private def dpBitPacked (M : ℕ) (B : List ℕ) : ℕ :=
  let baseM := 512 ^ M
  B.foldl (fun acc b =>
    if b == 0 then acc + acc
    else
      let shifted := acc * (512 ^ b)
      acc + (shifted % baseM) + (shifted / baseM)
  ) 1

private def addSlot (acc : ℕ) (idx : ℕ) : ℕ := acc + 512 ^ idx
private def getSlot (acc : ℕ) (idx : ℕ) : ℕ := (acc / (512 ^ idx)) % 512

private def anyGtAux (cap : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | i + 1, a => if a % 512 > cap then true else anyGtAux cap i (a / 512)

private def checkAnchor272 (M cap : ℕ) (B : List ℕ) : Bool :=
  let acc0 := dpBitPacked M B
  let sB := (B.foldl (· + ·) 0) % M
  let acc1 := B.foldl (fun acc b =>
    let t1 := (2 * b) % M
    let t2 := (sB + 2 * M - (2 * b) % M) % M
    addSlot (addSlot acc t1) t2
  ) acc0
  anyGtAux cap M acc1

private def loopJAux (M i' x twoX c cr : ℕ) (B : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, g1, g1p, r1, r1p => (g1, g1p, r1, r1p)
  | j' + 1, g1, g1p, r1, r1p =>
    if j' == i' then loopJAux M i' x twoX c cr B j' g1 g1p r1 r1p
    else
      let y := B.getD j' 0
      let v1 := (twoX + y) % M
      let v2 := (2 * y + x) % M
      loopJAux M i' x twoX c cr B j'
        (g1 + if v1 == c then 1 else 0)
        (g1p + if v2 == c then 1 else 0)
        (r1 + if v1 == cr then 1 else 0)
        (r1p + if v2 == cr then 1 else 0)

private def loopIAux (M cap sB c cr cnt basef baser len : ℕ) (B : List ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, bf, br => cnt + bf + br > cap
  | i' + 1, bf, br =>
    let x := B.getD i' 0
    let twoX := (2 * x) % M
    let rx := (sB + M - x) % M
    let r2x := (sB + M - twoX) % M
    let badf := basef - (if x == c then 1 else 0) - (if twoX == c then 1 else 0)
    let badr := baser - (if rx == c then 1 else 0) - (if r2x == c then 1 else 0)
    let (g1, g1p, r1, r1p) := loopJAux M i' x twoX c cr B len 0 0 0 0
    let bf' := max bf (max (g1 - badf) (g1p - badf))
    let br' := max br (max (r1 - badr) (r1p - badr))
    if cnt + bf' + br' > cap then true
    else loopIAux M cap sB c cr cnt basef baser len B i' bf' br'

private def loopCosetAux (M cap sB acc1 cB c2 crB cr2 len : ℕ) (B : List ℕ) : ℕ → Bool
  | 0 => false
  | idx' + 1 =>
    let c := idx'
    let cnt := getSlot acc1 c
    if cnt + 2 * len ≤ cap then loopCosetAux M cap sB acc1 cB c2 crB cr2 len B idx'
    else
      let cr := (sB + M - c) % M
      let basef := (if c == 0 then 1 else 0) + getSlot cB c + getSlot c2 c
      let baser := (if c == sB then 1 else 0) + getSlot crB c + getSlot cr2 c
      if loopIAux M cap sB c cr cnt basef baser len B len 0 0 then true
      else loopCosetAux M cap sB acc1 cB c2 crB cr2 len B idx'

private def checkAnchorD1Only (M cap : ℕ) (B : List ℕ) : Bool :=
  let acc0 := dpBitPacked M B
  let sB := (B.foldl (· + ·) 0) % M
  let acc1 := B.foldl (fun acc b =>
    let t1 := (2 * b) % M
    let t2 := (sB + 2 * M - (2 * b) % M) % M
    addSlot (addSlot acc t1) t2
  ) acc0
  let cB := B.foldl (fun acc b => addSlot acc b) 0
  let c2 := B.foldl (fun acc b => addSlot acc ((2 * b) % M)) 0
  let crB := B.foldl (fun acc b => addSlot acc ((sB + M - b) % M)) 0
  let cr2 := B.foldl (fun acc b => addSlot acc ((sB + 2 * M - (2 * b) % M) % M)) 0
  loopCosetAux M cap sB acc1 cB c2 crB cr2 B.length B M

private def lexLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => if a < b then true else if a == b then lexLe as bs else false

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

private def sortList : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertSorted x (sortList xs)

private def modPow (p : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | a, e + 1 => (a * modPow p a e) % p

private def isCanonFast (p : ℕ) (L : List ℕ) : Bool :=
  L.all (fun x =>
    if x == 1 then true
    else
      let s := modPow p x (p - 2)
      lexLe L (sortList (L.map (fun y => (s * y) % p)))
  )

private def genNonDecLoop (genTail : ℕ → List (List ℕ)) (hi : ℕ) : ℕ → ℕ → List (List ℕ)
  | _, 0 => []
  | v, f' + 1 =>
    if v > hi then []
    else (genTail v).map (v :: ·) ++ genNonDecLoop genTail hi (v + 1) f'

private def genNonDec (hi : ℕ) : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k' + 1, lo =>
    if lo > hi then []
    else genNonDecLoop (genNonDec hi k') hi lo (hi - lo + 1)

private def canonPats (p k : ℕ) : List (List ℕ) :=
  match k with
  | 0 => [[]]
  | k' + 1 => ((genNonDec (p - 1) k' 1).map (1 :: ·)).filter (isCanonFast p)

private def dedup (L : List ℕ) : List ℕ :=
  L.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

private def eraseOne (x : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: ys => if x == y then ys else y :: eraseOne x ys

private def checkElems (M cap : ℕ) (useD1 : Bool) (elems : List ℕ) : Bool :=
  let anchors := dedup elems
  let Bs := anchors.map (fun a0 => (eraseOne a0 elems).map (fun e => (e + M - a0) % M))
  if Bs.any (checkAnchor272 M cap) then true
  else if useD1 then Bs.any (checkAnchorD1Only M cap)
  else false

private def checkKey1 (p c0 k1 cap : ℕ) (useD1 : Bool) : Bool :=
  (canonPats p k1).all (fun pat1 =>
    let elems := List.replicate c0 0 ++ pat1
    checkElems p cap useD1 elems
  )

private def checkKey2 (p q c0 k1 k2 cap : ℕ) (useD1 : Bool) : Bool :=
  let M := p * q
  let ps1 := canonPats p k1
  let ps2 := canonPats q k2
  ps1.all (fun pat1 =>
    ps2.all (fun pat2 =>
      let elems := List.replicate c0 0
        ++ pat1.map (fun v => (v * q) % M)
        ++ pat2.map (fun v => (v * p) % M)
      checkElems M cap useD1 elems
    )
  )

private def checkKey3 (p q r c0 k1 k2 k3 cap : ℕ) (useD1 : Bool) : Bool :=
  let M := p * q * r
  let ps1 := canonPats p k1
  let ps2 := canonPats q k2
  let ps3 := canonPats r k3
  ps1.all (fun pat1 =>
    ps2.all (fun pat2 =>
      ps3.all (fun pat3 =>
        let elems := List.replicate c0 0
          ++ pat1.map (fun v => (v * (q * r)) % M)
          ++ pat2.map (fun v => (v * (p * r)) % M)
          ++ pat3.map (fun v => (v * (p * q)) % M)
        checkElems M cap useD1 elems
      )
    )
  )

-- ---- 7b: Base-512 Packing Invariant & ZMod Mod-M Arithmetic ----

private def Packs (M : ℕ) (f : ℕ → ℕ) (acc : ℕ) : Prop :=
  acc = ∑ c ∈ Finset.range M, f c * 512 ^ c ∧ ∀ c < M, f c < 512

private lemma sum_lt_pow_512 : ∀ (k : ℕ) (f : ℕ → ℕ),
    (∀ c < k, f c < 512) → ∑ c ∈ Finset.range k, f c * 512 ^ c < 512 ^ k
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := sum_lt_pow_512 k f (fun c hc => hf c (by omega))
    have h2 : f k ≤ 511 := by have := hf k (by omega); omega
    have h3 : f k * 512 ^ k ≤ 511 * 512 ^ k := Nat.mul_le_mul_right _ h2
    omega

private lemma getSlot_of_packs {M : ℕ} {f : ℕ → ℕ} {acc : ℕ}
    (hp : Packs M f acc) {c : ℕ} (hc : c < M) : getSlot acc c = f c := by
  rcases hp with ⟨rfl, hlt⟩
  have hsplit : ∑ i ∈ Finset.range M, f i * 512 ^ i =
      (∑ i ∈ Finset.range c, f i * 512 ^ i) + f c * 512 ^ c +
      (∑ i ∈ Finset.Ico (c + 1) M, f i * 512 ^ i) := by
    have h1 : Finset.range M = Finset.range (c + 1) ∪ Finset.Ico (c + 1) M := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdj : Disjoint (Finset.range (c + 1)) (Finset.Ico (c + 1) M) := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
    rw [h1, Finset.sum_union hdj, Finset.sum_range_succ]
  have hlo : ∑ i ∈ Finset.range c, f i * 512 ^ i < 512 ^ c :=
    sum_lt_pow_512 c f (fun i hi => hlt i (by omega))
  have hhi_dvd : 512 ^ (c + 1) ∣ ∑ i ∈ Finset.Ico (c + 1) M, f i * 512 ^ i := by
    apply Finset.dvd_sum
    intro i hi
    have hic : c + 1 ≤ i := (Finset.mem_Ico.1 hi).1
    exact dvd_mul_of_dvd_right (pow_dvd_pow 512 hic) _
  rcases hhi_dvd with ⟨Q, hQ⟩
  have hpow_pos : 0 < 512 ^ c := pow_pos (by omega) c
  have heq : (∑ i ∈ Finset.range M, f i * 512 ^ i) =
      (∑ i ∈ Finset.range c, f i * 512 ^ i) + 512 ^ c * (f c + 512 * Q) := by
    rw [hsplit, hQ, pow_succ]; ring
  dsimp only [getSlot]
  rw [heq, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt c hc)]

private lemma addSlot_packs {M : ℕ} {f : ℕ → ℕ} {acc : ℕ}
    (hp : Packs M f acc) {idx : ℕ} (hidx : idx < M) (hsmall : f idx + 1 < 512) :
    Packs M (fun c => f c + if c = idx then 1 else 0) (addSlot acc idx) := by
  rcases hp with ⟨rfl, hlt⟩
  constructor
  · dsimp only [addSlot]
    have hsum : ∑ c ∈ Finset.range M, (f c + if c = idx then 1 else 0) * 512 ^ c =
        (∑ c ∈ Finset.range M, f c * 512 ^ c) +
        (∑ c ∈ Finset.range M, (if c = idx then 1 else 0) * 512 ^ c) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    have hsingle : ∑ c ∈ Finset.range M, (if c = idx then 1 else 0) * 512 ^ c = 512 ^ idx := by
      rw [Finset.sum_eq_single idx]
      · simp
      · intro c _ hne; simp [hne]
      · intro h; exact (h (Finset.mem_range.2 hidx)).elim
    rw [hsum, hsingle]
  · intro c hc
    by_cases hci : c = idx
    · subst hci; simp [hsmall]
    · simp [hci, hlt c hc]

private lemma packs_zero (M : ℕ) : Packs M (fun _ => 0) 0 := by
  refine ⟨by simp, fun _ _ => by dsimp only; omega⟩

private lemma packs_unit {M : ℕ} (hM : 0 < M) :
    Packs M (fun c => if c = 0 then 1 else 0) 1 := by
  constructor
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro c _ hc; simp [hc]
    · intro h; exact (h (Finset.mem_range.2 hM)).elim
  · intro c _; dsimp only; split_ifs <;> omega

private lemma anyGtAux_sound (cap : ℕ) : ∀ (k a : ℕ),
    anyGtAux cap k a = true → ∃ j < k, cap < (a / 512 ^ j) % 512
  | 0, _, h => by simp [anyGtAux] at h
  | k + 1, a, h => by
    unfold anyGtAux at h
    by_cases hgt : a % 512 > cap
    · exact ⟨0, by omega, by simpa using hgt⟩
    · rw [if_neg hgt] at h
      obtain ⟨j, hj, hlt⟩ := anyGtAux_sound cap k (a / 512) h
      refine ⟨j + 1, by omega, ?_⟩
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hlt

private lemma dpStep_packs {M b : ℕ} (hM : 0 < M) (hb : b < M) {f : ℕ → ℕ} {acc : ℕ}
    (hp : Packs M f acc)
    (hsmall : ∀ c < M, f c + f ((c + M - b) % M) < 512) :
    Packs M (fun c => f c + f ((c + M - b) % M))
      (if b == 0 then acc + acc
       else let shifted := acc * (512 ^ b); acc + (shifted % (512 ^ M)) + (shifted / (512 ^ M))) := by
  rcases hp with ⟨rfl, hlt⟩
  by_cases hb0 : b = 0
  · subst hb0
    simp only [beq_self_eq_true, ite_true]
    refine ⟨?_, hsmall⟩
    have : ∀ c ∈ Finset.range M, (f c + f ((c + M - 0) % M)) * 512 ^ c =
        f c * 512 ^ c + f c * 512 ^ c := by
      intro c hc
      have hcM : c < M := Finset.mem_range.1 hc
      have hmod : (c + M - 0) % M = c := by simp [Nat.mod_eq_of_lt hcM]
      rw [hmod]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
  · have hne : (b == 0) = false := by rw [beq_eq_false_iff_ne]; exact hb0
    rw [hne]; simp only [Bool.false_eq_true, ite_false]
    refine ⟨?_, hsmall⟩
    have hsplit : ∑ i ∈ Finset.range M, f i * 512 ^ i =
        (∑ i ∈ Finset.range (M - b), f i * 512 ^ i) +
        (∑ i ∈ Finset.Ico (M - b) M, f i * 512 ^ i) := by
      have h1 : Finset.range M = Finset.range (M - b) ∪ Finset.Ico (M - b) M := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdj : Disjoint (Finset.range (M - b)) (Finset.Ico (M - b) M) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
      rw [h1, Finset.sum_union hdj]
    have hlo_eq : (∑ i ∈ Finset.range (M - b), f i * 512 ^ i) * 512 ^ b =
        ∑ j ∈ Finset.Ico b M, f (j - b) * 512 ^ j := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun i _ => i + b) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
      · intro i1 _ i2 _ h; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj
        exact ⟨j - b, Finset.mem_range.2 (by omega), by omega⟩
      · intro i _; rw [mul_assoc, ← pow_add, Nat.add_sub_cancel]
    have hhi_eq : (∑ i ∈ Finset.Ico (M - b) M, f i * 512 ^ i) * 512 ^ b =
        512 ^ M * (∑ j ∈ Finset.range b, f (j + M - b) * 512 ^ j) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => i + b - M) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
      · intro i1 hi1 i2 hi2 h; simp only [Finset.mem_Ico] at hi1 hi2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + M - b, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        have h1 : i + b - M + M - b = i := by omega
        have h2 : M + (i + b - M) = i + b := by omega
        rw [h1]
        calc f i * 512 ^ i * 512 ^ b = f i * 512 ^ (i + b) := by rw [mul_assoc, ← pow_add]
          _ = f i * 512 ^ (M + (i + b - M)) := by rw [h2]
          _ = 512 ^ M * (f i * 512 ^ (i + b - M)) := by rw [pow_add]; ring
    have hlo_lt : ∑ j ∈ Finset.Ico b M, f (j - b) * 512 ^ j < 512 ^ M := by
      have hle : ∑ j ∈ Finset.Ico b M, f (j - b) * 512 ^ j ≤
          ∑ j ∈ Finset.range M, (if b ≤ j then f (j - b) else 0) * 512 ^ j := by
        have hsub : Finset.Ico b M ⊆ Finset.range M := by
          intro j hj; exact Finset.mem_range.2 (Finset.mem_Ico.1 hj).2
        calc ∑ j ∈ Finset.Ico b M, f (j - b) * 512 ^ j
            = ∑ j ∈ Finset.Ico b M, (if b ≤ j then f (j - b) else 0) * 512 ^ j :=
              Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Ico.1 hj).1]
          _ ≤ ∑ j ∈ Finset.range M, (if b ≤ j then f (j - b) else 0) * 512 ^ j :=
              Finset.sum_le_sum_of_subset hsub
      have hltM := sum_lt_pow_512 M (fun j => if b ≤ j then f (j - b) else 0) (fun j hj => by
        split_ifs with hbj
        · exact hlt (j - b) (by omega)
        · omega)
      omega
    have hshifted : (∑ i ∈ Finset.range M, f i * 512 ^ i) * 512 ^ b =
        (∑ j ∈ Finset.Ico b M, f (j - b) * 512 ^ j) +
        512 ^ M * (∑ j ∈ Finset.range b, f (j + M - b) * 512 ^ j) := by
      rw [hsplit, add_mul, hlo_eq, hhi_eq]
    have hpowM : 0 < 512 ^ M := pow_pos (by omega) M
    have hmod : ((∑ i ∈ Finset.range M, f i * 512 ^ i) * 512 ^ b) % 512 ^ M =
        ∑ j ∈ Finset.Ico b M, f (j - b) * 512 ^ j := by
      rw [hshifted, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
    have hdiv : ((∑ i ∈ Finset.range M, f i * 512 ^ i) * 512 ^ b) / 512 ^ M =
        ∑ j ∈ Finset.range b, f (j + M - b) * 512 ^ j := by
      rw [hshifted, Nat.add_mul_div_left _ _ hpowM, Nat.div_eq_of_lt hlo_lt, zero_add]
    have hrot : (∑ j ∈ Finset.Ico b M, f (j - b) * 512 ^ j) +
        (∑ j ∈ Finset.range b, f (j + M - b) * 512 ^ j) =
        ∑ c ∈ Finset.range M, f ((c + M - b) % M) * 512 ^ c := by
      have h1 : Finset.range M = Finset.range b ∪ Finset.Ico b M := by
        ext c; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdj : Disjoint (Finset.range b) (Finset.Ico b M) := by
        rw [Finset.disjoint_left]; intro c hc1 hc2
        simp only [Finset.mem_range, Finset.mem_Ico] at hc1 hc2; omega
      rw [h1, Finset.sum_union hdj, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjb := Finset.mem_range.1 hj
        have hm : (j + M - b) % M = j + M - b := Nat.mod_eq_of_lt (by omega)
        rw [hm]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 := (Finset.mem_Ico.1 hj).1
        have hj2 := (Finset.mem_Ico.1 hj).2
        have hm : (j + M - b) % M = j - b := by
          have : j + M - b = (j - b) + M := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm]
    dsimp only
    rw [hmod, hdiv, add_assoc, hrot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring

private lemma zmod_add_val_mod {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N) (x y : ZMod N) :
    (x + y).val % M = (x.val % M + y.val % M) % M := by
  let _ : NeZero N := ⟨by omega⟩
  let _ : NeZero M := ⟨by omega⟩
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hd, Nat.add_mod]

private lemma zmod_sub_val_mod {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N) (x y : ZMod N) :
    (x - y).val % M = (x.val % M + M - y.val % M) % M := by
  let _ : NeZero N := ⟨by omega⟩
  let _ : NeZero M := ⟨by omega⟩
  have hsum : ((x - y).val % M + y.val % M) % M = x.val % M := by
    rw [← zmod_add_val_mod hN hM hd (x - y) y, sub_add_cancel]
  have hy_lt : y.val % M < M := Nat.mod_lt _ hM
  have hd_lt : (x - y).val % M < M := Nat.mod_lt _ hM
  have h1 : (((x - y).val % M : ℕ) : ZMod M) + ((y.val % M : ℕ) : ZMod M) = ((x.val % M : ℕ) : ZMod M) := by
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff', hsum, Nat.mod_eq_of_lt (Nat.mod_lt _ hM)]
  have h2 : (((x.val % M + M - y.val % M : ℕ) : ZMod M)) + ((y.val % M : ℕ) : ZMod M) =
      ((x.val % M : ℕ) : ZMod M) := by
    rw [← Nat.cast_add, show x.val % M + M - y.val % M + y.val % M = x.val % M + M by omega,
      ZMod.natCast_eq_natCast_iff', Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hM)]
  have h3 : (((x - y).val % M : ℕ) : ZMod M) = ((x.val % M + M - y.val % M : ℕ) : ZMod M) :=
    add_right_cancel (h1.trans h2.symm)
  have h4 := (ZMod.natCast_eq_natCast_iff' _ _ M).1 h3
  rwa [Nat.mod_eq_of_lt hd_lt] at h4

private lemma zmod_two_mul_val_mod {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N) (x : ZMod N) :
    (2 * x).val % M = (2 * (x.val % M)) % M := by
  rw [two_mul, two_mul, zmod_add_val_mod hN hM hd x x]

private lemma zmod_mul_val_mod {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N) (x y : ZMod N) :
    (x * y).val % M = ((x.val % M) * (y.val % M)) % M := by
  let _ : NeZero N := ⟨by omega⟩
  let _ : NeZero M := ⟨by omega⟩
  rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ hd, Nat.mul_mod]

private lemma zmod_list_sum_val_mod {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N) :
    ∀ (L : List (ZMod N)),
      L.sum.val % M = ((L.map (fun x => x.val % M)).foldl (· + ·) 0) % M := by
  have hfold : ∀ (L : List ℕ) (a : ℕ), L.foldl (· + ·) a = a + L.sum := by
    intro L; induction L with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp only [List.foldl_cons, List.sum_cons, ih]; omega
  intro L
  rw [hfold, zero_add]
  induction L with
  | nil =>
    let _ : NeZero N := ⟨by omega⟩
    simp [ZMod.val_zero]
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    rw [zmod_add_val_mod hN hM hd x xs.sum, ih, Nat.add_mod_mod]

private lemma zmod_coset_card {N M : ℕ} [NeZero N] (hM : 0 < M) (hd : M ∣ N)
    {c : ℕ} (hc : c < M) :
    #(Finset.univ.filter fun z : ZMod N => z.val % M = c) = N / M := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hq : M * (N / M) = N := Nat.mul_div_cancel' hd
  have hbij : #(Finset.univ.filter fun z : ZMod N => z.val % M = c) = #(Finset.range (N / M)) := by
    refine Finset.card_bij (fun z _ => z.val / M) ?_ ?_ ?_
    · intro z _
      have hzlt : z.val < N := ZMod.val_lt z
      exact Finset.mem_range.2 ((Nat.div_lt_iff_lt_mul hM).2 (by rw [mul_comm, hq]; exact hzlt))
    · intro z1 hz1 z2 hz2 hdiv
      have hm1 : z1.val % M = c := (Finset.mem_filter.1 hz1).2
      have hm2 : z2.val % M = c := (Finset.mem_filter.1 hz2).2
      apply ZMod.val_injective N
      have e1 := Nat.div_add_mod z1.val M
      have e2 := Nat.div_add_mod z2.val M
      rw [hm1] at e1; rw [hm2] at e2; rw [hdiv] at e1; omega
    · intro k hk
      have hklt : k < N / M := Finset.mem_range.1 hk
      have hltN : M * k + c < N := by
        have h1 : M * k + M ≤ M * (N / M) := by
          have : k + 1 ≤ N / M := hklt
          calc M * k + M = M * (k + 1) := by ring
            _ ≤ M * (N / M) := Nat.mul_le_mul_left M this
        omega
      refine ⟨((M * k + c : ℕ) : ZMod N), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltN, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltN, Nat.mul_add_div hM, Nat.div_eq_of_lt hc, add_zero]
  rw [hbij, Finset.card_range]

private lemma dpBitPacked_foldl_packs {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N) :
    ∀ (L : List (ZMod N)) (B0 : Finset (ZMod N)) (acc0 : ℕ),
      L.Nodup → (∀ x ∈ L, x ∉ B0) → #B0 + L.length ≤ 8 →
      Packs M (fun c => #(B0.powerset.filter fun S => (∑ x ∈ S, x).val % M = c)) acc0 →
      Packs M (fun c => #((B0 ∪ L.toFinset).powerset.filter fun S => (∑ x ∈ S, x).val % M = c))
        ((L.map fun x => x.val % M).foldl (fun acc b =>
          if b == 0 then acc + acc
          else let shifted := acc * (512 ^ b); acc + (shifted % (512 ^ M)) + (shifted / (512 ^ M))) acc0)
  | [], B0, acc0, _, _, _, hp0 => by simpa using hp0
  | x :: xs, B0, acc0, hnodup, hdisj, hlen, hp0 => by
    classical
    rcases List.nodup_cons.1 hnodup with ⟨hx_not_xs, hxs_nodup⟩
    have hx_not_B0 : x ∉ B0 := hdisj x (by simp)
    let f0 := fun c => #(B0.powerset.filter fun S => (∑ z ∈ S, z).val % M = c)
    let B1 := insert x B0
    have hB1_card : #B1 = #B0 + 1 := Finset.card_insert_of_notMem hx_not_B0
    have hcount_step : ∀ c < M,
        #(B1.powerset.filter fun S => (∑ z ∈ S, z).val % M = c) =
          f0 c + f0 ((c + M - x.val % M) % M) := by
      intro c hc
      let P_no := B1.powerset.filter (fun S => (∑ z ∈ S, z).val % M = c ∧ x ∉ S)
      let P_yes := B1.powerset.filter (fun S => (∑ z ∈ S, z).val % M = c ∧ x ∈ S)
      have hsplit : B1.powerset.filter (fun S => (∑ z ∈ S, z).val % M = c) = P_no ∪ P_yes := by
        ext S; simp only [P_no, P_yes, Finset.mem_filter, Finset.mem_union]; tauto
      have hdj : Disjoint P_no P_yes := by
        rw [Finset.disjoint_left]; intro S h1 h2
        exact (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2.2
      rw [hsplit, Finset.card_union_of_disjoint hdj]
      have hno : P_no = B0.powerset.filter (fun S => (∑ z ∈ S, z).val % M = c) := by
        ext S
        simp only [P_no, B1, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hsub, hsum, hxS⟩
          refine ⟨fun z hz => ?_, hsum⟩
          rcases Finset.mem_insert.1 (hsub hz) with rfl | hz0
          · exact (hxS hz).elim
          · exact hz0
        · rintro ⟨hsub, hsum⟩
          exact ⟨hsub.trans (Finset.subset_insert x B0), hsum, fun hxS => hx_not_B0 (hsub hxS)⟩
      have hyes : #P_yes = f0 ((c + M - x.val % M) % M) := by
        refine Finset.card_bij (fun S _ => S.erase x) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.1 hS with ⟨hSp, hsum, hxS⟩
          have hSsub : S ⊆ insert x B0 := Finset.mem_powerset.1 hSp
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun z hz => ?_, ?_⟩
          · rcases Finset.mem_erase.1 hz with ⟨hne, hzS⟩
            rcases Finset.mem_insert.1 (hSsub hzS) with rfl | hz0
            · exact (hne rfl).elim
            · exact hz0
          · have hsum' : ∑ z ∈ S.erase x, z = (∑ z ∈ S, z) - x := by
              have := Finset.add_sum_erase S (fun z => z) hxS
              linear_combination this
            rw [hsum', zmod_sub_val_mod hN hM hd, hsum]
        · intro S1 h1 S2 h2 heq
          have hx1 : x ∈ S1 := (Finset.mem_filter.1 h1).2.2
          have hx2 : x ∈ S2 := (Finset.mem_filter.1 h2).2.2
          rw [← Finset.insert_erase hx1, ← Finset.insert_erase hx2, heq]
        · intro T hT
          rcases Finset.mem_filter.1 hT with ⟨hTp, hsumT⟩
          have hTsub : T ⊆ B0 := Finset.mem_powerset.1 hTp
          have hxT : x ∉ T := fun hx => hx_not_B0 (hTsub hx)
          refine ⟨insert x T, ?_, Finset.erase_insert hxT⟩
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.insert_subset_insert x hTsub, ?_, Finset.mem_insert_self x T⟩
          rw [Finset.sum_insert hxT, zmod_add_val_mod hN hM hd, hsumT]
          have hxm : x.val % M < M := Nat.mod_lt _ hM
          rw [Nat.add_mod_mod, show x.val % M + (c + M - x.val % M) = c + M by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hc]
      rw [hno, hyes]
    have hsmall : ∀ c < M, f0 c + f0 ((c + M - x.val % M) % M) < 512 := by
      intro c hc
      rw [← hcount_step c hc]
      have h1 : #(B1.powerset.filter fun S => (∑ z ∈ S, z).val % M = c) ≤ #(B1.powerset) :=
        Finset.card_filter_le _ _
      rw [Finset.card_powerset, hB1_card] at h1
      have hle8 : #B0 + 1 ≤ 8 := by simp only [List.length_cons] at hlen; omega
      have hpow : 2 ^ (#B0 + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hle8
      omega
    have hstep := dpStep_packs hM (Nat.mod_lt x.val hM) hp0 hsmall
    have hp1 : Packs M (fun c => #(B1.powerset.filter fun S => (∑ z ∈ S, z).val % M = c))
        (if x.val % M == 0 then acc0 + acc0
         else let shifted := acc0 * (512 ^ (x.val % M)); acc0 + (shifted % (512 ^ M)) + (shifted / (512 ^ M))) := by
      refine ⟨?_, fun c hc => by dsimp only; rw [hcount_step c hc]; exact hsmall c hc⟩
      rw [hstep.1]
      refine Finset.sum_congr rfl fun c hc => ?_
      dsimp only
      rw [hcount_step c (Finset.mem_range.1 hc)]
    have hdisj1 : ∀ y ∈ xs, y ∉ B1 := by
      intro y hy hy1
      rcases Finset.mem_insert.1 hy1 with rfl | hy0
      · exact hx_not_xs hy
      · exact hdisj y (by simp [hy]) hy0
    have hlen1 : #B1 + xs.length ≤ 8 := by simp only [List.length_cons] at hlen; omega
    have hrec := dpBitPacked_foldl_packs hN hM hd xs B1 _ hxs_nodup hdisj1 hlen1 hp1
    have hunion : B0 ∪ (x :: xs).toFinset = B1 ∪ xs.toFinset := by
      ext z; simp only [B1, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
    rw [hunion]
    simpa only [List.map_cons, List.foldl_cons] using hrec

private lemma dpBitPacked_packs {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N)
    (L : List (ZMod N)) (hnodup : L.Nodup) (hlen : L.length ≤ 8) :
    Packs M (fun c => #(L.toFinset.powerset.filter fun S => (∑ x ∈ S, x).val % M = c))
      (dpBitPacked M (L.map fun x => x.val % M)) := by
  let _ : NeZero N := ⟨by omega⟩
  have hp0 : Packs M (fun c => #((∅ : Finset (ZMod N)).powerset.filter fun S => (∑ x ∈ S, x).val % M = c)) 1 := by
    have hfun : (fun c => #((∅ : Finset (ZMod N)).powerset.filter fun S => (∑ x ∈ S, x).val % M = c)) =
        (fun c => if c = 0 then 1 else 0) := by
      funext c
      rw [Finset.powerset_empty]
      by_cases hc0 : c = 0
      · subst hc0
        simp only [Finset.filter_singleton, Finset.sum_empty, ZMod.val_zero, Nat.zero_mod,
          ite_true, Finset.card_singleton]
      · simp only [Finset.filter_singleton, Finset.sum_empty, ZMod.val_zero, Nat.zero_mod,
          if_neg (Ne.symm hc0), Finset.card_empty, if_neg hc0]
    rw [hfun]
    exact packs_unit hM
  have h := dpBitPacked_foldl_packs hN hM hd L ∅ 1 hnodup (by simp) (by simpa using hlen) hp0
  simpa only [Finset.empty_union, dpBitPacked] using h

private lemma foldl_addSlot_packs {α : Type*} [DecidableEq α] {M : ℕ} (hM : 0 < M)
    (g : α → ℕ) (hg : ∀ x, g x < M) :
    ∀ (L : List α) (S0 : Finset α) (f0 : ℕ → ℕ) (acc0 : ℕ),
      L.Nodup → (∀ x ∈ L, x ∉ S0) →
      (∀ c < M, f0 c + #((S0 ∪ L.toFinset).filter fun x => g x = c) < 512) →
      Packs M (fun c => f0 c + #(S0.filter fun x => g x = c)) acc0 →
      Packs M (fun c => f0 c + #((S0 ∪ L.toFinset).filter fun x => g x = c))
        (L.foldl (fun acc x => addSlot acc (g x)) acc0)
  | [], S0, _, _, _, _, _, hp0 => by simpa using hp0
  | x :: xs, S0, f0, acc0, hnodup, hdisj, hsmall, hp0 => by
    classical
    rcases List.nodup_cons.1 hnodup with ⟨hx_not_xs, hxs_nodup⟩
    have hx_not_S0 : x ∉ S0 := hdisj x (by simp)
    let S1 := insert x S0
    have hstep_eq : ∀ c, #(S1.filter fun z => g z = c) =
        #(S0.filter fun z => g z = c) + if c = g x then 1 else 0 := by
      intro c
      rw [Finset.filter_insert]
      by_cases hcx : c = g x
      · subst hcx
        rw [if_pos rfl, if_pos rfl, Finset.card_insert_of_notMem (by simp [hx_not_S0])]
      · have hxc : ¬ g x = c := fun h => hcx h.symm
        rw [if_neg hxc, if_neg hcx, add_zero]
    have hunion : S0 ∪ (x :: xs).toFinset = S1 ∪ xs.toFinset := by
      ext z; simp only [S1, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
    have hlt_x : (f0 (g x) + #(S0.filter fun z => g z = g x)) + 1 < 512 := by
      have h1 := hsmall (g x) (hg x)
      rw [hunion] at h1
      have hsub : S1.filter (fun z => g z = g x) ⊆ (S1 ∪ xs.toFinset).filter (fun z => g z = g x) :=
        Finset.filter_subset_filter _ Finset.subset_union_left
      have hle := Finset.card_le_card hsub
      have heq := hstep_eq (g x)
      simp only [ite_true] at heq
      omega
    have hp1_raw := addSlot_packs hp0 (hg x) hlt_x
    have hp1 : Packs M (fun c => f0 c + #(S1.filter fun z => g z = c)) (addSlot acc0 (g x)) := by
      have hfun : (fun c => f0 c + #(S1.filter fun z => g z = c)) =
          (fun c => (f0 c + #(S0.filter fun z => g z = c)) + if c = g x then 1 else 0) := by
        funext c; rw [hstep_eq c]; omega
      rw [hfun]; exact hp1_raw
    have hdisj1 : ∀ y ∈ xs, y ∉ S1 := by
      intro y hy hy1
      rcases Finset.mem_insert.1 hy1 with rfl | hy0
      · exact hx_not_xs hy
      · exact hdisj y (by simp [hy]) hy0
    have hsmall1 : ∀ c < M, f0 c + #((S1 ∪ xs.toFinset).filter fun z => g z = c) < 512 := by
      intro c hc; rw [← hunion]; exact hsmall c hc
    have hrec := foldl_addSlot_packs hM g hg xs S1 f0 (addSlot acc0 (g x)) hxs_nodup hdisj1 hsmall1 hp1
    rw [hunion]
    simpa only [List.foldl_cons] using hrec

private lemma foldl_addSlot2_packs {α : Type*} [DecidableEq α] {M : ℕ} (hM : 0 < M)
    (g1 g2 : α → ℕ) (hg1 : ∀ x, g1 x < M) (hg2 : ∀ x, g2 x < M) :
    ∀ (L : List α) (S0 : Finset α) (f0 : ℕ → ℕ) (acc0 : ℕ),
      L.Nodup → (∀ x ∈ L, x ∉ S0) →
      (∀ c < M, f0 c + #((S0 ∪ L.toFinset).filter fun x => g1 x = c) +
          #((S0 ∪ L.toFinset).filter fun x => g2 x = c) < 512) →
      Packs M (fun c => f0 c + #(S0.filter fun x => g1 x = c) +
          #(S0.filter fun x => g2 x = c)) acc0 →
      Packs M (fun c => f0 c + #((S0 ∪ L.toFinset).filter fun x => g1 x = c) +
          #((S0 ∪ L.toFinset).filter fun x => g2 x = c))
        (L.foldl (fun acc x => addSlot (addSlot acc (g1 x)) (g2 x)) acc0)
  | [], S0, _, _, _, _, _, hp0 => by simpa using hp0
  | x :: xs, S0, f0, acc0, hnodup, hdisj, hsmall, hp0 => by
    classical
    rcases List.nodup_cons.1 hnodup with ⟨hx_not_xs, hxs_nodup⟩
    have hx_not_S0 : x ∉ S0 := hdisj x (by simp)
    let S1 := insert x S0
    have hunion : S0 ∪ (x :: xs).toFinset = S1 ∪ xs.toFinset := by
      ext z; simp only [S1, List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
    have hstep1 : ∀ c, #(S1.filter fun z => g1 z = c) =
        #(S0.filter fun z => g1 z = c) + if c = g1 x then 1 else 0 := by
      intro c; rw [Finset.filter_insert]
      by_cases hcx : c = g1 x
      · subst hcx; rw [if_pos rfl, if_pos rfl, Finset.card_insert_of_notMem (by simp [hx_not_S0])]
      · rw [if_neg (Ne.symm hcx), if_neg hcx, add_zero]
    have hstep2 : ∀ c, #(S1.filter fun z => g2 z = c) =
        #(S0.filter fun z => g2 z = c) + if c = g2 x then 1 else 0 := by
      intro c; rw [Finset.filter_insert]
      by_cases hcx : c = g2 x
      · subst hcx; rw [if_pos rfl, if_pos rfl, Finset.card_insert_of_notMem (by simp [hx_not_S0])]
      · rw [if_neg (Ne.symm hcx), if_neg hcx, add_zero]
    have hle_S1 : ∀ c < M, f0 c + #(S1.filter fun z => g1 z = c) +
        #(S1.filter fun z => g2 z = c) < 512 := by
      intro c hc
      have h1 := hsmall c hc
      rw [hunion] at h1
      have hsub1 : S1.filter (fun z => g1 z = c) ⊆ (S1 ∪ xs.toFinset).filter (fun z => g1 z = c) :=
        Finset.filter_subset_filter _ Finset.subset_union_left
      have hsub2 : S1.filter (fun z => g2 z = c) ⊆ (S1 ∪ xs.toFinset).filter (fun z => g2 z = c) :=
        Finset.filter_subset_filter _ Finset.subset_union_left
      have hle1 := Finset.card_le_card hsub1
      have hle2 := Finset.card_le_card hsub2
      omega
    have hlt1 : (f0 (g1 x) + #(S0.filter fun z => g1 z = g1 x) +
        #(S0.filter fun z => g2 z = g1 x)) + 1 < 512 := by
      have h1 := hle_S1 (g1 x) (hg1 x)
      have hs1 := hstep1 (g1 x); simp only [ite_true] at hs1
      have hs2 := hstep2 (g1 x)
      omega
    have hp_mid := addSlot_packs hp0 (hg1 x) hlt1
    have hlt2 : ((f0 (g2 x) + #(S0.filter fun z => g1 z = g2 x) +
        #(S0.filter fun z => g2 z = g2 x)) + if g2 x = g1 x then 1 else 0) + 1 < 512 := by
      have h1 := hle_S1 (g2 x) (hg2 x)
      have hs1 := hstep1 (g2 x)
      have hs2 := hstep2 (g2 x); simp only [ite_true] at hs2
      omega
    have hp_end := addSlot_packs hp_mid (hg2 x) hlt2
    have hp1 : Packs M (fun c => f0 c + #(S1.filter fun z => g1 z = c) +
        #(S1.filter fun z => g2 z = c)) (addSlot (addSlot acc0 (g1 x)) (g2 x)) := by
      have hfun : (fun c => f0 c + #(S1.filter fun z => g1 z = c) + #(S1.filter fun z => g2 z = c)) =
          (fun c => (f0 c + #(S0.filter fun z => g1 z = c) + #(S0.filter fun z => g2 z = c) +
            if c = g1 x then 1 else 0) + if c = g2 x then 1 else 0) := by
        funext c; rw [hstep1 c, hstep2 c]; omega
      rw [hfun]; exact hp_end
    have hdisj1 : ∀ y ∈ xs, y ∉ S1 := by
      intro y hy hy1
      rcases Finset.mem_insert.1 hy1 with rfl | hy0
      · exact hx_not_xs hy
      · exact hdisj y (by simp [hy]) hy0
    have hsmall1 : ∀ c < M, f0 c + #((S1 ∪ xs.toFinset).filter fun z => g1 z = c) +
        #((S1 ∪ xs.toFinset).filter fun z => g2 z = c) < 512 := by
      intro c hc; rw [← hunion]; exact hsmall c hc
    have hrec := foldl_addSlot2_packs hM g1 g2 hg1 hg2 xs S1 f0 _ hxs_nodup hdisj1 hsmall1 hp1
    rw [hunion]
    simpa only [List.foldl_cons] using hrec

-- ---- 7c: Validity Packing Theorems (272 + d1) ----

private lemma multiset_eq_of_valid_pad {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0)
    (P : Multiset (ZMod N)) (hPB : ∀ x ∈ P, x ∈ B)
    (Q : Finset (ZMod N)) (hQB : Q ⊆ B)
    (hcard : P.card ≤ #Q) (hsum : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  let P' : Multiset (ZMod N) := P + Multiset.replicate (#Q - P.card) 0
  have hP'A : ∀ x ∈ P', x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.1 hx with hxP | hxR
    · exact Finset.mem_of_mem_erase (hB ▸ hPB x hxP)
    · rw [Multiset.eq_of_mem_replicate hxR]; exact h0
  have hQA : Q ⊆ A := fun x hx => Finset.mem_of_mem_erase (hB ▸ hQB hx)
  have hP'card : P'.card = #Q := by
    simp only [P', Multiset.card_add, Multiset.card_replicate]; omega
  have hP'sum : P'.sum = ∑ x ∈ Q, x := by
    simp only [P', Multiset.sum_add, Multiset.sum_replicate, smul_zero, add_zero, hsum]
  have heq : P' = Q.val := multiset_eq_of_valid hv P' hP'A Q hQA hP'card hP'sum
  have h0_not_Q : (0 : ZMod N) ∉ Q := fun h => by
    have := hQB h; rw [hB] at this; exact (Finset.mem_erase.1 this).1 rfl
  have hzero_cnt : #Q - P.card = 0 := by
    by_contra hne
    have h0mem : (0 : ZMod N) ∈ P' := by
      apply Multiset.mem_add.2; right
      exact Multiset.mem_replicate.2 ⟨hne, rfl⟩
    rw [heq] at h0mem
    exact h0_not_Q (Finset.mem_def.2 h0mem)
  simpa [P', hzero_cnt] using heq

private lemma multiset_sum_ne_sum_B {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0)
    (P : Multiset (ZMod N)) (hPB : ∀ x ∈ P, x ∈ B) (hcard : P.card ≤ #B)
    {x : ZMod N} (hdup : 2 ≤ P.count x) :
    P.sum ≠ ∑ z ∈ B, z := by
  intro hsum
  have heq := multiset_eq_of_valid_pad hv h0 hB P hPB B (Finset.Subset.refl B) hcard hsum
  have hle1 : P.count x ≤ 1 := by
    rw [heq]
    by_cases hx : x ∈ B
    · rw [Multiset.count_eq_one_of_mem B.nodup hx]
    · rw [Multiset.count_eq_zero.2 hx]; omega
  omega

private lemma subset_sum_inj_B {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) (B.powerset : Set (Finset (ZMod N))) := by
  intro S hS T hT hsum
  have hSB : S ⊆ B := Finset.mem_powerset.1 (Finset.mem_coe.1 hS)
  have hTB : T ⊆ B := Finset.mem_powerset.1 (Finset.mem_coe.1 hT)
  rcases le_total #S #T with hle | hle
  · have heq := multiset_eq_of_valid_pad hv h0 hB S.val (fun x hx => hSB hx) T hTB hle
      (by rw [finset_val_sum]; exact hsum)
    exact Finset.val_injective heq
  · have heq := multiset_eq_of_valid_pad hv h0 hB T.val (fun x hx => hTB hx) S hSB hle
      (by rw [finset_val_sum]; exact hsum.symm)
    exact (Finset.val_injective heq).symm

private lemma two_mul_ne_subset_sum {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0)
    {x : ZMod N} (hx : x ∈ B) {S : Finset (ZMod N)} (hSB : S ⊆ B) :
    2 * x ≠ ∑ z ∈ S, z := by
  intro hsum
  have hxA : x ∈ A := Finset.mem_of_mem_erase (hB ▸ hx)
  have hxne0 : x ≠ 0 := (Finset.mem_erase.1 (hB ▸ hx)).1
  by_cases hS2 : 2 ≤ #S
  · let P : Multiset (ZMod N) := x ::ₘ x ::ₘ 0
    have hP : P = S.val :=
      multiset_eq_of_valid_pad hv h0 hB P
        (fun z hz => by simp only [P, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz; rcases hz with rfl | rfl <;> exact hx)
        S hSB (by simp only [P, Multiset.card_cons, Multiset.card_zero]; omega)
        (by simp only [P, Multiset.sum_cons, Multiset.sum_zero, add_zero]; linear_combination hsum)
    have hcnt : P.count x = 2 := by simp [P]
    rw [hP] at hcnt
    have hle1 : S.val.count x ≤ 1 := by
      by_cases hxS : x ∈ S
      · rw [Multiset.count_eq_one_of_mem S.nodup hxS]
      · rw [Multiset.count_eq_zero.2 hxS]; omega
    omega
  · by_cases hS0 : #S = 0
    · rw [Finset.card_eq_zero.1 hS0, Finset.sum_empty] at hsum
      have := hinj2 (Finset.mem_coe.2 hxA) (Finset.mem_coe.2 h0) (by simpa using hsum)
      exact hxne0 this
    · have hS1 : #S = 1 := by omega
      rcases Finset.card_eq_one.1 hS1 with ⟨y, rfl⟩
      rw [Finset.sum_singleton] at hsum
      have hyB : y ∈ B := hSB (Finset.mem_singleton_self y)
      have hyA : y ∈ A := Finset.mem_of_mem_erase (hB ▸ hyB)
      have hy0 : y ≠ 0 := (Finset.mem_erase.1 (hB ▸ hyB)).1
      have h := no_3ap hv hinj2 hyA h0 hxA (by linear_combination -hsum)
      exact hy0 (h.1.trans h.2.symm)

private lemma ref_two_mul_ne_subset_sum {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0)
    {x : ZMod N} (hx : x ∈ B) {S : Finset (ZMod N)} (hSB : S ⊆ B) :
    (∑ z ∈ B, z) - 2 * x ≠ ∑ z ∈ S, z := by
  intro hsum
  have hcompl : 2 * x = ∑ z ∈ B \ S, z := by
    have h1 := Finset.sum_sdiff hSB (f := fun z : ZMod N => z)
    linear_combination -hsum - h1
  exact two_mul_ne_subset_sum hv hinj2 h0 hB hx Finset.sdiff_subset hcompl

private lemma two_mul_ne_ref_two_mul {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0) (hB4 : 4 ≤ #B)
    {x y : ZMod N} (hx : x ∈ B) (hy : y ∈ B) :
    2 * x ≠ (∑ z ∈ B, z) - 2 * y := by
  intro hsum
  let P : Multiset (ZMod N) := x ::ₘ x ::ₘ y ::ₘ y ::ₘ 0
  have hPB : ∀ z ∈ P, z ∈ B := by
    intro z hz
    simp only [P, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcnt : 2 ≤ P.count x := by
    simp only [P, Multiset.count_cons_self]
    omega
  have hPsum : P.sum = ∑ z ∈ B, z := by
    simp only [P, Multiset.sum_cons, Multiset.sum_zero, add_zero]
    linear_combination hsum
  exact multiset_sum_ne_sum_B hv h0 hB P hPB (by simp only [P, Multiset.card_cons, Multiset.card_zero]; omega) hcnt hPsum

private lemma fwd_disj_large_subset {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0)
    {a b : ZMod N} (ha : a ∈ B) (hb : b ∈ B) {S : Finset (ZMod N)} (hSB : S ⊆ B) (hS2 : 2 ≤ #S) :
    2 * a + b ≠ ∑ z ∈ S, z := by
  intro hsum
  let Q := insert (0 : ZMod N) S
  have h0S : (0 : ZMod N) ∉ S := fun h => (Finset.mem_erase.1 (hB ▸ hSB h)).1 rfl
  have hQcard : #Q = #S + 1 := Finset.card_insert_of_notMem h0S
  have hQA : Q ⊆ A := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hzS
    · exact h0
    · exact Finset.mem_of_mem_erase (hB ▸ hSB hzS)
  have hQsum : ∑ z ∈ Q, z = ∑ z ∈ S, z := by rw [Finset.sum_insert h0S, zero_add]
  let P : Multiset (ZMod N) := (a ::ₘ a ::ₘ b ::ₘ 0) + Multiset.replicate (#S - 2) 0
  have hPA : ∀ z ∈ P, z ∈ A := by
    intro z hz
    rcases Multiset.mem_add.1 hz with hz1 | hz2
    · simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz1
      rcases hz1 with rfl | rfl | rfl
      · exact Finset.mem_of_mem_erase (hB ▸ ha)
      · exact Finset.mem_of_mem_erase (hB ▸ ha)
      · exact Finset.mem_of_mem_erase (hB ▸ hb)
    · rw [Multiset.eq_of_mem_replicate hz2]; exact h0
  have hPcard : P.card = #Q := by
    simp only [P, Multiset.card_add, Multiset.card_cons, Multiset.card_zero, Multiset.card_replicate]
    omega
  have hPsum : P.sum = ∑ z ∈ Q, z := by
    simp only [P, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero, add_zero,
      Multiset.sum_replicate, smul_zero, hQsum]
    linear_combination hsum
  have heq := multiset_eq_of_valid hv P hPA Q hQA hPcard hPsum
  have hcnt : 2 ≤ P.count a := by
    simp only [P, Multiset.count_add, Multiset.count_cons_self]
    omega
  rw [heq] at hcnt
  have hle1 : Q.val.count a ≤ 1 := by
    by_cases haQ : a ∈ Q
    · rw [Multiset.count_eq_one_of_mem Q.nodup haQ]
    · rw [Multiset.count_eq_zero.2 haQ]; omega
  omega

private lemma fwd_disj_ref_two {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0) (hB5 : 5 ≤ #B)
    {a b z : ZMod N} (ha : a ∈ B) (hb : b ∈ B) (hz : z ∈ B) :
    2 * a + b ≠ (∑ w ∈ B, w) - 2 * z := by
  intro hsum
  let P : Multiset (ZMod N) := a ::ₘ a ::ₘ b ::ₘ z ::ₘ z ::ₘ 0
  have hPB : ∀ w ∈ P, w ∈ B := by
    intro w hw; simp only [P, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcnt : 2 ≤ P.count a := by simp only [P, Multiset.count_cons_self]; omega
  have hPsum : P.sum = ∑ w ∈ B, w := by
    simp only [P, Multiset.sum_cons, Multiset.sum_zero, add_zero]; linear_combination hsum
  exact multiset_sum_ne_sum_B hv h0 hB P hPB
    (by simp only [P, Multiset.card_cons, Multiset.card_zero]; omega) hcnt hPsum

private lemma fwd_disj_rev {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0) (hB6 : 6 ≤ #B)
    {a b c d : ZMod N} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) :
    2 * a + b ≠ (∑ w ∈ B, w) - (2 * c + d) := by
  intro hsum
  let P : Multiset (ZMod N) := a ::ₘ a ::ₘ b ::ₘ c ::ₘ c ::ₘ d ::ₘ 0
  have hPB : ∀ w ∈ P, w ∈ B := by
    intro w hw; simp only [P, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcnt : 2 ≤ P.count a := by simp only [P, Multiset.count_cons_self]; omega
  have hPsum : P.sum = ∑ w ∈ B, w := by
    simp only [P, Multiset.sum_cons, Multiset.sum_zero, add_zero]; linear_combination hsum
  exact multiset_sum_ne_sum_B hv h0 hB P hPB
    (by simp only [P, Multiset.card_cons, Multiset.card_zero]; omega) hcnt hPsum

private lemma fwd_ne_self_endpoints {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0)
    {a b : ZMod N} (ha : a ∈ B) (hb : b ∈ B) (_hab : a ≠ b) :
    2 * a + b ≠ a ∧ 2 * a + b ≠ b ∧ 2 * a + b ≠ 2 * a ∧ 2 * a + b ≠ 2 * b := by
  have haA : a ∈ A := Finset.mem_of_mem_erase (hB ▸ ha)
  have hbA : b ∈ A := Finset.mem_of_mem_erase (hB ▸ hb)
  have ha0 : a ≠ 0 := (Finset.mem_erase.1 (hB ▸ ha)).1
  have hb0 : b ≠ 0 := (Finset.mem_erase.1 (hB ▸ hb)).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hsum : a + b = 2 * (0 : ZMod N) := by linear_combination h
    exact ha0 (no_3ap hv hinj2 haA hbA h0 hsum).1
  · intro h
    have h2 : 2 * a = 2 * (0 : ZMod N) := by linear_combination h
    exact ha0 (hinj2 (Finset.mem_coe.2 haA) (Finset.mem_coe.2 h0) h2)
  · intro h
    exact hb0 (by linear_combination h)
  · intro h
    have hsum : 2 * a = b := by linear_combination h
    exact two_mul_ne_subset_sum hv hinj2 h0 hB ha (Finset.singleton_subset_iff.2 hb) (by simpa using hsum)

private lemma list_foldl_map {α β γ : Type*} (g : α → β) (f : γ → β → γ) :
    ∀ (L : List α) (init : γ), (L.map g).foldl f init = L.foldl (fun acc x => f acc (g x)) init
  | [], _ => rfl
  | _ :: xs, _init => list_foldl_map g f xs _

private lemma sB_base_packing {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N)
    {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0)
    (hB4 : 4 ≤ #B) (hB8 : #B ≤ 8)
    (L : List (ZMod N)) (hnodup : L.Nodup) (hLB : L.toFinset = B) :
    let rL := L.map (fun x => x.val % M)
    let acc0 := dpBitPacked M rL
    let sB_mod := (rL.foldl (· + ·) 0) % M
    let acc1 := rL.foldl (fun acc b =>
      let t1 := (2 * b) % M
      let t2 := (sB_mod + 2 * M - (2 * b) % M) % M
      addSlot (addSlot acc t1) t2) acc0
    let sB := ∑ z ∈ B, z
    let S_base := (B.powerset.image fun S => ∑ z ∈ S, z) ∪
      (B.image fun x => 2 * x) ∪ (B.image fun x => sB - 2 * x)
    sB_mod = sB.val % M ∧
      Packs M (fun c => #(S_base.filter fun z => z.val % M = c)) acc1 := by
  classical
  dsimp only
  have hBA : B ⊆ A := by rw [hB]; exact Finset.erase_subset 0 A
  have hlen : L.length = #B := by rw [← hLB, List.toFinset_card_of_nodup hnodup]
  have hsB_eq : L.sum = ∑ z ∈ B, z := by
    rw [← hLB, List.sum_toFinset _ hnodup]
    simp
  have hsB_mod : ((L.map fun x => x.val % M).foldl (· + ·) 0) % M = (∑ z ∈ B, z).val % M := by
    rw [← hsB_eq, zmod_list_sum_val_mod hN hM hd L]
  refine ⟨hsB_mod, ?_⟩
  let sB := ∑ z ∈ B, z
  let S_sub := B.powerset.image (fun S => ∑ z ∈ S, z)
  let S_2 := B.image (fun x => 2 * x)
  let S_r2 := B.image (fun x => sB - 2 * x)
  have hdj12 : Disjoint S_sub S_2 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.1 hy1 with ⟨S, hS, rfl⟩
    rcases Finset.mem_image.1 hy2 with ⟨x, hx, hEq⟩
    exact two_mul_ne_subset_sum hv hinj2 h0 hB hx (Finset.mem_powerset.1 hS) hEq
  have hdj13 : Disjoint S_sub S_r2 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy3
    rcases Finset.mem_image.1 hy1 with ⟨S, hS, rfl⟩
    rcases Finset.mem_image.1 hy3 with ⟨x, hx, hEq⟩
    exact ref_two_mul_ne_subset_sum hv hinj2 h0 hB hx (Finset.mem_powerset.1 hS) hEq
  have hdj23 : Disjoint S_2 S_r2 := by
    rw [Finset.disjoint_left]
    intro y hy2 hy3
    rcases Finset.mem_image.1 hy2 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 hy3 with ⟨w, hw, hEq⟩
    exact two_mul_ne_ref_two_mul hv h0 hB hB4 hx hw hEq.symm
  have hcount_base : ∀ c, #(((S_sub ∪ S_2 ∪ S_r2).filter fun z => z.val % M = c)) =
      #(B.powerset.filter fun S => (∑ z ∈ S, z).val % M = c) +
      #(B.filter fun x => (2 * x).val % M = c) +
      #(B.filter fun x => (sB - 2 * x).val % M = c) := by
    intro c
    have hdj_l : Disjoint ((S_sub.filter fun z => z.val % M = c) ∪ (S_2.filter fun z => z.val % M = c))
        (S_r2.filter fun z => z.val % M = c) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_filter_filter hdj13, Finset.disjoint_filter_filter hdj23⟩
    rw [Finset.filter_union, Finset.filter_union,
      Finset.card_union_of_disjoint hdj_l,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdj12)]
    have h1 : #(S_sub.filter fun z => z.val % M = c) =
        #(B.powerset.filter fun S => (∑ z ∈ S, z).val % M = c) := by
      rw [Finset.filter_image]
      exact Finset.card_image_of_injOn ((subset_sum_inj_B hv h0 hB).mono
        (Finset.coe_subset.2 (Finset.filter_subset _ _)))
    have h2 : #(S_2.filter fun z => z.val % M = c) =
        #(B.filter fun x => (2 * x).val % M = c) := by
      rw [Finset.filter_image]
      exact Finset.card_image_of_injOn (hinj2.mono (Finset.coe_subset.2
        ((Finset.filter_subset _ _).trans hBA)))
    have h3 : #(S_r2.filter fun z => z.val % M = c) =
        #(B.filter fun x => (sB - 2 * x).val % M = c) := by
      rw [Finset.filter_image]
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      have h2eq : 2 * x = 2 * y := by linear_combination -hxy
      exact hinj2 (Finset.mem_coe.2 (hBA (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1))
        (Finset.mem_coe.2 (hBA (Finset.mem_filter.1 (Finset.mem_coe.1 hy)).1)) h2eq
    rw [h1, h2, h3]
  have hp0 := dpBitPacked_packs hN hM hd L hnodup (by omega)
  rw [hLB] at hp0
  let f0 := fun c => #(B.powerset.filter fun S => (∑ z ∈ S, z).val % M = c)
  let g1 : ZMod N → ℕ := fun x => (2 * x).val % M
  let g2 : ZMod N → ℕ := fun x => (sB - 2 * x).val % M
  have hsmall : ∀ c < M, f0 c + #((∅ ∪ L.toFinset).filter fun x => g1 x = c) +
      #((∅ ∪ L.toFinset).filter fun x => g2 x = c) < 512 := by
    intro c _
    have h1 : f0 c ≤ 2 ^ #B := by
      calc f0 c ≤ #B.powerset := Finset.card_filter_le _ _
        _ = 2 ^ #B := Finset.card_powerset B
    have h2 : #((∅ ∪ L.toFinset).filter fun x => g1 x = c) ≤ #B := by
      rw [Finset.empty_union, hLB]; exact Finset.card_filter_le _ _
    have h3 : #((∅ ∪ L.toFinset).filter fun x => g2 x = c) ≤ #B := by
      rw [Finset.empty_union, hLB]; exact Finset.card_filter_le _ _
    have hpow : 2 ^ #B ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hB8
    omega
  have hp1 := foldl_addSlot2_packs hM g1 g2 (fun x => Nat.mod_lt _ hM) (fun x => Nat.mod_lt _ hM)
    L ∅ f0 (dpBitPacked M (L.map fun x => x.val % M)) hnodup (by simp) hsmall (by simpa using hp0)
  rw [Finset.empty_union, hLB] at hp1
  have hfold_eq : (L.map fun x => x.val % M).foldl (fun acc b =>
      let t1 := (2 * b) % M
      let t2 := (((L.map fun x => x.val % M).foldl (· + ·) 0) % M + 2 * M - (2 * b) % M) % M
      addSlot (addSlot acc t1) t2) (dpBitPacked M (L.map fun x => x.val % M)) =
      L.foldl (fun acc x => addSlot (addSlot acc (g1 x)) (g2 x))
        (dpBitPacked M (L.map fun x => x.val % M)) := by
    rw [list_foldl_map]
    have hfn : (fun (acc : ℕ) (x : ZMod N) =>
        addSlot (addSlot acc ((2 * (x.val % M)) % M))
          ((((L.map fun y => y.val % M).foldl (· + ·) 0) % M + 2 * M - (2 * (x.val % M)) % M) % M)) =
        (fun acc x => addSlot (addSlot acc (g1 x)) (g2 x)) := by
      funext acc x
      have hg1_eq : (2 * (x.val % M)) % M = g1 x := (zmod_two_mul_val_mod hN hM hd x).symm
      have hg2_eq : (((L.map fun y => y.val % M).foldl (· + ·) 0) % M + 2 * M - (2 * (x.val % M)) % M) % M = g2 x := by
        rw [hsB_mod, hg1_eq]
        dsimp only [g1, g2]
        rw [zmod_sub_val_mod hN hM hd sB (2 * x)]
        have hlt : (2 * x).val % M < M := Nat.mod_lt _ hM
        have heq : sB.val % M + 2 * M - (2 * x).val % M = (sB.val % M + M - (2 * x).val % M) + M := by omega
        rw [heq, Nat.add_mod_right]
      rw [hg2_eq, hg1_eq]
    rw [hfn]
  rw [hfold_eq]
  have hfun : (fun c => #((S_sub ∪ S_2 ∪ S_r2).filter fun z => z.val % M = c)) =
      (fun c => f0 c + #(B.filter fun x => g1 x = c) + #(B.filter fun x => g2 x = c)) := by
    funext c; exact hcount_base c
  rw [hfun]
  exact hp1

private lemma checkAnchor272_sound {N M cap : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N)
    (hcap : N / M ≤ cap) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0)
    (hB4 : 4 ≤ #B) (hB8 : #B ≤ 8)
    (L : List (ZMod N)) (hnodup : L.Nodup) (hLB : L.toFinset = B)
    (hchk : checkAnchor272 M cap (L.map fun x => x.val % M) = true) : False := by
  let _ : NeZero N := ⟨by omega⟩
  have hp := (sB_base_packing hN hM hd hv hinj2 h0 hB hB4 hB8 L hnodup hLB).2
  unfold checkAnchor272 at hchk
  obtain ⟨c, hcM, hgt⟩ := anyGtAux_sound cap M _ hchk
  have hslot := getSlot_of_packs hp hcM
  dsimp only [getSlot] at hslot
  rw [hslot] at hgt
  have hle_coset : #(((B.powerset.image fun S => ∑ z ∈ S, z) ∪ (B.image fun x => 2 * x) ∪
      (B.image fun x => (∑ z ∈ B, z) - 2 * x)).filter fun z => z.val % M = c) ≤
      #(Finset.univ.filter fun z : ZMod N => z.val % M = c) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  rw [zmod_coset_card hM hd hcM] at hle_coset
  omega

private lemma loopJAux_spec {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N)
    (L : List (ZMod N)) (sB : ZMod N) {i : ℕ} (_hi : i < L.length)
    {c : ℕ} (hc : c < M) :
    let xi := L.getD i 0
    let x := xi.val % M
    let twoX := (2 * x) % M
    let cr := (sB.val % M + M - c) % M
    let rL := L.map (fun z => z.val % M)
    ∀ (k : ℕ), k ≤ L.length → ∀ (a1 a2 a3 a4 : ℕ),
      loopJAux M i x twoX c cr rL k a1 a2 a3 a4 =
        (a1 + #(((Finset.range k).filter (· ≠ i)).filter fun j => (2 * xi + L.getD j 0).val % M = c),
         a2 + #(((Finset.range k).filter (· ≠ i)).filter fun j => (2 * L.getD j 0 + xi).val % M = c),
         a3 + #(((Finset.range k).filter (· ≠ i)).filter fun j => (sB - (2 * xi + L.getD j 0)).val % M = c),
         a4 + #(((Finset.range k).filter (· ≠ i)).filter fun j => (sB - (2 * L.getD j 0 + xi)).val % M = c)) := by
  intro xi x twoX cr rL k
  induction k with
  | zero => intro _ a1 a2 a3 a4; simp [loopJAux]
  | succ k' ih =>
    intro hk a1 a2 a3 a4
    unfold loopJAux
    have hsplit : (Finset.range (k' + 1)).filter (· ≠ i) =
        if k' = i then (Finset.range k').filter (· ≠ i)
        else insert k' ((Finset.range k').filter (· ≠ i)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs with hki
      · simp only [Finset.mem_filter, Finset.mem_range]; omega
      · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]; omega
    by_cases hki : k' = i
    · rw [hsplit, if_pos hki]
      subst hki
      simp only [beq_self_eq_true, ite_true]
      exact ih (by omega) a1 a2 a3 a4
    · have hne : (k' == i) = false := by rw [beq_eq_false_iff_ne]; exact hki
      rw [hne]; simp only [Bool.false_eq_true, ite_false]
      rw [hsplit, if_neg hki]
      have hk'_not : k' ∉ (Finset.range k').filter (· ≠ i) := by simp
      have hget : rL.getD k' 0 = (L.getD k' 0).val % M := by
        simp only [rL, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : k' < L.length), Option.map_some, Option.getD_some]
      have hv1 : (twoX + rL.getD k' 0) % M = (2 * xi + L.getD k' 0).val % M := by
        rw [hget, zmod_add_val_mod hN hM hd, zmod_two_mul_val_mod hN hM hd]
      have hv2 : (2 * rL.getD k' 0 + x) % M = (2 * L.getD k' 0 + xi).val % M := by
        rw [hget, zmod_add_val_mod hN hM hd, zmod_two_mul_val_mod hN hM hd]
        dsimp only [x]
        rw [Nat.mod_add_mod]
      have hcr_iff : ∀ z : ZMod N, z.val % M = cr ↔ (sB - z).val % M = c := by
        intro z
        let _ : NeZero M := ⟨by omega⟩
        rw [zmod_sub_val_mod hN hM hd sB z]
        dsimp only [cr]
        have hltz : z.val % M < M := Nat.mod_lt _ hM
        have hlts : sB.val % M < M := Nat.mod_lt _ hM
        constructor
        · intro hz
          rw [hz]
          have hcast : ((sB.val % M + M - (sB.val % M + M - c) % M : ℕ) : ZMod M) = (c : ZMod M) := by
            have hle1 : (sB.val % M + M - c) % M ≤ sB.val % M + M := by
              have := Nat.mod_lt (sB.val % M + M - c) hM; omega
            rw [Nat.cast_sub hle1, ZMod.natCast_mod, Nat.cast_sub (by omega : c ≤ sB.val % M + M)]
            ring
          have hmod := (ZMod.natCast_eq_natCast_iff' _ _ M).1 hcast
          rwa [Nat.mod_eq_of_lt hc] at hmod
        · intro hsz
          have hcast : ((z.val % M : ℕ) : ZMod M) = ((sB.val % M + M - c : ℕ) : ZMod M) := by
            have h1 : ((sB.val % M + M - z.val % M : ℕ) : ZMod M) = (c : ZMod M) := by
              rw [ZMod.natCast_eq_natCast_iff', hsz, Nat.mod_eq_of_lt hc]
            rw [Nat.cast_sub (by omega : z.val % M ≤ sB.val % M + M)] at h1
            rw [Nat.cast_sub (by omega : c ≤ sB.val % M + M)]
            linear_combination -h1
          have hmod := (ZMod.natCast_eq_natCast_iff' _ _ M).1 hcast
          rwa [Nat.mod_eq_of_lt hltz] at hmod
      have hfilt_step : ∀ (P : ℕ → Prop) [DecidablePred P],
          #((insert k' ((Finset.range k').filter (· ≠ i))).filter P) =
            #(((Finset.range k').filter (· ≠ i)).filter P) + if P k' then 1 else 0 := by
        intro P _
        rw [Finset.filter_insert]
        split_ifs with hP
        · rw [Finset.card_insert_of_notMem (by simp [hk'_not])]
        · rw [add_zero]
      rw [ih (by omega)]
      simp only [hv1, hv2, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hfilt_step]; simp only [beq_iff_eq]; split_ifs <;> omega
      · rw [hfilt_step]; simp only [beq_iff_eq]; split_ifs <;> omega
      · rw [hfilt_step]; simp only [beq_iff_eq, hcr_iff]; split_ifs <;> omega
      · rw [hfilt_step]; simp only [beq_iff_eq, hcr_iff]; split_ifs <;> omega

private lemma checkAnchorD1Only_sound {N M cap : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N)
    (hcap : N / M ≤ cap) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (h0 : (0 : ZMod N) ∈ A) {B : Finset (ZMod N)} (hB : B = A.erase 0)
    (hB6 : 6 ≤ #B) (hB8 : #B ≤ 8)
    (L : List (ZMod N)) (hnodup : L.Nodup) (hLB : L.toFinset = B)
    (hchk : checkAnchorD1Only M cap (L.map fun x => x.val % M) = true) : False := by
  classical
  let _ : NeZero N := ⟨by omega⟩
  have hBA : B ⊆ A := by rw [hB]; exact Finset.erase_subset 0 A
  let rL := L.map (fun x => x.val % M)
  let sB := ∑ z ∈ B, z
  let S_sub := B.powerset.image (fun S => ∑ z ∈ S, z)
  let S_2 := B.image (fun x => 2 * x)
  let S_r2 := B.image (fun x => sB - 2 * x)
  let S_base := S_sub ∪ S_2 ∪ S_r2
  let sB_val := (rL.foldl (· + ·) 0) % M
  let acc1_val := rL.foldl (fun acc b =>
    addSlot (addSlot acc ((2 * b) % M)) ((sB_val + 2 * M - (2 * b) % M) % M)) (dpBitPacked M rL)
  let cB_val := rL.foldl (fun acc b => addSlot acc b) 0
  let c2_val := rL.foldl (fun acc b => addSlot acc ((2 * b) % M)) 0
  let crB_val := rL.foldl (fun acc b => addSlot acc ((sB_val + M - b) % M)) 0
  let cr2_val := rL.foldl (fun acc b => addSlot acc ((sB_val + 2 * M - (2 * b) % M) % M)) 0
  have hbase := sB_base_packing hN hM hd hv hinj2 h0 hB (by omega) hB8 L hnodup hLB
  have hsB_mod : sB_val = sB.val % M := hbase.1
  have hp_acc1 : Packs M (fun c => #(S_base.filter fun z => z.val % M = c)) acc1_val := hbase.2
  have hp_cB : Packs M (fun c => #(B.filter fun x => x.val % M = c)) cB_val := by
    dsimp only [cB_val, rL]; rw [list_foldl_map]
    have h := foldl_addSlot_packs hM (fun x : ZMod N => x.val % M) (fun x => Nat.mod_lt _ hM)
      L ∅ (fun _ => 0) 0 hnodup (by simp)
      (fun c _ => by
        rw [Finset.empty_union, hLB]
        have := Finset.card_filter_le B (fun x => x.val % M = c); omega)
      (by simpa using packs_zero M)
    simpa [hLB] using h
  have hp_c2 : Packs M (fun c => #(B.filter fun x => (2 * x).val % M = c)) c2_val := by
    dsimp only [c2_val, rL]; rw [list_foldl_map]
    have hfn : (fun (acc : ℕ) (x : ZMod N) => addSlot acc ((2 * (x.val % M)) % M)) =
        (fun acc x => addSlot acc ((2 * x).val % M)) := by
      funext acc x; rw [zmod_two_mul_val_mod hN hM hd]
    rw [hfn]
    have h := foldl_addSlot_packs hM (fun x : ZMod N => (2 * x).val % M) (fun x => Nat.mod_lt _ hM)
      L ∅ (fun _ => 0) 0 hnodup (by simp)
      (fun c _ => by
        rw [Finset.empty_union, hLB]
        have := Finset.card_filter_le B (fun x => (2 * x).val % M = c); omega)
      (by simpa using packs_zero M)
    simpa [hLB] using h
  have hp_crB : Packs M (fun c => #(B.filter fun x => (sB - x).val % M = c)) crB_val := by
    dsimp only [crB_val, rL]; rw [list_foldl_map]
    have hfn : (fun (acc : ℕ) (x : ZMod N) =>
        addSlot acc ((sB_val + M - x.val % M) % M)) =
        (fun acc x => addSlot acc ((sB - x).val % M)) := by
      funext acc x; rw [hsB_mod, zmod_sub_val_mod hN hM hd]
    rw [hfn]
    have h := foldl_addSlot_packs hM (fun x : ZMod N => (sB - x).val % M) (fun x => Nat.mod_lt _ hM)
      L ∅ (fun _ => 0) 0 hnodup (by simp)
      (fun c _ => by
        rw [Finset.empty_union, hLB]
        have := Finset.card_filter_le B (fun x => (sB - x).val % M = c); omega)
      (by simpa using packs_zero M)
    simpa [hLB] using h
  have hp_cr2 : Packs M (fun c => #(B.filter fun x => (sB - 2 * x).val % M = c)) cr2_val := by
    dsimp only [cr2_val, rL]; rw [list_foldl_map]
    have hfn : (fun (acc : ℕ) (x : ZMod N) =>
        addSlot acc ((sB_val + 2 * M - (2 * (x.val % M)) % M) % M)) =
        (fun acc x => addSlot acc ((sB - 2 * x).val % M)) := by
      funext acc x
      rw [hsB_mod, ← zmod_two_mul_val_mod hN hM hd, zmod_sub_val_mod hN hM hd]
      have hlt : (2 * x).val % M < M := Nat.mod_lt _ hM
      have heq : sB.val % M + 2 * M - (2 * x).val % M = (sB.val % M + M - (2 * x).val % M) + M := by omega
      rw [heq, Nat.add_mod_right]
    rw [hfn]
    have h := foldl_addSlot_packs hM (fun x : ZMod N => (sB - 2 * x).val % M) (fun x => Nat.mod_lt _ hM)
      L ∅ (fun _ => 0) 0 hnodup (by simp)
      (fun c _ => by
        rw [Finset.empty_union, hLB]
        have := Finset.card_filter_le B (fun x => (sB - 2 * x).val % M = c); omega)
      (by simpa using packs_zero M)
    simpa [hLB] using h
  have hchk' : loopCosetAux M cap sB_val acc1_val cB_val c2_val crB_val cr2_val L.length rL M = true := by
    simpa only [checkAnchorD1Only, List.length_map] using hchk
  have hcoset : ∀ k ≤ M,
      loopCosetAux M cap sB_val acc1_val cB_val c2_val crB_val cr2_val L.length rL k = true →
      ∃ c < M, loopIAux M cap (sB.val % M) c ((sB.val % M + M - c) % M)
        (#(S_base.filter fun z => z.val % M = c))
        ((if c == 0 then 1 else 0) + #(B.filter fun x => x.val % M = c) +
          #(B.filter fun x => (2 * x).val % M = c))
        ((if c == sB.val % M then 1 else 0) + #(B.filter fun x => (sB - x).val % M = c) +
          #(B.filter fun x => (sB - 2 * x).val % M = c))
        L.length rL L.length 0 0 = true := by
    intro k
    induction k with
    | zero => intro _ h; simp [loopCosetAux] at h
    | succ k' ih =>
      intro hk h
      unfold loopCosetAux at h
      have hkM : k' < M := by omega
      by_cases hskip : getSlot acc1_val k' + 2 * L.length ≤ cap
      · rw [if_pos hskip] at h; exact ih (by omega) h
      · rw [if_neg hskip] at h
        by_cases hloop : loopIAux M cap sB_val k' ((sB_val + M - k') % M) (getSlot acc1_val k')
            ((if k' == 0 then 1 else 0) + getSlot cB_val k' + getSlot c2_val k')
            ((if k' == sB_val then 1 else 0) + getSlot crB_val k' + getSlot cr2_val k')
            L.length rL L.length 0 0 = true
        · refine ⟨k', hkM, ?_⟩
          rw [getSlot_of_packs hp_acc1 hkM, getSlot_of_packs hp_cB hkM,
            getSlot_of_packs hp_c2 hkM, getSlot_of_packs hp_crB hkM,
            getSlot_of_packs hp_cr2 hkM, hsB_mod] at hloop
          exact hloop
        · rw [if_neg hloop] at h; exact ih (by omega) h
  obtain ⟨c, hcM, hloopI⟩ := hcoset M (le_refl M) hchk'
  let FwdAll := ((B.offDiag.image fun p => 2 * p.1 + p.2).filter fun z => z.val % M = c) \ S_base
  let RevAll := ((B.offDiag.image fun p => sB - (2 * p.1 + p.2)).filter fun z => z.val % M = c) \ S_base
  have hdj_FR : Disjoint FwdAll RevAll := by
    rw [Finset.disjoint_left]
    intro z hzF hzR
    have h1 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hzF).1).1
    have h2 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hzR).1).1
    rcases Finset.mem_image.1 h1 with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨⟨u, v⟩, huv, hEq⟩
    exact fwd_disj_rev hv h0 hB hB6
      (Finset.mem_offDiag.1 hab).1 (Finset.mem_offDiag.1 hab).2.1
      (Finset.mem_offDiag.1 huv).1 (Finset.mem_offDiag.1 huv).2.1 hEq.symm
  have htotal_le : #(S_base.filter fun z => z.val % M = c) + #FwdAll + #RevAll ≤ cap := by
    have hsub1 : S_base.filter (fun z => z.val % M = c) ⊆ Finset.univ.filter (fun z => z.val % M = c) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    have hsub2 : FwdAll ⊆ Finset.univ.filter (fun z => z.val % M = c) := fun z hz =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_sdiff.1 hz).1).2⟩
    have hsub3 : RevAll ⊆ Finset.univ.filter (fun z => z.val % M = c) := fun z hz =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_sdiff.1 hz).1).2⟩
    have hdj_SF : Disjoint (S_base.filter fun z => z.val % M = c) FwdAll := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact (Finset.mem_sdiff.1 hz2).2 (Finset.mem_filter.1 hz1).1
    have hdj_SR : Disjoint (S_base.filter fun z => z.val % M = c) RevAll := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      exact (Finset.mem_sdiff.1 hz2).2 (Finset.mem_filter.1 hz1).1
    have hcard_u : #((S_base.filter fun z => z.val % M = c) ∪ FwdAll ∪ RevAll) =
        #(S_base.filter fun z => z.val % M = c) + #FwdAll + #RevAll := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdj_SR, hdj_FR⟩),
        Finset.card_union_of_disjoint hdj_SF]
    have hle := Finset.card_le_card (Finset.union_subset (Finset.union_subset hsub1 hsub2) hsub3)
    rw [hcard_u, zmod_coset_card hM hd hcM] at hle
    omega
  have hloopI_sound : ∀ k ≤ L.length, ∀ bf br, bf ≤ #FwdAll → br ≤ #RevAll →
      loopIAux M cap (sB.val % M) c ((sB.val % M + M - c) % M)
        (#(S_base.filter fun z => z.val % M = c))
        ((if c == 0 then 1 else 0) + #(B.filter fun x => x.val % M = c) +
          #(B.filter fun x => (2 * x).val % M = c))
        ((if c == sB.val % M then 1 else 0) + #(B.filter fun x => (sB - x).val % M = c) +
          #(B.filter fun x => (sB - 2 * x).val % M = c))
        L.length rL k bf br = true →
      #(S_base.filter fun z => z.val % M = c) + #FwdAll + #RevAll > cap := by
    intro k
    induction k with
    | zero =>
      intro _ bf br hbf hbr h
      unfold loopIAux at h
      rw [decide_eq_true_eq] at h
      omega
    | succ i' ih =>
      intro hi' bf br hbf hbr h
      unfold loopIAux at h
      have hiL : i' < L.length := by omega
      let xi := L.getD i' 0
      have hxi_mem_L : xi ∈ L := by
        dsimp only [xi]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
        exact List.getElem_mem hiL
      have hxiB : xi ∈ B := by rw [← hLB]; exact List.mem_toFinset.2 hxi_mem_L
      have hr_get : rL.getD i' 0 = xi.val % M := by
        dsimp only [rL, xi]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hiL, Option.map_some, Option.getD_some]
      rw [hr_get] at h
      have hJ := loopJAux_spec hN hM hd L sB hiL hcM L.length (le_refl _) 0 0 0 0
      change loopJAux M i' (xi.val % M) (2 * (xi.val % M) % M) c ((sB.val % M + M - c) % M) rL L.length 0 0 0 0 = _ at hJ
      dsimp only at h
      rw [hJ] at h
      simp only [zero_add] at h
      have hbij_idx : ∀ (P : ZMod N → Prop) [DecidablePred P],
          #(((Finset.range L.length).filter (· ≠ i')).filter fun j => P (L.getD j 0)) =
            #((B.erase xi).filter P) := by
        intro P _
        refine Finset.card_bij (fun j _ => L.getD j 0) ?_ ?_ ?_
        · intro j hj
          rcases Finset.mem_filter.1 hj with ⟨hj1, hP⟩
          rcases Finset.mem_filter.1 hj1 with ⟨hjL, hne⟩
          have hjlt : j < L.length := Finset.mem_range.1 hjL
          have hgetj : L.getD j 0 = L[j] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          have hgeti : xi = L[i'] := by
            simp only [xi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some]
          rw [Finset.mem_filter, Finset.mem_erase]
          refine ⟨⟨?_, by rw [← hLB, hgetj]; exact List.mem_toFinset.2 (List.getElem_mem hjlt)⟩, hP⟩
          rw [hgetj, hgeti]
          exact fun heq => hne ((List.Nodup.getElem_inj_iff hnodup).1 heq)
        · intro j1 hj1 j2 hj2 heq
          have hj1lt : j1 < L.length := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hj1).1).1
          have hj2lt : j2 < L.length := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hj2).1).1
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1lt,
            List.getElem?_eq_getElem hj2lt, Option.getD_some] at heq
          exact (List.Nodup.getElem_inj_iff hnodup).1 heq
        · intro y hy
          rcases Finset.mem_filter.1 hy with ⟨hyE, hPy⟩
          rcases Finset.mem_erase.1 hyE with ⟨hyne, hyB⟩
          have hyL : y ∈ L := List.mem_toFinset.1 (hLB.symm ▸ hyB)
          obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hyL
          have hgetj : L.getD j 0 = L[j] := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt, Option.getD_some]
          refine ⟨j, ?_, hgetj⟩
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
          refine ⟨⟨hjlt, fun hji => hyne (by
            simp only [xi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL, Option.getD_some, hji])⟩,
            by rwa [hgetj]⟩
      let BadF := (({(0 : ZMod N)} ∪ (B.erase xi) ∪ (B.erase xi).image (fun z => 2 * z))).filter
        (fun z => z.val % M = c)
      let BadR := (({sB} ∪ (B.erase xi).image (fun z => sB - z) ∪
        (B.erase xi).image (fun z => sB - 2 * z))).filter (fun z => z.val % M = c)
      let badf_val := ((if c == 0 then 1 else 0) + #(B.filter fun x => x.val % M = c) +
          #(B.filter fun x => (2 * x).val % M = c)) -
          (if xi.val % M == c then 1 else 0) - (if (2 * (xi.val % M)) % M == c then 1 else 0)
      let badr_val := ((if c == sB.val % M then 1 else 0) + #(B.filter fun x => (sB - x).val % M = c) +
          #(B.filter fun x => (sB - 2 * x).val % M = c)) -
          (if (sB.val % M + M - xi.val % M) % M == c then 1 else 0) -
          (if (sB.val % M + M - (2 * (xi.val % M)) % M) % M == c then 1 else 0)
      have hcard_erase_filt : ∀ (f : ZMod N → ℕ),
          #((B.erase xi).filter fun z => f z = c) =
            #(B.filter fun z => f z = c) - (if f xi = c then 1 else 0) := by
        intro f
        have h1 : B = insert xi (B.erase xi) := (Finset.insert_erase hxiB).symm
        nth_rw 2 [h1]
        rw [Finset.filter_insert]
        by_cases hfx : f xi = c
        · rw [if_pos hfx, if_pos hfx, Finset.card_insert_of_notMem (by simp)]; omega
        · rw [if_neg hfx, if_neg hfx]; omega
      have hBadF_le : #BadF ≤ badf_val := by
        have h0_c : #(Finset.filter (fun z : ZMod N => z.val % M = c) {0}) ≤ if c == 0 then 1 else 0 := by
          by_cases hc0 : c = 0
          · subst hc0
            simp only [Finset.filter_singleton, ZMod.val_zero, Nat.zero_mod, ite_true,
              Finset.card_singleton, beq_self_eq_true, le_refl]
          · simp only [Finset.filter_singleton, ZMod.val_zero, Nat.zero_mod,
              if_neg (Ne.symm hc0), Finset.card_empty, Nat.zero_le]
        have h1_c : #((B.erase xi).filter fun z => z.val % M = c) =
            #(B.filter fun z => z.val % M = c) - (if xi.val % M = c then 1 else 0) :=
          hcard_erase_filt (fun z => z.val % M)
        have h2_c : #(((B.erase xi).image fun z => 2 * z).filter fun z => z.val % M = c) ≤
            #(B.filter fun z => (2 * z).val % M = c) - (if (2 * xi).val % M = c then 1 else 0) := by
          rw [Finset.filter_image, ← hcard_erase_filt (fun z => (2 * z).val % M)]
          exact Finset.card_image_le
        have hu : #BadF ≤ #(Finset.filter (fun z : ZMod N => z.val % M = c) {0}) +
            #((B.erase xi).filter fun z => z.val % M = c) +
            #(((B.erase xi).image fun z => 2 * z).filter fun z => z.val % M = c) := by
          dsimp only [BadF]
          rw [Finset.filter_union, Finset.filter_union]
          exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have h2xi : (2 * (xi.val % M)) % M = (2 * xi).val % M := (zmod_two_mul_val_mod hN hM hd xi).symm
        dsimp only [badf_val]
        rw [h2xi]
        simp only [beq_iff_eq] at h0_c ⊢
        have hle1 : (if xi.val % M = c then 1 else 0) ≤ #(B.filter fun z => z.val % M = c) := by
          split_ifs with hx
          · exact Finset.card_pos.2 ⟨xi, Finset.mem_filter.2 ⟨hxiB, hx⟩⟩
          · omega
        have hle2 : (if (2 * xi).val % M = c then 1 else 0) ≤ #(B.filter fun z => (2 * z).val % M = c) := by
          split_ifs with hx
          · exact Finset.card_pos.2 ⟨xi, Finset.mem_filter.2 ⟨hxiB, hx⟩⟩
          · omega
        omega
      have hBadR_le : #BadR ≤ badr_val := by
        have h0_c : #(Finset.filter (fun z : ZMod N => z.val % M = c) {sB}) ≤ if c == sB.val % M then 1 else 0 := by
          by_cases hcs : c = sB.val % M
          · subst hcs
            simp only [Finset.filter_singleton, ite_true, Finset.card_singleton, beq_self_eq_true, le_refl]
          · simp only [Finset.filter_singleton, if_neg (Ne.symm hcs), Finset.card_empty, Nat.zero_le]
        have h1_c : #(((B.erase xi).image fun z => sB - z).filter fun z => z.val % M = c) ≤
            #(B.filter fun z => (sB - z).val % M = c) - (if (sB - xi).val % M = c then 1 else 0) := by
          rw [Finset.filter_image, ← hcard_erase_filt (fun z => (sB - z).val % M)]
          exact Finset.card_image_le
        have h2_c : #(((B.erase xi).image fun z => sB - 2 * z).filter fun z => z.val % M = c) ≤
            #(B.filter fun z => (sB - 2 * z).val % M = c) - (if (sB - 2 * xi).val % M = c then 1 else 0) := by
          rw [Finset.filter_image, ← hcard_erase_filt (fun z => (sB - 2 * z).val % M)]
          exact Finset.card_image_le
        have hu : #BadR ≤ #(Finset.filter (fun z : ZMod N => z.val % M = c) {sB}) +
            #(((B.erase xi).image fun z => sB - z).filter fun z => z.val % M = c) +
            #(((B.erase xi).image fun z => sB - 2 * z).filter fun z => z.val % M = c) := by
          dsimp only [BadR]
          rw [Finset.filter_union, Finset.filter_union]
          exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        have hrx : (sB.val % M + M - xi.val % M) % M = (sB - xi).val % M := (zmod_sub_val_mod hN hM hd sB xi).symm
        have hr2x : (sB.val % M + M - (2 * (xi.val % M)) % M) % M = (sB - 2 * xi).val % M := by
          rw [← zmod_two_mul_val_mod hN hM hd xi, zmod_sub_val_mod hN hM hd sB (2 * xi)]
        dsimp only [badr_val]
        rw [hrx, hr2x]
        simp only [beq_iff_eq] at h0_c ⊢
        have hle1 : (if (sB - xi).val % M = c then 1 else 0) ≤ #(B.filter fun z => (sB - z).val % M = c) := by
          split_ifs with hx
          · exact Finset.card_pos.2 ⟨xi, Finset.mem_filter.2 ⟨hxiB, hx⟩⟩
          · omega
        have hle2 : (if (sB - 2 * xi).val % M = c then 1 else 0) ≤ #(B.filter fun z => (sB - 2 * z).val % M = c) := by
          split_ifs with hx
          · exact Finset.card_pos.2 ⟨xi, Finset.mem_filter.2 ⟨hxiB, hx⟩⟩
          · omega
        omega
      have hfwd_in_bad : ∀ a b : ZMod N, a ∈ B → b ∈ B → a ≠ b → (a = xi ∨ b = xi) →
          2 * a + b ∈ S_base → (2 * a + b).val % M = c → 2 * a + b ∈ BadF := by
        intro a b ha hb hab hxi_eq hmem hmod
        have hne := fwd_ne_self_endpoints hv hinj2 h0 hB ha hb hab
        rw [Finset.mem_filter]
        refine ⟨?_, hmod⟩
        rcases Finset.mem_union.1 hmem with h12 | h3
        · rcases Finset.mem_union.1 h12 with h1 | h2
          · rcases Finset.mem_image.1 h1 with ⟨S, hSp, hSsum⟩
            have hSB : S ⊆ B := Finset.mem_powerset.1 hSp
            by_cases hS2 : 2 ≤ #S
            · exact (fwd_disj_large_subset hv h0 hB ha hb hSB hS2 hSsum.symm).elim
            · by_cases hS0 : #S = 0
              · rw [Finset.card_eq_zero.1 hS0, Finset.sum_empty] at hSsum
                rw [← hSsum]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self 0))
              · rcases Finset.card_eq_one.1 (by omega : #S = 1) with ⟨z, rfl⟩
                rw [Finset.sum_singleton] at hSsum
                have hzB : z ∈ B := hSB (Finset.mem_singleton_self z)
                have hzne : z ≠ xi := by
                  intro hzx; subst hzx
                  rcases hxi_eq with rfl | rfl
                  · exact hne.1 hSsum.symm
                  · exact hne.2.1 hSsum.symm
                rw [← hSsum]
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hzne, hzB⟩))
          · rcases Finset.mem_image.1 h2 with ⟨z, hzB, hzsum⟩
            have hzne : z ≠ xi := by
              intro hzx; subst hzx
              rcases hxi_eq with rfl | rfl
              · exact hne.2.2.1 hzsum.symm
              · exact hne.2.2.2 hzsum.symm
            rw [← hzsum]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hzne, hzB⟩))
        · rcases Finset.mem_image.1 h3 with ⟨z, hzB, hzsum⟩
          exact (fwd_disj_ref_two hv h0 hB (by omega) ha hb hzB hzsum.symm).elim
      have hrev_in_bad : ∀ a b : ZMod N, a ∈ B → b ∈ B → a ≠ b → (a = xi ∨ b = xi) →
          sB - (2 * a + b) ∈ S_base → (sB - (2 * a + b)).val % M = c → sB - (2 * a + b) ∈ BadR := by
        intro a b ha hb hab hxi_eq hmem hmod
        have hne := fwd_ne_self_endpoints hv hinj2 h0 hB ha hb hab
        rw [Finset.mem_filter]
        refine ⟨?_, hmod⟩
        rcases Finset.mem_union.1 hmem with h12 | h3
        · rcases Finset.mem_union.1 h12 with h1 | h2
          · rcases Finset.mem_image.1 h1 with ⟨S, hSp, hSsum⟩
            have hSB : S ⊆ B := Finset.mem_powerset.1 hSp
            have hcompl : 2 * a + b = ∑ z ∈ B \ S, z := by
              have hsumB := Finset.sum_sdiff hSB (f := fun z : ZMod N => z)
              linear_combination hSsum - hsumB
            by_cases hC2 : 2 ≤ #(B \ S)
            · exact (fwd_disj_large_subset hv h0 hB ha hb Finset.sdiff_subset hC2 hcompl).elim
            · by_cases hC0 : #(B \ S) = 0
              · rw [Finset.card_eq_zero.1 hC0, Finset.sum_empty] at hcompl
                have hEq : sB - (2 * a + b) = sB := by linear_combination -hcompl
                rw [hEq]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self sB))
              · rcases Finset.card_eq_one.1 (by omega : #(B \ S) = 1) with ⟨z, hzEq⟩
                rw [hzEq, Finset.sum_singleton] at hcompl
                have hzB : z ∈ B := Finset.sdiff_subset (hzEq ▸ Finset.mem_singleton_self z)
                have hzne : z ≠ xi := by
                  intro hzx; subst hzx
                  rcases hxi_eq with rfl | rfl
                  · exact hne.1 hcompl
                  · exact hne.2.1 hcompl
                have hEq : sB - (2 * a + b) = sB - z := by rw [hcompl]
                rw [hEq]
                exact Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hzne, hzB⟩)))
          · rcases Finset.mem_image.1 h2 with ⟨z, hzB, hzsum⟩
            exact (fwd_disj_ref_two hv h0 hB (by omega) ha hb hzB (by linear_combination hzsum)).elim
        · rcases Finset.mem_image.1 h3 with ⟨z, hzB, hzsum⟩
          have h2ab : 2 * a + b = 2 * z := by linear_combination hzsum
          have hzne : z ≠ xi := by
            intro hzx; subst hzx
            rcases hxi_eq with rfl | rfl
            · exact hne.2.2.1 h2ab
            · exact hne.2.2.2 h2ab
          rw [← hzsum]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hzne, hzB⟩))
      have hg1_le : #((B.erase xi).filter fun y => (2 * xi + y).val % M = c) - badf_val ≤ #FwdAll := by
        let F1 := ((B.erase xi).filter fun y => (2 * xi + y).val % M = c).image (fun y => 2 * xi + y)
        have hF1_card : #F1 = #((B.erase xi).filter fun y => (2 * xi + y).val % M = c) :=
          Finset.card_image_of_injective _ (fun y1 y2 hEq => add_left_cancel hEq)
        have hsub : F1 ⊆ FwdAll ∪ BadF := by
          intro z hz
          rcases Finset.mem_image.1 hz with ⟨y, hy, rfl⟩
          rcases Finset.mem_filter.1 hy with ⟨hyE, hmod⟩
          rcases Finset.mem_erase.1 hyE with ⟨hyne, hyB⟩
          by_cases hS : 2 * xi + y ∈ S_base
          · exact Finset.mem_union_right _ (hfwd_in_bad xi y hxiB hyB hyne.symm (Or.inl rfl) hS hmod)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2
              ⟨Finset.mem_image.2 ⟨(xi, y), Finset.mem_offDiag.2 ⟨hxiB, hyB, hyne.symm⟩, rfl⟩, hmod⟩, hS⟩)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        omega
      have hg1p_le : #((B.erase xi).filter fun y => (2 * y + xi).val % M = c) - badf_val ≤ #FwdAll := by
        let F1p := ((B.erase xi).filter fun y => (2 * y + xi).val % M = c).image (fun y => 2 * y + xi)
        have hF1p_card : #F1p = #((B.erase xi).filter fun y => (2 * y + xi).val % M = c) := by
          refine Finset.card_image_of_injOn fun y1 hy1 y2 hy2 hEq => ?_
          have h2 : 2 * y1 = 2 * y2 := add_right_cancel hEq
          exact hinj2 (Finset.mem_coe.2 (hBA (Finset.mem_of_mem_erase (Finset.mem_filter.1 (Finset.mem_coe.1 hy1)).1)))
            (Finset.mem_coe.2 (hBA (Finset.mem_of_mem_erase (Finset.mem_filter.1 (Finset.mem_coe.1 hy2)).1))) h2
        have hsub : F1p ⊆ FwdAll ∪ BadF := by
          intro z hz
          rcases Finset.mem_image.1 hz with ⟨y, hy, rfl⟩
          rcases Finset.mem_filter.1 hy with ⟨hyE, hmod⟩
          rcases Finset.mem_erase.1 hyE with ⟨hyne, hyB⟩
          by_cases hS : 2 * y + xi ∈ S_base
          · exact Finset.mem_union_right _ (hfwd_in_bad y xi hyB hxiB hyne (Or.inr rfl) hS hmod)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2
              ⟨Finset.mem_image.2 ⟨(y, xi), Finset.mem_offDiag.2 ⟨hyB, hxiB, hyne⟩, rfl⟩, hmod⟩, hS⟩)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        omega
      have hr1_le : #((B.erase xi).filter fun y => (sB - (2 * xi + y)).val % M = c) - badr_val ≤ #RevAll := by
        let R1 := ((B.erase xi).filter fun y => (sB - (2 * xi + y)).val % M = c).image (fun y => sB - (2 * xi + y))
        have hR1_card : #R1 = #((B.erase xi).filter fun y => (sB - (2 * xi + y)).val % M = c) :=
          Finset.card_image_of_injective _ (fun y1 y2 hEq => by linear_combination -hEq)
        have hsub : R1 ⊆ RevAll ∪ BadR := by
          intro z hz
          rcases Finset.mem_image.1 hz with ⟨y, hy, rfl⟩
          rcases Finset.mem_filter.1 hy with ⟨hyE, hmod⟩
          rcases Finset.mem_erase.1 hyE with ⟨hyne, hyB⟩
          by_cases hS : sB - (2 * xi + y) ∈ S_base
          · exact Finset.mem_union_right _ (hrev_in_bad xi y hxiB hyB hyne.symm (Or.inl rfl) hS hmod)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2
              ⟨Finset.mem_image.2 ⟨(xi, y), Finset.mem_offDiag.2 ⟨hxiB, hyB, hyne.symm⟩, rfl⟩, hmod⟩, hS⟩)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        omega
      have hr1p_le : #((B.erase xi).filter fun y => (sB - (2 * y + xi)).val % M = c) - badr_val ≤ #RevAll := by
        let R1p := ((B.erase xi).filter fun y => (sB - (2 * y + xi)).val % M = c).image (fun y => sB - (2 * y + xi))
        have hR1p_card : #R1p = #((B.erase xi).filter fun y => (sB - (2 * y + xi)).val % M = c) := by
          refine Finset.card_image_of_injOn fun y1 hy1 y2 hy2 hEq => ?_
          have h2 : 2 * y1 = 2 * y2 := by linear_combination -hEq
          exact hinj2 (Finset.mem_coe.2 (hBA (Finset.mem_of_mem_erase (Finset.mem_filter.1 (Finset.mem_coe.1 hy1)).1)))
            (Finset.mem_coe.2 (hBA (Finset.mem_of_mem_erase (Finset.mem_filter.1 (Finset.mem_coe.1 hy2)).1))) h2
        have hsub : R1p ⊆ RevAll ∪ BadR := by
          intro z hz
          rcases Finset.mem_image.1 hz with ⟨y, hy, rfl⟩
          rcases Finset.mem_filter.1 hy with ⟨hyE, hmod⟩
          rcases Finset.mem_erase.1 hyE with ⟨hyne, hyB⟩
          by_cases hS : sB - (2 * y + xi) ∈ S_base
          · exact Finset.mem_union_right _ (hrev_in_bad y xi hyB hxiB hyne (Or.inr rfl) hS hmod)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2
              ⟨Finset.mem_image.2 ⟨(y, xi), Finset.mem_offDiag.2 ⟨hyB, hxiB, hyne⟩, rfl⟩, hmod⟩, hS⟩)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        omega
      rw [hbij_idx (fun y => (2 * xi + y).val % M = c),
          hbij_idx (fun y => (2 * y + xi).val % M = c),
          hbij_idx (fun y => (sB - (2 * xi + y)).val % M = c),
          hbij_idx (fun y => (sB - (2 * y + xi)).val % M = c)] at h
      have hbf'_le : max bf (max (#((B.erase xi).filter fun y => (2 * xi + y).val % M = c) - badf_val)
          (#((B.erase xi).filter fun y => (2 * y + xi).val % M = c) - badf_val)) ≤ #FwdAll :=
        max_le hbf (max_le hg1_le hg1p_le)
      have hbr'_le : max br (max (#((B.erase xi).filter fun y => (sB - (2 * xi + y)).val % M = c) - badr_val)
          (#((B.erase xi).filter fun y => (sB - (2 * y + xi)).val % M = c) - badr_val)) ≤ #RevAll :=
        max_le hbr (max_le hr1_le hr1p_le)
      by_cases hnow : #(S_base.filter fun z => z.val % M = c) +
          max bf (max (#((B.erase xi).filter fun y => (2 * xi + y).val % M = c) - badf_val)
            (#((B.erase xi).filter fun y => (2 * y + xi).val % M = c) - badf_val)) +
          max br (max (#((B.erase xi).filter fun y => (sB - (2 * xi + y)).val % M = c) - badr_val)
            (#((B.erase xi).filter fun y => (sB - (2 * y + xi)).val % M = c) - badr_val)) > cap
      · omega
      · rw [if_neg hnow] at h
        exact ih (by omega) _ _ hbf'_le hbr'_le h
  have hgt := hloopI_sound L.length (le_refl _) 0 0 (Nat.zero_le _) (Nat.zero_le _) hloopI
  omega

private lemma mem_dedup_iff_mem : ∀ (L : List ℕ) (x : ℕ), x ∈ dedup L ↔ x ∈ L := by
  have haux : ∀ (L acc : List ℕ) (x : ℕ),
      x ∈ L.foldl (fun a y => if a.contains y then a else y :: a) acc ↔ x ∈ acc ∨ x ∈ L := by
    intro L
    induction L with
    | nil => intro acc x; simp
    | cons y ys ih =>
      intro acc x
      simp only [List.foldl_cons]
      by_cases hy : acc.contains y = true
      · rw [if_pos hy]
        have hy' : y ∈ acc := List.contains_iff_mem.1 hy
        rw [ih]
        simp only [List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hy'
          · exact Or.inr h
      · rw [if_neg hy]
        rw [ih]
        simp only [List.mem_cons]
        tauto
  intro L x
  simpa only [dedup, List.not_mem_nil, false_or] using haux L [] x

private lemma eraseOne_map_exists {α : Type*} [DecidableEq α] (f : α → ℕ) :
    ∀ (L : List α) (a0 : ℕ), a0 ∈ L.map f →
      ∃ x0 ∈ L, f x0 = a0 ∧ ∃ L' : List α,
        (L.Nodup → L'.Nodup ∧ L'.toFinset = L.toFinset.erase x0) ∧
        L'.map f = eraseOne a0 (L.map f)
  | [], _, h => by simp at h
  | x :: xs, a0, h => by
    simp only [List.map_cons, eraseOne]
    by_cases hfx : a0 = f x
    · subst hfx
      simp only [beq_self_eq_true, ite_true]
      refine ⟨x, by simp, rfl, xs, fun hnd => ?_, rfl⟩
      rcases List.nodup_cons.1 hnd with ⟨hx_not, hxs_nd⟩
      refine ⟨hxs_nd, ?_⟩
      ext z; simp only [List.toFinset_cons, Finset.mem_erase, Finset.mem_insert, List.mem_toFinset]
      constructor
      · intro hz; exact ⟨fun h => hx_not (h ▸ hz), Or.inr hz⟩
      · rintro ⟨hne, rfl | hz⟩
        · exact (hne rfl).elim
        · exact hz
    · have hne : (a0 == f x) = false := by rw [beq_eq_false_iff_ne]; exact hfx
      rw [hne]; simp only [Bool.false_eq_true, ite_false]
      have hmem_xs : a0 ∈ xs.map f := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_left hfx
      obtain ⟨x0, hx0, hfx0, L', hL'nd, hL'map⟩ := eraseOne_map_exists f xs a0 hmem_xs
      refine ⟨x0, List.mem_cons_of_mem x hx0, hfx0, x :: L', fun hnd => ?_, by simp [hL'map]⟩
      rcases List.nodup_cons.1 hnd with ⟨hx_not, hxs_nd⟩
      rcases hL'nd hxs_nd with ⟨hL'_nd, hL'_fin⟩
      have hx_ne_x0 : x ≠ x0 := fun heq => hx_not (heq ▸ hx0)
      have hx_not_L' : x ∉ L' := by
        intro hmem
        have : x ∈ L'.toFinset := List.mem_toFinset.2 hmem
        rw [hL'_fin] at this
        exact hx_not (List.mem_toFinset.1 (Finset.mem_of_mem_erase this))
      refine ⟨List.nodup_cons.2 ⟨hx_not_L', hL'_nd⟩, ?_⟩
      ext z
      simp only [List.toFinset_cons, Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
      have hz_iff : z ∈ L' ↔ z ≠ x0 ∧ z ∈ xs := by
        have := Finset.ext_iff.1 hL'_fin z
        simpa only [List.mem_toFinset, Finset.mem_erase] using this
      rw [hz_iff]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hx_ne_x0, Or.inl rfl⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, rfl | h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩

private lemma checkElems_sound {N M cap : ℕ} (hN : 0 < N) (hM : 0 < M) (hd : M ∣ N)
    (hcap : N / M ≤ cap) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (hA7 : 7 ≤ #A) (hA9 : #A ≤ 9)
    (L : List (ZMod N)) (hnodup : L.Nodup) (hLA : L.toFinset = A)
    (useD1 : Bool) (hchk : checkElems M cap useD1 (L.map fun x => x.val % M) = true) : False := by
  classical
  unfold checkElems at hchk
  have hrun : ∀ (a0 : ℕ), a0 ∈ dedup (L.map fun x => x.val % M) →
      (checkAnchor272 M cap ((eraseOne a0 (L.map fun x => x.val % M)).map fun e => (e + M - a0) % M) = true ∨
       checkAnchorD1Only M cap ((eraseOne a0 (L.map fun x => x.val % M)).map fun e => (e + M - a0) % M) = true) →
      False := by
    intro a0 ha0_dedup hkill
    have ha0_mem : a0 ∈ L.map (fun x => x.val % M) := (mem_dedup_iff_mem _ _).1 ha0_dedup
    obtain ⟨x0, hx0L, hfx0, L', hL'nd, hL'map⟩ :=
      eraseOne_map_exists (fun x : ZMod N => x.val % M) L a0 ha0_mem
    rcases hL'nd hnodup with ⟨hL'_nd, hL'_fin⟩
    have hx0A : x0 ∈ A := hLA ▸ List.mem_toFinset.2 hx0L
    let A_sh := A.image (fun x => x + (-x0))
    have hA_sh_v : IsValidMod A_sh := isValidMod_translate hv (-x0)
    have hA_sh_inj2 : Set.InjOn (fun x => 2 * x) (A_sh : Set (ZMod N)) := inj2_translate hinj2 (-x0)
    have h0_mem : (0 : ZMod N) ∈ A_sh :=
      Finset.mem_image.2 ⟨x0, hx0A, by ring⟩
    let B := A_sh.erase 0
    have hA_sh_card : #A_sh = #A := Finset.card_image_of_injective _ (fun x y h => add_right_cancel h)
    have hB_card : #B = #A - 1 := by rw [Finset.card_erase_of_mem h0_mem, hA_sh_card]
    let L_B := L'.map (fun x => x - x0)
    have hLB_nd : L_B.Nodup :=
      hL'_nd.map (fun x y h => sub_left_inj.1 h)
    have hLB_fin : L_B.toFinset = B := by
      ext z
      simp only [L_B, B, A_sh, List.mem_toFinset, List.mem_map, Finset.mem_erase, Finset.mem_image]
      have hx_iff : ∀ x, x ∈ L' ↔ x ≠ x0 ∧ x ∈ A := by
        intro x
        have := Finset.ext_iff.1 hL'_fin x
        simpa only [List.mem_toFinset, Finset.mem_erase, hLA] using this
      constructor
      · rintro ⟨x, hxL', rfl⟩
        rcases (hx_iff x).1 hxL' with ⟨hxne, hxA⟩
        exact ⟨sub_ne_zero.2 hxne, x, hxA, by ring⟩
      · rintro ⟨hz0, x, hxA, rfl⟩
        refine ⟨x, (hx_iff x).2 ⟨fun h => hz0 (by rw [h]; ring), hxA⟩, by ring⟩
    have hLB_map : L_B.map (fun x => x.val % M) =
        (eraseOne a0 (L.map fun x => x.val % M)).map (fun e => (e + M - a0) % M) := by
      rw [← hL'map, List.map_map, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      dsimp only [Function.comp]
      rw [← hfx0, zmod_sub_val_mod hN hM hd x x0]
    rw [← hLB_map] at hkill
    have hB_card' : #(A_sh.erase 0) = #A - 1 := hB_card
    rcases hkill with h272 | hd1
    · exact checkAnchor272_sound hN hM hd hcap hA_sh_v hA_sh_inj2 h0_mem rfl
        (by omega) (by omega) L_B hLB_nd hLB_fin h272
    · exact checkAnchorD1Only_sound hN hM hd hcap hA_sh_v hA_sh_inj2 h0_mem rfl
        (by omega) (by omega) L_B hLB_nd hLB_fin hd1
  by_cases h272 : (List.map (fun a0 => (eraseOne a0 (L.map fun x => x.val % M)).map fun e => (e + M - a0) % M)
      (dedup (L.map fun x => x.val % M))).any (checkAnchor272 M cap) = true
  · rw [List.any_eq_true] at h272
    rcases h272 with ⟨Blist, hBmem, hBchk⟩
    rcases List.mem_map.1 hBmem with ⟨a0, ha0, rfl⟩
    exact hrun a0 ha0 (Or.inl hBchk)
  · rw [if_neg h272] at hchk
    cases useD1 with
    | false => simp at hchk
    | true =>
      simp only [ite_true, List.any_eq_true] at hchk
      rcases hchk with ⟨Blist, hBmem, hBchk⟩
      rcases List.mem_map.1 hBmem with ⟨a0, ha0, rfl⟩
      exact hrun a0 ha0 (Or.inr hBchk)

-- ---- 7d: Canonical Pattern Completeness, CRT Unit Scaling & checkKey Soundness ----

private lemma lexLe_refl : ∀ (L : List ℕ), lexLe L L = true
  | [] => rfl
  | a :: as => by
    unfold lexLe
    rw [if_neg (Nat.lt_irrefl a), if_pos (by simp)]
    exact lexLe_refl as

private lemma lexLe_trans : ∀ (A B C : List ℕ), lexLe A B = true → lexLe B C = true → lexLe A C = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [lexLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLe] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    unfold lexLe at h1 h2 ⊢
    by_cases hab : a < b
    · by_cases hbc : b < c
      · rw [if_pos (lt_trans hab hbc)]
      · rw [if_neg hbc] at h2
        by_cases hbeq : b = c
        · subst hbeq; rw [if_pos hab]
        · have hne : (b == c) = false := by rw [beq_eq_false_iff_ne]; exact hbeq
          rw [hne] at h2; simp at h2
    · rw [if_neg hab] at h1
      by_cases haeq : a = b
      · subst haeq
        rw [if_pos (by simp)] at h1
        by_cases hbc : a < c
        · rw [if_pos hbc]
        · rw [if_neg hbc] at h2 ⊢
          by_cases hceq : a = c
          · subst hceq; rw [if_pos (by simp)] at h2 ⊢; exact lexLe_trans as bs cs h1 h2
          · have hne : (a == c) = false := by rw [beq_eq_false_iff_ne]; exact hceq
            rw [hne] at h2; simp at h2
      · have hne : (a == b) = false := by rw [beq_eq_false_iff_ne]; exact haeq
        rw [hne] at h1; simp at h1

private lemma lexLe_total : ∀ (A B : List ℕ), lexLe A B = true ∨ lexLe B A = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: as, b :: bs => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · left; unfold lexLe; rw [if_pos hab]
    · rcases lexLe_total as bs with h | h
      · left; unfold lexLe; rw [if_neg (Nat.lt_irrefl a), if_pos (by simp)]; exact h
      · right; unfold lexLe; rw [if_neg (Nat.lt_irrefl a), if_pos (by simp)]; exact h
    · right; unfold lexLe; rw [if_pos hba]

private lemma exists_min_lexLe {α : Type*} (g : α → List ℕ) :
    ∀ (L : List α), L ≠ [] → ∃ x ∈ L, ∀ y ∈ L, lexLe (g x) (g y) = true
  | [], h => (h rfl).elim
  | [x], _ => ⟨x, by simp, fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact lexLe_refl _⟩
  | x :: y :: ys, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_min_lexLe g (y :: ys) (by simp)
    rcases lexLe_total (g x) (g m) with hxm | hmx
    · refine ⟨x, by simp, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact lexLe_refl _
      · exact lexLe_trans _ _ _ hxm (hmin z hz')
    · refine ⟨m, List.mem_cons_of_mem x hm, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact hmx
      · exact hmin z hz'

private lemma insertSorted_perm (x : ℕ) : ∀ (L : List ℕ), (insertSorted x L).Perm (x :: L)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertSorted
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y (insertSorted_perm x ys)).trans (List.Perm.swap x y ys)

private lemma sortList_perm : ∀ (L : List ℕ), (sortList L).Perm L
  | [] => List.Perm.refl _
  | x :: xs => (insertSorted_perm x (sortList xs)).trans (List.Perm.cons x (sortList_perm xs))

private lemma insertSorted_pairwise (x : ℕ) :
    ∀ (L : List ℕ), L.Pairwise (· ≤ ·) → (insertSorted x L).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    unfold insertSorted
    split_ifs with hxy
    · rw [List.pairwise_cons] at h ⊢
      refine ⟨fun z hz => ?_, List.pairwise_cons.2 h⟩
      rcases List.mem_cons.1 hz with rfl | hz'
      · exact hxy
      · exact le_trans hxy (h.1 z hz')
    · rw [List.pairwise_cons] at h ⊢
      refine ⟨fun z hz => ?_, insertSorted_pairwise x ys h.2⟩
      have hmem := (insertSorted_perm x ys).subset hz
      rcases List.mem_cons.1 hmem with rfl | hz'
      · omega
      · exact h.1 z hz'

private lemma sortList_pairwise : ∀ (L : List ℕ), (sortList L).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => insertSorted_pairwise x (sortList xs) (sortList_pairwise xs)

private lemma pairwise_perm_eq :
    ∀ (A B : List ℕ), A.Pairwise (· ≤ ·) → B.Pairwise (· ≤ ·) → A.Perm B → A = B
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hp => absurd (List.Perm.nil_eq hp) (by simp)
  | _ :: _, [], _, _, hp => absurd (List.Perm.nil_eq hp.symm) (by simp)
  | a :: as, b :: bs, hA, hB, hp => by
    rw [List.pairwise_cons] at hA hB
    have haB : a ∈ b :: bs := hp.subset (by simp)
    have hbA : b ∈ a :: as := hp.symm.subset (by simp)
    have hab : a = b := by
      rcases List.mem_cons.1 haB with rfl | ha'
      · rfl
      · rcases List.mem_cons.1 hbA with rfl | hb'
        · rfl
        · exact le_antisymm (hA.1 b hb') (hB.1 a ha')
    subst hab
    congr 1
    exact pairwise_perm_eq as bs hA.2 hB.2 ((List.perm_cons a).1 hp)

private lemma sortList_eq_of_perm {A B : List ℕ} (hp : A.Perm B) : sortList A = sortList B :=
  pairwise_perm_eq _ _ (sortList_pairwise A) (sortList_pairwise B)
    ((sortList_perm A).trans (hp.trans (sortList_perm B).symm))

private lemma mem_genNonDecLoop (genTail : ℕ → List (List ℕ)) (hi : ℕ) :
    ∀ (fuel lo x : ℕ) (t : List ℕ),
      lo ≤ x → x ≤ hi → x - lo < fuel → t ∈ genTail x →
      x :: t ∈ genNonDecLoop genTail hi lo fuel
  | 0, _, _, _, _, _, hlt, _ => by omega
  | f' + 1, lo, x, t, hlox, hxhi, hlt, ht => by
    unfold genNonDecLoop
    have hnot : ¬ lo > hi := by omega
    rw [if_neg hnot, List.mem_append]
    by_cases hEq : x = lo
    · subst hEq
      left
      exact List.mem_map.2 ⟨t, ht, rfl⟩
    · right
      exact mem_genNonDecLoop genTail hi f' (lo + 1) x t (by omega) hxhi (by omega) ht

private lemma mem_genNonDec (hi : ℕ) :
    ∀ (k lo : ℕ) (L : List ℕ),
      L.length = k → L.Pairwise (· ≤ ·) → (∀ x ∈ L, lo ≤ x ∧ x ≤ hi) →
      L ∈ genNonDec hi k lo
  | 0, lo, [], _, _, _ => by simp [genNonDec]
  | 0, _, _ :: _, hlen, _, _ => by simp at hlen
  | _ + 1, _, [], hlen, _, _ => by simp at hlen
  | k' + 1, lo, x :: xs, hlen, hpw, hbd => by
    unfold genNonDec
    have hx := hbd x (by simp)
    have hnot : ¬ lo > hi := by omega
    rw [if_neg hnot]
    rw [List.pairwise_cons] at hpw
    have hxs_mem : xs ∈ genNonDec hi k' x := by
      refine mem_genNonDec hi k' x xs (by simpa using hlen) hpw.2 (fun y hy => ?_)
      exact ⟨hpw.1 y hy, (hbd y (List.mem_cons_of_mem x hy)).2⟩
    exact mem_genNonDecLoop (genNonDec hi k') hi (hi - lo + 1) lo x xs hx.1 hx.2 (by omega) hxs_mem

private lemma modPow_cast_eq (p a : ℕ) :
    ∀ (e : ℕ), ((modPow p a e : ℕ) : ZMod p) = (a : ZMod p) ^ e
  | 0 => by simp [modPow]
  | e + 1 => by
    simp only [modPow, ZMod.natCast_mod, Nat.cast_mul, modPow_cast_eq p a e, pow_succ']

private lemma modPow_inv_spec {p x : ℕ} (hp : p.Prime) (hx1 : 1 ≤ x) (hxp : x < p) :
    (modPow p x (p - 2) * x) % p = 1 ∧ 1 ≤ modPow p x (p - 2) ∧ modPow p x (p - 2) < p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hp_eq2 : p = 2
  · subst hp_eq2
    have hx_eq : x = 1 := by omega
    subst hx_eq
    simp [modPow]
  · have hp3 : 3 ≤ p := by omega
    have hmul_cast : ((modPow p x (p - 2) * x : ℕ) : ZMod p) = 1 := by
      rw [Nat.cast_mul, modPow_cast_eq p x (p - 2), ← pow_succ, show p - 2 + 1 = p - 1 by omega]
      have hx0 : (x : ZMod p) ≠ 0 := by
        intro h
        have hdvd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).1 h
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      exact ZMod.pow_card_sub_one_eq_one hx0
    have hmod1 : (modPow p x (p - 2) * x) % p = 1 := by
      have h := (ZMod.natCast_eq_natCast_iff' (modPow p x (p - 2) * x) 1 p).1 (by rw [Nat.cast_one]; exact hmul_cast)
      rwa [Nat.mod_eq_of_lt (by omega : 1 < p)] at h
    have hlt : modPow p x (p - 2) < p := by
      have hpos : p - 2 = (p - 3) + 1 := by omega
      rw [hpos]
      exact Nat.mod_lt _ hp.pos
    have hge1 : 1 ≤ modPow p x (p - 2) := by
      by_contra h0
      have hz : modPow p x (p - 2) = 0 := by omega
      rw [hz, zero_mul, Nat.zero_mod] at hmod1
      omega
    exact ⟨hmod1, hge1, hlt⟩

private lemma exists_mem_canonPats {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (L : List ℕ) (hlen : L.length = k) (hbd : ∀ x ∈ L, 1 ≤ x ∧ x < p) :
    ∃ s : ℕ, 1 ≤ s ∧ s < p ∧ sortList (L.map fun y => (s * y) % p) ∈ canonPats p k := by
  have hp2 : 2 ≤ p := hp.two_le
  let g : ℕ → List ℕ := fun s => sortList (L.map fun y => (s * y) % p)
  let Ss := List.range' 1 (p - 1)
  have hSs_ne : Ss ≠ [] := by
    intro h
    have hlen' : Ss.length = p - 1 := List.length_range'
    rw [h] at hlen'; simp at hlen'; omega
  obtain ⟨s0, hs0_mem, hs0_min⟩ := exists_min_lexLe g Ss hSs_ne
  have hs0_bd : 1 ≤ s0 ∧ s0 < p := by
    have := List.mem_range'.1 hs0_mem; omega
  let L0 := g s0
  have hL0_perm : L0.Perm (L.map fun y => (s0 * y) % p) := sortList_perm _
  have hL0_len : L0.length = k := by rw [hL0_perm.length_eq, List.length_map, hlen]
  have hL0_pw : L0.Pairwise (· ≤ ·) := sortList_pairwise _
  have hmul_nz : ∀ a b : ℕ, 1 ≤ a → a < p → 1 ≤ b → b < p → 1 ≤ (a * b) % p ∧ (a * b) % p < p := by
    intro a b ha1 hap hb1 hbp
    refine ⟨?_, Nat.mod_lt _ hp.pos⟩
    by_contra h0
    have hdvd : p ∣ a * b := Nat.dvd_iff_mod_eq_zero.2 (by omega)
    rcases hp.dvd_mul.1 hdvd with hda | hdb
    · have := Nat.le_of_dvd (by omega) hda; omega
    · have := Nat.le_of_dvd (by omega) hdb; omega
  have hL0_bd : ∀ z ∈ L0, 1 ≤ z ∧ z < p := by
    intro z hz
    rcases List.mem_map.1 (hL0_perm.subset hz) with ⟨y, hyL, rfl⟩
    exact hmul_nz s0 y hs0_bd.1 hs0_bd.2 (hbd y hyL).1 (hbd y hyL).2
  have hscale_eq : ∀ t : ℕ, 1 ≤ t → t < p →
      sortList (L0.map fun y => (t * y) % p) = g ((t * s0) % p) := by
    intro t _ _
    have hp1 : (L0.map fun y => (t * y) % p).Perm ((L.map fun y => (s0 * y) % p).map fun y => (t * y) % p) :=
      hL0_perm.map _
    have hmap_eq : ((L.map fun y => (s0 * y) % p).map fun y => (t * y) % p) =
        L.map fun y => (((t * s0) % p) * y) % p := by
      rw [List.map_map]
      refine List.map_congr_left fun y _ => ?_
      dsimp only [Function.comp]
      rw [Nat.mul_mod_mod, Nat.mod_mul_mod, mul_assoc]
    rw [hmap_eq] at hp1
    exact sortList_eq_of_perm hp1
  have hL0_min_scale : ∀ t : ℕ, 1 ≤ t → t < p →
      lexLe L0 (sortList (L0.map fun y => (t * y) % p)) = true := by
    intro t ht1 htp
    rw [hscale_eq t ht1 htp]
    have hts := hmul_nz t s0 ht1 htp hs0_bd.1 hs0_bd.2
    have hmem : (t * s0) % p ∈ Ss := by
      rw [List.mem_range']
      exact ⟨(t * s0) % p - 1, by omega, by omega⟩
    exact hs0_min _ hmem
  cases hL0_eq : L0 with
  | nil => rw [hL0_eq] at hL0_len; simp at hL0_len; omega
  | cons hd tl =>
    have hhd_bd : 1 ≤ hd ∧ hd < p := hL0_bd hd (by rw [hL0_eq]; simp)
    have hinv := modPow_inv_spec hp hhd_bd.1 hhd_bd.2
    let s1 := modPow p hd (p - 2)
    have hmin1 := hL0_min_scale s1 hinv.2.1 hinv.2.2
    let L1 := sortList (L0.map fun y => (s1 * y) % p)
    have h1_mem_L1 : 1 ∈ L1 := by
      have hm : 1 ∈ L0.map (fun y => (s1 * y) % p) :=
        List.mem_map.2 ⟨hd, by rw [hL0_eq]; simp, hinv.1⟩
      exact (sortList_perm _).symm.subset hm
    have hL1_pw : L1.Pairwise (· ≤ ·) := sortList_pairwise _
    have hL1_bd : ∀ z ∈ L1, 1 ≤ z ∧ z < p := by
      intro z hz
      rcases List.mem_map.1 ((sortList_perm _).subset hz) with ⟨y, hy0, rfl⟩
      exact hmul_nz s1 y hinv.2.1 hinv.2.2 (hL0_bd y hy0).1 (hL0_bd y hy0).2
    have hhd_eq1 : hd = 1 := by
      cases hL1_eq : L1 with
      | nil => rw [hL1_eq] at h1_mem_L1; simp at h1_mem_L1
      | cons a as =>
        have ha1 : 1 ≤ a := (hL1_bd a (by rw [hL1_eq]; simp)).1
        have ha_le1 : a ≤ 1 := by
          rw [hL1_eq] at h1_mem_L1 hL1_pw
          rcases List.mem_cons.1 h1_mem_L1 with rfl | h1as
          · exact le_refl 1
          · exact (List.pairwise_cons.1 hL1_pw).1 1 h1as
        have ha_eq1 : a = 1 := le_antisymm ha_le1 ha1
        change lexLe L0 L1 = true at hmin1
        rw [hL0_eq, hL1_eq, ha_eq1] at hmin1
        unfold lexLe at hmin1
        by_cases hlt : hd < 1
        · omega
        · rw [if_neg hlt] at hmin1
          by_cases heq : hd = 1
          · exact heq
          · have hne : (hd == 1) = false := by rw [beq_eq_false_iff_ne]; exact heq
            rw [hne] at hmin1; simp at hmin1
    subst hhd_eq1
    refine ⟨s0, hs0_bd.1, hs0_bd.2, ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    unfold canonPats
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [List.mem_map]
      refine ⟨tl, ?_, hL0_eq.symm⟩
      rw [hL0_eq] at hL0_len hL0_pw
      have htl_len : tl.length = k' := by simpa using hL0_len
      have htl_pw : tl.Pairwise (· ≤ ·) := (List.pairwise_cons.1 hL0_pw).2
      have htl_bd : ∀ z ∈ tl, 1 ≤ z ∧ z ≤ p - 1 := by
        intro z hz
        have := hL0_bd z (by rw [hL0_eq]; exact List.mem_cons_of_mem 1 hz)
        omega
      exact mem_genNonDec (p - 1) k' 1 tl htl_len htl_pw htl_bd
    · unfold isCanonFast
      rw [List.all_eq_true]
      intro x hx
      by_cases hx1 : x = 1
      · simp [hx1]
      · have hne : (x == 1) = false := by rw [beq_eq_false_iff_ne]; exact hx1
        rw [hne]; simp only [Bool.false_eq_true, ite_false]
        have hx_bd := hL0_bd x hx
        have hinvx := modPow_inv_spec hp hx_bd.1 hx_bd.2
        exact hL0_min_scale (modPow p x (p - 2)) hinvx.2.1 hinvx.2.2

private lemma exists_unit_scale_one_prime {N p s : ℕ} (hN : 0 < N) (hp : p.Prime)
    (dp : p ∣ N) (hs1 : 1 ≤ s) (hsp : s < p) :
    ∃ u : (ZMod N)ˣ, (u : ZMod N).val % p = s ∧
      ∀ q : ℕ, q.Prime → q ∣ N → q ≠ p → (u : ZMod N).val % q = 1 := by
  let _ : NeZero N := ⟨by omega⟩
  have hN0 : N ≠ 0 := by omega
  let P := p ^ (N.factorization p)
  let Q := N / P
  have hPQ : P * Q = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have hcopPQ : Nat.Coprime P Q := (Nat.coprime_ordCompl hp hN0).pow_left _
  have ha_pos : 1 ≤ N.factorization p := by
    have hmem : p ∈ N.primeFactors := hp.mem_primeFactors' dp
    have hne : N.factorization p ≠ 0 := Finsupp.mem_support_iff.1 (by rwa [Nat.support_factorization])
    omega
  have hp_dvd_P : p ∣ P := dvd_pow_self p (by omega)
  let cr := Nat.chineseRemainder hcopPQ s 1
  have hcrP : cr.val ≡ s [MOD P] := cr.property.1
  have hcrQ : cr.val ≡ 1 [MOD Q] := cr.property.2
  have hcr_p : cr.val ≡ s [MOD p] := Nat.ModEq.of_dvd hp_dvd_P hcrP
  have hcop_s_p : Nat.Coprime s p := ((hp.coprime_iff_not_dvd).2 (fun h => by
    have := Nat.le_of_dvd (by omega) h; omega)).symm
  have hcop_modEq : ∀ {a b m : ℕ}, a ≡ b [MOD m] → Nat.Coprime b m → Nat.Coprime a m := by
    intro a b m hm hbm
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, hm, ← Nat.gcd_rec,
      ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_comm]
    exact hbm
  have hcop_cr_p : Nat.Coprime cr.val p := hcop_modEq hcr_p hcop_s_p
  have hcop_cr_P : Nat.Coprime cr.val P := hcop_cr_p.pow_right _
  have hcop_cr_Q : Nat.Coprime cr.val Q := hcop_modEq hcrQ (Nat.coprime_one_left Q)
  have hcop_cr_N : Nat.Coprime cr.val N := by
    rw [← hPQ]; exact hcop_cr_P.mul_right hcop_cr_Q
  have hisUnit : IsUnit ((cr.val : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime cr.val N).2 hcop_cr_N
  rcases hisUnit with ⟨u, hu⟩
  refine ⟨u, ?_, ?_⟩
  · have hval : (u : ZMod N).val = cr.val % N := by rw [hu, ZMod.val_natCast]
    rw [hval, Nat.mod_mod_of_dvd cr.val dp]
    have := hcr_p
    change cr.val % p = s % p at this
    rwa [Nat.mod_eq_of_lt hsp] at this
  · intro q hq dq hqp
    have hval : (u : ZMod N).val = cr.val % N := by rw [hu, ZMod.val_natCast]
    rw [hval, Nat.mod_mod_of_dvd cr.val dq]
    have hcop_qP : Nat.Coprime q P := ((Nat.coprime_primes hq hp).2 hqp).pow_right _
    have hq_dvd_Q : q ∣ Q := hcop_qP.dvd_of_dvd_mul_left (hPQ.symm ▸ dq)
    have hcr_q : cr.val ≡ 1 [MOD q] := Nat.ModEq.of_dvd hq_dvd_Q hcrQ
    change cr.val % q = 1 % q at hcr_q
    rwa [Nat.mod_eq_of_lt hq.one_lt] at hcr_q

private lemma exists_perm_map_eq {α β : Type*} [DecidableEq α] (f : α → β) :
    ∀ (R : List β) (L : List α), (L.map f).Perm R →
      ∃ L' : List α, L'.Perm L ∧ L'.map f = R
  | [], L, hp => by
    have hnil : L.map f = [] := (List.Perm.nil_eq hp.symm).symm
    have hL : L = [] := List.map_eq_nil_iff.1 hnil
    subst hL; exact ⟨[], List.Perm.refl _, rfl⟩
  | r :: rs, L, hp => by
    have hmem : r ∈ L.map f := hp.symm.subset (by simp)
    rcases List.mem_map.1 hmem with ⟨x, hxL, rfl⟩
    let L1 := L.erase x
    have hP1 : L.Perm (x :: L1) := List.perm_cons_erase hxL
    have hmapP : (f x :: L1.map f).Perm (f x :: rs) := by
      have h1 : (L.map f).Perm (f x :: L1.map f) := by simpa only [List.map_cons] using hP1.map f
      exact h1.symm.trans hp
    have hP_rs : (L1.map f).Perm rs := (List.perm_cons (f x)).1 hmapP
    obtain ⟨L1', hL1'_P, hL1'_map⟩ := exists_perm_map_eq f rs L1 hP_rs
    refine ⟨x :: L1', (List.Perm.cons x hL1'_P).trans hP1.symm, by simp [hL1'_map]⟩

private lemma list_nodup_toFinset_perm {α : Type*} [DecidableEq α] {L1 L2 : List α}
    (hp : L1.Perm L2) (hnd : L2.Nodup) : L1.Nodup ∧ L1.toFinset = L2.toFinset := by
  refine ⟨hp.nodup_iff.2 hnd, ?_⟩
  ext z; simp only [List.mem_toFinset]; exact hp.mem_iff

private lemma checkKey1_sound {N p c0 k1 cap : ℕ} (hN : 0 < N) (hp : p.Prime) (dp : p ∣ N)
    (hcap : N / p ≤ cap) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (hA7 : 7 ≤ #A) (hA9 : #A ≤ 9)
    (hc0 : #(A.filter fun x => x.val % p = 0) = c0)
    (hk1 : #(A.filter fun x => x.val % p ≠ 0) = k1) (hk1_pos : 1 ≤ k1)
    (useD1 : Bool) (hchk : checkKey1 p c0 k1 cap useD1 = true) : False := by
  classical
  let A0 := A.filter (fun x => x.val % p = 0)
  let A1 := A.filter (fun x => x.val % p ≠ 0)
  let L1 := A1.toList
  have hL1_nd : L1.Nodup := Finset.nodup_toList A1
  have hL1_len : L1.length = k1 := by rw [Finset.length_toList]; exact hk1
  have hbd1 : ∀ v ∈ L1.map (fun x => x.val % p), 1 ≤ v ∧ v < p := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨x, hx, rfl⟩
    have hx1 : x ∈ A1 := Finset.mem_toList.1 hx
    have hne : x.val % p ≠ 0 := (Finset.mem_filter.1 hx1).2
    have hlt : x.val % p < p := Nat.mod_lt _ hp.pos
    omega
  obtain ⟨s1, hs1_1, hs1_p, hpat1_mem⟩ :=
    exists_mem_canonPats hp hk1_pos (L1.map fun x => x.val % p) (by rw [List.length_map, hL1_len]) hbd1
  obtain ⟨u, hup, _⟩ := exists_unit_scale_one_prime hN hp dp hs1_1 hs1_p
  let pat1 := sortList ((L1.map fun x => x.val % p).map fun y => (s1 * y) % p)
  have hchk_pat : checkElems p cap useD1 (List.replicate c0 0 ++ pat1) = true := by
    unfold checkKey1 at hchk
    exact (List.all_eq_true.1 hchk) pat1 hpat1_mem
  let A' := A.image (fun x => (u : ZMod N) * x)
  have hu_inj : Function.Injective (fun x : ZMod N => (u : ZMod N) * x) :=
    fun x y h => u.isUnit.mul_left_cancel h
  have hA'_v : IsValidMod A' := isValidMod_mul_unit hv u
  have hA'_inj2 : Set.InjOn (fun x => 2 * x) (A' : Set (ZMod N)) := inj2_mul_unit hinj2 u
  have hA'_card : #A' = #A := Finset.card_image_of_injective A hu_inj
  let L0' := A0.toList.map (fun x => (u : ZMod N) * x)
  have hL0'_nd : L0'.Nodup := (Finset.nodup_toList A0).map hu_inj
  have hL0'_map : L0'.map (fun x => x.val % p) = List.replicate c0 0 := by
    apply List.eq_replicate_iff.2
    refine ⟨by rw [List.length_map, List.length_map, Finset.length_toList, hc0], ?_⟩
    intro v hv
    rcases List.mem_map.1 hv with ⟨y, hy, rfl⟩
    rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
    have hx0 : x.val % p = 0 := (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
    rw [zmod_mul_val_mod hN hp.pos dp, hx0, mul_zero, Nat.zero_mod]
  let L1_raw := L1.map (fun x => (u : ZMod N) * x)
  have hL1_raw_nd : L1_raw.Nodup := hL1_nd.map hu_inj
  have hL1_raw_map : L1_raw.map (fun x => x.val % p) = (L1.map fun x => x.val % p).map (fun y => (s1 * y) % p) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    dsimp only [Function.comp]
    rw [zmod_mul_val_mod hN hp.pos dp, hup]
  have hL1_raw_perm : (L1_raw.map fun x => x.val % p).Perm pat1 := by
    rw [hL1_raw_map]; exact (sortList_perm _).symm
  obtain ⟨L1', hL1'_P, hL1'_map⟩ := exists_perm_map_eq (fun x : ZMod N => x.val % p) pat1 L1_raw hL1_raw_perm
  rcases list_nodup_toFinset_perm hL1'_P hL1_raw_nd with ⟨hL1'_nd, hL1'_fin⟩
  let L := L0' ++ L1'
  have hdj_L : ∀ z ∈ L0', z ∉ L1' := by
    intro z hz0 hz1
    have hz1' : z ∈ L1_raw := hL1'_P.subset hz1
    rcases List.mem_map.1 hz0 with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.1 hz1' with ⟨x1, hx1, heq⟩
    have hEq := hu_inj heq
    subst hEq
    exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx1)).2 (Finset.mem_filter.1 (Finset.mem_toList.1 hx0)).2
  have hL_nd : L.Nodup := List.nodup_append.2 ⟨hL0'_nd, hL1'_nd, fun a ha b hb hab => hdj_L a ha (hab ▸ hb)⟩
  have hL_fin : L.toFinset = A' := by
    ext z
    simp only [L, A', List.toFinset_append, Finset.mem_union, List.mem_toFinset, hL1'_fin,
      L0', L1_raw, L1, List.mem_map, Finset.mem_image, Finset.mem_toList, A0, A1, Finset.mem_filter]
    constructor
    · rintro (⟨x, ⟨hxA, _⟩, rfl⟩ | ⟨x, ⟨hxA, _⟩, rfl⟩) <;> exact ⟨x, hxA, rfl⟩
    · rintro ⟨x, hxA, rfl⟩
      by_cases hx0 : x.val % p = 0
      · exact Or.inl ⟨x, ⟨hxA, hx0⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hxA, hx0⟩, rfl⟩
  have hL_map : L.map (fun x => x.val % p) = List.replicate c0 0 ++ pat1 := by
    rw [List.map_append, hL0'_map, hL1'_map]
  rw [← hL_map] at hchk_pat
  exact checkElems_sound hN hp.pos dp hcap hA'_v hA'_inj2 (by omega) (by omega) L hL_nd hL_fin useD1 hchk_pat

private lemma crt_mul_mod_two {N p q : ℕ} (hN : 0 < N) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (dp : p ∣ N) (dq : q ∣ N) (u x : ZMod N) (s : ℕ)
    (hu_p : u.val % p = s) (hx_q : x.val % q = 0) :
    (u * x).val % (p * q) = (((s * ((x.val / q) % p)) % p) * q) % (p * q) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have dpq : p * q ∣ N := hcop.mul_dvd_of_dvd_of_dvd dp dq
  have hq_dvd_x : q ∣ x.val := Nat.dvd_iff_mod_eq_zero.2 hx_q
  have hx_eq : q * (x.val / q) = x.val := Nat.mul_div_cancel' hq_dvd_x
  have hmod_q : (u * x).val % q = ((((s * ((x.val / q) % p)) % p) * q) % (p * q)) % q := by
    rw [zmod_mul_val_mod hN hq.pos dq, hx_q, mul_zero, Nat.zero_mod,
      Nat.mod_mod_of_dvd _ (dvd_mul_left q p), Nat.mul_mod_left]
  have hmod_p : (u * x).val % p = ((((s * ((x.val / q) % p)) % p) * q) % (p * q)) % p := by
    rw [zmod_mul_val_mod hN hp.pos dp, hu_p, Nat.mod_mod_of_dvd _ (dvd_mul_right p q)]
    have hcast : ((s * (x.val % p) : ℕ) : ZMod p) = ((s * (x.val / q % p) % p * q : ℕ) : ZMod p) := by
      nth_rw 1 [← hx_eq]
      simp only [Nat.cast_mul, ZMod.natCast_mod]
      ring
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).1 hcast
  have hM : (u * x).val % (p * q) ≡ (((s * ((x.val / q) % p)) % p) * q) % (p * q) [MOD p * q] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    exact ⟨by change ((u * x).val % (p * q)) % p = _ % p; rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right p q)],
           by change ((u * x).val % (p * q)) % q = _ % q; rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left q p)]⟩
  change ((u * x).val % (p * q)) % (p * q) = ((((s * ((x.val / q) % p)) % p) * q) % (p * q)) % (p * q) at hM
  simpa only [Nat.mod_mod] using hM

private lemma checkKey2_sound {N p q c0 k1 k2 cap : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (dp : p ∣ N) (dq : q ∣ N)
    (hcap : N / (p * q) ≤ cap) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (hA7 : 7 ≤ #A) (hA9 : #A ≤ 9)
    (haxes : ∀ x ∈ A, x.val % p = 0 ∨ x.val % q = 0)
    (hc0 : #(A.filter fun x => x.val % p = 0 ∧ x.val % q = 0) = c0)
    (hk1 : #(A.filter fun x => x.val % p ≠ 0 ∧ x.val % q = 0) = k1) (hk1_pos : 1 ≤ k1)
    (hk2 : #(A.filter fun x => x.val % p = 0 ∧ x.val % q ≠ 0) = k2) (hk2_pos : 1 ≤ k2)
    (useD1 : Bool) (hchk : checkKey2 p q c0 k1 k2 cap useD1 = true) : False := by
  classical
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have dpq : p * q ∣ N := hcop.mul_dvd_of_dvd_of_dvd dp dq
  have hMpos : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  let A0 := A.filter (fun x => x.val % p = 0 ∧ x.val % q = 0)
  let A1 := A.filter (fun x => x.val % p ≠ 0 ∧ x.val % q = 0)
  let A2 := A.filter (fun x => x.val % p = 0 ∧ x.val % q ≠ 0)
  let L1 := A1.toList
  let L2 := A2.toList
  let v1 : ZMod N → ℕ := fun x => (x.val / q) % p
  let v2 : ZMod N → ℕ := fun x => (x.val / p) % q
  have hbd1 : ∀ v ∈ L1.map v1, 1 ≤ v ∧ v < p := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨x, hx, rfl⟩
    have hx1 := (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
    dsimp only [v1]
    refine ⟨?_, Nat.mod_lt _ hp.pos⟩
    by_contra h0
    have hd1 : p ∣ x.val / q := Nat.dvd_iff_mod_eq_zero.2 (by omega)
    have hx_eq : q * (x.val / q) = x.val := Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.2 hx1.2)
    exact hx1.1 (Nat.dvd_iff_mod_eq_zero.1 (hx_eq ▸ dvd_mul_of_dvd_right hd1 q))
  have hbd2 : ∀ v ∈ L2.map v2, 1 ≤ v ∧ v < q := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨x, hx, rfl⟩
    have hx2 := (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
    dsimp only [v2]
    refine ⟨?_, Nat.mod_lt _ hq.pos⟩
    by_contra h0
    have hd2 : q ∣ x.val / p := Nat.dvd_iff_mod_eq_zero.2 (by omega)
    have hx_eq : p * (x.val / p) = x.val := Nat.mul_div_cancel' (Nat.dvd_iff_mod_eq_zero.2 hx2.1)
    exact hx2.2 (Nat.dvd_iff_mod_eq_zero.1 (hx_eq ▸ dvd_mul_of_dvd_right hd2 p))
  obtain ⟨s1, hs1_1, hs1_p, hpat1_mem⟩ :=
    exists_mem_canonPats hp hk1_pos (L1.map v1) (by rw [List.length_map, Finset.length_toList, hk1]) hbd1
  obtain ⟨s2, hs2_1, hs2_q, hpat2_mem⟩ :=
    exists_mem_canonPats hq hk2_pos (L2.map v2) (by rw [List.length_map, Finset.length_toList, hk2]) hbd2
  obtain ⟨u1, hu1p, hu1_other⟩ := exists_unit_scale_one_prime hN hp dp hs1_1 hs1_p
  obtain ⟨u2, hu2q, hu2_other⟩ := exists_unit_scale_one_prime hN hq dq hs2_1 hs2_q
  let u : (ZMod N)ˣ := u1 * u2
  have hu_p : (u : ZMod N).val % p = s1 := by
    change ((u1 : ZMod N) * (u2 : ZMod N)).val % p = s1
    rw [zmod_mul_val_mod hN hp.pos dp, hu1p, hu2_other p hp dp hpq, mul_one, Nat.mod_eq_of_lt hs1_p]
  have hu_q : (u : ZMod N).val % q = s2 := by
    change ((u1 : ZMod N) * (u2 : ZMod N)).val % q = s2
    rw [zmod_mul_val_mod hN hq.pos dq, hu1_other q hq dq hpq.symm, hu2q, one_mul, Nat.mod_eq_of_lt hs2_q]
  let pat1 := sortList ((L1.map v1).map fun y => (s1 * y) % p)
  let pat2 := sortList ((L2.map v2).map fun y => (s2 * y) % q)
  have hchk_pat : checkElems (p * q) cap useD1
      (List.replicate c0 0 ++ pat1.map (fun v => (v * q) % (p * q)) ++
        pat2.map (fun v => (v * p) % (p * q))) = true := by
    unfold checkKey2 at hchk
    exact (List.all_eq_true.1 ((List.all_eq_true.1 hchk) pat1 hpat1_mem)) pat2 hpat2_mem
  let A' := A.image (fun x => (u : ZMod N) * x)
  have hu_inj : Function.Injective (fun x : ZMod N => (u : ZMod N) * x) :=
    fun x y h => u.isUnit.mul_left_cancel h
  have hA'_v : IsValidMod A' := isValidMod_mul_unit hv u
  have hA'_inj2 : Set.InjOn (fun x => 2 * x) (A' : Set (ZMod N)) := inj2_mul_unit hinj2 u
  have hA'_card : #A' = #A := Finset.card_image_of_injective A hu_inj
  let L0' := A0.toList.map (fun x => (u : ZMod N) * x)
  have hL0'_nd : L0'.Nodup := (Finset.nodup_toList A0).map hu_inj
  have hL0'_map : L0'.map (fun x => x.val % (p * q)) = List.replicate c0 0 := by
    apply List.eq_replicate_iff.2
    refine ⟨by rw [List.length_map, List.length_map, Finset.length_toList, hc0], ?_⟩
    intro v hv
    rcases List.mem_map.1 hv with ⟨y, hy, rfl⟩
    rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
    have hx0 := (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
    have hdp : p ∣ x.val := Nat.dvd_iff_mod_eq_zero.2 hx0.1
    have hdq : q ∣ x.val := Nat.dvd_iff_mod_eq_zero.2 hx0.2
    have hdpq : p * q ∣ x.val := hcop.mul_dvd_of_dvd_of_dvd hdp hdq
    rw [zmod_mul_val_mod hN hMpos dpq, Nat.dvd_iff_mod_eq_zero.1 hdpq, mul_zero, Nat.zero_mod]
  let L1_raw := L1.map (fun x => (u : ZMod N) * x)
  have hL1_raw_nd : L1_raw.Nodup := (Finset.nodup_toList A1).map hu_inj
  have hL1_raw_perm : (L1_raw.map fun x => x.val % (p * q)).Perm (pat1.map fun v => (v * q) % (p * q)) := by
    have hEq : L1_raw.map (fun x => x.val % (p * q)) =
        ((L1.map v1).map fun y => (s1 * y) % p).map (fun v => (v * q) % (p * q)) := by
      rw [List.map_map, List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      dsimp only [Function.comp, v1]
      exact crt_mul_mod_two hN hp hq hpq dp dq (u : ZMod N) x s1 hu_p
        (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2.2
    rw [hEq]
    exact ((sortList_perm _).symm).map _
  obtain ⟨L1', hL1'_P, hL1'_map⟩ :=
    exists_perm_map_eq (fun x : ZMod N => x.val % (p * q)) (pat1.map fun v => (v * q) % (p * q)) L1_raw hL1_raw_perm
  rcases list_nodup_toFinset_perm hL1'_P hL1_raw_nd with ⟨hL1'_nd, hL1'_fin⟩
  let L2_raw := L2.map (fun x => (u : ZMod N) * x)
  have hL2_raw_nd : L2_raw.Nodup := (Finset.nodup_toList A2).map hu_inj
  have hL2_raw_perm : (L2_raw.map fun x => x.val % (p * q)).Perm (pat2.map fun v => (v * p) % (p * q)) := by
    have hEq : L2_raw.map (fun x => x.val % (p * q)) =
        ((L2.map v2).map fun y => (s2 * y) % q).map (fun v => (v * p) % (p * q)) := by
      rw [List.map_map, List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      dsimp only [Function.comp, v2]
      have h := crt_mul_mod_two hN hq hp hpq.symm dq dp (u : ZMod N) x s2 hu_q
        (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2.1
      rwa [mul_comm q p] at h
    rw [hEq]
    exact ((sortList_perm _).symm).map _
  obtain ⟨L2', hL2'_P, hL2'_map⟩ :=
    exists_perm_map_eq (fun x : ZMod N => x.val % (p * q)) (pat2.map fun v => (v * p) % (p * q)) L2_raw hL2_raw_perm
  rcases list_nodup_toFinset_perm hL2'_P hL2_raw_nd with ⟨hL2'_nd, hL2'_fin⟩
  let L := L0' ++ L1' ++ L2'
  have hdj01 : ∀ z ∈ L0', z ∉ L1' := by
    intro z hz0 hz1
    rcases List.mem_map.1 hz0 with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.1 (hL1'_P.subset hz1) with ⟨x1, hx1, heq⟩
    have hEq := hu_inj heq; subst hEq
    exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx1)).2.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hx0)).2.1
  have hdj02 : ∀ z ∈ L0', z ∉ L2' := by
    intro z hz0 hz2
    rcases List.mem_map.1 hz0 with ⟨x0, hx0, rfl⟩
    rcases List.mem_map.1 (hL2'_P.subset hz2) with ⟨x2, hx2, heq⟩
    have hEq := hu_inj heq; subst hEq
    exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx2)).2.2 (Finset.mem_filter.1 (Finset.mem_toList.1 hx0)).2.2
  have hdj12 : ∀ z ∈ L1', z ∉ L2' := by
    intro z hz1 hz2
    rcases List.mem_map.1 (hL1'_P.subset hz1) with ⟨x1, hx1, rfl⟩
    rcases List.mem_map.1 (hL2'_P.subset hz2) with ⟨x2, hx2, heq⟩
    have hEq := hu_inj heq; subst hEq
    exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx1)).2.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hx2)).2.1
  have hL01_nd : (L0' ++ L1').Nodup :=
    List.nodup_append.2 ⟨hL0'_nd, hL1'_nd, fun a ha b hb hab => hdj01 a ha (hab ▸ hb)⟩
  have hL_nd : L.Nodup := List.nodup_append.2 ⟨hL01_nd, hL2'_nd, fun a ha b hb hab => by
    rcases List.mem_append.1 ha with hz0 | hz1
    · exact hdj02 a hz0 (hab ▸ hb)
    · exact hdj12 a hz1 (hab ▸ hb)⟩
  have hL_fin : L.toFinset = A' := by
    ext z
    simp only [L, A', List.toFinset_append, Finset.mem_union, List.mem_toFinset, hL1'_fin, hL2'_fin,
      L0', L1_raw, L2_raw, L1, L2, List.mem_map, Finset.mem_image, Finset.mem_toList, A0, A1, A2, Finset.mem_filter]
    constructor
    · rintro ((⟨x, ⟨hxA, _⟩, rfl⟩ | ⟨x, ⟨hxA, _⟩, rfl⟩) | ⟨x, ⟨hxA, _⟩, rfl⟩) <;> exact ⟨x, hxA, rfl⟩
    · rintro ⟨x, hxA, rfl⟩
      rcases haxes x hxA with hxp | hxq
      · by_cases hxq' : x.val % q = 0
        · exact Or.inl (Or.inl ⟨x, ⟨hxA, hxp, hxq'⟩, rfl⟩)
        · exact Or.inr ⟨x, ⟨hxA, hxp, hxq'⟩, rfl⟩
      · by_cases hxp' : x.val % p = 0
        · exact Or.inl (Or.inl ⟨x, ⟨hxA, hxp', hxq⟩, rfl⟩)
        · exact Or.inl (Or.inr ⟨x, ⟨hxA, hxp', hxq⟩, rfl⟩)
  have hL_map : L.map (fun x => x.val % (p * q)) =
      List.replicate c0 0 ++ pat1.map (fun v => (v * q) % (p * q)) ++
        pat2.map (fun v => (v * p) % (p * q)) := by
    rw [List.map_append, List.map_append, hL0'_map, hL1'_map, hL2'_map]
  rw [← hL_map] at hchk_pat
  exact checkElems_sound hN hMpos dpq hcap hA'_v hA'_inj2 (by omega) (by omega) L hL_nd hL_fin useD1 hchk_pat

private lemma crt_mul_mod_three {N p q r : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (dp : p ∣ N) (dq : q ∣ N) (dr : r ∣ N) (u x : ZMod N) (s : ℕ)
    (hu_p : u.val % p = s) (hx_q : x.val % q = 0) (hx_r : x.val % r = 0) :
    (u * x).val % (p * q * r) = (((s * ((x.val / (q * r)) % p)) % p) * (q * r)) % (p * q * r) := by
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have cpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).2 hpr
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 hqr
  have cp_qr : Nat.Coprime p (q * r) := cpq.mul_right cpr
  have dqr : q * r ∣ N := cqr.mul_dvd_of_dvd_of_dvd dq dr
  have dpqr : p * (q * r) ∣ N := cp_qr.mul_dvd_of_dvd_of_dvd dp dqr
  have hqr_dvd_x : q * r ∣ x.val :=
    cqr.mul_dvd_of_dvd_of_dvd (Nat.dvd_iff_mod_eq_zero.2 hx_q) (Nat.dvd_iff_mod_eq_zero.2 hx_r)
  have hx_eq : (q * r) * (x.val / (q * r)) = x.val := Nat.mul_div_cancel' hqr_dvd_x
  have hqr_pos : 0 < q * r := Nat.mul_pos hq.pos hr.pos
  have hmod_qr : (u * x).val % (q * r) = ((((s * ((x.val / (q * r)) % p)) % p) * (q * r)) % (p * (q * r))) % (q * r) := by
    rw [zmod_mul_val_mod hN hqr_pos dqr, Nat.dvd_iff_mod_eq_zero.1 hqr_dvd_x, mul_zero, Nat.zero_mod,
      Nat.mod_mod_of_dvd _ (dvd_mul_left (q * r) p), Nat.mul_mod_left]
  have hmod_p : (u * x).val % p = ((((s * ((x.val / (q * r)) % p)) % p) * (q * r)) % (p * (q * r))) % p := by
    rw [zmod_mul_val_mod hN hp.pos dp, hu_p, Nat.mod_mod_of_dvd _ (dvd_mul_right p (q * r))]
    have hcast : ((s * (x.val % p) : ℕ) : ZMod p) = ((s * (x.val / (q * r) % p) % p * (q * r) : ℕ) : ZMod p) := by
      nth_rw 1 [← hx_eq]
      simp only [Nat.cast_mul, ZMod.natCast_mod]
      ring
    exact (ZMod.natCast_eq_natCast_iff' _ _ p).1 hcast
  have hM : (u * x).val % (p * (q * r)) ≡
      (((s * ((x.val / (q * r)) % p)) % p) * (q * r)) % (p * (q * r)) [MOD p * (q * r)] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul cp_qr]
    exact ⟨by change ((u * x).val % (p * (q * r))) % p = _ % p; rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right p (q * r))],
           by change ((u * x).val % (p * (q * r))) % (q * r) = _ % (q * r); rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left (q * r) p)]⟩
  change ((u * x).val % (p * (q * r))) % (p * (q * r)) =
    ((((s * ((x.val / (q * r)) % p)) % p) * (q * r)) % (p * (q * r))) % (p * (q * r)) at hM
  rw [Nat.mod_mod, Nat.mod_mod] at hM
  rwa [mul_assoc p q r]

private lemma checkKey3_sound {N p q r c0 k1 k2 k3 cap : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (dp : p ∣ N) (dq : q ∣ N) (dr : r ∣ N)
    (hcap : N / (p * q * r) ≤ cap) {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (hA7 : 7 ≤ #A) (hA9 : #A ≤ 9)
    (haxes : ∀ x ∈ A, (x.val % p = 0 ∧ x.val % q = 0) ∨
      (x.val % p = 0 ∧ x.val % r = 0) ∨ (x.val % q = 0 ∧ x.val % r = 0))
    (hc0 : #(A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r = 0) = c0)
    (hk1 : #(A.filter fun x => x.val % p ≠ 0 ∧ x.val % q = 0 ∧ x.val % r = 0) = k1) (hk1_pos : 1 ≤ k1)
    (hk2 : #(A.filter fun x => x.val % p = 0 ∧ x.val % q ≠ 0 ∧ x.val % r = 0) = k2) (hk2_pos : 1 ≤ k2)
    (hk3 : #(A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r ≠ 0) = k3) (hk3_pos : 1 ≤ k3)
    (useD1 : Bool) (hchk : checkKey3 p q r c0 k1 k2 k3 cap useD1 = true) : False := by
  classical
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have cpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).2 hpr
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 hqr
  have dpq : p * q ∣ N := cpq.mul_dvd_of_dvd_of_dvd dp dq
  have dpqr : p * q * r ∣ N := (cpr.mul_left cqr).mul_dvd_of_dvd_of_dvd dpq dr
  have hMpos : 0 < p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  let A0 := A.filter (fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r = 0)
  let A1 := A.filter (fun x => x.val % p ≠ 0 ∧ x.val % q = 0 ∧ x.val % r = 0)
  let A2 := A.filter (fun x => x.val % p = 0 ∧ x.val % q ≠ 0 ∧ x.val % r = 0)
  let A3 := A.filter (fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r ≠ 0)
  let L1 := A1.toList; let L2 := A2.toList; let L3 := A3.toList
  let v1 : ZMod N → ℕ := fun x => (x.val / (q * r)) % p
  let v2 : ZMod N → ℕ := fun x => (x.val / (p * r)) % q
  let v3 : ZMod N → ℕ := fun x => (x.val / (p * q)) % r
  have hbd_axis : ∀ {s t1 t2 : ℕ} (hs : s.Prime) (ht1 : t1.Prime) (ht2 : t2.Prime)
      (h12 : t1 ≠ t2) (x : ZMod N),
      x.val % s ≠ 0 → x.val % t1 = 0 → x.val % t2 = 0 →
      1 ≤ (x.val / (t1 * t2)) % s ∧ (x.val / (t1 * t2)) % s < s := by
    intro s t1 t2 hs ht1 ht2 h12 x hxs hxt1 hxt2
    refine ⟨?_, Nat.mod_lt _ hs.pos⟩
    by_contra h0
    have hd1 : s ∣ x.val / (t1 * t2) := Nat.dvd_iff_mod_eq_zero.2 (by omega)
    have hdt : t1 * t2 ∣ x.val :=
      ((Nat.coprime_primes ht1 ht2).2 h12).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_iff_mod_eq_zero.2 hxt1) (Nat.dvd_iff_mod_eq_zero.2 hxt2)
    have hxeq := Nat.mul_div_cancel' hdt
    exact hxs (Nat.dvd_iff_mod_eq_zero.1 (hxeq ▸ dvd_mul_of_dvd_right hd1 (t1 * t2)))
  have hbd1 : ∀ v ∈ L1.map v1, 1 ≤ v ∧ v < p := by
    intro v hv; rcases List.mem_map.1 hv with ⟨x, hx, rfl⟩
    have h := (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
    exact hbd_axis hp hq hr hqr x h.1 h.2.1 h.2.2
  have hbd2 : ∀ v ∈ L2.map v2, 1 ≤ v ∧ v < q := by
    intro v hv; rcases List.mem_map.1 hv with ⟨x, hx, rfl⟩
    have h := (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
    exact hbd_axis hq hp hr hpr x h.2.1 h.1 h.2.2
  have hbd3 : ∀ v ∈ L3.map v3, 1 ≤ v ∧ v < r := by
    intro v hv; rcases List.mem_map.1 hv with ⟨x, hx, rfl⟩
    have h := (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
    exact hbd_axis hr hp hq hpq x h.2.2 h.1 h.2.1
  obtain ⟨s1, hs1_1, hs1_p, hpat1_mem⟩ :=
    exists_mem_canonPats hp hk1_pos (L1.map v1) (by rw [List.length_map, Finset.length_toList, hk1]) hbd1
  obtain ⟨s2, hs2_1, hs2_q, hpat2_mem⟩ :=
    exists_mem_canonPats hq hk2_pos (L2.map v2) (by rw [List.length_map, Finset.length_toList, hk2]) hbd2
  obtain ⟨s3, hs3_1, hs3_r, hpat3_mem⟩ :=
    exists_mem_canonPats hr hk3_pos (L3.map v3) (by rw [List.length_map, Finset.length_toList, hk3]) hbd3
  obtain ⟨u1, hu1p, hu1_other⟩ := exists_unit_scale_one_prime hN hp dp hs1_1 hs1_p
  obtain ⟨u2, hu2q, hu2_other⟩ := exists_unit_scale_one_prime hN hq dq hs2_1 hs2_q
  obtain ⟨u3, hu3r, hu3_other⟩ := exists_unit_scale_one_prime hN hr dr hs3_1 hs3_r
  let u : (ZMod N)ˣ := u1 * u2 * u3
  have hu_p : (u : ZMod N).val % p = s1 := by
    change ((u1 : ZMod N) * (u2 : ZMod N) * (u3 : ZMod N)).val % p = s1
    rw [zmod_mul_val_mod hN hp.pos dp, zmod_mul_val_mod hN hp.pos dp,
      hu1p, hu2_other p hp dp hpq, hu3_other p hp dp hpr, mul_one, mul_one,
      Nat.mod_mod, Nat.mod_eq_of_lt hs1_p]
  have hu_q : (u : ZMod N).val % q = s2 := by
    change ((u1 : ZMod N) * (u2 : ZMod N) * (u3 : ZMod N)).val % q = s2
    rw [zmod_mul_val_mod hN hq.pos dq, zmod_mul_val_mod hN hq.pos dq,
      hu1_other q hq dq hpq.symm, hu2q, hu3_other q hq dq hqr, one_mul, mul_one,
      Nat.mod_mod, Nat.mod_eq_of_lt hs2_q]
  have hu_r : (u : ZMod N).val % r = s3 := by
    change ((u1 : ZMod N) * (u2 : ZMod N) * (u3 : ZMod N)).val % r = s3
    rw [zmod_mul_val_mod hN hr.pos dr, zmod_mul_val_mod hN hr.pos dr,
      hu1_other r hr dr hpr.symm, hu2_other r hr dr hqr.symm, hu3r, mul_one,
      Nat.mod_eq_of_lt hr.one_lt, one_mul, Nat.mod_eq_of_lt hs3_r]
  let pat1 := sortList ((L1.map v1).map fun y => (s1 * y) % p)
  let pat2 := sortList ((L2.map v2).map fun y => (s2 * y) % q)
  let pat3 := sortList ((L3.map v3).map fun y => (s3 * y) % r)
  let M := p * q * r
  have hchk_pat : checkElems M cap useD1
      (List.replicate c0 0
        ++ pat1.map (fun v => (v * (q * r)) % M)
        ++ pat2.map (fun v => (v * (p * r)) % M)
        ++ pat3.map (fun v => (v * (p * q)) % M)) = true := by
    unfold checkKey3 at hchk
    exact (List.all_eq_true.1 ((List.all_eq_true.1 ((List.all_eq_true.1 hchk) pat1 hpat1_mem)) pat2 hpat2_mem)) pat3 hpat3_mem
  let A' := A.image (fun x => (u : ZMod N) * x)
  have hu_inj : Function.Injective (fun x : ZMod N => (u : ZMod N) * x) :=
    fun x y h => u.isUnit.mul_left_cancel h
  have hA'_v : IsValidMod A' := isValidMod_mul_unit hv u
  have hA'_inj2 : Set.InjOn (fun x => 2 * x) (A' : Set (ZMod N)) := inj2_mul_unit hinj2 u
  have hA'_card : #A' = #A := Finset.card_image_of_injective A hu_inj
  let L0' := A0.toList.map (fun x => (u : ZMod N) * x)
  have hL0'_nd : L0'.Nodup := (Finset.nodup_toList A0).map hu_inj
  have hL0'_map : L0'.map (fun x => x.val % M) = List.replicate c0 0 := by
    apply List.eq_replicate_iff.2
    refine ⟨by rw [List.length_map, List.length_map, Finset.length_toList, hc0], ?_⟩
    intro v hv
    rcases List.mem_map.1 hv with ⟨y, hy, rfl⟩
    rcases List.mem_map.1 hy with ⟨x, hx, rfl⟩
    have hx0 := (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
    have hd_x : M ∣ x.val :=
      (cpr.mul_left cqr).mul_dvd_of_dvd_of_dvd
        (cpq.mul_dvd_of_dvd_of_dvd (Nat.dvd_iff_mod_eq_zero.2 hx0.1) (Nat.dvd_iff_mod_eq_zero.2 hx0.2.1))
        (Nat.dvd_iff_mod_eq_zero.2 hx0.2.2)
    rw [zmod_mul_val_mod hN hMpos dpqr, Nat.dvd_iff_mod_eq_zero.1 hd_x, mul_zero, Nat.zero_mod]
  let L1_raw := L1.map (fun x => (u : ZMod N) * x)
  have hL1_raw_nd : L1_raw.Nodup := (Finset.nodup_toList A1).map hu_inj
  have hL1_raw_perm : (L1_raw.map fun x => x.val % M).Perm (pat1.map fun v => (v * (q * r)) % M) := by
    have hEq : L1_raw.map (fun x => x.val % M) =
        ((L1.map v1).map fun y => (s1 * y) % p).map (fun v => (v * (q * r)) % M) := by
      rw [List.map_map, List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      dsimp only [Function.comp, v1, M]
      have h := (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
      exact crt_mul_mod_three hN hp hq hr hpq hpr hqr dp dq dr (u : ZMod N) x s1 hu_p h.2.1 h.2.2
    rw [hEq]; exact ((sortList_perm _).symm).map _
  obtain ⟨L1', hL1'_P, hL1'_map⟩ :=
    exists_perm_map_eq (fun x : ZMod N => x.val % M) (pat1.map fun v => (v * (q * r)) % M) L1_raw hL1_raw_perm
  rcases list_nodup_toFinset_perm hL1'_P hL1_raw_nd with ⟨hL1'_nd, hL1'_fin⟩
  let L2_raw := L2.map (fun x => (u : ZMod N) * x)
  have hL2_raw_nd : L2_raw.Nodup := (Finset.nodup_toList A2).map hu_inj
  have hL2_raw_perm : (L2_raw.map fun x => x.val % M).Perm (pat2.map fun v => (v * (p * r)) % M) := by
    have hEq : L2_raw.map (fun x => x.val % M) =
        ((L2.map v2).map fun y => (s2 * y) % q).map (fun v => (v * (p * r)) % M) := by
      rw [List.map_map, List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      dsimp only [Function.comp, v2, M]
      have h := (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
      have h3 := crt_mul_mod_three hN hq hp hr hpq.symm hqr hpr dq dp dr (u : ZMod N) x s2 hu_q h.1 h.2.2
      rwa [show q * p * r = p * q * r by ring] at h3
    rw [hEq]; exact ((sortList_perm _).symm).map _
  obtain ⟨L2', hL2'_P, hL2'_map⟩ :=
    exists_perm_map_eq (fun x : ZMod N => x.val % M) (pat2.map fun v => (v * (p * r)) % M) L2_raw hL2_raw_perm
  rcases list_nodup_toFinset_perm hL2'_P hL2_raw_nd with ⟨hL2'_nd, hL2'_fin⟩
  let L3_raw := L3.map (fun x => (u : ZMod N) * x)
  have hL3_raw_nd : L3_raw.Nodup := (Finset.nodup_toList A3).map hu_inj
  have hL3_raw_perm : (L3_raw.map fun x => x.val % M).Perm (pat3.map fun v => (v * (p * q)) % M) := by
    have hEq : L3_raw.map (fun x => x.val % M) =
        ((L3.map v3).map fun y => (s3 * y) % r).map (fun v => (v * (p * q)) % M) := by
      rw [List.map_map, List.map_map, List.map_map]
      refine List.map_congr_left fun x hx => ?_
      dsimp only [Function.comp, v3, M]
      have h := (Finset.mem_filter.1 (Finset.mem_toList.1 hx)).2
      have h3 := crt_mul_mod_three hN hr hp hq hpr.symm hqr.symm hpq dr dp dq (u : ZMod N) x s3 hu_r h.1 h.2.1
      rwa [show r * p * q = p * q * r by ring] at h3
    rw [hEq]; exact ((sortList_perm _).symm).map _
  obtain ⟨L3', hL3'_P, hL3'_map⟩ :=
    exists_perm_map_eq (fun x : ZMod N => x.val % M) (pat3.map fun v => (v * (p * q)) % M) L3_raw hL3_raw_perm
  rcases list_nodup_toFinset_perm hL3'_P hL3_raw_nd with ⟨hL3'_nd, hL3'_fin⟩
  let L := L0' ++ L1' ++ L2' ++ L3'
  have hdj : ∀ z, ¬ (z ∈ L0' ∧ z ∈ L1') ∧ ¬ (z ∈ L0' ∧ z ∈ L2') ∧ ¬ (z ∈ L0' ∧ z ∈ L3') ∧
      ¬ (z ∈ L1' ∧ z ∈ L2') ∧ ¬ (z ∈ L1' ∧ z ∈ L3') ∧ ¬ (z ∈ L2' ∧ z ∈ L3') := by
    intro z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨h0, h1⟩; rcases List.mem_map.1 h0 with ⟨x0, hx0, rfl⟩
      rcases List.mem_map.1 (hL1'_P.subset h1) with ⟨x1, hx1, heq⟩; have hEq := hu_inj heq; subst hEq
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx1)).2.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hx0)).2.1
    · rintro ⟨h0, h2⟩; rcases List.mem_map.1 h0 with ⟨x0, hx0, rfl⟩
      rcases List.mem_map.1 (hL2'_P.subset h2) with ⟨x2, hx2, heq⟩; have hEq := hu_inj heq; subst hEq
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx2)).2.2.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hx0)).2.2.1
    · rintro ⟨h0, h3⟩; rcases List.mem_map.1 h0 with ⟨x0, hx0, rfl⟩
      rcases List.mem_map.1 (hL3'_P.subset h3) with ⟨x3, hx3, heq⟩; have hEq := hu_inj heq; subst hEq
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx3)).2.2.2 (Finset.mem_filter.1 (Finset.mem_toList.1 hx0)).2.2.2
    · rintro ⟨h1, h2⟩; rcases List.mem_map.1 (hL1'_P.subset h1) with ⟨x1, hx1, rfl⟩
      rcases List.mem_map.1 (hL2'_P.subset h2) with ⟨x2, hx2, heq⟩; have hEq := hu_inj heq; subst hEq
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx1)).2.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hx2)).2.1
    · rintro ⟨h1, h3⟩; rcases List.mem_map.1 (hL1'_P.subset h1) with ⟨x1, hx1, rfl⟩
      rcases List.mem_map.1 (hL3'_P.subset h3) with ⟨x3, hx3, heq⟩; have hEq := hu_inj heq; subst hEq
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx1)).2.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hx3)).2.1
    · rintro ⟨h2, h3⟩; rcases List.mem_map.1 (hL2'_P.subset h2) with ⟨x2, hx2, rfl⟩
      rcases List.mem_map.1 (hL3'_P.subset h3) with ⟨x3, hx3, heq⟩; have hEq := hu_inj heq; subst hEq
      exact (Finset.mem_filter.1 (Finset.mem_toList.1 hx2)).2.2.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hx3)).2.2.1
  have hL01_nd : (L0' ++ L1').Nodup :=
    List.nodup_append.2 ⟨hL0'_nd, hL1'_nd, fun a ha b hb hab => (hdj a).1 ⟨ha, hab ▸ hb⟩⟩
  have hL012_nd : (L0' ++ L1' ++ L2').Nodup :=
    List.nodup_append.2 ⟨hL01_nd, hL2'_nd, fun a ha b hb hab => by
      rcases List.mem_append.1 ha with h0 | h1
      · exact (hdj a).2.1 ⟨h0, hab ▸ hb⟩
      · exact (hdj a).2.2.2.1 ⟨h1, hab ▸ hb⟩⟩
  have hL_nd : L.Nodup :=
    List.nodup_append.2 ⟨hL012_nd, hL3'_nd, fun a ha b hb hab => by
      rcases List.mem_append.1 ha with h01 | h2
      · rcases List.mem_append.1 h01 with h0 | h1
        · exact (hdj a).2.2.1 ⟨h0, hab ▸ hb⟩
        · exact (hdj a).2.2.2.2.1 ⟨h1, hab ▸ hb⟩
      · exact (hdj a).2.2.2.2.2 ⟨h2, hab ▸ hb⟩⟩
  have hL_fin : L.toFinset = A' := by
    ext z
    simp only [L, A', List.toFinset_append, Finset.mem_union, List.mem_toFinset,
      hL1'_fin, hL2'_fin, hL3'_fin, L0', L1_raw, L2_raw, L3_raw, L1, L2, L3, List.mem_map,
      Finset.mem_image, Finset.mem_toList, A0, A1, A2, A3, Finset.mem_filter]
    constructor
    · rintro (((⟨x, ⟨hxA, _⟩, rfl⟩ | ⟨x, ⟨hxA, _⟩, rfl⟩) | ⟨x, ⟨hxA, _⟩, rfl⟩) | ⟨x, ⟨hxA, _⟩, rfl⟩) <;>
        exact ⟨x, hxA, rfl⟩
    · rintro ⟨x, hxA, rfl⟩
      rcases haxes x hxA with ⟨hxp, hxq⟩ | ⟨hxp, hxr⟩ | ⟨hxq, hxr⟩
      · by_cases hxr : x.val % r = 0
        · exact Or.inl (Or.inl (Or.inl ⟨x, ⟨hxA, hxp, hxq, hxr⟩, rfl⟩))
        · exact Or.inr ⟨x, ⟨hxA, hxp, hxq, hxr⟩, rfl⟩
      · by_cases hxq : x.val % q = 0
        · exact Or.inl (Or.inl (Or.inl ⟨x, ⟨hxA, hxp, hxq, hxr⟩, rfl⟩))
        · exact Or.inl (Or.inr ⟨x, ⟨hxA, hxp, hxq, hxr⟩, rfl⟩)
      · by_cases hxp : x.val % p = 0
        · exact Or.inl (Or.inl (Or.inl ⟨x, ⟨hxA, hxp, hxq, hxr⟩, rfl⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨x, ⟨hxA, hxp, hxq, hxr⟩, rfl⟩))
  have hL_map : L.map (fun x => x.val % M) =
      List.replicate c0 0
        ++ pat1.map (fun v => (v * (q * r)) % M)
        ++ pat2.map (fun v => (v * (p * r)) % M)
        ++ pat3.map (fun v => (v * (p * q)) % M) := by
    rw [List.map_append, List.map_append, List.map_append, hL0'_map, hL1'_map, hL2'_map, hL3'_map]
  rw [← hL_map] at hchk_pat
  exact checkElems_sound hN hMpos dpqr hcap hA'_v hA'_inj2 (by omega) (by omega) L hL_nd hL_fin useD1 hchk_pat

end BitPackedPackingKernel

section SpecialTwoAxisLemmas

private def isPrimeAux (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false else isPrimeAux n 2 n

private lemma isPrimeAux_iff (n d fuel : ℕ) :
    isPrimeAux n d fuel = true ↔
      ∀ m, d ≤ m → m < d + fuel → m * m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [isPrimeAux, true_iff]
    intro m hm1 hm2; omega
  | succ fuel ih =>
    simp only [isPrimeAux]
    split_ifs with hgt hdvd
    · simp only [true_iff]
      intro m hm1 _ hmsq
      have : d * d ≤ m * m := Nat.mul_le_mul hm1 hm1
      omega
    · simp only [false_iff, not_forall, Classical.not_not]
      have hd : d ∣ n := Nat.dvd_iff_mod_eq_zero.2 (beq_iff_eq.1 hdvd)
      exact ⟨d, le_rfl, by omega, by omega, hd⟩
    · rw [ih (d + 1)]
      have hnd : ¬ d ∣ n := fun h => hdvd (beq_iff_eq.2 (Nat.dvd_iff_mod_eq_zero.1 h))
      constructor
      · intro h m hm1 hm2 hmsq
        by_cases hmd : m = d
        · subst hmd; exact hnd
        · exact h m (by omega) (by omega) hmsq
      · intro h m hm1 hm2 hmsq
        exact h m (by omega) (by omega) hmsq

private lemma isPrimeBool_iff (n : ℕ) : isPrimeBool n = true ↔ n.Prime := by
  unfold isPrimeBool
  split_ifs with hlt
  · simp only [false_iff]
    intro hp; have := hp.two_le; omega
  · rw [isPrimeAux_iff, Nat.prime_def_lt']
    constructor
    · intro h
      refine ⟨by omega, fun m hm2 hmlt hd => ?_⟩
      let k := n / m
      have hmk : m * k = n := Nat.mul_div_cancel' hd
      have hk_dvd : k ∣ n := ⟨m, by rw [mul_comm, hmk]⟩
      have hk2 : 2 ≤ k := by
        by_contra hk
        have hkle : k ≤ 1 := by omega
        nlinarith
      have hklt : k < n := by nlinarith
      by_cases hmsq : m * m ≤ n
      · exact h m hm2 (by omega) hmsq hd
      · have hksq : k * k ≤ n := by nlinarith
        exact h k hk2 (by omega) hksq hk_dvd
    · intro ⟨_, hlt'⟩ m hm2 _ hmsq hd
      have hmlt : m < n := by nlinarith
      exact hlt' m hm2 hmlt hd

private def smallPrimeFactors (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter (fun p => (n % p == 0) && isPrimeBool p)

private lemma mem_smallPrimeFactors {N p : ℕ} (hN : 0 < N) :
    p ∈ smallPrimeFactors N ↔ p ∈ N.primeFactors := by
  simp only [smallPrimeFactors, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    isPrimeBool_iff, Nat.mem_primeFactors]
  constructor
  · rintro ⟨_, hmod, hp⟩
    exact ⟨hp, Nat.dvd_iff_mod_eq_zero.2 hmod, by omega⟩
  · rintro ⟨hp, hd, _⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hN hd), Nat.dvd_iff_mod_eq_zero.1 hd, hp⟩

private lemma smallPrimeFactors_pairwise_lt (N : ℕ) :
    (smallPrimeFactors N).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

private lemma smallPrimeFactors_eq_three {N p q r : ℕ} (hN : 0 < N)
    (hpq : p < q) (hqr : q < r) (hset : N.primeFactors = {p, q, r}) :
    smallPrimeFactors N = [p, q, r] := by
  have hpw := smallPrimeFactors_pairwise_lt N
  have hnodup : (smallPrimeFactors N).Nodup := hpw.imp (fun h => ne_of_lt h)
  have hmem : ∀ x, x ∈ smallPrimeFactors N ↔ x = p ∨ x = q ∨ x = r := by
    intro x
    rw [mem_smallPrimeFactors hN, hset]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hfin : (smallPrimeFactors N).toFinset = {p, q, r} := by
    ext x
    rw [List.mem_toFinset, hmem]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hlen : (smallPrimeFactors N).length = 3 := by
    rw [← List.toFinset_card_of_nodup hnodup, hfin, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp; omega
    · simp; omega
  match hL : smallPrimeFactors N with
  | [a, b, c] =>
    rw [hL] at hpw hmem
    have hab : a < b := (List.pairwise_cons.1 hpw).1 b (by simp)
    have hbc : b < c := (List.pairwise_cons.1 (List.pairwise_cons.1 hpw).2).1 c (by simp)
    have ha := (hmem a).1 (by simp)
    have hb := (hmem b).1 (by simp)
    have hc := (hmem c).1 (by simp)
    have hp_in := (hmem p).2 (Or.inl rfl)
    have hq_in := (hmem q).2 (Or.inr (Or.inl rfl))
    have hr_in := (hmem r).2 (Or.inr (Or.inr rfl))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_in hq_in hr_in
    have h1 : a = p := by omega
    have h2 : b = q := by omega
    have h3 : c = r := by omega
    subst h1; subst h2; subst h3; rfl
  | [] => rw [hL] at hlen; simp at hlen
  | [_] => rw [hL] at hlen; simp at hlen
  | [_, _] => rw [hL] at hlen; simp at hlen
  | _ :: _ :: _ :: _ :: _ => rw [hL] at hlen; simp at hlen

private lemma descent_preserves_axes {M q r k : ℕ} (hM : 0 < M)
    (hq : q.Prime) (hr : r.Prime) (hq_odd : q % 2 = 1) (hr_odd : r % 2 = 1)
    (dq : q ∣ M) (dr : r ∣ M)
    {A : Finset (ZMod (2 * M))} (hv : IsValidMod A) (hcard : #A = k)
    (hk5 : 5 ≤ k) (hk8 : k ≤ 8) (hsmall : 2 * M < balAfBound k)
    (haxes : ∀ x ∈ A, x.val % q = 0 ∨ x.val % r = 0) :
    ∃ A' : Finset (ZMod M), #A' = k - 1 ∧ IsValidMod A' ∧
      ∀ y ∈ A', y.val % q = 0 ∨ y.val % r = 0 := by
  let _ : NeZero M := ⟨by omega⟩
  let _ : NeZero (2 * M) := ⟨by omega⟩
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_two_left).2 (Nat.odd_iff.2 hq_odd)
  have hcop2r : Nat.Coprime 2 r := (Nat.coprime_two_left).2 (Nat.odd_iff.2 hr_odd)
  by_cases hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod (2 * M)))
  · have hunb : #(A.filter fun a => a.val % 2 = 0) ≤ 1 ∨
        #(A.filter fun a => a.val % 2 = 1) ≤ 1 := by
      by_contra h
      have hbal : 2 ≤ #(A.filter fun a => a.val % 2 = 0) ∧
          2 ≤ #(A.filter fun a => a.val % 2 = 1) := by omega
      have := bal_af_lower_bound hM hv hinj2 hbal.1 hbal.2 hcard hk5 hk8
      omega
    have ht_odd : (q * r) % 2 = 1 := by rw [Nat.mul_mod, hq_odd, hr_odd]
    obtain ⟨A', hA'c, hA'v, _, hA'orig⟩ :=
      unbalanced_descent_shift hM hv (q * r) ht_odd hunb
    refine ⟨A', by omega, hA'v, ?_⟩
    intro y hy
    rcases hA'orig y hy with ⟨x, hxA, ⟨rfl, hx2⟩ | ⟨rfl, hxt2⟩⟩
    · have hval : (divMap 2 M x).val = x.val / 2 := divMap_val (by omega) hM rfl x
      have hx_eq : 2 * (x.val / 2) = x.val := Nat.mul_div_cancel' hx2
      rw [hval]
      rcases haxes x hxA with hxq | hxr
      · left
        have hdq' : q ∣ 2 * (x.val / 2) := hx_eq.symm ▸ Nat.dvd_iff_mod_eq_zero.2 hxq
        exact Nat.dvd_iff_mod_eq_zero.1 (hcop2q.symm.dvd_of_dvd_mul_left hdq')
      · right
        have hdr' : r ∣ 2 * (x.val / 2) := hx_eq.symm ▸ Nat.dvd_iff_mod_eq_zero.2 hxr
        exact Nat.dvd_iff_mod_eq_zero.1 (hcop2r.symm.dvd_of_dvd_mul_left hdr')
    · have hval : (divMap 2 M (x + ((q * r : ℕ) : ZMod (2 * M)))).val =
          (x + ((q * r : ℕ) : ZMod (2 * M))).val / 2 := divMap_val (by omega) hM rfl _
      have hxt_eq : 2 * ((x + ((q * r : ℕ) : ZMod (2 * M))).val / 2) =
          (x + ((q * r : ℕ) : ZMod (2 * M))).val := Nat.mul_div_cancel' hxt2
      rw [hval]
      rcases haxes x hxA with hxq | hxr
      · left
        have hmq : (x + ((q * r : ℕ) : ZMod (2 * M))).val % q = 0 := by
          rw [zmod_add_val_mod (by omega) hq.pos (dvd_mul_of_dvd_right dq 2),
            hxq, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_right dq 2),
            Nat.mul_mod_right, add_zero, Nat.zero_mod]
        have hdq' : q ∣ 2 * ((x + ((q * r : ℕ) : ZMod (2 * M))).val / 2) :=
          hxt_eq.symm ▸ Nat.dvd_iff_mod_eq_zero.2 hmq
        exact Nat.dvd_iff_mod_eq_zero.1 (hcop2q.symm.dvd_of_dvd_mul_left hdq')
      · right
        have hmr : (x + ((q * r : ℕ) : ZMod (2 * M))).val % r = 0 := by
          rw [zmod_add_val_mod (by omega) hr.pos (dvd_mul_of_dvd_right dr 2),
            hxr, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_right dr 2),
            Nat.mul_mod_left, add_zero, Nat.zero_mod]
        have hdr' : r ∣ 2 * ((x + ((q * r : ℕ) : ZMod (2 * M))).val / 2) :=
          hxt_eq.symm ▸ Nat.dvd_iff_mod_eq_zero.2 hmr
        exact Nat.dvd_iff_mod_eq_zero.1 (hcop2r.symm.dvd_of_dvd_mul_left hdr')
  · obtain ⟨a, _, _, hA'c, hA'v⟩ := antipodal_descent hM hv hinj2
    refine ⟨(A.erase (a + (M : ZMod (2 * M)))).image (ZMod.castHom (dvd_mul_left M 2) (ZMod M)),
      by omega, hA'v, ?_⟩
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hxE, rfl⟩
    have hxA : x ∈ A := Finset.mem_of_mem_erase hxE
    have hval : (ZMod.castHom (dvd_mul_left M 2) (ZMod M) x).val = x.val % M := by
      nth_rw 1 [← ZMod.natCast_zmod_val x]
      rw [map_natCast, ZMod.val_natCast]
    rw [hval]
    rcases haxes x hxA with hxq | hxr
    · left; rw [Nat.mod_mod_of_dvd _ dq]; exact hxq
    · right; rw [Nat.mod_mod_of_dvd _ dr]; exact hxr

private lemma zmod15_pair_kill :
    ∀ a ∈ ({3, 6, 9, 12} : Finset (ZMod 15)), ∀ b ∈ ({3, 6, 9, 12} : Finset (ZMod 15)), a ≠ b →
      a + b = (5 : ZMod 15) + 10 ∨
        ∃ c ∈ ({5, 10, a, b} : Finset (ZMod 15)), 4 * c = 5 + 10 + a + b := by
  decide

private lemma no_valid_4_mod_15_on_3_5 {A : Finset (ZMod 15)} (hv : IsValidMod A)
    (hcard : #A = 4) (haxes : ∀ x ∈ A, x.val % 3 = 0 ∨ x.val % 5 = 0) : False := by
  classical
  let A5 := A.filter (fun x => x.val % 5 = 0)
  let A3 := A.filter (fun x => x.val % 3 = 0)
  have hA5_le : #A5 ≤ 2 := by
    by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #A5)
    have hSv : IsValidMod S := isValidMod_subset hv (hSsub.trans (Finset.filter_subset _ _))
    have hSdvd : ∀ x ∈ S, 5 ∣ x.val := fun x hx =>
      Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
    have himg_v := divMap_valid (by omega : 0 < 5) (by omega : 0 < 3) (by decide : 5 * 3 = 15) hSv hSdvd
    have himg_c : #(S.image (divMap 5 3)) = 3 := by
      rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
    have hcan := canHoldGen_sound 3 (by omega) (by omega : 0 < 3) himg_v himg_c
    have hfalse : canHoldGen 3 3 = false := by decide
    rw [hfalse] at hcan; cases hcan
  have hA3_le : #A3 ≤ 2 := by
    by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #A3)
    have hSv : IsValidMod S := isValidMod_subset hv (hSsub.trans (Finset.filter_subset _ _))
    have hSdvd : ∀ x ∈ S, 3 ∣ x.val := fun x hx =>
      Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
    have himg_v := divMap_valid (by omega : 0 < 3) (by omega : 0 < 5) (by decide : 3 * 5 = 15) hSv hSdvd
    have himg_c : #(S.image (divMap 3 5)) = 3 := by
      rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
    have hcan := canHoldGen_sound 3 (by omega) (by omega : 0 < 5) himg_v himg_c
    have hfalse : canHoldGen 5 3 = false := by decide
    rw [hfalse] at hcan; cases hcan
  have hunion : A5 ∪ A3 = A := by
    ext x; simp only [A5, A3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; rcases haxes x hx with h3 | h5
      · exact Or.inr ⟨hx, h3⟩
      · exact Or.inl ⟨hx, h5⟩
  have hcard_u := Finset.card_union_add_card_inter A5 A3
  rw [hunion, hcard] at hcard_u
  have hA5_eq2 : #A5 = 2 := by omega
  have hA3_eq2 : #A3 = 2 := by omega
  have hinter0 : #(A5 ∩ A3) = 0 := by omega
  have h0_not : (0 : ZMod 15) ∉ A := by
    intro h0
    have hmem : (0 : ZMod 15) ∈ A5 ∩ A3 := by
      simp only [A5, A3, Finset.mem_inter, Finset.mem_filter, h0, ZMod.val_zero, Nat.zero_mod, and_self]
    have := Finset.card_pos.2 ⟨0, hmem⟩
    omega
  have hA5_sub : A5 ⊆ ({5, 10} : Finset (ZMod 15)) := by
    intro x hx
    have hxA : x ∈ A := (Finset.mem_filter.1 hx).1
    have hx5 : x.val % 5 = 0 := (Finset.mem_filter.1 hx).2
    have hxne0 : x ≠ 0 := fun h => h0_not (h ▸ hxA)
    have hdec : ∀ z : ZMod 15, z.val % 5 = 0 → z ≠ 0 → z ∈ ({5, 10} : Finset (ZMod 15)) := by decide
    exact hdec x hx5 hxne0
  have hA5_eq : A5 = {5, 10} := Finset.eq_of_subset_of_card_le hA5_sub (by rw [hA5_eq2]; decide)
  have hA3_sub : A3 ⊆ ({3, 6, 9, 12} : Finset (ZMod 15)) := by
    intro x hx
    have hxA : x ∈ A := (Finset.mem_filter.1 hx).1
    have hx3 : x.val % 3 = 0 := (Finset.mem_filter.1 hx).2
    have hxne0 : x ≠ 0 := fun h => h0_not (h ▸ hxA)
    have hdec : ∀ z : ZMod 15, z.val % 3 = 0 → z ≠ 0 → z ∈ ({3, 6, 9, 12} : Finset (ZMod 15)) := by decide
    exact hdec x hx3 hxne0
  obtain ⟨a, b, hab, hA3_eq⟩ := Finset.card_eq_two.1 hA3_eq2
  have ha3 : a ∈ ({3, 6, 9, 12} : Finset (ZMod 15)) := hA3_sub (hA3_eq ▸ by simp)
  have hb3 : b ∈ ({3, 6, 9, 12} : Finset (ZMod 15)) := hA3_sub (hA3_eq ▸ by simp)
  have hA_eq : A = {5, 10, a, b} := by
    rw [← hunion, hA5_eq, hA3_eq]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have h5A : (5 : ZMod 15) ∈ A := by rw [hA_eq]; simp
  have h10A : (10 : ZMod 15) ∈ A := by rw [hA_eq]; simp
  have haA : a ∈ A := by rw [hA_eq]; simp
  have hbA : b ∈ A := by rw [hA_eq]; simp
  rcases zmod15_pair_kill a ha3 b hb3 hab with hsid | ⟨c, hc, h4c⟩
  · have h510 : (5 : ZMod 15) ≠ 10 := by decide
    rcases sidon_of_valid hv haA hbA h5A h10A h510 hsid with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have : (5 : ZMod 15) ∉ ({3, 6, 9, 12} : Finset (ZMod 15)) := by decide
      exact this ha3
    · have : (10 : ZMod 15) ∉ ({3, 6, 9, 12} : Finset (ZMod 15)) := by decide
      exact this ha3
  · have hcA : c ∈ A := hA_eq ▸ hc
    have hsumA : ∑ x ∈ A, x = 5 + 10 + a + b := by
      have hdj : Disjoint ({5, 10} : Finset (ZMod 15)) ({a, b} : Finset (ZMod 15)) := by
        rw [← hA5_eq, ← hA3_eq, Finset.disjoint_iff_inter_eq_empty]
        exact Finset.card_eq_zero.1 hinter0
      rw [← hunion, hA5_eq, hA3_eq, Finset.sum_union hdj,
        Finset.sum_pair (by decide : (5 : ZMod 15) ≠ 10), Finset.sum_pair hab]
      ring
    let P : Multiset (ZMod 15) := c ::ₘ c ::ₘ c ::ₘ c ::ₘ 0
    have hPA : ∀ z ∈ P, z ∈ A := by
      intro z hz; simp only [P, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact hcA
    have hPcard : P.card = #A := by rw [hcard]; simp [P]
    have hPsum : P.sum = ∑ x ∈ A, x := by
      rw [hsumA]; simp only [P, Multiset.sum_cons, Multiset.sum_zero, add_zero]
      linear_combination h4c
    have hEq := multiset_eq_of_valid hv P hPA A (Finset.Subset.refl A) hPcard hPsum
    have hcnt : P.count c = 4 := by simp [P]
    rw [hEq, Multiset.count_eq_one_of_mem A.nodup hcA] at hcnt
    omega

private lemma no_valid_8_mod_240_on_3_5 {A : Finset (ZMod 240)} (hv : IsValidMod A)
    (hcard : #A = 8) (haxes : ∀ x ∈ A, x.val % 3 = 0 ∨ x.val % 5 = 0) : False := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  obtain ⟨A120, hc120, hv120, ha120⟩ :=
    descent_preserves_axes (M := 120) (by omega) hp3 hp5 (by decide) (by decide)
      (by decide) (by decide) hv hcard (by omega) (by omega) (by decide) haxes
  obtain ⟨A60, hc60, hv60, ha60⟩ :=
    descent_preserves_axes (M := 60) (by omega) hp3 hp5 (by decide) (by decide)
      (by decide) (by decide) hv120 hc120 (by omega) (by omega) (by decide) ha120
  obtain ⟨A30, hc30, hv30, ha30⟩ :=
    descent_preserves_axes (M := 30) (by omega) hp3 hp5 (by decide) (by decide)
      (by decide) (by decide) hv60 hc60 (by omega) (by omega) (by decide) ha60
  obtain ⟨A15, hc15, hv15, ha15⟩ :=
    descent_preserves_axes (M := 15) (by omega) hp3 hp5 (by decide) (by decide)
      (by decide) (by decide) hv30 hc30 (by omega) (by omega) (by decide) ha30
  exact no_valid_4_mod_15_on_3_5 hv15 hc15 ha15

private lemma no_valid_7_mod_119_on_7_17 {A : Finset (ZMod 119)} (hv : IsValidMod A)
    (hcard : #A = 7) (haxes : ∀ x ∈ A, x.val % 7 = 0 ∨ x.val % 17 = 0) : False := by
  classical
  let A17 := A.filter (fun x => x.val % 17 = 0)
  let A7 := A.filter (fun x => x.val % 7 = 0)
  have hA17_le : #A17 ≤ 3 := by
    by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ #A17)
    have hSv : IsValidMod S := isValidMod_subset hv (hSsub.trans (Finset.filter_subset _ _))
    have hSdvd : ∀ x ∈ S, 17 ∣ x.val := fun x hx =>
      Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
    have himg_v := divMap_valid (by omega : 0 < 17) (by omega : 0 < 7) (by decide : 17 * 7 = 119) hSv hSdvd
    have himg_c : #(S.image (divMap 17 7)) = 4 := by
      rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
    have hcan := canHoldGen_sound 4 (by omega) (by omega : 0 < 7) himg_v himg_c
    have hfalse : canHoldGen 7 4 = false := by decide
    rw [hfalse] at hcan; cases hcan
  have hA7_le : #A7 ≤ 4 := by
    by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ #A7)
    have hSv : IsValidMod S := isValidMod_subset hv (hSsub.trans (Finset.filter_subset _ _))
    have hSdvd : ∀ x ∈ S, 7 ∣ x.val := fun x hx =>
      Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
    have himg_v := divMap_valid (by omega : 0 < 7) (by omega : 0 < 17) (by decide : 7 * 17 = 119) hSv hSdvd
    have himg_c : #(S.image (divMap 7 17)) = 5 := by
      rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
    have hcan := canHoldGen_sound 5 (by omega) (by omega : 0 < 17) himg_v himg_c
    have hfalse : canHoldGen 17 5 = false := by decide
    rw [hfalse] at hcan; cases hcan
  have hunion : A17 ∪ A7 = A := by
    ext x; simp only [A17, A7, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; rcases haxes x hx with h7 | h17
      · exact Or.inr ⟨hx, h7⟩
      · exact Or.inl ⟨hx, h17⟩
  have hcard_u := Finset.card_union_add_card_inter A17 A7
  rw [hunion, hcard] at hcard_u
  have hA17_eq3 : #A17 = 3 := by omega
  have hA7_eq4 : #A7 = 4 := by omega
  have hinter0 : #(A17 ∩ A7) = 0 := by omega
  have hdj : ∀ x ∈ A17, x ∉ A7 := fun x hx1 hx2 => by
    have := Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨hx1, hx2⟩⟩; omega
  have hU0 : #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) = 0 := by
    have hb := valid_af_bound_7_U (by omega : 0 < 119) hv (inj2_of_odd (by decide) A) hcard
    omega
  have hall_L : ∀ x ∈ A17, ∀ y ∈ A7,
      (2 * x ∈ A17 ∧ 2 * y ∈ A7) ∨ (-2 * x ∈ A17 ∧ -2 * y ∈ A7) := by
    intro x hx y hy
    have hxy_ne : x ≠ y := fun h => hdj x hx (h ▸ hy)
    have hmem_off : (x, y) ∈ A.offDiag :=
      Finset.mem_offDiag.2 ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hy).1, hxy_ne⟩
    have hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v := by
      by_contra hnot
      have hmemU : (x, y) ∈ A.offDiag.filter (fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) :=
        Finset.mem_filter.2 ⟨hmem_off, hnot⟩
      have hpos := Finset.card_pos.2 ⟨(x, y), hmemU⟩
      omega
    rcases hL with ⟨u, huA, v, hvA, hEq⟩
    have hx17 : x.val % 17 = 0 := (Finset.mem_filter.1 hx).2
    have hx7 : x.val % 7 ≠ 0 := fun h => hdj x hx (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, h⟩)
    have hy7 : y.val % 7 = 0 := (Finset.mem_filter.1 hy).2
    have hy17 : y.val % 17 ≠ 0 := fun h => hdj y (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, h⟩) hy
    have h119_dec : ∀ a b c d : ZMod 119,
        a.val % 17 = 0 → a.val % 7 ≠ 0 → b.val % 7 = 0 → b.val % 17 ≠ 0 →
        (c.val % 7 = 0 ∨ c.val % 17 = 0) → (d.val % 7 = 0 ∨ d.val % 17 = 0) →
        2 * (a - b) = c - d → (c = 2 * a ∧ d = 2 * b) ∨ (c = -2 * b ∧ d = -2 * a) := by
      intro a b c d ha17 ha7 hb7 hb17 hc hd h2
      have hc_mod7 : (2 * a - (c - d)).val % 7 = 0 := by
        have : 2 * a - (c - d) = 2 * b := by linear_combination h2
        rw [this, zmod_two_mul_val_mod (by omega) (by omega) (by decide : 7 ∣ 119), hb7]
      have hc_mod17 : (-2 * b - (c - d)).val % 17 = 0 := by
        have : -2 * b - (c - d) = -2 * a := by linear_combination h2
        have h2a : (2 * a).val % 17 = 0 := by
          rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 17 ∣ 119), ha17]
        rw [this]
        have hsub0 : (0 - 2 * a : ZMod 119).val % 17 = 0 := by
          rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 17 ∣ 119), ZMod.val_zero, h2a]
        simpa using hsub0
      have hsub_zero_mod : ∀ {m : ℕ}, 0 < m → m ∣ 119 → ∀ p q : ZMod 119,
          (p - q).val % m = 0 ↔ p.val % m = q.val % m := by
        intro m hm dm p q
        rw [zmod_sub_val_mod (by omega) hm dm]
        have hp_lt : p.val % m < m := Nat.mod_lt _ hm
        have hq_lt : q.val % m < m := Nat.mod_lt _ hm
        constructor
        · intro h
          rcases Nat.dvd_iff_mod_eq_zero.2 h with ⟨t, ht⟩
          have hpos : 0 < p.val % m + m - q.val % m := by omega
          have hlt2 : p.val % m + m - q.val % m < 2 * m := by omega
          have ht1 : t = 1 := by nlinarith
          rw [ht1, mul_one] at ht
          omega
        · intro h; rw [h, Nat.add_sub_cancel_left, Nat.mod_self]
      have hcrt : ∀ p q : ZMod 119, p.val % 7 = q.val % 7 → p.val % 17 = q.val % 17 → p = q := by
        intro p q h7 h17
        apply ZMod.val_injective 119
        have hm : p.val ≡ q.val [MOD 7 * 17] :=
          (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 7 17)).1 ⟨h7, h17⟩
        change p.val % 119 = q.val % 119 at hm
        rwa [Nat.mod_eq_of_lt (ZMod.val_lt p), Nat.mod_eq_of_lt (ZMod.val_lt q)] at hm
      have hne0_2a7 : (2 * a).val % 7 ≠ 0 := by
        rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 7 ∣ 119)]
        omega
      have hne0_2b17 : (2 * b).val % 17 ≠ 0 := by
        rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 17 ∣ 119)]
        omega
      have hcd7 : (c - d).val % 7 = (2 * a).val % 7 :=
        ((hsub_zero_mod (by omega) (by decide) _ _).1 hc_mod7).symm
      have hcd17 : (c - d).val % 17 = (-2 * b).val % 17 :=
        ((hsub_zero_mod (by omega) (by decide) _ _).1 hc_mod17).symm
      rcases hc with hc7 | hc17 <;> rcases hd with hd7 | hd17
      · exfalso
        have h0 : (c - d).val % 7 = 0 := by
          rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 7 ∣ 119), hc7, hd7]
        exact hne0_2a7 (hcd7.symm.trans h0)
      · right
        have hc17_eq : c.val % 17 = (-2 * b).val % 17 := by
          have : (c - d).val % 17 = c.val % 17 := by
            rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 17 ∣ 119), hd17, Nat.sub_zero,
              Nat.add_mod_right, Nat.mod_mod]
          exact this.symm.trans hcd17
        have hneg2b7 : (-2 * b).val % 7 = 0 := by
          have h2b : (2 * b).val % 7 = 0 := by
            rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 7 ∣ 119), hb7]
          have h0 : (0 - 2 * b : ZMod 119).val % 7 = 0 := by
            rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 7 ∣ 119), ZMod.val_zero, h2b]
          simpa using h0
        have hc_eq : c = -2 * b := hcrt c (-2 * b) (hc7.trans hneg2b7.symm) hc17_eq
        exact ⟨hc_eq, by linear_combination hc_eq + h2⟩
      · left
        have hc7_eq : c.val % 7 = (2 * a).val % 7 := by
          have : (c - d).val % 7 = c.val % 7 := by
            rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 7 ∣ 119), hd7, Nat.sub_zero,
              Nat.add_mod_right, Nat.mod_mod]
          exact this.symm.trans hcd7
        have h2a17 : (2 * a).val % 17 = 0 := by
          rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 17 ∣ 119), ha17]
        have hc_eq : c = 2 * a := hcrt c (2 * a) hc7_eq (hc17.trans h2a17.symm)
        exact ⟨hc_eq, by linear_combination hc_eq + h2⟩
      · exfalso
        have h0 : (c - d).val % 17 = 0 := by
          rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 17 ∣ 119), hc17, hd17]
        have hneg2b : (-2 * b).val % 17 = 0 := hcd17.symm.trans h0
        have h2b0 : (2 * b).val % 17 = 0 := by
          have : (0 - (-2 * b) : ZMod 119) = 2 * b := by ring
          rw [← this, zmod_sub_val_mod (by omega) (by omega) (by decide : 17 ∣ 119), ZMod.val_zero, hneg2b]
        exact hne0_2b17 h2b0
    rcases h119_dec x y u v hx17 hx7 hy7 hy17 (haxes u huA) (haxes v hvA) hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      exact ⟨Finset.mem_filter.2 ⟨huA, by rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 17 ∣ 119), hx17]⟩,
             Finset.mem_filter.2 ⟨hvA, by rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 7 ∣ 119), hy7]⟩⟩
    · right
      have hneg7 : (-2 * y).val % 7 = 0 := by
        have h2y : (2 * y).val % 7 = 0 := by
          rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 7 ∣ 119), hy7]
        have h0 : (0 - 2 * y : ZMod 119).val % 7 = 0 := by
          rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 7 ∣ 119), ZMod.val_zero, h2y]
        simpa using h0
      have hneg17 : (-2 * x).val % 17 = 0 := by
        have h2x : (2 * x).val % 17 = 0 := by
          rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 17 ∣ 119), hx17]
        have h0 : (0 - 2 * x : ZMod 119).val % 17 = 0 := by
          rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 17 ∣ 119), ZMod.val_zero, h2x]
        simpa using h0
      exact ⟨Finset.mem_filter.2 ⟨hvA, hneg17⟩, Finset.mem_filter.2 ⟨huA, hneg7⟩⟩
  have hy0_ex : ∃ y0 ∈ A7, 2 * y0 ∉ A7 := by
    by_contra hall2
    push Not at hall2
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < #A7)
    have hmem : ∀ k : ℕ, (2 : ZMod 119) ^ k * y ∈ A7 := by
      intro k; induction k with
      | zero => simpa using hy
      | succ k ih =>
        have h1 := hall2 _ ih
        rwa [pow_succ', mul_assoc]
    have hy17 : y.val % 17 ≠ 0 := fun h => hdj y (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, h⟩) hy
    let img := (Finset.range 5).image (fun k => (2 : ZMod 119) ^ k * y)
    have himg_sub : img ⊆ A7 := fun z hz => by
      rcases Finset.mem_image.1 hz with ⟨k, _, rfl⟩; exact hmem k
    have himg_inj : Set.InjOn (fun k : ℕ => (2 : ZMod 119) ^ k * y) (Finset.range 5 : Set ℕ) := by
      let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
      intro i hi j hj hEq
      have hilt : i < 5 := Finset.mem_range.1 (Finset.mem_coe.1 hi)
      have hjlt : j < 5 := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      have hcast : (((2 : ZMod 17) ^ i - (2 : ZMod 17) ^ j) * (y.val : ZMod 17)) = 0 := by
        have h0 : ((2 : ZMod 119) ^ i - (2 : ZMod 119) ^ j) * y = 0 := by linear_combination hEq
        have hc := congrArg (ZMod.castHom (by decide : 17 ∣ 119) (ZMod 17)) h0
        simp only [map_mul, map_sub, map_pow, map_ofNat, map_zero] at hc
        rw [← ZMod.natCast_zmod_val y, map_natCast] at hc
        exact hc
      have hy_nz : (y.val : ZMod 17) ≠ 0 := by
        intro h; exact hy17 (Nat.dvd_iff_mod_eq_zero.1 ((ZMod.natCast_eq_zero_iff _ _).1 h))
      have hpow_eq : (2 : ZMod 17) ^ i = (2 : ZMod 17) ^ j :=
        sub_eq_zero.1 ((mul_eq_zero.1 hcast).resolve_right hy_nz)
      have hdec : ∀ a < 5, ∀ b < 5, (2 : ZMod 17) ^ a = (2 : ZMod 17) ^ b → a = b := by decide
      exact hdec i hilt j hjlt hpow_eq
    have hcard_img : #img = 5 := by
      rw [Finset.card_image_of_injOn himg_inj, Finset.card_range]
    have hle := Finset.card_le_card himg_sub
    omega
  obtain ⟨y0, hy0, hy0_not⟩ := hy0_ex
  have hall_neg2 : ∀ x ∈ A17, (-2 : ZMod 119) * x ∈ A17 := by
    intro x hx
    rcases hall_L x hx y0 hy0 with ⟨_, hy2⟩ | ⟨hx2, _⟩
    · exact (hy0_not hy2).elim
    · exact hx2
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < #A17)
  have hmemx : ∀ k : ℕ, (-2 : ZMod 119) ^ k * x ∈ A17 := by
    intro k; induction k with
    | zero => simpa using hx
    | succ k ih =>
      have h1 := hall_neg2 _ ih
      rwa [pow_succ', mul_assoc]
  have hx7 : x.val % 7 ≠ 0 := fun h => hdj x hx (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, h⟩)
  let imgx := (Finset.range 4).image (fun k => (-2 : ZMod 119) ^ k * x)
  have himgx_sub : imgx ⊆ A17 := fun z hz => by
    rcases Finset.mem_image.1 hz with ⟨k, _, rfl⟩; exact hmemx k
  have himgx_inj : Set.InjOn (fun k : ℕ => (-2 : ZMod 119) ^ k * x) (Finset.range 4 : Set ℕ) := by
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    intro i hi j hj hEq
    have hilt : i < 4 := Finset.mem_range.1 (Finset.mem_coe.1 hi)
    have hjlt : j < 4 := Finset.mem_range.1 (Finset.mem_coe.1 hj)
    have hcast : (((-2 : ZMod 7) ^ i - (-2 : ZMod 7) ^ j) * (x.val : ZMod 7)) = 0 := by
      have h0 : ((-2 : ZMod 119) ^ i - (-2 : ZMod 119) ^ j) * x = 0 := by linear_combination hEq
      have hc := congrArg (ZMod.castHom (by decide : 7 ∣ 119) (ZMod 7)) h0
      simp only [map_mul, map_sub, map_pow, map_neg, map_ofNat, map_zero] at hc
      rw [← ZMod.natCast_zmod_val x, map_natCast] at hc
      exact hc
    have hx_nz : (x.val : ZMod 7) ≠ 0 := by
      intro h; exact hx7 (Nat.dvd_iff_mod_eq_zero.1 ((ZMod.natCast_eq_zero_iff _ _).1 h))
    have hpow_eq : (-2 : ZMod 7) ^ i = (-2 : ZMod 7) ^ j :=
      sub_eq_zero.1 ((mul_eq_zero.1 hcast).resolve_right hx_nz)
    have hdec : ∀ a < 4, ∀ b < 4, (-2 : ZMod 7) ^ a = (-2 : ZMod 7) ^ b → a = b := by decide
    exact hdec i hilt j hjlt hpow_eq
  have hcard_imgx : #imgx = 4 := by
    rw [Finset.card_image_of_injOn himgx_inj, Finset.card_range]
  have hle := Finset.card_le_card himgx_sub
  omega

private lemma no_valid_8_mod_238_on_7_17 {A : Finset (ZMod 238)} (hv : IsValidMod A)
    (hcard : #A = 8) (haxes : ∀ x ∈ A, x.val % 7 = 0 ∨ x.val % 17 = 0) : False := by
  obtain ⟨A119, hc119, hv119, ha119⟩ :=
    descent_preserves_axes (M := 119) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hv hcard (by omega) (by omega) (by decide) haxes
  exact no_valid_7_mod_119_on_7_17 hv119 hc119 ha119

private def z41H : List (ZMod 41) := (List.range 20).map (fun k => (2 : ZMod 41) ^ k)
private def z41Cands : List (ZMod 41) := z41H.filter (fun x => (x - 1) ∈ z41H)

private lemma z41H_nodup : z41H.Nodup := by decide

private def z41CheckOk : Bool :=
  z41Cands.all fun x => z41Cands.all fun y => z41Cands.all fun z =>
    if x != y && x != z && y != z &&
        z41H.contains (x - y) && z41H.contains (x - z) && z41H.contains (y - z) then
      let T : List (ZMod 41) := [0, 1, x, y, z]
      !(T.all (fun a => T.all fun b => T.all fun c => T.all fun d =>
          if c != d && a + b == c + d then (a == c && b == d) || (a == d && b == c) else true) &&
        T.all (fun a => T.all fun b => T.all fun c =>
          if a + b == 2 * c then a == c && b == c else true))
    else true

private lemma z41_check_ok : z41CheckOk = true := by decide +kernel

private lemma z41_no_sidon_u0 :
    ∀ x ∈ z41Cands, ∀ y ∈ z41Cands, ∀ z ∈ z41Cands,
      x ≠ y → x ≠ z → y ≠ z →
      x - y ∈ z41H → x - z ∈ z41H → y - z ∈ z41H →
      ¬ ((∀ a ∈ ([0, 1, x, y, z] : List (ZMod 41)),
            ∀ b ∈ ([0, 1, x, y, z] : List (ZMod 41)),
            ∀ c ∈ ([0, 1, x, y, z] : List (ZMod 41)),
            ∀ d ∈ ([0, 1, x, y, z] : List (ZMod 41)),
            c ≠ d → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
         (∀ a ∈ ([0, 1, x, y, z] : List (ZMod 41)),
            ∀ b ∈ ([0, 1, x, y, z] : List (ZMod 41)),
            ∀ c ∈ ([0, 1, x, y, z] : List (ZMod 41)),
            a + b = 2 * c → a = c ∧ b = c)) := by
  intro x hx y hy z hz hxy hxz hyz hxyH hxzH hyzH ⟨hsid, h3ap⟩
  have h1 := List.all_eq_true.1 z41_check_ok x hx
  have h2 := List.all_eq_true.1 h1 y hy
  have h3 := List.all_eq_true.1 h2 z hz
  have hcond : (x != y && x != z && y != z &&
      z41H.contains (x - y) && z41H.contains (x - z) && z41H.contains (y - z)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_eq_mem, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨hxy, hxz⟩, hyz⟩, hxyH⟩, hxzH⟩, hyzH⟩
  rw [if_pos hcond] at h3
  let T : List (ZMod 41) := [0, 1, x, y, z]
  have hp1 : T.all (fun a => T.all fun b => T.all fun c => T.all fun d =>
      if c != d && a + b == c + d then (a == c && b == d) || (a == d && b == c) else true) = true := by
    rw [List.all_eq_true]; intro a ha
    rw [List.all_eq_true]; intro b hb
    rw [List.all_eq_true]; intro c hc
    rw [List.all_eq_true]; intro d hd
    split_ifs with hcd
    · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcd
      rcases hsid a ha b hb c hc d hd hcd.1 hcd.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rfl
  have hp2 : T.all (fun a => T.all fun b => T.all fun c =>
      if a + b == 2 * c then a == c && b == c else true) = true := by
    rw [List.all_eq_true]; intro a ha
    rw [List.all_eq_true]; intro b hb
    rw [List.all_eq_true]; intro c hc
    split_ifs with heq
    · rcases h3ap a ha b hb c hc (beq_iff_eq.1 heq) with ⟨rfl, rfl⟩; simp
    · rfl
  dsimp only [T] at hp1 hp2
  dsimp only at h3
  rw [hp1, hp2] at h3
  cases h3

private lemma no_valid_7_mod_123_on_3_41 {A : Finset (ZMod 123)} (hv : IsValidMod A)
    (hcard : #A = 7) (haxes : ∀ x ∈ A, x.val % 3 = 0 ∨ x.val % 41 = 0) : False := by
  classical
  let _ : Fact (Nat.Prime 41) := ⟨by decide⟩
  let A41 := A.filter (fun x => x.val % 41 = 0)
  let A3 := A.filter (fun x => x.val % 3 = 0)
  have hA41_le : #A41 ≤ 2 := by
    by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #A41)
    have hSv : IsValidMod S := isValidMod_subset hv (hSsub.trans (Finset.filter_subset _ _))
    have hSdvd : ∀ x ∈ S, 41 ∣ x.val := fun x hx =>
      Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
    have himg_v := divMap_valid (by omega : 0 < 41) (by omega : 0 < 3) (by decide : 41 * 3 = 123) hSv hSdvd
    have himg_c : #(S.image (divMap 41 3)) = 3 := by
      rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
    have hcan := canHoldGen_sound 3 (by omega) (by omega : 0 < 3) himg_v himg_c
    have hfalse : canHoldGen 3 3 = false := by decide
    rw [hfalse] at hcan; cases hcan
  have hA3_le : #A3 ≤ 5 := by
    by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 6 ≤ #A3)
    have hSv : IsValidMod S := isValidMod_subset hv (hSsub.trans (Finset.filter_subset _ _))
    have hSdvd : ∀ x ∈ S, 3 ∣ x.val := fun x hx =>
      Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
    have himg_v := divMap_valid (by omega : 0 < 3) (by omega : 0 < 41) (by decide : 3 * 41 = 123) hSv hSdvd
    have himg_c : #(S.image (divMap 3 41)) = 6 := by
      rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
    have hcan := canHoldGen_sound 6 (by omega) (by omega : 0 < 41) himg_v himg_c
    have hfalse : canHoldGen 41 6 = false := by decide
    rw [hfalse] at hcan; cases hcan
  have hunion : A41 ∪ A3 = A := by
    ext x; simp only [A41, A3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; rcases haxes x hx with h3 | h41
      · exact Or.inr ⟨hx, h3⟩
      · exact Or.inl ⟨hx, h41⟩
  have hcard_u := Finset.card_union_add_card_inter A41 A3
  rw [hunion, hcard] at hcard_u
  have hA41_eq2 : #A41 = 2 := by omega
  have hA3_eq5 : #A3 = 5 := by omega
  have hinter0 : #(A41 ∩ A3) = 0 := by omega
  have h0_not : (0 : ZMod 123) ∉ A := by
    intro h0
    have hmem : (0 : ZMod 123) ∈ A41 ∩ A3 := by
      simp only [A41, A3, Finset.mem_inter, Finset.mem_filter, h0, ZMod.val_zero, Nat.zero_mod, and_self]
    have := Finset.card_pos.2 ⟨0, hmem⟩; omega
  have hA41_sub : A41 ⊆ ({41, 82} : Finset (ZMod 123)) := by
    intro x hx
    have hxA := (Finset.mem_filter.1 hx).1
    have h41 := (Finset.mem_filter.1 hx).2
    have hne : x.val ≠ 0 := fun h => h0_not ((by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero] : x = 0) ▸ hxA)
    have hxlt : x.val < 123 := ZMod.val_lt x
    have hcases : x.val = 41 ∨ x.val = 82 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with h1 | h2
    · left; rw [← ZMod.natCast_zmod_val x, h1, Nat.cast_ofNat]
    · right; rw [← ZMod.natCast_zmod_val x, h2, Nat.cast_ofNat]
  have hA41_eq : A41 = {41, 82} := Finset.eq_of_subset_of_card_le hA41_sub (by rw [hA41_eq2]; decide)
  have hdj : ∀ x ∈ A41, x ∉ A3 := fun x hx1 hx2 => by
    have := Finset.card_pos.2 ⟨x, Finset.mem_inter.2 ⟨hx1, hx2⟩⟩; omega
  have hU_le4 : #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) ≤ 4 := by
    have hb := valid_af_bound_7_U (by omega : 0 < 123) hv (inj2_of_odd (by decide) A) hcard
    omega
  have hcast_val : ∀ z : ZMod 123, ZMod.castHom (by decide : 41 ∣ 123) (ZMod 41) z = (z.val : ZMod 41) := by
    intro z; nth_rw 1 [← ZMod.natCast_zmod_val z]; rw [map_natCast]
  have hy_end_ex : ∃ y ∈ A3, 2 * y ∉ A3 ∧ -2 * y ∉ A3 := by
    by_contra hall
    push Not at hall
    let step : ZMod 123 → ZMod 123 := fun y => if 2 * y ∈ A3 then 2 * y else -2 * y
    have hstep_mem : ∀ y ∈ A3, step y ∈ A3 := by
      intro y hy; dsimp only [step]
      split_ifs with h2
      · exact h2
      · exact hall y hy h2
    have hstep_pow : ∀ k (y : ZMod 123), step^[k] y = (2 : ZMod 123) ^ k * y ∨
        step^[k] y = -((2 : ZMod 123) ^ k * y) := by
      intro k; induction k with
      | zero => intro y; left; simp
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply']
        rcases ih y with h | h <;> rw [h] <;> dsimp only [step] <;> split_ifs
        · left; rw [pow_succ']; ring
        · right; rw [pow_succ']; ring
        · right; rw [pow_succ']; ring
        · left; rw [pow_succ']; ring
    obtain ⟨y0, hy0⟩ := Finset.card_pos.1 (by omega : 0 < #A3)
    have hiter_mem : ∀ k : ℕ, step^[k] y0 ∈ A3 := by
      intro k; induction k with
      | zero => simpa using hy0
      | succ k ih => rw [Function.iterate_succ_apply']; exact hstep_mem _ ih
    let g : Fin 6 → A3 := fun k => ⟨step^[k.1] y0, hiter_mem k.1⟩
    have hcard_lt : Fintype.card A3 < Fintype.card (Fin 6) := by
      rw [Fintype.card_coe, Fintype.card_fin, hA3_eq5]; omega
    obtain ⟨i, j, hne, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard_lt
    have hEq' : step^[i.1] y0 = step^[j.1] y0 := congrArg Subtype.val hEq
    have hpair : ∃ a b : ℕ, a < b ∧ b < 6 ∧ step^[a] y0 = step^[b] y0 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨i.1, j.1, hlt, j.2, hEq'⟩
      · exact ⟨j.1, i.1, hgt, i.2, hEq'.symm⟩
    rcases hpair with ⟨a, b, hab, hb6, hEqab⟩
    let L := b - a
    have hL1 : 1 ≤ L := by omega
    have hL5 : L ≤ 5 := by omega
    let z := step^[a] y0
    have hzA3 : z ∈ A3 := hiter_mem a
    have hzL : step^[L] z = z := by
      dsimp only [z]
      rw [← Function.iterate_add_apply, show L + a = b by omega]
      exact hEqab.symm
    have hz41 : z.val % 41 ≠ 0 := fun h => hdj z (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hzA3).1, h⟩) hzA3
    have hz_nz : (z.val : ZMod 41) ≠ 0 := fun h => hz41 (Nat.dvd_iff_mod_eq_zero.1 ((ZMod.natCast_eq_zero_iff _ _).1 h))
    have hdec : ∀ l : ℕ, 1 ≤ l → l ≤ 5 → (2 : ZMod 41) ^ l ≠ 1 ∧ (2 : ZMod 41) ^ l ≠ -1 := by decide
    rcases hstep_pow L z with hp | hn
    · have h0 : ((2 : ZMod 123) ^ L - 1) * z = 0 := by linear_combination hp.symm.trans hzL
      have hc := congrArg (ZMod.castHom (by decide : 41 ∣ 123) (ZMod 41)) h0
      simp only [map_mul, map_sub, map_pow, map_ofNat, map_one, map_zero] at hc
      rw [hcast_val] at hc
      exact (hdec L hL1 hL5).1 (sub_eq_zero.1 ((mul_eq_zero.1 hc).resolve_right hz_nz))
    · have h0 : ((2 : ZMod 123) ^ L + 1) * z = 0 := by linear_combination -hn.symm.trans hzL
      have hc := congrArg (ZMod.castHom (by decide : 41 ∣ 123) (ZMod 41)) h0
      simp only [map_mul, map_add, map_pow, map_ofNat, map_one, map_zero] at hc
      rw [hcast_val] at hc
      have heq1 : (2 : ZMod 41) ^ L = -1 := eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 hc).resolve_right hz_nz)
      exact (hdec L hL1 hL5).2 heq1
  obtain ⟨ye, hyeA3, hye_n2, hye_nm2⟩ := hy_end_ex
  have hyeA : ye ∈ A := (Finset.mem_filter.1 hyeA3).1
  have hye3 : ye.val % 3 = 0 := (Finset.mem_filter.1 hyeA3).2
  have hye41 : ye.val % 41 ≠ 0 := fun h => hdj ye (Finset.mem_filter.2 ⟨hyeA, h⟩) hyeA3
  let U_ord := A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  have hcross_U : ∀ x ∈ ({41, 82} : Finset (ZMod 123)), (x, ye) ∈ U_ord ∧ (ye, x) ∈ U_ord := by
    intro x hx
    have hxA41 : x ∈ A41 := hA41_eq.symm ▸ hx
    have hxA : x ∈ A := (Finset.mem_filter.1 hxA41).1
    have hxy_ne : x ≠ ye := fun h => hdj x hxA41 (h ▸ hyeA3)
    have hnot_eq : ∀ s : ZMod 123, (s = 2 * (x - ye) ∨ s = 2 * (ye - x)) →
        ¬ ∃ u ∈ A, ∃ v ∈ A, s = u - v := by
      rintro s hs ⟨u, huA, v, hvA, hEq⟩
      have hx41 : x.val % 41 = 0 := (Finset.mem_filter.1 hxA41).2
      have hx3 : x.val % 3 ≠ 0 := fun h => hdj x hxA41 (Finset.mem_filter.2 ⟨hxA, h⟩)
      have hcrt : ∀ p q : ZMod 123, p.val % 3 = q.val % 3 → p.val % 41 = q.val % 41 → p = q := by
        intro p q h3 h41
        apply ZMod.val_injective 123
        have hm : p.val ≡ q.val [MOD 3 * 41] :=
          (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 41)).1 ⟨h3, h41⟩
        change p.val % 123 = q.val % 123 at hm
        rwa [Nat.mod_eq_of_lt (ZMod.val_lt p), Nat.mod_eq_of_lt (ZMod.val_lt q)] at hm
      have hkill_uv : ∀ u v : ZMod 123, u ∈ A → v ∈ A → 2 * (x - ye) = u - v → False := by
        intro u v hu hv h2
        have h2ye41 : (2 * ye).val % 41 ≠ 0 := by
          rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 41 ∣ 123)]; omega
        have h2x3 : (2 * x).val % 3 ≠ 0 := by
          rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 3 ∣ 123)]; omega
        rcases haxes u hu with hu3 | hu41 <;> rcases haxes v hv with hv3 | hv41
        · have h0 : (u - v).val % 3 = 0 := by
            rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 3 ∣ 123), hu3, hv3]
          have h1 : (2 * (x - ye)).val % 3 = (2 * x).val % 3 := by
            have h2y0 : (2 * ye).val % 3 = 0 := by
              rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 3 ∣ 123), hye3]
            rw [mul_sub, zmod_sub_val_mod (by omega) (by omega) (by decide : 3 ∣ 123), h2y0,
              Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
          rw [h2] at h1; exact h2x3 (h1.symm.trans h0)
        · have hu_eq : u = -2 * ye := by
            apply hcrt u (-2 * ye)
            · have hneg3 : (-2 * ye).val % 3 = 0 := by
                have h2y : (2 * ye).val % 3 = 0 := by
                  rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 3 ∣ 123), hye3]
                have h0 : (0 - 2 * ye : ZMod 123).val % 3 = 0 := by
                  rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 3 ∣ 123), ZMod.val_zero, h2y]
                simpa using h0
              exact hu3.trans hneg3.symm
            · have hc := congrArg (fun z : ZMod 123 => z.val % 41) h2
              have hL : (2 * (x - ye)).val % 41 = (-2 * ye).val % 41 := by
                have h2x0 : (2 * x).val % 41 = 0 := by
                  rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 41 ∣ 123), hx41]
                have heq : (2 * (x - ye)) = 2 * x + (-2 * ye) := by ring
                rw [heq, zmod_add_val_mod (by omega) (by omega) (by decide : 41 ∣ 123), h2x0, zero_add, Nat.mod_mod]
              have hR : (u - v).val % 41 = u.val % 41 := by
                rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 41 ∣ 123), hv41, Nat.sub_zero,
                  Nat.add_mod_right, Nat.mod_mod]
              exact hR.symm.trans (hc.symm.trans hL)
          exact hye_nm2 (hu_eq ▸ Finset.mem_filter.2 ⟨hu, hu3⟩)
        · have hv_eq : v = 2 * ye := by
            apply hcrt v (2 * ye)
            · have h2y : (2 * ye).val % 3 = 0 := by
                rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 3 ∣ 123), hye3]
              exact hv3.trans h2y.symm
            · have h2' : 2 * ye - 2 * x = v - u := by linear_combination -h2
              have hc := congrArg (fun z : ZMod 123 => z.val % 41) h2'
              have hL : (2 * ye - 2 * x).val % 41 = (2 * ye).val % 41 := by
                have h2x0 : (2 * x).val % 41 = 0 := by
                  rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 41 ∣ 123), hx41]
                rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 41 ∣ 123), h2x0, Nat.sub_zero,
                  Nat.add_mod_right, Nat.mod_mod]
              have hR : (v - u).val % 41 = v.val % 41 := by
                rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 41 ∣ 123), hu41, Nat.sub_zero,
                  Nat.add_mod_right, Nat.mod_mod]
              exact hR.symm.trans (hc.symm.trans hL)
          exact hye_n2 (hv_eq ▸ Finset.mem_filter.2 ⟨hv, hv3⟩)
        · have h2' : 2 * ye - 2 * x = v - u := by linear_combination -h2
          have h1 : (2 * ye - 2 * x).val % 41 = (2 * ye).val % 41 := by
            have h2x0 : (2 * x).val % 41 = 0 := by
              rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 41 ∣ 123), hx41]
            rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 41 ∣ 123), h2x0, Nat.sub_zero,
              Nat.add_mod_right, Nat.mod_mod]
          have h0' : (v - u).val % 41 = 0 := by
            rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 41 ∣ 123), hv41, hu41]
          rw [h2'] at h1; exact h2ye41 (h1.symm.trans h0')
      rcases hs with rfl | rfl
      · exact hkill_uv u v huA hvA hEq
      · exact hkill_uv v u hvA huA (by linear_combination -hEq)
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hxA, hyeA, hxy_ne⟩, hnot_eq _ (Or.inl rfl)⟩,
           Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hyeA, hxA, hxy_ne.symm⟩, hnot_eq _ (Or.inr rfl)⟩⟩
  let FourU : Finset (ZMod 123 × ZMod 123) := {(41, ye), (ye, 41), (82, ye), (ye, 82)}
  have hFourU_sub : FourU ⊆ U_ord := by
    intro p hp
    simp only [FourU, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (hcross_U 41 (by simp)).1
    · exact (hcross_U 41 (by simp)).2
    · exact (hcross_U 82 (by simp)).1
    · exact (hcross_U 82 (by simp)).2
  have h41_ne_ye : (41 : ZMod 123) ≠ ye := fun h => hdj 41 (hA41_eq ▸ by simp) (h ▸ hyeA3)
  have h82_ne_ye : (82 : ZMod 123) ≠ ye := fun h => hdj 82 (hA41_eq ▸ by simp) (h ▸ hyeA3)
  have h41_ne_82 : (41 : ZMod 123) ≠ 82 := by decide
  have hFourU_card : #FourU = 4 := by
    dsimp only [FourU]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp only [Finset.mem_singleton, Prod.mk.injEq, not_and]; intro h; exact (h82_ne_ye h).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => h82_ne_ye h.1.symm, fun h => h41_ne_82 h.2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => h41_ne_ye h.1, fun h => h41_ne_82 h.1, fun h => h41_ne_ye h.1⟩
  have hU_eq_FourU : U_ord = FourU :=
    (Finset.eq_of_subset_of_card_le hFourU_sub (by change #U_ord ≤ 4 at hU_le4; omega)).symm
  have hA3_L : ∀ y1 ∈ A3, ∀ y2 ∈ A3, y1 ≠ y2 → ∃ u ∈ A3, ∃ v ∈ A3, 2 * (y1 - y2) = u - v := by
    intro y1 hy1 y2 hy2 hne
    have hnotU : (y1, y2) ∉ U_ord := by
      rw [hU_eq_FourU]
      simp only [FourU, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      refine ⟨fun h => hdj 41 (hA41_eq ▸ by simp) (h.1 ▸ hy1),
              fun h => hdj 41 (hA41_eq ▸ by simp) (h.2 ▸ hy2),
              fun h => hdj 82 (hA41_eq ▸ by simp) (h.1 ▸ hy1),
              fun h => hdj 82 (hA41_eq ▸ by simp) (h.2 ▸ hy2)⟩
    have hL : ∃ u ∈ A, ∃ v ∈ A, 2 * (y1 - y2) = u - v := by
      by_contra h
      exact hnotU (Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
        ⟨(Finset.mem_filter.1 hy1).1, (Finset.mem_filter.1 hy2).1, hne⟩, h⟩)
    rcases hL with ⟨u, huA, v, hvA, hEq⟩
    have h2_mod3 : (2 * (y1 - y2)).val % 3 = 0 := by
      rw [zmod_two_mul_val_mod (by omega) (by omega) (by decide : 3 ∣ 123),
        zmod_sub_val_mod (by omega) (by omega) (by decide : 3 ∣ 123),
        (Finset.mem_filter.1 hy1).2, (Finset.mem_filter.1 hy2).2]
    have huv_mod3 : (u - v).val % 3 = 0 := hEq ▸ h2_mod3
    have huv_ne : u ≠ v := by
      intro h; subst h; rw [sub_self] at hEq
      have hinj2 := inj2_of_odd (by decide : 123 % 2 = 1) A
      exact hne (hinj2 (Finset.mem_coe.2 (Finset.mem_filter.1 hy1).1)
        (Finset.mem_coe.2 (Finset.mem_filter.1 hy2).1) (by linear_combination hEq))
    rcases haxes u huA with hu3 | hu41 <;> rcases haxes v hvA with hv3 | hv41
    · exact ⟨u, Finset.mem_filter.2 ⟨huA, hu3⟩, v, Finset.mem_filter.2 ⟨hvA, hv3⟩, hEq⟩
    · exfalso
      have hvA41 : v ∈ A41 := Finset.mem_filter.2 ⟨hvA, hv41⟩
      have hv3 : v.val % 3 ≠ 0 := fun h => hdj v hvA41 (Finset.mem_filter.2 ⟨hvA, h⟩)
      rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 3 ∣ 123), hu3] at huv_mod3
      have := Nat.mod_lt v.val (by omega : 0 < 3)
      omega
    · exfalso
      have huA41 : u ∈ A41 := Finset.mem_filter.2 ⟨huA, hu41⟩
      have hu3 : u.val % 3 ≠ 0 := fun h => hdj u huA41 (Finset.mem_filter.2 ⟨huA, h⟩)
      rw [zmod_sub_val_mod (by omega) (by omega) (by decide : 3 ∣ 123), hv3] at huv_mod3
      have := Nat.mod_lt u.val (by omega : 0 < 3)
      omega
    · exfalso
      have huM : u = 41 ∨ u = 82 := by
        have huA41 : u ∈ A41 := Finset.mem_filter.2 ⟨huA, hu41⟩
        rw [hA41_eq] at huA41
        simpa only [Finset.mem_insert, Finset.mem_singleton] using huA41
      have hvM : v = 41 ∨ v = 82 := by
        have hvA41 : v ∈ A41 := Finset.mem_filter.2 ⟨hvA, hv41⟩
        rw [hA41_eq] at hvA41
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hvA41
      rcases huM with rfl | rfl <;> rcases hvM with rfl | rfl
      · exact huv_ne rfl
      · exact absurd huv_mod3 (by decide)
      · exact absurd huv_mod3 (by decide)
      · exact huv_ne rfl
  have hA3_dvd : ∀ x ∈ A3, 3 ∣ x.val := fun x hx => Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 hx).2
  let S := A3.image (divMap 3 41)
  have hSv : IsValidMod S := divMap_valid (by omega) (by omega) (by decide : 3 * 41 = 123)
    (isValidMod_subset hv (Finset.filter_subset _ _)) hA3_dvd
  have hScard : #S = 5 := by
    rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hA3_dvd), hA3_eq5]
  have h3_div : ∀ z : ZMod 123, 3 ∣ z.val → (3 : ZMod 41) * divMap 3 41 z = (z.val : ZMod 41) := by
    intro z hz; dsimp only [divMap]
    rw [show (3 : ZMod 41) = ((3 : ℕ) : ZMod 41) by simp, ← Nat.cast_mul, Nat.mul_div_cancel' hz]
  have hu3 : IsUnit (3 : ZMod 41) := (ZMod.isUnit_iff_coprime 3 41).2 (by decide)
  have hdiv_sub : ∀ x ∈ A3, ∀ y ∈ A3, divMap 3 41 (x - y) = divMap 3 41 x - divMap 3 41 y := by
    intro x hx y hy
    have hmul : (3 : ZMod 41) * (divMap 3 41 (x - y) - (divMap 3 41 x - divMap 3 41 y)) = 0 := by
      have hxy3 : 3 ∣ (x - y).val := by
        rw [Nat.dvd_iff_mod_eq_zero, zmod_sub_val_mod (by omega) (by omega) (by decide : 3 ∣ 123),
          (Finset.mem_filter.1 hx).2, (Finset.mem_filter.1 hy).2]
      have hcast : ((x - y).val : ZMod 41) = (x.val : ZMod 41) - (y.val : ZMod 41) := by
        have hc := map_sub (ZMod.castHom (by decide : 41 ∣ 123) (ZMod 41)) x y
        rwa [hcast_val, hcast_val, hcast_val] at hc
      rw [mul_sub, mul_sub, h3_div _ hxy3, h3_div _ (hA3_dvd x hx), h3_div _ (hA3_dvd y hy), hcast, sub_self]
    exact sub_eq_zero.1 (hu3.mul_left_cancel (by rw [mul_zero]; exact hmul))
  have hS_L : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ u ∈ S, ∃ v ∈ S, 2 * (x - y) = u - v := by
    intro x hx y hy hne
    rcases Finset.mem_image.1 hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.1 hy with ⟨y', hy', rfl⟩
    have hne' : x' ≠ y' := fun h => hne (by rw [h])
    obtain ⟨u', hu', v', hv', hEq⟩ := hA3_L x' hx' y' hy' hne'
    refine ⟨divMap 3 41 u', Finset.mem_image_of_mem _ hu', divMap 3 41 v', Finset.mem_image_of_mem _ hv', ?_⟩
    have h2xy : divMap 3 41 (2 * (x' - y')) = 2 * (divMap 3 41 x' - divMap 3 41 y') := by
      have hmul : (3 : ZMod 41) * (divMap 3 41 (2 * (x' - y')) - 2 * (divMap 3 41 x' - divMap 3 41 y')) = 0 := by
        have h2d : 3 ∣ (2 * (x' - y')).val := by
          rw [Nat.dvd_iff_mod_eq_zero, zmod_two_mul_val_mod (by omega) (by omega) (by decide : 3 ∣ 123),
            zmod_sub_val_mod (by omega) (by omega) (by decide : 3 ∣ 123),
            (Finset.mem_filter.1 hx').2, (Finset.mem_filter.1 hy').2]
        have hcast : ((2 * (x' - y')).val : ZMod 41) = 2 * ((x'.val : ZMod 41) - (y'.val : ZMod 41)) := by
          have hc1 : ZMod.castHom (by decide : 41 ∣ 123) (ZMod 41) (2 * (x' - y')) =
              2 * (ZMod.castHom (by decide : 41 ∣ 123) (ZMod 41) x' - ZMod.castHom (by decide : 41 ∣ 123) (ZMod 41) y') := by
            simp only [map_mul, map_sub, map_ofNat]
          rwa [hcast_val, hcast_val, hcast_val] at hc1
        rw [mul_sub, h3_div _ h2d, show (3 : ZMod 41) * (2 * (divMap 3 41 x' - divMap 3 41 y')) =
          2 * ((3 : ZMod 41) * divMap 3 41 x' - (3 : ZMod 41) * divMap 3 41 y') by ring,
          h3_div _ (hA3_dvd x' hx'), h3_div _ (hA3_dvd y' hy'), hcast, sub_self]
      exact sub_eq_zero.1 (hu3.mul_left_cancel (by rw [mul_zero]; exact hmul))
    rw [← h2xy, hEq, hdiv_sub u' hu' v' hv']
  obtain ⟨a0, ha0S, a1, ha1S, ha01⟩ := Finset.one_lt_card.1 (by omega : 1 < #S)
  have hd0_ne : a1 - a0 ≠ 0 := sub_ne_zero.2 ha01.symm
  have hd0_unit : IsUnit (a1 - a0) := isUnit_iff_ne_zero.2 hd0_ne
  rcases hd0_unit with ⟨u0, hu0⟩
  let T := (S.image (· + (-a0))).image (fun x => ((u0⁻¹ : (ZMod 41)ˣ) : ZMod 41) * x)
  have hTv : IsValidMod T := isValidMod_mul_unit (isValidMod_translate hSv (-a0)) u0⁻¹
  have hTcard : #T = 5 := by
    rw [Finset.card_image_of_injective _ (fun x y h => (u0⁻¹).isUnit.mul_left_cancel h),
      Finset.card_image_of_injective _ (fun x y h => add_right_cancel h), hScard]
  have h0T : (0 : ZMod 41) ∈ T :=
    Finset.mem_image.2 ⟨0, Finset.mem_image.2 ⟨a0, ha0S, by ring⟩, by ring⟩
  have h1T : (1 : ZMod 41) ∈ T := by
    refine Finset.mem_image.2 ⟨a1 - a0, Finset.mem_image.2 ⟨a1, ha1S, by ring⟩, ?_⟩
    rw [← hu0]; exact u0.inv_mul
  have hT_L : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∃ u ∈ T, ∃ v ∈ T, 2 * (x - y) = u - v := by
    intro x hx y hy hne
    rcases Finset.mem_image.1 hx with ⟨x1, hx1, rfl⟩
    rcases Finset.mem_image.1 hx1 with ⟨x0, hx0, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨y1, hy1, rfl⟩
    rcases Finset.mem_image.1 hy1 with ⟨y0, hy0, rfl⟩
    have hne0 : x0 ≠ y0 := fun h => hne (by rw [h])
    obtain ⟨u', hu', v', hv', hEq⟩ := hS_L x0 hx0 y0 hy0 hne0
    refine ⟨((u0⁻¹ : (ZMod 41)ˣ) : ZMod 41) * (u' + -a0),
      Finset.mem_image.2 ⟨u' + -a0, Finset.mem_image.2 ⟨u', hu', rfl⟩, rfl⟩,
      ((u0⁻¹ : (ZMod 41)ˣ) : ZMod 41) * (v' + -a0),
      Finset.mem_image.2 ⟨v' + -a0, Finset.mem_image.2 ⟨v', hv', rfl⟩, rfl⟩, ?_⟩
    linear_combination ((u0⁻¹ : (ZMod 41)ˣ) : ZMod 41) * hEq
  let DT := T.offDiag.image (fun p => p.1 - p.2)
  have hDT_card : #DT = 20 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.offDiag_card, hTcard]
    · intro p hp q hq hEq
      have hp' := Finset.mem_offDiag.1 (Finset.mem_coe.1 hp)
      have hq' := Finset.mem_offDiag.1 (Finset.mem_coe.1 hq)
      have hd := diff_inj hTv (inj2_of_odd (by decide) T) hp'.1 hp'.2.1 hq'.1 hq'.2.1 hp'.2.2 hEq
      exact Prod.ext hd.1 hd.2
  have h1_DT : (1 : ZMod 41) ∈ DT :=
    Finset.mem_image.2 ⟨(1, 0), Finset.mem_offDiag.2 ⟨h1T, h0T, by decide⟩, by ring⟩
  have hDT_mul2 : ∀ d ∈ DT, 2 * d ∈ DT := by
    intro d hd
    rcases Finset.mem_image.1 hd with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_offDiag.1 hxy with ⟨hx, hy, hne⟩
    obtain ⟨u, hu, v, hv, hEq⟩ := hT_L x hx y hy hne
    have huv_ne : u ≠ v := by
      intro h; subst h; rw [sub_self] at hEq
      exact hne (inj2_of_odd (by decide) T (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (by linear_combination hEq))
    exact Finset.mem_image.2 ⟨(u, v), Finset.mem_offDiag.2 ⟨hu, hv, huv_ne⟩, hEq.symm⟩
  have hpow_DT : ∀ k : ℕ, (2 : ZMod 41) ^ k ∈ DT := by
    intro k; induction k with
    | zero => simpa using h1_DT
    | succ k ih => rw [pow_succ']; exact hDT_mul2 _ ih
  have hH_sub_DT : z41H.toFinset ⊆ DT := by
    intro d hd
    rcases List.mem_map.1 (List.mem_toFinset.1 hd) with ⟨k, _, rfl⟩
    exact hpow_DT k
  have hH_card : #z41H.toFinset = 20 := by
    rw [List.toFinset_card_of_nodup z41H_nodup]; decide
  have hDT_eq_H : DT = z41H.toFinset := (Finset.eq_of_subset_of_card_le hH_sub_DT (by omega)).symm
  have hdiff_H : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a - b ∈ z41H := by
    intro a ha b hb hab
    have hmem : a - b ∈ DT := Finset.mem_image.2 ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩, rfl⟩
    rw [hDT_eq_H, List.mem_toFinset] at hmem
    exact hmem
  let Trest := (T.erase 0).erase 1
  have h1_er : (1 : ZMod 41) ∈ T.erase 0 := Finset.mem_erase.2 ⟨by decide, h1T⟩
  have hTrest_card : #Trest = 3 := by
    rw [Finset.card_erase_of_mem h1_er, Finset.card_erase_of_mem h0T, hTcard]
  obtain ⟨x, y, z, hxy, hxz, hyz, hTrest_eq⟩ := Finset.card_eq_three.1 hTrest_card
  have hmem_cands : ∀ w ∈ Trest, w ∈ z41Cands := by
    intro w hw
    have hw1 : w ≠ 1 := (Finset.mem_erase.1 hw).1
    have hw0 : w ≠ 0 := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hw)).1
    have hwT : w ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
    have hwH : w ∈ z41H := by simpa using hdiff_H w hwT 0 h0T hw0
    have hw1H : w - 1 ∈ z41H := hdiff_H w hwT 1 h1T hw1
    simp only [z41Cands, List.mem_filter, decide_eq_true_eq]
    exact ⟨hwH, hw1H⟩
  have hxR : x ∈ Trest := hTrest_eq ▸ by simp
  have hyR : y ∈ Trest := hTrest_eq ▸ by simp
  have hzR : z ∈ Trest := hTrest_eq ▸ by simp
  have hxT : x ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxR)
  have hyT : y ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyR)
  have hzT : z ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzR)
  have hmem_list_iff : ∀ w : ZMod 41, w ∈ ([0, 1, x, y, z] : List (ZMod 41)) → w ∈ T := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hT_valid_props :
      (∀ a ∈ ([0, 1, x, y, z] : List (ZMod 41)),
        ∀ b ∈ ([0, 1, x, y, z] : List (ZMod 41)),
        ∀ c ∈ ([0, 1, x, y, z] : List (ZMod 41)),
        ∀ d ∈ ([0, 1, x, y, z] : List (ZMod 41)),
        c ≠ d → a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      (∀ a ∈ ([0, 1, x, y, z] : List (ZMod 41)),
        ∀ b ∈ ([0, 1, x, y, z] : List (ZMod 41)),
        ∀ c ∈ ([0, 1, x, y, z] : List (ZMod 41)),
        a + b = 2 * c → a = c ∧ b = c) :=
    ⟨fun a ha b hb c hc d hd hcd hsum =>
        sidon_of_valid hTv (hmem_list_iff a ha) (hmem_list_iff b hb) (hmem_list_iff c hc) (hmem_list_iff d hd) hcd hsum,
     fun a ha b hb c hc hsum =>
        no_3ap hTv (inj2_of_odd (by decide) T) (hmem_list_iff a ha) (hmem_list_iff b hb) (hmem_list_iff c hc) hsum⟩
  exact z41_no_sidon_u0 x (hmem_cands x hxR) y (hmem_cands y hyR) z (hmem_cands z hzR)
    hxy hxz hyz (hdiff_H x hxT y hyT hxy) (hdiff_H x hxT z hzT hxz) (hdiff_H y hyT z hzT hyz) hT_valid_props

private lemma no_valid_8_mod_246_on_3_41 {A : Finset (ZMod 246)} (hv : IsValidMod A)
    (hcard : #A = 8) (haxes : ∀ x ∈ A, x.val % 3 = 0 ∨ x.val % 41 = 0) : False := by
  obtain ⟨A123, hc123, hv123, ha123⟩ :=
    descent_preserves_axes (M := 123) (by omega) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hv hcard (by omega) (by omega) (by decide) haxes
  exact no_valid_7_mod_123_on_3_41 hv123 hc123 ha123

private lemma key_z245_1 : checkKey2 5 7 1 4 3 7 true = true := by decide +kernel
private lemma key_z245_2 : checkKey2 5 7 1 3 4 7 true = true := by decide +kernel
private lemma key_z245_3 : checkKey2 5 7 2 3 3 7 true = true := by decide +kernel

private lemma no_valid_8_mod_245_on_5_7_with_center {A : Finset (ZMod 245)} (hv : IsValidMod A)
    (hcard : #A = 8) (haxes : ∀ x ∈ A, x.val % 5 = 0 ∨ x.val % 7 = 0)
    (hcen : ∃ x ∈ A, x.val % 5 = 0 ∧ x.val % 7 = 0) : False := by
  classical
  let A0 := A.filter (fun x => x.val % 5 = 0 ∧ x.val % 7 = 0)
  let A1 := A.filter (fun x => x.val % 5 ≠ 0 ∧ x.val % 7 = 0)
  let A2 := A.filter (fun x => x.val % 5 = 0 ∧ x.val % 7 ≠ 0)
  let A7 := A.filter (fun x => x.val % 7 = 0)
  let A5 := A.filter (fun x => x.val % 5 = 0)
  have hA7_le : #A7 ≤ 5 := by
    by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 6 ≤ #A7)
    have hSv := isValidMod_subset hv (hSsub.trans (Finset.filter_subset _ _))
    have hSdvd : ∀ x ∈ S, 7 ∣ x.val := fun x hx => Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
    have himg_v := divMap_valid (by omega : 0 < 7) (by omega : 0 < 35) (by decide : 7 * 35 = 245) hSv hSdvd
    have himg_c : #(S.image (divMap 7 35)) = 6 := by
      rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
    have hcan := canHoldGen_sound 6 (by omega) (by omega : 0 < 35) himg_v himg_c
    have hfalse : canHoldGen 35 6 = false := by decide
    rw [hfalse] at hcan; cases hcan
  have hA5_le : #A5 ≤ 5 := by
    by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 6 ≤ #A5)
    have hSv := isValidMod_subset hv (hSsub.trans (Finset.filter_subset _ _))
    have hSdvd : ∀ x ∈ S, 5 ∣ x.val := fun x hx => Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
    have himg_v := divMap_valid (by omega : 0 < 5) (by omega : 0 < 49) (by decide : 5 * 49 = 245) hSv hSdvd
    have himg_c : #(S.image (divMap 5 49)) = 6 := by
      rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
    have hcan := canHoldGen_sound 6 (by omega) (by omega : 0 < 49) himg_v himg_c
    have hfalse : canHoldGen 49 6 = false := by decide
    rw [hfalse] at hcan; cases hcan
  have hA7_eq : #A7 = #A0 + #A1 := by
    have h1 : A7 = A0 ∪ A1 := by
      ext x; simp only [A7, A0, A1, Finset.mem_union, Finset.mem_filter]
      by_cases h5 : x.val % 5 = 0 <;> tauto
    have hdj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]; intro x h0 h1
      exact (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h0).2.1
    rw [h1, Finset.card_union_of_disjoint hdj]
  have hA5_eq : #A5 = #A0 + #A2 := by
    have h1 : A5 = A0 ∪ A2 := by
      ext x; simp only [A5, A0, A2, Finset.mem_union, Finset.mem_filter]
      by_cases h7 : x.val % 7 = 0 <;> tauto
    have hdj : Disjoint A0 A2 := by
      rw [Finset.disjoint_left]; intro x h0 h2
      exact (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h0).2.2
    rw [h1, Finset.card_union_of_disjoint hdj]
  have hsum_all : #A0 + #A1 + #A2 = 8 := by
    have hu : A7 ∪ A5 = A := by
      ext x; simp only [A7, A5, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; rcases haxes x hx with h5 | h7
        · exact Or.inr ⟨hx, h5⟩
        · exact Or.inl ⟨hx, h7⟩
    have hi : A7 ∩ A5 = A0 := by
      ext x; simp only [A7, A5, A0, Finset.mem_inter, Finset.mem_filter]; tauto
    have hc := Finset.card_union_add_card_inter A7 A5
    rw [hu, hi, hcard, hA7_eq, hA5_eq] at hc
    omega
  have hc0_pos : 1 ≤ #A0 := by
    rcases hcen with ⟨x, hxA, h5, h7⟩
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hxA, h5, h7⟩⟩
  have hinj2 := inj2_of_odd (by decide : 245 % 2 = 1) A
  have hcases : (#A0 = 1 ∧ #A1 = 4 ∧ #A2 = 3) ∨ (#A0 = 1 ∧ #A1 = 3 ∧ #A2 = 4) ∨
      (#A0 = 2 ∧ #A1 = 3 ∧ #A2 = 3) := by omega
  rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact checkKey2_sound (by omega : 0 < 245) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hv hinj2 (by omega) (by omega) haxes h0 h1 (by omega) h2 (by omega) true key_z245_1
  · exact checkKey2_sound (by omega : 0 < 245) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hv hinj2 (by omega) (by omega) haxes h0 h1 (by omega) h2 (by omega) true key_z245_2
  · exact checkKey2_sound (by omega : 0 < 245) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) hv hinj2 (by omega) (by omega) haxes h0 h1 (by omega) h2 (by omega) true key_z245_3

private lemma no_valid_9_mod_498_0_1_2_6 {A : Finset (ZMod 498)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod 498)))
    (hk1 : #(A.filter fun x => x.val % 2 ≠ 0 ∧ x.val % 3 = 0 ∧ x.val % 83 = 0) = 1)
    (hk2 : #(A.filter fun x => x.val % 2 = 0 ∧ x.val % 3 ≠ 0 ∧ x.val % 83 = 0) = 2) : False := by
  let B1 := A.filter (fun x => x.val % 2 ≠ 0 ∧ x.val % 3 = 0 ∧ x.val % 83 = 0)
  let B2 := A.filter (fun x => x.val % 2 = 0 ∧ x.val % 3 ≠ 0 ∧ x.val % 83 = 0)
  have hB1_sub : B1 ⊆ ({249} : Finset (ZMod 498)) := by
    intro x hx
    have h := (Finset.mem_filter.1 hx).2
    have hxlt : x.val < 498 := ZMod.val_lt x
    have hv249 : x.val = 249 := by omega
    exact Finset.mem_singleton.2 (by rw [← ZMod.natCast_zmod_val x, hv249, Nat.cast_ofNat])
  have hB1_eq : B1 = {249} := Finset.eq_of_subset_of_card_le hB1_sub (by rw [hk1]; decide)
  have hB2_sub : B2 ⊆ ({166, 332} : Finset (ZMod 498)) := by
    intro x hx
    have h := (Finset.mem_filter.1 hx).2
    have hxlt : x.val < 498 := ZMod.val_lt x
    have hcases : x.val = 166 ∨ x.val = 332 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with h1 | h2
    · left; rw [← ZMod.natCast_zmod_val x, h1, Nat.cast_ofNat]
    · right; rw [← ZMod.natCast_zmod_val x, h2, Nat.cast_ofNat]
  have hB2_eq : B2 = {166, 332} := Finset.eq_of_subset_of_card_le hB2_sub (by rw [hk2]; decide)
  have h249A : (249 : ZMod 498) ∈ A := (Finset.mem_filter.1 (hB1_eq ▸ by simp : (249 : ZMod 498) ∈ B1)).1
  have h166A : (166 : ZMod 498) ∈ A := (Finset.mem_filter.1 (hB2_eq ▸ by simp : (166 : ZMod 498) ∈ B2)).1
  have h332A : (332 : ZMod 498) ∈ A := (Finset.mem_filter.1 (hB2_eq ▸ by simp : (332 : ZMod 498) ∈ B2)).1
  have h3ap := no_3ap hv hinj2 h166A h332A h249A (by decide : (166 : ZMod 498) + 332 = 2 * 249)
  have hne : (166 : ZMod 498) ≠ 249 := by decide
  exact hne h3ap.1

private def checkEven3PrimeCanHoldGen8 : Bool :=
  (List.range' 128 124).all fun M =>
    if canHoldGen M 8 && ((smallPrimeFactors (2 * M)).length == 3) then
      [238, 240, 245, 246, 247, 249].contains M
    else true

private lemma even_3prime_canHoldGen8_ok : checkEven3PrimeCanHoldGen8 = true := by decide +kernel

private lemma antipodal_free_of_onAxes {N p q r : ℕ} (hlo : 256 ≤ N) (hhi : N < 504)
    (hpq : p < q) (hqr : q < r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (dp : p ∣ N) (dq : q ∣ N) (dr : r ∣ N) (hset : N.primeFactors = {p, q, r})
    {A : Finset (ZMod N)} (hA : #A = 9) (hv : IsValidMod A)
    (haxes : ∀ x ∈ A, (x.val % p = 0 ∧ x.val % q = 0) ∨
      (x.val % p = 0 ∧ x.val % r = 0) ∨ (x.val % q = 0 ∧ x.val % r = 0)) :
    Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)) := by
  by_cases hodd : N % 2 = 1
  · exact inj2_of_odd hodd A
  · by_contra hnot
    obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
    have hMpos : 0 < M := by omega
    let _ : NeZero (2 * M) := ⟨by omega⟩
    let _ : NeZero M := ⟨by omega⟩
    have h2mem : 2 ∈ (2 * M).primeFactors := Nat.prime_two.mem_primeFactors' (dvd_mul_right 2 M)
    rw [hset] at h2mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2mem
    have hp2 : p = 2 := by
      have hpge : 2 ≤ p := hp.two_le
      omega
    subst hp2
    have hq_odd : q % 2 = 1 := by
      rcases hq.eq_two_or_odd with rfl | hodd'
      · omega
      · exact hodd'
    have hr_odd : r % 2 = 1 := by
      rcases hr.eq_two_or_odd with rfl | hodd'
      · omega
      · exact hodd'
    have dqM : q ∣ M := ((Nat.coprime_two_left).2 (Nat.odd_iff.2 hq_odd)).symm.dvd_of_dvd_mul_left dq
    have drM : r ∣ M := ((Nat.coprime_two_left).2 (Nat.odd_iff.2 hr_odd)).symm.dvd_of_dvd_mul_left dr
    obtain ⟨a, haA, haMA, hAred_card, hAred_v⟩ := antipodal_descent hMpos hv hnot
    let cast := ZMod.castHom (dvd_mul_left M 2) (ZMod M)
    let Ared := (A.erase (a + (M : ZMod (2 * M)))).image cast
    have hAred_c8 : #Ared = 8 := by dsimp only [Ared, cast]; omega
    have hcast_val' : ∀ x : ZMod (2 * M), (cast x).val = x.val % M := by
      intro x; dsimp only [cast]; nth_rw 1 [← ZMod.natCast_zmod_val x]; rw [map_natCast, ZMod.val_natCast]
    have hAred_axes : ∀ y ∈ Ared, y.val % q = 0 ∨ y.val % r = 0 := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨x, hxE, rfl⟩
      have hxA : x ∈ A := Finset.mem_of_mem_erase hxE
      rw [hcast_val']
      rcases haxes x hxA with ⟨_, hxq⟩ | ⟨_, hxr⟩ | ⟨hxq, _⟩
      · left; rw [Nat.mod_mod_of_dvd _ dqM]; exact hxq
      · right; rw [Nat.mod_mod_of_dvd _ drM]; exact hxr
      · left; rw [Nat.mod_mod_of_dvd _ dqM]; exact hxq
    have hAred_cen_of_odd : M % 2 = 1 → ∃ y ∈ Ared, y.val % q = 0 ∧ y.val % r = 0 := by
      intro hModd
      have hMne : (M : ZMod (2 * M)) ≠ 0 := zmod_M_ne_zero hMpos
      have ha_ne : a ≠ a + (M : ZMod (2 * M)) := fun h => hMne (by linear_combination -h)
      have hcast_a : cast a ∈ Ared := Finset.mem_image_of_mem cast (Finset.mem_erase.2 ⟨ha_ne, haA⟩)
      have hM_mod_q : (M : ZMod (2 * M)).val % q = 0 := by
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ dq, Nat.dvd_iff_mod_eq_zero.1 dqM]
      have hM_mod_r : (M : ZMod (2 * M)).val % r = 0 := by
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ dr, Nat.dvd_iff_mod_eq_zero.1 drM]
      have hM_mod_2 : (M : ZMod (2 * M)).val % 2 = 1 := by
        rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 M)]; exact hModd
      have hpar_diff : (a + (M : ZMod (2 * M))).val % 2 ≠ a.val % 2 := by
        rw [zmod_add_val_mod (by omega) (by omega) (dvd_mul_right 2 M), hM_mod_2]; omega
      have hsame_q : (a + (M : ZMod (2 * M))).val % q = a.val % q := by
        rw [zmod_add_val_mod (by omega) hq.pos dq, hM_mod_q, add_zero, Nat.mod_mod]
      have hsame_r : (a + (M : ZMod (2 * M))).val % r = a.val % r := by
        rw [zmod_add_val_mod (by omega) hr.pos dr, hM_mod_r, add_zero, Nat.mod_mod]
      have ha_qr : a.val % q = 0 ∧ a.val % r = 0 := by
        by_cases ha2 : a.val % 2 = 0
        · have haM2 : (a + (M : ZMod (2 * M))).val % 2 ≠ 0 := by omega
          rcases haxes (a + (M : ZMod (2 * M))) haMA with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨hq0, hr0⟩
          · exact (haM2 h0).elim
          · exact (haM2 h0).elim
          · exact ⟨hsame_q.symm.trans hq0, hsame_r.symm.trans hr0⟩
        · rcases haxes a haA with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨hq0, hr0⟩
          · exact (ha2 h0).elim
          · exact (ha2 h0).elim
          · exact ⟨hq0, hr0⟩
      refine ⟨cast a, hcast_a, ?_, ?_⟩
      · rw [hcast_val', Nat.mod_mod_of_dvd _ dqM]; exact ha_qr.1
      · rw [hcast_val', Nat.mod_mod_of_dvd _ drM]; exact ha_qr.2
    have hcan := canHoldGen_sound 8 (by omega) hMpos hAred_v hAred_c8
    have hspf : smallPrimeFactors (2 * M) = [2, q, r] :=
      smallPrimeFactors_eq_three (by omega) hpq hqr hset
    have hM_range : M ∈ List.range' 128 124 := by
      rw [List.mem_range']; exact ⟨M - 128, by omega, by omega⟩
    have hcheck := List.all_eq_true.1 even_3prime_canHoldGen8_ok M hM_range
    have hcond : (canHoldGen M 8 && ((smallPrimeFactors (2 * M)).length == 3)) = true := by
      rw [hcan, hspf]; rfl
    rw [if_pos hcond] at hcheck
    have hM_mem : M ∈ ([238, 240, 245, 246, 247, 249] : List ℕ) :=
      List.contains_iff_mem.1 hcheck
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM_mem
    rcases hM_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · have hqr_eq : [2, q, r] = [2, 7, 17] := hspf.symm.trans (by decide +kernel)
      simp only [List.cons.injEq, and_true] at hqr_eq
      rcases hqr_eq with ⟨_, rfl, rfl⟩
      exact no_valid_8_mod_238_on_7_17 hAred_v hAred_c8 hAred_axes
    · have hqr_eq : [2, q, r] = [2, 3, 5] := hspf.symm.trans (by decide +kernel)
      simp only [List.cons.injEq, and_true] at hqr_eq
      rcases hqr_eq with ⟨_, rfl, rfl⟩
      exact no_valid_8_mod_240_on_3_5 hAred_v hAred_c8 hAred_axes
    · have hqr_eq : [2, q, r] = [2, 5, 7] := hspf.symm.trans (by decide +kernel)
      simp only [List.cons.injEq, and_true] at hqr_eq
      rcases hqr_eq with ⟨_, rfl, rfl⟩
      exact no_valid_8_mod_245_on_5_7_with_center hAred_v hAred_c8 hAred_axes (hAred_cen_of_odd (by decide))
    · have hqr_eq : [2, q, r] = [2, 3, 41] := hspf.symm.trans (by decide +kernel)
      simp only [List.cons.injEq, and_true] at hqr_eq
      rcases hqr_eq with ⟨_, rfl, rfl⟩
      exact no_valid_8_mod_246_on_3_41 hAred_v hAred_c8 hAred_axes
    · have hqr_eq : [2, q, r] = [2, 13, 19] := hspf.symm.trans (by decide +kernel)
      simp only [List.cons.injEq, and_true] at hqr_eq
      rcases hqr_eq with ⟨_, rfl, rfl⟩
      classical
      let S13 := Ared.filter (fun y => y.val % 13 = 0)
      let S19 := Ared.filter (fun y => y.val % 19 = 0)
      have h13_le : #S13 ≤ 4 := by
        by_contra hgt
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ #S13)
        have hSv := isValidMod_subset hAred_v (hSsub.trans (Finset.filter_subset _ _))
        have hSdvd : ∀ x ∈ S, 13 ∣ x.val := fun x hx => Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
        have himg_v := divMap_valid (by omega : 0 < 13) (by omega : 0 < 19) (by decide : 13 * 19 = 247) hSv hSdvd
        have himg_c : #(S.image (divMap 13 19)) = 5 := by
          rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
        have hcan' := canHoldGen_sound 5 (by omega) (by omega : 0 < 19) himg_v himg_c
        have hfalse : canHoldGen 19 5 = false := by decide
        rw [hfalse] at hcan'; cases hcan'
      have h19_le : #S19 ≤ 3 := by
        by_contra hgt
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ #S19)
        have hSv := isValidMod_subset hAred_v (hSsub.trans (Finset.filter_subset _ _))
        have hSdvd : ∀ x ∈ S, 19 ∣ x.val := fun x hx => Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
        have himg_v := divMap_valid (by omega : 0 < 19) (by omega : 0 < 13) (by decide : 19 * 13 = 247) hSv hSdvd
        have himg_c : #(S.image (divMap 19 13)) = 4 := by
          rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
        have hcan' := canHoldGen_sound 4 (by omega) (by omega : 0 < 13) himg_v himg_c
        have hfalse : canHoldGen 13 4 = false := by decide
        rw [hfalse] at hcan'; cases hcan'
      have hu : S13 ∪ S19 = Ared := by
        ext y; simp only [S13, S19, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
        · intro hy; rcases hAred_axes y hy with h13 | h19
          · exact Or.inl ⟨hy, h13⟩
          · exact Or.inr ⟨hy, h19⟩
      have hcu := Finset.card_union_le S13 S19
      rw [hu, hAred_c8] at hcu
      omega
    · have hqr_eq : [2, q, r] = [2, 3, 83] := hspf.symm.trans (by decide +kernel)
      simp only [List.cons.injEq, and_true] at hqr_eq
      rcases hqr_eq with ⟨_, rfl, rfl⟩
      classical
      let S3 := Ared.filter (fun y => y.val % 3 = 0)
      let S83 := Ared.filter (fun y => y.val % 83 = 0)
      have h3_le : #S3 ≤ 6 := by
        by_contra hgt
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 7 ≤ #S3)
        have hSv := isValidMod_subset hAred_v (hSsub.trans (Finset.filter_subset _ _))
        have hSdvd : ∀ x ∈ S, 3 ∣ x.val := fun x hx => Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
        have himg_v := divMap_valid (by omega : 0 < 3) (by omega : 0 < 83) (by decide : 3 * 83 = 249) hSv hSdvd
        have himg_c : #(S.image (divMap 3 83)) = 7 := by
          rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
        have hcan' := canHoldGen_sound 7 (by omega) (by omega : 0 < 83) himg_v himg_c
        have hfalse : canHoldGen 83 7 = false := by decide
        rw [hfalse] at hcan'; cases hcan'
      have h83_le : #S83 ≤ 2 := by
        by_contra hgt
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #S83)
        have hSv := isValidMod_subset hAred_v (hSsub.trans (Finset.filter_subset _ _))
        have hSdvd : ∀ x ∈ S, 83 ∣ x.val := fun x hx => Nat.dvd_iff_mod_eq_zero.2 (Finset.mem_filter.1 (hSsub hx)).2
        have himg_v := divMap_valid (by omega : 0 < 83) (by omega : 0 < 3) (by decide : 83 * 3 = 249) hSv hSdvd
        have himg_c : #(S.image (divMap 83 3)) = 3 := by
          rw [Finset.card_image_of_injOn (divMap_injOn (by omega) (by omega) (by decide) hSdvd), hScard]
        have hcan' := canHoldGen_sound 3 (by omega) (by omega : 0 < 3) himg_v himg_c
        have hfalse : canHoldGen 3 3 = false := by decide
        rw [hfalse] at hcan'; cases hcan'
      have hu : S3 ∪ S83 = Ared := by
        ext y; simp only [S3, S83, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
        · intro hy; rcases hAred_axes y hy with h3 | h83
          · exact Or.inl ⟨hy, h3⟩
          · exact Or.inr ⟨hy, h83⟩
      obtain ⟨yc, hycA, hyc3, hyc83⟩ := hAred_cen_of_odd (by decide)
      have hpos_i : 1 ≤ #(S3 ∩ S83) :=
        Finset.card_pos.2 ⟨yc, Finset.mem_inter.2 ⟨Finset.mem_filter.2 ⟨hycA, hyc3⟩, Finset.mem_filter.2 ⟨hycA, hyc83⟩⟩⟩
      have hcu := Finset.card_union_add_card_inter S3 S83
      rw [hu, hAred_c8] at hcu
      omega

end SpecialTwoAxisLemmas

section FinalDispatch

private lemma key_2 : checkKey2 2 3 4 3 2 66 true = true := by decide +kernel
private lemma key_3 : checkKey2 2 3 5 2 2 69 true = true := by decide +kernel
private lemma key_4 : checkKey3 2 3 5 0 2 2 5 16 false = true := by decide +kernel
private lemma key_5 : checkKey3 2 3 5 0 2 3 4 16 false = true := by decide +kernel
private lemma key_6 : checkKey3 2 3 5 0 2 4 3 16 false = true := by decide +kernel
private lemma key_7 : checkKey3 2 3 5 0 3 3 3 16 false = true := by decide +kernel
private lemma key_8 : checkKey3 2 3 5 1 2 3 3 16 true = true := by decide +kernel
private lemma key_11 : checkKey3 2 5 7 0 1 3 5 7 false = true := by decide +kernel
private lemma key_12 : checkKey3 2 5 7 0 1 4 4 7 false = true := by decide +kernel
private lemma key_13 : checkKey3 2 5 7 0 2 3 4 7 false = true := by decide +kernel
private lemma key_14 : checkKey2 2 11 3 2 4 20 true = true := by decide +kernel
private lemma key_15 : checkKey2 3 5 3 2 4 32 true = true := by decide +kernel
private lemma key_16 : checkKey2 3 5 4 2 3 33 true = true := by decide +kernel
private lemma key_18 : checkKey1 7 5 4 54 true = true := by decide +kernel
private lemma key_19 : checkKey1 7 6 3 70 true = true := by decide +kernel
private lemma key_21 : checkKey1 13 5 4 36 true = true := by decide +kernel
private lemma key_22 : checkKey2 3 13 2 2 5 12 false = true := by decide +kernel
private lemma key_23 : checkKey1 19 4 5 24 true = true := by decide +kernel

private def matchK1 (p c0 k1 cap pr kc0 kk1 kcap : ℕ) : Bool :=
  (p == pr) && (c0 == kc0) && (k1 == kk1) && decide (cap ≤ kcap)

private def matchK2 (p q c0 k1 k2 cap kp kq kc0 kk1 kk2 kcap : ℕ) : Bool :=
  (p == kp) && (q == kq) && (c0 == kc0) && (k1 == kk1) && (k2 == kk2) && decide (cap ≤ kcap)

private def matchK3 (p q r c0 k1 k2 k3 cap kp kq kr kc0 kk1 kk2 kk3 kcap : ℕ) : Bool :=
  (p == kp) && (q == kq) && (r == kr) && (c0 == kc0) && (k1 == kk1) && (k2 == kk2) && (k3 == kk3) &&
    decide (cap ≤ kcap)

private def k1Killed (N a c0 k1 : ℕ) : Bool :=
  matchK1 a c0 k1 (N / a) 7 5 4 54
  || matchK1 a c0 k1 (N / a) 7 6 3 70
  || matchK1 a c0 k1 (N / a) 13 5 4 36
  || matchK1 a c0 k1 (N / a) 19 4 5 24

private def k2Killed (N a b c0 k1 k2 : ℕ) : Bool :=
  matchK2 a b c0 k1 k2 (N / (a * b)) 2 3 4 3 2 66
  || matchK2 a b c0 k1 k2 (N / (a * b)) 2 3 5 2 2 69
  || matchK2 a b c0 k1 k2 (N / (a * b)) 2 11 3 2 4 20
  || matchK2 a b c0 k1 k2 (N / (a * b)) 3 5 3 2 4 32
  || matchK2 a b c0 k1 k2 (N / (a * b)) 3 5 4 2 3 33
  || matchK2 a b c0 k1 k2 (N / (a * b)) 3 13 2 2 5 12

private def k3Killed (N p q r c0 k1 k2 k3 : ℕ) : Bool :=
  matchK3 p q r c0 k1 k2 k3 (N / (p * q * r)) 2 3 5 0 2 2 5 16
  || matchK3 p q r c0 k1 k2 k3 (N / (p * q * r)) 2 3 5 0 2 3 4 16
  || matchK3 p q r c0 k1 k2 k3 (N / (p * q * r)) 2 3 5 0 2 4 3 16
  || matchK3 p q r c0 k1 k2 k3 (N / (p * q * r)) 2 3 5 0 3 3 3 16
  || matchK3 p q r c0 k1 k2 k3 (N / (p * q * r)) 2 3 5 1 2 3 3 16
  || matchK3 p q r c0 k1 k2 k3 (N / (p * q * r)) 2 5 7 0 1 3 5 7
  || matchK3 p q r c0 k1 k2 k3 (N / (p * q * r)) 2 5 7 0 1 4 4 7
  || matchK3 p q r c0 k1 k2 k3 (N / (p * q * r)) 2 5 7 0 2 3 4 7

private def tupleKilled (N p q r c0 k1 k2 k3 : ℕ) : Bool :=
  !canHoldAF (N / (p * q * r)) c0 false
  || !canHoldAF (N / (q * r)) (c0 + k1) ((p == 2) && decide (2 ≤ c0) && decide (2 ≤ k1))
  || !canHoldAF (N / (p * r)) (c0 + k2) false
  || !canHoldAF (N / (p * q)) (c0 + k3) false
  || !canHoldAF (N / r) (c0 + k1 + k2) ((p == 2) && decide (2 ≤ k1) && decide (2 ≤ c0 + k2))
  || !canHoldAF (N / q) (c0 + k1 + k3) ((p == 2) && decide (2 ≤ k1) && decide (2 ≤ c0 + k3))
  || !canHoldAF (N / p) (c0 + k2 + k3) false
  || ((N == 476) && (c0 + k2 + k3 == 8))
  || ((N == 480) && (c0 + k2 + k3 == 8))
  || ((N == 490) && (c0 + k2 + k3 == 8) && decide (1 ≤ c0))
  || ((N == 492) && (c0 + k2 + k3 == 8))
  || ((N == 498) && (c0 == 0) && (k1 == 1) && (k2 == 2) && (k3 == 6))
  || k1Killed N r (c0 + k1 + k2) k3
  || k2Killed N p q (c0 + k3) k1 k2
  || k2Killed N p r (c0 + k2) k1 k3
  || k2Killed N q r (c0 + k1) k2 k3
  || k3Killed N p q r c0 k1 k2 k3

private def checkAll3PrimeTuples : Bool :=
  (List.range' 256 248).all fun N =>
    match smallPrimeFactors N with
    | [p, q, r] =>
      (List.range 7).all fun c0 =>
        (List.range' 1 8).all fun k1 =>
          (List.range' 1 8).all fun k2 =>
            if c0 + k1 + k2 < 9 then
              tupleKilled N p q r c0 k1 k2 (9 - c0 - k1 - k2)
            else true
    | _ => true

private lemma all_3prime_tuples_killed : checkAll3PrimeTuples = true := by decide +kernel

private lemma subgroup_canHoldAF {N d k : ℕ} (hN : 0 < N) (hd_pos : 0 < d) (hd : d ∣ N)
    {A S : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (hSsub : S ⊆ A) (hScard : #S = k) (hk8 : k ≤ 8)
    (hSdvd : ∀ x ∈ S, d ∣ x.val) (kb : Bool)
    (hkb : kb = true → 2 ≤ #(S.filter fun x => x.val % 2 = 0) ∧
      2 ≤ #(S.filter fun x => x.val % 2 = 1) ∧ d % 2 = 1) :
    canHoldAF (N / d) k kb = true := by
  classical
  let M := N / d
  have hmul : d * M = N := Nat.mul_div_cancel' hd
  have hMpos : 0 < M := Nat.div_pos (Nat.le_of_dvd hN hd) hd_pos
  have hinj_div := divMap_injOn hd_pos hMpos hmul hSdvd
  let S' := S.image (divMap d M)
  have hS'v : IsValidMod S' := divMap_valid hd_pos hMpos hmul (isValidMod_subset hv hSsub) hSdvd
  have hS'inj2 : Set.InjOn (fun y => 2 * y) (S' : Set (ZMod M)) :=
    divMap_inj2 hd_pos hMpos hmul hSdvd (hinj2.mono (Finset.coe_subset.2 hSsub))
  have hS'card : #S' = k := by
    rw [Finset.card_image_of_injOn hinj_div, hScard]
  refine canHoldAF_sound k hk8 hMpos hS'v hS'inj2 hS'card kb fun htrue => ?_
  rcases hkb htrue with ⟨he2, ho2, hd_odd⟩
  have hpar_eq : ∀ x ∈ S, (divMap d M x).val % 2 = x.val % 2 := by
    intro x hx
    rw [divMap_val hd_pos hMpos hmul x]
    have hx_eq : d * (x.val / d) = x.val := Nat.mul_div_cancel' (hSdvd x hx)
    calc (x.val / d) % 2 = ((d % 2) * ((x.val / d) % 2)) % 2 := by rw [hd_odd, one_mul, Nat.mod_mod]
      _ = (d * (x.val / d)) % 2 := (Nat.mul_mod d (x.val / d) 2).symm
      _ = x.val % 2 := by rw [hx_eq]
  have hfil_le : ∀ r : ℕ, #(S.filter fun x => x.val % 2 = r) ≤ #(S'.filter fun y => y.val % 2 = r) := by
    intro r
    let Fr := S.filter fun x => x.val % 2 = r
    have hsub : Fr.image (divMap d M) ⊆ S'.filter fun y => y.val % 2 = r := by
      intro y hy
      rcases Finset.mem_image.1 hy with ⟨x, hxF, rfl⟩
      have hxS : x ∈ S := (Finset.mem_filter.1 hxF).1
      have hxr : x.val % 2 = r := (Finset.mem_filter.1 hxF).2
      exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hxS, (hpar_eq x hxS).trans hxr⟩
    have hcard_eq : #(Fr.image (divMap d M)) = #Fr :=
      Finset.card_image_of_injOn (hinj_div.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))
    calc #Fr = #(Fr.image (divMap d M)) := hcard_eq.symm
      _ ≤ #(S'.filter fun y => y.val % 2 = r) := Finset.card_le_card hsub
  exact ⟨le_trans he2 (hfil_le 0), le_trans ho2 (hfil_le 1)⟩

private lemma k1Killed_sound {N a c0 k1 : ℕ} (hN : 0 < N) (ha : a.Prime) (da : a ∣ N)
    {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hA : #A = 9)
    (hc0 : #(A.filter fun x => x.val % a = 0) = c0)
    (hk1 : #(A.filter fun x => x.val % a ≠ 0) = k1) (hk1_pos : 1 ≤ k1)
    (hk : k1Killed N a c0 k1 = true) : False := by
  unfold k1Killed matchK1 at hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
  rcases hk with ((⟨⟨⟨rfl, rfl⟩, rfl⟩, hcap⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, hcap⟩) |
    ⟨⟨⟨rfl, rfl⟩, rfl⟩, hcap⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, hcap⟩
  · exact checkKey1_sound hN ha da hcap hv hinj2 (by omega) (by omega) hc0 hk1 hk1_pos true key_18
  · exact checkKey1_sound hN ha da hcap hv hinj2 (by omega) (by omega) hc0 hk1 hk1_pos true key_19
  · exact checkKey1_sound hN ha da hcap hv hinj2 (by omega) (by omega) hc0 hk1 hk1_pos true key_21
  · exact checkKey1_sound hN ha da hcap hv hinj2 (by omega) (by omega) hc0 hk1 hk1_pos true key_23

private lemma k2Killed_sound {N a b c0 k1 k2 : ℕ} (hN : 0 < N)
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (da : a ∣ N) (db : b ∣ N)
    {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hA : #A = 9)
    (haxes : ∀ x ∈ A, x.val % a = 0 ∨ x.val % b = 0)
    (hc0 : #(A.filter fun x => x.val % a = 0 ∧ x.val % b = 0) = c0)
    (hk1 : #(A.filter fun x => x.val % a ≠ 0 ∧ x.val % b = 0) = k1) (hk1_pos : 1 ≤ k1)
    (hk2 : #(A.filter fun x => x.val % a = 0 ∧ x.val % b ≠ 0) = k2) (hk2_pos : 1 ≤ k2)
    (hk : k2Killed N a b c0 k1 k2 = true) : False := by
  unfold k2Killed matchK2 at hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
  rcases hk with ((((⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩ |
    ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩) |
    ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩) |
    ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩) |
    ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩) |
    ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩
  · exact checkKey2_sound hN ha hb hab da db hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos true key_2
  · exact checkKey2_sound hN ha hb hab da db hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos true key_3
  · exact checkKey2_sound hN ha hb hab da db hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos true key_14
  · exact checkKey2_sound hN ha hb hab da db hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos true key_15
  · exact checkKey2_sound hN ha hb hab da db hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos true key_16
  · exact checkKey2_sound hN ha hb hab da db hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos false key_22

private lemma k3Killed_sound {N p q r c0 k1 k2 k3 : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (dp : p ∣ N) (dq : q ∣ N) (dr : r ∣ N)
    {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N))) (hA : #A = 9)
    (haxes : ∀ x ∈ A, (x.val % p = 0 ∧ x.val % q = 0) ∨
      (x.val % p = 0 ∧ x.val % r = 0) ∨ (x.val % q = 0 ∧ x.val % r = 0))
    (hc0 : #(A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r = 0) = c0)
    (hk1 : #(A.filter fun x => x.val % p ≠ 0 ∧ x.val % q = 0 ∧ x.val % r = 0) = k1) (hk1_pos : 1 ≤ k1)
    (hk2 : #(A.filter fun x => x.val % p = 0 ∧ x.val % q ≠ 0 ∧ x.val % r = 0) = k2) (hk2_pos : 1 ≤ k2)
    (hk3 : #(A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r ≠ 0) = k3) (hk3_pos : 1 ≤ k3)
    (hk : k3Killed N p q r c0 k1 k2 k3 = true) : False := by
  unfold k3Killed matchK3 at hk
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
  rcases hk with ((((((⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩ |
    ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩) |
    ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩) |
    ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩) |
    ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩) |
    ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩) |
    ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩) |
    ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hcap⟩
  · exact checkKey3_sound hN hp hq hr hpq hpr hqr dp dq dr hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos hk3 hk3_pos false key_4
  · exact checkKey3_sound hN hp hq hr hpq hpr hqr dp dq dr hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos hk3 hk3_pos false key_5
  · exact checkKey3_sound hN hp hq hr hpq hpr hqr dp dq dr hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos hk3 hk3_pos false key_6
  · exact checkKey3_sound hN hp hq hr hpq hpr hqr dp dq dr hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos hk3 hk3_pos false key_7
  · exact checkKey3_sound hN hp hq hr hpq hpr hqr dp dq dr hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos hk3 hk3_pos true key_8
  · exact checkKey3_sound hN hp hq hr hpq hpr hqr dp dq dr hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos hk3 hk3_pos false key_11
  · exact checkKey3_sound hN hp hq hr hpq hpr hqr dp dq dr hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos hk3 hk3_pos false key_12
  · exact checkKey3_sound hN hp hq hr hpq hpr hqr dp dq dr hcap hv hinj2 (by omega) (by omega) haxes hc0 hk1 hk1_pos hk2 hk2_pos hk3 hk3_pos false key_13

private lemma special_two_axis_div2 {M q r : ℕ} (hM : 0 < M)
    (hq_odd : q % 2 = 1) (hr_odd : r % 2 = 1)
    {A S : Finset (ZMod (2 * M))} (hv : IsValidMod A) (hSsub : S ⊆ A) (hScard : #S = 8)
    (hS2 : ∀ x ∈ S, x.val % 2 = 0) (hSqr : ∀ x ∈ S, x.val % q = 0 ∨ x.val % r = 0) :
    ∃ S' : Finset (ZMod M), #S' = 8 ∧ IsValidMod S' ∧
      (∀ y ∈ S', y.val % q = 0 ∨ y.val % r = 0) ∧
      ((∃ x ∈ S, x.val % q = 0 ∧ x.val % r = 0) → ∃ y ∈ S', y.val % q = 0 ∧ y.val % r = 0) := by
  have hSdvd : ∀ x ∈ S, 2 ∣ x.val := fun x hx => Nat.dvd_iff_mod_eq_zero.2 (hS2 x hx)
  have hcop2q : Nat.Coprime 2 q := (Nat.coprime_two_left).2 (Nat.odd_iff.2 hq_odd)
  have hcop2r : Nat.Coprime 2 r := (Nat.coprime_two_left).2 (Nat.odd_iff.2 hr_odd)
  let S' := S.image (divMap 2 M)
  have hS'card : #S' = 8 := by
    rw [Finset.card_image_of_injOn (divMap_injOn (by omega) hM rfl hSdvd), hScard]
  have hS'v : IsValidMod S' := divMap_valid (by omega) hM rfl (isValidMod_subset hv hSsub) hSdvd
  have hdiv_q : ∀ x ∈ S, x.val % q = 0 → (divMap 2 M x).val % q = 0 := by
    intro x hx hxq
    rw [divMap_val (by omega) hM rfl x]
    have hx_eq : 2 * (x.val / 2) = x.val := Nat.mul_div_cancel' (hSdvd x hx)
    exact Nat.dvd_iff_mod_eq_zero.1 (hcop2q.symm.dvd_of_dvd_mul_left (hx_eq.symm ▸ Nat.dvd_iff_mod_eq_zero.2 hxq))
  have hdiv_r : ∀ x ∈ S, x.val % r = 0 → (divMap 2 M x).val % r = 0 := by
    intro x hx hxr
    rw [divMap_val (by omega) hM rfl x]
    have hx_eq : 2 * (x.val / 2) = x.val := Nat.mul_div_cancel' (hSdvd x hx)
    exact Nat.dvd_iff_mod_eq_zero.1 (hcop2r.symm.dvd_of_dvd_mul_left (hx_eq.symm ▸ Nat.dvd_iff_mod_eq_zero.2 hxr))
  refine ⟨S', hS'card, hS'v, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hxS, rfl⟩
    rcases hSqr x hxS with hq0 | hr0
    · exact Or.inl (hdiv_q x hxS hq0)
    · exact Or.inr (hdiv_r x hxS hr0)
  · rintro ⟨x, hxS, hq0, hr0⟩
    exact ⟨divMap 2 M x, Finset.mem_image_of_mem _ hxS, hdiv_q x hxS hq0, hdiv_r x hxS hr0⟩

private lemma subgroups_ok_onAxes {N p q r : ℕ} (hN : 0 < N)
    (hpq : p < q) (hqr : q < r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (dp : p ∣ N) (dq : q ∣ N) (dr : r ∣ N)
    {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {C B1 B2 B3 : Finset (ZMod N)}
    (hC : C = A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r = 0)
    (hB1 : B1 = A.filter fun x => x.val % p ≠ 0 ∧ x.val % q = 0 ∧ x.val % r = 0)
    (hB2 : B2 = A.filter fun x => x.val % p = 0 ∧ x.val % q ≠ 0 ∧ x.val % r = 0)
    (hB3 : B3 = A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r ≠ 0)
    {c0 k1 k2 k3 : ℕ} (hc0 : #C = c0) (hk1 : #B1 = k1)
    (hCB1 : #(C ∪ B1) = c0 + k1) (hCB2 : #(C ∪ B2) = c0 + k2) (hCB3 : #(C ∪ B3) = c0 + k3)
    (hCB12 : #(C ∪ B1 ∪ B2) = c0 + k1 + k2) (hCB13 : #(C ∪ B1 ∪ B3) = c0 + k1 + k3)
    (hCB23 : #(C ∪ B2 ∪ B3) = c0 + k2 + k3)
    (hsum9 : c0 + k1 + k2 + k3 = 9) (hk1p : 1 ≤ k1) (hk2p : 1 ≤ k2) (hk3p : 1 ≤ k3) :
    canHoldAF (N / (p * q * r)) c0 false = true ∧
    canHoldAF (N / (q * r)) (c0 + k1) ((p == 2) && decide (2 ≤ c0) && decide (2 ≤ k1)) = true ∧
    canHoldAF (N / (p * r)) (c0 + k2) false = true ∧
    canHoldAF (N / (p * q)) (c0 + k3) false = true ∧
    canHoldAF (N / r) (c0 + k1 + k2) ((p == 2) && decide (2 ≤ k1) && decide (2 ≤ c0 + k2)) = true ∧
    canHoldAF (N / q) (c0 + k1 + k3) ((p == 2) && decide (2 ≤ k1) && decide (2 ≤ c0 + k3)) = true ∧
    canHoldAF (N / p) (c0 + k2 + k3) false = true := by
  classical
  have cpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 (ne_of_lt hpq)
  have cpr : Nat.Coprime p r := (Nat.coprime_primes hp hr).2 (by omega)
  have cqr : Nat.Coprime q r := (Nat.coprime_primes hq hr).2 (ne_of_lt hqr)
  have dpq : p * q ∣ N := cpq.mul_dvd_of_dvd_of_dvd dp dq
  have dpr : p * r ∣ N := cpr.mul_dvd_of_dvd_of_dvd dp dr
  have dqr : q * r ∣ N := cqr.mul_dvd_of_dvd_of_dvd dq dr
  have dpqr : p * q * r ∣ N := (cpr.mul_left cqr).mul_dvd_of_dvd_of_dvd dpq dr
  have hCsub : C ⊆ A := hC ▸ Finset.filter_subset _ _
  have hB1sub : B1 ⊆ A := hB1 ▸ Finset.filter_subset _ _
  have hB2sub : B2 ⊆ A := hB2 ▸ Finset.filter_subset _ _
  have hB3sub : B3 ⊆ A := hB3 ▸ Finset.filter_subset _ _
  have hCprop : ∀ x ∈ C, x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r = 0 := fun x hx => by
    rw [hC] at hx; exact (Finset.mem_filter.1 hx).2
  have hB1prop : ∀ x ∈ B1, x.val % p ≠ 0 ∧ x.val % q = 0 ∧ x.val % r = 0 := fun x hx => by
    rw [hB1] at hx; exact (Finset.mem_filter.1 hx).2
  have hB2prop : ∀ x ∈ B2, x.val % p = 0 ∧ x.val % q ≠ 0 ∧ x.val % r = 0 := fun x hx => by
    rw [hB2] at hx; exact (Finset.mem_filter.1 hx).2
  have hB3prop : ∀ x ∈ B3, x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r ≠ 0 := fun x hx => by
    rw [hB3] at hx; exact (Finset.mem_filter.1 hx).2
  have hq_odd_of_p2 : p = 2 → q % 2 = 1 := fun _ => by
    rcases hq.eq_two_or_odd with hq2 | hodd <;> [omega; exact hodd]
  have hr_odd_of_p2 : p = 2 → r % 2 = 1 := fun _ => by
    rcases hr.eq_two_or_odd with hr2 | hodd <;> [omega; exact hodd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact subgroup_canHoldAF hN (Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos) dpqr hv hinj2
      (S := C) hCsub hc0 (by omega) (fun x hx => by
        have h := hCprop x hx
        exact (cpr.mul_left cqr).mul_dvd_of_dvd_of_dvd
          (cpq.mul_dvd_of_dvd_of_dvd (Nat.dvd_iff_mod_eq_zero.2 h.1) (Nat.dvd_iff_mod_eq_zero.2 h.2.1))
          (Nat.dvd_iff_mod_eq_zero.2 h.2.2)) false (fun h => by cases h)
  · exact subgroup_canHoldAF hN (Nat.mul_pos hq.pos hr.pos) dqr hv hinj2
      (S := C ∪ B1) (Finset.union_subset hCsub hB1sub) hCB1 (by omega)
      (fun x hx => by
        rcases Finset.mem_union.1 hx with h | h
        · have hm := hCprop x h
          exact cqr.mul_dvd_of_dvd_of_dvd (Nat.dvd_iff_mod_eq_zero.2 hm.2.1) (Nat.dvd_iff_mod_eq_zero.2 hm.2.2)
        · have hm := hB1prop x h
          exact cqr.mul_dvd_of_dvd_of_dvd (Nat.dvd_iff_mod_eq_zero.2 hm.2.1) (Nat.dvd_iff_mod_eq_zero.2 hm.2.2))
      ((p == 2) && decide (2 ≤ c0) && decide (2 ≤ k1)) (fun hkb => by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hkb
        rcases hkb with ⟨⟨hp2, hc02⟩, hk12⟩
        have hCe : C ⊆ (C ∪ B1).filter fun x => x.val % 2 = 0 := fun x hx =>
          Finset.mem_filter.2 ⟨Finset.mem_union_left _ hx, hp2 ▸ (hCprop x hx).1⟩
        have hB1o : B1 ⊆ (C ∪ B1).filter fun x => x.val % 2 = 1 := fun x hx => by
          have hne2 : x.val % 2 ≠ 0 := hp2 ▸ (hB1prop x hx).1
          exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ hx, by omega⟩
        exact ⟨le_trans hc02 (by rw [← hc0]; exact Finset.card_le_card hCe),
          le_trans hk12 (by rw [← hk1]; exact Finset.card_le_card hB1o),
          by rw [Nat.mul_mod, hq_odd_of_p2 hp2, hr_odd_of_p2 hp2]⟩)
  · exact subgroup_canHoldAF hN (Nat.mul_pos hp.pos hr.pos) dpr hv hinj2
      (S := C ∪ B2) (Finset.union_subset hCsub hB2sub) hCB2 (by omega)
      (fun x hx => by
        rcases Finset.mem_union.1 hx with h | h
        · have hm := hCprop x h
          exact cpr.mul_dvd_of_dvd_of_dvd (Nat.dvd_iff_mod_eq_zero.2 hm.1) (Nat.dvd_iff_mod_eq_zero.2 hm.2.2)
        · have hm := hB2prop x h
          exact cpr.mul_dvd_of_dvd_of_dvd (Nat.dvd_iff_mod_eq_zero.2 hm.1) (Nat.dvd_iff_mod_eq_zero.2 hm.2.2))
      false (fun h => by cases h)
  · exact subgroup_canHoldAF hN (Nat.mul_pos hp.pos hq.pos) dpq hv hinj2
      (S := C ∪ B3) (Finset.union_subset hCsub hB3sub) hCB3 (by omega)
      (fun x hx => by
        rcases Finset.mem_union.1 hx with h | h
        · have hm := hCprop x h
          exact cpq.mul_dvd_of_dvd_of_dvd (Nat.dvd_iff_mod_eq_zero.2 hm.1) (Nat.dvd_iff_mod_eq_zero.2 hm.2.1)
        · have hm := hB3prop x h
          exact cpq.mul_dvd_of_dvd_of_dvd (Nat.dvd_iff_mod_eq_zero.2 hm.1) (Nat.dvd_iff_mod_eq_zero.2 hm.2.1))
      false (fun h => by cases h)
  · exact subgroup_canHoldAF hN hr.pos dr hv hinj2
      (S := C ∪ B1 ∪ B2) (Finset.union_subset (Finset.union_subset hCsub hB1sub) hB2sub)
      hCB12 (by omega) (fun x hx => by
        rcases Finset.mem_union.1 hx with h01 | h2
        · rcases Finset.mem_union.1 h01 with h0 | h1
          · exact Nat.dvd_iff_mod_eq_zero.2 (hCprop x h0).2.2
          · exact Nat.dvd_iff_mod_eq_zero.2 (hB1prop x h1).2.2
        · exact Nat.dvd_iff_mod_eq_zero.2 (hB2prop x h2).2.2)
      ((p == 2) && decide (2 ≤ k1) && decide (2 ≤ c0 + k2)) (fun hkb => by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hkb
        rcases hkb with ⟨⟨hp2, hk12⟩, hc02⟩
        have hCB2e : C ∪ B2 ⊆ (C ∪ B1 ∪ B2).filter fun x => x.val % 2 = 0 := fun x hx => by
          rcases Finset.mem_union.1 hx with h0 | h2
          · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h0), hp2 ▸ (hCprop x h0).1⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ h2, hp2 ▸ (hB2prop x h2).1⟩
        have hB1o : B1 ⊆ (C ∪ B1 ∪ B2).filter fun x => x.val % 2 = 1 := fun x hx => by
          have hne2 : x.val % 2 ≠ 0 := hp2 ▸ (hB1prop x hx).1
          exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hx), by omega⟩
        exact ⟨le_trans hc02 (by rw [← hCB2]; exact Finset.card_le_card hCB2e),
          le_trans hk12 (by rw [← hk1]; exact Finset.card_le_card hB1o), hr_odd_of_p2 hp2⟩)
  · exact subgroup_canHoldAF hN hq.pos dq hv hinj2
      (S := C ∪ B1 ∪ B3) (Finset.union_subset (Finset.union_subset hCsub hB1sub) hB3sub)
      hCB13 (by omega) (fun x hx => by
        rcases Finset.mem_union.1 hx with h01 | h3
        · rcases Finset.mem_union.1 h01 with h0 | h1
          · exact Nat.dvd_iff_mod_eq_zero.2 (hCprop x h0).2.1
          · exact Nat.dvd_iff_mod_eq_zero.2 (hB1prop x h1).2.1
        · exact Nat.dvd_iff_mod_eq_zero.2 (hB3prop x h3).2.1)
      ((p == 2) && decide (2 ≤ k1) && decide (2 ≤ c0 + k3)) (fun hkb => by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hkb
        rcases hkb with ⟨⟨hp2, hk12⟩, hc03⟩
        have hCB3e : C ∪ B3 ⊆ (C ∪ B1 ∪ B3).filter fun x => x.val % 2 = 0 := fun x hx => by
          rcases Finset.mem_union.1 hx with h0 | h3
          · exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h0), hp2 ▸ (hCprop x h0).1⟩
          · exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ h3, hp2 ▸ (hB3prop x h3).1⟩
        have hB1o : B1 ⊆ (C ∪ B1 ∪ B3).filter fun x => x.val % 2 = 1 := fun x hx => by
          have hne2 : x.val % 2 ≠ 0 := hp2 ▸ (hB1prop x hx).1
          exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hx), by omega⟩
        exact ⟨le_trans hc03 (by rw [← hCB3]; exact Finset.card_le_card hCB3e),
          le_trans hk12 (by rw [← hk1]; exact Finset.card_le_card hB1o), hq_odd_of_p2 hp2⟩)
  · exact subgroup_canHoldAF hN hp.pos dp hv hinj2
      (S := C ∪ B2 ∪ B3) (Finset.union_subset (Finset.union_subset hCsub hB2sub) hB3sub)
      hCB23 (by omega) (fun x hx => by
        rcases Finset.mem_union.1 hx with h02 | h3
        · rcases Finset.mem_union.1 h02 with h0 | h2
          · exact Nat.dvd_iff_mod_eq_zero.2 (hCprop x h0).1
          · exact Nat.dvd_iff_mod_eq_zero.2 (hB2prop x h2).1
        · exact Nat.dvd_iff_mod_eq_zero.2 (hB3prop x h3).1)
      false (fun h => by cases h)

private lemma special_cases_impossible {N p q r : ℕ}
    (hspf : smallPrimeFactors N = [p, q, r])
    {A : Finset (ZMod N)} (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    {C B1 B2 B3 : Finset (ZMod N)}
    (hC : C = A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r = 0)
    (hB1 : B1 = A.filter fun x => x.val % p ≠ 0 ∧ x.val % q = 0 ∧ x.val % r = 0)
    (hB2 : B2 = A.filter fun x => x.val % p = 0 ∧ x.val % q ≠ 0 ∧ x.val % r = 0)
    (hB3 : B3 = A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r ≠ 0)
    {c0 k1 k2 k3 : ℕ} (hc0 : #C = c0) (hk1 : #B1 = k1) (hk2 : #B2 = k2)
    (hCB23 : #(C ∪ B2 ∪ B3) = c0 + k2 + k3)
    (hspec : ((N == 476) && (c0 + k2 + k3 == 8)) = true ∨
      ((N == 480) && (c0 + k2 + k3 == 8)) = true ∨
      ((N == 490) && (c0 + k2 + k3 == 8) && decide (1 ≤ c0)) = true ∨
      ((N == 492) && (c0 + k2 + k3 == 8)) = true ∨
      ((N == 498) && (c0 == 0) && (k1 == 1) && (k2 == 2) && (k3 == 6)) = true) : False := by
  have hSsub : C ∪ B2 ∪ B3 ⊆ A :=
    Finset.union_subset (Finset.union_subset (hC ▸ Finset.filter_subset _ _) (hB2 ▸ Finset.filter_subset _ _))
      (hB3 ▸ Finset.filter_subset _ _)
  have hS_p : ∀ x ∈ C ∪ B2 ∪ B3, x.val % p = 0 := fun x hx => by
    rcases Finset.mem_union.1 hx with h02 | h3
    · rcases Finset.mem_union.1 h02 with h0 | h2
      · exact (Finset.mem_filter.1 (hC ▸ h0)).2.1
      · exact (Finset.mem_filter.1 (hB2 ▸ h2)).2.1
    · exact (Finset.mem_filter.1 (hB3 ▸ h3)).2.1
  have hS_qr : ∀ x ∈ C ∪ B2 ∪ B3, x.val % q = 0 ∨ x.val % r = 0 := fun x hx => by
    rcases Finset.mem_union.1 hx with h02 | h3
    · rcases Finset.mem_union.1 h02 with h0 | h2
      · exact Or.inl (Finset.mem_filter.1 (hC ▸ h0)).2.2.1
      · exact Or.inr (Finset.mem_filter.1 (hB2 ▸ h2)).2.2.2
    · exact Or.inl (Finset.mem_filter.1 (hB3 ▸ h3)).2.2.1
  rcases hspec with h476 | h480 | h490 | h492 | h498
  · simp only [Bool.and_eq_true, beq_iff_eq] at h476
    rcases h476 with ⟨rfl, hsz8⟩
    have hpqr_eq : [p, q, r] = [2, 7, 17] := hspf.symm.trans (by decide +kernel)
    simp only [List.cons.injEq, and_true] at hpqr_eq
    rcases hpqr_eq with ⟨rfl, rfl, rfl⟩
    obtain ⟨S', hc', hv', hax', _⟩ := special_two_axis_div2 (M := 238) (q := 7) (r := 17)
      (by omega) (by decide) (by decide) hv hSsub (hCB23.trans hsz8) hS_p hS_qr
    exact no_valid_8_mod_238_on_7_17 hv' hc' hax'
  · simp only [Bool.and_eq_true, beq_iff_eq] at h480
    rcases h480 with ⟨rfl, hsz8⟩
    have hpqr_eq : [p, q, r] = [2, 3, 5] := hspf.symm.trans (by decide +kernel)
    simp only [List.cons.injEq, and_true] at hpqr_eq
    rcases hpqr_eq with ⟨rfl, rfl, rfl⟩
    obtain ⟨S', hc', hv', hax', _⟩ := special_two_axis_div2 (M := 240) (q := 3) (r := 5)
      (by omega) (by decide) (by decide) hv hSsub (hCB23.trans hsz8) hS_p hS_qr
    exact no_valid_8_mod_240_on_3_5 hv' hc' hax'
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h490
    rcases h490 with ⟨⟨rfl, hsz8⟩, hc0_pos⟩
    have hpqr_eq : [p, q, r] = [2, 5, 7] := hspf.symm.trans (by decide +kernel)
    simp only [List.cons.injEq, and_true] at hpqr_eq
    rcases hpqr_eq with ⟨rfl, rfl, rfl⟩
    obtain ⟨S', hc', hv', hax', hcen'⟩ := special_two_axis_div2 (M := 245) (q := 5) (r := 7)
      (by omega) (by decide) (by decide) hv hSsub (hCB23.trans hsz8) hS_p hS_qr
    obtain ⟨xc, hxcC⟩ := Finset.card_pos.1 (by omega : 0 < #C)
    have hxc_prop := (Finset.mem_filter.1 (hC ▸ hxcC)).2
    exact no_valid_8_mod_245_on_5_7_with_center hv' hc' hax'
      (hcen' ⟨xc, Finset.mem_union_left _ (Finset.mem_union_left _ hxcC), hxc_prop.2.1, hxc_prop.2.2⟩)
  · simp only [Bool.and_eq_true, beq_iff_eq] at h492
    rcases h492 with ⟨rfl, hsz8⟩
    have hpqr_eq : [p, q, r] = [2, 3, 41] := hspf.symm.trans (by decide +kernel)
    simp only [List.cons.injEq, and_true] at hpqr_eq
    rcases hpqr_eq with ⟨rfl, rfl, rfl⟩
    obtain ⟨S', hc', hv', hax', _⟩ := special_two_axis_div2 (M := 246) (q := 3) (r := 41)
      (by omega) (by decide) (by decide) hv hSsub (hCB23.trans hsz8) hS_p hS_qr
    exact no_valid_8_mod_246_on_3_41 hv' hc' hax'
  · simp only [Bool.and_eq_true, beq_iff_eq] at h498
    rcases h498 with ⟨⟨⟨⟨rfl, _⟩, hk1_1⟩, hk2_2⟩, _⟩
    have hpqr_eq : [p, q, r] = [2, 3, 83] := hspf.symm.trans (by decide +kernel)
    simp only [List.cons.injEq, and_true] at hpqr_eq
    rcases hpqr_eq with ⟨rfl, rfl, rfl⟩
    exact no_valid_9_mod_498_0_1_2_6 hv hinj2 (by rw [← hB1, hk1, hk1_1]) (by rw [← hB2, hk2, hk2_2])

private lemma keys_impossible {N p q r : ℕ} (hN : 0 < N)
    (hpq : p < q) (hqr : q < r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (dp : p ∣ N) (dq : q ∣ N) (dr : r ∣ N)
    {A : Finset (ZMod N)} (hA : #A = 9) (hv : IsValidMod A)
    (hinj2 : Set.InjOn (fun x => 2 * x) (A : Set (ZMod N)))
    (haxes : ∀ x ∈ A, (x.val % p = 0 ∧ x.val % q = 0) ∨
      (x.val % p = 0 ∧ x.val % r = 0) ∨ (x.val % q = 0 ∧ x.val % r = 0))
    {C B1 B2 B3 : Finset (ZMod N)}
    (hC : C = A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r = 0)
    (hB1 : B1 = A.filter fun x => x.val % p ≠ 0 ∧ x.val % q = 0 ∧ x.val % r = 0)
    (hB2 : B2 = A.filter fun x => x.val % p = 0 ∧ x.val % q ≠ 0 ∧ x.val % r = 0)
    (hB3 : B3 = A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r ≠ 0)
    {c0 k1 k2 k3 : ℕ} (hc0 : #C = c0) (hk1 : #B1 = k1) (hk2 : #B2 = k2) (hk3 : #B3 = k3)
    (hCB1 : #(C ∪ B1) = c0 + k1) (hCB2 : #(C ∪ B2) = c0 + k2) (hCB3 : #(C ∪ B3) = c0 + k3)
    (hCB12 : #(C ∪ B1 ∪ B2) = c0 + k1 + k2)
    (hk1p : 1 ≤ k1) (hk2p : 1 ≤ k2) (hk3p : 1 ≤ k3)
    (hkey : k1Killed N r (c0 + k1 + k2) k3 = true ∨
      k2Killed N p q (c0 + k3) k1 k2 = true ∨
      k2Killed N p r (c0 + k2) k1 k3 = true ∨
      k2Killed N q r (c0 + k1) k2 k3 = true ∨
      k3Killed N p q r c0 k1 k2 k3 = true) : False := by
  classical
  have hpq_ne : p ≠ q := ne_of_lt hpq
  have hpr_ne : p ≠ r := by omega
  have hqr_ne : q ≠ r := ne_of_lt hqr
  rcases hkey with hk1d | hk2pq | hk2pr | hk2qr | hk3d
  · have hAr0 : A.filter (fun x => x.val % r = 0) = C ∪ B1 ∪ B2 := by
      rw [hC, hB1, hB2]; ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hxr⟩
        rcases haxes x hxA with ⟨hxp, hxq⟩ | ⟨hxp, _⟩ | ⟨hxq, _⟩
        · exact Or.inl (Or.inl ⟨hxA, hxp, hxq, hxr⟩)
        · by_cases hxq : x.val % q = 0
          · exact Or.inl (Or.inl ⟨hxA, hxp, hxq, hxr⟩)
          · exact Or.inr ⟨hxA, hxp, hxq, hxr⟩
        · by_cases hxp : x.val % p = 0
          · exact Or.inl (Or.inl ⟨hxA, hxp, hxq, hxr⟩)
          · exact Or.inl (Or.inr ⟨hxA, hxp, hxq, hxr⟩)
      · rintro ((⟨hxA, _, _, hxr⟩ | ⟨hxA, _, _, hxr⟩) | ⟨hxA, _, _, hxr⟩) <;> exact ⟨hxA, hxr⟩
    have hAr1 : A.filter (fun x => x.val % r ≠ 0) = B3 := by
      rw [hB3]; ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hxr⟩
        rcases haxes x hxA with ⟨hxp, hxq⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
        · exact ⟨hxA, hxp, hxq, hxr⟩
        · exact (hxr h0).elim
        · exact (hxr h0).elim
      · rintro ⟨hxA, _, _, hxr⟩; exact ⟨hxA, hxr⟩
    exact k1Killed_sound hN hr dr hv hinj2 hA (by rw [hAr0, hCB12]) (by rw [hAr1, hk3]) hk3p hk1d
  · have hax_pq : ∀ x ∈ A, x.val % p = 0 ∨ x.val % q = 0 := fun x hx => by
      rcases haxes x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inl h; exact Or.inr h]
    have h0_eq : A.filter (fun x => x.val % p = 0 ∧ x.val % q = 0) = C ∪ B3 := by
      rw [hC, hB3]; ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hxp, hxq⟩
        by_cases hxr : x.val % r = 0
        · exact Or.inl ⟨hxA, hxp, hxq, hxr⟩
        · exact Or.inr ⟨hxA, hxp, hxq, hxr⟩
      · rintro (⟨hxA, hxp, hxq, _⟩ | ⟨hxA, hxp, hxq, _⟩) <;> exact ⟨hxA, hxp, hxq⟩
    have h1_eq : A.filter (fun x => x.val % p ≠ 0 ∧ x.val % q = 0) = B1 := by
      rw [hB1]; ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hxp, hxq⟩
        rcases haxes x hxA with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, hxr⟩
        · exact (hxp h0).elim
        · exact (hxp h0).elim
        · exact ⟨hxA, hxp, hxq, hxr⟩
      · rintro ⟨hxA, hxp, hxq, _⟩; exact ⟨hxA, hxp, hxq⟩
    have h2_eq : A.filter (fun x => x.val % p = 0 ∧ x.val % q ≠ 0) = B2 := by
      rw [hB2]; ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hxp, hxq⟩
        rcases haxes x hxA with ⟨_, h0⟩ | ⟨_, hxr⟩ | ⟨h0, _⟩
        · exact (hxq h0).elim
        · exact ⟨hxA, hxp, hxq, hxr⟩
        · exact (hxq h0).elim
      · rintro ⟨hxA, hxp, hxq, _⟩; exact ⟨hxA, hxp, hxq⟩
    exact k2Killed_sound hN hp hq hpq_ne dp dq hv hinj2 hA hax_pq
      (by rw [h0_eq, hCB3]) (by rw [h1_eq, hk1]) hk1p (by rw [h2_eq, hk2]) hk2p hk2pq
  · have hax_pr : ∀ x ∈ A, x.val % p = 0 ∨ x.val % r = 0 := fun x hx => by
      rcases haxes x hx with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inl h; exact Or.inr h]
    have h0_eq : A.filter (fun x => x.val % p = 0 ∧ x.val % r = 0) = C ∪ B2 := by
      rw [hC, hB2]; ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hxp, hxr⟩
        by_cases hxq : x.val % q = 0
        · exact Or.inl ⟨hxA, hxp, hxq, hxr⟩
        · exact Or.inr ⟨hxA, hxp, hxq, hxr⟩
      · rintro (⟨hxA, hxp, _, hxr⟩ | ⟨hxA, hxp, _, hxr⟩) <;> exact ⟨hxA, hxp, hxr⟩
    have h1_eq : A.filter (fun x => x.val % p ≠ 0 ∧ x.val % r = 0) = B1 := by
      rw [hB1]; ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hxp, hxr⟩
        rcases haxes x hxA with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨hxq, _⟩
        · exact (hxp h0).elim
        · exact (hxp h0).elim
        · exact ⟨hxA, hxp, hxq, hxr⟩
      · rintro ⟨hxA, hxp, _, hxr⟩; exact ⟨hxA, hxp, hxr⟩
    have h2_eq : A.filter (fun x => x.val % p = 0 ∧ x.val % r ≠ 0) = B3 := by
      rw [hB3]; ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hxp, hxr⟩
        rcases haxes x hxA with ⟨_, hxq⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
        · exact ⟨hxA, hxp, hxq, hxr⟩
        · exact (hxr h0).elim
        · exact (hxr h0).elim
      · rintro ⟨hxA, hxp, _, hxr⟩; exact ⟨hxA, hxp, hxr⟩
    exact k2Killed_sound hN hp hr hpr_ne dp dr hv hinj2 hA hax_pr
      (by rw [h0_eq, hCB2]) (by rw [h1_eq, hk1]) hk1p (by rw [h2_eq, hk3]) hk3p hk2pr
  · have hax_qr : ∀ x ∈ A, x.val % q = 0 ∨ x.val % r = 0 := fun x hx => by
      rcases haxes x hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h; exact Or.inl h]
    have h0_eq : A.filter (fun x => x.val % q = 0 ∧ x.val % r = 0) = C ∪ B1 := by
      rw [hC, hB1]; ext x; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hxq, hxr⟩
        by_cases hxp : x.val % p = 0
        · exact Or.inl ⟨hxA, hxp, hxq, hxr⟩
        · exact Or.inr ⟨hxA, hxp, hxq, hxr⟩
      · rintro (⟨hxA, _, hxq, hxr⟩ | ⟨hxA, _, hxq, hxr⟩) <;> exact ⟨hxA, hxq, hxr⟩
    have h1_eq : A.filter (fun x => x.val % q ≠ 0 ∧ x.val % r = 0) = B2 := by
      rw [hB2]; ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hxq, hxr⟩
        rcases haxes x hxA with ⟨_, h0⟩ | ⟨hxp, _⟩ | ⟨h0, _⟩
        · exact (hxq h0).elim
        · exact ⟨hxA, hxp, hxq, hxr⟩
        · exact (hxq h0).elim
      · rintro ⟨hxA, _, hxq, hxr⟩; exact ⟨hxA, hxq, hxr⟩
    have h2_eq : A.filter (fun x => x.val % q = 0 ∧ x.val % r ≠ 0) = B3 := by
      rw [hB3]; ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hxq, hxr⟩
        rcases haxes x hxA with ⟨hxp, _⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
        · exact ⟨hxA, hxp, hxq, hxr⟩
        · exact (hxr h0).elim
        · exact (hxr h0).elim
      · rintro ⟨hxA, _, hxq, hxr⟩; exact ⟨hxA, hxq, hxr⟩
    exact k2Killed_sound hN hq hr hqr_ne dq dr hv hinj2 hA hax_qr
      (by rw [h0_eq, hCB1]) (by rw [h1_eq, hk2]) hk2p (by rw [h2_eq, hk3]) hk3p hk2qr
  · exact k3Killed_sound hN hp hq hr hpq_ne hpr_ne hqr_ne dp dq dr hv hinj2 hA haxes
      (hC ▸ hc0) (hB1 ▸ hk1) hk1p (hB2 ▸ hk2) hk2p (hB3 ▸ hk3) hk3p hk3d

private lemma no_valid_onAxes_3prime {N p q r : ℕ} (hlo : 256 ≤ N) (hhi : N < 504)
    (hpq : p < q) (hqr : q < r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (dp : p ∣ N) (dq : q ∣ N) (dr : r ∣ N) (hset : N.primeFactors = {p, q, r})
    {A : Finset (ZMod N)} (hA : #A = 9) (hv : IsValidMod A)
    (haxes : ∀ x ∈ A, (x.val % p = 0 ∧ x.val % q = 0) ∨
      (x.val % p = 0 ∧ x.val % r = 0) ∨ (x.val % q = 0 ∧ x.val % r = 0))
    (hne1 : ∃ x ∈ A, x.val % p ≠ 0) (hne2 : ∃ x ∈ A, x.val % q ≠ 0)
    (hne3 : ∃ x ∈ A, x.val % r ≠ 0) : False := by
  classical
  have hN : 0 < N := by omega
  have hinj2 := antipodal_free_of_onAxes hlo hhi hpq hqr hp hq hr dp dq dr hset hA hv haxes
  let C := A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r = 0
  let B1 := A.filter fun x => x.val % p ≠ 0 ∧ x.val % q = 0 ∧ x.val % r = 0
  let B2 := A.filter fun x => x.val % p = 0 ∧ x.val % q ≠ 0 ∧ x.val % r = 0
  let B3 := A.filter fun x => x.val % p = 0 ∧ x.val % q = 0 ∧ x.val % r ≠ 0
  let c0 := #C
  let k1 := #B1
  let k2 := #B2
  let k3 := #B3
  have hk1_pos : 1 ≤ k1 := by
    rcases hne1 with ⟨x, hxA, hxp⟩
    rcases haxes x hxA with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨hxq, hxr⟩
    · exact (hxp h0).elim
    · exact (hxp h0).elim
    · exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hxA, hxp, hxq, hxr⟩⟩
  have hk2_pos : 1 ≤ k2 := by
    rcases hne2 with ⟨x, hxA, hxq⟩
    rcases haxes x hxA with ⟨_, h0⟩ | ⟨hxp, hxr⟩ | ⟨h0, _⟩
    · exact (hxq h0).elim
    · exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hxA, hxp, hxq, hxr⟩⟩
    · exact (hxq h0).elim
  have hk3_pos : 1 ≤ k3 := by
    rcases hne3 with ⟨x, hxA, hxr⟩
    rcases haxes x hxA with ⟨hxp, hxq⟩ | ⟨_, h0⟩ | ⟨_, h0⟩
    · exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨hxA, hxp, hxq, hxr⟩⟩
    · exact (hxr h0).elim
    · exact (hxr h0).elim
  have hdj_C_B1 : Disjoint C B1 := Finset.disjoint_left.2 fun x h0 h1 =>
    (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h0).2.1
  have hdj_C_B2 : Disjoint C B2 := Finset.disjoint_left.2 fun x h0 h2 =>
    (Finset.mem_filter.1 h2).2.2.1 (Finset.mem_filter.1 h0).2.2.1
  have hdj_C_B3 : Disjoint C B3 := Finset.disjoint_left.2 fun x h0 h3 =>
    (Finset.mem_filter.1 h3).2.2.2 (Finset.mem_filter.1 h0).2.2.2
  have hdj_B1_B2 : Disjoint B1 B2 := Finset.disjoint_left.2 fun x h1 h2 =>
    (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).2.1
  have hdj_B1_B3 : Disjoint B1 B3 := Finset.disjoint_left.2 fun x h1 h3 =>
    (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h3).2.1
  have hdj_B2_B3 : Disjoint B2 B3 := Finset.disjoint_left.2 fun x h2 h3 =>
    (Finset.mem_filter.1 h2).2.2.1 (Finset.mem_filter.1 h3).2.2.1
  have hCB1_card : #(C ∪ B1) = c0 + k1 := Finset.card_union_of_disjoint hdj_C_B1
  have hCB2_card : #(C ∪ B2) = c0 + k2 := Finset.card_union_of_disjoint hdj_C_B2
  have hCB3_card : #(C ∪ B3) = c0 + k3 := Finset.card_union_of_disjoint hdj_C_B3
  have hCB12_card : #(C ∪ B1 ∪ B2) = c0 + k1 + k2 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdj_C_B2, hdj_B1_B2⟩), hCB1_card]
  have hCB13_card : #(C ∪ B1 ∪ B3) = c0 + k1 + k3 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdj_C_B3, hdj_B1_B3⟩), hCB1_card]
  have hCB23_card : #(C ∪ B2 ∪ B3) = c0 + k2 + k3 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdj_C_B3, hdj_B2_B3⟩), hCB2_card]
  have hall_eq : C ∪ B1 ∪ B2 ∪ B3 = A := by
    ext x
    simp only [C, B1, B2, B3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hxA
      rcases haxes x hxA with ⟨hxp, hxq⟩ | ⟨hxp, hxr⟩ | ⟨hxq, hxr⟩
      · by_cases hxr : x.val % r = 0
        · exact Or.inl (Or.inl (Or.inl ⟨hxA, hxp, hxq, hxr⟩))
        · exact Or.inr ⟨hxA, hxp, hxq, hxr⟩
      · by_cases hxq : x.val % q = 0
        · exact Or.inl (Or.inl (Or.inl ⟨hxA, hxp, hxq, hxr⟩))
        · exact Or.inl (Or.inr ⟨hxA, hxp, hxq, hxr⟩)
      · by_cases hxp : x.val % p = 0
        · exact Or.inl (Or.inl (Or.inl ⟨hxA, hxp, hxq, hxr⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hxA, hxp, hxq, hxr⟩))
  have hsum9 : c0 + k1 + k2 + k3 = 9 := by
    have hdj3 : Disjoint (C ∪ B1 ∪ B2) B3 :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hdj_C_B3, hdj_B1_B3⟩, hdj_B2_B3⟩
    have hc := Finset.card_union_of_disjoint hdj3
    rw [hall_eq, hA, hCB12_card] at hc
    omega
  have hspf : smallPrimeFactors N = [p, q, r] := smallPrimeFactors_eq_three hN hpq hqr hset
  have hN_mem : N ∈ List.range' 256 248 := by
    rw [List.mem_range']; exact ⟨N - 256, by omega, by omega⟩
  have hkill_N := List.all_eq_true.1 all_3prime_tuples_killed N hN_mem
  rw [hspf] at hkill_N
  have hc0_mem : c0 ∈ List.range 7 := List.mem_range.2 (by omega)
  have hk1_mem : k1 ∈ List.range' 1 8 := by rw [List.mem_range']; exact ⟨k1 - 1, by omega, by omega⟩
  have hk2_mem : k2 ∈ List.range' 1 8 := by rw [List.mem_range']; exact ⟨k2 - 1, by omega, by omega⟩
  have hkill := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hkill_N c0 hc0_mem) k1 hk1_mem) k2 hk2_mem
  rw [if_pos (by omega : c0 + k1 + k2 < 9), show 9 - c0 - k1 - k2 = k3 by omega] at hkill
  rcases subgroups_ok_onAxes hN hpq hqr hp hq hr dp dq dr hv hinj2 rfl rfl rfl rfl
    rfl rfl hCB1_card hCB2_card hCB3_card hCB12_card hCB13_card hCB23_card
    hsum9 hk1_pos hk2_pos hk3_pos with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩
  unfold tupleKilled at hkill
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7] at hkill
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hkill
  rcases hkill with ((((((((h476 | h480) | h490) | h492) | h498) | hk1d) | hk2pq) | hk2pr) | hk2qr) | hk3d
  · exact special_cases_impossible hspf hv hinj2 rfl rfl rfl rfl rfl rfl rfl hCB23_card (Or.inl h476)
  · exact special_cases_impossible hspf hv hinj2 rfl rfl rfl rfl rfl rfl rfl hCB23_card (Or.inr (Or.inl h480))
  · exact special_cases_impossible hspf hv hinj2 rfl rfl rfl rfl rfl rfl rfl hCB23_card (Or.inr (Or.inr (Or.inl h490)))
  · exact special_cases_impossible hspf hv hinj2 rfl rfl rfl rfl rfl rfl rfl hCB23_card (Or.inr (Or.inr (Or.inr (Or.inl h492))))
  · exact special_cases_impossible hspf hv hinj2 rfl rfl rfl rfl rfl rfl rfl hCB23_card (Or.inr (Or.inr (Or.inr (Or.inr h498))))
  · exact keys_impossible hN hpq hqr hp hq hr dp dq dr hA hv hinj2 haxes rfl rfl rfl rfl
      rfl rfl rfl rfl hCB1_card hCB2_card hCB3_card hCB12_card hk1_pos hk2_pos hk3_pos (Or.inl hk1d)
  · exact keys_impossible hN hpq hqr hp hq hr dp dq dr hA hv hinj2 haxes rfl rfl rfl rfl
      rfl rfl rfl rfl hCB1_card hCB2_card hCB3_card hCB12_card hk1_pos hk2_pos hk3_pos (Or.inr (Or.inl hk2pq))
  · exact keys_impossible hN hpq hqr hp hq hr dp dq dr hA hv hinj2 haxes rfl rfl rfl rfl
      rfl rfl rfl rfl hCB1_card hCB2_card hCB3_card hCB12_card hk1_pos hk2_pos hk3_pos (Or.inr (Or.inr (Or.inl hk2pr)))
  · exact keys_impossible hN hpq hqr hp hq hr dp dq dr hA hv hinj2 haxes rfl rfl rfl rfl
      rfl rfl rfl rfl hCB1_card hCB2_card hCB3_card hCB12_card hk1_pos hk2_pos hk3_pos (Or.inr (Or.inr (Or.inr (Or.inl hk2qr))))
  · exact keys_impossible hN hpq hqr hp hq hr dp dq dr hA hv hinj2 haxes rfl rfl rfl rfl
      rfl rfl rfl rfl hCB1_card hCB2_card hCB3_card hCB12_card hk1_pos hk2_pos hk3_pos (Or.inr (Or.inr (Or.inr (Or.inr hk3d))))

end FinalDispatch

end OMA.MinModulus3PrimeH1

theorem vendoredParent : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1.H1 := by
  intro N hlo hhi hn A hA hz hgen hd hv
  obtain ⟨p, q, r, hpq, hqr, hp, hq, hr, dp, dq, dr, hset, A', hA'c, hA'v, haxes, hne1, hne2, hne3⟩ :=
    OMA.MinModulus3PrimeH1.onAxes_translated hlo hhi hn hA hz hgen hd hv
  exact OMA.MinModulus3PrimeH1.no_valid_onAxes_3prime hlo hhi hpq hqr hp hq hr dp dq dr hset
    hA'c hA'v haxes hne1 hne2 hne3


/-- The merged parent proof rules out every valid on-axes configuration.
The center-present branch follows by specializing that unconditional result. -/
theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro N hlo hhi p q r hpq hpr hqr hset A hA hz hgen hd a b c _haxes _hcenter
  have hcard : N.primeFactors.card = 3 :=
    Finset.card_eq_three.mpr ⟨p, q, r, hpq, hpr, hqr, hset⟩
  exact vendoredParent N hlo hhi hcard A hA hz hgen hd
