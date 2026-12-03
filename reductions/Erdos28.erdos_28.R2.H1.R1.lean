import OMAReductions.R_Erdos28_erdos_28_R2

/-!
# Finite dyadic extension tests for the thin-prefix regime of Erdős 28

Credit: @William7743
Source: https://www.erdosproblems.com/28

The ordered representation function on [k,2k) is linear in the new bits on
that interval, once the earlier bits are fixed. To preserve infinitely many
thin prefixes under a compactness argument, prescribe a checkpoint past
each threshold before taking the limit.
-/

namespace OMA.R_Erdos28_erdos_28_R2_H1_R1

open AdditiveCombinatorics Finset
open scoped Classical Pointwise BigOperators
open OMA.R_Erdos28_erdos_28_R2

/-- The cross terms account for all sums using a newly chosen element. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, ∀ k m : ℕ, m < 2*k →
    let old := S.filter (· < k)
    let fresh := S.filter (fun b => k ≤ b ∧ b < 2*k)
    sumRep (S : Set ℕ) m = sumRep (old : Set ℕ) m +
      2*(fresh.filter (fun b => b ≤ m ∧ m-b ∈ old)).card

/-- For any cap and schedule, some finite collection of consecutive dyadic
blocks cannot meet the coverage, cap, and checkpoint constraints. -/
def H2 : Prop :=
  ∀ M : ℕ, 6 ≤ M → ∀ f : ℕ → ℕ, (∀ j, j ≤ f j) → ∃ D : ℕ,
    ¬ ∃ S : Finset ℕ, S ⊆ range (2^D) ∧ 0 ∈ S ∧
      (∀ j < 2^D, f j < 2^D → (S.filter (· ≤ f j)).card^2 < 4*f j) ∧
      ∀ t < D, ∀ m ∈ Ico (2^t) (2^(t+1)),
        let old := S.filter (· < 2^t)
        let fresh := S.filter (fun b => 2^t ≤ b ∧ b < 2^(t+1))
        let r := sumRep (old : Set ℕ) m + 2*(fresh.filter (fun b => b ≤ m ∧ m-b ∈ old)).card
        1 ≤ r ∧ r ≤ M

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R2.H1 := by
  classical
  intro cross stop B M hM h0 reps _ _ _ _ thin
  choose f hf hthin using thin
  obtain ⟨D,hD⟩ := stop M hM f hf
  let S := (Iic (2^D-1)).filter (· ∈ B)
  have pos : 0 < 2^D := by positivity
  apply hD
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro b hb
    have := mem_Iic.mp (mem_filter.mp hb).1
    exact mem_range.mpr (by omega)
  · simp [S,h0]
  · intro j _ hj
    have eqn : S.filter (· ≤ f j) = (Iic (f j)).filter (· ∈ B) := by
      ext a
      simp only [S,mem_filter,mem_Iic]
      constructor
      · rintro ⟨⟨_,hb⟩,ha⟩; exact ⟨ha,hb⟩
      · rintro ⟨ha,hb⟩; exact ⟨⟨by omega,hb⟩,ha⟩
    simpa [eqn] using hthin j
  · intro t ht m hm
    have hi := (mem_Ico.mp hm).2
    have hpow : 2^(t+1) ≤ (2:ℕ)^D := Nat.pow_le_pow_right (by decide) (by omega)
    have eqn := cross S (2^t) m (by simpa [pow_succ,Nat.mul_comm] using hi)
    rw [show 2*(2^t) = 2^(t+1) by ring] at eqn
    have both := reps m
    rw [← sumRep_filter_eq (N := 2^D-1) (by omega : m ≤ 2^D-1)] at both
    change 1 ≤ sumRep (S : Set ℕ) m ∧ sumRep (S : Set ℕ) m ≤ M at both
    rwa [eqn] at both

open AdditiveCombinatorics Finset

/-- Below (2k), each eligible element at least (k) contributes two ordered
representations, according to which coordinate it occupies. -/
theorem sumRep_eq (S : Finset ℕ) (k m : ℕ) (hm : m < 2 * k) :
    let old := S.filter (· < k)
    let fresh := S.filter (fun b => k ≤ b ∧ b < 2 * k)
    sumRep (S : Set ℕ) m = sumRep (old : Set ℕ) m +
      2 * (fresh.filter (fun b => b ≤ m ∧ m - b ∈ old)).card := by
  classical
  dsimp only
  let old := S.filter (· < k)
  let fresh := S.filter (fun b => k ≤ b ∧ b < 2 * k)
  let eligible := fresh.filter (fun b => b ≤ m ∧ m - b ∈ old)
  change sumRep (S : Set ℕ) m = sumRep (old : Set ℕ) m + 2 * eligible.card
  rw [sumRep_def, sumRep_def]
  let representations (A : Set ℕ) := (HasAntidiagonal.antidiagonal m).filter
    (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A)
  let oldPairs := representations (old : Set ℕ)
  let left : ℕ ↪ ℕ × ℕ := ⟨fun b => (b, m - b), fun _ _ h => congrArg Prod.fst h⟩
  let right : ℕ ↪ ℕ × ℕ := ⟨fun b => (m - b, b), fun _ _ h => congrArg Prod.snd h⟩
  have hold (b : ℕ) : b ∈ old ↔ b ∈ S ∧ b < k := mem_filter
  have hfresh (b : ℕ) :
      b ∈ eligible ↔ (b ∈ S ∧ k ≤ b ∧ b < 2 * k) ∧ (b ≤ m ∧ m - b ∈ old) := by
    simp only [eligible, fresh, mem_filter]
  have hleft (p : ℕ × ℕ) :
      p ∈ eligible.map left ↔ p.1 ∈ S ∧ k ≤ p.1 ∧ p.2 ∈ old ∧ p.1 + p.2 = m := by
    constructor
    · intro hp
      obtain ⟨b, hb, heq⟩ := mem_map.mp hp
      change (b, m - b) = p at heq
      subst p
      obtain ⟨⟨hS, hk, _⟩, hle, ho⟩ := (hfresh b).mp hb
      exact ⟨hS, hk, ho, by omega⟩
    · rintro ⟨hS, hk, ho, hs⟩
      exact mem_map.mpr ⟨p.1, (hfresh p.1).mpr ⟨⟨hS, hk, by omega⟩,
        by omega, by rwa [show m - p.1 = p.2 by omega]⟩,
        Prod.ext rfl (by change m - p.1 = p.2; omega)⟩
  have hright (p : ℕ × ℕ) :
      p ∈ eligible.map right ↔ p.2 ∈ S ∧ k ≤ p.2 ∧ p.1 ∈ old ∧ p.1 + p.2 = m := by
    constructor
    · intro hp
      obtain ⟨b, hb, heq⟩ := mem_map.mp hp
      change (m - b, b) = p at heq
      subst p
      obtain ⟨⟨hS, hk, _⟩, hle, ho⟩ := (hfresh b).mp hb
      exact ⟨hS, hk, ho, by omega⟩
    · rintro ⟨hS, hk, ho, hs⟩
      exact mem_map.mpr ⟨p.2, (hfresh p.2).mpr ⟨⟨hS, hk, by omega⟩,
        by omega, by rwa [show m - p.2 = p.1 by omega]⟩,
        Prod.ext (by change m - p.2 = p.1; omega) rfl⟩
  have hsplit : representations (S : Set ℕ) =
      oldPairs ∪ (eligible.map left ∪ eligible.map right) := by
    ext p
    simp only [mem_filter, HasAntidiagonal.mem_antidiagonal, mem_coe,
      mem_union, hleft, hright, oldPairs, representations]
    rw [hold p.1, hold p.2]
    constructor
    · rintro ⟨hs, ha, hb⟩
      by_cases h1 : k ≤ p.1
      · exact Or.inr (Or.inl ⟨ha, h1, ⟨hb, by omega⟩, hs⟩)
      by_cases h2 : k ≤ p.2
      · exact Or.inr (Or.inr ⟨hb, h2, ⟨ha, by omega⟩, hs⟩)
      exact Or.inl ⟨hs, ⟨ha, by omega⟩, ⟨hb, by omega⟩⟩
    · rintro (⟨hs, ⟨ha, _⟩, ⟨hb, _⟩⟩ | ⟨ha, _, ⟨hb, _⟩, hs⟩ | ⟨hb, _, ⟨ha, _⟩, hs⟩)
      all_goals exact ⟨hs, ha, hb⟩
  have hcross : Disjoint (eligible.map left) (eligible.map right) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have hk := ((hleft p).mp hp).2.1
    have hlt := (hold p.1).mp ((hright p).mp hq).2.2.1
    omega
  have hdisj : Disjoint oldPairs (eligible.map left ∪ eligible.map right) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    change p ∈ representations (old : Set ℕ) at hp
    simp only [representations, mem_filter, mem_coe] at hp
    obtain ⟨ha, hb⟩ := hp.2
    have h1 := (hold p.1).mp ha
    have h2 := (hold p.2).mp hb
    rcases mem_union.mp hq with h | h
    · have hk := ((hleft p).mp h).2.1
      omega
    · have hk := ((hright p).mp h).2.1
      omega
  change (representations (S : Set ℕ)).card = oldPairs.card + 2 * eligible.card
  rw [hsplit, card_union_of_disjoint hdisj, card_union_of_disjoint hcross, card_map, card_map]
  omega

theorem exists_set_of_finite_prefix
    (P : ℕ → Set ℕ → Prop)
    (locality : ∀ n A B, (∀ i ≤ n, i ∈ A ↔ i ∈ B) → (P n A ↔ P n B))
    (finite : ∀ N, ∃ A : Set ℕ, ∀ n ≤ N, P n A) :
    ∃ B : Set ℕ, ∀ n, P n B := by
  classical
  let Prefix (N : ℕ) := {a : Fin (N + 1) → Bool //
    ∃ A : Set ℕ, (∀ i : Fin (N + 1), a i = true ↔ (i : ℕ) ∈ A) ∧
      ∀ n ≤ N, P n A}
  let : ∀ N, Finite (Prefix N) := fun N => by
    dsimp only [Prefix]
    infer_instance
  let : ∀ N, Nonempty (Prefix N) := fun N => by
    obtain ⟨A, hA⟩ := finite N
    exact ⟨⟨fun i => decide ((i : ℕ) ∈ A), A, by simp, hA⟩⟩
  let project {i j : ℕ} (hij : i ≤ j) (a : Prefix j) : Prefix i := by
    refine ⟨fun k => a.1 ⟨k.val, ?_⟩, ?_⟩
    · exact lt_of_lt_of_le k.isLt (Nat.succ_le_succ hij)
    · obtain ⟨A, ha, hA⟩ := a.2
      exact ⟨A, fun k => ha ⟨k.val, lt_of_lt_of_le k.isLt (Nat.succ_le_succ hij)⟩,
        fun n hn => hA n (hn.trans hij)⟩
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite
    (@project) (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ => Set.toFinite _)
  let B : Set ℕ := {i | (f i).1 ⟨i, Nat.lt_succ_self i⟩ = true}
  refine ⟨B, fun n => ?_⟩
  obtain ⟨A, hA, hP⟩ := (f n).2
  refine (locality n A B (fun i hi => ?_)).mp (hP n le_rfl)
  have heq : (f n).1 ⟨i, Nat.lt_succ_of_le hi⟩ = (f i).1 ⟨i, Nat.lt_succ_self i⟩ :=
    congrArg (fun a : Prefix i => a.1 ⟨i, Nat.lt_succ_self i⟩) (hf hi)
  change i ∈ A ↔ (f i).1 ⟨i, Nat.lt_succ_self i⟩ = true
  rw [← heq]
  exact (hA ⟨i, Nat.lt_succ_of_le hi⟩).symm

/-- Each covered sum contributes two ordered representations, with an extra copy
of its diagonal representation available to make up for a missing reversal. -/
theorem midpoint_budget (S : Finset ℕ) (N : ℕ)
    (cover : ∀ t ≤ N, ∃ a ∈ S, ∃ b ∈ S, a + b = t) :
    2 * (N + 1) + (S.filter fun a => N < 2 * a).card ^ 2 ≤
      S.card ^ 2 + (S.filter fun a => 2 * a ≤ N).card := by
  classical
  let L := S.filter fun a => 2 * a ≤ N
  let H := S.filter fun a => N < 2 * a
  let P := (S ×ˢ S).filter fun p => p.1 + p.2 ≤ N
  let I := Finset.range (N + 1)
  let R := fun t : ℕ => P.filter fun p => p.1 + p.2 = t
  let D := fun t : ℕ => L.filter fun a => 2 * a = t
  have hr : P.card = ∑ t ∈ I, (R t).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    apply Finset.mem_range.mpr
    change p.1 + p.2 < N + 1
    omega
  have hd : L.card = ∑ t ∈ I, (D t).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    exact Finset.mem_range.mpr (by omega)
  have htwo : ∀ t ∈ I, 2 ≤ (R t).card + (D t).card := by
    intro t ht
    have ht' : t ≤ N := by
      have h := Finset.mem_range.mp ht
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := cover t ht'
    have hp : (a, b) ∈ R t := by
      simp [R, P, ha, hb, hab, ht']
    by_cases heq : a = b
    · subst b
      have haa : 2 * a = t := by omega
      have hda : a ∈ D t := by simp [D, L, ha, haa, ht']
      have h₁ := Finset.card_pos.mpr ⟨_, hp⟩
      have h₂ := Finset.card_pos.mpr ⟨_, hda⟩
      omega
    · have hrev : b + a = t := by omega
      have hq : (b, a) ∈ R t := by
        simp [R, P, ha, hb, hrev, ht']
      have hneq : (a, b) ≠ (b, a) :=
        fun h => heq (congrArg Prod.fst h)
      have hsub : {(a, b), (b, a)} ⊆ R t := by
        simp [Finset.insert_subset_iff, hp, hq]
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simpa using hneq),
        Finset.card_singleton] at hc
      omega
  have hcount : 2 * (N + 1) ≤ P.card + L.card := by
    rw [hr, hd, ← Finset.sum_add_distrib]
    calc
      2 * (N + 1) = ∑ _t ∈ I, (2 : ℕ) := by
        simp [I, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum htwo
  have hdisj : Disjoint P (H ×ˢ H) := by
    rw [Finset.disjoint_left]
    intro p hp hhp
    have h := (Finset.mem_filter.mp hp).2
    have h₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hhp).1).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hhp).2).2
    omega
  have hbound : P.card + H.card ^ 2 ≤ S.card ^ 2 := by
    have hsub : P ∪ (H ×ˢ H) ⊆ S ×ˢ S := by
      refine Finset.union_subset (Finset.filter_subset _ _) ?_
      intro p hp
      exact Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1,
          (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).1⟩
    have h := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_product,
      Finset.card_product, ← pow_two, ← pow_two] at h
  change 2 * (N + 1) + H.card ^ 2 ≤ S.card ^ 2 + L.card
  omega

private theorem rep_at_zero (B : Set ℕ) (h : 0 ∈ B) : sumRep B 0 = 1 := by
  classical
  rw [sumRep_def, Finset.Nat.antidiagonal_zero]
  trans ({(0,0)} : Finset (ℕ × ℕ)).card
  · congr 1
    apply filter_true_of_mem
    intro p hp
    obtain rfl := mem_singleton.mp hp
    exact ⟨h,h⟩
  · rfl

private theorem rep_prefix {A B : Set ℕ} {n : ℕ} (agree : ∀ i ≤ n, i ∈ A ↔ i ∈ B) :
    sumRep A n = sumRep B n := by
  rw [← sumRep_filter_eq (A := A) (N := n) le_rfl,
      ← sumRep_filter_eq (A := B) (N := n) le_rfl]
  congr 2
  ext i
  simp only [mem_filter,mem_Iic]
  exact and_congr_right fun hi => agree i hi

private theorem stop_of_parent (parent : OMA.R_Erdos28_erdos_28_R2.H1) (cross : H1) : H2 := by
  classical
  intro M hM f later
  by_contra! each
  let P (n : ℕ) (B : Set ℕ) := (n = 0 → 0 ∈ B) ∧
    (1 ≤ sumRep B n ∧ sumRep B n ≤ M) ∧
    ∀ j ≤ n, f j = n → ((Iic n).filter (· ∈ B)).card^2 < 4*n
  have localP (n : ℕ) (A B : Set ℕ) (agree : ∀ i ≤ n, i ∈ A ↔ i ∈ B) : P n A ↔ P n B := by
    have equal : (Iic n).filter (· ∈ A) = (Iic n).filter (· ∈ B) := by
      ext i
      simp only [mem_filter,mem_Iic]
      exact and_congr_right fun hi => agree i hi
    dsimp only [P]
    rw [rep_prefix agree,equal]
    exact and_congr_left' (imp_congr_right fun _ => agree 0 (Nat.zero_le _))
  have finiteP (N : ℕ) : ∃ A, ∀ n ≤ N, P n A := by
    obtain ⟨S,_,s0,thin,blocks⟩ := each (N+1)
    have hN : N < 2^(N+1) := by have := N.lt_two_pow_self; rw [pow_succ]; omega
    refine ⟨(S : Set ℕ),?_⟩
    intro n hn
    refine ⟨fun _ => s0,?_,?_⟩
    · by_cases hz : n = 0
      · subst n
        rw [rep_at_zero (S : Set ℕ) s0]; omega
      · let t := n.log2
        have lo : 2^t ≤ n := Nat.log2_self_le hz
        have hi : n < 2^(t+1) := Nat.lt_log2_self
        have td : t < N+1 := by
          have := Nat.log2_le_self n
          dsimp [t]; omega
        have bounds := blocks t td n (mem_Ico.mpr ⟨lo,hi⟩)
        have eqn := cross S (2^t) n (by simpa [pow_succ,Nat.mul_comm] using hi)
        rw [show 2*(2^t) = 2^(t+1) by ring] at eqn
        rwa [eqn]
    · intro j jle hj
      have bound : (S.filter (· ≤ n)).card^2 < 4*n := by
        simpa [hj] using thin j (by omega) (by omega)
      apply lt_of_eq_of_lt _ bound
      congr 2
      ext i
      simp [and_comm]
  obtain ⟨B,hB⟩ := exists_set_of_finite_prefix P localP finiteP
  have reps n := (hB n).2.1
  have cov n := (reps n).1
  have cap n := (reps n).2
  have all : B+B = Set.univ := Set.eq_univ_iff_forall.mpr fun n => (sumRep_pos_iff B n).mp (cov n)
  exact parent B M hM ((hB 0).1 rfl) reps
    (six_frequently_of_cofinite B (by simp [all]))
    (fun N => counting_sandwich cov cap N)
    (fun N S hN hS => energy_bound_of_cap cap N S hN hS)
    (no_infinite_ap_of_cap cap)
    (fun j => ⟨f j,later j,(hB (f j)).2.2 j (later j) rfl⟩)

/-- The ordered cross-term identity is unconditional. -/
theorem dyadic_formula : H1 := sumRep_eq

/-- A finite obstruction for each prescribed schedule is equivalent to the thin-prefix case. -/
theorem finite_obstruction_iff : OMA.R_Erdos28_erdos_28_R2.H1 ↔ H2 :=
  ⟨fun parent => stop_of_parent parent dyadic_formula, main dyadic_formula⟩

end OMA.R_Erdos28_erdos_28_R2_H1_R1
