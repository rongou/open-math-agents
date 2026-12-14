import OMAStatements.S_oeis_a337226

/-!
# Every distance occurs in OEIS A337226

Samuel B. Reid, August 2020. Source: https://oeis.org/A337226.
Official Lean statement from PR #16760.

Suppose a positive gap is missing. Greediness then forces the number of
first occurrences up to N to be at most (N+C)/2. Write each repeat
position as its immediate predecessor plus the intervening gap. Both
summands are injective as functions of the repeat number. Their sums
grow slowly enough that each summand must take all but finitely many
values. But a predecessor which is itself a repeat gives a distinct
nonconsecutive gap outside the range of the second summand. Hence all
but finitely many positions would have to be first occurrences. This
contradicts the bound from greediness.
-/

namespace OMA.S_oeis_a337226

def q0 (a : ℕ → ℕ) (t : ℕ) : Prop := 1 ≤ t ∧ ∀ s, 1 ≤ s → s < t → a s ≠ a t
def q1 (a : ℕ → ℕ) (h : ℕ) : Prop := ∀ j, 1 ≤ j → a j ≠ a (j+h)
noncomputable def q2 (a : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (q0 a)

/-- Arithmetic information from consecutive occurrences, indexed from zero. -/
structure Trace (a : ℕ → ℕ) where
  p : ℕ → ℕ
  d : ℕ → ℕ
  extra : ℕ → ℕ
  C : ℕ
  p_inj : Function.Injective p
  d_inj : Function.Injective d
  p_pos : ∀ i, 1 ≤ p i
  d_pos : ∀ i, 1 ≤ d i
  bound : ∀ i, p i + d i ≤ 2*i + C
  extra_inj : Set.InjOn extra {i | ¬ q0 a (p i)}
  extra_avoid : ∀ i, ¬ q0 a (p i) → ∀ j, extra i ≠ d j

end OMA.S_oeis_a337226

namespace OMA.S_oeis_a337226

theorem q3 {a : ℕ → ℕ} (ha : IsA337226 a) {d i j : ℕ} (hd : 0 < d)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hei : a i = a (i+d)) (hej : a j = a (j+d)) : i = j := by
  let n := max (i+d) (j+d)
  have hn : 1 ≤ n := by dsimp [n]; omega
  exact (ha n hn).2.1 d hd i j hi hj (le_max_left ..) (le_max_right ..) hei hej

/-- All equalities of gap at most h have already occurred by some finite cutoff. -/
private theorem q4 {a : ℕ → ℕ} (ha : IsA337226 a) (h : ℕ) :
    ∃ M : ℕ, ∀ t d, M ≤ t → 0 < d → d ≤ h → a t ≠ a (t+d) := by
  induction h with
  | zero => exact ⟨1, by intros; omega⟩
  | succ h ih =>
    obtain ⟨M,hM⟩ := ih
    by_cases hx : ∃ u, 1 ≤ u ∧ a u = a (u+(h+1))
    · obtain ⟨u,hu,he⟩ := hx
      refine ⟨max M (u+1), ?_⟩
      intro t d ht hd hd' eq
      by_cases hsmall : d ≤ h
      · exact hM t d (by omega) hd hsmall eq
      · have deq : d = h+1 := by omega
        subst d
        have := q3 ha (by omega) hu (by omega : 1 ≤ t) he eq
        omega
    · refine ⟨max M 1, ?_⟩
      intro t d ht hd hd' eq
      by_cases hsmall : d ≤ h
      · exact hM t d (by omega) hd hsmall eq
      · have deq : d = h+1 := by omega
        exact hx ⟨t, by omega, deq ▸ eq⟩

/-- A replacement at the last index is allowed if every newly created gap was absent. -/
private theorem q5 {a : ℕ → ℕ} (ha : IsA337226 a) {n v : ℕ} (hn : 1 ≤ n)
    (safe : ∀ i, 1 ≤ i → i < n → a i = v → q1 a (n-i)) :
    GoodUpTo (Function.update a n v) n := by
  intro k hk i j hi hj hik hjk hi' hj'
  have hin : i ≠ n := by omega
  have hjn : j ≠ n := by omega
  rw [Function.update_of_ne hin] at hi'
  rw [Function.update_of_ne hjn] at hj'
  by_cases hie : i+k = n
  · rw [hie, Function.update_self] at hi'
    by_cases hje : j+k = n
    · omega
    · rw [Function.update_of_ne hje] at hj'
      have h := safe i hi (by omega) hi' j hj
      have heq : n-i=k := by omega
      rw [heq] at h
      exact False.elim (h hj')
  · rw [Function.update_of_ne hie] at hi'
    by_cases hje : j+k = n
    · rw [hje, Function.update_self] at hj'
      have h := safe j hj (by omega) hj' i hi
      have heq : n-j=k := by omega
      rw [heq] at h
      exact False.elim (h hi')
    · rw [Function.update_of_ne hje] at hj'
      exact (ha n hn).2.1 k hk i j hi hj hik hjk hi' hj'

private theorem q6 {a : ℕ → ℕ} (ha : IsA337226 a) {h : ℕ}
    (hh : 0 < h) (hm : q1 a h) :
    ∃ M : ℕ, ∀ t, M ≤ t → q0 a t → ¬ q0 a (t+h) := by
  obtain ⟨M,hM⟩ := q4 ha h
  refine ⟨M, ?_⟩
  intro t ht hb hb'
  have hne := hb'.2 t hb.1 (by omega)
  have ht' : 1 ≤ t+h := hb'.1
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply (ha (t+h) ht').2.2 (a t) (ha t hb.1).1 hlt
    apply q5 ha ht'
    intro i hi hit he
    have eq : i = t := by
      rcases lt_trichotomy i t with hil | hil | hil
      · exact False.elim (hb.2 i hi hil he)
      · exact hil
      · have hno := hM t (i-t) ht (by omega) (by omega)
        have : t+(i-t)=i := by omega
        exact False.elim (hno (by rw [this]; exact he.symm))
    subst i
    simpa using hm
  · apply (ha t hb.1).2.2 (a (t+h)) (ha (t+h) ht').1 hgt
    apply q5 ha hb.1
    intro i hi hit he
    exact False.elim (hb'.2 i hi (by omega) he)

/-- The late birth indices and their shift by a missing gap are disjoint. -/
theorem q7 (a : ℕ → ℕ) (ha : IsA337226 a) (h : ℕ) (hh : 0 < h)
    (hm : q1 a h) : ∃ C, ∀ N, 2*(q2 a N).card ≤ N+C := by
  classical
  obtain ⟨M,hM⟩ := q6 ha hh hm
  refine ⟨M+h, ?_⟩
  intro N
  let B := q2 a N
  let R := B.filter (fun i => M ≤ i)
  let S := R.image (fun t => t+h)
  have hb (i : ℕ) : i ∈ B ↔ 1 ≤ i ∧ i ≤ N ∧ q0 a i := by
    simp [B,q2,and_assoc]
  have hr (i : ℕ) : i ∈ R ↔ i ∈ B ∧ M ≤ i := by simp [R]
  have hS : S.card = R.card := Finset.card_image_of_injective _ (fun i j e => by change i+h = j+h at e; omega)
  have hdis : Disjoint B S := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    have h1 := (hr t).mp ht
    exact hM t h1.2 ((hb t).mp h1.1).2.2 ((hb _).mp hx).2.2
  have hun : B ∪ S ⊆ Finset.Icc 1 (N+h) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hs
    · have := (hb x).mp hx
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
      have := (hb t).mp ((hr t).mp ht).1
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hpart : B ⊆ Finset.range M ∪ R := by
    intro x hx
    by_cases hmx : M ≤ x
    · exact Finset.mem_union_right _ ((hr x).mpr ⟨hx,hmx⟩)
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  have hsize := Finset.card_le_card hun
  rw [Finset.card_union_of_disjoint hdis, hS, Nat.card_Icc] at hsize
  have hsize' := (Finset.card_le_card hpart).trans (Finset.card_union_le ..)
  rw [Finset.card_range] at hsize'
  change 2*B.card ≤ N+(M+h)
  omega

end OMA.S_oeis_a337226

namespace OMA.S_oeis_a337226

private def q8 (a : ℕ → ℕ) (t : ℕ) : Prop := 1 ≤ t ∧ ¬ q0 a t

private def q9 (a : ℕ → ℕ) (t : ℕ) : ℕ :=
  Nat.findGreatest (fun x => a x = a t) (t-1)

private theorem q10 {a : ℕ → ℕ} {t : ℕ} (ht : q8 a t) :
    1 ≤ q9 a t ∧ q9 a t < t ∧ a (q9 a t) = a t ∧
    ∀ x, x < t → a x = a t → x ≤ q9 a t := by
  obtain ⟨ht,hb⟩ := ht
  simp only [q0, ht, true_and, not_forall, ne_eq, not_not] at hb
  obtain ⟨w,hw,hw',hw''⟩ := hb
  have hx : w ≤ t-1 := by omega
  have h1 : w ≤ q9 a t := Nat.le_findGreatest (P := fun x => a x = a t) hx hw''
  have h2 : q9 a t ≤ t-1 := Nat.findGreatest_le (t-1)
  refine ⟨by omega, by omega, Nat.findGreatest_spec (P := fun x => a x = a t) hx hw'', ?_⟩
  intro x hx he
  exact Nat.le_findGreatest (by omega) he

private theorem q11 {a : ℕ → ℕ} (ha : IsA337226 a)
    {x y X Y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hx' : x < X) (hy' : y < Y)
    (he : a x = a X) (hf : a y = a Y) (h : X-x=Y-y) : x = y ∧ X=Y := by
  have hG := (ha (max X Y) (by omega)).2.1
  have hxx : x+(X-x)=X := by omega
  have hyy : y+(X-x)=Y := by omega
  have heq := hG (X-x) (by omega) x y hx hy (by omega) (by omega) (by rw [hxx, he]) (by rw [hyy, hf])
  exact ⟨heq, by omega⟩

open scoped Classical in
private theorem q12 {a : ℕ → ℕ} {C : ℕ}
    (hC : ∀ N, 2*(q2 a N).card ≤ N+C) (i : ℕ) :
    i < Nat.count (q8 a) (2*i+C+3) := by
  classical
  let N := 2*i+C+2
  have hpartition := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (p := q0 a)
  have hcount : Nat.count (q8 a) (N+1) =
      ((Finset.Icc 1 N).filter (fun t => ¬ q0 a t)).card := by
    rw [Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    ext t
    constructor
    · intro hx
      obtain ⟨hr, hp, hb⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp, Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩, hb⟩
    · intro hx
      obtain ⟨hr,hb⟩ := Finset.mem_filter.mp hx
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hu),hl,hb⟩
  have hbirth := hC N
  unfold q2 at hbirth
  rw [show 2*i+C+3 = N+1 by simp [N, Nat.add_assoc], hcount]
  simp [Nat.card_Icc] at hpartition
  dsimp [N] at *
  omega

theorem q13 (a : ℕ → ℕ) (ha : IsA337226 a)
    (hB : ∃ C, ∀ N, 2*(q2 a N).card ≤ N+C) : Nonempty (Trace a) := by
  classical
  obtain ⟨C,hC⟩ := hB
  let t := Nat.nth (q8 a)
  have htinf : (Set.ofPred (q8 a)).Infinite := by
    intro hf
    let i := hf.toFinset.card
    have hc := q12 hC i
    have hb : Nat.count (q8 a) (2*i+C+3) ≤ i := by
      rw [Nat.count_eq_card_filter_range]
      apply Finset.card_le_card
      intro x hx
      exact hf.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
    omega
  have ht : ∀ i, q8 a (t i) := Nat.nth_mem_of_infinite htinf
  have hti : Function.Injective t := Nat.nth_injective htinf
  let p := fun i => q9 a (t i)
  let d := fun i => t i - p i
  have hp := fun i => q10 (ht i)
  refine ⟨⟨p, d, (fun i => t i - q9 a (p i)), C+2, ?_, ?_, (fun i => (hp i).1), ?_, ?_, ?_, ?_⟩⟩
  · intro i j he
    apply hti
    have haux {i j} (h : p i = p j) : ¬ (t i < t j) := by
      intro hij
      have hv : a (t i) = a (t j) := (hp i).2.2.1.symm.trans ((congrArg a h).trans (hp j).2.2.1)
      have hh := (hp j).2.2.2 _ hij hv
      have hlt := (hp i).2.1
      change t i ≤ p j at hh
      change p i < t i at hlt
      omega
    exact le_antisymm (le_of_not_gt (haux he.symm)) (le_of_not_gt (haux he))
  · intro i j he
    apply hti
    exact (q11 ha (hp i).1 (hp j).1 (hp i).2.1 (hp j).2.1 (hp i).2.2.1 (hp j).2.2.1 he).2
  · intro i
    have hlt := (hp i).2.1
    dsimp [d,p]
    omega
  · intro i
    have hn := Nat.nth_lt_of_lt_count (q12 hC i)
    change t i < 2*i+C+3 at hn
    have hlt := (hp i).2.1
    dsimp [d,p]
    omega
  · intro i hi j hj he
    have hi' := q10 (a := a) (t := p i) ⟨(hp i).1,hi⟩
    have hj' := q10 (a := a) (t := p j) ⟨(hp j).1,hj⟩
    exact hti (q11 ha hi'.1 hj'.1 (hi'.2.1.trans (hp i).2.1)
      (hj'.2.1.trans (hp j).2.1) (hi'.2.2.1.trans (hp i).2.2.1)
      (hj'.2.2.1.trans (hp j).2.2.1) he).2
  · intro i hi j he
    have hi' := q10 (a := a) (t := p i) ⟨(hp i).1,hi⟩
    obtain ⟨h1,h2⟩ := q11 ha hi'.1 (hp j).1 (hi'.2.1.trans (hp i).2.1) (hp j).2.1
      (hi'.2.2.1.trans (hp i).2.2.1) (hp j).2.2.1 he
    have hj := hti h2
    have hlt := hi'.2.1
    change q9 a (p i) = p j at h1
    subst j
    omega

end OMA.S_oeis_a337226

namespace OMA.S_oeis_a337226
open Finset

/-- The least possible sum of distinct nonnegative integers of prescribed cardinality. -/
private theorem q14 (s : Finset ℕ) :
    ∑ i ∈ range s.card, i ≤ ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    have ha : a ∉ s := fun hs => (h _ hs).false
    have hcard : s.card ≤ a := by
      calc
        s.card ≤ (range a).card := card_le_card (fun x hx => mem_range.mpr (h x hx))
        _ = a := card_range a
    rw [card_insert_of_notMem ha, sum_range_succ, sum_insert ha]
    omega

private theorem q15 (n m : ℕ) :
    ∑ i ∈ range (n+m), i = (∑ i ∈ range n, i) + n*m + ∑ i ∈ range m, i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, sum_range_succ, ih, sum_range_succ, Nat.mul_succ]
    omega

/-- If the pointwise sums of two injections stay below 2n+C, each injection
omits only finitely many values. Omitting k fixed values adds k*n-O(1)
to the least possible sum of n distinct integers. -/
private theorem q16 (p d : ℕ → ℕ) (C : ℕ) (hp : Function.Injective p)
    (hd : Function.Injective d) (hb : ∀ i, p i + d i ≤ 2*i+C) : (Set.range d)ᶜ.Finite := by
  classical
  by_contra h
  obtain ⟨F,hF,hcard⟩ := (show (Set.range d)ᶜ.Infinite from h).exists_subset_card_eq (C+1)
  let n := (∑ x ∈ F, x) + 1
  let I := range n
  let P := I.image p
  let D := I.image d
  have cd : D.card=n := by simp [D,I,card_image_of_injective _ hd]
  have cp : P.card=n := by simp [P,I,card_image_of_injective _ hp]
  have disj : Disjoint D F := by
    rw [Finset.disjoint_left]
    intro x hx hf
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact hF hf ⟨_,rfl⟩
  have hP := q14 P
  rw [cp] at hP
  have hD := q14 (D ∪ F)
  rw [card_union_of_disjoint disj, cd, hcard, q15, sum_union disj] at hD
  have sp : ∑ x ∈ P, x = ∑ i ∈ I, p i := by
    exact sum_image (fun i _ j _ hij => hp hij)
  have sd : ∑ x ∈ D, x = ∑ i ∈ I, d i := by
    exact sum_image (fun i _ j _ hij => hd hij)
  rw [sp] at hP
  rw [sd] at hD
  have cap : (∑ i ∈ I, p i) + (∑ i ∈ I, d i) ≤ 2*(∑ i ∈ range n,i)+n*C := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ i ∈ I, (2*i+C) := sum_le_sum fun i _ => hb i
      _ = _ := by simp [I,sum_add_distrib, Finset.mul_sum]
  have hmul : n*(C+1) = n*C+n := by ring
  rw [hmul] at hD
  have hn : (∑ x ∈ F, x) < n := Nat.lt_succ_self _
  omega

theorem q17 (a : ℕ → ℕ) (hB : ∃ C, ∀ N, 2*(q2 a N).card ≤ N+C)
    (T : Trace a) : False := by
  classical
  have hd := q16 T.p T.d T.C T.p_inj T.d_inj T.bound
  have hp := q16 T.d T.p T.C T.d_inj T.p_inj (fun i => by simpa [Nat.add_comm] using T.bound i)
  let B : Set ℕ := {i | ¬ q0 a (T.p i)}
  have bfin : B.Finite := by
    apply Set.Finite.of_injOn (t := (Set.range T.d)ᶜ) (f := T.extra) _ T.extra_inj hd
    intro i hi hmem
    obtain ⟨j,hj⟩ := hmem
    exact T.extra_avoid i hi j hj.symm
  have hfin : {t | ¬ q0 a t}.Finite := by
    apply (hp.union (bfin.image T.p)).subset
    intro t ht
    by_cases hm : t ∈ Set.range T.p
    · obtain ⟨i,rfl⟩ := hm
      exact Or.inr ⟨i,ht,rfl⟩
    · exact Or.inl hm
  obtain ⟨M,hM⟩ := hfin.bddAbove
  obtain ⟨C,hC⟩ := hB
  let N := 2*M+C+2
  have sub : Icc (M+1) N ⊆ q2 a N := by
    intro t ht
    have ht' := mem_Icc.mp ht
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,ht'.2⟩,?_⟩
    by_contra hx
    have := hM (show t ∈ {u | ¬ q0 a u} from hx)
    omega
  have how := card_le_card sub
  rw [Nat.card_Icc] at how
  specialize hC N
  dsimp [N] at how hC
  omega

end OMA.S_oeis_a337226

open OMA.S_oeis_a337226 in
theorem OMA.solution : type_of% @OMA.S_oeis_a337226.main := by
  intro a ha h hh
  have existsPair : ∃ j, 1 ≤ j ∧ a j = a (j+h) := by
    by_contra! hm
    have hB := q7 a ha h hh hm
    obtain ⟨T⟩ := q13 a ha hB
    exact q17 a hB T
  obtain ⟨j,hj,he⟩ := existsPair
  refine ⟨j, ⟨hj,he⟩, ?_⟩
  intro i hi
  exact q3 ha hh hi.1 hj hi.2 he
