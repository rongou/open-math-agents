import OMAStatements.S_oeis_a338929

/-!
OEIS A338929, https://oeis.org/A338929.
The first conjecture follows from a zero-density estimate on prime pairs
(@nijv, desk #526768). For the second, replace the least-prime search by
a test on maximal proper divisors (@GearoidDC, desk #970039).
-/
namespace OMA.R_oeis_a338929_R1
open OMA.S_oeis_a338929 Finset Filter
open scoped Classical

/-- Primes of the form 2q-1 with q prime have relative density zero. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    (((range (N+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime ((p+1)/2))).card : ℝ) /
      (((range (N+1)).filter Nat.Prime).card : ℝ)) atTop (nhds 0)

/-- Infinitely often each maximal proper divisor of p-1 divides q-1 for an earlier prime q. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | Nat.Prime p ∧ ∀ r : ℕ, Nat.Prime r → r ∣ p-1 →
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ (p-1)/r ∣ q-1}

lemma earlier {p m : ℕ} (hp : p.Prime) (big : 3 < p) (h : ¬ IsTerm p)
    (hm : 0 < m) (dv : m ∣ p-1) (lt : m < p-1) :
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ m ∣ q-1 := by
  by_cases pr : (m+1).Prime
  · exact ⟨m+1,pr,by omega,by simp⟩
  have large : 4 ≤ m+1 := by
    by_contra! h
    have : m = 1 ∨ m = 2 := by omega
    rcases this with rfl|rfl <;> exact pr (by decide)
  by_contra! bad
  apply h
  refine ⟨m,⟨large,pr⟩,⟨hp,by omega,(Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mpr dv |>.symm⟩,?_⟩
  rintro q ⟨pq,mq,eq⟩
  exact le_of_not_gt fun l => bad q pq l ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp eq.symm)

lemma omit_iff {p : ℕ} (hp : p.Prime) (big : 3 < p) :
    ¬ IsTerm p ↔ ∀ r : ℕ, Nat.Prime r → r ∣ p-1 →
      ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ (p-1)/r ∣ q-1 := by
  constructor
  · intro h r pr dv
    exact earlier hp big h (Nat.div_pos (Nat.le_of_dvd (by omega) dv) pr.pos)
      (Nat.div_dvd_of_dvd dv) (Nat.div_lt_self (by omega) pr.one_lt)
  · rintro w ⟨m,⟨large,comp⟩,⟨_,_,eq⟩,least⟩
    have dv := (Nat.modEq_iff_dvd' (by omega : 1 ≤ p)).mp eq.symm
    obtain ⟨t,ht⟩ := dv
    have ne : t ≠ 1 := by
      rintro rfl
      rw [mul_one] at ht
      exact comp (by rwa [show m+1 = p by omega])
    obtain ⟨r,pr,rt⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨q,pq,qp,dq⟩ := w r pr (ht.symm ▸ dvd_mul_of_dvd_right rt m)
    have md : m ∣ (p-1)/r := by
      obtain ⟨s,rfl⟩ := rt
      rw [ht,show m*(r*s) = m*s*r by ring,Nat.mul_div_cancel _ pr.pos]
      exact dvd_mul_right _ _
    have mq := md.trans dq
    have l := Nat.le_of_dvd (Nat.sub_pos_of_lt pq.one_lt) mq
    exact qp.not_ge (least ⟨pq,by omega,((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mpr mq).symm⟩)

lemma necessary {p : ℕ} (hp : p.Prime) (big : 3 < p) (h : ¬ IsTerm p) :
    Nat.Prime ((p+1)/2) := by
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨q,pq,lt,dv⟩ := (omit_iff hp big).mp h 2 Nat.prime_two (by omega)
  have l := Nat.le_of_dvd (Nat.sub_pos_of_lt pq.one_lt) dv
  obtain ⟨t,ht⟩ := dv
  have t1 : t = 1 := by
    by_contra hn
    by_cases hz : t = 0
    · rw [hz,mul_zero] at ht
      have := pq.one_lt
      omega
    have := Nat.mul_le_mul_left ((p-1)/2) (show 2 ≤ t by omega)
    omega
  rw [t1,mul_one] at ht
  rwa [show (p+1)/2 = q by omega]

lemma density_of_pairs (h : H1) :
    Tendsto (fun N : ℕ =>
      (((range (N+1)).filter (fun p => Nat.Prime p ∧ IsTerm p)).card : ℝ) /
      (((range (N+1)).filter Nat.Prime).card : ℝ)) atTop (nhds 1) := by
  let P := fun N => (range (N+1)).filter Nat.Prime
  let A := fun N => (range (N+1)).filter (fun p => Nat.Prime p ∧ IsTerm p)
  let B := fun N => (range (N+1)).filter (fun p => Nat.Prime p ∧ Nat.Prime ((p+1)/2))
  have inf : Tendsto (fun N => ((P N).card : ℝ)) atTop atTop := by
    simpa only [P,Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range,
      Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp Nat.tendsto_primeCounting
  have h0 : Tendsto (fun N => (4:ℝ)/(P N).card + (B N).card/(P N).card) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x:=(4:ℝ)) |>.div_atTop inf).add
      (show Tendsto (fun N => ((B N).card:ℝ)/(P N).card) atTop (nhds 0) from h)
  have low := (tendsto_const_nhds (x:=(1:ℝ))).sub h0
  rw [sub_zero] at low
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [inf.eventually (eventually_gt_atTop 0)] with N pos
    have sub : P N ⊆ range 4 ∪ B N ∪ A N := by
      intro p hp
      obtain ⟨hr,pr⟩ := mem_filter.mp hp
      by_cases small : p < 4
      · exact mem_union_left _ (mem_union_left _ (mem_range.mpr small))
      by_cases t : IsTerm p
      · exact mem_union_right _ (mem_filter.mpr ⟨hr,pr,t⟩)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨hr,pr,necessary pr (by omega) t⟩))
    have c := (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_range] at c
    change 1 - ((4:ℝ)/(P N).card + (B N).card/(P N).card) ≤ (A N).card/((P N).card:ℝ)
    rw [← add_div, sub_le_iff_le_add, ← add_div,le_div_iff₀ pos,one_mul,add_comm]
    exact_mod_cast c
  · filter_upwards [inf.eventually (eventually_gt_atTop 0)] with N pos
    apply (div_le_one pos).mpr
    exact_mod_cast card_le_card (show A N ⊆ P N from fun p hp =>
      mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩)

lemma infinite_of_witnesses (h : H2) : Set.Infinite {p : ℕ | p.Prime ∧ ¬ IsTerm p} := by
  apply Set.Infinite.mono _ (Set.Infinite.sdiff h (Set.finite_Iic 3))
  intro p hp
  exact ⟨hp.1.1, (omit_iff hp.1.1 (lt_of_not_ge hp.2)).mpr hp.1.2⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338929.main :=
  fun h₁ h₂ => ⟨density_of_pairs h₁, infinite_of_witnesses h₂⟩

end OMA.R_oeis_a338929_R1
