import OMAReductions.R_mo_212361_R1

/-! Distinct crossings of diagonals in convex polygons. Rich pencils are controlled
by gaps between consecutive endpoints. In a pencil of r diagonals the cyclically
neighboring pairs use r pairs of boundary gaps whose total length is n. At maximum
gap size s, there are at most 2 n² s possible records (two starts, the longer gap,
and the length of the other gap). Each record determines its crossing point.
For bounded pencils, vertex deletion isolates three fixed diagonals with positive
probability independent of n. The problem is due to the MathOverflow author of
https://mathoverflow.net/questions/212361 . Compare @bepolabs' incidence estimate
and the arithmetic-parabola special case https://mathoverflow.net/a/516751 . -/

namespace DiagonalPencils
open scoped BigOperators

theorem rich_tail {α : Type*} (X : Finset α) (r : α → ℕ) (g : α → ℕ → ℕ)
    (n R : ℕ) (npos : 0<n) (Rpos : 0<R)
    (count : ∀ x ∈ X, ∑ s ∈ Finset.Icc 1 n, g x s = r x)
    (length : ∀ x ∈ X, ∑ s ∈ Finset.Icc 1 n, s*g x s ≤ n)
    (capacity : ∀ s ∈ Finset.Icc 1 n, ∑ x ∈ X, g x s ≤ 2*n^2*s) :
    R * (∑ x ∈ X, if R≤r x then (r x)^2 else 0) ≤ 16*n^4 := by
  classical
  let I := Finset.Icc 1 n
  let W (x : α) (s : ℕ) := if R≤r x ∧ r x*s≤2*n then r x*g x s else 0
  have row (x : α) (hx : x∈X) :
      (if R≤r x then (r x)^2 else 0) ≤ 2 * ∑ s ∈ I,W x s := by
    by_cases hr : R≤r x
    · simp only [if_pos hr]
      let B := I.filter (fun s => ¬r x*s≤2*n)
      let A := I.filter (fun s => r x*s≤2*n)
      have total : (∑ s ∈ A, g x s) + (∑ s ∈ B, g x s) = r x := by
        rw [←count x hx]
        exact Finset.sum_filter_add_sum_filter_not ..
      have bad : 2*n*(∑ s ∈ B,g x s) ≤ r x*n := calc
        _ = ∑ s ∈ B, (2*n)*g x s := Finset.mul_sum ..
        _ ≤ ∑ s ∈ B, r x*(s*g x s) := Finset.sum_le_sum (fun s hs => by
          have big := (Finset.mem_filter.mp hs).2
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_right (g x s) (Nat.le_of_lt (Nat.lt_of_not_ge big)))
        _ = r x * ∑ s ∈ B,s*g x s := (Finset.mul_sum ..).symm
        _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans (length x hx))
      have cancel : 2*(∑ s ∈ B,g x s) ≤ r x := by
        exact Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bad) npos
      have twice : r x ≤ 2*(∑ s ∈ A, g x s) := by omega
      have same : (∑ s ∈ I, W x s) = r x * ∑ s ∈ A,g x s := by
        simp only [W,hr,true_and,A,Finset.sum_filter,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        split_ifs <;> simp
      rw [same,pow_two]
      simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (r x) twice
    · simp [hr]
  have column (s : ℕ) (hs : s∈I) :
      (∑ x ∈ X, W x s) ≤ if s ≤ 2*n/R then 4*n^3 else 0 := by
    have spos : 0<s := (Finset.mem_Icc.mp hs).1
    by_cases h : s≤2*n/R
    · rw [if_pos h]
      calc
        _ ≤ ∑ x ∈ X, (2*n/s)*g x s := Finset.sum_le_sum (fun x hx => by
          simp only [W];split
          next e => exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le spos).mpr e.2)
          next => exact Nat.zero_le _)
        _ = (2*n/s)*(∑ x ∈ X,g x s) := (Finset.mul_sum ..).symm
        _ ≤ (2*n/s)*(2*n^2*s) := Nat.mul_le_mul_left _ (capacity s hs)
        _ = ((2*n/s)*s)*(2*n^2) := by ring
        _ ≤ (2*n)*(2*n^2) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
        _ = _ := by ring
    · rw [if_neg h]
      apply le_of_eq (Finset.sum_eq_zero ?_)
      intro x _
      apply if_neg
      intro e
      exact h ((Nat.le_div_iff_mul_le Rpos).mpr (by
        calc s*R ≤ s*r x := Nat.mul_le_mul_left _ e.1
             _ = r x*s := Nat.mul_comm ..
             _ ≤ 2*n := e.2))
  have small : (I.filter (fun s => s ≤ 2*n/R)).card ≤ 2*n/R := by
    calc
      _ ≤ (Finset.Icc 1 (2*n/R)).card := Finset.card_le_card (fun i hi =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1,(Finset.mem_filter.mp hi).2⟩)
      _ = _ := by simp [Nat.card_Icc]
  have mass : (∑ x ∈ X, if R≤r x then (r x)^2 else 0) ≤ 2*((2*n/R)*(4*n^3)) := calc
    _ ≤ ∑ x ∈ X, 2 * ∑ s ∈ I,W x s := Finset.sum_le_sum row
    _ = 2 * ∑ s ∈ I,∑ x ∈ X,W x s := by rw [←Finset.mul_sum,Finset.sum_comm]
    _ ≤ 2 * ∑ s ∈ I, if s≤2*n/R then 4*n^3 else 0 := Nat.mul_le_mul_left _ (Finset.sum_le_sum column)
    _ = 2*((I.filter (fun s => s≤2*n/R)).card*(4*n^3)) := by rw [←Finset.sum_filter];simp
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small)
  calc
    _ ≤ R*(2*((2*n/R)*(4*n^3))) := Nat.mul_le_mul_left _ mass
    _ = ((2*n/R)*R)*(8*n^3) := by ring
    _ ≤ (2*n)*(8*n^3) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = _ := by ring

theorem isolate_three {n R : ℕ} (D : Finset (Finset (Fin n)))
    (three : 3≤D.card) (few : D.card ≤ R)
    (pairs : ∀ a ∈ D,a.card=2) (apart : ∀ a ∈ D, ∀ b ∈ D, a≠b → Disjoint a b) :
    2^(n-2*R) ≤ (Finset.univ.filter (fun S : Finset (Fin n) => (D.filter (· ⊆ S)).card=3)).card := by
  classical
  obtain ⟨C,sub,card⟩ := Finset.exists_subset_card_eq three
  let A := C.biUnion id
  let P := D.biUnion id
  let F := Finset.univ \ P
  have ap : A ⊆ P := by
    intro i hi
    obtain ⟨a,ha,ia⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨a,sub ha,ia⟩
  have bound : P.card ≤ 2*R := calc
    _ ≤ D.card*2 := Finset.card_biUnion_le_card_mul _ _ _ (fun e he => (pairs _ he).le)
    _ ≤ _ := by omega
  have fcard : n-2*R ≤ F.card := by
    dsimp [F]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp;omega
  let f (T : Finset (Fin n)) := A ∪ T
  have skip {T} (hT : T∈F.powerset) {z} (hz : z∈T) : z∉P :=
    (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hT) hz)).2
  have maps (T) (hT : T∈F.powerset) : (D.filter (· ⊆ f T)).card=3 := by
    rw [←card]
    congr 1
    ext e
    constructor
    · intro he
      obtain ⟨ed,ef⟩ := Finset.mem_filter.mp he
      by_contra absent
      have ne : e.Nonempty := Finset.card_pos.mp (by rw [pairs _ ed];decide)
      obtain ⟨z,ze⟩ := ne
      have zp : z∈P := Finset.mem_biUnion.mpr ⟨e,ed,ze⟩
      rcases Finset.mem_union.mp (ef ze) with za|zt
      · obtain ⟨a,ac,az⟩ := Finset.mem_biUnion.mp za
        exact Finset.disjoint_left.mp (apart e ed a (sub ac) (fun eq => absent (eq ▸ ac))) ze az
      · exact skip hT zt zp
    · intro ec
      exact Finset.mem_filter.mpr ⟨sub ec, fun z ze => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e,ec,ze⟩)⟩
  have inj {T} (ht : T∈F.powerset) {U} (hu : U∈F.powerset) (eq : f T=f U) : T=U := by
    ext z
    constructor
    · intro zt
      have zf : z∈f U := eq ▸ Finset.mem_union_right A zt
      exact (Finset.mem_union.mp zf).resolve_left (fun za => skip ht zt (ap za))
    · intro zu
      have zf : z∈f T := eq.symm ▸ Finset.mem_union_right A zu
      exact (Finset.mem_union.mp zf).resolve_left (fun za => skip hu zu (ap za))
  calc
    2^(n-2*R) ≤ 2^F.card := Nat.pow_le_pow_right (by decide) fcard
    _ = F.powerset.card := (Finset.card_powerset F).symm
    _ ≤ _ := Finset.card_le_card_of_injOn f
      (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _,maps T hT⟩) (fun _ ht _ hu => inj ht hu)

private theorem flag {β : Type*} (s : Finset β) (p : β→Prop) [DecidablePred p] :
    (s.filter p).card = ∑ z∈s, if p z then 1 else 0 := by rw [←Finset.sum_filter];simp

theorem low_count {α : Type*} (X : Finset α) {n R M : ℕ} (D : α → Finset (Finset (Fin n)))
    (nlarge : 2*R ≤ n)
    (pairs : ∀ x∈X, ∀ e∈D x,e.card=2)
    (apart : ∀ x∈X,∀ a∈D x,∀ b∈D x,a≠b → Disjoint a b)
    (isolated : ∀ S : Finset (Fin n), M*(X.filter (fun x => ((D x).filter (· ⊆ S)).card=3)).card ≤ n^4) :
    M*(X.filter (fun x => 3≤(D x).card ∧ (D x).card<R)).card ≤ 2^(2*R)*n^4 := by
  classical
  let Y := X.filter (fun x => 3≤(D x).card ∧ (D x).card<R)
  let hit (x : α) (S : Finset (Fin n)) := ((D x).filter (· ⊆ S)).card=3
  have count : Y.card * 2^(n-2*R) ≤ ∑ S : Finset (Fin n), (X.filter (fun x => hit x S)).card := calc
    _ = ∑ x∈Y, 2^(n-2*R) := by simp
    _ ≤ ∑ x∈Y,(Finset.univ.filter (hit x)).card := Finset.sum_le_sum (fun x hx => by
      obtain ⟨xx,lo,hi⟩ := Finset.mem_filter.mp hx
      exact isolate_three _ lo hi.le (pairs _ xx) (apart _ xx))
    _ = ∑ S : Finset (Fin n),∑ x∈Y,if hit x S then 1 else 0 := by
      simp only [flag];rw [Finset.sum_comm]
    _ ≤ ∑ S : Finset (Fin n),(X.filter (fun x => hit x S)).card := Finset.sum_le_sum (fun S _ => by
      rw [flag]; apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      intros;exact Nat.zero_le _)
  have joined : (M*Y.card)*2^(n-2*R) ≤ (2^(2*R)*n^4)*2^(n-2*R) := calc
    _ = M*(Y.card*2^(n-2*R)) := Nat.mul_assoc ..
    _ ≤ M*∑ S : Finset (Fin n), (X.filter (fun x => hit x S)).card := Nat.mul_le_mul_left _ count
    _ = ∑ S : Finset (Fin n),M*(X.filter (fun x => hit x S)).card := Finset.mul_sum ..
    _ ≤ ∑ _S : Finset (Fin n), n^4 := Finset.sum_le_sum (fun S _ => isolated S)
    _ = 2^n*n^4 := by simp
    _ = _ := by
      have e : n=2*R+(n-2*R) := by omega
      conv_lhs => arg 1;rw [e,pow_add]
      ring
  exact Nat.le_of_mul_le_mul_right joined (by positivity)

theorem labels_tail {α : Type*} (X : Finset α) (r : α → ℕ) {n R : ℕ} (hn : 0<n) (hr : 0<R)
    (L : α → Finset ((Fin n × Fin n × Bool) × (ℕ × ℕ)))
    (labels : ∀ x∈X, (L x).card=r x ∧ (∑ e∈L x,e.2.1)≤n ∧
      ∀ e∈L x, 1≤e.2.1 ∧ e.2.1≤n ∧ e.2.2<e.2.1)
    (unique : ∀ x∈X,∀ y∈X,x≠y → Disjoint (L x) (L y)) :
    R*(∑ x∈X, if R≤r x then (r x)^2 else 0) ≤ 16*n^4 := by
  classical
  let I := Finset.Icc 1 n
  let slice (x : α) (s : ℕ) := (L x).filter (fun e => e.2.1=s)
  let g (x : α) (s : ℕ) := (slice x s).card
  apply rich_tail X r g n R hn hr
  · intro x hx
    rw [←(labels x hx).1]
    change (∑ s ∈ I, ((L x).filter (fun e => e.2.1=s)).card) = (L x).card
    simp only [flag]
    rw [Finset.sum_comm]
    apply Eq.trans _ (show (∑ _e ∈ L x, 1) = (L x).card by simp)
    apply Finset.sum_congr rfl
    intro e he
    have mem : e.2.1∈I := Finset.mem_Icc.mpr ⟨((labels x hx).2.2 e he).1,((labels x hx).2.2 e he).2.1⟩
    simp [mem]
  · intro x hx
    refine le_trans (le_of_eq ?_) (labels x hx).2.1
    change (∑ s∈I,s*((L x).filter (fun e => e.2.1=s)).card) = _
    simp only [flag,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e he
    have mem : e.2.1∈I := Finset.mem_Icc.mpr ⟨((labels x hx).2.2 e he).1,((labels x hx).2.2 e he).2.1⟩
    simp [mul_ite,mem]
  · intro s hs
    have distinct : (X : Set α).PairwiseDisjoint (fun x => slice x s) := by
      intro x hx y hy ne
      exact (unique x hx y hy ne).mono (Finset.filter_subset ..) (Finset.filter_subset ..)
    change (∑ x∈X,(slice x s).card) ≤ _
    rw [← Finset.card_biUnion distinct]
    let B : Finset ((Fin n × Fin n × Bool) × (ℕ × ℕ)) :=
      Finset.univ.product (({s} : Finset ℕ).product (Finset.range s))
    calc
      _ ≤ B.card := Finset.card_le_card (fun e h => by
        obtain ⟨x,hx,he⟩ := Finset.mem_biUnion.mp h
        obtain ⟨hl,eq⟩ := Finset.mem_filter.mp he
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
          ⟨Finset.mem_singleton.mpr eq,Finset.mem_range.mpr (eq ▸ ((labels x hx).2.2 e hl).2.2)⟩⟩)
      _ = (Finset.univ : Finset (Fin n × Fin n × Bool)).card *
          (({s} : Finset ℕ).product (Finset.range s)).card := Finset.card_product _ _
      _ = _ := by
        rw [show (({s} : Finset ℕ).product (Finset.range s)).card = 1*s from
          (Finset.card_product _ _).trans (by simp)]
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, pow_two]

theorem choose_four_bounds (n : ℕ) (hn : 4≤n) :
    24*n.choose 4 ≤ n^4 ∧ n^4 ≤ 24*n.choose 4 + 6*n^3 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  have e := Nat.descFactorial_eq_factorial_mul_choose (4+t) 4
  simp [Nat.descFactorial,Nat.factorial,show 4+t-3=t+1 by omega,
    show 4+t-2=t+2 by omega,show 4+t-1=t+3 by omega] at e
  constructor <;> rw [←e] <;> ring_nf <;> omega

theorem estimate (a n f q y h : ℕ) (np : 0<n)
    (lower : n^4 ≤ 24*q+6*n^3) (loss : q≤f+y+h)
    (low : 8*a*y ≤ n^4) (high : 8*a*h ≤ n^4) (small : 6*a*n^3≤n^4) :
    a*n^4 < a*(24*f)+24*n^4 := by
  have step := Nat.mul_le_mul_left a lower
  have charge := Nat.mul_le_mul_left (24*a) loss
  have sn : 0 < n^4 := Nat.pow_pos np
  nlinarith only [step,charge,low,high,small,sn]

end DiagonalPencils
namespace OMA.R_mo_212361_R1_H2_R1
open OMA.S_mo_212361 DiagonalPencils
open scoped Classical

/-- Cyclic encoding of a minimizing polygon. Consecutive diagonals through a point
supply records consisting of two starting vertices, the choice of the longer gap,
its length, and the other length minus one. The total of the longer lengths at
one point is at most the perimeter in boundary steps. -/
def H1 : Prop :=
  ∀ n : ℕ, 4≤n → ∃ p : Fin n → Plane, ConvexIndependent ℝ p ∧
    let D (x : Plane) := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun e => ∃ a∈e, ∃ b∈e, a≠b ∧ x∈openSegment ℝ (p a) (p b))
    ∃ (X : Finset Plane) (L : Plane → Finset ((Fin n × Fin n × Bool) × (ℕ × ℕ))),
      (X : Set Plane)=crossingPoints p ∧ X.card=fewestCrossings n ∧
      (∑ x∈X,(D x).card.choose 2)=n.choose 4 ∧
      (∀ x∈X, 2≤(D x).card ∧ ∀ a∈D x,∀ b∈D x,a≠b → Disjoint a b) ∧
      (∀ x∈X, (L x).card=(D x).card ∧ (∑ e∈L x,e.2.1)≤n ∧
        ∀ e∈L x, 1≤e.2.1 ∧ e.2.1≤n ∧ e.2.2<e.2.1) ∧
      ∀ x∈X,∀ y∈X,x≠y → Disjoint (L x) (L y)

/-- Only points incident to exactly three retained chords need an asymptotic incidence
estimate. Every retained subpolygon is allowed, and the scale is the ambient n. -/
def H2 : Prop :=
  ∀ M : ℕ, 0<M → ∃ N : ℕ, ∀ n≥N, ∀ p : Fin n → Plane, ConvexIndependent ℝ p →
    let D (x : Plane) := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun e => ∃ a∈e, ∃ b∈e, a≠b ∧ x∈openSegment ℝ (p a) (p b))
    ∀ (S : Finset (Fin n)) (Y : Finset Plane),
      (∀ x∈Y, ((D x).filter (· ⊆ S)).card=3) → M*Y.card ≤ n^4

theorem main : H1 → H2 → OMA.R_mo_212361_R1.H2 := by
  classical
  intro model rare k
  let a := k+1
  let R := 128*a
  let M := (2^(2*R)*R^2)*(8*a)
  have ap : 0<a := by dsimp [a];omega
  have rp : 0<R := by dsimp [R];omega
  have mp : 0<M := by dsimp [M];positivity
  obtain ⟨N,hn⟩ := rare M mp
  refine ⟨max N (max 4 (2*R)),?_⟩
  intro n large
  have nN : N≤n := le_trans (le_max_left ..) large
  have n4 : 4≤n := by omega
  have nR : 2*R≤n := by omega
  have np : 0<n := by omega
  obtain ⟨p,convex,X,L,_,card,total,pencil,labels,dis⟩ := model n n4
  let D (x : Plane) := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun e => ∃ a∈e, ∃ b∈e, a≠b ∧ x∈openSegment ℝ (p a) (p b))
  let r (x : Plane) := (D x).card
  let Y := X.filter (fun x => 3≤r x ∧ r x<R)
  let H := ∑ x∈X, if R≤r x then (r x)^2 else 0
  have high : R*H ≤ 16*n^4 := labels_tail X r np rp L labels dis
  have low : M*Y.card ≤ 2^(2*R)*n^4 := by
    apply low_count X D nR
    · intro x hx e he
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    · exact fun x hx => (pencil x hx).2
    · intro S
      apply hn n nN p convex S
      intro x hx
      exact (Finset.mem_filter.mp hx).2
  have low' : 8*a*(R^2*Y.card) ≤ n^4 := by
    apply Nat.le_of_mul_le_mul_left (c := 2^(2*R)) _ (by positivity)
    simpa [M,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using low
  have high' : 8*a*H ≤ n^4 := by
    apply Nat.le_of_mul_le_mul_left (c := 16) _ (by decide)
    change 128*a*H ≤ 16*n^4 at high
    convert high using 1 <;> ring
  have zcount : (∑ x∈X,(r x).choose 2) = n.choose 4 := total
  have base : X.card ≤ n.choose 4 := by
    rw [←zcount]
    calc
      _ = ∑ _x ∈ X, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => Nat.choose_pos ((pencil x hx).1))
  have loss : n.choose 4 ≤ X.card+R^2*Y.card+H := by
    rw [←zcount]
    calc
      _ ≤ ∑ x∈X,(1+(if 3≤r x ∧ r x<R then R^2 else 0)+(if R≤r x then (r x)^2 else 0)) :=
        Finset.sum_le_sum (fun x hx => by
          have two : 2≤r x := (pencil x hx).1
          by_cases big : R≤r x
          · simp only [if_pos big];exact le_trans (Nat.choose_le_pow ..) (by omega)
          by_cases small : r x=2
          · simp [small]
          · have mid : 3≤r x ∧ r x<R := by omega
            simp only [if_pos mid,if_neg big,Nat.add_zero]
            exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left mid.2.le 2).trans (by omega)))
      _ = _ := by
        dsimp [H,Y];rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter]
        simp [Nat.mul_comm]
  obtain ⟨upper,lower⟩ := choose_four_bounds n n4
  have small : 6*a*n^3 ≤ n^4 := by
    have le : 6*a≤n := by dsimp [R] at nR;omega
    calc 6*a*n^3 ≤ n*n^3 := Nat.mul_le_mul_right _ le
         _ = n^4 := by ring
  have est := estimate a n X.card (n.choose 4) (R^2*Y.card) H np lower loss low' high' small
  have dom : 24*X.card ≤ n^4 := (Nat.mul_le_mul_left 24 base).trans upper
  rw [card] at dom est
  change ((k:ℤ)+1)*|24*(fewestCrossings n:ℤ) - 1*(n:ℤ)^4| < 24*(n:ℤ)^4
  have di : 24*(fewestCrossings n:ℤ) ≤ (n:ℤ)^4 := by exact_mod_cast dom
  have ei : ((k:ℤ)+1)*(n:ℤ)^4 < ((k:ℤ)+1)*(24*(fewestCrossings n:ℤ))+24*(n:ℤ)^4 := by
    exact_mod_cast est
  rw [one_mul, abs_of_nonpos (sub_nonpos.mpr di)]
  linarith
end OMA.R_mo_212361_R1_H2_R1
