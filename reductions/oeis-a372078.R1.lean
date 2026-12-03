import OMAStatements.S_oeis_a372078
import Mathlib
/-! The two models have the same initial values and greedy rule. The first occurrence of p as a factor uses p times the least available prime below p. -/

namespace OMA.R_oeis_a372078_R1
namespace Reference

/-- `a 1 = 1`, `a 2 = 2`, `a 3 = 3`; for `n > 3`, the least positive integer not among
`a 1, ..., a (n - 1)` that is coprime to `a (n - 1)` and has a common factor with one of
`a 1, ..., a (n - 2)`. -/
private noncomputable def a (n : ℕ) : ℕ :=
  if _h : n ≤ 3 then n
  else sInf {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧
      Nat.Coprime x (a (n - 1)) ∧
      ∃ i : Fin n, 0 < (i : ℕ) ∧ (i : ℕ) + 2 ≤ n ∧ 1 < Nat.gcd x (a i)}
termination_by n
decreasing_by
  all_goals first
    | exact i.isLt
    | omega

private def Eligible (n x : ℕ) : Prop :=
  0 < x ∧ (∀ i, 0 < i → i < n → a i ≠ x) ∧
    x.Coprime (a (n-1)) ∧ ∃ i, 0 < i ∧ i+2 ≤ n ∧ 1 < x.gcd (a i)

private theorem seed {n : ℕ} (hn : n ≤ 3) : a n = n := by
  rw [a.eq_def, dif_pos hn]

private theorem rule {n : ℕ} (hn : 3 < n) : a n = sInf {x | Eligible n x} := by
  conv_lhs => rw [a.eq_def]
  rw [dif_neg (not_le_of_gt hn)]
  congr 1
  ext x
  unfold Eligible
  constructor
  · rintro ⟨hx,hf,hc,i,hi,hin,hg⟩
    exact ⟨hx, fun j hj hjn => hf ⟨j,hjn⟩ hj, hc, i,hi,hin,hg⟩
  · rintro ⟨hx,hf,hc,i,hi,hin,hg⟩
    exact ⟨hx, fun j hj => hf j hj j.isLt, hc, ⟨i,by omega⟩,hi,hin,hg⟩

private theorem selected {n : ℕ} (hn : 3 < n) : Eligible n (a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpos : ∀ i, 0 < i → i < n → 0 < a i := by
      intro i hi hin
      by_cases h : i ≤ 3
      · simpa [seed h] using hi
      · exact (ih i hin (by omega)).1
    have hn2 : 1 < a (n-2) := by
      by_cases h : n-2 ≤ 3
      · rw [seed h]
        omega
      · have hp := hpos (n-2) (by omega) (by omega)
        have hf := (ih (n-2) (by omega) (by omega)).2.1 1 (by decide) (by omega)
        rw [seed (by decide : 1 ≤ 3)] at hf
        omega
    have hc : (a (n-2)).Coprime (a (n-1)) := by
      by_cases h : n-1 ≤ 3
      · have he : n = 4 := by omega
        subst n
        simpa only [show 4-2=2 by decide, show 4-1=3 by decide,
          seed (by decide : 2 ≤ 3), seed (by decide : 3 ≤ 3)] using (by decide : Nat.Coprime 2 3)
      · have hh := (ih (n-1) (by omega) (by omega)).2.2.1
        simpa only [show n-1-1=n-2 by omega] using hh.symm
    let M := (∑ i : Fin n, a i) + 1
    let y := a (n-2) * (1 + M * a (n-1))
    have hypos : 0 < y := by
      dsimp [y]
      positivity
    have hg : Nat.Coprime (1+M*a (n-1)) (a (n-1)) := by
      rw [Nat.coprime_add_mul_right_left]
      exact Nat.coprime_one_left _
    have hlarge : M ≤ y := by
      have hm := hpos (n-1) (by omega) (by omega)
      calc
        M = M * 1 := (mul_one _).symm
        _ ≤ M * a (n-1) := Nat.mul_le_mul_left _ hm
        _ ≤ 1 + M * a (n-1) := by omega
        _ ≤ y := by
          dsimp [y]
          simpa using Nat.mul_le_mul_right (1+M*a (n-1)) (show 1 ≤ a (n-2) by omega)
    have hy : Eligible n y := by
      refine ⟨hypos, ?_, hc.mul_left hg, n-2, by omega, by omega, ?_⟩
      · intro i _ hi he
        have hl : a i ≤ ∑ j : Fin n, a j :=
          Finset.single_le_sum (f := fun j : Fin n => a j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ ⟨i,hi⟩)
        dsimp [M] at hlarge
        omega
      · have hd : a (n-2) ∣ y.gcd (a (n-2)) :=
          Nat.dvd_gcd (dvd_mul_right _ _) dvd_rfl
        exact hn2.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hypos) hd)
    rw [rule hn]
    exact Nat.sInf_mem (s := {x | Eligible n x}) ⟨y,hy⟩

private theorem minimal {n x : ℕ} (hn : 3 < n) (hx : Eligible n x) : a n ≤ x := by
  rw [rule hn]
  exact Nat.sInf_le hx

private theorem pos {n : ℕ} (hn : 0 < n) : 0 < a n := by
  by_cases h : n ≤ 3
  · simpa [seed h] using hn
  · exact (selected (by omega)).1

private theorem gcd_gt {p x y : ℕ} (hp : p.Prime) (hx : 0 < x)
    (hpx : p ∣ x) (hpy : p ∣ y) : 1 < x.gcd y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd hpx hpy))

private theorem index_gt_three {p n : ℕ} (hp : 3 < p) (hn : 0 < n)
    (h : p ∣ a n) : 3 < n := by
  by_contra! H
  rw [seed H] at h
  have := Nat.le_of_dvd hn h
  omega

private theorem factor_order {p q n : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hn : 0 < n) (hdq : q ∣ a n) : ∃ i, 0 < i ∧ i < n ∧ p ∣ a i := by
  by_cases hq3 : q ≤ 3
  · have hp2 := hp.two_le
    have he : p = 2 := by omega
    have he' : q = 3 := by omega
    subst p
    subst q
    refine ⟨2, by decide, ?_, by rw [seed (by decide : 2 ≤ 3)]⟩
    by_contra! H
    rw [seed (by omega : n ≤ 3)] at hdq
    have := Nat.le_of_dvd hn hdq
    omega
  by_contra! H
  have hExists : ∃ j, 0 < j ∧ q ∣ a j := ⟨n,hn,hdq⟩
  let j := Nat.find hExists
  obtain ⟨hj,hqj⟩ := Nat.find_spec hExists
  have hjn : j ≤ n := Nat.find_min' hExists ⟨hn,hdq⟩
  have hj3 := index_gt_three (by omega : 3 < q) hj hqj
  have hp_before (i : ℕ) (hi : 0 < i) (hij : i < j) : ¬p ∣ a i :=
    H i hi (by omega)
  have hq_before (i : ℕ) (hi : 0 < i) (hij : i < j) : ¬q ∣ a i := by
    intro h
    exact (Nat.find_min hExists hij) ⟨hi,h⟩
  obtain ⟨m,hm⟩ := hqj
  have hm0 : 0 < m := by
    by_contra! hh
    have he : m = 0 := by omega
    have hjpos := pos hj
    rw [hm, he, mul_zero] at hjpos
    omega
  obtain ⟨_,_,hc,i,hi,hij,hg⟩ := selected hj3
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  have hri := hd.trans (Nat.gcd_dvd_right _ _)
  have hrj := hd.trans (Nat.gcd_dvd_left _ _)
  have hrq : r ≠ q := by
    rintro rfl
    exact hq_before i hi (by omega) hri
  rw [hm] at hrj
  have hrm : r ∣ m := (hr.dvd_mul.mp hrj).resolve_left
    (fun h => hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))
  have hpm : 0 < p*m := Nat.mul_pos hp.pos hm0
  have Hx : Eligible j (p*m) := by
    refine ⟨hpm, ?_, ?_, i, hi,hij,gcd_gt hr hpm (hrm.trans (dvd_mul_left m p)) hri⟩
    · intro u hu huj he
      have h : p ∣ a u := he ▸ dvd_mul_right p m
      exact hp_before u hu huj h
    · have hm' : m.Coprime (a (j-1)) := hc.of_dvd_left (by rw [hm]; exact dvd_mul_left m q)
      exact (hp.coprime_iff_not_dvd.mpr (hp_before (j-1) (by omega) (by omega))).mul_left hm'
  have hless := Nat.mul_lt_mul_of_pos_right hpq hm0
  rw [← hm] at hless
  exact (not_lt_of_ge (minimal hj3 Hx)) hless

/-- The first multiple of a new prime is the prime times the smallest
previously available prime coprime to the previous term. -/
theorem first_multiple_cofactor {p n : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hn : 0 < n)
    (hd : p ∣ a n) (hprior : ∀ i, 0 < i → i < n → ¬p ∣ a i) :
    ∃ r : ℕ, r.Prime ∧ r < p ∧ ¬r ∣ a (n-1) ∧ a n = p*r ∧
      ∀ q : ℕ, q.Prime → q < p → ¬q ∣ a (n-1) → r ≤ q := by
  have hn3 := index_gt_three hp3 hn hd
  obtain ⟨_,_,hc,i,hi,hin,hg⟩ := selected hn3
  obtain ⟨r,hr,hrg⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  have hri := hrg.trans (Nat.gcd_dvd_right _ _)
  have hrn := hrg.trans (Nat.gcd_dvd_left _ _)
  have hrp : r < p := by
    by_contra! h
    rcases h.eq_or_lt with he | hlt
    · exact hprior i hi (by omega) (he ▸ hri)
    · obtain ⟨j,hj,hji,hjp⟩ := factor_order hp hr hlt hi hri
      exact hprior j hj (by omega) hjp
  have hprev {q : ℕ} (hq : q.Prime) (hq' : q ∣ a n) : ¬q ∣ a (n-1) := by
    intro h
    have h' := Nat.dvd_gcd hq' h
    rw [show (a n).gcd (a (n-1)) = 1 from hc] at h'
    exact hq.not_dvd_one h'
  have candidate {q : ℕ} (hq : q.Prime) (hq' : q < p) (hqprev : ¬q ∣ a (n-1)) :
      Eligible n (p*q) := by
    obtain ⟨j,hj,hjn,hqj⟩ := factor_order hq hp hq' hn hd
    have hj2 : j+2 ≤ n := by
      by_contra! h
      exact hqprev ((show n-1=j by omega) ▸ hqj)
    refine ⟨Nat.mul_pos hp.pos hq.pos, ?_, ?_, j,hj,hj2,
      gcd_gt hq (Nat.mul_pos hp.pos hq.pos) (dvd_mul_left q p) hqj⟩
    · intro t ht htn he
      exact hprior t ht htn (he ▸ dvd_mul_right p q)
    · exact (hp.coprime_iff_not_dvd.mpr (hprev hp hd)).mul_left
        (hq.coprime_iff_not_dvd.mpr hqprev)
  have hm := minimal hn3 (candidate hr hrp (hprev hr hrn))
  have hdiv : p*r ∣ a n := (hp.coprime_iff_not_dvd.mpr
    (fun h => hrp.ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm)).mul_dvd_of_dvd_of_dvd hd hrn
  have he := Nat.le_antisymm hm (Nat.le_of_dvd (pos hn) hdiv)
  refine ⟨r,hr,hrp,hprev hr hrn,he,?_⟩
  intro q hq hqp hq'
  have hmin := minimal hn3 (candidate hq hqp hq')
  rw [he] at hmin
  exact Nat.le_of_mul_le_mul_left hmin hp.pos

theorem introducedByThree_iff {p n : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hn : 0 < n)
    (hd : p ∣ a n) (hprior : ∀ i, 0 < i → i < n → ¬p ∣ a i) :
    a n = 3*p ↔ 2 ∣ a (n-1) ∧ ¬3 ∣ a (n-1) := by
  obtain ⟨r,hr,hrp,hrnot,he,hmin⟩ := first_multiple_cofactor hp hp3 hn hd hprior
  constructor
  · intro h
    have hr3 : r=3 := Nat.eq_of_mul_eq_mul_left hp.pos
      (he.symm.trans (h.trans (mul_comm 3 p)))
    subst r
    refine ⟨?_,hrnot⟩
    by_contra hd2
    have := hmin 2 Nat.prime_two (by omega) hd2
    omega
  · rintro ⟨h2,h3⟩
    have hle := hmin 3 (by decide) hp3 h3
    have hr2 := hr.two_le
    have hrne : r ≠ 2 := fun h => hrnot (h ▸ h2)
    have hr3 : r = 3 := by omega
    rw [he,hr3,mul_comm]

end Reference

open Reference

open OMA.S_oeis_a372078 (L)

private noncomputable def history (n : ℕ) : List ℕ :=
  ((List.range' 1 n).map a).reverse

private theorem prefix_succ (n : ℕ) : history (n+1) = a (n+1) :: history n := by
  simp [history, List.range'_1_concat, Nat.add_comm]

private theorem mem_prefix {n x : ℕ} : x ∈ history n ↔ ∃ i, 0 < i ∧ i ≤ n ∧ a i = x := by
  simp only [history, List.mem_reverse, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i,⟨hi,hin⟩,he⟩
    exact ⟨i,by omega,by omega,he⟩
  · rintro ⟨i,hi,hin,he⟩
    exact ⟨i,⟨by omega,by omega⟩,he⟩

private theorem next_prefix (k : ℕ) :
    OMA.S_oeis_a372078.next (history (k+3)) = a (k+4) := by
  rw [show history (k+3) = a (k+3) :: history (k+2) from prefix_succ (k+2)]
  rw [OMA.S_oeis_a372078.next, rule (by omega : 3 < k+4)]
  refine congrArg sInf ?_
  ext x
  have hmem : x ∈ a (k+3) :: history (k+2) ↔ ∃ i, 0 < i ∧ i ≤ k+3 ∧ a i = x := by
    rw [← prefix_succ (k+2), mem_prefix]
  simp only [Set.mem_ofPred_eq, Eligible, show k+4-1=k+3 by omega, hmem]
  constructor
  · rintro ⟨hx,hfresh,hc,y,hy,hng⟩
    obtain ⟨i,hi,hil,rfl⟩ := mem_prefix.mp hy
    refine ⟨hx, ?_, hc, i,hi,by omega, ?_⟩
    · intro j hj hj' he
      exact hfresh ⟨j,hj,by omega,he⟩
    · have hpos := Nat.gcd_pos_of_pos_left (a i) hx
      change x.gcd (a i) ≠ 1 at hng
      omega
  · rintro ⟨hx,hfresh,hc,i,hi,hil,hgt⟩
    refine ⟨hx, ?_, hc, a i, mem_prefix.mpr ⟨i,hi,by omega,rfl⟩, ne_of_gt hgt⟩
    rintro ⟨j,hj,hj',he⟩
    exact hfresh j hj (by omega) he

private theorem prefixes_match (k : ℕ) : L k = history (k+3) := by
  induction k with
  | zero =>
    change [3,2,1] = [a 3,a 2,a 1]
    rw [seed (by decide : 3≤3), seed (by decide : 2≤3), seed (by decide : 1≤3)]
  | succ k ih =>
    calc
      L (k+1) = OMA.S_oeis_a372078.next (L k) :: L k := rfl
      _ = a (k+4) :: history (k+3) := by rw [ih, next_prefix k]
      _ = history (k+3+1) := (prefix_succ (k+3)).symm
      _ = history (k+1+3) := by rfl

private theorem list_model_eq {n : ℕ} (hn : 0 < n) : OMA.S_oeis_a372078.a n = a n := by
  simp only [OMA.S_oeis_a372078.a, prefixes_match, history, List.reverse_reverse]
  have h : n-1 < ((List.range' 1 (n+3)).map a).length := by simp; omega
  rw [List.getD_eq_getElem _ 0 h, List.getElem_map, List.getElem_range'_1]
  congr 1
  omega

private theorem small_prime_not_triple {p n : ℕ} (hp : p.Prime) (hp3 : p ≤ 3) (hn : 0 < n)
    (hd : p ∣ a n) (hf : ∀ i, 0 < i → i < n → ¬p ∣ a i) : a n ≠ 3*p := by
  have hpn : p ≤ n := by
    by_contra! H
    rw [seed (by omega : n ≤ 3)] at hd
    exact (not_le_of_gt H) (Nat.le_of_dvd hn hd)
  have hnp : n ≤ p := by
    by_contra! H
    exact hf p hp.pos H (by rw [seed hp3])
  rw [show n=p by omega, seed hp3]
  have := hp.pos
  omega

/-- The predecessor immediately preceding the first occurrence of the
prime as a factor is even but is not a multiple of three. -/
private def predecessorCondition (p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ ∃ n, 0 < n ∧ p ∣ OMA.S_oeis_a372078.a n ∧
    (∀ i, 0 < i → i < n → ¬p ∣ OMA.S_oeis_a372078.a i) ∧
    2 ∣ OMA.S_oeis_a372078.a (n-1) ∧ ¬3 ∣ OMA.S_oeis_a372078.a (n-1)

private def reported : Set ℕ :=
  (({5, 13, 17, 29, 41, 43, 47, 59, 67, 97, 157} : Finset ℕ) : Set ℕ)

private theorem reported_bound {p : ℕ} (h : p ∈ reported) : p ≤ 157 := by
  simp [reported] at h
  omega

private theorem source_iff_condition (p : ℕ) :
    (p.Prime ∧ ∃ n, 1 ≤ n ∧ OMA.S_oeis_a372078.a n = 3*p ∧
      ∀ m, 1 ≤ m → m < n → ¬p ∣ OMA.S_oeis_a372078.a m) ↔ predecessorCondition p := by
  constructor
  · rintro ⟨hp,n,hn,he,hprior⟩
    have hn0 : 0 < n := by omega
    have ha := list_model_eq hn0
    have he' : a n = 3*p := ha.symm.trans he
    have hd : p ∣ a n := he' ▸ dvd_mul_left p 3
    have hf (i : ℕ) (hi : 0 < i) (h : i < n) : ¬p ∣ a i :=
      (list_model_eq hi) ▸ hprior i (by omega) h
    have hp3 : 3 < p := by
      by_contra! H
      exact (small_prime_not_triple hp H hn0 hd hf) he'
    have aux := (introducedByThree_iff hp hp3 hn0 hd hf).mp he'
    have hj := index_gt_three hp3 hn0 hd
    have hpv := list_model_eq (n := n-1) (by omega)
    exact ⟨hp,hp3,n,hn0,ha.symm ▸ hd,hprior,hpv.symm ▸ aux.1,hpv.symm ▸ aux.2⟩
  · rintro ⟨hp,hp3,n,hn,hd,hf,h2,h3⟩
    have ha := list_model_eq hn
    have hd' : p ∣ a n := ha ▸ hd
    have hfn (i : ℕ) (hi : 0 < i) (h : i < n) : ¬p ∣ a i :=
      (list_model_eq hi) ▸ hf i hi h
    have hj := index_gt_three hp3 hn hd'
    have hpv := list_model_eq (n := n-1) (by omega)
    have he := (introducedByThree_iff hp hp3 hn hd' hfn).mpr ⟨hpv ▸ h2,hpv ▸ h3⟩
    exact ⟨hp,n,by omega,ha.trans he,hf⟩

/-- Verify the finite range through the largest reported prime using the predecessor condition. -/
def H1 : Prop := ∀ p : ℕ, p ≤ 157 → (predecessorCondition p ↔ p ∈ reported)

/-- No first introduction after the published cutoff has an even predecessor
that is coprime to three. -/
def H2 : Prop := ∀ p : ℕ, 157 < p → ¬ predecessorCondition p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372078.main := by
  intro h₁ h₂
  ext p
  rw [Set.mem_ofPred_eq, source_iff_condition]
  change predecessorCondition p ↔ p ∈ reported
  by_cases h : p ≤ 157
  · exact h₁ p h
  · exact iff_of_false (h₂ p (by omega)) (fun hp => h (reported_bound hp))

/-- The two predecessor conditions are together equivalent to the conjecture. -/
theorem converse (h : type_of% @OMA.S_oeis_a372078.main) : H1 ∧ H2 := by
  have hm (p : ℕ) : predecessorCondition p ↔ p ∈ reported := by
    rw [← source_iff_condition]
    exact Set.ext_iff.mp h p
  exact ⟨fun p _ => hm p, fun p hp hc => (not_le_of_gt hp) (reported_bound ((hm p).mp hc))⟩

end OMA.R_oeis_a372078_R1
