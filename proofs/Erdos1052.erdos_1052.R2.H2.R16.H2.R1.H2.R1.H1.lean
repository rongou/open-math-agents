import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1
import Mathlib

-- Credit: @longvvy

/-!
# The multiple-of-three branch at the odd core 3⁷

Write a = 3b. Route the simple primes to the two factors of
2^a + 1 = (2^b + 1)(2^(2b) - 2^b + 1). The first factor receives
the denominator 5 and the second receives 13. The distribution of
the four copies of 3 then determines how many powers of two can
occur on each side. The dyadic budget leaves only two possibilities.
One side in each case has a small denominator, either 5 or 39.
A reciprocal tail bound and a finite search exclude both.

The routing lemma is adapted from Erdos1052.Core625.split_support in
reductions/Erdos1052.erdos_1052.R2.H2.R7.lean. The search adapts
@longvvy's proof in PR #266957 to a two-sided interval about a power
of two, so that the smaller cyclotomic factor can also be tested.
-/

namespace CubeSplit
open Finset

abbrev shift (q : ℕ) := ordCompl[2] (1+q)
abbrev shifts (T : Finset ℕ) := ∏ q ∈ T, shift q
abbrev base (T : Finset ℕ) := ∏ q ∈ T, q
abbrev regular (T : Finset ℕ) := ∀ q ∈ T, q.Prime ∧ q ≠ 2

lemma split_support (R : Finset ℕ) {A B D : ℕ} (hR : regular R)
    (hbal : A * B * shifts R = D * base R) : (fun (A B D : ℕ) (R : Finset ℕ) => (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d * e = D ∧
    A * shifts T = d * base T ∧ B * shifts U = e * base U : Prop)) A B D R := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hr | hr
    · subst R
      exact ⟨∅, ∅, A, B, by simp, by simp, by simpa [shifts,base] using hbal, by simp [shifts,base], by simp [shifts,base]⟩
    let p := R.max' hr
    have hp : p ∈ R := Finset.max'_mem R hr
    have hprime := (hR p hp).1
    have hnot : ¬ p ∣ shifts R := by
      intro h
      apply OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift hr hR
      exact h.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1+q) 2)
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * base R := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hprime.dvd_mul.mp h).resolve_right hnot
    have leftCase (a b : ℕ) (hb : a * b * shifts R = D * base R) (hpa : p ∣ a) :
        (fun (A B D : ℕ) (R : Finset ℕ) => (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d * e = D ∧
    A * shifts T = d * base T ∧ B * shifts U = e * base U : Prop)) a b D R := by
      obtain ⟨w, rfl⟩ := hpa
      have hrem : w * shift p * b * shifts (R.erase p) = D * base (R.erase p) := by
        apply Nat.eq_of_mul_eq_mul_left hprime.pos
        calc p * (w * shift p * b * shifts (R.erase p))
            = (p*w) * b * (shift p * shifts (R.erase p)) := by ac_rfl
          _ = (p*w) * b * shifts R := by unfold shifts; rw [Finset.mul_prod_erase R shift hp]
          _ = D * base R := hb
          _ = p * (D * base (R.erase p)) := by
            rw [show base R = p * base (R.erase p) from
              (Finset.mul_prod_erase R (fun q : ℕ => q) hp).symm]
            ac_rfl
      obtain ⟨T,U,d,e,hdis,heq,hde,ht,hu⟩ := ih (R.erase p) (Finset.erase_ssubset hp)
        (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [heq]
      have hT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T,U,d,e,Finset.disjoint_insert_left.mpr ⟨hU,hdis⟩, ?_,hde, ?_,hu⟩
      · rw [Finset.insert_union, heq, Finset.insert_erase hp]
      · change p*w * (∏ q ∈ insert p T, shift q) = d * ∏ q ∈ insert p T, q
        rw [Finset.prod_insert hT, Finset.prod_insert hT]
        change p*w * (shift p * shifts T) = d * (p * base T)
        calc p*w * (shift p * shifts T) = p * (w * shift p * shifts T) := by ac_rfl
          _ = p * (d * base T) := by rw [ht]
          _ = d * (p * base T) := by ac_rfl
    rcases hprime.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T,U,d,e,hd,he,hde,ht,hu⟩ := leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U,T,e,d,hd.symm, (Finset.union_comm U T).trans he, (Nat.mul_comm e d).trans hde, hu, ht⟩


def M : ℕ := 1024

def Near (x a : ℕ) : Prop :=
  (M-1)*2^a ≤ M*x ∧ M*x ≤ (M+1)*2^a

def uniqueFive (r : ℕ) (xs : List (ℕ × List ℕ)) :=
  if r = 5 then xs.eraseDups else xs

lemma mem_uniqueFive {r : ℕ} {xs : List (ℕ × List ℕ)} {x : ℕ × List ℕ}
    (h : x ∈ xs) : x ∈ uniqueFive r xs := by
  unfold uniqueFive
  split <;> simpa using h

def splits (h : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | r :: rs =>
    let xs := splits h rs
    uniqueFive r <| xs.map (fun x => (x.1, r :: x.2)) ++
      (xs.filter fun x => decide (2 * (r * x.1) ≤ h)).map (fun x => (r * x.1, x.2))

def cut (n r k : ℕ) : ℕ :=
  r * M * (2*k+4) / (r*M - n*(M+1)) + 2


def trial : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43]

def composite (p : ℕ) : Bool :=
  trial.any fun d => decide (1 < d ∧ d < p ∧ d ∣ p)

def row (ban : List ℕ) (ok : ℕ → ℕ → Bool) (l h d : ℕ) : ℕ → ℕ → Bool
  | 0, b => decide (h < b*d)
  | fuel+1, b =>
    let y := b*d - 1
    decide (h < b*d) ||
      ((decide (y < l ∨ y ∈ ban) || composite y || ok y b) &&
        row ban ok l h d fuel (2*b))


def search (ban : List ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, n, l, rs =>
    let r := rs.prod
    let h := cut n r rs.length
    decide (r*M < n*(M-1)) ||
      (decide (n * (M+1) < r*M) &&
       (decide (h ≤ l) ||
       (splits h rs).all fun x =>
         row ban (fun y b => search ban fuel (n*b) (y+1) (y :: x.2)) l h x.1 24 (2 ^ ((l/x.1).log2+1))))

section Arithmetic

lemma split_exists {h d : ℕ} {rs : List ℕ} (hp : ∀ r ∈ rs, Nat.Prime r)
    (hd : d ∣ rs.prod) (hb : 2*d ≤ h) :
    ∃ u t : List ℕ, (d,t) ∈ splits h rs ∧ rs.Perm (u ++ t) ∧ u.prod = d := by
  induction rs generalizing d with
  | nil =>
    have : d = 1 := Nat.eq_one_of_dvd_one hd
    subst d
    exact ⟨[], [], by simp [splits], by simp, rfl⟩
  | cons r rs ih =>
    have hr := hp r (by simp)
    have ht : ∀ q ∈ rs, Nat.Prime q := fun q hq => hp q (by simp [hq])
    rw [List.prod_cons] at hd
    by_cases rd : r ∣ d
    · obtain ⟨e, rfl⟩ := rd
      have de := (Nat.mul_dvd_mul_iff_left hr.pos).mp hd
      have he : e ≤ r * e := Nat.le_mul_of_pos_left e hr.pos
      obtain ⟨u,t,hmem,perm,hu⟩ := ih ht de (by omega)
      refine ⟨r :: u,t,?_,perm.cons r,by simp [hu]⟩
      rw [splits]
      apply mem_uniqueFive
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨(e,t), List.mem_filter.mpr ⟨hmem,decide_eq_true hb⟩,rfl⟩)
    · have de := (hr.coprime_iff_not_dvd.mpr rd).symm.dvd_of_dvd_mul_left hd
      obtain ⟨u,t,hmem,perm,hu⟩ := ih ht de hb
      refine ⟨u,r :: t,?_,(perm.cons r).trans ?_,hu⟩
      · rw [splits]
        apply mem_uniqueFive
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(d,t),hmem,rfl⟩)
      · exact List.perm_middle.symm


structure State (x a n l : ℕ) (rs : List ℕ) (S : Finset ℕ) : Prop where
  big : Near x a
  low : 3 ≤ l
  roots : ∀ r ∈ rs, Nat.Prime r
  primes : ∀ p ∈ S, Nat.Prime p ∧ l ≤ p
  eqn : x*n * (∏ p ∈ S, (p+1)) = 2^a * rs.prod * ∏ p ∈ S, p

variable {x a n l : ℕ} {rs : List ℕ} {S : Finset ℕ}

lemma State.positive (s : State x a n l rs S) : 0 < rs.prod := by
  exact List.prod_pos (fun r hr => (s.roots r hr).pos)

lemma State.less (s : State x a n l rs S) : n*(M-1) ≤ rs.prod*M := by
  have hq : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (s.primes p hp).1.pos
  have he : x*n ≤ 2^a * rs.prod := by
    apply Nat.le_of_mul_le_mul_right _ hq
    rw [← s.eqn]
    exact Nat.mul_le_mul_left _ (prod_le_prod' (fun i _ => Nat.le_succ i))
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℕ)^a)
  nlinarith only [Nat.mul_le_mul_left M he, Nat.mul_le_mul_right n s.big.1]

lemma State.peel (s : State x a n l rs S) {p h : ℕ} (hp : p ∈ S)
    (hmin : ∀ q ∈ S, p ≤ q) (ph : p < h) :
    ∃ (j d : ℕ) (u t : List ℕ), 0 < j ∧ p+1 = 2^j*d ∧
      (d,t) ∈ splits h rs ∧ rs.Perm (u ++ t) ∧ u.prod = d ∧
      State x a (n*2^j) (p+1) (p::t) (S.erase p) := by
  obtain ⟨pp,pl⟩ := s.primes p hp
  have lo := s.low
  obtain ⟨j,d,od,fac⟩ := Nat.exists_eq_two_pow_mul_odd (show p+1 ≠ 0 by omega)
  have hj : 0 < j := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, pow_zero, one_mul] at fac
    have := Nat.odd_iff.mp (pp.eq_two_or_odd'.resolve_left (by omega))
    have := Nat.odd_iff.mp od
    omega
  have j2 : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have h2d : 2*d ≤ p+1 := by rw [fac]; exact Nat.mul_le_mul_right d j2
  have dp : d ∣ p+1 := ⟨2^j, by rw [fac, mul_comm]⟩
  have cd : Nat.Coprime d (∏ q ∈ S, q) := by
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    apply Nat.Coprime.symm
    apply (s.primes q hq).1.coprime_iff_not_dvd.mpr
    intro hqd
    have := Nat.le_of_dvd (show 0 < d by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at fac) hqd
    have := hmin q hq
    omega
  have dr : d ∣ rs.prod := by
    have dv : d ∣ 2^a * rs.prod * ∏ q ∈ S, q := by
      rw [← s.eqn]
      exact dvd_mul_of_dvd_right (dp.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hp)) _
    exact (Nat.coprime_two_right.mpr od |>.pow_right a).dvd_of_dvd_mul_left
      (cd.dvd_of_dvd_mul_right dv)
  obtain ⟨u,t,mem,perm,hu⟩ := split_exists s.roots dr (by omega : 2*d ≤ h)
  refine ⟨j,d,u,t,hj,fac,mem,perm,hu,s.big,by omega,?_,?_,?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact pp
    · exact s.roots r (perm.mem_iff.mpr (List.mem_append_right _ hr))
  · intro q hq
    obtain ⟨ne,mq⟩ := mem_erase.mp hq
    exact ⟨(s.primes q mq).1,lt_of_le_of_ne (hmin q mq) (Ne.symm ne)⟩
  · have E := s.eqn
    rw [← mul_prod_erase S (fun x => x+1) hp, ← mul_prod_erase S (fun x => x) hp,
        perm.prod_eq, List.prod_append, hu, fac] at E
    rw [List.prod_cons]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < d by by_contra! h0; simp [Nat.eq_zero_of_le_zero h0] at fac)
    linear_combination E

end Arithmetic

section Tail

variable {x a n l : ℕ} {rs : List ℕ} {S : Finset ℕ}

/-- Each available odd factor pays for at most one future step. -/
def w (L r : ℕ) : ℚ := min (2 / ((L:ℚ)-1)) (1 / ((r:ℚ)-1))

lemma wpos {L r : ℕ} (L3 : 3 ≤ L) (pr : Nat.Prime r) : 0 ≤ w L r := by
  have hr : 1 < (r:ℚ) := by exact_mod_cast pr.one_lt
  have hl : 1 < (L:ℚ) := by exact_mod_cast (show 1 < L by omega)
  exact le_min (by positivity) (by positivity)

lemma wsum {L : ℕ} (L3 : 3 ≤ L) (hr : ∀ r ∈ rs, Nat.Prime r) :
    0 ≤ (rs.map (w L)).sum := by
  induction rs with
  | nil => simp
  | cons r t ih =>
    rw [List.map_cons,List.sum_cons]
    exact add_nonneg (wpos L3 (hr _ (by simp))) (ih (fun q hq => hr q (by simp [hq])))

lemma wcap (L : ℕ) (t : List ℕ) :
    (t.map (w L)).sum ≤ t.length * (2 / ((L:ℚ)-1)) := by
  induction t with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [show w L r ≤ 2 / ((L:ℚ)-1) from min_le_left _ _]

/-- B tracks the smallest possible Mersenne prime. Such steps double B+1
and are paid for by a separate geometric series. -/
lemma charge (s : State x a n l rs S) (L B : ℕ) (L3 : 3 ≤ L) (Ll : L ≤ l)
    (B3 : 3 ≤ B) (bm : ∀ p ∈ S, ∀ j : ℕ, p+1 = 2^j → B ≤ p) :
    ∑ p ∈ S, (1 / ((p:ℚ)+1)) ≤ (rs.map (w L)).sum + 4 / ((B:ℚ)-1) := by
  induction S using Finset.strongInductionOn generalizing n l rs B with
  | _ S ih =>
    have bq : 1 < (B:ℚ) := by exact_mod_cast (show 1 < B by omega)
    rcases S.eq_empty_or_nonempty with he | hs
    · rw [he,sum_empty]
      exact add_nonneg (wsum L3 s.roots) (by positivity)
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    have hmin : ∀ q ∈ S, p ≤ q := fun q hq => S.min'_le q hq
    have lp := (s.primes p hp).2
    obtain ⟨j,d,u,t,hj,fac,_,perm,hu,next⟩ := s.peel hp hmin (Nat.lt_succ_self p)
    have recu := fun b => ih _ (erase_ssubset hp) next b (by omega : L ≤ p+1)
    rw [← add_sum_erase _ _ hp, (perm.map _).sum_eq,List.map_append,List.sum_append]
    have pq : 1 < (p:ℚ) := by exact_mod_cast (show 1 < p by omega)
    have cost : 1 / ((p:ℚ)+1) + w L p ≤ 2 / ((p:ℚ)-1) := by
      have h1 : 1 / ((p:ℚ)+1) ≤ 1 / ((p:ℚ)-1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      exact (add_le_add h1 (show w L p ≤ 1 / ((p:ℚ)-1) from min_le_right _ _)).trans_eq (by ring)
    cases u with
    | nil =>
      have pow : p+1 = 2^j := by simpa [← hu] using fac
      have bp := bm p hp j pow
      have hn : ∀ q ∈ S.erase p, ∀ i : ℕ, q+1 = 2^i → 2*p+1 ≤ q := by
        intro q hq i qi
        have lt : p < q := lt_of_le_of_ne (hmin q (mem_of_mem_erase hq)) (ne_of_mem_erase hq).symm
        have ji : j < i := by
          by_contra! h
          have := Nat.pow_le_pow_right (by decide : 0 < 2) h
          omega
        have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ i by omega)
        rw [pow_succ,← pow,← qi] at h2
        omega
      have h := recu (2*p+1) (by omega : 3 ≤ 2*p+1) hn
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        Nat.cast_one,add_sub_cancel_right] at h
      simp only [List.map_nil,List.sum_nil]
      have a1 : 2 / ((p:ℚ)-1) ≤ 2 / ((B:ℚ)-1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by gcongr)
      have a2 : 4 / (2*(p:ℚ)) ≤ 2 / ((p:ℚ)-1) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        linarith
      rw [show 4 / ((B:ℚ)-1) = 2 / ((B:ℚ)-1) + 2 / ((B:ℚ)-1) by ring]
      linarith only [a1,a2,cost,h]
    | cons r u =>
      have h := recu B B3 (fun q hq => bm q (mem_of_mem_erase hq))
      have hru : ∀ x ∈ r::u, Nat.Prime x := fun x hx =>
        s.roots _ (perm.mem_iff.mpr (List.mem_append_left _ hx))
      have rp := hru r (by simp)
      have rd : r ∣ d := by rw [← hu,List.prod_cons]; exact dvd_mul_right _ _
      have rle : r ≤ d := Nat.le_of_dvd (by
        by_contra! hd
        simp [Nat.eq_zero_of_le_zero hd] at fac) rd
      have j2 : 2 ≤ 2^j := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
      have rr : 2*r ≤ p+1 := by rw [fac]; exact Nat.mul_le_mul j2 rle
      have pay : 2 / ((p:ℚ)-1) ≤ w L r := by
        have rq : 1 < (r:ℚ) := by exact_mod_cast rp.one_lt
        have rr' : 2*(r:ℚ) ≤ p+1 := by exact_mod_cast rr
        have lq : 1 < (L:ℚ) := by exact_mod_cast (show 1 < L by omega)
        apply le_min
        · exact div_le_div_of_nonneg_left (by norm_num) (by linarith)
            (by gcongr; omega)
        · rw [div_le_div_iff₀ (by linarith) (by linarith)]
          linarith
      simp only [List.map_cons,List.sum_cons] at h ⊢
      linarith [wsum (rs := u) L3 (fun x hx => hru _ (by simp [hx]))]

lemma loss (S : Finset ℕ) :
    1 - (∏ p ∈ S, (p:ℚ)) / (∏ p ∈ S, ((p:ℚ)+1)) ≤
      ∑ p ∈ S, 1 / ((p:ℚ)+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp,prod_insert hp,sum_insert hp,mul_div_mul_comm]
    have le : (∏ q ∈ S, (q:ℚ)) / (∏ q ∈ S, ((q:ℚ)+1)) ≤ 1 := by
      apply div_le_one_of_le₀ _ (prod_nonneg fun _ _ => by positivity)
      exact prod_le_prod (fun _ _ => by positivity) (fun _ _ => by linarith)
    rw [show (p:ℚ)/(p+1) = 1-1/(p+1) by field_simp; ring]
    nlinarith [mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 1 / ((p:ℚ)+1))]

end Tail

section Horizon

variable {x a n l : ℕ} {rs : List ℕ} {S : Finset ℕ}

lemma horizon (s : State x a n l rs S) (good : n*(M+1) < rs.prod*M) :
    ∃ p ∈ S, p < cut n rs.prod rs.length := by
  by_contra! hn
  let L := max l (cut n rs.prod rs.length)
  have low (p : ℕ) (hp : p ∈ S) : L ≤ p := max_le (s.primes p hp).2 (hn p hp)
  have L3 : 3 ≤ L := le_trans s.low (le_max_left _ _)
  have high : State x a n L rs S :=
    ⟨s.big,L3,s.roots,fun p hp => ⟨(s.primes p hp).1,low p hp⟩,s.eqn⟩
  have tail := charge high L L L3 le_rfl L3 (fun p hp _ _ => low p hp)
  have hl : 1 < (L:ℚ) := by exact_mod_cast (show 1 < L by omega)
  have hr : 0 < (rs.prod:ℚ) := by exact_mod_cast s.positive
  have hm : 0 < (M:ℚ) := by exact_mod_cast (show 0 < M by decide)

  have big : (M:ℚ)*x ≤ ((M:ℚ)+1)*2^a := by exact_mod_cast s.big.2
  have denom : 0 < ∏ p ∈ S, ((p:ℚ)+1) := prod_pos fun _ _ => by positivity
  have eqn : (x:ℚ)*n * (∏ p ∈ S, ((p:ℚ)+1)) =
      2^a * rs.prod * ∏ p ∈ S, (p:ℚ) := by
    have e := congrArg (fun x : ℕ => (x : ℚ)) s.eqn
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_prod] using e
  have frac : (∏ p ∈ S, (p:ℚ)) / (∏ p ∈ S, ((p:ℚ)+1)) ≤
      (n:ℚ)*(M+1)/(rs.prod*M) := by
    calc
      _ = (x:ℚ)*n / (2^a * rs.prod) :=
        (div_eq_div_iff denom.ne' (by positivity)).mpr (by rw [mul_comm]; exact eqn.symm)
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ (n:ℚ)*rs.prod)]
  have bound : 1 - (n:ℚ)*(M+1)/(rs.prod*M) ≤
      (2*(rs.length:ℚ)+4) / ((L:ℚ)-1) := by
    calc
      _ ≤ _ := (sub_le_sub_left frac 1).trans ((loss S).trans tail)
      _ ≤ _ := (add_le_add (wcap L rs) le_rfl).trans_eq (by ring)
  have exactGap : rs.prod*M*(2*rs.length+4) < (L-1)*(rs.prod*M - n*(M+1)) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt good)).mp
    have := le_max_right l (cut n rs.prod rs.length)
    unfold cut at this
    change _ < max l (cut n rs.prod rs.length) - 1
    unfold cut
    omega
  have strict : (rs.prod:ℚ)*M*(2*rs.length+4) <
      ((L:ℚ)-1)*(rs.prod*M - (n:ℚ)*(M+1)) := by
    have h := Nat.cast_lt (α := ℚ) |>.mpr exactGap
    rw [Nat.cast_mul (L-1),Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_sub good.le] at h
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
    exact h
  have g := (le_div_iff₀ (by linarith : 0 < (L:ℚ)-1)).mp bound
  field_simp at g
  linarith only [strict,g]

end Horizon

section Soundness

lemma not_composite {p : ℕ} (pp : Nat.Prime p) : composite p = false := by
  by_contra! h
  have hh : composite p = true := by simpa using h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp hh
  obtain ⟨lo,hi,dv⟩ := of_decide_eq_true hd
  rcases pp.eq_one_or_self_of_dvd d dv with e | e <;> omega

variable {ban : List ℕ}

lemma row_sound {ok : ℕ → ℕ → Bool} {l h d p : ℕ}
    (pp : Nat.Prime p) (lp : l ≤ p) (ph : p < h) (pnot : p ∉ ban)
    {j : ℕ} (fac : p+1 = 2^j*d) {fuel i : ℕ} (ij : i ≤ j)
    (yes : row ban ok l h d fuel (2^i) = true) : ok p (2^j) = true := by
  induction fuel generalizing i with
  | zero =>
    have le := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < 2) ij)
    simp only [row,decide_eq_true_eq] at yes
    omega
  | succ f ih =>
    have le := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < 2) ij)
    simp only [row,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
    have y := yes.resolve_left (by omega)
    rcases ij.eq_or_lt with rfl | lt
    · have eq : 2^i*d-1 = p := by omega
      have here := y.1
      rw [eq,not_composite pp] at here
      exact here.resolve_left (by simp [not_lt.mpr lp, pnot])
    · exact ih (Nat.succ_le_of_lt lt) (by rw [pow_succ']; exact y.2)

lemma sound {fuel x a n l : ℕ} {rs : List ℕ} {S : Finset ℕ}
    (s : State x a n l rs S) (ok : search ban fuel n l rs = true)
    (hban : ∀ p ∈ S, p ∉ ban) : False := by
  induction fuel generalizing n l rs S with
  | zero => simp [search] at ok
  | succ fuel ih =>
    simp only [search, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] at ok
    obtain ⟨margin,chk⟩ := ok.resolve_left (not_lt.mpr s.less)
    obtain ⟨q,hq,hq'⟩ := horizon s margin
    have hs : S.Nonempty := ⟨q,hq⟩
    let p := S.min' hs
    have hp : p ∈ S := S.min'_mem hs
    have hmin : ∀ r ∈ S, p ≤ r := fun r hr => S.min'_le _ hr
    have ph := lt_of_le_of_lt (hmin q hq) hq'
    obtain ⟨pp,lp⟩ := s.primes p hp
    obtain ⟨j,d,u,t,hj,fac,mem,_,_,next⟩ := s.peel hp hmin ph
    have hd : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at fac
    have start : (l/d).log2 + 1 ≤ j := by
      by_cases hz : l/d = 0
      · simpa [hz] using (show 1 ≤ j from hj)
      by_contra! bad
      have hh := (Nat.le_log2 hz).mp (show j ≤ (l/d).log2 by omega)
      have := (Nat.le_div_iff_mul_le hd).mp hh
      omega
    have rows := chk.resolve_left (not_le.mpr (lp.trans_lt ph))
    exact ih next (row_sound pp lp ph (hban p hp) fac start (rows (d,t) mem))
      (fun r hr => hban r (mem_of_mem_erase hr))

end Soundness

def forbidden : List ℕ := [3,5,7,13,23,137,547]

def admissible (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ p ∉ forbidden

def cost (S : Finset ℕ) := ∑ p ∈ S, (p+1).factorization 2

lemma recover (S : Finset ℕ) :
    (∏ q ∈ S, (q+1)) = 2^cost S * shifts S := by
  unfold cost shifts shift
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q _
  rw [add_comm 1 q]
  exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm

lemma budget {S : Finset ℕ} {x a d : ℕ}
    (hs : admissible S) (hx : Near x a) (bal : x * shifts S = d * base S)
    (k : ℕ) (hk : M*d < (M-1)*2^(k+1)) : a ≤ cost S + k := by
  have pos : 0 < base S := prod_pos fun p hp => (hs p hp).1.pos
  have lo : x ≤ 2^cost S * d := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      x * base S ≤ x * ∏ q ∈ S, (q+1) :=
        Nat.mul_le_mul_left _ (prod_le_prod' (fun i _ => Nat.le_succ i))
      _ = _ := by rw [recover, mul_left_comm, bal, mul_assoc]
  by_contra! large
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show cost S + (k+1) ≤ a by omega)
  rw [pow_add] at le
  have lt := Nat.mul_lt_mul_of_pos_left hk (show 0 < 2^cost S by positivity)
  nlinarith only [lt, Nat.mul_le_mul_left (M-1) le, hx.1, Nat.mul_le_mul_left M lo]

lemma makeState {S : Finset ℕ} {x a d k : ℕ} {rs : List ℕ}
    (hs : admissible S) (hx : Near x a) (bal : x * shifts S = d * base S)
    (eq : cost S + k = a) (pr : ∀ r ∈ rs, Nat.Prime r) (den : rs.prod = d) :
    State x a (2^k) 3 rs S := by
  refine ⟨hx, le_rfl, pr, ?_, ?_⟩
  · intro p hp
    obtain ⟨pp,p2,_⟩ := hs p hp
    exact ⟨pp, by have := pp.two_le; omega⟩
  · rw [recover, den, ← eq, pow_add]
    unfold base at bal
    linear_combination 2^cost S * 2^k * bal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma five : search forbidden 15 4 3 [5] = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma thirtyNine : search forbidden 15 32 3 [3,13] = true := by decide +kernel

lemma smallPair {d e : ℕ} (de : d*e = 5265) (hd : 5 ∣ d) (he : 13 ∣ e) :
    (d = 5 ∧ e = 1053) ∨ (d = 15 ∧ e = 351) ∨ (d = 45 ∧ e = 117) ∨
    (d = 135 ∧ e = 39) ∨ (d = 405 ∧ e = 13) := by
  obtain ⟨i,rfl⟩ := hd
  obtain ⟨j,rfl⟩ := he
  have ij : i*j = 81 := by nlinarith only [de]
  have di : i ∣ 3^4 := ⟨j, by norm_num; omega⟩
  obtain ⟨t,ht,hit⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp di
  subst i
  interval_cases t <;> norm_num at ij ⊢ <;> omega

lemma impossible {b x y d e : ℕ} {T U : Finset ℕ}
    (ht : admissible T) (hu : admissible U)
    (hx : Near x b) (hy : Near y (2*b))
    (bt : x * shifts T = d * base T) (bu : y * shifts U = e * base U)
    (de : d*e = 5265) (hd : 5 ∣ d) (he : 13 ∣ e) (sum : cost T + cost U + 12 = 3*b) :
    False := by
  have f := budget ht hx bt
  have g := budget hu hy bu
  rcases smallPair de hd he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have := f 2 (by decide)
    have := g 10 (by decide)
    have st := makeState (rs := [5]) (k := 2) ht hx bt (by omega)
      (by simp; decide) rfl
    exact sound st five (fun p hp => (ht p hp).2.2)
  · have := f 3 (by decide)
    have := g 8 (by decide)
    omega
  · have := f 5 (by decide)
    have := g 6 (by decide)
    omega
  · have := f 7 (by decide)
    have := g 5 (by decide)
    have st := makeState (rs := [3,13]) (k := 5) hu hy bu (by omega)
      (by simp; decide) rfl
    exact sound st thirtyNine (fun p hp => (hu p hp).2.2)
  · have := f 8 (by decide)
    have := g 3 (by decide)
    omega

lemma allocate {S : Finset ℕ} {p x d : ℕ}
    (hs : admissible S) (pp : Nat.Prime p) (ban : p ∈ forbidden)
    (dvd : p ∣ x) (eq : x * shifts S = d * base S) : p ∣ d := by
  have h : p ∣ d * base S := eq ▸ dvd_mul_of_dvd_left dvd (shifts S)
  apply (pp.dvd_mul.mp h).resolve_right
  intro dv
  obtain ⟨q,hq,hpq⟩ := (pp.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp dv
  have pq := (Nat.prime_dvd_prime_iff_eq pp (hs q hq).1).mp hpq
  exact (hs q hq).2.2 (pq ▸ ban)

lemma modThirteen {b : ℕ} (hb : b % 12 = 2 ∨ b % 12 = 10) :
    ¬ 13 ∣ 2^b + 1 := by
  have c : 2^(12*(b/12)) ≡ 1 [MOD 13] := by
    rw [pow_mul]
    simpa using (show 2^12 ≡ 1 [MOD 13] by decide).pow (b/12)
  have d : 2^b + 1 ≡ 2^(b%12) + 1 [MOD 13] := by
    calc
      _ = 2^(b%12)*2^(12*(b/12)) + 1 := by rw [← pow_add, Nat.mod_add_div]
      _ ≡ 2^(b%12)*1 + 1 [MOD 13] := (c.mul_left _).add_right _
      _ = _ := by rw [mul_one]
  rw [Nat.dvd_iff_mod_eq_zero, show (2^b+1)%13 = (2^(b%12)+1)%13 from d]
  rcases hb with h|h <;> rw [h] <;> decide

theorem bound {a : ℕ} (ha : a % 12 = 6) (h65 : 65 ∣ 2^a+1) (hn : ¬ 9 ∣ a/2)
    {S : Finset ℕ} (hs : admissible S)
    (bal : (2^a+1)/65 * (∏ q ∈ S, ordCompl[2] (q+1)) = 81 * ∏ q ∈ S, q)
    (tot : cost S = a-12) : a < 30 := by
  by_contra! large
  let b := a/3
  have ab : a = 3*b := by unfold b; omega
  have hb : b % 12 = 2 ∨ b % 12 = 10 := by omega
  let t := 2^b
  have high : 1024 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) (show 10 ≤ b by omega)
  let x := t+1
  let y := t^2+1-t
  have sq : 2^(2*b) = t^2 := by rw [Nat.mul_comm 2 b, pow_mul]
  have yt : y + t = t^2 + 1 := Nat.sub_add_cancel (by nlinarith)
  have xy : x*y = 2^a+1 := by
    rw [ab, Nat.mul_comm 3 b, pow_mul]
    change (t+1)*y = t^3+1
    nlinarith only [yt, congrArg (fun k : ℕ => t * k) yt]
  have hx : Near x b := by
    change (1024-1)*t ≤ 1024*(t+1) ∧ 1024*(t+1) ≤ (1024+1)*t
    omega
  have hy : Near y (2*b) := by
    unfold Near M
    rw [sq]
    constructor <;> norm_num <;> nlinarith
  have h5 : 5 ∣ x := by
    have odd : Odd (b/2) := Nat.odd_iff.mpr (by omega)
    have dv := odd.nat_add_dvd_pow_add_pow (x := 2^2) (y := 1)
    rw [one_pow, ← pow_mul, show 2*(b/2) = b by omega] at dv
    exact dv
  have h13 : 13 ∣ y := by
    have hd : 13 ∣ x*y := xy.symm ▸ (dvd_trans (by decide : 13 ∣ 65) h65)
    exact ((by decide : Nat.Prime 13).dvd_mul.mp hd).resolve_left (modThirteen hb)
  have full : x*y*shifts S = 5265 * base S := by
    have h := congrArg (fun v : ℕ => 65*v) bal
    rw [← mul_assoc, Nat.mul_div_cancel' h65, ← mul_assoc] at h
    rw [xy]
    simpa only [base,shifts,shift,add_comm 1, show 65*81 = 5265 by decide] using h
  obtain ⟨T,U,d,e,dis,uni,de,bt,bu⟩ :=
    split_support S (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩) full
  have ht : admissible T := fun p hp => hs p (uni ▸ mem_union_left U hp)
  have hu : admissible U := fun p hp => hs p (uni ▸ mem_union_right T hp)
  have hsum : cost T + cost U = cost S := by
    unfold cost
    rw [← sum_union dis, uni]
  exact impossible ht hu hx hy bt bu de
    (allocate ht (by decide : Nat.Prime 5) (by decide) h5 bt)
    (allocate hu (by decide : Nat.Prime 13) (by decide) h13 bu) (by omega)

end CubeSplit

open CubeSplit in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1_H2_R1.H1
  apply (Set.finite_Iio (30 : ℕ)).subset
  rintro a ⟨_,ha,h65,_,hn,_,S,_,_,hs,bal,_,_,tot,_⟩
  refine bound ha h65 hn (S := S) ?_ bal tot
  intro p hp
  obtain ⟨pp,p2,p3,p5,p7,p13,banned⟩ := hs p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at banned
  exact ⟨pp,p2,by simp [forbidden,p3,p5,p7,p13] <;> tauto⟩
