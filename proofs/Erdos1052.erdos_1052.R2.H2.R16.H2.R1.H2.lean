import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1
import Mathlib

-- Credit: @longvvy

/-!
# The two Aurifeuillean factors at odd core 3⁷

For a = 2b, b = 2m+1, split 2^a+1 into 2^b+1 ± 2^(m+1).
Route the simple primes to these two factors. The available powers of
two force one denominator to be 3, 5, 9 or 1. A reciprocal tail bound
and a finite search exclude the first three. At denominator 1, the
minus factor and its successive half-shifts must be prime. Ten such
primes force 10 ∣ m by reduction modulo 11, but then the first
half-shift has a proper cyclotomic factor.

This works for every a congruent to 2 modulo 4, including multiples of 3.
For a < 70, a divisor of the seed forces a forbidden prime in at most
three successor steps. Thus the set in the statement is empty.

The large-exponent argument is adapted from @longvvy's PR #267721.
The routing and reciprocal estimates there come from @longvvy's
sibling proof in PR #267556, based on Erdos1052.Core625.split_support
in reduction R2.H2.R7 and the search in PR #266957.
-/

namespace Aurifeuille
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


def M : ℕ := 65536

def Near (x a : ℕ) : Prop :=
  (M-1)*2^a ≤ M*x ∧ M*x ≤ (M+1)*2^a

def uniqueThree (r : ℕ) (xs : List (ℕ × List ℕ)) :=
  if r = 3 then xs.eraseDups else xs

lemma mem_uniqueThree {r : ℕ} {xs : List (ℕ × List ℕ)} {x : ℕ × List ℕ}
    (h : x ∈ xs) : x ∈ uniqueThree r xs := by
  unfold uniqueThree
  split <;> simpa using h

def splits (h : ℕ) : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | r :: rs =>
    let xs := splits h rs
    uniqueThree r <| xs.map (fun x => (x.1, r :: x.2)) ++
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
      apply mem_uniqueThree
      exact List.mem_append_right _ (List.mem_map.mpr
        ⟨(e,t), List.mem_filter.mpr ⟨hmem,decide_eq_true hb⟩,rfl⟩)
    · have de := (hr.coprime_iff_not_dvd.mpr rd).symm.dvd_of_dvd_mul_left hd
      obtain ⟨u,t,hmem,perm,hu⟩ := ih ht de hb
      refine ⟨u,r :: t,?_,(perm.cons r).trans ?_,hu⟩
      · rw [splits]
        apply mem_uniqueThree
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

def forbidden : List ℕ := [3,5,19,23,79,137,547]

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
    State x a (2^k) 7 rs S := by
  refine ⟨hx, by decide, pr, ?_, ?_⟩
  · intro p hp
    obtain ⟨pp,p2,_⟩ := hs p hp
    refine ⟨pp, ?_⟩
    have ex := (hs p hp).2.2
    by_contra! lt
    interval_cases p <;> revert pp p2 ex <;> decide
  · rw [recover, den, ← eq, pow_add]
    unfold base at bal
    linear_combination 2^cost S * 2^k * bal


set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma three : search forbidden 15 2 7 [3] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
lemma five : search forbidden 15 4 7 [5] = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
lemma nine : search forbidden 24 8 7 [3,3] = true := by decide +kernel

/- At denominator one, every prime of the support is at least 2^(m+1)-1.
Indeed the smallest one has a power-of-two successor, and the ratio
of the products is strictly greater than 1-2^(-m). -/

def term (m i : ℕ) : ℕ := 2^i * (2^m - 1) + 1

lemma term_eq (m i : ℕ) : term m i + 2^i = 2^(m+i) + 1 := by
  have e := Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^m by exact Nat.succ_le_of_lt (by positivity))
  unfold term
  rw [pow_add]
  linear_combination 2^i * e

lemma near_term {m : ℕ} (hm : 17 ≤ m) (i : ℕ) : Near (term m i) (m+i) := by
  have h : 65536 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 16 ≤ m)
  have e := term_eq m i
  have hi : 0 < (2:ℕ)^i := by positivity
  unfold Near M
  rw [pow_add] at e ⊢
  constructor <;> norm_num <;> nlinarith [Nat.mul_le_mul_right (2^i) h]

abbrev UnitState (m i : ℕ) (S : Finset ℕ) := State (term m i) (m+i) 1 7 [] S

lemma regular_eq {x k : ℕ} {S : Finset ℕ} (s : State x k 1 7 [] S) :
    x * (∏ p ∈ S, (p+1)) = 2^k * base S := by
  simpa only [List.prod_nil, mul_one, base] using s.eqn

lemma large_term {m i : ℕ} (hm : 17 ≤ m) : 11 < term m i := by
  have h : 16 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ m)
  have := Nat.le_mul_of_pos_left (2^m - 1) (by positivity : 0 < (2:ℕ)^i)
  unfold term
  omega

lemma forced {m i : ℕ} {S : Finset ℕ} (hm : 17 ≤ m) (hi : 1 ≤ i)
    (ile : i ≤ m+1) (s : UnitState m i S) :
    (term m i).Prime ∧ term m i ∈ S := by
  let x := term m i
  have xl : 11 < x := large_term hm
  have xe : x + 2^i = 2^(m+i) + 1 := term_eq m i
  have odd : Odd x := by
    have hd := pow_dvd_pow (2:ℕ) hi
    rw [pow_one] at hd
    obtain ⟨t,ht⟩ := hd
    exact ⟨t*(2^m-1), by unfold x term; rw [ht]; ring⟩
  have eqn : x * (∏ q ∈ S, (q+1)) = 2^(m+i) * base S := regular_eq s
  have dx : x ∣ base S :=
    ((Nat.coprime_two_right.mpr odd).pow_right (m+i)).dvd_of_dvd_mul_left
      ⟨_, eqn.symm⟩
  have prime_mem (r : ℕ) (hr : Nat.Prime r) (dr : r ∣ x) : r ∈ S := by
    obtain ⟨q,hq,h⟩ := (hr.prime.dvd_finsetProd_iff (fun y : ℕ => y)).mp (dr.trans dx)
    rwa [(Nat.prime_dvd_prime_iff_eq hr (s.primes q hq).1).mp h]
  have mem := prime_mem x.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  have ne : S.Nonempty := ⟨_,mem⟩
  let p := S.min' ne
  have hp : p ∈ S := S.min'_mem ne
  have small : ∀ q ∈ S, p ≤ q := fun q hq => S.min'_le q hq
  obtain ⟨j,d,u,t,_,fac,_,perm,du,_⟩ := s.peel hp small (Nat.lt_succ_self _)
  have ed : d = 1 := by
    have h := perm.prod_eq
    rw [List.prod_nil, List.prod_append, du] at h
    exact Nat.eq_one_of_dvd_one ⟨_,h⟩
  rw [ed, mul_one] at fac
  have low : x*(p+1) ≤ 2^(m+i)*p := by
    have pos : 0 < ∏ q ∈ S.erase p, q :=
      prod_pos fun q hq => (s.primes q (mem_of_mem_erase hq)).1.pos
    unfold base at eqn
    rw [← mul_prod_erase S (fun q => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp,
      ← mul_assoc, ← mul_assoc] at eqn
    apply Nat.le_of_mul_le_mul_right _ pos
    exact (Nat.mul_le_mul_left _ (prod_le_prod' (fun q _ => Nat.le_succ q))).trans_eq eqn
  have high : m < j := by
    by_contra! hj
    have h : p+1 ≤ 2^m := fac ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hj
    rw [pow_add] at xe low
    nlinarith only [low, congrArg (fun z : ℕ => z*(p+1)) xe, Nat.mul_le_mul_right (2^i) h]
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ j from high)
  rw [pow_succ, ← fac] at lb
  have up := Nat.pow_le_pow_right (by decide : 0 < 2) ile
  rw [pow_succ] at up
  have hmin := small _ mem
  have big : 4 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ m)
  have xp : x.Prime := by
    by_contra np
    have sq := Nat.minFac_sq_le_self (by omega : 0 < x) np
    rw [pow_add] at xe
    have bound : 2^m*2^i ≤ 2^m*(2^m*2) := Nat.mul_le_mul_left _ up
    have large : 2^m*2 ≤ x.minFac+1 := by omega
    nlinarith only [sq, xe, bound, big, Nat.mul_le_mul large large,
      Nat.mul_le_mul_right (2^m) big, show 0 < (2:ℕ)^i by positivity,
      Nat.mul_le_mul_right x.minFac (show 7 ≤ x.minFac from (s.primes _ mem).2)]
  exact ⟨xp, prime_mem x xp dvd_rfl⟩

lemma descend {m i : ℕ} {S : Finset ℕ} (hm : 17 ≤ m)
    (s : UnitState m (i+1) S) (h : term m (i+1) ∈ S) :
    UnitState m i (S.erase (term m (i+1))) := by
  let x := term m (i+1)
  have xx : x+1 = 2*term m i := by unfold x term; rw [pow_succ]; ring
  refine ⟨near_term hm i, by decide, by simp, fun p hp => s.primes p (mem_of_mem_erase hp), ?_⟩
  have eqn := regular_eq s
  unfold base at eqn
  rw [← mul_prod_erase S (fun q => q+1) h, ← mul_prod_erase S (fun q : ℕ => q) h,
    xx, ← add_assoc, pow_succ] at eqn
  simp only [List.prod_nil, mul_one]
  apply Nat.eq_of_mul_eq_mul_left (by have := large_term (i:=i+1) hm; omega : 0 < 2*term m (i+1))
  linear_combination eqn

lemma ten_dvd {m : ℕ} (hm : 17 ≤ m)
    (pr : ∀ t : ℕ, t < 10 → (term m (m+1-t)).Prime) : 10 ∣ m := by
  have table : ∀ r : Fin 10, r.val ≠ 0 → ∃ t : Fin 10,
      11 ∣ 2 * 2^r.val * (2^r.val + 10) + 2^t.val := by decide
  by_contra bad
  obtain ⟨t,ht⟩ := table ⟨m%10, by omega⟩ (by simpa using mt Nat.dvd_of_mod_eq_zero bad)
  have hpow : 2^m ≡ 2^(m%10) [MOD 11] := by
    have h := ((by decide : 2^10 ≡ 1 [MOD 11]).pow (m/10)).mul_right (2^(m%10))
    rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at h
    exact h
  have hsub : 2^m - 1 ≡ 2^(m%10) + 10 [MOD 11] := by
    have pos : 0 < (2:ℕ)^m := by positivity
    unfold Nat.ModEq at *
    omega
  have hmod := ((hpow.mul_left 2).mul hsub).add_right (2^t.val)
  have hd : 11 ∣ 2 * 2^m * (2^m - 1) + 2^t.val := (hmod.dvd_iff dvd_rfl).mpr ht
  have eq : 2^t.val * term m (m+1-t.val) = 2 * 2^m * (2^m - 1) + 2^t.val := by
    unfold term
    rw [mul_add, ← mul_assoc, ← pow_add, show t.val + (m+1-t.val) = m+1 by omega,
      pow_succ', mul_one]
  rw [← eq] at hd
  have eleven : Nat.Prime 11 := by decide
  have hv := (eleven.dvd_mul.mp hd).resolve_left (fun h =>
    (by decide : ¬ 11 ∣ 2) (eleven.dvd_of_dvd_pow h))
  exact (large_term (i:=m+1-t.val) hm).ne
    ((Nat.prime_dvd_prime_iff_eq eleven (pr t.val t.isLt)).mp hv)

lemma composite_term {m : ℕ} (hm : 17 ≤ m) (hd : 10 ∣ m) :
    ¬ (term m m).Prime := by
  let z := 2^(m/5)
  have hz : 2 ≤ z := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m/5)
  have zm : z^5 = 2^m := by unfold z; rw [← pow_mul, show m/5*5=m by omega]
  let d := z^2 + 1 - z
  have de : d + z = z^2 + 1 := Nat.sub_add_cancel (by nlinarith)
  have d1 : 1 < d := by nlinarith
  have e : term m m + z^5 = (z^5)^2 + 1 := by
    rw [zm, term_eq, pow_add, sq]
  have lt : d < term m m := by
    have h : z^2 < z^5 := pow_lt_pow_right₀ (by omega) (by decide)
    nlinarith
  have dvd : (d : ℤ) ∣ (term m m : ℤ) := by
    have de' : (d:ℤ) + z = (z:ℤ)^2 + 1 := by exact_mod_cast de
    have e' : (term m m:ℤ) + (z:ℤ)^5 = ((z:ℤ)^5)^2 + 1 := by exact_mod_cast e
    let w : ℤ := (z:ℤ)^8 + (z:ℤ)^7 - (z:ℤ)^5 - (z:ℤ)^4 - (z:ℤ)^3 + z + 1
    refine ⟨w, ?_⟩
    rw [show (d:ℤ) = (z:ℤ)^2 + 1 - z by linarith]
    unfold w
    linear_combination e'
  have h : d ∣ term m m := by exact_mod_cast dvd
  intro prime
  rcases prime.eq_one_or_self_of_dvd d h with h | h <;> omega

lemma unit_impossible {m : ℕ} {S : Finset ℕ} (hm : 17 ≤ m)
    (s : UnitState m (m+1) S) : False := by
  have all (t : ℕ) (ht : t < 10) : ∃ T, UnitState m (m+1-t) T := by
    induction t with
    | zero => exact ⟨S,s⟩
    | succ t ih =>
      obtain ⟨T,hT⟩ := ih (by omega)
      rw [show m+1-t = (m+1-(t+1))+1 by omega] at hT
      exact ⟨_, descend hm hT (forced hm (by omega) (by omega) hT).2⟩
  have pr (t : ℕ) (ht : t < 10) : (term m (m+1-t)).Prime := by
    obtain ⟨T,hT⟩ := all t ht
    exact (forced hm (by omega) (by omega) hT).1
  exact composite_term hm (ten_dvd hm pr) (by simpa using pr 1 (by decide))

lemma smallPair {d e : ℕ} (de : d*e = 405) (hd : 5 ∣ d) :
    (d = 5 ∧ e = 81) ∨ (d = 15 ∧ e = 27) ∨ (d = 45 ∧ e = 9) ∨
    (d = 135 ∧ e = 3) ∨ (d = 405 ∧ e = 1) := by
  obtain ⟨i,rfl⟩ := hd
  have ie : i*e = 81 := by nlinarith only [de]
  have di : i ∣ 3^4 := ⟨e, by norm_num; omega⟩
  obtain ⟨t,ht,hit⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp di
  subst i
  interval_cases t <;> norm_num at ie ⊢ <;> omega

lemma impossible {b x y d e : ℕ} {T U : Finset ℕ}
    (ht : admissible T) (hu : admissible U)
    (hx : Near x b) (hy : Near y b)
    (bt : x * shifts T = d * base T) (bu : y * shifts U = e * base U)
    (de : d*e = 405) (hd : 5 ∣ d) (sum : cost T + cost U + 8 = 2*b)
    (unit : State y b 1 7 [] U → False) : False := by
  have f := budget ht hx bt
  have g := budget hu hy bu
  rcases smallPair de hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have := f 2 (by decide)
    have := g 6 (by decide)
    have st := makeState (rs := [5]) (k := 2) ht hx bt (by omega)
      (by simp; decide) rfl
    exact sound st five (fun p hp => (ht p hp).2.2)
  · have := f 3 (by decide)
    have := g 4 (by decide)
    omega
  · have := f 5 (by decide)
    have := g 3 (by decide)
    have st := makeState (rs := [3,3]) (k := 3) hu hy bu (by omega)
      (by simp; decide) rfl
    exact sound st nine (fun p hp => (hu p hp).2.2)
  · have := f 7 (by decide)
    have := g 1 (by decide)
    have st := makeState (rs := [3]) (k := 1) hu hy bu (by omega)
      (by simp; decide) rfl
    exact sound st three (fun p hp => (hu p hp).2.2)
  · have := f 8 (by decide)
    have := g 0 (by decide)
    exact unit (makeState (rs := []) (k := 0) hu hy bu (by omega) (by simp) rfl)

theorem bound {a : ℕ} (ha : a % 4 = 2) (h5 : 5 ∣ 2^a+1)
    {S : Finset ℕ} (hs : admissible S)
    (bal : (2^a+1)/5 * (∏ q ∈ S, ordCompl[2] (q+1)) = 81 * ∏ q ∈ S, q)
    (tot : cost S = a-8) : a < 70 := by
  by_contra! large
  let m := a / 4
  let b := m+(m+1)
  have hm : 17 ≤ m := by unfold m; omega
  have ab : a = 2*b := by unfold b m; omega
  let x := term m (m+1)
  let y := 2^b+1+2^(m+1)
  have xe : x + 2^(m+1) = 2^b + 1 := term_eq m (m+1)
  have sq : (2^(m+1))^2 = 2*2^b := by
    rw [← pow_mul, show (m+1)*2 = b+1 by unfold b; omega, pow_succ']
  have xy : x*y = 2^a+1 := by
    rw [ab, Nat.mul_comm 2 b, pow_mul]
    unfold y
    nlinarith only [congrArg (fun z : ℕ => z * (2^b+1+2^(m+1))) xe, sq]
  have hx : Near x b := near_term hm (m+1)
  have hy : Near y b := by
    have q : 131072 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have up : 131072 * 2^(m+1) ≤ 2^b := by
      unfold b
      rw [pow_add (2:ℕ) m (m+1)]
      exact Nat.mul_le_mul_right _ q
    have lo : 0 < (2:ℕ)^(m+1) := by positivity
    unfold Near M y
    omega
  have full : x*y*shifts S = 405 * base S := by
    have h := congrArg (fun v : ℕ => 5*v) bal
    rw [← mul_assoc, Nat.mul_div_cancel' h5, ← mul_assoc] at h
    rw [xy]
    simpa only [base,shifts,shift,add_comm 1, show 5*81 = 405 by decide] using h
  obtain ⟨T,U,d,e,dis,uni,de,bt,bu⟩ :=
    split_support S (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩) full
  have ht : admissible T := fun p hp => hs p (uni ▸ mem_union_left U hp)
  have hu : admissible U := fun p hp => hs p (uni ▸ mem_union_right T hp)
  have hsum : cost T + cost U = cost S := by
    unfold cost
    rw [← sum_union dis, uni]
  have d5 : 5 ∣ d*e := by rw [de]; decide
  rcases (by decide : Nat.Prime 5).dvd_mul.mp d5 with hd | he
  · apply impossible ht hu hx hy bt bu de hd (by omega)
    intro h
    have eq := regular_eq h
    have pos : 0 < base U := prod_pos fun p hp => (hu p hp).1.pos
    have le : y ≤ 2^b := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [← eq]
      exact Nat.mul_le_mul_left _ (prod_le_prod' (fun i _ => Nat.le_succ i))
    exact Nat.not_succ_le_self (2^b) ((Nat.le_add_right (2^b+1) _).trans le)
  · exact impossible hu ht hy hx bu bt ((Nat.mul_comm e d).trans de) he
      (by omega) (fun h => unit_impossible hm h)

set_option maxHeartbeats 4000000 in
/-- Trial division up to the square root, in blocks to keep the recursion shallow. -/
lemma prime58 : Nat.Prime 107367629 := by
  have test : ∀ i j : Fin 104, ¬ (104 * i.val + j.val + 2) ∣ 107367629 := by
    decide +kernel
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by decide, ?_⟩
  intro d hd hle
  have h : Nat.sqrt 107367629 < 10816 := Nat.sqrt_lt.mpr (by decide)
  have t := test ⟨(d-2)/104, by omega⟩ ⟨(d-2)%104, by omega⟩
  dsimp at t
  rwa [show 104 * ((d-2)/104) + (d-2)%104 + 2 = d by omega] at t

/-- In the stripped balance, every odd prime other than 3 on the left
must be in the support. This applies both to the seed and to successors. -/
lemma no_support {a : ℕ} (lo : 10 ≤ a) (ha : a % 4 = 2) (h5 : 5 ∣ 2^a+1)
    {S : Finset ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧
      p ∉ ({23,137,547} : Finset ℕ))
    (bal : (2^a+1)/5 * (∏ q ∈ S, ordCompl[2] (q+1)) = 81 * ∏ q ∈ S, q)
    (tot : cost S = a-8) : False := by
  let z := (2^a+1)/5
  have eq : z * shifts S = 81 * base S := by
    simpa only [z,shifts,shift,base,add_comm 1] using bal
  have mem (r : ℕ) (hr : r.Prime) (h3 : ¬ r ∣ 81)
      (dv : r ∣ z * shifts S) : r ∈ S := by
    rw [eq] at dv
    obtain ⟨q,hq,h⟩ := (hr.prime.dvd_finsetProd_iff (fun i : ℕ => i)).mp
      ((hr.dvd_mul.mp dv).resolve_left h3)
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hs q hq).1).mp h]
  have child {p : ℕ} (hp : p ∈ S) (r : ℕ) (hr : r.Prime)
      (h2 : ¬ r ∣ 2) (h3 : ¬ r ∣ 81) (dv : r ∣ p+1) : r ∈ S := by
    have h := dv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hp)
    rw [recover] at h
    exact mem r hr h3 (dvd_mul_of_dvd_right
      ((hr.dvd_mul.mp h).resolve_left fun t => h2 (hr.dvd_of_dvd_pow t)) _)
  have no5 (h : 5 ∈ S) := (hs 5 h).2.2.2.1 rfl
  have bad {p : ℕ} (hp : p ∈ S) (dv : 5 ∣ p+1) : False :=
    no5 (child hp 5 (by norm_num) (by decide) (by decide) dv)
  have adm : admissible S := by
    intro p hp
    obtain ⟨pp,p2,p3,p5,banned⟩ := hs p hp
    have p19 : p ≠ 19 := by rintro rfl; exact bad hp (by decide)
    have p79 : p ≠ 79 := by rintro rfl; exact bad hp (by decide)
    simp only [mem_insert, mem_singleton] at banned
    exact ⟨pp,p2,by simp [forbidden,p3,p5,p19,p79]; tauto⟩
  have hi := bound ha h5 adm bal tot
  have cases : 5 ∣ z ∨ 29 ∣ z ∨ 109 ∣ z ∨ 397 ∣ z ∨ 157 ∣ z ∨ 137 ∣ z ∨
      229 ∣ z ∨ 277 ∣ z ∨ 107367629 ∣ z ∨ 5581 ∣ z := by
    have ha' : a = 10 ∨ a = 14 ∨ a = 18 ∨ a = 22 ∨ a = 26 ∨ a = 30 ∨ a = 34 ∨
        a = 38 ∨ a = 42 ∨ a = 46 ∨ a = 50 ∨ a = 54 ∨ a = 58 ∨ a = 62 ∨ a = 66 := by omega
    unfold z
    rcases ha' with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide
  have seed (p : ℕ) (pp : p.Prime) (h3 : ¬ p ∣ 81) (h : p ∣ z) : p ∈ S :=
    mem p pp h3 (dvd_mul_of_dvd_left h _)
  rcases cases with h|h|h|h|h|h|h|h|h|h
  · exact no5 (seed 5 (by norm_num) (by decide) h)
  · exact bad (seed 29 (by norm_num) (by decide) h) (by decide)
  · exact bad (seed 109 (by norm_num) (by decide) h) (by decide)
  · have hp := seed 397 (by norm_num) (by decide) h
    exact bad (child hp 199 (by norm_num) (by decide) (by decide) (by decide)) (by decide)
  · have hp := seed 157 (by norm_num) (by decide) h
    exact bad (child hp 79 (by norm_num) (by decide) (by decide) (by decide)) (by decide)
  · exact (hs 137 (seed 137 (by norm_num) (by decide) h)).2.2.2.2 (by simp)
  · exact bad (seed 229 (by norm_num) (by decide) h) (by decide)
  · have hp := seed 277 (by norm_num) (by decide) h
    exact bad (child hp 139 (by norm_num) (by decide) (by decide) (by decide)) (by decide)
  · exact bad (seed 107367629 prime58 (by decide) h) (by decide)
  · have hp := seed 5581 (by norm_num) (by decide) h
    have hq := child hp 2791 (by norm_num) (by decide) (by decide) (by decide)
    exact bad (child hq 349 (by norm_num) (by decide) (by decide) (by decide)) (by decide)

end Aurifeuille

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H2_R1.H2
  apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
  rintro a ⟨lo,ha,h5,_,S,_,_,hs,bal,_,_,tot,_⟩
  exact (Aurifeuille.no_support lo ha h5 hs bal tot).elim
