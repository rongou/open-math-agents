import OMAReductions.R_oeis_a241206_R1
import Mathlib

/-!
# Explicit prime tests for the greatest almost-repdigit
Credit: @ordinarybob. The leading-nine classification and zero exclusion below
are from @ijohanne's merged oeis-a241206.R2, which credits @perturbedmuffin
for the digit-sum observation. The new parts are the explicit prime tests,
their arithmetic digit representation, comparison threshold, and existence
of a greatest candidate. The hypotheses retain an open prime-existence question.
-/

namespace OMA.R_oeis_a241206_R1_H1_R1
open OMA.S_oeis_a241206


lemma rep_nines (k : ℕ) : Nat.ofDigits 10 (List.replicate k 9) + 1 = 10^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ]
    omega

lemma digits_value (j s d : ℕ) (hd : d ≤ 8) :
    Nat.digits 10 ((10^(j+1+s)-(1+d*10^j))) =
      List.replicate j 9 ++ (9-d) :: List.replicate s 9 := by
  let ds := List.replicate j 9 ++ (9-d) :: List.replicate s 9
  have digits : Nat.digits 10 (Nat.ofDigits 10 ds) = ds := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro x hx
      simp [ds,List.mem_replicate] at hx
      rcases hx with h | h | h <;> omega
    · have nz : ∀ x ∈ ds, x ≠ 0 := by
        intro x hx
        simp [ds,List.mem_replicate] at hx
        rcases hx with h | h | h <;> omega
      intro h
      exact nz _ (List.getLast_mem h)
  have total : Nat.ofDigits 10 ds + (1+d*10^j) = 10^(j+1+s) := by
    simp only [ds,Nat.ofDigits_append,Nat.ofDigits_cons,List.length_replicate,pow_add,pow_one]
    have H := rep_nines j
    have S := congrArg (fun v : ℕ => 10^j*10*v) (rep_nines s)
    have D := congrArg (fun v : ℕ => 10^j*v) (show 9-d+d=9 by omega)
    nlinarith only [H,S,D]
  rw [show 10^(j+1+s)-(1+d*10^j) = Nat.ofDigits 10 ds by omega]
  exact digits

lemma value_properties {k j d : ℕ} (hj : j < k) (hd : d ≤ 8) :
    (Nat.digits 10 ((10^(k+1)-(1+d*10^j)))).length = k+1 ∧
    k ≤ (Nat.digits 10 ((10^(k+1)-(1+d*10^j)))).count 9 ∧
    9*10^k ≤ (10^(k+1)-(1+d*10^j)) := by
  let s := k-j
  have E : k+1=j+1+s := by dsimp [s]; omega
  have digits := digits_value j s d hd
  rw [← E] at digits
  refine ⟨?_,?_,?_⟩
  · simp [digits]; omega
  · simp only [digits,List.count_append,List.count_cons,List.count_replicate_self]
    split <;> simp_all <;> omega
  · have L := Nat.pow_le_pow_right (n:=10) (by decide) (show j+1 ≤ k by omega)
    rw [pow_succ] at L
    have P := pow_pos (by decide : 0 < (10:ℕ)) j
    have D := Nat.mul_le_mul_right (10^j) hd
    rw [pow_succ]
    omega

lemma below_leading_nine {p k : ℕ}
    (hlen : (Nat.digits 10 p).length = k+1)
    (hne : (Nat.digits 10 p).getLast? ≠ some 9) : p < 9*10^k := by
  let ds := Nat.digits 10 p
  have de : ds ≠ [] := by intro h; change ds.length = k+1 at hlen; simp [h] at hlen
  let a := ds.getLast de
  have endD : ds.getLast? = some a := List.getLast?_eq_some_getLast de
  obtain ⟨u,eu⟩ := List.getLast?_eq_some_iff.mp endD
  have lenU : u.length = k := by change ds.length = k+1 at hlen; simp_all
  have ma : a ∈ Nat.digits 10 p := List.getLast_mem de
  have lt10 := Nat.digits_lt_base (by decide : 1 < 10) ma
  have ane : a ≠ 9 := by intro e; apply hne; change ds.getLast? = some 9; simpa [e] using endD
  have lt9 : a ≤ 8 := by omega
  have low := Nat.ofDigits_lt_base_pow_length (b:=10) (l:=u) (by decide) (by
    intro x hx; apply Nat.digits_lt_base (m:=p) (by decide : 1 < 10); change x ∈ ds; simp [eu,hx])
  have rep := Nat.ofDigits_digits 10 p
  change Nat.ofDigits 10 ds = p at rep
  rw [eu,Nat.ofDigits_append,lenU] at rep
  simp [Nat.ofDigits] at rep
  rw [lenU] at low
  have bound := Nat.mul_le_mul_left (10^k) lt9
  omega
private lemma no_zero {p : ℕ} (hp : p.Prime)
    (hn : (Nat.digits 10 p).length - 1 ≤ (Nat.digits 10 p).count 9) :
    0 ∉ Nat.digits 10 p := by
  intro hz
  let ds := Nat.digits 10 p
  have heq : (ds.erase 0).count 9 = (ds.erase 0).length := by
    have ha := List.count_le_length (a := 9) (l := ds.erase 0)
    rw [List.count_erase_of_ne (by decide : (9 : ℕ) ≠ 0), List.length_erase_of_mem hz] at ha ⊢
    exact le_antisymm ha hn
  have hd : 9 ∣ (ds.erase 0).sum :=
    List.dvd_sum (fun x hx => (List.count_eq_length.mp heq x hx) ▸ dvd_refl _)
  have hsum := List.sum_erase hz
  have hp9 : 9 ∣ p := (Nat.nine_dvd_iff p).mpr (by simpa [ds, ← hsum] using hd)
  rcases hp.eq_one_or_self_of_dvd 9 hp9 with h | h
  · omega
  · exact (by decide : ¬ Nat.Prime 9) (h ▸ hp)

private lemma leading_nine {n p : ℕ} (hc : IsCandidate n p)
    (low : (Nat.digits 10 p).count 9 < n-1)
    (lead : (Nat.digits 10 p).getLast? = some 9) :
    ∃ k d : ℕ, n = k + 1 ∧ 2 ≤ k ∧ ¬ 3 ∣ k ∧ (d = 1 ∨ d = 7) ∧
      Nat.digits 10 p = List.replicate k d ++ [9] := by
  obtain ⟨hp, hlen, d, hcount⟩ := hc
  obtain ⟨xs, hxs⟩ := List.getLast?_eq_some_iff.mp lead
  have hlen' : xs.length + 1 = n := by simpa [hxs] using hlen
  have h9 : d ≠ 9 := by intro h; subst d; omega
  have hc9 : 1 ≤ (Nat.digits 10 p).count 9 := by simp [hxs]
  have hk : 2 ≤ xs.length := by omega
  have hdcount : xs.count d = xs.length := by
    rw [hxs] at hcount
    have hle := List.count_le_length (a := d) (l := xs)
    simp [List.count_append, Ne.symm h9] at hcount
    omega
  have hrep := List.eq_replicate_of_mem (fun x hx => (List.count_eq_length.mp hdcount x hx).symm)
  have digits : Nat.digits 10 p = List.replicate xs.length d ++ [9] := hxs.trans (congrArg (· ++ [9]) hrep)
  have dmem : d ∈ Nat.digits 10 p := by simp [digits, show xs.length ≠ 0 by omega]
  have dlt := Nat.digits_lt_base (by decide : 1 < 10) dmem
  have large : 9 < p := by
    by_contra! h
    have hs : (Nat.digits 10 p).length ≤ 1 := by interval_cases p <;> decide
    omega
  have ndvd (t : ℕ) (ht : 1 < t) (ht' : t ≤ 9) : ¬ t ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd t hd with h | h <;> omega
  have units : p % 10 = d := by
    rw [← Nat.head!_digits (by decide : (10 : ℕ) ≠ 1), digits]
    cases he : xs.length with
    | zero => omega
    | succ k => simp [List.replicate_succ]
  have oddp := ndvd 2 (by decide) (by decide)
  have five := ndvd 5 (by decide) (by decide)
  have three := ndvd 3 (by decide) (by decide)
  have hsum : (Nat.digits 10 p).sum = xs.length * d + 9 := by
    simp [digits, List.sum_replicate]
  have hsum3 : ¬ 3 ∣ xs.length * d + 9 := by
    rw [← hsum, ← Nat.three_dvd_iff]
    exact three
  have dn3 : d ≠ 3 := by
    intro hd
    exact hsum3 ⟨xs.length + 3, by rw [hd]; ring⟩
  have choice : d = 1 ∨ d = 7 := by omega
  have k3 : ¬ 3 ∣ xs.length := by
    rintro ⟨z, hz⟩
    exact hsum3 ⟨z*d+3, by rw [hz]; ring⟩
  exact ⟨xs.length, d, hlen'.symm, hk, k3, choice, digits⟩

private lemma candidate_value {k j d : ℕ} (hj : j < k) (hd : d ≤ 8)
    (P : ((10^(k+1)-(1+d*10^j))).Prime) : IsCandidate (k+1) ((10^(k+1)-(1+d*10^j))) := by
  obtain ⟨len,num,_⟩ := value_properties hj hd
  exact ⟨P,len,9,by simpa using num⟩

private lemma greatest_candidate {n q : ℕ} (hq : IsCandidate n q) :
    ∃ p : ℕ, IsGreatest {p : ℕ | IsCandidate n p} p := by
  classical
  let S := (Finset.range (10^n)).filter (IsCandidate n)
  have mem {x : ℕ} : x ∈ S ↔ IsCandidate n x := by
    simp only [S,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun H => ⟨H.2.1 ▸ Nat.lt_base_pow_length_digits (by decide : 1 < 10),H⟩⟩
  have non : S.Nonempty := ⟨q,mem.mpr hq⟩
  exact ⟨S.max' non,mem.mp (S.max'_mem non), fun _ hx => S.le_max' _ (mem.mpr hx)⟩

private lemma small_one : ∃ p : ℕ, IsGreatest {q : ℕ | IsCandidate 1 q} p ∧
    1-1 ≤ (Nat.digits 10 p).count 9 ∧ 0 ∉ Nat.digits 10 p := by
  refine ⟨7,⟨⟨by decide,by decide,9,by decide⟩,?_⟩,by decide,by decide⟩
  intro q hq
  change IsCandidate 1 q at hq
  have H := Nat.lt_base_pow_length_digits (m:=q) (by decide : 1 < 10)
  rw [hq.2.1] at H
  norm_num at H
  by_contra! h
  have eq : q=8 ∨ q=9 := by omega
  rcases eq with rfl | rfl
  · exact (by decide : ¬ Nat.Prime 8) hq.1
  · exact (by decide : ¬ Nat.Prime 9) hq.1

private lemma small_two : ∃ p : ℕ, IsGreatest {q : ℕ | IsCandidate 2 q} p ∧
    2-1 ≤ (Nat.digits 10 p).count 9 ∧ 0 ∉ Nat.digits 10 p := by
  refine ⟨97,⟨⟨by decide,by decide,9,by decide⟩,?_⟩,by decide,by decide⟩
  intro q hq
  change IsCandidate 2 q at hq
  have H := Nat.lt_base_pow_length_digits (m:=q) (by decide : 1 < 10)
  rw [hq.2.1] at H
  norm_num at H
  by_contra! h
  have eq : q=98 ∨ q=99 := by omega
  rcases eq with rfl | rfl
  · exact (by decide : ¬ Nat.Prime 98) hq.1
  · exact (by decide : ¬ Nat.Prime 99) hq.1

/-- When neither possible leading-nine rival is prime, one interior change of a nine
produces a prime. A change can be in the units place but cannot be at the leading place. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    (∀ a : ℕ, (a = 1 ∨ a = 7) → ¬ ((Nat.ofDigits 10 (List.replicate k a ++ [9]))).Prime) →
    ∃ j d : ℕ, j < k ∧ 1 ≤ d ∧ d ≤ 8 ∧ ((10^(k+1)-(1+d*10^j))).Prime

/-- Only a prime of shape 911...1 or 977...7 might need to be beaten. The
comparison is a numerical strict inequality between explicitly given integers. -/
def H2 : Prop :=
  ∀ k a : ℕ, 2 ≤ k → (a = 1 ∨ a = 7) → ((Nat.ofDigits 10 (List.replicate k a ++ [9]))).Prime →
    ∃ j d : ℕ, j < k ∧ 1 ≤ d ∧ d ≤ 8 ∧ ((10^(k+1)-(1+d*10^j))).Prime ∧
      (Nat.ofDigits 10 (List.replicate k a ++ [9])) < (10^(k+1)-(1+d*10^j))

theorem main : H1 → H2 → OMA.R_oeis_a241206_R1.H1 := by
  intro find beat n hn
  rcases n with _ | k
  · omega
  by_cases e0 : k=0
  · subst k; exact small_one
  by_cases e1 : k=1
  · subst k; exact small_two
  have hk : 2 ≤ k := by omega
  have exists_good : ∃ j d : ℕ, j < k ∧ 1 ≤ d ∧ d ≤ 8 ∧ ((10^(k+1)-(1+d*10^j))).Prime := by
    by_cases R : ∃ a : ℕ, (a=1 ∨ a=7) ∧ ((Nat.ofDigits 10 (List.replicate k a ++ [9]))).Prime
    · obtain ⟨a,ha,P⟩ := R
      obtain ⟨j,d,hj,lo,hi,prime,_⟩ := beat k a hk ha P
      exact ⟨j,d,hj,lo,hi,prime⟩
    · apply find k hk
      intro a ha P
      exact R ⟨a,ha,P⟩
  obtain ⟨j,d,hj,_,hd,P⟩ := exists_good
  have cand := candidate_value hj hd P
  obtain ⟨p,maximal⟩ := greatest_candidate cand
  have hc : IsCandidate (k+1) p := maximal.1
  have count : k ≤ (Nat.digits 10 p).count 9 := by
    by_contra! low
    by_cases lead : (Nat.digits 10 p).getLast? = some 9
    · obtain ⟨v,a,E,_,_,ha,ds⟩ := leading_nine hc (by simpa using low) lead
      have vk : v=k := by omega
      subst v
      have pe : (Nat.ofDigits 10 (List.replicate k a ++ [9])) = p := by
        rw [← ds,Nat.ofDigits_digits]
      obtain ⟨i,e,hi,_,he,prime,better⟩ := beat k a hk ha (pe ▸ hc.1)
      have bound := maximal.2 (candidate_value hi he prime)
      omega
    · have lowtop := below_leading_nine hc.2.1 lead
      have bound := maximal.2 cand
      have goodtop := (value_properties hj hd).2.2
      omega
  exact ⟨p,maximal,by simpa using count,no_zero hc.1 (by rw [hc.2.1]; simpa using count)⟩

end OMA.R_oeis_a241206_R1_H1_R1
