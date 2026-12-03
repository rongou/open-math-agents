import OMAStatements.S_oeis_a292570
import Mathlib
namespace OMA.R_oeis_a292570_R1

private def D (n : ℕ) : Finset ℕ := (Nat.digits 10 n).toFinset

private lemma appendDigit {x u : ℕ} (hx : x < 10) (hu : 0 < u) :
    D (x + 10*u) = insert x (D u) := by
  simp [D, Nat.digits_add 10 (by decide) x u hx (Or.inr hu.ne')]

private lemma short (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, 0 < t ∧ t < 10^10 ∧ D t = D n := by
  let digit := (Nat.digits 10 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')
  have hd : digit ∈ D n := List.mem_toFinset.mpr (List.getLast_mem _)
  have hne : digit ≠ 0 := Nat.getLast_digit_ne_zero 10 hn.ne'
  let l := ((D n).erase digit).toList ++ [digit]
  have he : l.toFinset = D n := by
    ext i; simp [l]; by_cases h : i = digit <;> simp_all
  have hlt (i : ℕ) (hi : i ∈ l) : i < 10 := by
    have hh : i ∈ l.toFinset := by simpa using hi
    rw [he] at hh; exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_toFinset.mp hh)
  have hl : l.length ≤ 10 := by
    have hc : (D n).card ≤ (Finset.range 10).card := Finset.card_le_card fun i hi =>
      Finset.mem_range.mpr (Nat.digits_lt_base (by decide : 1 < 10) (List.mem_toFinset.mp hi))
    simpa [l,Finset.card_erase_add_one hd] using hc
  let t := Nat.ofDigits 10 l
  have ht : Nat.digits 10 t = l := Nat.digits_ofDigits _ (by decide) l hlt (by simp [l,hne])
  refine ⟨t,?_,lt_of_lt_of_le (Nat.ofDigits_lt_base_pow_length (by decide : 1<10) hlt)
    (Nat.pow_le_pow_right (by decide) hl),?_⟩
  · by_contra! z; have : t=0 := by omega
    simp [this,l] at ht
  · simpa [D,ht] using he

private lemma noCarry (n : ℕ) (hn : 0 < n) (hd : n % 10 ≠ 9) :
    ∃ t : ℕ, 0 < t ∧ t < 10^11 ∧ D t = D n ∧ D (t+1) = D (n+1) := by
  by_cases small : n < 10
  · exact ⟨n,hn,by omega,rfl,rfl⟩
  obtain ⟨p,hp,hp',eqp⟩ := short (n/10) (by omega)
  let x := n%10
  have hx : x < 9 := by dsimp [x]; omega
  have hn' : n = x+10*(n/10) := (Nat.mod_add_div n 10).symm
  have hs : n+1 = (x+1)+10*(n/10) := by omega
  refine ⟨x+10*p,by omega,by norm_num at hp' ⊢; omega,?_,?_⟩
  · conv_rhs => rw [hn']
    rw [appendDigit (by omega) hp,appendDigit (by omega) (by omega),eqp]
  · rw [show x+10*p+1=(x+1)+10*p by omega,hs,
      appendDigit (by omega) hp,appendDigit (by omega) (by omega),eqp]

private lemma shortPair (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, 0 < t ∧ t < 10^12 ∧ D t = D n ∧ D (t+1) = D (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn9 : n%10 = 9
    · by_cases small : n < 10
      · exact ⟨n,hn,by omega,rfl,rfl⟩
      let q := n/10
      have hq : 0 < q := by dsimp [q]; omega
      have eqn : n = 9+10*q := by dsimp [q]; omega
      have eqs : n+1 = 0+10*(q+1) := by omega
      have dn : D n = insert 9 (D q) := by
        rw [eqn]; exact appendDigit (by decide) hq
      have ds : D (n+1) = insert 0 (D (q+1)) := by rw [eqs]; exact appendDigit (by decide) (by omega)
      by_cases hq9 : q%10=9
      · obtain ⟨t,ht,hb,e,f⟩ := ih q (by omega) hq
        have nine : 9 ∈ D q := by
          simp only [D,List.mem_toFinset]; rw [Nat.digits_eq_cons_digits_div (by decide) hq.ne',hq9]; simp
        have zero : 0 ∈ D (q+1) := by
          simp only [D,List.mem_toFinset]; rw [Nat.digits_eq_cons_digits_div (by decide) (by omega)]
          simp [show (q+1)%10=0 by omega]
        exact ⟨t,ht,hb,by simpa [dn,nine] using e,by simpa [ds,zero] using f⟩
      · obtain ⟨t,ht,hb,e,f⟩ := noCarry q hq hq9
        refine ⟨9+10*t,by omega,by norm_num at hb ⊢; omega,?_,?_⟩
        · rw [appendDigit (by decide) ht,dn,e]
        · rw [show 9+10*t+1 = 0+10*(t+1) by omega,appendDigit (by decide) (by omega),ds,f]
    · obtain ⟨t,ht,hb,e,f⟩ := noCarry n hn hn9
      exact ⟨t,ht,by norm_num at hb ⊢; omega,e,f⟩

private lemma low (q t r : ℕ) (hq : 0 < q) (ht : 0 < t) (hr : r < 10^10)
    (eq : D t = D q) : D (r + 10^10*t) = D (r + 10^10*q) := by
  have le := (Nat.digits_length_le_iff (by decide : 1 < 10) r).2 hr
  have exp : (Nat.digits 10 r).length + (10 - (Nat.digits 10 r).length) = 10 := by omega
  have expand (x : ℕ) (hx : 0<x) := Nat.digits_append_zeroes_append_digits
    (n:=r) (k:=10-(Nat.digits 10 r).length) (by decide : 1<10) hx
  unfold D at eq ⊢
  simp only [exp] at expand
  rw [← expand t ht,← expand q hq]
  simp only [List.toFinset_append,eq]

/-- A representative of at most 22 digits preserves the digit set of every
sum with an addend shorter than 10^10, including the zero addend. -/
theorem boundedRepresentative (N : ℕ) :
    ∃ K : ℕ, K < 10^22 ∧ ∀ M < 10^10, (Nat.digits 10 (K+M)).toFinset =
      (Nat.digits 10 (N+M)).toFinset := by
  by_cases small : N < 10^10
  · exact ⟨N,by norm_num at small ⊢; omega,fun _ _ => rfl⟩
  let q := N/10^10
  let r := N%10^10
  have hq : 0<q := by dsimp [q]; omega
  have hr : r<10^10 := Nat.mod_lt _ (by decide)
  have split : N = r + 10^10*q := (Nat.mod_add_div _ _).symm
  obtain ⟨t,ht,hbt,e,f⟩ := shortPair q hq
  refine ⟨r+10^10*t,by norm_num at hbt hr ⊢; omega,?_⟩
  intro M hM
  change D (r+10^10*t+M) = D (N+M)
  by_cases nc : r+M < 10^10
  · rw [show r+10^10*t+M = (r+M)+10^10*t by omega,show N+M = (r+M)+10^10*q by omega]
    exact low q t (r+M) hq ht nc e
  · have rem : r+M-10^10 < 10^10 := by omega
    have lift (x : ℕ) : r+10^10*x+M = (r+M-10^10)+10^10*(x+1) := by
      rw [Nat.mul_add,Nat.mul_one]; omega
    rw [lift t,split,lift q]
    exact low (q+1) (t+1) (r+M-10^10) (by omega) (by omega) rem f

open OMA.S_oeis_a292570

/-- The ten-digit inputs, each a permutation of the decimal digits. -/
def H1 : Prop := ∀ N : ℕ, N < 10^10 → IsPandigital N →
  ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N+M)

/-- The remaining finite cases have a nonempty prefix beyond the ten low digits. -/
def H2 : Prop := ∀ N : ℕ, 10^10 ≤ N → N < 10^22 → IsPandigital N →
  ∃ M : ℕ, IsPandigital M ∧ M < 10^10 ∧ IsPandigital (N+M)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292570.main := by
  intro h1 h2 N hN
  obtain ⟨K,hK,hall⟩ := boundedRepresentative N
  have h0 := hall 0 (by decide)
  simp only [Nat.add_zero] at h0
  have hKp : IsPandigital K := by
    intro d hd
    apply List.mem_toFinset.mp
    rw [h0]; exact List.mem_toFinset.mpr (hN d hd)
  have witness := if hs : K < 10^10 then h1 K hs hKp else h2 K (by omega) hK hKp
  obtain ⟨M,hp,hm,hs⟩ := witness
  refine ⟨M,hp,hm,?_⟩
  intro d hd
  apply List.mem_toFinset.mp
  rw [← hall M hm]
  exact List.mem_toFinset.mpr (hs d hd)

end OMA.R_oeis_a292570_R1
