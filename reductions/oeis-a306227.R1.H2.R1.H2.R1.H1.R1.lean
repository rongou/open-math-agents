import OMAReductions.R_oeis_a306227_R1_H2_R1_H2_R1
import Mathlib

/-!
A306227, the complementary quartic-shift step. Credit: @Deldor14 (Codex).
Source of the parent statement: https://github.com/lefttosolve2/open-math-agents/pull/252802
Sequence and original question: https://oeis.org/A306227

Split off a finite bitset certificate. Above the cutoff the remaining problem is
a covering problem for quartic congruences, including the unshifted candidate.
A bad inert prime for a residual 1 modulo 4 has a second odd-valuation inert
companion. Therefore the prime in the covering test can be truncated at the
square root of the residual. Each shell is specified by congruence and failure
to lift to the next prime power. The paired-prime argument uses Mathlib's
Nat.eq_sq_add_sq_iff on the complementary part.
-/

namespace OMA.R_oeis_a306227_R1_H2_R1_H2_R1_H1_R1

open Nat

private theorem squares_mod_four (a : ℕ) : (a^2)%4=0 ∨ (a^2)%4=1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt a (by decide : 0<4)
  interval_cases a%4 <;> decide

private theorem all_even_two_squares {v : ℕ}
    (h : ∀ p : ℕ, p.Prime → p%4=3 → Even (v.factorization p)) :
    ∃ a b : ℕ, v=a^2+b^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h4
  have ep := h p (prime_of_mem_primeFactors hp) h4
  simpa [Nat.factorization_def,prime_of_mem_primeFactors hp] using ep

/-- At the residual 1 modulo 4, every odd-valuation inert obstruction
    has a *different* odd-valuation inert companion. -/
theorem companion {v p : ℕ} (h1 : v%4=1) (prime : p.Prime) (hp : p%4=3)
    (oddv : ¬ Even (v.factorization p)) : ∃ q : ℕ, q.Prime ∧ q%4=3 ∧
      q≠p ∧ ¬ Even (v.factorization q) := by
  by_contra! h
  let c := ordCompl[p] v
  have allEven : ∀ q : ℕ, q.Prime → q%4=3 → Even (c.factorization q) := by
    intro q primeq hq
    unfold c
    rw [factorization_ordCompl]
    by_cases same : q=p
    · simp [same]
    · simpa [Finsupp.erase_ne same] using h q primeq hq same
  obtain ⟨a,b,ab⟩ := all_even_two_squares allEven
  have hodd : Odd (v.factorization p) := Nat.not_even_iff_odd.mp oddv
  obtain ⟨k,hk⟩ := hodd
  have hp2 : p^2 ≡ 1 [MOD 4] := (show p ≡ 3 [MOD 4] from hp).pow 2 |>.trans (by decide)
  have he : p^(v.factorization p) ≡ 3 [MOD 4] := by
    rw [hk,pow_succ,pow_mul]
    simpa using (hp2.pow k).mul (show p ≡ 3 [MOD 4] from hp)
  have id : p^(v.factorization p)*c=v := ordProj_mul_ordCompl_eq_self v p
  have e := he.mul_right c
  rw [id,ab] at e
  change v%4=(3*(a^2+b^2))%4 at e
  rw [h1,Nat.mul_mod,Nat.add_mod (a^2)] at e
  rcases squares_mod_four a with ha|ha <;> rcases squares_mod_four b with hb|hb <;> simp [ha,hb] at e

theorem small_bad_prime {v : ℕ} (h1 : v%4=1)
    (fails : ¬∀ p : ℕ, p.Prime → p%4=3 → Even (v.factorization p)) :
    ∃ p : ℕ, p.Prime ∧ p%4=3 ∧ p^2≤v ∧ ¬ Even (v.factorization p) := by
  push Not at fails
  obtain ⟨p,hp,p4,ep⟩ := fails
  obtain ⟨q,hq,q4,ne,eq⟩ := companion h1 hp p4 ep
  have dvd' (t : ℕ) (e : ¬Even (v.factorization t)) : t∣v := by
    by_contra nd
    exact e (by simp [Nat.factorization_eq_zero_of_not_dvd nd])
  have cop := hp.coprime_iff_not_dvd.mpr fun d => ne ((prime_dvd_prime_iff_eq hp hq).mp d).symm
  have bound := Nat.le_of_dvd (show 0<v by omega) (cop.mul_dvd_of_dvd_of_dvd (dvd' p ep) (dvd' q eq))
  by_cases le : p≤q
  · exact ⟨p,hp,p4,by simpa [pow_two] using (Nat.mul_le_mul_left p le).trans bound,ep⟩
  · exact ⟨q,hq,q4,by simpa [pow_two] using (Nat.mul_le_mul_right q (by omega : q≤p)).trans bound,eq⟩

private theorem blocked_iff {n w x r : ℕ} (decomp : n=w+x^4+r) : ((∃ t : ℕ, n=w+x^4+t*(t+1)) ∨
  ∃ p j : ℕ, p.Prime ∧ p%4=3 ∧ p^2≤4*(n-(w+x^4))+1 ∧
    4*(n-w)+1 ≡ 4*x^4 [MOD p^(2*j+1)] ∧
    ¬ 4*(n-w)+1 ≡ 4*x^4 [MOD p^(2*j+2)]) ↔
    ¬(¬IsSquare (4*r+1) ∧ ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*r+1).factorization p)) := by
  have shift : 4*(n-w)+1 = 4*x^4+(4*r+1) := by
    have e : n-w=x^4+r := by omega
    rw [e]; ring
  have shell (k : ℕ) : (4*(n-w)+1 ≡ 4*x^4 [MOD k]) ↔ k∣4*r+1 := by
    rw [shift, Nat.ModEq.comm, Nat.left_modEq_add_iff]
  have size : n-(w+x^4)=r := by omega
  constructor
  · rintro (⟨t,ht⟩|⟨p,j,pr,p4,_,hit,miss⟩) ⟨ns,even⟩
    · exact ns ⟨2*t+1,by nlinarith only [ht,decomp]⟩
    · obtain ⟨k,hk⟩ := even p pr p4
      have positive : 4*r+1≠0 := by omega
      rw [shell,pr.pow_dvd_iff_le_factorization positive] at hit miss
      omega
  · intro no
    by_cases square : IsSquare (4*r+1)
    · obtain ⟨a,ha⟩ := square
      obtain ⟨t,ht|ht⟩ := Nat.even_or_odd' a
      · rw [ht,show 2*t*(2*t)=4*(t*t) by ring] at ha;omega
      · rw [ht] at ha
        exact Or.inl ⟨t,by nlinarith only [decomp,ha]⟩
    · obtain ⟨p,pr,p4,small,bad⟩ := small_bad_prime (v:=4*r+1) (by omega)
          (fun ev => no ⟨square,ev⟩)
      obtain ⟨j,hj⟩ := Nat.not_even_iff_odd.mp bad
      refine Or.inr ⟨p,j,pr,p4,size.symm ▸ small,?_,?_⟩ <;>
        rw [shell,pr.pow_dvd_iff_le_factorization (by omega),hj] <;> omega

def H1 : Prop := ∀ n : ℕ, 350<n → n<1048576 → ¬(¬IsSquare (4*n+1) ∧ ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*n+1).factorization p)) →
    ∃ w x r : ℕ, w≤1 ∧ w≤x ∧ 1≤x ∧ n=w+x^4+r ∧ ¬ IsSquare (4*r+1) ∧
      ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*r+1).factorization p)

def H2 : Prop := ∀ n : ℕ, 1048576≤n → ¬∀ w x : ℕ, w≤1 → w≤x → w+x^4≤n →
    (∃ t : ℕ, n=w+x^4+t*(t+1)) ∨
  ∃ p j : ℕ, p.Prime ∧ p%4=3 ∧ p^2≤4*(n-(w+x^4))+1 ∧
    4*(n-w)+1 ≡ 4*x^4 [MOD p^(2*j+1)] ∧
    ¬ 4*(n-w)+1 ≡ 4*x^4 [MOD p^(2*j+2)]

theorem main : H1 → H2 → OMA.R_oeis_a306227_R1_H2_R1_H2_R1.H1 := by
  intro small globally n lo miss
  by_cases finite : n<1048576
  · exact small n lo finite miss
  have large := globally n (by omega)
  have unpack {P : ℕ → ℕ → Prop} (h : ¬∀ w x : ℕ, w≤1 → w≤x → w+x^4≤n → P w x) :
      ∃ w x : ℕ, w≤1 ∧ w≤x ∧ w+x^4≤n ∧ ¬P w x := by
    push Not at h
    exact h
  obtain ⟨w,x,hw,hx,le,rest⟩ := unpack large
  let r := n-(w+x^4)
  have dec : n=w+x^4+r := by dsimp [r];omega
  have ok : ¬ IsSquare (4*r+1) ∧ ∀ p : ℕ, p.Prime → p%4=3 → Even ((4*r+1).factorization p) := by
    by_contra ng
    exact rest ((blocked_iff dec).mpr ng)
  by_cases zero : x=0
  · have wz : w=0 := by omega
    have same : n=r := by simpa [zero,wz] using dec
    exact (miss (same.symm ▸ ok)).elim
  · exact ⟨w,x,r,hw,hx,by omega,dec,ok⟩

end OMA.R_oeis_a306227_R1_H2_R1_H2_R1_H1_R1
