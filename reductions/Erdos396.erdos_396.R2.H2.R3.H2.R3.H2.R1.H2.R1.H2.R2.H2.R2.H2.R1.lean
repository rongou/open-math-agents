import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R2

/-! # A two-sided prime range for the zero-carry start blocks

The lower cutoff depends only on k and B. The remaining zero-carry tests use a fixed number of digits independent of T and M. -/
-- Credit: @Aranduil
open Finset
open scoped Classical
namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1

private lemma low_split {p x : ℕ} (hp : 1<p) (low : ∀ a∈Nat.digits p x,2*a<p) :
    2*(x%p)<p ∧ ∀ a∈Nat.digits p (x/p),2*a<p := by
  by_cases z : x=0
  · simp [z]; omega
  · rw [Nat.digits_eq_cons_digits_div hp z] at low
    exact ⟨low _ List.mem_cons_self,fun a ha => low a (List.mem_cons_of_mem _ ha)⟩

private lemma low_positions {p x : ℕ} (hp : 1<p) (low : ∀ a∈Nat.digits p x,2*a<p) (j : ℕ) :
    2*((x/p^j)%p)<p := by
  induction j generalizing x with
  | zero => simpa using (low_split hp low).1
  | succ j ih =>
    rw [pow_succ',←Nat.div_div_eq_div_mul]
    exact ih (low_split hp low).2

/-- On the surviving range, testing the first D+1 digits is exactly the full cofactor test. -/
theorem finite_digits {p x D : ℕ} (hp : 1<p) (fit : x<p^D) :
    (∀ a∈Nat.digits p x,2*a<p) ↔ ∀ j∈range D,2*((x/p^j)%p)<p := by
  constructor
  · intro l j _; exact low_positions hp l j
  · induction D generalizing x with
    | zero => simp only [pow_zero] at fit; have := Nat.eq_zero_of_le_zero (by omega : x≤0); simp [this]
    | succ D ih =>
      intro all
      by_cases z : x=0
      · simp [z]
      · rw [Nat.digits_eq_cons_digits_div hp z]
        intro a ha
        rcases List.mem_cons.mp ha with rfl|mem
        · simpa using all 0 (Finset.mem_range.mpr (by omega))
        · have next : x/p<p^D := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa only [pow_succ] using fit)
          apply ih next (fun j hj => ?_) a mem
          rw [Nat.div_div_eq_div_mul,←pow_succ']
          exact all (j+1) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))

theorem cofactor_fits {M T s p C : ℕ} (hm : M^C≤T) (large : T<p^C)
    (bound : s<M*T) : s/p<p^C := by
  have pm : M<p := by by_contra! h; have := Nat.pow_le_pow_left h C; omega
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (bound.trans_le (by
    calc M*T ≤ p*T := Nat.mul_le_mul_right _ pm.le
         _ ≤ p*p^C := Nat.mul_le_mul_left _ large.le
         _ = _ := Nat.mul_comm _ _))

/-- The lower prime range has a uniformly bounded cost, simultaneously for all offsets. -/
def H1 : Prop := ∀ k B M T : ℕ, 2*k+2≤B → k+1<M →
    (∀ p : ℕ,p.Prime → p∣M → p≤B) →
    let D := 2*Nat.clog 2 (60*B*(k+1))
    let small := (range (M*T)).filter (fun s => M ≤ s % M+k+1 ∧ ∃ p∈s.primeFactors,
      B<p ∧ p^(D+1)≤T ∧ ∀ x∈Nat.digits p (s/p),2*x<p)
    2*B*(small.image (fun s => s/M)).card≤T

/-- Remaining estimate in the middle prime range, with a fixed number of digit positions. -/
def H2 : Prop := ∀ k : ℕ, ∃ B : ℕ, 2*k+2≤B ∧ ∀ M : ℕ, k+1<M →
    (∀ p : ℕ,p.Prime → p∣M → p≤B) → ∃ T : ℕ,
    let D := 2*Nat.clog 2 (60*B*(k+1))
    let L := Nat.log 2 (M*T)+1
    let a := L-L/(8*B*M+1)
    let middle := (range (M*T)).filter (fun s => M ≤ s % M+k+1 ∧ ∃ p∈s.primeFactors,
      B<p ∧ T<p^(D+1) ∧ p<2^a ∧ ∀ j∈range (D+1),2*(((s/p)/p^j)%p)<p)
    M^(D+1)≤T ∧ (middle.image (fun s => s/M)).card +
      (k+1)*(T/B+Nat.sqrt (M*T)+1)+T/(2*B)+T/(2*B)<T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  classical
  intro small tail k
  obtain ⟨B,hb,rest⟩ := tail k
  refine ⟨B,hb,?_⟩
  intro M hm smooth
  obtain ⟨T,pass⟩ := rest M hm smooth
  let D := 2*Nat.clog 2 (60*B*(k+1))
  let L := Nat.log 2 (M*T)+1
  let a := L-L/(8*B*M+1)
  let A := (range (M*T)).filter (fun s => M ≤ s % M+k+1 ∧ ∃ p∈s.primeFactors,
      B<p ∧ p<2^a ∧ ∀ x∈Nat.digits p (s/p),2*x<p)
  let S := (range (M*T)).filter (fun s => M ≤ s % M+k+1 ∧ ∃ p∈s.primeFactors,
      B<p ∧ p^(D+1)≤T ∧ ∀ x∈Nat.digits p (s/p),2*x<p)
  let V := (range (M*T)).filter (fun s => M ≤ s % M+k+1 ∧ ∃ p∈s.primeFactors,
      B<p ∧ T<p^(D+1) ∧ p<2^a ∧ ∀ j∈range (D+1),2*(((s/p)/p^j)%p)<p)
  let f := fun s : ℕ => s/M
  have bd : 2*B*(S.image f).card≤T := small k B M T hb hm smooth
  have sd : (S.image f).card≤T/(2*B) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa only [Nat.mul_comm] using bd)
  have incl : A.image f⊆S.image f ∪ V.image f := by
    intro t ht
    obtain ⟨s,sm,rfl⟩ := Finset.mem_image.mp ht
    simp only [A,Finset.mem_filter] at sm
    obtain ⟨bound,rem,p,pm,lo,up,digits⟩ := sm
    by_cases q : p^(D+1)≤T
    · apply Finset.mem_union.mpr; left
      apply Finset.mem_image.mpr
      refine ⟨s,?_,rfl⟩
      simp only [S,Finset.mem_filter]
      exact ⟨bound,rem,p,pm,lo,q,digits⟩
    · apply Finset.mem_union.mpr; right
      apply Finset.mem_image.mpr
      refine ⟨s,?_,rfl⟩
      simp only [V,Finset.mem_filter]
      exact ⟨bound,rem,p,pm,lo,by omega,up,fun j _ => low_positions (Nat.prime_of_mem_primeFactors pm).one_lt digits j⟩
  have cv := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have room : (V.image f).card+(k+1)*(T/B+Nat.sqrt (M*T)+1)+T/(2*B)+T/(2*B)<T := pass.2
  refine ⟨T,?_⟩
  change (A.image f).card+(k+1)*(T/B+Nat.sqrt (M*T)+1)+T/(2*B)<T
  omega

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1
