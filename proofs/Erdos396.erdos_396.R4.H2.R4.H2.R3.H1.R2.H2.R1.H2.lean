import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H2_R1
import Mathlib

open Finset
open scoped Classical

/- Read disjoint blocks of k+1 base-p digits, i.e. single digits in
base b=p^(k+1). A block equal to b-1 forces k+1 carries in x+x.
Thus any exception omits this digit at every block position. -/
private def Avoid (b t x : ℕ) : Prop := ∀ i < t, ¬ b ∣ x / b^i + 1

private lemma many_carries (p k x i : ℕ) (hp : p.Prime)
    (hit : p^(k+1) ∣ x / (p^(k+1))^i + 1) :
    k+1 ≤ x.centralBinom.factorization p := by
  let s := (k+1)*i
  let bound := Nat.log p (x+x)+s+k+2
  have big : Nat.log p (x+x) < bound := by dsimp [bound]; omega
  rw [Nat.centralBinom,two_mul,Nat.factorization_choose' hp big]
  have size : (Ico (s+1) (s+k+2)).card = k+1 := by rw [Nat.card_Ico]; omega
  apply le_trans size.ge
  apply card_le_card
  intro j hj
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  refine mem_filter.mpr ⟨mem_Ico.mpr (by dsimp [bound]; omega),?_⟩
  let u := p^s
  let v := p^(j-s)
  have dv : v ∣ x/u+1 := by
    rw [← pow_mul] at hit
    exact (pow_dvd_pow p (show j-s ≤ k+1 by omega)).trans hit
  have two : 2 ≤ v := hp.two_le.trans (Nat.le_self_pow (by omega : j-s ≠ 0) p)
  have d : v ∣ (x/u)%v+1 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd dv]
  have last := Nat.le_of_dvd (by omega : 0 < (x/u)%v+1) d
  have e : p^j = u*v := by
    dsimp [u,v]
    rw [← pow_add,Nat.add_sub_of_le (by omega : s ≤ j)]
  rw [e,Nat.mod_mul]
  have a := Nat.mul_le_mul_left u (show v ≤ (x/u)%v+(x/u)%v by omega)
  rw [mul_add] at a
  omega

private lemma avoiding (b t m : ℕ) (hb : 1<b) :
    ((range (m*b^t)).filter (Avoid b t)).card ≤ m*(b-1)^t := by
  induction t with
  | zero => simpa using (card_filter_le (range m) (Avoid b 0))
  | succ t ih =>
    let P := (range (m*b^t)).filter (Avoid b t)
    let f := fun x : ℕ => (x/b,x%b)
    apply le_trans (b := (P ×ˢ range (b-1)).card)
    · apply card_le_card_of_injOn f
      · intro x hx
        obtain ⟨lt,avoid⟩ := mem_filter.mp hx
        have bd := mem_range.mp lt
        rw [pow_succ,←mul_assoc] at bd
        have first : x%b < b-1 := by
          have rem := Nat.mod_lt x (by omega : 0<b)
          by_contra! h
          have bad : b ∣ x+1 := by
            rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod,
              show x%b+1=b by omega,Nat.mod_self]
          exact avoid 0 (by omega) (by simpa using bad)
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
          ((Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr bd),?_⟩,mem_range.mpr first⟩
        intro j hj
        change ¬ b ∣ x/b/b^j+1
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact avoid (j+1) (by omega)
      · intro a _ c _ h
        obtain ⟨hd,hr⟩ := Prod.mk.inj h
        exact (Nat.div_add_mod a b).symm.trans
          ((congrArg₂ (· + ·) (congrArg (b * ·) hd) hr).trans (Nat.div_add_mod c b))
    · rw [card_product,card_range,pow_succ (b-1),←mul_assoc]
      exact Nat.mul_le_mul_right _ ih

private lemma single (p k c : ℕ) : ∃ A : ℕ, ∀ N > A,
    c * ((range N).filter (fun x => p.Prime ∧ x.centralBinom.factorization p < k)).card ≤ N := by
  by_cases hp : p.Prime
  · let b := p^(k+1)
    have hb : 1 < b := one_lt_pow₀ hp.one_lt (by omega)
    have h : (0:ℚ) < ((b-1:ℕ):ℚ) := by exact_mod_cast (by omega : 0 < b-1)
    have lt : (1:ℚ) < b/((b-1:ℕ):ℚ) := by
      rw [one_lt_div h]
      exact_mod_cast (by omega : b-1 < b)
    obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt ((2*c:ℕ):ℚ) lt
    rw [div_pow,lt_div_iff₀ (pow_pos h t)] at ht
    have ratio : 2*c*(b-1)^t ≤ b^t := by exact_mod_cast ht.le
    refine ⟨b^t,?_⟩
    intro N hN
    let m := N/b^t+1
    have pos : 0 < b^t := pow_pos (by omega) _
    have high : N < m*b^t := by simpa only [m,mul_comm] using Nat.lt_mul_div_succ N pos
    have low : m*b^t ≤ 2*N := by
      dsimp [m]
      rw [Nat.add_mul,one_mul]
      have := Nat.div_mul_le_self N (b^t)
      omega
    have bound : ((range N).filter
        (fun x => p.Prime ∧ x.centralBinom.factorization p < k)).card ≤ m*(b-1)^t := by
      apply le_trans (card_le_card _) (avoiding b t m hb)
      intro x hx
      obtain ⟨hx,_,small⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hx).trans high),?_⟩
      intro i _ hit
      exact small.not_ge ((Nat.le_succ k).trans (many_carries p k x i hp hit))
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
    calc
      _ ≤ 2*(c*(m*(b-1)^t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ bound)
      _ = m*(2*c*(b-1)^t) := by ring
      _ ≤ m*b^t := Nat.mul_le_mul_left m ratio
      _ ≤ 2*N := low
  · exact ⟨0,fun N _ => by simp [hp]⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R3_H1_R2_H2_R1.H2 := by
  intro B k c
  choose A hA using fun p => single p k ((B+1)*c)
  let R := range (B+1)
  refine ⟨R.sup A,?_⟩
  intro N hN
  let bad (p : ℕ) := (range N).filter fun x => p.Prime ∧ x.centralBinom.factorization p < k
  have bound (p) (hp : p ∈ R) : (B+1)*c*(bad p).card ≤ N :=
    hA p N (lt_of_le_of_lt (le_sup hp) hN)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < B+1)
  rw [←mul_assoc]
  refine le_trans (b := (B+1)*c*(R.biUnion bad).card) ?_ ?_
  · apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨hx,p,hp,good⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨p,mem_range.mpr (by omega),mem_filter.mpr ⟨hx,good⟩⟩
  calc
    _ ≤ (B+1)*c*∑ p ∈ R, (bad p).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ p ∈ R, (B+1)*c*(bad p).card := mul_sum ..
    _ ≤ ∑ _ ∈ R, N := sum_le_sum bound
    _ = (B+1)*N := by rw [sum_const,smul_eq_mul,show R.card=B+1 from card_range _]
