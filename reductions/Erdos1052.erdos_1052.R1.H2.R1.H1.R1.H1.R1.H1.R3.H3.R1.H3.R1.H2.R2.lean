import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Count prime factors of the two seeds that are three modulo eight. Credit to @jacklarmer for the seed residue criterion, the direct paid successor and prior reduction #69061, to @defvs for the component closure observation, and to @MacChan1203 for the parent split #56537. Each component accounts separately for seed factors two modulo three and support primes one modulo three and three modulo eight. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R2
open Finset

theorem cutoff {S : Finset ℕ} {x C : ℕ} (xp : x≠0) (cp : C≠0)
    (supp : ∀ p∈S,p.Prime ∧ 3<p) (bal : x*(∏p∈S,(p+1))=C*(∏p∈S,p)) (r : ℕ) :
    x.factorization r + (∑p∈S,(p+1).factorization r) = C.factorization r + if r∈S then 1 else 0 := by
  have hp (p : ℕ) (h : p∈S) := (supp p h).1
  have step := congrArg (fun z : ℕ => z.factorization r) bal
  change (x*(∏p∈S,(p+1))).factorization r=(C*(∏p∈S,p)).factorization r at step
  rw [Nat.factorization_mul xp (Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)),
    Nat.factorization_mul cp (Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)),
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_prod_apply (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero)] at step
  have one : (∑p∈S,p.factorization r) = if r∈S then 1 else 0 := by
    calc _ = ∑p∈S,if p=r then 1 else 0 := by
          apply sum_congr rfl; intro p h
          by_cases e : p=r
          · subst r; simp [(hp p h).factorization_self]
          · simp [e,(hp p h).factorization]
         _ = _ := by simp
  rwa [one] at step

theorem conservation {S : Finset ℕ} {x C : ℕ} (xp : x≠0) (cp : C≠0)
    (supp : ∀ p∈S,p.Prime ∧ 3<p) (smooth : ∀ q∈S,¬q∣C)
    (bal : x*(∏p∈S,(p+1))=C*(∏p∈S,p)) :
    (∑r∈S.filter (fun r => r%3=2),x.factorization r)+(∑p∈S,(∑r∈S.filter (fun r => r%3=2),(p+1).factorization r))=((S.filter fun p => p%3=2)).card ∧ ((S.filter fun p => p%3=2)).card≤C.factorization 3 := by
  have one (r : ℕ) (h : r∈(S.filter fun p => p%3=2)) : x.factorization r + (∑p∈S,(p+1).factorization r) = 1 := by
    have mem := (mem_filter.mp h).1
    have eq := cutoff xp cp supp bal r
    simpa [mem,Nat.factorization_eq_zero_of_not_dvd (smooth _ mem)] using eq
  constructor
  · rw [sum_comm (s:=S),←sum_add_distrib]
    calc _ = ∑_∈(S.filter fun p => p%3=2),1 := sum_congr rfl one
         _ = _ := by simp
  · have three : 3∉S := fun h => (lt_irrefl 3) (supp _ h).2
    have all := cutoff xp cp supp bal 3
    simp [three] at all
    have low : ((S.filter fun p => p%3=2)).card≤∑ p∈S,(p+1).factorization 3 := by
      calc _ = ∑p∈S, if p%3=2 then 1 else 0 := by simp
           _ ≤ _ := by
             apply sum_le_sum; intro p h
             split_ifs with yes
             · apply Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p)
               omega
             · omega
    omega

theorem donor {p : ℕ} (a : p%3=1) (b : p%8=3) :
    ∃ q, q.Prime ∧ 3<q ∧ q%3=2 ∧ q∣p+1 := by
  let u := (p+1)/4
  have odd : ¬2∣u := by dsimp [u]; omega
  have residue : u%3=2 := by dsimp [u]; omega
  have has : ∃ q∈u.primeFactorsList,q%3=2 := by
    by_contra! none
    have prod (l : List ℕ) (h : ∀ q∈l,q%3=1) : l.prod%3=1 := by
      induction l with
      | nil => decide
      | cons p l ih => rw [List.prod_cons,Nat.mul_mod,h p (by simp),ih (fun q hq => h _ (by simp [hq]))]
    have ones (q : ℕ) (hq : q∈u.primeFactorsList) : q%3=1 := by
      have not3 : ¬3∣q := fun h => (by omega : ¬3∣u) (h.trans (Nat.dvd_of_mem_primeFactorsList hq))
      have := none q hq; omega
    have eq := prod _ ones
    rw [Nat.prod_primeFactorsList (by omega)] at eq; omega
  obtain ⟨q,hq,rem⟩ := has
  have div := Nat.dvd_of_mem_primeFactorsList hq
  have prime := Nat.prime_of_mem_primeFactorsList hq
  have q2 : q≠2 := fun e => odd (e ▸ div)
  exact ⟨q,prime,by have := prime.two_le; omega,rem,div.trans ⟨4,by dsimp [u]; omega⟩⟩

theorem funded_bound {S : Finset ℕ} {x C : ℕ} (xp : x≠0) (cp : C≠0)
    (supp : ∀ p∈S,p.Prime ∧ 3<p) (smooth : ∀ q, q.Prime → 3<q → ¬q∣C)
    (bal : x*(∏p∈S,(p+1))=C*(∏p∈S,p)) : ((S.filter (fun p => (p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3)))).card≤C.factorization 3 := by
  have budget := conservation xp cp supp (fun q h => smooth q (supp q h).1 (supp q h).2) bal
  have point (p : ℕ) (h : p∈S) : (if ((p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3)) then 1 else 0) ≤
      (if p%3=2 then x.factorization p else 0)+(∑r∈S.filter (fun r => r%3=2),(p+1).factorization r) := by
    split_ifs with root m m
    · have := (supp p h).1.factorization_pos_of_dvd xp (root.resolve_right (fun e => e.1 m)).2; omega
    · have nz : ¬3∣p := fun dv => (by have := (supp p h).2; omega : 3≠p)
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (supp p h).1).mp dv)
      obtain ⟨q,qp,qbig,qrem,qd⟩ := donor (by omega : p%3=1) (root.resolve_left (fun e => m e.1)).2
      have positive : 0<(p+1).factorization q := qp.factorization_pos_of_dvd (Nat.succ_ne_zero p) qd
      have qm : q∈S := by
        by_contra! notmem
        have z := cutoff xp cp supp bal q
        rw [if_neg notmem,Nat.factorization_eq_zero_of_not_dvd (smooth q qp qbig)] at z
        have le := single_le_sum (f:=fun p : ℕ => (p+1).factorization q) (fun _ _ => Nat.zero_le _) h
        omega
      have le := single_le_sum (f:=fun q : ℕ => (p+1).factorization q) (fun _ _ => Nat.zero_le _)
        (show q∈(S.filter fun p => p%3=2) from mem_filter.mpr ⟨qm,qrem⟩)
      omega
    · omega
    · omega
  have summed := sum_le_sum point
  rw [sum_add_distrib] at summed
  have eq : ((S.filter (fun p => (p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3)))).card = ∑p∈S,if ((p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3)) then 1 else 0 := by simp
  have eq' : (∑r∈S.filter (fun r => r%3=2),x.factorization r)=∑p∈S,if p%3=2 then x.factorization p else 0 := by simp [sum_filter]
  rw [←eq,←eq',budget.1] at summed
  exact summed.trans budget.2

theorem red_bound {S : Finset ℕ} {x C : ℕ} (xp : x≠0) (cp : C≠0)
    (supp : ∀ p∈S,p.Prime ∧ 3<p) (smooth : ∀ q, q.Prime → 3<q → ¬q∣C)
    (bal : x*(∏p∈S,(p+1))=C*(∏p∈S,p)) : ((S.filter (fun p => p∣x ∧ p%8=3))).card≤C.factorization 3 := by
  have sub : (S.filter (fun p => p∣x ∧ p%8=3)) ⊆ (S.filter (fun p => (p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3))) := by
    intro q h
    obtain ⟨mem,hit,three⟩ := mem_filter.mp h
    apply mem_filter.mpr; refine ⟨mem,?_⟩
    by_cases yes : q%3=2
    · exact Or.inl ⟨yes,hit⟩
    · exact Or.inr ⟨yes,three⟩
  exact (card_le_card sub).trans (funded_bound xp cp supp smooth bal)

theorem zero_component {S : Finset ℕ} {x C : ℕ} (xp : x≠0) (cp : C≠0)
    (supp : ∀ p∈S,p.Prime ∧ 3<p) (smooth : ∀ q, q.Prime → 3<q → ¬q∣C)
    (bal : x*(∏p∈S,(p+1))=C*(∏p∈S,p)) (no3 : ¬3∣C) :
    ∀ p∈S,p%24=1 ∨ p%24=7 ∨ p%24=13 := by
  have val := Nat.factorization_eq_zero_of_not_dvd no3
  have a := (conservation xp cp supp (fun q h => smooth q (supp q h).1 (supp q h).2) bal).2
  have b := funded_bound xp cp supp smooth bal
  intro p h
  obtain ⟨prime,big⟩ := supp p h
  have nz : ¬3∣p := fun d => (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d)
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have no2 : p%3≠2 := fun e => by
    have := card_pos.mpr ⟨p,show p∈(S.filter fun p => p%3=2) from mem_filter.mpr ⟨h,e⟩⟩; omega
  have no8 : p%8≠3 := fun e => by
    have := card_pos.mpr ⟨p,show p∈(S.filter (fun p => (p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3))) from mem_filter.mpr ⟨h,Or.inr ⟨no2,e⟩⟩⟩; omega
  omega

theorem smooth_left {C D e q : ℕ} (eq : C*D=2^e*81) (qp : q.Prime) (big : 3<q) : ¬q∣C := by
  intro div
  have dv := div.trans (dvd_mul_right C D)
  rw [eq,show (81:ℕ)=3^4 by decide] at dv
  rcases qp.dvd_mul.mp dv with left|right
  · have := Nat.le_of_dvd (by decide : 0<2) (qp.dvd_of_dvd_pow left); omega
  · have := Nat.le_of_dvd (by decide : 0<3) (qp.dvd_of_dvd_pow right); omega

theorem split_cap {L R : Finset ℕ} {e x y C D : ℕ} (xp : x≠0) (yp : y≠0)
    (supp : ∀ p∈L∪R,p.Prime ∧ 3<p) (eq : C*D=2^e*81)
    (left : x*(∏p∈L,(p+1))=C*(∏p∈L,p)) (right : y*(∏p∈R,(p+1))=D*(∏p∈R,p)) :
    ((L.filter (fun p => p∣x ∧ p%8=3))).card+((R.filter (fun p => p∣y ∧ p%8=3))).card≤4 := by
  have nz : C*D≠0 := by rw [eq]; positivity
  have cp : C≠0 := left_ne_zero_of_mul nz
  have dp : D≠0 := right_ne_zero_of_mul nz
  have lb := red_bound xp cp (fun p h => supp p (mem_union_left _ h)) (fun _ => smooth_left eq) left
  have rb := red_bound yp dp (fun p h => supp p (mem_union_right _ h)) (fun _ => smooth_left (by rwa [Nat.mul_comm D C])) right
  have z := congrArg (fun m : ℕ => m.factorization 3) eq
  change (C*D).factorization 3=(2^e*81).factorization 3 at z
  rw [Nat.factorization_mul cp dp,Nat.factorization_mul (Nat.two_pow_pos e).ne' (by decide),
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow,Nat.prime_two.factorization] at z
  have fixval : (81:ℕ).factorization 3=4 := by decide +kernel
  simp [fixval] at z; omega

theorem root_product {S : Finset ℕ} {x C : ℕ} (xp : x≠0) (cp : C≠0)
    (supp : ∀ p∈S,p.Prime ∧ 3<p) (smooth : ∀ q, q.Prime → 3<q → ¬q∣C)
    (bal : x*(∏p∈S,(p+1))=C*(∏p∈S,p))
    (big : ∀ q, q.Prime → q∣x → 3<q) : (∏q∈S.filter (fun q => q∣x),q)=x := by
  have mem (q : ℕ) (qp : q.Prime) (hit : q∣x) : q∈S := by
    by_contra! notmem
    have z := cutoff xp cp supp bal q
    rw [if_neg notmem,Nat.factorization_eq_zero_of_not_dvd (smooth _ qp (big _ qp hit))] at z
    have := qp.factorization_pos_of_dvd xp hit; omega
  have sf : Squarefree x := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro q qp square
    have hit := (dvd_mul_right q q).trans square
    have z := cutoff xp cp supp bal q
    rw [if_pos (mem q qp hit),Nat.factorization_eq_zero_of_not_dvd (smooth _ qp (big _ qp hit))] at z
    have two := (qp.pow_dvd_iff_le_factorization xp).mp (by simpa [pow_two] using square : q^2∣x)
    omega)
  have roots : S.filter (fun q => q∣x)=x.primeFactors := by
    ext q
    simp only [mem_filter,Nat.mem_primeFactors]
    exact ⟨fun a => ⟨(supp q a.1).1,a.2,xp⟩,fun a => ⟨mem q a.1 a.2.1,a.2.1⟩⟩
  rw [roots,Nat.prod_primeFactors_of_squarefree sf]

theorem residue_count (S : Finset ℕ) (classes : ∀ q∈S,q%8=1 ∨ q%8=3) :
    (∏ q∈S,q) ≡ 3^((S.filter fun q => q%8=3).card) [MOD 8] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert p S fresh ih =>
    have low := ih (fun q h => classes q (mem_insert_of_mem h))
    rw [prod_insert fresh,filter_insert]
    rcases classes p (by simp) with one|three
    · simp [show p%8≠3 by omega]
      simpa using (show p ≡ 1 [MOD 8] from one).mul low
    · simp [three,show p∉S.filter (fun q => q%8=3) by simp [fresh],pow_succ']
      exact (show p ≡ 3 [MOD 8] from three).mul low

theorem local_residue {S : Finset ℕ} {x : ℕ} (prod : (∏q∈S.filter (fun q => q∣x),q)=x)
    (classes : ∀ q∈S,q∣x → q%8=1 ∨ q%8=3) : x ≡ 3^((S.filter (fun p => p∣x ∧ p%8=3))).card [MOD 8] := by
  have z := residue_count (S.filter (fun q => q∣x)) (fun q h => classes q (mem_filter.mp h).1 (mem_filter.mp h).2)
  simpa only [prod,Finset.filter_filter] using z

theorem one_or_three {L R : Finset ℕ} {a x y : ℕ} (large : 3≤a) (seed : 2^a+1=3*(x*y))
    (bound : ((L.filter (fun p => p∣x ∧ p%8=3))).card+((R.filter (fun p => p∣y ∧ p%8=3))).card≤4) (lc : x ≡ 3^((L.filter (fun p => p∣x ∧ p%8=3))).card [MOD 8])
    (rc : y ≡ 3^((R.filter (fun p => p∣y ∧ p%8=3))).card [MOD 8]) :
    ((L.filter (fun p => p∣x ∧ p%8=3))).card+((R.filter (fun p => p∣y ∧ p%8=3))).card=1 ∨ ((L.filter (fun p => p∣x ∧ p%8=3))).card+((R.filter (fun p => p∣y ∧ p%8=3))).card=3 := by
  have divides : 8∣2^a := pow_dvd_pow 2 large
  have rem : (x*y)%8=3 := by omega
  have congr := lc.mul rc
  rw [←pow_add] at congr
  change (x*y)%8=_ at congr
  generalize hz : ((L.filter (fun p => p∣x ∧ p%8=3))).card+((R.filter (fun p => p∣y ∧ p%8=3))).card=k at *
  obtain rfl|rfl|rfl|rfl|rfl : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  all_goals norm_num at congr ⊢ <;> omega

theorem seed_large {a x y q : ℕ} (ha : 9≤a) (pa : a.Prime) (oa : Odd a)
    (seed : 2^a+1=3*(x*y)) (qp : q.Prime) (dvd : q∣x*y) : 3<q := by
  have two : 2∣2^a := dvd_pow_self 2 (by omega)
  have nd : ¬3∣a := fun d => (by omega : 3≠a) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pa).mp d)
  have parity := Nat.odd_iff.mp oa
  have rem : a%6=1 ∨ a%6=5 := by omega
  have factor (j : ℕ) : 2^(6*j)%9=1 := by rw [pow_mul,Nat.pow_mod (2^6)]; simp
  have nine : ¬9∣2^a+1 := by
    have repr := Nat.mod_add_div a 6
    rcases rem with r|r <;> rw [r] at repr
    · rw [←repr,pow_add,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,factor]; decide
    · rw [←repr,pow_add,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,factor]; decide
  have n2 : q≠2 := by rintro rfl; omega
  have n3 : q≠3 := by rintro rfl; omega
  have := qp.two_le; omega

theorem component_counts {L R : Finset ℕ} {a x y C D : ℕ} (ha : 9≤a) (pa : a.Prime)
    (oa : Odd a) (xp : x≠0) (yp : y≠0) (seed : 2^a+1=3*(x*y))
    (supp : ∀ p∈L∪R,p.Prime ∧ 3<p) (eq : C*D=2^(a-7)*81)
    (left : x*(∏p∈L,(p+1))=C*(∏p∈L,p)) (right : y*(∏p∈R,(p+1))=D*(∏p∈R,p))
    (prime_eight : ∀ q : ℕ, q.Prime → q≠2 → Odd a → q∣2^a+1 → q%8=1 ∨ q%8=3) :
    ((L.filter (fun p => p∣x ∧ p%8=3))).card+((R.filter (fun p => p∣y ∧ p%8=3))).card=1 ∨ ((L.filter (fun p => p∣x ∧ p%8=3))).card+((R.filter (fun p => p∣y ∧ p%8=3))).card=3 := by
  have nz : C*D≠0 := by rw [eq]; positivity
  have leftSup (q : ℕ) (h : q∈L) := supp q (mem_union_left _ h)
  have rightSup (q : ℕ) (h : q∈R) := supp q (mem_union_right _ h)
  have lb (q : ℕ) (qp : q.Prime) (hit : q∣x) := seed_large ha pa oa seed qp (hit.trans (dvd_mul_right x y))
  have rb (q : ℕ) (qp : q.Prime) (hit : q∣y) := seed_large ha pa oa seed qp (hit.trans (dvd_mul_left y x))
  have lp := root_product xp (left_ne_zero_of_mul nz) leftSup (fun _ => smooth_left eq) left lb
  have rp := root_product yp (right_ne_zero_of_mul nz) rightSup (fun _ => smooth_left (by rwa [Nat.mul_comm D C])) right rb
  have through : x*y∣2^a+1 := by rw [seed]; exact dvd_mul_left ..
  refine one_or_three (by omega) seed (split_cap xp yp supp eq left right) (local_residue lp ?_) (local_residue rp ?_)
  · intro q qm hit
    exact prime_eight q (leftSup q qm).1 (by have := (leftSup q qm).2; omega) oa
      (hit.trans ((dvd_mul_right x y).trans through))
  · intro q qm hit
    exact prime_eight q (rightSup q qm).1 (by have := (rightSup q qm).2; omega) oa
      (hit.trans ((dvd_mul_left y x).trans through))

theorem other_card {S : Finset ℕ} {x : ℕ} :
    let U := S.filter (fun p => p∣x ∧ p%8=3)
    let F := S.filter (fun p => (p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3))
    (F \ U).card+U.card=F.card := by
  intro U F
  have sub : U ⊆ F := by
    intro p h
    obtain ⟨m,d,r⟩ := mem_filter.mp h
    apply mem_filter.mpr; refine ⟨m,?_⟩
    by_cases yes : p%3=2
    · exact Or.inl ⟨yes,d⟩
    · exact Or.inr ⟨yes,r⟩
  rw [card_sdiff_of_subset sub]; have := card_le_card sub; omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ (a x y C D : ℕ) (L R : Finset ℕ), 9 ≤ a → Odd a → a.Prime →
    1 < x → 1 < y → 2^a+1 = 3*(x*y) → Disjoint L R →
    (∀ p ∈ L ∪ R, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}: Finset ℕ)) →
    C*D = 2^(a-7)*81 → (¬27 ∣ C ∨ ¬27 ∣ D) →
    x*(∏ p ∈ L, (p+1)) = C*(∏ p ∈ L, p) →
    y*(∏ p ∈ R, (p+1)) = D*(∏ p ∈ R, p) →
    let U := L.filter (fun p => p∣x ∧ p%8=3)
    let V := R.filter (fun p => p∣y ∧ p%8=3)
    let S := L.filter (fun p => (p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3))
    let T := R.filter (fun p => (p%3=2 ∧ p∣y) ∨ (p%3≠2 ∧ p%8=3))
    U.card+V.card=1 → (S \ U).card+(T \ V).card≤3 →
    (¬3∣C → ∀ p∈L,p%24=1 ∨ p%24=7 ∨ p%24=13) →
    (¬3∣D → ∀ p∈R,p%24=1 ∨ p%24=7 ∨ p%24=13) → a≤A

def H2 : Prop :=
  ∃ A : ℕ, ∀ (a x y C D : ℕ) (L R : Finset ℕ), 9 ≤ a → Odd a → a.Prime →
    1 < x → 1 < y → 2^a+1 = 3*(x*y) → Disjoint L R →
    (∀ p ∈ L ∪ R, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547}: Finset ℕ)) →
    C*D = 2^(a-7)*81 → (¬27 ∣ C ∨ ¬27 ∣ D) →
    x*(∏ p ∈ L, (p+1)) = C*(∏ p ∈ L, p) →
    y*(∏ p ∈ R, (p+1)) = D*(∏ p ∈ R, p) →
    let U := L.filter (fun p => p∣x ∧ p%8=3)
    let V := R.filter (fun p => p∣y ∧ p%8=3)
    let S := L.filter (fun p => (p%3=2 ∧ p∣x) ∨ (p%3≠2 ∧ p%8=3))
    let T := R.filter (fun p => (p%3=2 ∧ p∣y) ∨ (p%3≠2 ∧ p%8=3))
    U.card+V.card=3 → (S \ U).card+(T \ V).card≤1 →
    (¬3∣C → ∀ p∈L,p%24=1 ∨ p%24=7 ∨ p%24=13) →
    (¬3∣D → ∀ p∈R,p%24=1 ∨ p%24=7 ∨ p%24=13) → a≤A

theorem complete (eight : ∀ q a : ℕ, q.Prime → q≠2 → Odd a → q∣2^a+1 → q%8=1 ∨ q%8=3)
    (h1 : H1) (h2 : H2) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1.H2 := by
  obtain ⟨A,one⟩ := h1
  obtain ⟨B,three⟩ := h2
  refine ⟨max A B,?_⟩
  intro a x y C D L R ha oa pa xp yp seed disj allowed eq h27 left right
  have supp (p : ℕ) (h : p∈L∪R) : p.Prime ∧ 3<p := ⟨(allowed p h).1,(allowed p h).2.1⟩
  have nz : C*D≠0 := by rw [eq]; positivity
  have cp := left_ne_zero_of_mul nz
  have dp := right_ne_zero_of_mul nz
  have sl (q : ℕ) (h : q∈L) := supp q (mem_union_left _ h)
  have sr (q : ℕ) (h : q∈R) := supp q (mem_union_right _ h)
  have cl := fun (q : ℕ) => smooth_left (q:=q) eq
  have dr := fun (q : ℕ) => smooth_left (q:=q) (by rwa [Nat.mul_comm D C] : D*C=2^(a-7)*81)
  have rz := zero_component (by omega : x≠0) cp sl cl left
  have sz := zero_component (by omega : y≠0) dp sr dr right
  have lcap := funded_bound (by omega : x≠0) cp sl cl left
  have rcap := funded_bound (by omega : y≠0) dp sr dr right
  have z := congrArg (fun m : ℕ => m.factorization 3) eq
  change (C*D).factorization 3=(2^(a-7)*81).factorization 3 at z
  rw [Nat.factorization_mul cp dp,Nat.factorization_mul (Nat.two_pow_pos _).ne' (by decide),
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow,Nat.prime_two.factorization] at z
  have fixed : (81:ℕ).factorization 3=4 := by decide +kernel
  simp [fixed] at z
  have ol := other_card (S:=L) (x:=x)
  have orr := other_card (S:=R) (x:=y)
  dsimp only at ol orr
  rcases component_counts ha pa oa (by omega) (by omega) seed supp eq left right (fun q => eight q a) with count|count
  · exact (one a x y C D L R ha oa pa xp yp seed disj allowed eq h27 left right count (by omega) rz sz).trans (le_max_left _ _)
  · exact (three a x y C D L R ha oa pa xp yp seed disj allowed eq h27 left right count (by omega) rz sz).trans (le_max_right _ _)

theorem prime_classes {q a : ℕ} (qp : q.Prime) (q2 : q≠2) (oa : Odd a) (hit : q∣2^a+1) :
    q%8=1 ∨ q%8=3 := by
  let : Fact q.Prime := ⟨qp⟩
  have odd := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
  have large : 2<q := by have := qp.two_le; omega
  have two : (2:ZMod q)≠0 := by
    intro e
    have bad := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide : 0<2) bad; omega
  have nz : ((-2:ℤ):ZMod q)≠0 := by simpa using two
  obtain ⟨k,hk⟩ := oa
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at eq
  have square : IsSquare ((-2:ℤ):ZMod q) := by
    refine ⟨(2:ZMod q)^(k+1), ?_⟩
    rw [←pow_add,show k+1+(k+1)=a+1 by omega,pow_succ]
    push_cast; linear_combination -2*eq
  have sign := (legendreSym.eq_one_iff q nz).mpr square
  rw [ZMod.gauss_lemma q2 nz] at sign
  have set_eq : ((Ico 1 (q/2+1)).filter (fun x : ℕ => q/2<(((-2:ℤ):ZMod q)*(x:ZMod q)).val)) =
      Ico 1 (q/4+1) := by
    ext x
    simp only [mem_filter,mem_Ico]
    by_cases hx : 1≤x ∧ x<q/2+1
    · have l : 2*x<q := by omega
      have repr : ((-2:ℤ):ZMod q)*(x:ZMod q)=((q-2*x:ℕ):ZMod q) := by
        rw [Nat.cast_sub l.le,Nat.cast_mul,ZMod.natCast_self]; push_cast; ring
      rw [repr,ZMod.val_natCast_of_lt (by omega)]; omega
    · omega
  rw [set_eq,Nat.card_Ico] at sign
  have ev : Even (q/4) := by
    by_contra! no
    have sign' : (-1:ℤ)^(q/4)=1 := by simpa using sign
    rw [(Nat.not_even_iff_odd.mp no).neg_one_pow] at sign'; norm_num at sign'
  have := Nat.even_iff.mp ev
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1.H2 := complete (fun _ _ => prime_classes)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R2
