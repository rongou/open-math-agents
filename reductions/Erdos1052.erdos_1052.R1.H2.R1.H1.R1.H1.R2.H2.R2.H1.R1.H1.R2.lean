import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1

/-!
# Disjoint pairs of primes at Mersenne heads

Several Mersenne primes can divide the same ordinary shift. For each
supplier, its ordinary children form a set disjoint from the children of
every other supplier. A maximal matching of sibling pairs, with at least
one marked head in each pair, misses at most one head per matched supplier.
Thus at most three times the matching size bounds the number of heads
having a large Mersenne sibling. This accounts for arbitrarily many heads
at a single supplier. The remaining marked heads have distinct suppliers.
After discarding at most v₃(n) suppliers and one per small odd prime, every
odd prime divisor of a remaining shift is large and exactly one is Mersenne.

We use the Mersenne source exclusion, ordinary supplier and ternary charge
from gdyan2022's sibling reduction `H1.R1` (PR 67367). The unique supplier
of an ordinary prime follows from adammcarter's unitary divisor-sum balance.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R2

open Finset
open scoped Classical

/-- Within disjoint supplier groups, heads with a sibling admit a matching
of size at least one third of their number. A three-head group shows why
the factor cannot be reduced to two. -/
theorem sibling_matching (H V : Finset ℕ) (g : ℕ → ℕ) (sub : H ⊆ V)
    (peer : ∀ p ∈ H, ∃ q ∈ V, q ≠ p ∧ g q = g p) :
    ∃ (D : Finset ℕ) (f : ℕ → ℕ), D ⊆ H ∧ (∀ p ∈ D, f p ∈ V ∧ g (f p)=g p) ∧
      Set.InjOn f D ∧ Disjoint D (D.image f) ∧ H.card ≤ 3*D.card := by
  classical
  let matchable (D : Finset ℕ) := ∃ f : ℕ → ℕ, (∀ p ∈ D, f p ∈ V ∧ g (f p)=g p) ∧
    Set.InjOn f D ∧ Disjoint D (D.image f)
  let candidates := H.powerset.filter matchable
  have empty : ∅ ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    id, by simp, by simp, by simp⟩
  obtain ⟨D,good,best⟩ := candidates.exists_max_image Finset.card ⟨∅,empty⟩
  obtain ⟨dh, f, spec, inj, sep⟩ := mem_filter.mp good
  have dsub := mem_powerset.mp dh
  let used := D ∪ D.image f
  let left := H \ used
  have covered (p : ℕ) (hp : p ∈ left) (q : ℕ) (hq : q ∈ V) (ne : q ≠ p) (eq : g q = g p) :
      q ∈ used := by
    by_contra free
    obtain ⟨ph,pfree⟩ := mem_sdiff.mp hp
    have pd : p ∉ D := fun h => pfree (mem_union_left _ h)
    have pi : p ∉ D.image f := fun h => pfree (mem_union_right _ h)
    have qd : q ∉ D := fun h => free (mem_union_left _ h)
    have qi : q ∉ D.image f := fun h => free (mem_union_right _ h)
    let f' (x : ℕ) := if x=p then q else f x
    have old (x : ℕ) (hx : x ∈ D) : f' x = f x := if_neg (show x ≠ p from fun he => pd (he ▸ hx))
    have image : (insert p D).image f' = insert q (D.image f) := by
      rw [image_insert, image_congr old]
      simp [f']
    have more : insert p D ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ph dsub), f', ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | h
        · simpa [f'] using And.intro hq eq
        · simpa only [old x h] using spec x h
      · intro x hx y hy same
        rcases mem_insert.mp hx with rfl | h
        · rcases mem_insert.mp hy with rfl | t
          · rfl
          · have hqf : q=f y := by simpa only [f',if_pos rfl,if_neg (show y ≠ x from fun e => pd (e ▸ t))] using same
            exact (qi (hqf ▸ mem_image_of_mem f t)).elim
        · rcases mem_insert.mp hy with rfl | t
          · have hqf : f x=q := by simpa only [f',if_pos rfl,if_neg (show x ≠ y from fun e => pd (e ▸ h))] using same
            exact (qi (hqf ▸ mem_image_of_mem f h)).elim
          · exact inj h t ((old x h).symm.trans (same.trans (old y t)))
      · rw [image]
        apply disjoint_left.mpr
        intro x hx hi
        rcases mem_insert.mp hx with rfl | h
        · exact (mem_insert.mp hi).elim (fun e => ne e.symm) pi
        · exact (mem_insert.mp hi).elim (fun e => qd (e ▸ h)) (disjoint_left.mp sep h)
    have contra := best _ more
    rw [card_insert_of_notMem pd] at contra
    omega
  have charged (p : ℕ) (hp : p ∈ left) : g p ∈ D.image g := by
    obtain ⟨q,hq,ne,eq⟩ := peer p (mem_sdiff.mp hp).1
    rcases mem_union.mp (covered p hp q hq ne eq) with hd | hi
    · exact eq ▸ mem_image_of_mem g hd
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (eq.symm.trans (spec x hx).2) ▸ mem_image_of_mem g hx
  have un : Set.InjOn g (left : Set ℕ) := by
    intro p hp q hq eq
    by_contra ne
    exact (mem_sdiff.mp hq).2 (covered p hp q (sub (mem_sdiff.mp hq).1) (Ne.symm ne) eq.symm)
  have one := (card_le_card_of_injOn g charged un).trans (card_image_le : (D.image g).card ≤ _)
  have contains : H ⊆ left ∪ used := by
    intro p hp
    by_cases h : p ∈ used
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have total := (card_le_card contains).trans (card_union_le left used)
  have count : used.card = D.card+D.card := by rw [show used=D ∪ D.image f from rfl,
    card_union_of_disjoint sep,card_image_of_injOn inj]
  exact ⟨D,f,dsub,spec,inj,sep,by omega⟩

/-- A small ordinary prime can be charged only once when the shifts have
disjoint ordinary prime divisors. -/
theorem small_divisor_count (A : Finset ℕ) (g : ℕ → ℕ) (X : ℕ)
    (single : ∀ q : ℕ, q.Prime → q≠2 → q≠3 → ∀ p∈A, ∀ r∈A,
      q∣g p+1 → q∣g r+1 → p=r) :
    (A.filter (fun p => ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤X ∧ q∣g p+1)).card
      ≤ Nat.primeCounting X := by
  classical
  let T := A.filter (fun p => ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤X ∧ q∣g p+1)
  have witness (p) (hp : p∈T) : ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤X ∧ q∣g p+1 :=
    (mem_filter.mp hp).2
  choose! d pr d2 d3 bound divides using witness
  rw [←Nat.primesLE_card_eq_primeCounting]
  apply card_le_card_of_injOn d
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨bound p hp,pr p hp⟩
  · intro p hp q hq same
    exact single (d p) (pr p hp) (d2 p hp) (d3 p hp) p (mem_filter.mp hp).1
      q (mem_filter.mp hq).1 (divides p hp) (same ▸ divides q hq)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_pow_mul_pow_of_odd_primes_eq kernel_balance_one facts prime_dvd_three_pow)

-- From the sibling H1.R1 reduction; only the parent reduction may be imported.
theorem mersenne_excludes_seed {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hk : p+1 = 2^k) : Odd k ∧ ∀ a : ℕ, ¬p ∣ 1 + 2^a := by
  have hpge := hp.two_le
  have hk1 : k ≠ 1 := by rintro rfl; simp at hk; omega
  have hk2 : k ≠ 2 := by rintro rfl; norm_num at hk; omega
  have hkp := (Nat.prime_of_pow_sub_one_prime (a := 2) hk1
    (show (2^k - 1).Prime from (show 2^k - 1 = p by omega) ▸ hp)).2
  have ho := hkp.odd_of_ne_two hk2
  refine ⟨ho, ?_⟩
  intro a hd
  have hp0 : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl
  have hkmod : (2 : ZMod p)^k = 1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) hk
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hp0, zero_add] using h.symm
  have hzero := (ZMod.natCast_eq_zero_iff (1+2^a) p).mpr hd
  push_cast at hzero
  have hamod : (2 : ZMod p)^a = -1 := eq_neg_of_add_eq_zero_right hzero
  have hneg : (-1 : ZMod p) = 1 := calc
    _ = (-1 : ZMod p)^k := ho.neg_one_pow.symm
    _ = ((2 : ZMod p)^a)^k := by rw [hamod]
    _ = ((2 : ZMod p)^k)^a := by rw [← pow_mul, Nat.mul_comm a k, pow_mul]
    _ = 1 := by rw [hkmod, one_pow]
  have htwo : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination -hneg
  have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo)
  omega

theorem ordinary_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) {p : ℕ} (hp : p∈n.primeFactors)
    (h2 : p≠2) (h3 : p≠3) : n.factorization p=1 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  by_contra ne
  exact h3 ((rep p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

theorem ordinary_supplier {n E p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3) (he : n.factorization 3≤E)
    (hp : p∈n.primeFactors) (mod3 : p%3=1) (head : p+1=2^k) (large : 3^E+1<p) :
    ∃ y∈n.primeFactors, y≠2 ∧ y≠3 ∧ p∣y+1 := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have hd : p ∣ ∏r∈n.primeFactors,(1+r^n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  obtain ⟨y,hy,div⟩ := (pr.prime.dvd_finsetProd_iff _).mp hd
  have h2 : y≠2 := by
    rintro rfl
    exact (mersenne_excludes_seed pr (by omega) (by omega) head).2 _ div
  have h3 : y≠3 := by
    rintro rfl
    have le := Nat.le_of_dvd (by positivity : 0<1+3^n.factorization 3) div
    have top := Nat.pow_le_pow_right (by decide : 0<3) he
    omega
  refine ⟨y,hy,h2,h3,?_⟩
  simpa only [ordinary_exponent hn rep hy h2 h3,pow_one,add_comm] using div

theorem unary_or_branch {n p y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀r,r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3)
    (hp : p∈n.primeFactors) (hpmod : p%3=1)
    (notHigh : ¬ ∃z∈n.primeFactors,z%3=1 ∧ ∃j : ℕ,3≤j ∧ z+1=2^j*p)
    (hy : y∈n.primeFactors) (hymod : y%3=1) (hd : p∣y+1) :
    y=2*p-1 ∨ ∃q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣y+1 := by
  by_cases branch : ∃q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣y+1
  · exact Or.inr branch
  left
  have pr := Nat.prime_of_mem_primeFactors hp
  have p2 : p≠2 := by omega
  have y2 : y≠2 := by omega
  have simple := ordinary_exponent hn rep hy y2 (by omega)
  have shift : y+1 ∣ 2*n := by
    rw [←prod_eq_two_mul hn]
    have d := dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) hy
    simpa only [simple,pow_one,add_comm] using d
  obtain ⟨j,t,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero y)
    (fun q pq q2 dv => by by_contra ne; exact branch ⟨q,pq,q2,ne,dv⟩)
  change y+1=2^j*p^t at eq
  have tpos : 0<t := by
    by_contra! off
    have h0 : t=0 := by omega
    rw [eq,h0,pow_zero,mul_one] at hd
    exact p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow hd))
  have t1 : t=1 := by
    by_contra off
    have sq : p^2∣y+1 := eq ▸ dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : 2≤t)) _
    have pd := (pr.pow_dvd_iff_le_factorization (by have := hn.2;omega : 2*n≠0)).mp (sq.trans shift)
    rw [Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (fun dz => p2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp dz)),
      ordinary_exponent hn rep hp p2 (by omega)] at pd
    omega
  rw [t1,pow_one] at eq
  have jsmall : j<3 := by
    by_contra! ge
    exact notHigh ⟨y,hy,hymod,j,ge,eq⟩
  interval_cases j
  · simp only [pow_zero,one_mul] at eq
    omega
  · norm_num at eq
    omega
  · norm_num at eq
    omega

theorem charged_parent_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    (n.primeFactors.filter (fun y => y≠2 ∧ y%3=2)).card≤n.factorization 3 := by
  classical
  let B := n.primeFactors.filter (fun y => y≠2 ∧ y%3=2)
  have div : 3^B.card∣2*n := by
    rw [←prod_eq_two_mul hn,←prod_const]
    refine (prod_dvd_prod_of_dvd _ _ ?_).trans (prod_dvd_prod_of_subset B n.primeFactors _ (filter_subset _ _))
    intro y hy
    obtain ⟨hm,h2,h3⟩ := mem_filter.mp hy
    rw [ordinary_exponent hn rep hm h2 (by omega),pow_one]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h := (Nat.prime_three.pow_dvd_iff_le_factorization (by have := hn.2; omega : 2*n≠0)).mp div
  simpa only [Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3∣2),zero_add] using h

/-- Bound disjoint pairs of large Mersenne siblings. -/
def H1 : Prop :=
  ∀ E : ℕ, ∃ X K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    ∀ (D : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f D → Disjoint D (D.image f) →
    (∀ p ∈ D, p ∈ n.primeFactors ∧ X<p ∧ p%3=1 ∧ ∃ j : ℕ, p+1=2^j) →
    (∀ p ∈ D, f p ∈ n.primeFactors ∧ X<f p ∧ f p%3=1 ∧ (∃ j : ℕ, f p+1=2^j) ∧
      ∃ y ∈ n.primeFactors, y≠2 ∧ y≠3 ∧ p ∣ y+1 ∧ f p ∣ y+1) → D.card ≤ K

/-- Bound distinct suppliers whose shifts have only large odd prime factors
and exactly one Mersenne divisor. That divisor either has a Cunningham
parent or has a distinct non-Mersenne sibling. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ X K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    ∀ (D : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f D → Disjoint D (D.image f) →
    (∀ p ∈ D, p ∈ n.primeFactors ∧ X<p ∧ p%3=1 ∧ ∃ j : ℕ, p+1=2^j) →
    (∀ p ∈ D, f p ∈ n.primeFactors ∧ f p%3=1 ∧ p∣f p+1 ∧
      (∀ q : ℕ, q.Prime → q≠2 → q∣f p+1 → X<q ∧ ((∃ j : ℕ, q+1=2^j) → q=p)) ∧
      (f p=2*p-1 ∨ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣f p+1)) → D.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1.H1 := by
  classical
  intro paired mixed E
  obtain ⟨X₁,K₁,first⟩ := paired E
  obtain ⟨X₂,K₂,second⟩ := mixed E
  let X := max (3^E+1) (max X₁ X₂)
  have cut : 3^E+1 ≤ X ∧ X₁ ≤ X ∧ X₂ ≤ X :=
    ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨2*Nat.primeCounting X+E+3*K₁+K₂,?_⟩
  intro n hn rep res sieve he
  specialize first n hn rep res sieve he
  specialize second n hn rep res sieve he
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3}:Finset ℕ))
  have inP (p : ℕ) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ p≠3 := by
    simp [P,and_comm,and_assoc,and_left_comm]
  have three : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (by decide : 3∣3^2).trans ((rep 3).mpr rfl).2.2,hn.2.ne'⟩
  obtain ⟨pp,bal⟩ := kernel_balance_one hn three (by decide) (fun _ h => ordinary_exponent hn rep h)
  obtain ⟨closed,_,single,_⟩ := facts pp prime_dvd_three_pow bal
  have residue {p : ℕ} (hp : p∈P) (h : p%3≠2) : p%3=1 := by
    by_contra off
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pp p hp).1).mp
      (Nat.dvd_of_mod_eq_zero (by omega : p%3=0))
    exact ((inP p).mp hp).2.2 eq.symm
  let V := P.filter (fun p => ∃ y∈P, p∣y+1)
  have attached (p) (hp : p∈V) : ∃ y∈P, p∣y+1 := (mem_filter.mp hp).2
  choose! g parent divides using attached
  have identify {p y} (hp : p∈V) (hy : y∈P) (dv : p∣y+1) : g p=y := by
    have prop := (inP p).mp (mem_filter.mp hp).1
    exact single p (Nat.prime_of_mem_primeFactors prop.1) prop.2.1 (by simpa using prop.2.2)
      _ (parent p hp) y hy (divides p hp) dv
  let head := fun p : ℕ => ∃ j : ℕ, p+1=2^j
  let S := n.primeFactors.filter (fun p => p%3=1 ∧ head p ∧
    ¬∃y∈n.primeFactors,y%3=1 ∧ ∃j : ℕ,3≤j ∧ y+1=2^j*p)
  let T := S.filter (fun p => X<p)
  have marked {p} (hp : p∈T) : p∈n.primeFactors ∧ X<p ∧ p%3=1 ∧ head p := by
    obtain ⟨hS,large⟩ := mem_filter.mp hp
    obtain ⟨hm,md,hp',_⟩ := mem_filter.mp hS
    exact ⟨hm,large,md,hp'⟩
  have vertex {p} (hp : p∈T) : p∈V := by
    obtain ⟨hm,large,md,k,hk⟩ := marked hp
    obtain ⟨y,hy,y2,y3,dv⟩ := ordinary_supplier hn rep he hm md hk (lt_of_le_of_lt cut.1 large)
    exact mem_filter.mpr ⟨(inP p).mpr ⟨hm,by omega,by omega⟩,y,(inP y).mpr ⟨hy,y2,y3⟩,dv⟩
  let M := V.filter (fun q => X<q ∧ head q)
  have largeVertex {p} (hp : p∈T) : p∈M := mem_filter.mpr
    ⟨vertex hp,(marked hp).2.1,(marked hp).2.2.2⟩
  have headResidue {q} (hq : q∈P) (hd : head q) : q%3=1 := by
    apply residue hq
    intro off
    obtain ⟨j,eq⟩ := hd
    have dv : 3∣2^j := eq ▸ Nat.dvd_of_mod_eq_zero (by omega : (q+1)%3=0)
    exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow dv)
  let H := T.filter (fun p => ∃ q∈M, q≠p ∧ g q=g p)
  obtain ⟨D,f,dh,spec,inj,sep,threeD⟩ := sibling_matching H M g
    (fun _ hp => largeVertex (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
  have pairedCount : D.card≤K₁ := by
    apply first D f inj sep
    · intro p hp
      obtain ⟨hm,large,md,hd⟩ := marked (mem_filter.mp (dh hp)).1
      exact ⟨hm,lt_of_le_of_lt cut.2.1 large,md,hd⟩
    · intro p hp
      obtain ⟨qm,same⟩ := spec p hp
      obtain ⟨qv,large,hd⟩ := mem_filter.mp qm
      have qp := (mem_filter.mp qv).1
      have pv := vertex (mem_filter.mp (dh hp)).1
      have py := (inP _).mp (parent p pv)
      exact ⟨((inP _).mp qp).1,lt_of_le_of_lt cut.2.1 large,headResidue qp hd,hd,
        g p,py.1,py.2.1,py.2.2,divides p pv,same ▸ divides (f p) qv⟩
  let alone := T \ H
  have noPeer {p} (hp : p∈alone) {q} (hq : q∈M) (same : g q=g p) : q=p := by
    by_contra ne
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,q,hq,ne,same⟩)
  have distinct : Set.InjOn g alone := fun _ hp _ hq eq =>
    noPeer hq (largeVertex (mem_sdiff.mp hp).1) eq
  let B := n.primeFactors.filter (fun y => y≠2 ∧ y%3=2)
  have budget : B.card≤E := (charged_parent_count hn rep).trans he
  let charged := alone.filter (fun p => g p%3=2)
  have chargeCount : charged.card≤E := by
    refine (card_le_card_of_injOn g (t := B) ?_ ?_).trans budget
    · intro p hp
      obtain ⟨ha,md⟩ := mem_filter.mp hp
      have pg := (inP _).mp (parent p (vertex (mem_sdiff.mp ha).1))
      exact mem_filter.mpr ⟨pg.1,pg.2.1,md⟩
    · exact distinct.mono (filter_subset _ _)
  let U := alone \ charged
  have parentResidue {p} (hp : p∈U) : g p%3=1 := by
    obtain ⟨ha,nch⟩ := mem_sdiff.mp hp
    exact residue (parent p (vertex (mem_sdiff.mp ha).1)) (fun eq => nch (mem_filter.mpr ⟨ha,eq⟩))
  let dust := U.filter (fun p => ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠3 ∧ q≤X ∧ q∣g p+1)
  have smallFactors : dust.card ≤ Nat.primeCounting X := by
    apply small_divisor_count U g X
    intro q pr q2 q3 p hp r hr dv dr
    have pa := (mem_sdiff.mp hp).1
    have ra := (mem_sdiff.mp hr).1
    exact distinct pa ra (single q pr q2 (by simpa using q3)
      _ (parent p (vertex (mem_sdiff.mp pa).1)) _ (parent r (vertex (mem_sdiff.mp ra).1)) dv dr)
  let clean := U \ dust
  have aloneSub : clean ⊆ alone := sdiff_subset.trans sdiff_subset
  have cleanCount : clean.card ≤ K₂ := by
    apply second clean g (distinct.mono aloneSub)
    · apply disjoint_left.mpr
      intro p hp hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
      obtain ⟨j,eq⟩ := (marked (mem_sdiff.mp (aloneSub hp)).1).2.2.2
      have qt := (mem_sdiff.mp (aloneSub hq)).1
      have dv : q∣2^j := eq ▸ divides q (vertex qt)
      obtain ⟨hm,_,md,_⟩ := marked qt
      have pr := Nat.prime_of_mem_primeFactors hm
      have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv)
      omega
    · intro p hp
      obtain ⟨hm,large,md,hd⟩ := marked (mem_sdiff.mp (aloneSub hp)).1
      exact ⟨hm,lt_of_le_of_lt cut.2.2 large,md,hd⟩
    · intro p hp
      obtain ⟨hu,ndust⟩ := mem_sdiff.mp hp
      have ht := (mem_sdiff.mp (aloneSub hp)).1
      have pv := vertex ht
      have yp := parent p pv
      have md := parentResidue hu
      have dv := divides p pv
      obtain ⟨hm,pm,_,no⟩ := mem_filter.mp (mem_filter.mp ht).1
      refine ⟨((inP _).mp yp).1,md,dv,?_,unary_or_branch hn rep hm pm no ((inP _).mp yp).1 md dv⟩
      intro q pr q2 hit
      have q3 : q≠3 := by rintro rfl; omega
      have above : X<q := by
        by_contra! le
        exact ndust (mem_filter.mpr ⟨hu,q,pr,q2,q3,le,hit⟩)
      refine ⟨lt_of_le_of_lt cut.2.2 above,?_⟩
      intro hd
      have qp := closed q pr q2 (by simpa using q3) _ yp hit
      have qv : q∈V := mem_filter.mpr ⟨qp,g p,yp,hit⟩
      exact noPeer (aloneSub hp) (mem_filter.mpr ⟨qv,above,hd⟩) (identify qv yp hit)
  have small : S \ T ⊆ Nat.primesLE X := by
    intro p hp
    obtain ⟨hs,nt⟩ := mem_sdiff.mp hp
    have off : ¬X<p := fun h => nt (mem_filter.mpr ⟨hs,h⟩)
    exact Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1⟩
  have low := card_le_card small
  rw [Nat.primesLE_card_eq_primeCounting] at low
  have rsplit : clean.card+dust.card=U.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have usplit : U.card+charged.card=alone.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have tsplit : alone.card+H.card=T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have ssplit : (S \ T).card+T.card=S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change S.card≤_
  omega

/-- A head with a Cunningham parent or with another odd prime in the same
shift cannot also have a higher unary parent. -/
theorem excludes_higher {n p y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3) (hp : p∈n.primeFactors) (md : p%3=1)
    (hy : y∈n.primeFactors) (y2 : y≠2) (y3 : y≠3) (dv : p∣y+1)
    (shape : y=2*p-1 ∨ ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q≠p ∧ q∣y+1) :
    ¬∃ z∈n.primeFactors, z%3=1 ∧ ∃ j : ℕ, 3≤j ∧ z+1=2^j*p := by
  classical
  rintro ⟨z,hz,zm,j,large,eq⟩
  have three : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    (by decide : 3∣3^2).trans ((rep 3).mpr rfl).2.2,hn.2.ne'⟩
  obtain ⟨pp,bal⟩ := kernel_balance_one hn three (by decide) (fun _ h => ordinary_exponent hn rep h)
  have single := (facts pp prime_dvd_three_pow bal).2.2.1
  have pr := Nat.prime_of_mem_primeFactors hp
  have ppos := pr.pos
  have same : y=z := single p pr (by omega) (by simp;omega)
    y (by simp [hy,y2,y3]) z (by simp [hz,show z≠2 by omega,show z≠3 by omega])
    dv (eq ▸ dvd_mul_left _ _)
  subst z
  rcases shape with c | ⟨q,qpr,q2,ne,hit⟩
  · have val : y+1=2*p := by omega
    have powers := Nat.eq_of_mul_eq_mul_right ppos (eq.symm.trans val)
    have := Nat.pow_le_pow_right (by decide : 0<2) large
    omega
  · rw [eq] at hit
    rcases qpr.dvd_mul.mp hit with two | other
    · exact q2 ((Nat.prime_dvd_prime_iff_eq qpr Nat.prime_two).mp (qpr.dvd_of_dvd_pow two))
    · exact ne ((Nat.prime_dvd_prime_iff_eq qpr pr).mp other)

/-- The two matching bounds are necessary as well as sufficient. -/
theorem necessary
    (bound : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1.H1) : H1 ∧ H2 := by
  classical
  constructor <;> intro E <;> obtain ⟨K,hK⟩ := bound E <;> refine ⟨3,K,?_⟩ <;>
    intro n hn rep res sieve he D f inj sep heads ends <;>
    refine (card_le_card ?_).trans (hK n hn rep res sieve he) <;> intro p hp <;>
    obtain ⟨hm,_,md,hd⟩ := heads p hp
  · obtain ⟨qm,large,_,_,y,hy,y2,y3,dv,hit⟩ := ends p hp
    have ne : f p≠p := fun eq => disjoint_left.mp sep hp (eq ▸ mem_image_of_mem f hp)
    exact mem_filter.mpr ⟨hm,md,hd,excludes_higher hn rep hm md hy y2 y3 dv
      (Or.inr ⟨f p,Nat.prime_of_mem_primeFactors qm,by omega,ne,hit⟩)⟩
  · obtain ⟨hy,ym,dv,_,shape⟩ := ends p hp
    exact mem_filter.mpr ⟨hm,md,hd,excludes_higher hn rep hm md hy (by omega) (by omega) dv shape⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H1_R2
