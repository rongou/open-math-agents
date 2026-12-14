import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Fermat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
/-!
A no-branch Fermat seed supplies a distinct ordinary half-successor prime for every factor except, globally, eight. The children also avoid every factor of the whole binary seed.

The supply and squarefree-product helper lemmas below are from @Nutcasey's parent PR #78556 under Apache-2.0. The per-prime 3/5 valuation budget and individual child shape were noted by @jswiergo in note #407239. The global exception count and disjoint clean pairs are the additional conclusions here.
-/
namespace FermatPairCount
open Finset
private theorem split_supply {x a T : ℕ} (h : x ∣ 2^a*10935*T) :
    ∃ b c y : ℕ, c ∣ 10935 ∧ y ∣ T ∧ x = 2^b*c*y := by
  rw [mul_assoc] at h
  obtain ⟨u,v,hu,hv,eq⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨b,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨c,y,hc,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hv
  exact ⟨b,c,y,hc,hy,by simpa only [mul_assoc] using eq⟩

private theorem from_prime_product {Q : Finset ℕ} (primes : ∀ q ∈ Q, q.Prime)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ ∏ q ∈ Q, q) : p ∈ Q := by
  obtain ⟨q,hq,hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime (fun q : ℕ => q)).mp hd
  exact ((Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp hpq).symm ▸ hq

private theorem seed_prime_in_support {Q : Finset ℕ} (primes : ∀ q ∈ Q, q.Prime)
    {p a : ℕ} (hp : p.Prime) (hsmall : 5 < p)
    (h : p ∣ 2^a*10935*(∏ q ∈ Q, q)) : p ∈ Q := by
  apply from_prime_product primes hp
  apply (hp.dvd_mul.mp h).resolve_left
  intro hd
  rcases hp.dvd_mul.mp hd with h2 | hcore
  · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2)
    omega
  · rw [show (10935:ℕ) = 3^7*5 by decide] at hcore
    rcases hp.dvd_mul.mp hcore with h3 | h5
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5
      omega

private theorem odd_product {Q : Finset ℕ} (hodd : ∀ q ∈ Q, Odd q) :
    Odd (∏ q ∈ Q, q) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hp ih =>
    rw [Finset.prod_insert hp]
    exact (hodd p (by simp)).mul (ih fun q hq => hodd q (Finset.mem_insert_of_mem hq))

private theorem prime_product_squarefree {Q : Finset ℕ} (primes : ∀ q ∈ Q, q.Prime) :
    Squarefree (∏ q ∈ Q, q) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne x hx hy
    have coprime := (Nat.coprime_primes (primes p hp) (primes q hq)).mpr hne
    change p.gcd q = 1 at coprime
    have dvdOne : x ∣ 1 := by simpa only [coprime] using Nat.dvd_gcd hx hy
    exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp dvdOne)
  · intro p hp
    exact (primes p hp).prime.squarefree

private theorem classify_product_divisor {Q : Finset ℕ} (primes : ∀ q ∈ Q, q.Prime)
    {y : ℕ} (hy : y ∣ ∏ q ∈ Q, q) :
    y=1 ∨ (∃ r ∈ Q, y=r) ∨ (∃ r ∈ Q, ∃ s ∈ Q, r≠s ∧ r∣y ∧ s∣y) := by
  by_cases h1 : y=1
  · exact Or.inl h1
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h1
  have hrQ := from_prime_product primes hr (hd.trans hy)
  obtain ⟨z,rfl⟩ := hd
  by_cases hz : z=1
  · exact Or.inr (Or.inl ⟨r,hrQ,by simp [hz]⟩)
  obtain ⟨s,hs,sd⟩ := Nat.exists_prime_and_dvd hz
  have hsdy : s∣r*z := dvd_mul_of_dvd_right sd _
  have hsQ := from_prime_product primes hs (hsdy.trans hy)
  refine Or.inr (Or.inr ⟨r,hrQ,s,hsQ,?_,dvd_mul_right _ _,hsdy⟩)
  intro hrs
  subst s
  have rsq : r*r ∣ ∏ q ∈ Q, q := (mul_dvd_mul_left r sd).trans hy
  exact hr.ne_one (Nat.isUnit_iff.mp (prime_product_squarefree primes r rsq))


theorem ordinary_square {Q : Finset ℕ} {a r u v : ℕ}
    (prime : ∀ q ∈ Q, q.Prime) (rr : r.Prime) (r2 : r ≠ 2) (r3 : r ≠ 3) (r5 : r ≠ 5)
    (eqn : u*v = 2^a*10935*(∏ q ∈ Q,q)) (hr : r ∣ v) : ¬ r ∣ u := by
  intro h
  have sq : r*r ∣ 2^a*10935*(∏ q ∈ Q,q) := eqn ▸ Nat.mul_dvd_mul h hr
  have co : r.Coprime (2^a*10935) := rr.coprime_iff_not_dvd.mpr (by
    intro dv; rcases rr.dvd_mul.mp dv with l | l
    · exact r2 ((Nat.prime_dvd_prime_iff_eq rr Nat.prime_two).mp (rr.dvd_of_dvd_pow l))
    · rw [show (10935:ℕ)=3^7*5 by decide] at l
      rcases rr.dvd_mul.mp l with l | l
      · exact r3 ((Nat.prime_dvd_prime_iff_eq rr Nat.prime_three).mp (rr.dvd_of_dvd_pow l))
      · exact r5 ((Nat.prime_dvd_prime_iff_eq rr (by decide)).mp l))
  have w := (co.mul_left co).dvd_of_dvd_mul_left sq
  exact rr.ne_one (Nat.isUnit_iff.mp (prime_product_squarefree prime r w))

theorem clean_child {k m : ℕ} {Q : Finset ℕ} (hk : 14 ≤ k) (hm : Odd m)
    (allow : ∀ q ∈ Q,q.Prime ∧ q ∉ ({2,3,5,7,17,67,83,331,661}:Finset ℕ))
    (ledger : (2^(2^k*m)+1)*8192*(∏ q ∈ Q,(q+1)) = 2^(2^k*m)*10935*(∏ q ∈ Q,q))
    (noBranch : ¬ ∃ q : ℕ, q.Prime ∧ q ∣ 2^(2^k)+1 ∧ ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v ∧ u ∣ q+1 ∧ v ∣ q+1)
    {q : ℕ} (qp : q.Prime) (qF : q ∣ 2^(2^k)+1) :
    q ∈ Q ∧ (¬3 ∣ q+1 → ¬5 ∣ q+1 →
       (q+1)/2 ∈ Q ∧ ((q+1)/2).Prime ∧ ¬(q+1)/2 ∣ 2^(2^k*m)+1) := by
  let a := 2^k*m
  let P := ∏ q ∈ Q,q
  have primes := fun q h => (allow q h).1
  have qc : ∃ i, q = i*2^(k+2)+1 :=
    Nat.fermat_primeFactors_one_lt k q (by omega) qp qF
  obtain ⟨i,qi⟩ := qc
  have ip : 0 < i := by
    by_contra! iz
    have : q=1 := by simpa [show i=0 by omega] using qi
    exact qp.ne_one this
  have m4 : 4 ∣ q-1 := by
    rw [qi,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : 2≤k+2)) _
  have qmod := Nat.mod_eq_zero_of_dvd m4
  have size : 5<q := by
    have l : 8 ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤k+2)
    have u : (1:ℕ)*2^(k+2) ≤ i*2^(k+2) := Nat.mul_le_mul_right _ (show 1 ≤ i from ip)
    rw [Nat.one_mul] at u
    omega
  have qseed : q ∣ 2^a+1 := by
    dsimp [a];rw [pow_mul]
    exact qF.trans (by simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow (2^(2^k)) 1)
  have qmem : q ∈ Q := seed_prime_in_support primes qp size (a:=a) (by
    rw [←ledger];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left qseed _) _)
  refine ⟨qmem,?_⟩
  intro no3 no5
  have succdvd : q+1 ∣ 2^a*10935*P := by
    change q+1 ∣ 2^(2^k*m)*10935*(∏ q ∈ Q,q)
    rw [←ledger];exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q : ℕ => q+1) qmem) _
  obtain ⟨b,c,y,hc,hy,eq⟩ := split_supply succdvd
  have c1 : c=1 := by
    by_contra h
    obtain ⟨t,tp,tc⟩ := Nat.exists_prime_and_dvd h
    have core := tc.trans hc
    have dv : t ∣ q+1 := by rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right tc _) _
    rw [show (10935:ℕ)=3^7*5 by decide] at core
    rcases tp.dvd_mul.mp core with l | l
    · have eq3 := (Nat.prime_dvd_prime_iff_eq tp Nat.prime_three).mp (tp.dvd_of_dvd_pow l)
      exact no3 (eq3 ▸ dv)
    · have eq5 := (Nat.prime_dvd_prime_iff_eq tp (by decide)).mp l
      exact no5 (eq5 ▸ dv)
  rw [c1,mul_one] at eq
  have yw : Odd y := (odd_product (fun p hp => (primes p hp).odd_of_ne_two (fun e => by
    subst p;exact (allow 2 hp).2 (by decide)))).of_dvd_nat hy
  have bone : b=1 := by
    by_cases hi : 2≤b
    · have dv : 4 ∣ q+1 := by rw [eq];exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hi) _
      have := Nat.mod_eq_zero_of_dvd dv
      omega
    · by_contra h
      have bz : b=0 := by omega
      rw [bz,pow_zero,one_mul] at eq
      have := Nat.odd_iff.mp yw
      omega
  rw [bone,pow_one] at eq
  rcases classify_product_divisor primes hy with one | ⟨r,hr,hyr⟩ | ⟨r,hr,s,hs,ne,rd,sd⟩
  · omega
  · have eqy : (q+1)/2=r := by omega
    rw [eqy]
    refine ⟨hr,primes r hr,?_⟩
    have div : r ∣ q+1 := by rw [eq,hyr];exact dvd_mul_left _ _
    have rright : r ∣ 8192*(∏ t ∈ Q,(t+1)) := dvd_mul_of_dvd_right
      (div.trans (dvd_prod_of_mem (fun t : ℕ => t+1) qmem)) _
    have ban := (allow r hr).2
    exact ordinary_square (a:=2^k*m) (u:=2^(2^k*m)+1) (v:=8192*(∏ t ∈ Q,(t+1))) primes (primes r hr)
      (by rintro rfl;exact ban (by decide)) (by rintro rfl;exact ban (by decide))
      (by rintro rfl;exact ban (by decide)) (by simpa only [mul_assoc] using ledger) rright
  · exact False.elim (noBranch ⟨q,qp,qF,r,hr,s,hs,ne,
        by rw [eq];exact dvd_mul_of_dvd_right rd _,
        by rw [eq];exact dvd_mul_of_dvd_right sd _⟩)

/-- Each distinct charged vertex consumes one unit of the fixed ordinary valuation budget. -/
theorem charged_bound {a : ℕ} {Q : Finset ℕ} {p : ℕ}
    (prime : ∀ q ∈ Q,q.Prime) (pp : p.Prime) (notTwo : p ≠ 2) (absent : p ∉ Q)
    (dv : (∏ q ∈ Q,(q+1)) ∣ 2^a*10935*(∏ q ∈ Q,q)) :
    (Q.filter (fun q => p ∣ q+1)).card ≤ (10935:ℕ).factorization p := by
  classical
  let D := Q.filter (fun q => p ∣ q+1)
  have ps : 0 < ∏ q ∈ Q,q := prod_pos fun q h => (prime q h).pos
  have ss : 0 < ∏ q ∈ Q,(q+1) := prod_pos fun q _ => Nat.succ_pos q
  have vp : (∏ q ∈ Q,q).factorization p = 0 := by
    rw [Nat.factorization_prod_apply (fun q h => (prime q h).ne_zero)]
    apply sum_eq_zero
    intro q h
    rw [(prime q h).factorization,Finsupp.single_apply]
    simp [show q ≠ p by rintro rfl; exact absent h]
  have vt : (2^a : ℕ).factorization p = 0 := by
    rw [Nat.prime_two.factorization_pow,Finsupp.single_apply]
    simp [Ne.symm notTwo]
  have upper := (Nat.factorization_le_iff_dvd ss.ne' (show 2^a*10935*(∏ q ∈ Q,q)≠0 by positivity)).mpr dv p
  rw [Nat.factorization_mul (by positivity) ps.ne',Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,vt,vp] at upper
  change D.card ≤ _
  calc
    _ = ∑ _ ∈ D,1 := by simp
    _ ≤ ∑ q ∈ D,(q+1).factorization p := by
      apply sum_le_sum
      intro q h
      exact (pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp (mem_filter.mp h).2
    _ ≤ ∑ q ∈ Q,(q+1).factorization p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
    _ = (∏ q ∈ Q,(q+1)).factorization p := (Nat.factorization_prod_apply (p:=p) (fun q _ => Nat.succ_ne_zero q)).symm
    _ ≤ _ := by omega

/-- All but at most eight Fermat prime factors give distinct half-successor primes in Q
which are coprime to the full seed, regardless of its odd multiplier. -/
theorem injection_bound {k m : ℕ} {Q : Finset ℕ} (hk : 14≤k) (hm : Odd m)
    (allow : ∀ q ∈ Q,q.Prime ∧ q ∉ ({2,3,5,7,17,67,83,331,661}:Finset ℕ))
    (ledger : (2^(2^k*m)+1)*8192*(∏ q ∈ Q,(q+1)) = 2^(2^k*m)*10935*(∏ q ∈ Q,q))
    (nb : ¬ ∃ q : ℕ, q.Prime ∧ q ∣ 2^(2^k)+1 ∧ ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v ∧ u ∣ q+1 ∧ v ∣ q+1) :
    let F := (2^(2^k)+1 : ℕ).primeFactors
    let G := (F.filter (fun q => (q+1)/2 ∈ Q ∧ ((q+1)/2).Prime ∧ ¬(q+1)/2 ∣ 2^(2^k*m)+1)).image (fun q => (q+1)/2)
    F.card ≤ G.card+8 := by
  classical
  dsimp only
  let F := (2^(2^k)+1 : ℕ).primeFactors
  let C := F.filter (fun q => (q+1)/2 ∈ Q ∧ ((q+1)/2).Prime ∧ ¬(q+1)/2 ∣ 2^(2^k*m)+1)
  let T := Q.filter (fun q => 3 ∣ q+1)
  let V := Q.filter (fun q => 5 ∣ q+1)
  have d : (∏ q ∈ Q,(q+1)) ∣ 2^(2^k*m)*10935*(∏ q ∈ Q,q) := by
    rw [←ledger];exact dvd_mul_left _ _
  have pQ := fun q h => (allow q h).1
  have t := charged_bound pQ Nat.prime_three (by decide) (fun h => (allow 3 h).2 (by decide)) d
  have v := charged_bound pQ (p:=5) (by decide) (by decide) (fun h => (allow 5 h).2 (by decide)) d
  have ht : T.card ≤ 7 := t.trans_eq (by decide +kernel)
  have hv : V.card ≤ 1 := v.trans_eq (by decide +kernel)
  have sub : F ⊆ C ∪ (T ∪ V) := by
    intro q hq
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    have pairs := clean_child hk hm allow ledger nb qp qd
    by_cases t : 3 ∣ q+1
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨pairs.1,t⟩))
    by_cases v : 5 ∣ q+1
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨pairs.1,v⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hq,pairs.2 t v⟩)
  have oddroot (q) (h : q ∈ C) : Odd q := by
    have h1 := (mem_filter.mp h).1
    obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp h1
    exact pq.odd_of_ne_two (by rintro rfl;exact (even_two.pow_of_ne_zero (pow_ne_zero _ two_ne_zero)).add_one.ne_two_of_dvd_nat dq rfl)
  have inj : Set.InjOn (fun q : ℕ => (q+1)/2) (C:Set ℕ) := by
    intro q hq j hj eq
    change (q+1)/2 = (j+1)/2 at eq
    obtain ⟨i,hi⟩ := oddroot q hq
    obtain ⟨l,hl⟩ := oddroot j hj
    omega
  have ci := card_image_of_injOn inj
  change F.card ≤ (C.image (fun q => (q+1)/2)).card + 8
  rw [ci]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by have := card_union_le T V; omega))

/-- A uniform reciprocal-mass bound, even if the number of half-successors grows.
The small reciprocal comes from the spacing of Fermat factors and their total product. -/
theorem reciprocal_mass {k : ℕ} (hk : 2≤k) (C : Finset ℕ)
    (sub : C ⊆ (2^(2^k)+1 : ℕ).primeFactors) :
    (2*((k:ℚ)+2)) * (∑ q ∈ C, 1 / (((q+1)/2 : ℕ) : ℚ)) ≤ 1 := by
  classical
  let M : ℕ := 2^(2^k)+1
  let F := M.primeFactors
  let h : ℕ := 2^k
  have bound (q) (hq : q∈F) : 4*h < q := by
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨i,eq⟩ := Nat.fermat_primeFactors_one_lt k q (by omega) qp qd
    have ip : 0 < i := by
      by_contra! iz
      exact qp.ne_one (by simpa [show i=0 by omega] using eq)
    have mul : (1:ℕ)*2^(k+2) ≤ i*2^(k+2) := Nat.mul_le_mul_right _ (show 1 ≤ i from ip)
    rw [Nat.one_mul] at mul
    have cv : 2^(k+2) = 4*h := by dsimp [h];rw [pow_add];ring
    omega
  have prod : (2^(k+2))^F.card ≤ M := calc
    _ = ∏ _ ∈ F,2^(k+2) := by simp
    _ ≤ ∏ q ∈ F,q := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      have big := bound q hq
      rw [pow_add];dsimp [h] at big; norm_num; omega
    _ ≤ M := Nat.le_of_dvd (Nat.succ_pos _) (Nat.prod_primeFactors_dvd M)
  have expo : (k+2)*F.card ≤ h := by
    rw [←pow_mul] at prod
    have sharper : M < 2^(h+1) := by
      change 2^h+1 < 2^(h+1)
      have pos : 0 < h := by dsimp [h];positivity
      have big : 1 < (2:ℕ)^h := one_lt_pow₀ (by decide) pos.ne'
      rw [pow_succ];omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (prod.trans_lt sharper)
    omega
  have card : (k+2)*C.card ≤ h := (Nat.mul_le_mul_left _ (card_le_card sub)).trans expo
  have hp : (0:ℚ) < h := by dsimp [h];positivity
  have cap : ∑ q ∈ C, (1:ℚ) / (((q+1)/2 : ℕ):ℚ) ≤ (C.card : ℚ) / (2*h) := calc
    _ ≤ ∑ _ ∈ C,(1:ℚ)/(2*h) := by
      apply sum_le_sum
      intro q hq
      have size := bound q (sub hq)
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show 2*h≤(q+1)/2 by omega)
    _ = _ := by simp [div_eq_mul_inv]
  have mc : ((k:ℚ)+2)*C.card ≤ h := by exact_mod_cast card
  calc
    _ ≤ (2*((k:ℚ)+2)) * ((C.card : ℚ)/(2*h)) := mul_le_mul_of_nonneg_left cap (by positivity)
    _ = (((k:ℚ)+2)*C.card)/h := by field_simp
    _ ≤ 1 := (div_le_one hp).mpr mc

end FermatPairCount
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
open Finset
/-- Bound the distinct ordinary primes immediately below Fermat roots. Each prime is
the half-successor of a root and is absent from the full binary seed. -/
def H1 : Prop := ∃ C : ℕ, ∀ (k m : ℕ) (Q : Finset ℕ), (k=14 ∨ 17≤k) → Odd m →
    (∀ q ∈ Q,q.Prime ∧ q ∉ ({2,3,5,7,17,67,83,331,661}:Finset ℕ)) →
    (2^(2^k*m)+1)*8192*(∏ q ∈ Q,(q+1)) = 2^(2^k*m)*10935*(∏ q ∈ Q,q) →
    let F := (2^(2^k)+1 : ℕ).primeFactors
    let clean := F.filter (fun q => (q+1)/2 ∈ Q ∧ ((q+1)/2).Prime ∧ ¬(q+1)/2 ∣ 2^(2^k*m)+1)
    2*((k:ℚ)+2)*(∑ q ∈ clean, 1 / (((q+1)/2 : ℕ):ℚ)) ≤ 1 →
    ((F.filter (fun q => (q+1)/2 ∈ Q ∧ ((q+1)/2).Prime ∧ ¬(q+1)/2 ∣ 2^(2^k*m)+1)).image
      (fun q => (q+1)/2)).card ≤ C

/-- Bound levels whose Fermat number has boundedly many prime divisors and for
which a two-edge path starts at a root. Branching is unrestricted here. -/
def H2 : Prop := ∀ R : ℕ, ∃ K : ℕ, ∀ (k m : ℕ) (Q : Finset ℕ), (k=14 ∨ 17≤k) → Odd m →
    (∀ q ∈ Q,q.Prime ∧ q ∉ ({2,3,5,7,17,67,83,331,661}:Finset ℕ)) →
    (2^(2^k*m)+1)*8192*(∏ q ∈ Q,(q+1)) = 2^(2^k*m)*10935*(∏ q ∈ Q,q) →
    (2^(2^k)+1 : ℕ).primeFactors.card ≤ R →
    (∃ q : ℕ, q.Prime ∧ q ∣ 2^(2^k)+1 ∧
      ∃ u ∈ Q, ∃ v ∈ Q, u ∣ q+1 ∧ v ∣ u+1) → k ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro small few
  obtain ⟨C,cap⟩ := small
  obtain ⟨K,bound⟩ := few (C+8)
  refine ⟨K,?_⟩
  intro k m Q hk hm allow ledger chain nb
  have pair := FermatPairCount.injection_bound (by rcases hk with h|h <;> omega) hm allow ledger nb
  have many := cap k m Q hk hm allow ledger (FermatPairCount.reciprocal_mass (by rcases hk with h|h <;> omega) _ (Finset.filter_subset ..))
  exact bound k m Q hk hm allow ledger (pair.trans (Nat.add_le_add_right many 8)) chain
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
