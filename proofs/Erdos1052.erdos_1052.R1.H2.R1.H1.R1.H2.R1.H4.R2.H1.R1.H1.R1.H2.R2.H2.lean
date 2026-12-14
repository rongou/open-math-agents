import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2
import Mathlib.NumberTheory.Multiplicity

/-! Finite odd companions and the complementary prime-factor equations in Erdős 1052. -/

/-
# Arithmetic restrictions for a repeated prime 257 with 5 present

We connect PR #45660's unique dyadic source to the full balance. A prime
divisor of the 257-source and the unique supplier of 3 exclude the first nine
possible positive two-adic valuations of the 257-exponent. A fixed cofactor
of 2^2056+1 then forces the dyadic seed to contribute exactly one 257.

The support estimates use the formal prime-path bounds from the accepted
ancestor, based on S. W. Graham's method for unitary perfect numbers.
The resulting inequalities apply to every hypothetical solution in this step.
-/

/- Two bounds and an exact valuation formula for the weight of 257 allocated
to the dyadic source. Both sources and their uniqueness are from PR #45660. -/
namespace OMA.Weight257
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (source_unique unique_allocation dyadic_index)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem seed_valuation {a : ℕ} (ha : a%16=8) :
    (2^a+1).factorization 257 = 1 + (a/8).factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  let : Fact (Nat.Prime 257) := ⟨hp⟩
  have odd : Odd (a/8) := by rw [Nat.odd_iff]; omega
  have decomp : a = 8*(a/8) := by omega
  have poweq : (2:ℕ)^a = 256^(a/8) := by
    calc 2^a = 2^(8*(a/8)) := congrArg (fun k : ℕ => 2^k) decomp
         _ = 256^(a/8) := by rw [pow_mul]; rfl
  have lte := padicValNat.pow_add_pow (p:=257) (x:=256) (y:=1)
    (by decide) (by decide) (by decide) odd
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,poweq]
  simpa only [one_pow,show padicValNat 257 (256+1) = 1 by decide +kernel] using lte

set_option maxRecDepth 20000 in
theorem weight_formula {a i j : ℕ} {X : Finset ℕ} (ha : a%16=8)
    (pr : ∀p∈X,p.Prime ∧ p≠257)
    (eq : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    j = 1 + (a/8).factorization 257 + ∑p∈X,(p+1).factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  have plus (p : ℕ) (_ : p∈X) : p+1≠0 := by omega
  have nz (p : ℕ) (h : p∈X) := (pr p h).1.ne_zero
  have off (p : ℕ) (h : p∈X) : p.factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (pr p h).2 ((Nat.prime_dvd_prime_iff_eq hp (pr p h).1).mp hd).symm)
  have off2 : (2^i:ℕ).factorization 257=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun hd => (by decide : ¬257∣2) (hp.dvd_of_dvd_pow hd))
  have ev := congrArg (fun n : ℕ => n.factorization 257) eq
  change ((2^a+1)*(∏p∈X,(p+1))).factorization 257 =
    (2^i*257^j*(∏p∈X,p)).factorization 257 at ev
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
      Nat.factorization_prod_apply plus,seed_valuation ha,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,off2,
      Nat.factorization_pow_self hp,Nat.factorization_prod_apply nz,sum_eq_zero off] at ev
  omega

/- A uniform bound on the smaller source index already bounds the requested weight. -/
end OMA.Weight257

/- A multiple of 1024 is necessary for the even 257-adic index.
Each eliminated two-adic class has an explicit divisor of 257^e+1. The
normalized factor balance allows only 5 to supply a factor of 3. -/
namespace OMA.Weight257Sieve
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow exists_prime_mod3)

theorem double_index {e d q : ℕ} (h : d ∣ e) (wit : q ∣ 257^d+1)
    (ban : ¬q∣257^e+1) : 2*d ∣ e := by
  obtain ⟨k,ek⟩ := h
  rcases Nat.even_or_odd k with ev|od
  · obtain ⟨n,hn⟩ := ev
    exact ⟨n,by rw [ek,hn]; ring⟩
  · exfalso
    apply ban
    rw [ek,pow_mul]
    exact wit.trans (by simpa using od.nat_add_dvd_pow_add_pow (257^d) 1)

theorem thousand_twenty_four {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P, p.Prime ∧ p≠2) (m5 : 5∈P) (even : Even e)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    1024 ∣ e := by
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,_,uniq,_,_,_,seed,_⟩ := facts pr hK bal
  have off (p : ℕ) (h5 : p≠5) (edge : 3∣p+1) : p∉P := by
    intro mem
    exact h5 (uniq 3 (by decide) (by decide) (by decide) p mem 5 m5 edge (by decide))
  have direct (p : ℕ) (prime : p.Prime) (h2 : p≠2) (hz : p∉({257}:Finset ℕ))
      (h5 : p≠5) (edge : 3∣p+1) : ¬p∣257^e+1 :=
    fun div => off p h5 edge (seed p prime h2 hz div)
  have indirect (p c : ℕ) (pp : p.Prime) (p2 : p≠2) (pz : p∉({257}:Finset ℕ))
      (pc : c.Prime) (c2 : c≠2) (cz : c∉({257}:Finset ℕ)) (c5 : c≠5)
      (bad : 3∣c+1) (edge : c∣p+1) : ¬p∣257^e+1 :=
    fun div => off c c5 bad (child c pc c2 cz p (seed p pp p2 pz div) edge)
  have no25 : ¬25∣257^e+1 := by
    intro h
    exact S_sq pr hK bal Nat.prime_five (by decide) (by decide)
      ((h.mul_left (2^a+1)).mul_right (∏p∈P,(p+1)))
  have d2 : 2∣e := even.two_dvd
  have d4 : 4∣e := double_index d2 (by decide +kernel : 25∣257^2+1) no25
  have d8 : 8∣e := double_index d4 (by decide +kernel : 17∣257^4+1)
    (direct 17 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d16 : 16∣e := double_index d8 (by decide +kernel : 1601∣257^8+1)
    (direct 1601 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d32 : 32∣e := double_index d16 (by decide +kernel : 25409∣257^16+1)
    (direct 25409 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d64 : 64∣e := double_index d32 (by decide +kernel : 65537∣257^32+1)
    (direct 65537 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d128 : 128∣e := double_index d64 (by decide +kernel : 769∣257^64+1)
    (indirect 769 11 (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
  have d256 : 256∣e := double_index d128 (by decide +kernel : 7681∣257^128+1)
    (indirect 7681 23 (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide))
  have d512 : 512∣e := double_index d256 (by decide +kernel : 25601∣257^256+1)
    (direct 25601 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  have d1024 : 1024∣e := double_index d512 (by decide +kernel : 40961∣257^512+1)
    (direct 40961 (by norm_num) (by decide) (by decide) (by decide) (by decide))
  exact d1024

/- If 257 divided a, the fixed cofactor of 2^2056+1 would supply a
second simple prime congruent to two modulo three, besides 5. -/
theorem seed_has_one_copy {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (m5 : 5∈P) (ha : a%16=8)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) :
    ¬257∣a := by
  rintro ⟨k,ak⟩
  have phi : a=2056*(2*(k/16)+1) := by omega
  let C : ℕ := (2^2056+1)/(257^2)
  have residue : C%3=2 := by decide +kernel
  have two : ¬2∣C := by decide +kernel
  have five : ¬5∣C := by decide +kernel
  have special : ¬257∣C := by decide +kernel
  have divides : C∣2^2056+1 := ⟨257^2,by decide +kernel⟩
  obtain ⟨p,pp,pd,pm⟩ := exists_prime_mod3 C residue
  have p2 : p≠2 := by rintro rfl; exact two pd
  have p5 : p≠5 := by rintro rfl; exact five pd
  have pz : p∉({257}:Finset ℕ) := by
    intro mem
    exact special ((mem_singleton.mp mem) ▸ pd)
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨_,seed,unique,_⟩ := facts pr hK bal
  have odd : Odd (2*(k/16)+1) := ⟨k/16,rfl⟩
  have extend : 2^2056+1 ∣ 2^a+1 := by
    rw [phi,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^2056) 1
  have mem := seed p pp p2 pz (pd.trans (divides.trans extend))
  exact p5 (unique 3 (by decide) (by decide) (by decide) p mem 5 m5 (by omega) (by decide))

end OMA.Weight257Sieve

/- The factor 7 when 5 is simple and 257 is the sole repeated odd prime.

The finite path bound, the Mersenne product estimate, and the geometric
product for roots supported on two primes are the Graham-type lemmas in
the accepted ancestor by @studer. For the path starting at 3 we retain its
unique successor 5 and the lower bound 19 on the next successor. -/

namespace OMA.Weight257Forest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def weight (p : ℕ) : ℚ :=
  if p=3 then 16/9 else if p=5 then 4/3 else if p=7 then 1
  else ((p:ℚ)+1)/((p:ℚ)-1)

private theorem weight_bounds {p : ℕ} (hp : p.Prime) (h7 : p≠7) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  rcases eq_or_ne p 3 with rfl | h3
  · norm_num [weight]
  rcases eq_or_ne p 5 with rfl | h5
  · norm_num [weight]
  simpa only [weight,if_neg h3,if_neg h5,if_neg h7] using
    And.intro (one_add_le_B hp.two_le) (le_refl (((p:ℚ)+1)/((p:ℚ)-1)))

private theorem weight_pos {p : ℕ} (hp : p.Prime) (h7 : p≠7) : 0 < weight p := by
  have := (weight_bounds hp h7).1
  have h : (0:ℚ) ≤ 1/(p:ℚ) := by positivity
  linarith

/- Without 7 the Mersenne roots and the roots using 257 give a uniform
bound, valid for all exponents and all finite leaf sets. -/
theorem leaf_product {z : ℕ} (hz : z.Prime) (hz4 : 4≤z) (L : Finset ℕ)
    (hL : ∀ p∈L, p.Prime ∧ p≠2 ∧ p≠7)
    (leaf : ∀ p∈L, ∀ c, c.Prime → c≠2 → c∣p+1 → c∈({z}:Finset ℕ)) :
    (∏ p∈L, weight p) ≤ (16/9*(16/15)*(64/63)*(2048/2047)) * ((z:ℚ)/(z-3)) := by
  classical
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hm (p : ℕ) (h : p∈M) := (Finset.mem_filter.mp h).1
  have hzmem (p : ℕ) (h : p∈Z) := (Finset.mem_filter.mp h).1
  have m : (∏ p∈M, weight p) ≤ 16/9*(16/15)*(64/63)*(2048/2047) := by
    have bound := mersenne_bound weight M (fun p hp => (hL p (hm p hp)).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => ⟨weight_pos (hL p (hm p hp)).1 (hL p (hm p hp)).2.2,
        (weight_bounds (hL p (hm p hp)).1 (hL p (hm p hp)).2.2).2⟩)
      (by norm_num [weight])
    norm_num [weight] at bound ⊢
    exact bound
  have zbound : (∏ p∈Z, weight p) ≤ ((z:ℚ)/(z-3)) := by
    calc
      _ ≤ ∏ p∈Z, (((p:ℚ)+1)/((p:ℚ)-1)) :=
        Finset.prod_le_prod (fun p hp => (weight_pos (hL p (hzmem p hp)).1
          (hL p (hzmem p hp)).2.2).le) (fun p hp => (weight_bounds (hL p (hzmem p hp)).1
          (hL p (hzmem p hp)).2.2).2)
      _ ≤ _ := by
        have bound := zleaf_bound (z:=z) hz4 1 (by decide) Z (fun p hp =>
          zleaf_form hz (by omega) (hL p (hzmem p hp)).1 (hL p (hzmem p hp)).2.1
            (leaf p (hzmem p hp)) (Finset.mem_filter.mp hp).2)
        simpa using bound
  have e : (∏ p∈M,weight p) * (∏ p∈Z,weight p) = ∏ p∈L,weight p :=
    Finset.prod_filter_mul_prod_filter_not L _ _
  rw [← e]
  exact mul_le_mul m zbound
    (Finset.prod_nonneg fun p hp => (weight_pos (hL p (hzmem p hp)).1 (hL p (hzmem p hp)).2.2).le)
    (by norm_num)

/- Every such simple-prime support contains 7, independently of the allocation
of the simple primes between its dyadic and odd source equations. -/
set_option maxRecDepth 20000 in
theorem seven_mem {a e : ℕ} {P : Finset ℕ} (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (h5 : 5∈P) (ha : 8≤a) (he : 1≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p)) : 7∈P := by
  classical
  by_contra h7
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) :=
    prime_dvd_prime_pow (by decide)
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts pr hK balance
  have ne7 {p : ℕ} (hp : p∈P) : p≠7 := fun eq => h7 (eq ▸ hp)
  have hweight : ∀ p∈P, 1+1/(p:ℚ)≤weight p ∧ weight p≤((p:ℚ)+1)/((p:ℚ)-1) :=
    fun p hp => weight_bounds (pr p hp).1 (ne7 hp)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance weight hweight
    (fun p hp c hc edge _ hmod => by
      rcases eq_or_ne c 3 with rfl|h3
      · have eq : p=5 := unique 3 (by decide) (by decide) (by decide) p hp 5 h5 edge (by decide)
        rw [eq]
        norm_num [weight]
      rcases eq_or_ne c 5 with rfl|h5c
      · have floor : 19≤p := by
          by_contra! small
          have possibilities : p=4 ∨ p=9 ∨ p=14 := by omega
          have prime := (pr p hp).1
          rcases possibilities with rfl|rfl|rfl <;> norm_num at prime
        have lb := ((hweight p hp).2).trans (B_anti (a:=19) (by decide) floor)
        rw [show weight 5=(4/3:ℚ) by norm_num [weight]]
        norm_num at lb ⊢
        linarith
      · exfalso
        exact hmod (by simp only [weight,if_neg h3,if_neg h5c,if_neg (ne7 hc)]))
  have cap := leaf_product (z:=257) (by decide) (by decide) L
    (fun p hp => ⟨(pr p (sub hp)).1,(pr p (sub hp)).2,ne7 (sub hp)⟩) leaf
  have h2 : (1:ℚ)/2^a ≤ 1/256 := by
    have hpow : (2:ℚ)^8 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have he' : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ 258/257 := by
    have hpow : (257:ℚ)^1 ≤ 257^e := pow_le_pow_right₀ (by norm_num) he
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have left : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤
      (257/256:ℚ)*(258/257) := mul_le_mul (by linarith) he' (by positivity) (by norm_num)
  have pos : 0 ≤ ∏p∈L,weight p :=
    Finset.prod_nonneg fun p hp => (weight_pos (pr p (sub hp)).1 (ne7 (sub hp))).le
  have all := mul_le_mul left cap pos (by norm_num)
  have rat : (257/256 * (258/257) : ℚ)*
      ((16/9*(16/15)*(64/63)*(2048/2047)) * (257/(257-3))) < 2 := by norm_num
  exact (not_lt_of_ge ineq) (all.trans_lt rat)

end OMA.Weight257Forest

/- Uniform weight certificates for the branch with one repeated odd prime 257.
The finite path and root estimates are from the accepted ancestor by @studer.
The concrete certificate forces at least one of 13, 19, 31 when 5 is present. -/

namespace OMA.Weight257Profiles
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
set_option maxRecDepth 20000 in
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/- The two classes of roots, for any weights dominated by the path weight at
each leaf. Only the four small Mersenne weights enter the resulting bound. -/
/- Any admissible path-weight certificate bounds the exact balance. -/
set_option maxRecDepth 20000 in
private def w (p : ℕ) : ℚ :=
  if p=3 then (8/5)*(80/78) else if p=5 then (6/5)*(80/78)
  else if p=7 then (8/7)*(84/82) else if p=31 then 1 else B p

/- One of the three small primes belongs to every support in the 5-branch. -/
end OMA.Weight257Profiles

namespace OMA.Weight257
open Finset

/- Restrictions on both source exponents and on every dyadic allocation in the given step. -/
end OMA.Weight257

/-
# The first successive support choices in the repeated-257 branch

For a finite set P of odd primes satisfying the unitary-perfect balance,
assume 5 ∈ P, 257 ∉ P and a,e ≥ 32. The six primes 3, 5, 7, 19, 31
and 223 are compulsory. Either 607 occurs and exactly one of 3967
and 4111 occurs, or 991 and 1783 occur and at least one of 4111 and
8191 occurs. The cases exclude each other. The analytic estimate for
the tail uses the ancestor's finite-path theorem and explicit rational
weights. The Lean kernel checks every rational and finite comparison.
-/
/- Tail estimates for the finite prime forests in the repeated-257 branch.
They hold for arbitrarily large finite sets and for all exponents in the
specified ranges. No bound on the power of 257 is required. -/

namespace OMA.Weight257Roots
open Finset

def beta (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

def deficit (p : ℕ) : ℚ := 2/((p : ℚ)+1)

private theorem product_of_complements {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hw : ∀ i∈s, 0≤w i ∧ w i≤1) :
    1-(∑ i∈s,w i) ≤ ∏ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have wa := hw a (by simp)
    have ws (i) (hi : i∈s) := hw i (mem_insert_of_mem hi)
    have nonneg : 0 ≤ ∑ i∈s, w i := sum_nonneg fun i hi => (ws i hi).1
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-w a)*(1-∑ i∈s,w i) := by nlinarith [mul_nonneg wa.1 nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ws) (sub_nonneg.mpr wa.2)

private theorem product_bound (s : Finset ℕ) {b : ℚ} (h : ∀p∈s,2≤p)
    (hb : b<1) (sum_bound : ∑ p∈s,deficit p ≤ b) :
    ∏ p∈s,beta p ≤ 1/(1-b) := by
  have hp (p : ℕ) (m : p∈s) : (2:ℚ) ≤ p := by exact_mod_cast h p m
  have wd (p : ℕ) (m : p∈s) : 0≤deficit p ∧ deficit p≤1 := by
    have := hp p m
    constructor
    · unfold deficit; positivity
    · unfold deficit
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
  have comp := product_of_complements s deficit wd
  have bridge : ∏ p∈s,beta p = (∏ p∈s,(1-deficit p))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p m
    have := hp p m
    unfold beta deficit
    have eqn : 1-2/((p:ℚ)+1) = ((p:ℚ)-1)/((p:ℚ)+1) := by
      field_simp
      ring
    rw [eqn,inv_div]
  rw [bridge, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hb) ((sub_le_sub_left sum_bound 1).trans comp)

private theorem sum_powers (s : Finset ℕ) (m : ℕ) {x : ℚ}
    (hx : 0≤x) (h1 : x<1) (hm : ∀k∈s,m≤k) :
    ∑ k∈s,x^k ≤ x^m / (1-x) := by
  let n := s.sup id + 1
  have sub : s ⊆ Ico m n := by
    intro k hk
    have bound : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hm k hk,by dsimp [n]; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pow_nonneg hx i).trans
    (geom_sum_Ico_le_of_lt_one hx h1)

private theorem rectangle_mass (s : Finset (ℕ×ℕ)) (K L : ℕ)
    (h : ∀ z∈s, K≤z.1 ∧ L≤z.2) :
    ∑ z∈s, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) ≤
      2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  have hA := sum_powers A K (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).1)
  have hB := sum_powers B L (x:=(1/257:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).2)
  have sub : s ⊆ A ×ˢ B := by
    intro z hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  calc
    _ ≤ ∑ z∈A ×ˢ B, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = 2*((∑ k∈A,(1/2:ℚ)^k)*(∑ l∈B,(1/257:ℚ)^l)) := by
      rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hA hB (sum_nonneg (fun i _ => by positivity)) (by positivity)

private theorem mixed_repr {p k l : ℕ} (h : p+1=2^k*257^l) :
    deficit p = 2*((1/2:ℚ)^k*(1/257:ℚ)^l) := by
  have e : (p:ℚ)+1=(2:ℚ)^k*(257:ℚ)^l := by exact_mod_cast h
  rw [deficit,e]
  simp [div_eq_mul_inv,mul_comm]

/- Sum of the reciprocals indexed by any rectangle of mixed exponents. -/
set_option maxRecDepth 20000 in
theorem mixed_sum_from (s : Finset ℕ) (K L : ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, K≤k ∧ L≤l ∧ p+1=2^k*257^l) :
    ∑ p∈s,deficit p ≤ 2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, p∈s → K≤z.1 ∧ L≤z.2 ∧ p+1=2^z.1*257^z.2 := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,e⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,e⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq eqf
    have a := (hf p hp).2.2
    have b := (hf q hq).2.2
    rw [eqf,b.symm] at a
    omega
  have terms : ∑ p∈s, deficit p = ∑ z∈s.image f, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) := by
    rw [sum_image inj]
    exact sum_congr rfl fun p hp => mixed_repr (hf p hp).2.2
  rw [terms]
  exact rectangle_mass (s.image f) K L (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact ⟨(hf p hp).1,(hf p hp).2.1⟩)

/- A uniform bound requiring no primality tests. -/
/- Primality excludes the three smallest first-power-257 roots. -/
private theorem mersenne_sum (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∑ p∈s,deficit p ≤ 41/512 := by
  classical
  have ex (p : ℕ) : ∃ k : ℕ, p∈s → p+1=2^k := by
    by_cases hp : p∈s
    · obtain ⟨k,hk⟩ := repr p hp
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq heq
    have ep := hf p hp
    have eq := hf q hq
    rw [heq,← eq] at ep
    omega
  let A := s.image f
  let H := A.filter fun k => 11≤k
  let small : Finset ℕ := {5,7}
  have small_table : ∀ t : Fin 11, 31≤2^t.val-1 → Nat.Prime (2^t.val-1) →
      t.val=5 ∨ t.val=7 := by decide +kernel
  have subset : A ⊆ small ∪ H := by
    intro k hk
    by_cases high : 11≤k
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,high⟩)
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    have ep := hf p hp
    have sub : 2^f p-1=p := by omega
    have small7 := small_table ⟨f p,by omega⟩ (sub ▸ low p hp) (sub ▸ pr p hp)
    exact mem_union_left _ (by simpa [small] using small7)
  have dis : Disjoint small H := by
    apply disjoint_left.mpr
    intro k lo hi
    have := (mem_filter.mp hi).2
    simp only [small,mem_insert,mem_singleton] at lo
    omega
  have tailBound := sum_powers H 11 (x:=(1/2:ℚ)) (by norm_num) (by norm_num)
      (fun k hk => (mem_filter.mp hk).2)
  have small_sum : (∑ k∈small,(1/2:ℚ)^k)=5/128 := by decide +kernel
  have total := sum_le_sum_of_subset_of_nonneg (f:=fun k => (1/2:ℚ)^k) subset (by intros; positivity)
  rw [sum_union dis,small_sum] at total
  norm_num at tailBound
  have conv : (∑ p∈s,deficit p) = 2*∑ k∈A,(1/2:ℚ)^k := by
    rw [mul_sum, sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv]
  rw [conv]
  linarith

/- All prime Mersenne roots after the two small primes 3 and 7. -/
theorem mersenne_bound (s : Finset ℕ) (pr : ∀p∈s,p.Prime)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k) (low : ∀p∈s,31≤p) :
    ∏ p∈s,beta p ≤ 512/471 := by
  have result := product_bound s (fun p hp => (pr p hp).two_le) (b:=(41/512:ℚ)) (by norm_num)
    (mersenne_sum s pr repr low)
  norm_num at result
  exact result

/- A dyadic layer above a threshold contributes at most four over the
threshold, uniformly in its fixed odd part. -/
theorem layer_threshold (s : Finset ℕ) {D M : ℕ} (hd : 0<D) (hm : 0<M)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k*D) (large : ∀p∈s,M≤p+1) :
    ∑ p∈s,deficit p ≤ 4/(M:ℚ) := by
  classical
  by_cases empty : s=∅
  · subst s
    simp only [sum_empty]
    positivity
  have ex (p : ℕ) : ∃ k : ℕ, p∈s → p+1=2^k*D := by
    by_cases hs : p∈s
    · obtain ⟨k,hk⟩ := repr p hs
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq hh
    have ep := hf p hp
    rw [hh,← hf q hq] at ep
    omega
  let A := s.image f
  have nonempty : A.Nonempty := (Finset.nonempty_iff_ne_empty.mpr empty).image f
  let k0 := A.min' nonempty
  have k0mem : k0∈A := A.min'_mem nonempty
  obtain ⟨p0,p0m,p0e⟩ := mem_image.mp k0mem
  have max_val : M ≤ 2^k0*D := by
    rw [← p0e, ← hf p0 p0m]
    exact large p0 p0m
  have maxQ : (M:ℚ) ≤ (2:ℚ)^k0*D := by exact_mod_cast max_val
  have sumA := sum_powers A k0 (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (fun k hk => A.min'_le k hk)
  have conv : (∑ p∈s,deficit p) = 2/(D:ℚ)*(∑ k∈A,(1/2:ℚ)^k) := by
    rw [mul_sum,sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p*(D:ℚ) := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  calc
    _ = _ := conv
    _ ≤ 2/(D:ℚ)*((1/2:ℚ)^k0/(1-1/2)) := mul_le_mul_of_nonneg_left sumA (by positivity)
    _ = 4/((2:ℚ)^k0*D) := by
      rw [div_pow,one_pow]
      norm_num
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) maxQ

/- Uniform mixed-root tail bound above a chosen threshold.  The first L
odd-exponent layers contribute at most 4/M apiece and all later layers
together at most 3/M. -/
theorem mixed_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0<M) (cut : M≤257^(L+1))
    (repr : ∀p∈s,∃ k l : ℕ, 1≤k ∧ 1≤l ∧ p+1=2^k*257^l)
    (large : ∀p∈s,M≤p+1) :
    ∑ p∈s,deficit p ≤ (4*(L:ℚ)+3)/(M:ℚ) := by
  classical
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, p∈s → 1≤z.1 ∧ 1≤z.2 ∧ p+1=2^z.1*257^z.2 := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,eq⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,eq⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  let u := s.filter fun p => (f p).2≤L
  have sub : u⊆s := filter_subset _ _
  have small_l (p : ℕ) (hp : p∈u) : (f p).2 ∈ Icc 1 L :=
    mem_Icc.mpr ⟨(hf p (sub hp)).2.1, (mem_filter.mp hp).2⟩
  have small : ∑ p∈u,deficit p ≤ (L:ℚ)*(4/(M:ℚ)) := by
    rw [← sum_fiberwise_of_maps_to small_l deficit]
    calc
      _ ≤ ∑ _l∈Icc 1 L, (4/(M:ℚ)) := by
        apply sum_le_sum
        intro l _
        apply layer_threshold _ (D:=257^l) (by positivity) hm
        · intro p hp
          obtain ⟨pu,eq⟩ := mem_filter.mp hp
          exact ⟨(f p).1,by simpa only [← eq] using (hf p (sub pu)).2.2⟩
        · exact fun p hp => large p (sub (mem_filter.mp hp).1)
      _ = _ := by simp
  have extra := mixed_sum_from (s\u) 1 (L+1) (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    have e := hf p hs
    exact ⟨(f p).1,(f p).2,e.1,by
      by_contra! short
      exact hu (mem_filter.mpr ⟨hs,by omega⟩),e.2.2⟩)
  have cutQ : (M:ℚ)≤(257:ℚ)^(L+1) := by exact_mod_cast cut
  have high : ∑ p∈s\u, deficit p ≤ 3/(M:ℚ) := calc
    _ ≤ _ := extra
    _ = (257/128:ℚ)/(257:ℚ)^(L+1) := by
      rw [show (1/257:ℚ)^(L+1)=1/(257:ℚ)^(L+1) by rw [div_pow,one_pow]]
      norm_num
      ring
    _ ≤ 3/(257:ℚ)^(L+1) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) cutQ
  have total := sum_sdiff sub (f:=deficit)
  calc
    ∑ p∈s,deficit p = (∑ p∈u,deficit p)+(∑ p∈s\u,deficit p) := by linarith
    _ ≤ (L:ℚ)*(4/M)+3/M := add_le_add small high
    _ = _ := by ring

/- A common bound for both Mersenne and mixed leaves beyond M. -/
theorem combined_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0<M)
    (cut : M≤257^(L+1)) (room : 4*L+7 < M) (low : ∀p∈s,2≤p)
    (large : ∀p∈s,M≤p+1)
    (repr : ∀p∈s,(∃ k : ℕ, p+1=2^k) ∨ (∃k l : ℕ,1≤k ∧ 1≤l ∧ p+1=2^k*257^l)) :
    ∏ p∈s,beta p ≤ (M:ℚ)/((M:ℚ)-4*(L:ℚ)-7) := by
  classical
  let u := s.filter fun p => ∃k : ℕ, p+1=2^k
  have sub : u⊆s := filter_subset _ _
  have pure := layer_threshold u (D:=1) (by decide) hm (by
    intro p hp
    obtain ⟨k,e⟩ := (mem_filter.mp hp).2
    exact ⟨k,by simpa using e⟩) (fun p hp => large p (sub hp))
  have mixed := mixed_threshold (s\u) hm cut (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    rcases repr p hs with yes|yes
    · exact (hu (mem_filter.mpr ⟨hs,yes⟩)).elim
    · exact yes) (fun p hp => large p (mem_sdiff.mp hp).1)
  have eqn := sum_sdiff sub (f:=deficit)
  have w : (4:ℚ)*L+7<M := by exact_mod_cast room
  have pos : (0:ℚ)<M := by exact_mod_cast hm
  have mass : ∑ p∈s,deficit p ≤ (4*(L:ℚ)+7)/(M:ℚ) := by
    rw [show (4*(L:ℚ)+7)/(M:ℚ) = (4*(L:ℚ)+3)/M+4/M by ring]
    rw [← eqn]
    exact add_le_add mixed pure
  have r := product_bound s low (b:=(4*(L:ℚ)+7)/(M:ℚ)) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w) mass
  refine r.trans_eq ?_
  have den : (M:ℚ)-4*(L:ℚ)-7 ≠ 0 := by linarith
  have den' : 1-((4:ℚ)*L+7)/M ≠ 0 := sub_ne_zero.mpr (ne_of_gt (a:=1) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w))
  apply (div_eq_div_iff den' den).mpr
  field_simp [pos.ne']
  ring

end OMA.Weight257Roots

/- The factor 7 when 5 is simple and 257 is the sole repeated odd prime.

The finite path bound, the Mersenne product estimate, and the geometric
product for roots supported on two primes are the Graham-type lemmas in
the accepted ancestor by @studer. For the path starting at 3 we retain its
unique successor 5 and the lower bound 19 on the next successor. -/



/- Finite path certificates with the dyadic and 257-root tails bounded above a common threshold. -/

namespace OMA.Weight257Strong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def W : List (ℕ × ℚ) → ℕ → ℚ
  | [],p => B p
  | x::xs,p => if x.1=p then x.2 else W xs p

theorem W_bounds {t : List (ℕ × ℚ)} (ok : t.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true)
    {p : ℕ} (hp : 2≤p) : A p≤W t p ∧ W t p≤B p := by
  induction t with
  | nil => exact ⟨one_add_le_B hp,le_rfl⟩
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,vs⟩ := ok
    by_cases h : x.1=p
    · rw [W,if_pos h,←h]
      exact of_decide_eq_true v
    · simpa [W,h] using ih vs

theorem W_key {t : List (ℕ × ℚ)} {p : ℕ} (h : W t p≠B p) : p∈t.map Prod.fst := by
  induction t with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    by_cases e : x.1=p
    · exact List.mem_cons.mpr (Or.inl e.symm)
    · exact List.mem_cons.mpr (Or.inr (ih (by simpa [W,e] using h)))

structure Rules (P : Finset ℕ) : Prop where
  prime : ∀p∈P,p.Prime
  outside : 257∉P
  child : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → c∣p+1 → c∈P
  same : ∀{p q c}, p∈P → q∈P → c.Prime → c≠2 → c≠257 → c∣p+1 → c∣q+1 → p=q
  square : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → ¬c*c∣p+1
  three : ∀{p}, p∈P → 3∣p+1 → p=5
  light : ∀ S ⊆ P, (∏p∈S,A p)<2

structure Known (P : Finset ℕ) (yes no : List ℕ) : Prop where
  r : Rules P
  has : ∀ p∈yes,p∈P
  lacks : ∀ p∈no,p∉P

set_option maxRecDepth 3000 in
theorem buildRules {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (no257 : 257∉P) (h5 : 5∈P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : Rules P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts pr hK bal
  refine ⟨fun p hp => (pr p hp).1,no257,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simpa using h257) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simpa using h257) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simpa using h257) p hp,
    fun {p} hp hd => u 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide),?_⟩
  intro S hS
  have hpos : 0<(∏p∈P,(p:ℚ)) := Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have eq : (∏p∈P,A p) = (∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hn : (0:ℚ)<p := by exact_mod_cast (pr p hp).1.pos
    unfold A
    field_simp
  have cast := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at cast
  rw [pow_succ] at cast
  have hprod : 0<(∏p∈P,((p:ℚ)+1)) := Finset.prod_pos fun p hp => by positivity
  have low : (∏p∈P,A p)<2 := by
    rw [eq,div_lt_iff₀ hpos]
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h (show (0:ℚ)≤2^a*257^e by positivity)
    nlinarith only [cast,hmul,hprod,mul_pos (by positivity : (0:ℚ)<2^a) hprod,
      mul_pos (by positivity : (0:ℚ)<257^e) hprod]
  exact lt_of_le_of_lt (Finset.prod_le_prod_of_subset_of_one_le hS
    (fun i _ => by unfold A; positivity) (fun i _ _ => le_add_of_nonneg_right (by positivity))) low

def optionOK (c k d : ℕ) (xs : List ℕ) : Prop :=
  let p := c*k-1
  p≤1 ∨ (p≠5 ∧ 3∣p+1) ∨ (1<d ∧ d<p ∧ d∣p) ∨
    (d.Prime ∧ d≠2 ∧ d≠257 ∧ d∣p+1 ∧ d<c) ∨ p∈xs
instance (c k d : ℕ) (xs : List ℕ) : Decidable (optionOK c k d xs) := by
  unfold optionOK
  infer_instance

def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071}

private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 3,1 => 3
  | 4,0 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 7,1 => 3
  | 8,0 => 3
  | 8,1 => 11
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 12,0 => 3
  | 14,0 => 3
  | 15,0 => 7
  | 16,0 => 3
  | 18,0 => 3
  | _, _ => 1

private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<262144)
    (leaf : ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<20 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<3 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 20, ∀ j : Fin 3, let n := 2^k.val*257^j.val-1
      n<262144 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1<rootDiv k j ∧ rootDiv k j<n ∧ rootDiv k j∣n) ∨ 3∣n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

set_option maxRecDepth 3000 in
theorem cap {a e : ℕ} {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (ha : 32≤a) (he : 32≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → w c≠B c → A c*w p≤w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤w p) :
    (2:ℚ)≤ (4294967297/4294967296)^2*(∏p∈R,w p)*(262144/262129) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  let U := L.filter (fun p => p<262144)
  let V := L.filter (fun p => ¬p<262144)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (262144/262129:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=262144) (L:=2) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have fac : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ)^2 := by
    have x : (4294967296:ℚ)≤2^a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ha)
    have y : (4294967296:ℚ)≤257^e := by
      calc (4294967296:ℚ) ≤ 257^32 := by norm_num
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
    have w₁ : (1:ℚ)/2^a≤1/4294967296 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have w₂ : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [pow_two]
    exact mul_le_mul (by linarith) w₂ (by positivity) (by norm_num)
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  refine ineq.trans ?_
  rw [mul_assoc ((4294967297/4294967296:ℚ)^2)]
  exact mul_le_mul fac (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)
    (mul_nonneg (Finset.prod_nonneg fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1))
      (Finset.prod_nonneg fun p hp => wpos p (vp p hp))) (by positivity)

end OMA.Weight257Strong

namespace OMA.Weight257ProofTable
open Finset OMA.Weight257Strong

theorem farWeight {P : Finset ℕ} (r : Rules P) {t : List (ℕ × ℚ)}
    (rows : t.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true)
    {p q c : ℕ} (hp : p∈P) (two : 2≤q) (far : q≤p) (cap : A c*B q≤W t c) :
    A c*W t p≤W t c := by
  have m := (W_bounds rows (r.prime p hp).two_le).2.trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti two far)
  exact (mul_le_mul_of_nonneg_left m (by unfold A; positivity : 0≤A c)).trans cap

/- Most factors are immediate from the residue class of the multiplier modulo six. -/
def hintAt (special : List ℕ) (j : ℕ) : ℕ :=
  match j%6 with
  | 0 | 3 => 1
  | 1 | 5 => 2
  | 4 => 3
  | _ => special[j/6]?.getD 1

abbrev Step (t : List (ℕ×ℚ)) (P : Finset ℕ) (c : ℕ) :=
  ∀ p, p∈P → c∣p+1 → (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → A c*W t p ≤ W t c

theorem stepOf {P : Finset ℕ} (r : Rules P) {t : List (ℕ×ℚ)}
    (rows : t.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true) {c : ℕ} (K : ℕ) (pick : ℕ → ℕ)
    {xs : List ℕ} (ys : List ℕ) (out : ∀ p∈xs, p∉P)
    (cert : (2≤c*K-1 ∧ 0<c ∧ A c*B (c*K-1)≤W t c) ∧
      (List.range K).all (fun j => decide (optionOK c j (pick j) (xs++ys)))=true ∧
      ys.all (fun p => decide (A c*W t p≤W t c))=true) : Step t P c := by
  intro p hp ⟨k,e⟩ least
  by_cases far : c*K ≤ p+1
  · exact farWeight r rows hp cert.1.1 (by omega) cert.1.2.2
  have hk : k<K := by rw [e] at far; exact lt_of_not_ge fun h => far (Nat.mul_le_mul_left c h)
  have v := of_decide_eq_true (List.all_eq_true.mp cert.2.1 k (List.mem_range.2 hk))
  have shift : c*k-1=p := by omega
  unfold optionOK at v
  simp only [shift] at v
  have := (r.prime p hp).two_le
  rcases v with low|⟨not5,h3⟩|⟨d1,dp,dv⟩|⟨pr,n2,n257,dv,lt⟩|m
  · omega
  · exact (not5 (r.three hp h3)).elim
  · rcases (Nat.dvd_prime (r.prime p hp)).mp dv with u|u <;> omega
  · exact (Nat.not_lt_of_ge (least _ pr n2 (by simpa using n257) dv) lt).elim
  · rcases List.mem_append.mp m with m|m
    · exact (out p m hp).elim
    · exact of_decide_eq_true (List.all_eq_true.mp cert.2.2 p m)

theorem stepSame {P : Finset ℕ} {yes no : List ℕ} (h : Known P yes no) {t : List (ℕ×ℚ)} {c : ℕ} (q : ℕ)
    (cert : q∈yes ∧ c.Prime ∧ c≠2 ∧ c≠257 ∧ c∣q+1 ∧ A c*W t q≤W t c) : Step t P c := by
  intro p hp edge _
  obtain ⟨hq,pc,c2,c257,dq,w⟩ := cert
  rwa [h.r.same hp (h.has q hq) pc c2 c257 edge dq]

def Chk (yes no : List ℕ) : List ℕ → List (ℕ×ℕ×ℕ) → Bool
  | _, [] => true
  | seen, (p,c,q)::L => decide (p∈no ∨ (c.Prime ∧ c≠2 ∧ c≠257 ∧ (q=0 ∧ c∣p+1 ∧ c∈seen ∨ q=1 ∧ c*c∣p+1 ∨
      c∣p+1 ∧ c∣q+1 ∧ q∈yes ∧ p≠q)) ∨ 2 ≤ ∏ x∈(p::yes).toFinset, A x) && Chk yes no (p::seen) L

theorem chkOut {P : Finset ℕ} {yes no : List ℕ} (h : Known P yes no) :
    ∀ (seen : List ℕ) (L : List (ℕ×ℕ×ℕ)), (∀ x∈seen, x∉P) → Chk yes no seen L = true → ∀ x ∈ L.map (·.1), x∉P
  | _, [], _, _ => by simp
  | seen, (p,c,q)::L, hs, hc => by
    simp only [Chk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨v, hc⟩ := hc
    have hp : p∉P := by
      intro hp
      rcases v with v|⟨pc,c2,c257,⟨-,d,s⟩|⟨-,d⟩|⟨d,dq,qy,ne⟩⟩|v
      · exact h.lacks p v hp
      · exact hs c s (h.r.child hp pc c2 c257 d)
      · exact h.r.square hp pc c2 c257 d
      · exact ne (h.r.same hp (h.has q qy) pc c2 c257 d dq)
      · refine (not_le_of_gt (h.r.light _ ?_)) v
        intro x hx
        simp only [List.mem_toFinset, List.mem_cons] at hx
        rcases hx with rfl|hx
        · exact hp
        · exact h.has x hx
    exact List.forall_mem_cons.2 ⟨hp, chkOut h (p::seen) L (List.forall_mem_cons.2 ⟨hp, hs⟩) hc⟩

theorem keepOf {P S R : Finset ℕ} {xs : List ℕ} (out : ∀ p∈xs, p∉P) (c : ∀ p ∈ S, p∈R ∨ p∈xs) :
    ∀p∈P, p∈S→p∈R :=
  fun p hp hs => (c p hs).resolve_right fun m => out p m hp

theorem stepsOf {P : Finset ℕ} {t : List (ℕ×ℚ)} (cs : List ℕ) (hk : t.map Prod.fst = cs) (hs : ∀ c ∈ cs, Step t P c) :
    ∀ p∈P, ∀ c∈P, c∣p+1 → (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → W t c≠B c → A c*W t p≤W t c :=
  fun _ hp c _ edge least special => hs c (hk ▸ W_key special) _ hp edge least

end OMA.Weight257ProofTable
open OMA.Weight257ProofTable


/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch0

private abbrev H (P : Finset ℕ) := Known P [3,5,7,13,79] [19]

private def tbl : List (ℕ×ℚ) := [(3,(16228338771/10000000000)),
  (5,(6085627039/5000000000)),
  (7,(12315191539/10000000000)),
  (13,(2693948149/2500000000)),
  (79,(10142711731/10000000000)),
  (631,(5007963917/5000000000)),
  (1663,(2501523281/2500000000)),
  (2053,(1250618851/1250000000)),
  (4111,(2500932267/2500000000)),
  (8191,(10001911253/10000000000)),
  (8221,(5000648127/5000000000)),
  (16381,(2500172579/2500000000)),
  (16447,(10000687867/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(103,0,0),(337,13,1),(17,3,5),(883,17,0),(11,3,5),(43,11,0),(1117,43,0),(67,17,0),(1741,67,0),(41,3,5),(2131,41,0),(97,7,1),(2521,97,0),(2677,103,0),(109,5,79),(2833,109,0),(59,3,5),(3067,59,0),(157,0,0),(31,0,0),(127,0,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,13,79,631,1663,2053,4111,8191,8221,16381,16447] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 79 (by decide +kernel),
      stepSame h 13 (by decide +kernel),
      stepOf h.r rows 253 (hintAt [5,1,7,7,1,5,17,11,11,7,5,1,31,5,1,5,19,7,5,11,5,1,1,17,7,5,1,1,47,11,5,7,1,23,1,5,1,41,7,1,5,11]) [1663,2053] (bad h) (by decide +kernel),
      stepOf h.r rows 16 (hintAt [1,1,5]) [631] (bad h) (by decide +kernel),
      stepOf h.r rows 397 (hintAt [13,7,11,5,5,61,19,11,7,5,19,107,53,11,5,7,7,137,31,5,23,17,7,5,5,19,13,41,5,5,41,313,163,5,5,11,7,281,17,5,311,31,83,7,5,59,11,71,19,5,7,109,13,5,5,17,271,7,269,5,181,23,409,5,5,13]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 151 (hintAt [5,53,31,79,13,5,13,7,11,23,5,17,109,5,7,5,7,97,5,11,5,7,67,5,73]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 123 (hintAt [5,11,41,19,13,5,13,103,23,7,5,137,7,5,43,5,7,89,5,7,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [8221] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [16381] (bad h) (by decide +kernel),
      stepOf h.r rows 31 (hintAt [41,13,11,5,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 16 (hintAt [181,7,13]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 16 (hintAt [7,5,7]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch0

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch1

private abbrev H (P : Finset ℕ) := Known P [3,5,7,13,103] [19,79]

private def tbl : List (ℕ×ℚ) := [(3,(3204618321/2000000000)),
  (5,(12017318703/10000000000)),
  (7,(6221450827/5000000000)),
  (13,(10887538947/10000000000)),
  (103,(10109857593/10000000000)),
  (823,(10012647423/10000000000)),
  (1279,(2503608063/2500000000)),
  (2557,(2501652119/2500000000)),
  (4111,(5002072763/5000000000)),
  (5113,(2500674147/2500000000)),
  (8191,(5001163817/5000000000)),
  (8221,(10001712611/10000000000)),
  (16381,(5000553323/5000000000)),
  (16447,(10001104197/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(19,0,0),(79,0,0),(11,3,5),(109,11,0),(139,7,13),(199,5,1),(23,3,5),(229,23,0),(349,5,1),(379,19,0),(41,3,5),(409,41,0),(439,11,0),(499,5,1),(31,0,0),(619,31,0),(71,3,5),(709,71,0),(37,19,0),(739,37,0),(769,7,13),(83,3,5),(829,83,0),(43,11,0),(859,43,0),(919,23,0),(101,3,5),(1009,101,0),(1039,13,103),(107,3,5),(1069,107,0),(113,3,5),(1129,113,0),(1249,5,1),(127,0,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,13,103,823,1279,2557,4111,5113,8191,8221,16381,16447] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepOf h.r rows 278 (fun j => [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,17,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,23,2,1,2,3,1,13,2,1,2,3,1,19,2,1,2,3,1,1,2,1,2,3,1,11,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,17,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,19,2,1,2,3,1,29,2,1,2,3,1,23,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,13,2,1,2,3,1,37,2,1,2][j]?.getD 1) [1279] (bad h) (by decide +kernel),
      stepSame h 13 (by decide +kernel),
      stepSame h 103 (by decide +kernel),
      stepOf h.r rows 16 (hintAt [5,1,11]) [823] (bad h) (by decide +kernel),
      stepOf h.r rows 49 (hintAt [5,29,41,109,13,5,11,7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [2557] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [5113] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [8221] (bad h) (by decide +kernel),
      stepOf h.r rows 6 (hintAt [5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [16381] (bad h) (by decide +kernel),
      stepOf h.r rows 5 (hintAt [41]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [181]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [7]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch1

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch2

private abbrev H (P : Finset ℕ) := Known P [3,5,7,13] [19,79,103]

private def tbl : List (ℕ×ℚ) := [(3,(16023741407/10000000000)),
  (5,(2403561211/2000000000)),
  (7,(492648147/400000000)),
  (13,(2155335643/2000000000)),
  (127,(2519912243/2500000000)),
  (1039,(10011731713/10000000000)),
  (1279,(10014838379/10000000000)),
  (1663,(2001383097/2000000000)),
  (2557,(5003507143/5000000000)),
  (4111,(5002275617/5000000000)),
  (5113,(10003102239/10000000000)),
  (8221,(500105911/500000000)),
  (8311,(10002105047/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(19,0,0),(79,0,0),(11,3,5),(109,11,0),(139,7,13),(199,5,1),(23,3,5),(229,23,0),(349,5,1),(379,19,0),(41,3,5),(409,41,0),(439,11,0),(499,5,1),(31,0,0),(619,31,0),(71,3,5),(709,71,0),(37,19,0),(739,37,0),(769,7,13),(83,3,5),(829,83,0),(43,11,0),(859,43,0),(919,23,0),(101,3,5),(1009,101,0),(107,3,5),(1069,107,0),(113,3,5),(1129,113,0),(1249,5,1),(103,0,0),(337,13,1),(17,3,5),(883,17,0),(1117,43,0),(67,17,0),(1741,67,0),(2053,79,0),(2131,41,0),(97,7,1),(2521,97,0),(2677,103,0),(2833,109,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,13,127,1039,1279,1663,2557,4111,5113,8221,8311] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepOf h.r rows 270 (fun j => [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,17,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,23,2,1,2,3,1,13,2,1,2,3,1,19,2,1,2,3,1,1,2,1,2,3,1,11,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,17,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,13,2,1,2,3,1,11,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2,1,2,3,1,19,2,1,2,3,1,29,2,1,2,3,1,23,2,1,2,3,1,1,2,1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,13,2][j]?.getD 1) [1039,1279] (bad h) (by decide +kernel),
      stepSame h 13 (by decide +kernel),
      stepOf h.r rows 223 (hintAt [5,1,7,7,1,5,17,11,11,7,5,1,31,5,1,5,19,7,5,11,5,1,1,17,7,5,1,1,47,11,5,7,1,23,1,5,1]) [1663] (bad h) (by decide +kernel),
      stepOf h.r rows 175 (hintAt [11,5,7,5,13,17,5,37,7,13,31,5,37,5,67,7,5,47,61,29,61,5,7,23,73,97,5,59,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 10 (hintAt [31,1]) [8311] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [2557] (bad h) (by decide +kernel),
      stepOf h.r rows 14 (hintAt [5,53]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [5113] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [8221] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [41]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [11]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch2

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch3

private abbrev H (P : Finset ℕ) := Known P [3,5,7] [13,19]

private def tbl : List (ℕ×ℚ) := [(3,(1022892469/625000000)),
  (5,(3068677407/2500000000)),
  (7,(2871747009/2500000000)),
  (31,(1051467699/1000000000)),
  (61,(5093046667/5000000000)),
  (79,(1022892469/1000000000)),
  (127,(10079621089/10000000000)),
  (157,(10101063131/10000000000)),
  (223,(10051114531/10000000000)),
  (313,(10037132351/10000000000)),
  (487,(5010900753/5000000000)),
  (1783,(10006243483/10000000000)),
  (2503,(10005166961/10000000000)),
  (4111,(10004272681/10000000000)),
  (8221,(2000367947/2000000000)),
  (15583,(10001265027/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(19,0,0),(13,0,0),(97,7,1),(181,13,0),(11,3,5),(307,11,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,31,61,79,127,157,223,313,487,1783,2503,4111,8221,15583] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepOf h.r rows 18 (fun j => [1,2,3,1,1,2,1,2,3,1,7,2,1,2,3,1,1,2][j]?.getD 1) [79] (bad h) (by decide +kernel),
      stepOf h.r rows 57 (hintAt [1,5,1,5,1,1,5,1,5,17]) [223] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [61] (bad h) (by decide +kernel),
      stepOf h.r rows 16 (hintAt [11,1,7]) [487] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [157] (bad h) (by decide +kernel),
      stepOf h.r rows 181 (hintAt [11,5,7,5,13,17,5,37,7,13,31,5,37,5,67,7,5,47,61,29,61,5,7,23,73,97,5,59,5,7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [313] (bad h) (by decide +kernel),
      stepOf h.r rows 15 (hintAt [5,1,7]) [1783] (bad h) (by decide +kernel),
      stepOf h.r rows 13 (hintAt [5,1]) [2503] (bad h) (by decide +kernel),
      stepOf h.r rows 33 (hintAt [7,5,17,5,11,1]) [15583] (bad h) (by decide +kernel),
      stepOf h.r rows 18 (hintAt [5,17,109]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 7 (hintAt [5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [8221] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [41]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [5]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch3

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch4

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,37,127] [31]

private def tbl : List (ℕ×ℚ) := [(3,(4325241949/2500000000)),
  (5,(12975725847/10000000000)),
  (7,(11435538939/10000000000)),
  (19,(1351638109/1250000000)),
  (37,(2568112407/2500000000)),
  (127,(2015842539/2000000000)),
  (1777,(10006096571/10000000000)),
  (4111,(156314347/156250000)),
  (8191,(10002300321/10000000000)),
  (8221,(10001685299/10000000000)),
  (9397,(5001061003/5000000000)),
  (16381,(10001079337/10000000000)),
  (16447,(1250134611/1250000000)),
  (18793,(2500264431/2500000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(13,0,0),(97,7,1),(181,13,0),(223,0,0),(11,3,5),(307,11,0),(31,0,0),(433,31,0),(43,11,0),(601,43,0),(23,3,5),(643,23,0),(727,13,0),(29,3,5),(811,29,0),(61,31,0),(853,61,0),(17,3,5),(67,17,0),(937,67,0),(73,0,0),(1021,73,0),(1063,19,37),(1231,11,0),(53,3,5),(1483,53,0),(1567,7,1),(1693,11,1),(1861,7,1),(71,3,5),(1987,71,0),(151,19,37),(2113,151,0),(41,3,5),(163,41,0),(2281,163,0),(2617,11,0),(211,53,0),(2953,211,0),(3037,7,1),(3121,223,0),(113,3,5),(3163,113,0),(3181,43,0),(4513,61,0),(4957,67,0),(6067,41,0),(7177,97,0),(103,13,0),(7621,103,0),(59,3,5),(8731,59,0),(32257,127,1),(79,5,19),(157,79,0),(39877,157,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,19,37,127,1777,4111,8191,8221,9397,16381,16447,18793] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 19 (by decide +kernel),
      stepOf h.r rows 469 (hintAt [1,5,1,5,1,1,5,1,5,17,1,5,11,13,1,1,5,1,5,1,1,5,1,11,1,1,5,31,29,1,19,5,23,5,11,1,5,1,5,13,1,5,1,17,1,11,5,1,5,19,1,5,13,5,1,23,5,29,31,47,17,5,1,5,37,13,5,11,19,41,1,5,1,5,1,1,5,17]) [1777] (bad h) (by decide +kernel),
      stepSame h 37 (by decide +kernel),
      stepOf h.r rows 255 (hintAt [1,5,11,5,31,7,5,11,43,19,31,5,7,11,1,41,5,13,13,7,1,5,1,5,11,19,5,1,19,17,7,5,1,7,1,11,5,7,67,1,7,5,1]) [9397] (bad h) (by decide +kernel),
      stepOf h.r rows 336 (hintAt [11,5,7,5,13,17,5,37,7,13,31,5,37,5,67,7,5,47,61,29,61,5,7,23,73,97,5,59,5,7,29,5,71,11,103,13,5,7,5,17,73,5,1,7,11,17,5,71,13,37,7,5,1,5,19,11]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 25 (hintAt [11,5,7,7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [8221] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [16381] (bad h) (by decide +kernel),
      stepOf h.r rows 6 (hintAt [41]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [18793] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [181]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [5]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch4

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch5

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,37] [31,127]

private def tbl : List (ℕ×ℚ) := [(3,(2162407731/1250000000)),
  (5,(6487223193/5000000000)),
  (7,(1148749021/1000000000)),
  (19,(2162407731/2000000000)),
  (37,(5135718361/5000000000)),
  (223,(10051553933/10000000000)),
  (1783,(2501670231/2500000000)),
  (4111,(2501177509/2500000000)),
  (8221,(10002276983/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(13,0,0),(97,7,1),(181,13,0),(11,3,5),(307,11,0),(73,0,0),(43,11,0),(3181,43,0),(31,0,0),(61,31,0),(4513,61,0),(17,3,5),(67,17,0),(4957,67,0),(41,3,5),(6067,41,0),(7177,97,0),(103,13,0),(7621,103,0),(59,3,5),(8731,59,0),(127,0,0),(9397,127,0),(151,19,37),(11173,151,0),(79,5,19),(157,79,0),(11617,157,0),(89,3,5),(13171,89,0),(193,97,0),(14281,193,0),(101,3,5),(14947,101,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,19,37,223,1783,4111,8221] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 19 (by decide +kernel),
      stepOf h.r rows 56 (hintAt [1,5,1,5,1,1,5,1,5]) [223] (bad h) (by decide +kernel),
      stepSame h 37 (by decide +kernel),
      stepOf h.r rows 476 (hintAt [1,5,11,5,31,7,5,11,43,19,31,5,7,11,1,41,5,13,13,7,1,5,1,5,11,19,5,1,19,17,7,5,1,7,1,11,5,7,67,1,7,5,1,5,13,29,5,7,5,47,1,5,1,5,7,71,5,11,23,1,59,5,101,17,1,7,5,1,7,13,13,5,7,73,29,7,5,29,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 14 (hintAt [5,1]) [1783] (bad h) (by decide +kernel),
      stepOf h.r rows 11 (hintAt [5,17]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [8221] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [41]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch5

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch6

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19] [31,37]

private def tbl : List (ℕ×ℚ) := [(3,(8482056477/5000000000)),
  (5,(2544616943/2000000000)),
  (7,(1148979817/1000000000)),
  (19,(2120514119/2000000000)),
  (127,(10081834107/10000000000)),
  (151,(2014488413/2000000000)),
  (223,(5026786699/5000000000)),
  (1783,(10008691373/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(13,0,0),(97,7,1),(181,13,0),(11,3,5),(307,11,0),(37,0,0),(31,0,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,127,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,19,127,151,223,1783] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 19 (by decide +kernel),
      stepOf h.r rows 54 (hintAt [1,5,1,5,1,1,5,1,5]) [223] (bad h) (by decide +kernel),
      stepOf h.r rows 15 (hintAt [1,1,5]) [151] (bad h) (by decide +kernel),
      stepOf h.r rows 52 (hintAt [11,5,7,5,13,17,5,37,7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 22 (hintAt [7,17,7,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 11 (hintAt [5,1]) [1783] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [5]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch6

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch7

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,433] [223]

private def tbl : List (ℕ×ℚ) := [(3,(16884109093/10000000000)),
  (5,(12663081819/10000000000)),
  (7,(572925529/500000000)),
  (19,(5276284091/5000000000)),
  (31,(2064543153/2000000000)),
  (433,(10026196757/10000000000)),
  (607,(2506234943/2500000000)),
  (1213,(1251056423/1250000000)),
  (3463,(10003094921/10000000000)),
  (4111,(10003856459/10000000000)),
  (8191,(500101931/500000000)),
  (8221,(5000711807/5000000000)),
  (16381,(2500204417/2500000000)),
  (16447,(5000407609/5000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(37,0,0),(151,0,0),(127,0,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


private theorem step31 : Step tbl P 31 := by
  intro p hp edge least
  have eq := h.r.same (c:=31) hp (h.has 433 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  have := least 7 (by norm_num) (by decide) (by decide) (by decide)
  omega
theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,19,31,433,607,1213,3463,4111,8191,8221,16381,16447] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 19 (by decide +kernel),
      stepSame h 433 (by decide +kernel),
      stepOf h.r rows 43 (hintAt [1,1,5,5,17,1,7]) [607] (bad h) (by decide +kernel),
      step31 h,
      stepOf h.r rows 15 (hintAt [5,1,11]) [3463] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [1213] (bad h) (by decide +kernel),
      stepOf h.r rows 80 (hintAt [5,31,7,17,11,5,19,19,5,7,5,17,7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 28 (hintAt [5,13,7,5,179]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [8221] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [16381] (bad h) (by decide +kernel),
      stepOf h.r rows 12 (hintAt [41,13]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 6 (hintAt [181]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 6 (hintAt [7]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch7

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch8

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31] [223,433]

private def tbl : List (ℕ×ℚ) := [(3,(16884253571/10000000000)),
  (5,(6331595089/5000000000)),
  (7,(5719828787/5000000000)),
  (19,(10552658481/10000000000)),
  (31,(10334603043/10000000000)),
  (607,(2506256389/2500000000)),
  (991,(10011646697/10000000000)),
  (1063,(10009700377/10000000000)),
  (1213,(10008537027/10000000000)),
  (4111,(5001971031/5000000000)),
  (7927,(10001554311/10000000000)),
  (8191,(625132763/625000000)),
  (8221,(2500377299/2500000000)),
  (16381,(2000180649/2000000000)),
  (16447,(2500225199/2500000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(13,0,0),(97,7,1),(181,13,0),(223,0,0),(11,3,5),(307,11,0),(433,0,0),(43,11,0),(601,43,0),(23,3,5),(643,23,0),(727,13,0),(29,3,5),(811,29,0),(61,0,0),(853,61,0),(17,3,5),(67,17,0),(937,67,0),(37,0,0),(73,37,0),(1021,73,0),(1231,11,0),(53,3,5),(1483,53,0),(1567,7,1),(1693,11,1),(127,0,0),(1777,127,0),(1861,7,1),(71,3,5),(1987,71,0),(151,0,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,19,31,607,991,1063,1213,4111,7927,8191,8221,16381,16447] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 19 (by decide +kernel),
      stepOf h.r rows 295 (hintAt [1,5,1,5,1,1,5,1,5,17,1,5,11,13,1,1,5,1,5,1,1,5,1,11,1,1,5,31,29,1,19,5,23,5,11,1,5,1,5,13,1,5,1,17,1,11,5,1,5]) [1063] (bad h) (by decide +kernel),
      stepOf h.r rows 43 (hintAt [1,1,5,5,17,1,7]) [607] (bad h) (by decide +kernel),
      stepOf h.r rows 56 (hintAt [1,13,7,5,5,1,11,29,5]) [991] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [1213] (bad h) (by decide +kernel),
      stepOf h.r rows 13 (hintAt [7,1]) [7927] (bad h) (by decide +kernel),
      stepOf h.r rows 65 (hintAt [5,11,23,7,29,5,31,11,5,13,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 57 (hintAt [5,31,7,17,11,5,19,19,5,7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [8221] (bad h) (by decide +kernel),
      stepOf h.r rows 9 (hintAt [83,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [16381] (bad h) (by decide +kernel),
      stepOf h.r rows 9 (hintAt [41,13]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 5 (hintAt [181]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 5 (hintAt [7]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch8

/- The mandatory small simple prime factors at large dyadic and 257 exponents. -/
namespace OMA.Weight257Strong
open Finset

theorem forced_support {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (no257 : 257∉P) (five : 5∈P) (ha : 32≤a) (he : 32≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    ({3,5,7,19,31,223}:Finset ℕ) ⊆ P := by
  classical
  have rules := buildRules pr no257 five balance
  have m3 := rules.child (c:=3) five (by decide) (by decide) (by decide) (by decide)
  have m7 := OMA.Weight257Forest.seven_mem pr five (by omega) (by omega) balance
  have m5 := five
  have m19 : 19∈P := by
    by_contra n19
    by_cases m13 : 13∈P
    ·
      by_cases m79 : 79∈P
      ·
        apply OMA.Weight257Branch0.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl
          assumption
      ·
        by_cases m103 : 103∈P
        ·
          apply OMA.Weight257Branch1.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
          refine ⟨rules,?_,?_⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl <;> assumption
        ·
          apply OMA.Weight257Branch2.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
          refine ⟨rules,?_,?_⟩
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl|rfl <;> assumption
          · intro q hq
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
            rcases hq with rfl|rfl|rfl <;> assumption
    ·
      apply OMA.Weight257Branch3.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  have m31 : 31∈P := by
    by_contra n31
    by_cases m37 : 37∈P
    ·
      by_cases m127 : 127∈P
      ·
        apply OMA.Weight257Branch4.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl
          assumption
      ·
        apply OMA.Weight257Branch5.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl <;> assumption
    ·
      apply OMA.Weight257Branch6.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  have m223 : 223∈P := by
    by_contra n223
    by_cases m433 : 433∈P
    ·
      apply OMA.Weight257Branch7.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl
        assumption
    ·
      apply OMA.Weight257Branch8.reject (a:=a) (e:=e) (P:=P) _ pr ha he balance
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
  intro q hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
end OMA.Weight257Strong

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch9

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223] [607,991]

private def tbl : List (ℕ×ℚ) := [(3,(8421598861/5000000000)),
  (5,(12632398291/10000000000)),
  (7,(287160727/250000000)),
  (19,(421079943/400000000)),
  (31,(10326788119/10000000000)),
  (223,(2010125089/2000000000)),
  (1783,(10005756581/10000000000)),
  (3967,(1000407599/1000000000)),
  (4111,(80030287/80000000)),
  (7933,(10001554801/10000000000)),
  (8191,(10001968049/10000000000)),
  (8221,(10001353047/10000000000)),
  (16381,(2000149421/2000000000)),
  (16447,(2000148931/2000000000)),
  (19531,(5000324323/5000000000)),
  (63463,(5000147103/5000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(37,0,0),(151,0,0),(607,0,0),(23,3,5),(1747,23,0),(29,3,5),(2203,29,0),(2887,19,1),(79,5,19),(3001,79,0),(47,3,5),(3571,47,0),(53,3,5),(4027,53,0),(59,3,5),(4483,59,0),(139,5,19),(5281,139,0),(5623,37,0),(5737,151,0),(89,3,5),(6763,89,0),(6991,23,0),(97,7,1),(193,97,0),(7333,193,0),(199,5,1),(7561,199,0),(211,53,0),(8017,211,0),(241,11,1),(9157,241,0),(71,3,5),(283,71,0),(10753,283,0),(11551,19,1),(12007,79,0),(83,3,5),(331,83,0),(12577,331,0),(173,3,5),(13147,173,0),(11,3,5),(373,11,0),(14173,373,0),(379,5,19),(14401,379,0),(409,5,19),(15541,409,0),(16111,53,0),(433,7,223),(16453,433,0),(109,5,19),(16567,109,0),(233,3,5),(17707,233,0),(20101,23,1),(269,3,5),(20443,269,0),(22381,19,1),(307,7,223),(613,307,0),(23293,613,0),(631,79,0),(23977,631,0),(317,3,5),(24091,317,0),(661,331,0),(25117,661,0),(347,3,5),(26371,347,0),(26713,19,1),(359,3,5),(27283,359,0),(27967,23,0),(739,5,19),(28081,739,0),(751,47,0),(28537,751,0),(769,5,19),(29221,769,0),(101,3,5),(30703,101,0),(811,7,223),(30817,811,0),(61,0,0),(991,0,0),(2293,37,0),(17,3,5),(67,17,0),(4153,67,0),(127,0,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,19,31,223,1783,3967,4111,7933,8191,8221,16381,16447,19531,63463] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 19 (by decide +kernel),
      stepSame h 223 (by decide +kernel),
      stepOf h.r rows 1623 (hintAt [1,1,5,5,17,1,7,5,13,7,11,17,5,7,23,1,7,5,5,1,7,11,5,5,47,1,1,5,5,11,7,1,5,29,7,1,41,5,17,1,11,7,5,11,31,17,1,5,7,1,1,7,5,5,11,7,13,5,61,1,13,1,5,5,1,11,1,5,5,7,1,47,5,13,37,31,7,5,5,7,1,73,5,7,11,71,13,5,5,17,7,29,5,5,1,11,79,5,11,13,7,1,5,5,7,1,17,5,53,11,1,7,5,5,7,1,89,5,7,61,11,7,5,17,1,7,1,5,5,23,83,11,5,5,13,7,1,5,13,7,17,1,5,5,1,1,7,5,37,29,11,13,5,7,73,1,71,5,5,41,7,53,5,43,11,47,67,5,31,97,7,1,5,5,7,11,1,5,29,1,61,7,5,5,7,37,11,5,7,113,13,17,5,5,11,7,1,5,23,31,41,59,5,13,1,89,43,5,11,7,1,1,5,83,53,17,7,5,5,11,1,23,5,7,107,17,7,5,5,13,7,1,5,67,1,139,29,5,101,1,7,11,5,5,7,1,1,5,5,43,1,7,5,5,79,13,1,5,7,17,59,31,5,11,13,7,97,5,13,1,1]) [19531] (bad h) (by decide +kernel),
      stepOf h.r rows 159 (hintAt [1,13,7,5,5,1,11,29,5,5,17,7,1,37,5,23,7,11,7,5,19,1,1,5,5,7,59]) [3967] (bad h) (by decide +kernel),
      stepOf h.r rows 16 (hintAt [5,1,7]) [1783] (bad h) (by decide +kernel),
      stepOf h.r rows 76 (hintAt [5,17,109,13,151,5,7,19,59,11,5,263,37]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [7933] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [8221] (bad h) (by decide +kernel),
      stepOf h.r rows 9 (hintAt [5,1]) [63463] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [16381] (bad h) (by decide +kernel),
      stepOf h.r rows 18 (hintAt [41,13,11]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 9 (hintAt [181,7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 9 (hintAt [7,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 8 (hintAt [11]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [5]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch9

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch10

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223,607] [3967,4111]

private def tbl : List (ℕ×ℚ) := [(3,(1687094079/1000000000)),
  (5,(1581650699/1250000000)),
  (7,(11479910497/10000000000)),
  (19,(10544337993/10000000000)),
  (31,(10322935753/10000000000)),
  (223,(2511230421/2500000000)),
  (607,(10017121093/10000000000)),
  (8191,(10001909689/10000000000)),
  (16381,(625043047/625000000)),
  (16447,(10000686303/10000000000)),
  (19423,(2500161391/2500000000)),
  (37633,(1000034401/1000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(61,0,0),(991,0,0),(37,19,607),(2293,37,0),(3967,0,0),(17,3,5),(67,17,0),(4153,67,0),(47,3,5),(5827,47,0),(53,3,5),(6571,53,0),(7687,31,1),(127,0,0),(7873,127,0),(71,3,5),(8803,71,0),(79,5,19),(157,79,0),(9733,157,0),(11,3,5),(43,11,0),(10663,43,0),(107,3,5),(13267,107,0),(113,3,5),(14011,113,0),(229,5,19),(14197,229,0),(137,3,5),(16987,137,0),(83,3,5),(331,83,0),(20521,331,0),(167,3,5),(20707,167,0),(23311,47,0),(379,5,19),(23497,379,0),(409,5,19),(25357,409,0),(109,5,19),(27031,109,0),(499,5,1),(30937,499,0),(251,3,5),(31123,251,0),(263,3,5),(32611,263,0),(139,5,19),(34471,139,0),(281,3,5),(34843,281,0),(571,11,0),(35401,571,0),(151,19,607),(37447,151,0),(619,5,19),(38377,619,0),(41,3,5),(163,41,0),(40423,163,0),(173,3,5),(691,173,0),(42841,691,0),(181,7,223),(44887,181,0),(739,5,19),(45817,739,0),(757,379,0),(46933,757,0),(383,3,5),(47491,383,0),(461,3,5),(57163,461,0),(1783,0,0),(313,157,0),(139597,313,0),(337,13,1),(150301,337,0),(349,5,1),(155653,349,0),(373,11,0),(166357,373,0),(457,229,0),(203821,457,0),(487,61,0),(217201,487,0),(222553,499,0),(269,3,5),(239947,269,0),(1213,0,0),(4111,0,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,19,31,223,607,8191,16381,16447,19423,37633] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 19 (by decide +kernel),
      stepSame h 223 (by decide +kernel),
      stepSame h 607 (by decide +kernel),
      stepOf h.r rows 1876 (hintAt [1,13,7,5,5,1,11,29,5,5,17,7,1,37,5,23,7,11,7,5,19,1,1,5,5,7,59,13,11,5,7,1,7,5,5,1,29,53,5,5,13,1,1,5,5,17,7,1,89,5,11,7,1,7,5,41,13,1,19,5,7,11,11,5,5,29,13,7,71,5,103,1,11,23,5,1,1,19,17,5,67,7,13,11,5,59,7,37,7,5,53,1,13,5,5,7,19,43,5,5,7,47,7,5,5,11,11,7,5,5,1,1,17,107,5,19,7,139,13,5,19,7,61,7,5,1,1,11,5,5,7,13,151,5,5,7,1,7,11,5,43,97,23,53,5,1,17,67,47,5,11,7,29,19,5,167,7,13,7,5,11,37,109,17,5,7,1,1,131,5,13,11,7,103,5,1,23,7,41,5,17,29,11,13,5,1,7,1,23,5,1,19,83,7,5,47,13,17,37,5,7,1,1,59,5,181,1,7,5,5,19,23,73,5,5,11,11,1,5,5,107,7,13,5,5,13,11,11,7,5,1,17,79,5,5,7,113,11,97,5,7,1,7,5,5,23,1,179,11,5,101,13,1,5,5,1,7,23,5,5,41,13,59,7,5,17,17,19,29,5,7,109,37,5,5,83,103,7,5,5,23,11,17,151,5,73,19,13,5,5,13,7,11,5,5,163,7,29,7,5,13,41,53,11,5,7,227,1,5,5,197,79,7]) [37633] (bad h) (by decide +kernel),
      stepOf h.r rows 1146 (hintAt [5,1,7,7,11,5,37,11,5,7,5,59,29,5,127,5,13,7,19,29,5,17,67,5,7,5,11,41,167,13,5,7,97,103,71,5,173,11,7,59,5,29,13,37,23,5,47,71,11,149,5,7,7,5,139,5,19,41,5,7,5,137,11,101,193,5,7,23,13,13,5,107,17,7,271,5,109,29,163,179,5,11,13,43,53,5,7,7,5,17,5,137,11,47,7,5,61,31,41,29,5,7,269,11,1,5,17,13,7,241,5,181,1,19,11,5,1,37,5,179,5,7,7,17,1,5,43,191,29,7,5,197,19,13,13,5,7,53,5,41,5,127,157,7,113,5,13,11,5,7,5,19,1,193,37,5,7,7,11,13,5,11,1,83,7,5,1,73,79,11,5,7,13,5,17,5,71,7,7,1,5,331,23,5,7,5,29,47,59,19,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 52 (hintAt [1,5,29,61,43,1,5,17,11]) [19423] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [16381] (bad h) (by decide +kernel),
      stepOf h.r rows 16 (hintAt [181,7,13]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 16 (hintAt [7,5,7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 8 (hintAt [5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 7 (hintAt [5]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch10

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch11

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223,991] [1783]

private def tbl : List (ℕ×ℚ) := [(3,(336862949/200000000)),
  (5,(12632360587/10000000000)),
  (7,(717496451/625000000)),
  (19,(2105393431/2000000000)),
  (31,(322950339/312500000)),
  (223,(5022475157/5000000000)),
  (991,(10011460509/10000000000)),
  (4111,(625234751/625000000)),
  (7927,(1000136831/1000000000)),
  (8191,(2500484549/2500000000)),
  (8221,(2000264639/2000000000)),
  (16381,(1250089657/1250000000)),
  (16447,(5000357403/5000000000)),
  (19531,(10000618797/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(37,0,0),(151,0,0),(607,0,0),(23,3,5),(1747,23,0),(29,3,5),(2203,29,0),(2887,19,1),(79,5,19),(3001,79,0),(47,3,5),(3571,47,0),(53,3,5),(4027,53,0),(59,3,5),(4483,59,0),(139,5,19),(5281,139,0),(5623,37,0),(5737,151,0),(89,3,5),(6763,89,0),(6991,23,0),(97,7,1),(193,97,0),(7333,193,0),(199,5,1),(7561,199,0),(211,53,0),(8017,211,0),(241,11,1),(9157,241,0),(71,3,5),(283,71,0),(10753,283,0),(11551,19,1),(12007,79,0),(83,3,5),(331,83,0),(12577,331,0),(173,3,5),(13147,173,0),(11,3,5),(373,11,0),(14173,373,0),(379,5,19),(14401,379,0),(409,5,19),(15541,409,0),(16111,53,0),(433,7,223),(16453,433,0),(109,5,19),(16567,109,0),(233,3,5),(17707,233,0),(20101,23,1),(269,3,5),(20443,269,0),(22381,19,1),(307,7,223),(613,307,0),(23293,613,0),(631,79,0),(23977,631,0),(317,3,5),(24091,317,0),(661,331,0),(25117,661,0),(347,3,5),(26371,347,0),(26713,19,1),(359,3,5),(27283,359,0),(27967,23,0),(739,5,19),(28081,739,0),(751,47,0),(28537,751,0),(769,5,19),(29221,769,0),(101,3,5),(30703,101,0),(811,7,223),(30817,811,0),(31957,29,1),(1783,0,0),(157,79,0),(313,157,0),(139597,313,0),(337,13,1),(150301,337,0),(349,5,1),(155653,349,0),(166357,373,0),(127,0,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,4111,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,19,31,223,991,4111,7927,8191,8221,16381,16447,19531] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 19 (by decide +kernel),
      stepSame h 223 (by decide +kernel),
      stepOf h.r rows 1702 (hintAt [1,1,5,5,17,1,7,5,13,7,11,17,5,7,23,1,7,5,5,1,7,11,5,5,47,1,1,5,5,11,7,1,5,29,7,1,41,5,17,1,11,7,5,11,31,17,1,5,7,1,1,7,5,5,11,7,13,5,61,1,13,1,5,5,1,11,1,5,5,7,1,47,5,13,37,31,7,5,5,7,1,73,5,7,11,71,13,5,5,17,7,29,5,5,1,11,79,5,11,13,7,1,5,5,7,1,17,5,53,11,1,7,5,5,7,1,89,5,7,61,11,7,5,17,1,7,1,5,5,23,83,11,5,5,13,7,1,5,13,7,17,1,5,5,1,1,7,5,37,29,11,13,5,7,73,1,71,5,5,41,7,53,5,43,11,47,67,5,31,97,7,1,5,5,7,11,1,5,29,1,61,7,5,5,7,37,11,5,7,113,13,17,5,5,11,7,1,5,23,31,41,59,5,13,1,89,43,5,11,7,1,1,5,83,53,17,7,5,5,11,1,23,5,7,107,17,7,5,5,13,7,1,5,67,1,139,29,5,101,1,7,11,5,5,7,1,1,5,5,43,1,7,5,5,79,13,1,5,7,17,59,31,5,11,13,7,97,5,13,1,1,11,5,5,11,7,17,5,5,7,1,13,5,5]) [19531] (bad h) (by decide +kernel),
      stepSame h 991 (by decide +kernel),
      stepOf h.r rows 840 (hintAt [5,1,7,7,11,5,37,11,5,7,5,59,29,5,127,5,13,7,19,29,5,17,67,5,7,5,11,41,167,13,5,7,97,103,71,5,173,11,7,59,5,29,13,37,23,5,47,71,11,149,5,7,7,5,139,5,19,41,5,7,5,137,11,101,193,5,7,23,13,13,5,107,17,7,271,5,109,29,163,179,5,11,13,43,53,5,7,7,5,17,5,137,11,47,7,5,61,31,41,29,5,7,269,11,1,5,17,13,7,241,5,181,1,19,11,5,1,37,5,179,5,7,7,17,1,5,43,191,29,7,5,197,19,13,13,5,7,53,5,41]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 15 (hintAt [7,1,7]) [7927] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [8221] (bad h) (by decide +kernel),
      stepOf h.r rows 24 (hintAt [83,5,7,23]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [16381] (bad h) (by decide +kernel),
      stepOf h.r rows 23 (hintAt [41,13,11,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 12 (hintAt [181,7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 12 (hintAt [7,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 10 (hintAt [11,7]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch11

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257Branch12

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223,991,1783] [4111,8191]

private def tbl : List (ℕ×ℚ) := [(3,(4210786961/2500000000)),
  (5,(12632360883/10000000000)),
  (7,(5743197533/5000000000)),
  (19,(5263483701/5000000000)),
  (31,(1033441109/1000000000)),
  (223,(5025297841/5000000000)),
  (991,(10011460743/10000000000)),
  (1783,(10005726951/10000000000)),
  (7927,(312542767/312500000)),
  (16447,(62504469/62500000)),
  (19531,(10000619031/10000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(37,0,0),(151,0,0),(607,0,0),(23,3,5),(1747,23,0),(29,3,5),(2203,29,0),(2887,19,1),(79,5,19),(3001,79,0),(47,3,5),(3571,47,0),(53,3,5),(4027,53,0),(59,3,5),(4483,59,0),(139,5,19),(5281,139,0),(5623,37,0),(5737,151,0),(89,3,5),(6763,89,0),(6991,23,0),(97,7,1),(193,97,0),(7333,193,0),(199,5,1),(7561,199,0),(211,53,0),(8017,211,0),(241,11,1),(9157,241,0),(71,3,5),(283,71,0),(10753,283,0),(11551,19,1),(12007,79,0),(83,3,5),(331,83,0),(12577,331,0),(173,3,5),(13147,173,0),(11,3,5),(373,11,0),(14173,373,0),(379,5,19),(14401,379,0),(409,5,19),(15541,409,0),(16111,53,0),(433,7,223),(16453,433,0),(109,5,19),(16567,109,0),(233,3,5),(17707,233,0),(20101,23,1),(269,3,5),(20443,269,0),(22381,19,1),(307,7,223),(613,307,0),(23293,613,0),(631,79,0),(23977,631,0),(317,3,5),(24091,317,0),(661,331,0),(25117,661,0),(347,3,5),(26371,347,0),(26713,19,1),(359,3,5),(27283,359,0),(27967,23,0),(739,5,19),(28081,739,0),(751,47,0),(28537,751,0),(769,5,19),(29221,769,0),(101,3,5),(30703,101,0),(811,7,223),(30817,811,0),(31957,29,1),(127,0,0),(4111,0,0),(8191,0,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,19,31,223,991,1783,7927,16447,19531] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 19 (by decide +kernel),
      stepSame h 223 (by decide +kernel),
      stepOf h.r rows 1701 (hintAt [1,1,5,5,17,1,7,5,13,7,11,17,5,7,23,1,7,5,5,1,7,11,5,5,47,1,1,5,5,11,7,1,5,29,7,1,41,5,17,1,11,7,5,11,31,17,1,5,7,1,1,7,5,5,11,7,13,5,61,1,13,1,5,5,1,11,1,5,5,7,1,47,5,13,37,31,7,5,5,7,1,73,5,7,11,71,13,5,5,17,7,29,5,5,1,11,79,5,11,13,7,1,5,5,7,1,17,5,53,11,1,7,5,5,7,1,89,5,7,61,11,7,5,17,1,7,1,5,5,23,83,11,5,5,13,7,1,5,13,7,17,1,5,5,1,1,7,5,37,29,11,13,5,7,73,1,71,5,5,41,7,53,5,43,11,47,67,5,31,97,7,1,5,5,7,11,1,5,29,1,61,7,5,5,7,37,11,5,7,113,13,17,5,5,11,7,1,5,23,31,41,59,5,13,1,89,43,5,11,7,1,1,5,83,53,17,7,5,5,11,1,23,5,7,107,17,7,5,5,13,7,1,5,67,1,139,29,5,101,1,7,11,5,5,7,1,1,5,5,43,1,7,5,5,79,13,1,5,7,17,59,31,5,11,13,7,97,5,13,1,1,11,5,5,11,7,17,5,5,7,1,13,5,5]) [19531] (bad h) (by decide +kernel),
      stepSame h 991 (by decide +kernel),
      stepSame h 1783 (by decide +kernel),
      stepOf h.r rows 15 (hintAt [7,1,7]) [7927] (bad h) (by decide +kernel),
      stepOf h.r rows 95 (hintAt [5,17,109,13,151,5,7,19,59,11,5,263,37,7,43,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 24 (hintAt [83,5,7,23]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 12 (hintAt [7,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 10 (hintAt [11,7]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch12

/- The first further successor choices after the six forced small primes. -/
namespace OMA.Weight257Strong
open Finset

theorem immediate_alternatives {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (no257 : 257∉P) (five : 5∈P) (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    (607∈P ∧ 991∉P ∧ ((3967∈P ∧ 4111∉P) ∨ (3967∉P ∧ 4111∈P))) ∨
    (607∉P ∧ 991∈P ∧ 1783∈P ∧ (4111∈P ∨ 8191∈P)) := by
  classical
  have forced := forced_support pr no257 five ha he bal
  have rules := buildRules pr no257 five bal
  have m3 : 3∈P := forced (by decide)
  have m5 : 5∈P := forced (by decide)
  have m7 : 7∈P := forced (by decide)
  have m19 : 19∈P := forced (by decide)
  have m31 : 31∈P := forced (by decide)
  have m223 : 223∈P := forced (by decide)
  by_cases m607 : 607∈P
  · left
    refine ⟨m607,?_,?_⟩
    · intro m991
      have hi := rules.light ({3,5,7,19,31,223,607,991}:Finset ℕ) (by
        intro q hq
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
      exact (not_le_of_gt hi) (by decide +kernel)
    · by_cases m3967 : 3967∈P
      · left
        refine ⟨m3967,?_⟩
        intro m4111
        have hi := rules.light ({3,5,7,19,31,223,607,3967,4111}:Finset ℕ) (by
          intro q hq
          simp only [Finset.mem_insert,Finset.mem_singleton] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
        exact (not_le_of_gt hi) (by decide +kernel)
      · right
        refine ⟨m3967,?_⟩
        by_contra n4111
        apply OMA.Weight257Branch10.reject (a:=a) (e:=e) (P:=P) _ pr ha he bal
        refine ⟨rules,?_,?_⟩
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
        · intro q hq
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          rcases hq with rfl|rfl <;> assumption
  · right
    have m991 : 991∈P := by
      by_contra n991
      apply OMA.Weight257Branch9.reject (a:=a) (e:=e) (P:=P) _ pr ha he bal
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl <;> assumption
    have m1783 : 1783∈P := by
      by_contra n1783
      apply OMA.Weight257Branch11.reject (a:=a) (e:=e) (P:=P) _ pr ha he bal
      refine ⟨rules,?_,?_⟩
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      · intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with rfl
        assumption
    refine ⟨m607,m991,m1783,?_⟩
    by_contra! none
    obtain ⟨n4111,n8191⟩ := none
    apply OMA.Weight257Branch12.reject (a:=a) (e:=e) (P:=P) _ pr ha he bal
    refine ⟨rules,?_,?_⟩
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;> assumption
end OMA.Weight257Strong

namespace OMA.Weight257Strong
open Finset

/- The first two possible successors are mutually exclusive. -/
theorem one_of_607_991 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (no257 : 257∉P) (five : 5∈P) (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    (607∈P ∧ 991∉P) ∨ (607∉P ∧ 991∈P) := by
  rcases immediate_alternatives pr no257 five ha he bal with h | h
  · exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr ⟨h.1, h.2.1⟩

end OMA.Weight257Strong

/- Restoring the global product from two compatible source equations.
This makes the 257-index sieve available on the fixed-weight companion step. -/
namespace OMA.Weight257Transfer
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (source_unique)

theorem global_of_sources {a e j j' d : ℕ} {X Y : Finset ℕ} (da : d≤a)
    (sum : j+j'=e) (dis : Disjoint X Y)
    (left : (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p))
    (right : (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p)) :
    (2^a+1)*(257^e+1)*(∏p∈X∪Y,(p+1)) = 2^(a+1)*257^e*(∏p∈X∪Y,p) := by
  have exps : (a-d)+(d+1)=a+1 := by omega
  calc
    _ = ((2^a+1)*(∏p∈X,(p+1)))*((257^e+1)*(∏p∈Y,(p+1))) := by rw [prod_union dis]; ring
    _ = (2^(a-d)*2^(d+1))*(257^j*257^j')*((∏p∈X,p)*(∏p∈Y,p)) := by rw [left,right]; ring
    _ = _ := by rw [← pow_add,← pow_add,exps,sum,prod_union dis]

/- The normalized pair of equations alone forces the high power of two in e.
No global unitary-perfect number needs to be supplied as an additional premise. -/
theorem companion_sieve {a e j j' d : ℕ} {X Y : Finset ℕ}
    (ha : a%16=8) (even : Even e) (da : d≤a) (sum : j+j'=e)
    (dis : Disjoint X Y) (five : 5∈X ∨ 5∈Y)
    (xp : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) (yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257)
    (left : (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p))
    (right : (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p)) :
    1024∣e ∧ ¬257∣a ∧ j = 1 + ∑p∈X,(p+1).factorization 257 := by
  have E := global_of_sources da sum dis left right
  have pr (p : ℕ) (hp : p∈X∪Y) : p.Prime ∧ p≠2 := by
    rcases mem_union.mp hp with h|h
    · exact ⟨(xp p h).1,(xp p h).2.1⟩
    · exact ⟨(yp p h).1,(yp p h).2.1⟩
  have m5 := mem_union.mpr five
  have div := Weight257Sieve.thousand_twenty_four pr m5 even E
  have off := Weight257Sieve.seed_has_one_copy pr m5 ha E
  have zero := Nat.factorization_eq_zero_of_not_dvd (fun h => off (dvd_trans h (show a/8 ∣ a from ⟨8,by omega⟩)))
  refine ⟨div,off,?_⟩
  have val := Weight257.weight_formula ha (fun p h => ⟨(xp p h).1,(xp p h).2.2⟩) left
  simpa only [zero,Nat.add_zero] using val

end OMA.Weight257Transfer

/- Eight short intervals for the repeated-257 branch, assuming six prescribed
simple primes.  Each of the two prime sets has its own natural-number source
equation.  A simple prime divisor of a successor must be in the same set.
This groups the prescribed primes into three blocks, each wholly on one side.
The dyadic exponent normalization is the accepted reduction in PR #45660. -/

namespace OMA.Weight257Bands
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index unique_allocation source_unique)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def fixed : Finset ℕ := {3,5,7,19,31,223}

def weight (j : ℕ) : ℚ := (257:ℚ)^j/(2:ℚ)^(257^j : ℕ).log2

def quota (p : ℕ) : ℚ := ((p:ℚ)+1)/(p:ℚ)

def mass (A : Finset ℕ) : ℚ := ∏ p∈A,quota p

def width : ℚ := 131347/131072

def bands : List ℚ :=
  let x : ℚ := 32/19
  let y : ℚ := 256/223
  let z : ℚ := 32/31
  [1,x,y,z,x*y,x*z,y*z,x*y*z]

def Blocks (A : Finset ℕ) : Prop := (5∈A ↔ 3∈A) ∧ (19∈A ↔ 5∈A) ∧ (223∈A ↔ 7∈A)
instance (s : Finset ℕ) : Decidable (Blocks s) := by unfold Blocks; infer_instance

private theorem finite_bands : ∀ A : {A : Finset ℕ // A∈fixed.powerset},
    Blocks A.val → mass A.val ∈ bands := by decide +kernel

set_option maxRecDepth 4096 in
private theorem prime_in_source {X : Finset ℕ} {s i j q r : ℕ}
    (hx : ∀p∈X,p.Prime) (bx : s*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (hq : q∈X) (pr : r.Prime) (r2 : r≠2) (r257 : r≠257) (edge : r∣q+1) : r∈X := by
  have all : r∣s*(∏p∈X,(p+1)) :=
    (edge.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hq)).trans (dvd_mul_left _ _)
  rw [bx] at all
  rcases pr.dvd_mul.mp all with const|member
  · rcases pr.dvd_mul.mp const with t|u
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))).elim
    · exact (r257 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 257)).mp
        (pr.dvd_of_dvd_pow u))).elim
  · obtain ⟨p,hp,hdiv⟩ := pr.prime.exists_mem_finset_dvd member
    exact ((Nat.prime_dvd_prime_iff_eq pr (hx p hp)).mp hdiv) ▸ hp

private theorem source_quota {X : Finset ℕ} {U V : ℕ} (hu : 0<U)
    (pos : ∀p∈X, 0<p) (eq : (U+1)*(∏p∈X,(p+1))=V*(∏p∈X,p)) :
    mass X < (V:ℚ)/(U:ℚ) := by
  have e : ((U:ℚ)+1)*(∏p∈X,((p:ℚ)+1))=(V:ℚ)*(∏p∈X,(p:ℚ)) := by
    have conv := congrArg (fun t : ℕ => (t:ℚ)) eq
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_prod] using conv
  have dpos : 0 < ∏p∈X,(p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have npos : 0 < ∏p∈X,((p:ℚ)+1) := prod_pos (by intros; positivity)
  unfold mass quota
  rw [prod_div_distrib]
  apply (div_lt_div_iff₀ dpos (by exact_mod_cast hu)).mpr
  nlinarith

private theorem quota_mono {A X : Finset ℕ} (sub : A⊆X) (prime : ∀p∈X,p.Prime) :
    mass A ≤ mass X := by
  apply prod_le_prod_of_subset_of_one_le sub
  · intro p _
    unfold quota
    positivity
  · intro p hp _
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p hp).pos
    unfold quota
    rw [le_div_iff₀ pos]
    linarith

/- The six prescribed primes enter in three inseparable groups. The mass
of the fixed portion in X gives the actual lower endpoint of its interval. -/
theorem split_bands {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (xp : ∀p∈X,p.Prime) (yp : ∀p∈Y,p.Prime) (dis : Disjoint X Y)
    (support : fixed ⊆ X∪Y)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (by' : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p))
    (hi : i+i'=a+1) (hj : j+j'=e) :
    let A := fixed ∩ X
    Blocks A ∧ mass A∈bands ∧ mass A<weight j ∧ weight j < mass A*width := by
  classical
  let A := fixed ∩ X
  let B := fixed\A
  have af : A⊆fixed := inter_subset_left
  have ax : A⊆X := inter_subset_right
  have bys : B⊆Y := by
    intro p hp
    obtain ⟨pf,na⟩ := mem_sdiff.mp hp
    rcases mem_union.mp (support pf) with h|h
    · exact (na (mem_inter.mpr ⟨pf,h⟩)).elim
    · exact h
  have same (q r : ℕ) (qf : q∈fixed) (rf : r∈fixed) (rp : r.Prime)
      (r2 : r≠2) (r257 : r≠257) (edge : r∣q+1) : q∈A ↔ r∈A := by
    constructor
    · exact fun h => mem_inter.mpr ⟨rf,prime_in_source xp bx (ax h) rp r2 r257 edge⟩
    · intro hr
      rcases mem_union.mp (support qf) with qx|qy
      · exact mem_inter.mpr ⟨qf,qx⟩
      · exact (disjoint_left.mp dis (ax hr) (prime_in_source yp by' qy rp r2 r257 edge)).elim
  have blocks : Blocks A := ⟨same 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    same 19 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    same 223 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have list := finite_bands ⟨A,mem_powerset.mpr af⟩ blocks
  have xquota := source_quota (U:=2^a) (by positivity) (fun p hp => (xp p hp).pos) bx
  have yquota := source_quota (U:=257^e) (by positivity) (fun p hp => (yp p hp).pos) by'
  obtain ⟨dle,ei,ei'⟩ := dyadic_index (fun p hp => (xp p hp).pos)
    (fun p hp => (yp p hp).pos) bx by' hi hj
  have aeq : a=i+(257^j).log2 := by omega
  have xscale : (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ) = weight j := by
    rw [aeq]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  have yscale : (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ) = 2/weight j := by
    rw [← hj,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp
  rw [xscale] at xquota
  rw [yscale] at yquota
  have wpos : 0<weight j := by unfold weight; positivity
  have mpos : 0 < mass A := by
    apply prod_pos
    intro p hp
    have pos : (0:ℚ)<p := by exact_mod_cast (xp p (ax hp)).pos
    unfold quota
    positivity
  have whole : mass B * mass A = (262144/131347 : ℚ) := calc
    _ = mass fixed := prod_sdiff af
    _ = _ := by decide +kernel
  have upper : mass B * weight j < 2 :=
    (lt_div_iff₀ wpos).mp ((quota_mono bys yp).trans_lt yquota)
  have all : (262144/131347:ℚ)*weight j < 2*mass A := by
    rw [← whole]
    nlinarith [mul_lt_mul_of_pos_right upper mpos]
  exact ⟨blocks,list,(quota_mono ax xp).trans_lt xquota,by unfold width; linarith⟩

private def Cases (j : ℕ) (L : ℚ) : Prop :=
  (j=44 ∧ L=8192/6913) ∨ (j=134 ∧ L=32/19) ∨ (j=142 ∧ L=1024/589)

private instance (j L) : Decidable (Cases j L) := by unfold Cases; infer_instance

private theorem checked_indices : ∀ v : Fin 178, ∀ L : {x : ℚ // x∈bands.toFinset},
    L.val<weight v.val → weight v.val<L.val*width → Cases v.val L.val := by
  decide +kernel

/- The admissible intervals below the first new dyadic block leave only
three indices. Each has a unique weight from the eight listed endpoints. -/
theorem small_indices {j : ℕ} (hj : j<178) {L : ℚ} (lst : L∈bands)
    (lo : L<weight j) (hi : weight j<L*width) :
    (j=44 ∧ L=8192/6913) ∨ (j=134 ∧ L=32/19) ∨ (j=142 ∧ L=1024/589) :=
  checked_indices ⟨j,hj⟩ ⟨L,List.mem_toFinset.mpr lst⟩ lo hi

private def Allocation (j : ℕ) (A : Finset ℕ) : Prop :=
  (j=44 ∧ A={7,31,223}) ∨ (j=134 ∧ A={3,5,19}) ∨ (j=142 ∧ A={3,5,19,31})

private instance (j A) : Decidable (Allocation j A) := by unfold Allocation; infer_instance

private theorem unique_endpoints : ∀ A : {A : Finset ℕ // A∈fixed.powerset},
    Blocks A.val →
      (mass A.val=8192/6913 → Allocation 44 A.val) ∧
      (mass A.val=32/19 → Allocation 134 A.val) ∧
      (mass A.val=1024/589 → Allocation 142 A.val) := by decide +kernel

/- Exact distribution of the six fixed primes below weight 178. -/
set_option maxRecDepth 20000 in
theorem split_small {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (xp : ∀p∈X,p.Prime) (yp : ∀p∈Y,p.Prime) (dis : Disjoint X Y)
    (support : fixed ⊆ X∪Y)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (by' : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p))
    (hi : i+i'=a+1) (hj : j+j'=e) (lt : j<178) :
    let A := fixed∩X
    (j=44 ∧ A={7,31,223}) ∨ (j=134 ∧ A={3,5,19}) ∨
      (j=142 ∧ A={3,5,19,31}) := by
  obtain ⟨blocks,list,lo,up⟩ := split_bands xp yp dis support bx by' hi hj
  have eqs := unique_endpoints ⟨fixed∩X,mem_powerset.mpr inter_subset_left⟩ blocks
  rcases small_indices lt list lo up with ⟨rfl,eq⟩|⟨rfl,eq⟩|⟨rfl,eq⟩
  · exact eqs.1 eq
  · exact eqs.2.1 eq
  · exact eqs.2.2 eq

/- The first index after this table lies in the open interval with endpoint one. -/
/- Transfer to an arbitrary proposed first source. The existence and uniqueness
in #45660 reconstruct its compatible odd source. -/
set_option maxRecDepth 20000 in
theorem global_bands {a e i j : ℕ} {P X : Finset ℕ}
    (prime : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (support : fixed⊆P) (hx : X⊆P)
    (bx : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    let A := fixed∩X
    Blocks A ∧ mass A∈bands ∧ mass A<weight j ∧ weight j < mass A*width ∧
      (j<178 → (j=44 ∧ A={7,31,223}) ∨ (j=134 ∧ A={3,5,19}) ∨
        (j=142 ∧ A={3,5,19,31})) := by
  classical
  obtain ⟨Z,hz,i0,j0,i1,j1,bz,by',hi,hj,_⟩ := unique_allocation prime global
  obtain ⟨ex,ei,ej⟩ := source_unique (fun p hp => prime p (hx hp)) (fun p hp => prime p (hz hp)) bx bz
  subst Z
  subst i0
  subst j0
  have cover : fixed⊆X∪(P\X) := by
    intro p hp
    by_cases h : p∈X
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨support hp,h⟩)
  have dis : Disjoint X (P\X) := disjoint_left.mpr (fun _ hx' hy => (mem_sdiff.mp hy).2 hx')
  have px (p : ℕ) (hp : p∈X) := (prime p (hx hp)).1
  have py (p : ℕ) (hp : p∈P\X) := (prime p (mem_sdiff.mp hp).1).1
  obtain ⟨groups,list,lower,upper⟩ := split_bands px py dis cover bx by' hi hj
  exact ⟨groups,list,lower,upper,split_small px py dis cover bx by' hi hj⟩

/- Original unitary-perfect-number form. Only the six-prime inclusion is
needed in addition to the first-source hypotheses for the repeated prime 257. -/
/- The interval restriction supplies absolute lower bounds on both original
exponents, even when no upper bound on the split weight is available. -/
end OMA.Weight257Bands

/- Source-by-source abundancy bounds for the three small indices.
A prime and an ordinary prime divisor of its successor belong to the same
source. Using 19 | 608 and 31 | 992 determines the side of each of 607
and 991 and rules out two of the three small weights. -/

namespace OMA.Weight257SmallCases
open Finset Weight257Bands
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

set_option maxRecDepth 4096 in
theorem child {X : Finset ℕ} {s i j q r : ℕ}
    (hx : ∀p∈X,p.Prime) (bx : s*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (hq : q∈X) (pr : r.Prime) (r2 : r≠2) (r257 : r≠257) (edge : r∣q+1) : r∈X := by
  have all : r∣s*(∏p∈X,(p+1)) :=
    (edge.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hq)).trans (dvd_mul_left _ _)
  rw [bx] at all
  rcases pr.dvd_mul.mp all with const|member
  · rcases pr.dvd_mul.mp const with t|u
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))).elim
    · exact (r257 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 257)).mp
        (pr.dvd_of_dvd_pow u))).elim
  · obtain ⟨p,hp,hdiv⟩ := pr.prime.exists_mem_finset_dvd member
    exact ((Nat.prime_dvd_prime_iff_eq pr (hx p hp)).mp hdiv) ▸ hp

private theorem source_quota {X : Finset ℕ} {U V : ℕ} (hu : 0<U)
    (pos : ∀p∈X, 0<p) (eq : (U+1)*(∏p∈X,(p+1))=V*(∏p∈X,p)) :
    mass X < (V:ℚ)/(U:ℚ) := by
  have e : ((U:ℚ)+1)*(∏p∈X,((p:ℚ)+1))=(V:ℚ)*(∏p∈X,(p:ℚ)) := by
    have conv := congrArg (fun t : ℕ => (t:ℚ)) eq
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_prod] using conv
  have dpos : 0 < ∏p∈X,(p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have npos : 0 < ∏p∈X,((p:ℚ)+1) := prod_pos (by intros; positivity)
  unfold mass quota
  rw [prod_div_distrib]
  apply (div_lt_div_iff₀ dpos (by exact_mod_cast hu)).mpr
  nlinarith

theorem monotone {A X : Finset ℕ} (sub : A⊆X) (prime : ∀p∈X,p.Prime) :
    mass A ≤ mass X := by
  apply prod_le_prod_of_subset_of_one_le sub
  · intro p _
    unfold quota
    positivity
  · intro p hp _
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p hp).pos
    unfold quota
    rw [le_div_iff₀ pos]
    linarith

def Fits (A : Finset ℕ) (p c j : ℕ) : Prop :=
  (c∈A → mass (insert p A) < weight j) ∧
  (c∉A → mass (insert p (fixed\A)) * weight j < 2)
instance (A p c j) : Decidable (Fits A p c j) := by unfold Fits; infer_instance

structure Sources (a e i j i' j' : ℕ) (X Y : Finset ℕ) : Prop where
  xp : ∀p∈X,p.Prime
  yp : ∀p∈Y,p.Prime
  dis : Disjoint X Y
  supp : fixed⊆X∪Y
  left : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)
  right : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p)
  two : i+i'=a+1
  odd : j+j'=e

theorem source_caps {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (∀A⊆X,mass A < weight j) ∧ (∀B⊆Y,mass B*weight j < 2) := by
  have xl := source_quota (U:=2^a) (by positivity) (fun p hp => (s.xp p hp).pos) s.left
  have yl := source_quota (U:=257^e) (by positivity) (fun p hp => (s.yp p hp).pos) s.right
  obtain ⟨dl,ei,ei'⟩ := dyadic_index (fun p hp => (s.xp p hp).pos)
    (fun p hp => (s.yp p hp).pos) s.left s.right s.two s.odd
  have ae : a=i+(257^j).log2 := by omega
  have xs : (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ)=weight j := by
    rw [ae]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  have ys : (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ)=2/weight j := by
    rw [← s.odd,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp
  rw [xs] at xl
  rw [ys] at yl
  have wp : 0 < weight j := by unfold weight; positivity
  exact ⟨fun _ h => (monotone h s.xp).trans_lt xl,
    fun _ h => (lt_div_iff₀ wp).mp ((monotone h s.yp).trans_lt yl)⟩

set_option maxRecDepth 20000 in
theorem same_side {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (pc : c.Prime) (c2 : c≠2) (cz : c≠257) (ed : c∣p+1) : p∈X ↔ c∈X := by
  constructor
  · exact fun m => child s.xp s.left m pc c2 cz ed
  · intro cx
    rcases mem_union.mp hp with m|m
    · exact m
    · exact (disjoint_left.mp s.dis cx (child s.yp s.right m pc c2 cz ed)).elim

/- Of the three weights below 178 only 44 can accommodate either next
prime. It forces 991 into the dyadic side. -/
end OMA.Weight257SmallCases

/- Removing the known simple primes in the repeated-257 branch.
All equalities are identities of natural numbers. The only known-prime
input is the inclusion of {3,5,7,19,31,223} in the simple support. -/

namespace OMA.Weight257Residual
open Finset Weight257Bands

def coefficients : Finset (ℕ × ℕ) :=
  {(0,1),(5,19),(8,223),(5,31),(13,19*223),(10,19*31),(13,223*31),(18,131347)}

private theorem fixed_ratio :
    131347*(∏p∈fixed,(p+1))=2^18*(∏p∈fixed,p) := by decide +kernel

private theorem finite_ratios : ∀ A : {S : Finset ℕ // S∈fixed.powerset},
    Blocks A.val → ∃ w∈coefficients,
      w.2*(∏p∈A.val,(p+1))=2^w.1*(∏p∈A.val,p) := by decide +kernel

private theorem clear {A P : Finset ℕ} (sub : A⊆P) {u v : ℕ}
    (coeff : v*(∏p∈A,(p+1))=2^u*(∏p∈A,p)) :
    (2^u*(∏p∈P\A,(p+1)))*(∏p∈A,p)=v*(∏p∈P,(p+1)) := by
  rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub]
  calc
    _ = (2^u*(∏p∈A,p))*(∏p∈P\A,(p+1)) := by ring
    _ = (v*(∏p∈A,(p+1)))*(∏p∈P\A,(p+1)) := by rw [coeff]
    _ = _ := by ring

/- Cancel any subcollection with known numerator/denominator ratio. -/
theorem strip {A P : Finset ℕ} {N D u v : ℕ} (sub : A⊆P)
    (positive : ∀p∈A,0<p)
    (bal : N*(∏p∈P,(p+1))=D*(∏p∈P,p))
    (coeff : v*(∏p∈A,(p+1))=2^u*(∏p∈A,p)) :
    N*2^u*(∏p∈P\A,(p+1))=D*v*(∏p∈P\A,p) := by
  apply Nat.eq_of_mul_eq_mul_right (prod_pos positive)
  calc
    _ = N*((2^u*(∏p∈P\A,(p+1)))*(∏p∈A,p)) := by ring
    _ = v*(N*(∏p∈P,(p+1))) := by rw [clear sub coeff]; ring
    _ = v*(D*(∏p∈P,p)) := by rw [bal]
    _ = _ := by rw [← prod_sdiff (f:=fun p : ℕ => p) sub]; ring

/- The known six-prime factor leaves numerator 2^18 and denominator 131347. -/
theorem global_residual {a e : ℕ} {P : Finset ℕ} (support : fixed⊆P)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    (2^a+1)*(257^e+1)*2^18*(∏p∈P\fixed,(p+1)) =
      2^(a+1)*257^e*131347*(∏p∈P\fixed,p) := by
  have hp : ∀p∈fixed,0<p := by decide +kernel
  exact strip support hp global fixed_ratio

private theorem erase_fixed (X : Finset ℕ) : X\(fixed∩X)=X\fixed := by
  ext p
  simp only [mem_sdiff,mem_inter]
  tauto

/- Removing the fixed primes preserves the 257-adic budget exactly. -/
theorem same_valuation (X : Finset ℕ) :
    (∑p∈X,(p+1).factorization 257)=∑p∈X\fixed,(p+1).factorization 257 := by
  let A := fixed∩X
  have sub : A⊆X := inter_subset_right
  have each : ∀ p∈fixed, (p+1).factorization 257=0 := by decide +kernel
  have zero : (∑p∈A,(p+1).factorization 257)=0 :=
    sum_eq_zero fun p hp => each p (mem_inter.mp hp).1
  have split := sum_sdiff sub (f:=fun p : ℕ => (p+1).factorization 257)
  rw [zero,add_zero] at split
  simpa only [A,erase_fixed] using split.symm

/- The first source has eight possible reduced coefficients, according to
which three blocks it contains. -/
theorem source_residual {a i j : ℕ} {X : Finset ℕ}
    (source : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (groups : Blocks (fixed∩X)) :
    ∃ w∈coefficients,
      (2^a+1)*2^w.1*(∏p∈X\fixed,(p+1))=2^i*257^j*w.2*(∏p∈X\fixed,p) := by
  let A := fixed∩X
  have af : A⊆fixed := inter_subset_left
  have ax : A⊆X := inter_subset_right
  obtain ⟨w,mem,equ⟩ := finite_ratios ⟨A,mem_powerset.mpr af⟩ groups
  have hp : ∀p∈fixed,0<p := by decide +kernel
  have res := strip ax (fun p h => hp p (af h)) source equ
  exact ⟨w,mem,by simpa only [A,erase_fixed] using res⟩

/- Positivity of both source corrections puts the product of shifted
primes strictly below twice the product of the primes. -/
theorem below_two {U V : ℕ} {P : Finset ℕ}
    (bal : (U+1)*(V+1)*(∏p∈P,(p+1))=2*U*V*(∏p∈P,p)) :
    (∏p∈P,(p+1)) < 2*(∏p∈P,p) := by
  have inc : U*V < (U+1)*(V+1) := by nlinarith
  have npos : 0 < ∏p∈P,(p+1) := prod_pos (fun p _ => Nat.succ_pos p)
  apply Nat.lt_of_mul_lt_mul_left (a:=U*V)
  calc
    (U*V)*(∏p∈P,(p+1)) < (U+1)*(V+1)*(∏p∈P,(p+1)) := Nat.mul_lt_mul_of_pos_right inc npos
    _ = _ := bal.trans (by ring)

/- The strict mass inequality alone excludes every residual value below 477. -/
theorem lower_of_mass {P : Finset ℕ} (support : fixed⊆P)
    (below : (∏p∈P,(p+1)) < 2*(∏p∈P,p)) {r : ℕ} (hr : r∈P\fixed) : 477≤r := by
  let R := P\fixed
  have haveR : r∈R := hr
  have residual : 2^18*(∏p∈R,(p+1)) < 2*131347*(∏p∈R,p) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=∏p∈fixed,p)
    calc
      (2^18*(∏p∈R,(p+1)))*(∏p∈fixed,p) = 131347*(∏p∈P,(p+1)) := clear support fixed_ratio
      _ < 131347*(2*(∏p∈P,p)) := Nat.mul_lt_mul_of_pos_left below (by decide)
      _ = (2*131347*(∏p∈R,p))*(∏p∈fixed,p) := by
        rw [←prod_sdiff (f:=fun p : ℕ => p) support]
        ring
  have tail : (∏p∈R.erase r,p) ≤ ∏p∈R.erase r,(p+1) := prod_le_prod' fun p _ => Nat.le_succ p
  have isolate :
      (2^18*(r+1))*(∏p∈R.erase r,p)<(2*131347*r)*(∏p∈R.erase r,p) := calc
    _ ≤ (2^18*(r+1))*(∏p∈R.erase r,(p+1)) := Nat.mul_le_mul_left _ tail
    _ = 2^18*(∏p∈R,(p+1)) := by rw [←mul_prod_erase R (fun p : ℕ => p+1) haveR]; ring
    _ < 2*131347*(∏p∈R,p) := residual
    _ = _ := by rw [←mul_prod_erase R (fun p : ℕ => p) haveR]; ring
  have final := Nat.lt_of_mul_lt_mul_right isolate
  norm_num at final
  omega

/- All consequences directly for the global 257 balance and any proposed
first source over X. The companion is reconstructed by uniqueness. -/
set_option maxRecDepth 20000 in
theorem residual_system {a e i j : ℕ} {P X : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) (support : fixed⊆P) (sub : X⊆P)
    (global : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (source : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)) :
    let R := P\fixed
    let U := X\fixed
    (2^a+1)*(257^e+1)*2^18*(∏p∈R,(p+1)) = 2^(a+1)*257^e*131347*(∏p∈R,p) ∧
      (∃ w∈coefficients,
        (2^a+1)*2^w.1*(∏p∈U,(p+1))=2^i*257^j*w.2*(∏p∈U,p)) ∧
      (∑p∈X,(p+1).factorization 257)=(∑p∈U,(p+1).factorization 257) ∧
      (∀ r∈R,477≤r) := by
  have blocks := (global_bands pr global support sub source).1
  have initial : (∏p∈P,(p+1)) < 2*(∏p∈P,p) := by
    apply below_two (U:=2^a) (V:=257^e)
    rw [pow_succ] at global
    convert global using 1
    ring
  exact ⟨global_residual support global,source_residual source blocks,same_valuation X,
    fun _ hr => lower_of_mass support initial hr⟩

/- Within the first weight range, the reduced coefficient is determined
by the 257-exponent. -/
end OMA.Weight257Residual

namespace OMA.Weight257AfterSix
open Finset OMA.Weight257Bands
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private def witnesses : List ℕ := [11,17,61,131,137,271]
private theorem small_table : ∀n : Fin 607, 477≤n.val → n.val.Prime →
    ¬3∣n.val+1 → ¬5∣n.val+1 → ¬7∣n.val+1 →
    ∃ c∈witnesses, c∣n.val+1 := by decide +kernel

private theorem admissible : ∀ c∈witnesses,
    c.Prime ∧ c≠2 ∧ c∉({257}:Finset ℕ) ∧ c∉fixed ∧ c<477 := by decide +kernel

/- Once 3,5,7,19,31,223 have been removed, the next prime is at least
607. The three consumed ordinary factors cannot be used a second time. -/
theorem residual_primes {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) (core : fixed⊆P)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (floor : ∀r∈P\fixed,477≤r) :
    ∀r∈P\fixed,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1 := by
  have hK : ∀c : ℕ, c.Prime → c∣257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨child,_,unique,_⟩ := facts (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) hK bal
  intro r hr
  obtain ⟨rp,rf⟩ := mem_sdiff.mp hr
  have used (c s : ℕ) (cp : c.Prime) (c2 : c≠2) (cz : c∉({257}:Finset ℕ))
      (sf : s∈fixed) (cs : c∣s+1) : ¬c∣r+1 := by
    intro dv
    have eq := unique c cp c2 cz r rp s (core sf) dv cs
    exact rf (eq ▸ sf)
  have no3 := used 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have no5 := used 5 19 (by decide) (by decide) (by decide) (by decide) (by decide)
  have no7 := used 7 223 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_,(pr r rp).1,no3,no5,no7⟩
  by_contra! small
  obtain ⟨c,yes,dv⟩ := small_table ⟨r,small⟩ (floor r hr) (pr r rp).1 no3 no5 no7
  obtain ⟨cp,c2,cz,out,below⟩ := admissible c yes
  exact (Nat.not_le_of_lt below) (floor c (mem_sdiff.mpr ⟨child c cp c2 cz r rp dv,out⟩))

end OMA.Weight257AfterSix

/- Complementary coefficient pairs for the two prime sources of #45660. -/
namespace OMA.Weight257Paired
open Finset Weight257Bands Weight257Residual Weight257SmallCases

/- Both equations after removing the same finite support. -/
def Reduced (T X Y : Finset ℕ) (r z a e i j i' j' : ℕ) (w : ℕ×ℕ) : Prop :=
  (2^a+1)*2^w.1*(∏p∈X\T,(p+1))=2^i*257^j*w.2*(∏p∈X\T,p) ∧
  (257^e+1)*2^(r-w.1)*(∏p∈Y\T,(p+1))=2^i'*257^j'*(z/w.2)*(∏p∈Y\T,p)

/- The proof data for the two ratios on the finite removed support. -/
def Ratios (T A : Finset ℕ) (r z : ℕ) (w : ℕ×ℕ) : Prop :=
  w.1≤r ∧ w.2∣z ∧ w.2*(∏p∈A,(p+1))=2^w.1*(∏p∈A,p) ∧
  (z/w.2)*(∏p∈T\A,(p+1))=2^(r-w.1)*(∏p∈T\A,p)

instance (T A r z w) : Decidable (Ratios T A r z w) := by unfold Ratios; infer_instance

theorem strip_both {T X Y : Finset ℕ} {a e i j i' j' r z : ℕ} {w : ℕ×ℕ}
    (xp : ∀p∈X,p.Prime) (yp : ∀p∈Y,p.Prime) (dis : Disjoint X Y)
    (sub : T⊆X∪Y) (balX : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (balY : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p))
    (rat : Ratios T (T∩X) r z w) : Reduced T X Y r z a e i j i' j' w := by
  have part : T\(T∩X)=T∩Y := by
    ext p
    constructor
    · intro h
      obtain ⟨t,rest⟩ := mem_sdiff.mp h
      exact mem_inter.mpr ⟨t,(mem_union.mp (sub t)).resolve_left (fun x => rest (mem_inter.mpr ⟨t,x⟩))⟩
    · intro h
      obtain ⟨t,y⟩ := mem_inter.mp h
      exact mem_sdiff.mpr ⟨t,fun x => disjoint_left.mp dis (mem_inter.mp x).2 y⟩
  have erase (S : Finset ℕ) : S\(T∩S)=S\T := by ext p; simp only [mem_sdiff,mem_inter]; tauto
  obtain ⟨_,_,x,y⟩ := rat
  rw [part] at y
  have left := strip (show T∩X⊆X from inter_subset_right)
    (fun p h => (xp p (mem_inter.mp h).2).pos) balX x
  have right := strip (show T∩Y⊆Y from inter_subset_right)
    (fun p h => (yp p (mem_inter.mp h).2).pos) balY y
  exact ⟨by simpa only [erase] using left, by simpa only [erase] using right⟩

theorem from_sources {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (ha : 32≤a) (he : 32≤e) (five : 5∈X ∨ 5∈Y)
    (xp : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) (yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257)
    (dis : Disjoint X Y) (hi : i+i'=a+1) (hj : j+j'=e)
    (balX : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (balY : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p)) :
    Sources a e i j i' j' X Y ∧
    (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) := by
  have full : (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) := calc
    _ = ((2^a+1)*(∏p∈X,(p+1)))*((257^e+1)*(∏p∈Y,(p+1))) := by rw [prod_union dis]; ring
    _ = (2^i*2^i')*(257^j*257^j')*((∏p∈X,p)*(∏p∈Y,p)) := by rw [balX,balY]; ring
    _ = _ := by rw [←pow_add,←pow_add,hi,hj,prod_union dis]
  have pr (p : ℕ) (h : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 := (mem_union.mp h).elim (xp p) (yp p)
  have supp := Weight257Strong.forced_support (fun p h => ⟨(pr p h).1,(pr p h).2.1⟩)
    (fun h => (pr 257 h).2.2 rfl) (mem_union.mpr five) ha he full
  exact ⟨⟨fun p hp => (xp p hp).1,fun p hp => (yp p hp).1,dis,supp,balX,balY,hi,hj⟩,full⟩

/- Eight complementary coefficient pairs follow from the two raw source equations. -/
end OMA.Weight257Paired

/- Removing the next mandatory primes along with the six-prime support.
The 607 branch has three blocks of ratios 2^10/607, 2^8/223 and 2^5/31.
The other branch has 2^5/19, 2^11/1783 and 2^10/991. -/
namespace OMA.Weight257Paired
open Finset Weight257Bands Weight257Residual Weight257SmallCases

def group607 : Finset ℕ := insert 607 fixed
def group991 : Finset ℕ := insert 1783 (insert 991 fixed)

def choices (h k l s t v : ℕ) : Finset (ℕ×ℕ) :=
  {(0,1),(h,s),(k,t),(l,v),(h+k,s*t),(h+l,s*v),(k+l,t*v),(h+k+l,s*t*v)}

def choices607 := choices 10 8 5 607 223 31
def choices991 := choices 5 11 10 19 1783 991

private theorem finite607 : ∀ A : {S : Finset ℕ // S∈group607.powerset},
    Blocks A.val → (607∈A.val ↔ 19∈A.val) →
    ∃ w∈choices607, (23-w.1,4196191/w.2)∈choices607 ∧
      Ratios group607 A.val 23 4196191 w := by decide +kernel

private theorem finite991 : ∀ A : {S : Finset ℕ // S∈group991.powerset},
    Blocks A.val → (991∈A.val ↔ 31∈A.val) → (1783∈A.val ↔ 223∈A.val) →
    ∃ w∈choices991, (26-w.1,33572107/w.2)∈choices991 ∧
      Ratios group991 A.val 26 33572107 w := by decide +kernel

private theorem edge {T X Y : Finset ℕ} {a e i j i' j' p c : ℕ}
    (s : Sources a e i j i' j' X Y) (sub : T⊆X∪Y) (pt : p∈T) (ct : c∈T)
    (prime : c.Prime) (two : c≠2) (odd : c≠257) (div : c∣p+1) :
    p∈T∩X ↔ c∈T∩X := by
  simpa only [mem_inter,pt,ct,true_and] using same_side s (sub pt) prime two odd div

private theorem core {T X Y : Finset ℕ} {a e i j i' j' : ℕ}
    (s : Sources a e i j i' j' X Y) (sub : T⊆X∪Y) (incl : fixed⊆T) : Blocks (T∩X) :=
  ⟨edge s sub (incl (by decide)) (incl (by decide)) (by decide) (by decide) (by decide) (by decide),
   edge s sub (incl (by decide)) (incl (by decide)) (by decide) (by decide) (by decide) (by decide),
   edge s sub (incl (by decide)) (incl (by decide)) (by decide) (by decide) (by decide) (by decide)⟩

/- A branch records both source equations, the exact complementary
coefficients, and the unchanged two 257-adic budgets. -/
def BranchPair (T X Y : Finset ℕ) (C : Finset (ℕ×ℕ)) (r z a e i j i' j' : ℕ) : Prop :=
  T⊆X∪Y ∧ (∃ w∈C, (r-w.1,z/w.2)∈C ∧ w.1≤r ∧ w.2∣z ∧
    Reduced T X Y r z a e i j i' j' w) ∧
  (∑p∈X,(p+1).factorization 257)=∑p∈X\T,(p+1).factorization 257 ∧
  (∑p∈Y,(p+1).factorization 257)=∑p∈Y\T,(p+1).factorization 257

private theorem same_cost {S T : Finset ℕ} (zero : ∀p∈T,(p+1).factorization 257=0) :
    (∑p∈S,(p+1).factorization 257)=∑p∈S\T,(p+1).factorization 257 := by
  have e : S\(T∩S)=S\T := by ext p; simp only [mem_sdiff,mem_inter]; tauto
  have h : (∑p∈T∩S,(p+1).factorization 257)=0 := sum_eq_zero (fun p hp => zero p (mem_inter.mp hp).1)
  have t := sum_sdiff (show T∩S⊆S from inter_subset_right) (f:=fun p : ℕ => (p+1).factorization 257)
  simpa only [e,h,add_zero] using t.symm

private theorem build_pair {T X Y : Finset ℕ} {a e i j i' j' r z : ℕ} {C : Finset (ℕ×ℕ)}
    (s : Sources a e i j i' j' X Y) (sub : T⊆X∪Y) (zero : ∀p∈T,(p+1).factorization 257=0)
    (table : ∃w∈C,(r-w.1,z/w.2)∈C ∧ Ratios T (T∩X) r z w) :
    BranchPair T X Y C r z a e i j i' j' := by
  obtain ⟨w,mem,comp,rat⟩ := table
  exact ⟨sub,⟨w,mem,comp,rat.1,rat.2.1,strip_both s.xp s.yp s.dis sub s.left s.right rat⟩,
    same_cost zero,same_cost zero⟩

/- Raw source equations force one of the two removable supports. -/
set_option maxRecDepth 8192 in
theorem paired_branches {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (ha : 32≤a) (he : 32≤e) (five : 5∈X ∨ 5∈Y)
    (xp : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) (yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257)
    (dis : Disjoint X Y) (hi : i+i'=a+1) (hj : j+j'=e)
    (balX : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (balY : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p)) :
    (991∉X∪Y ∧ BranchPair group607 X Y choices607 23 4196191 a e i j i' j') ∨
    (607∉X∪Y ∧ BranchPair group991 X Y choices991 26 33572107 a e i j i' j') := by
  obtain ⟨s,full⟩ := from_sources ha he five xp yp dis hi hj balX balY
  have pr (p : ℕ) (h : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 := (mem_union.mp h).elim (xp p) (yp p)
  have prime (p : ℕ) (h : p∈X∪Y) : p.Prime ∧ p≠2 := ⟨(pr p h).1,(pr p h).2.1⟩
  have off : 257∉X∪Y := fun h => (pr 257 h).2.2 rfl
  obtain ⟨has,not991⟩ | ⟨not607,has⟩ := Weight257Strong.one_of_607_991 prime off (mem_union.mpr five) ha he full
  · have sub : group607⊆X∪Y := insert_subset_iff.mpr ⟨has,s.supp⟩
    have groups := core s sub (by decide)
    have linked := edge s sub (p:=607) (c:=19) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have table := finite607 ⟨group607∩X,mem_powerset.mpr inter_subset_left⟩ groups linked
    exact Or.inl ⟨not991,build_pair s sub (by decide +kernel) table⟩
  · have has1783 : 1783∈X∪Y := by
      by_contra no
      apply Weight257Branch11.reject (P:=X∪Y) ?_ prime ha he full
      refine ⟨Weight257Strong.buildRules prime off (mem_union.mpr five) full,?_,?_⟩
      · intro p hp
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first | exact has | exact s.supp (by decide)
      · simpa using no
    have sub : group991⊆X∪Y := insert_subset_iff.mpr ⟨has1783,insert_subset_iff.mpr ⟨has,s.supp⟩⟩
    have groups := core s sub (by decide)
    have first := edge s sub (p:=991) (c:=31) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have second := edge s sub (p:=1783) (c:=223) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have table := finite991 ⟨group991∩X,mem_powerset.mpr inter_subset_left⟩ groups first second
    exact Or.inr ⟨not607,build_pair s sub (by decide +kernel) table⟩


end OMA.Weight257Paired

/- The repeated-257 companion above index 178, including the endpoint allocation
at 186 and the exact registered bound through 319. -/


/- The first admissible weight after 178.  The two source quotas and the
successor edges 607 → 19, 991 → 31 and 1783 → 223 exclude 178. The
allocation at index 186 also rules out 3967 through its edge to 31. -/
namespace OMA.Weight257NextQuota
open Finset Weight257Bands Weight257SmallCases

private theorem boundary_indices : ∀u : Fin 9, ∀v : {w : ℚ // w∈bands.toFinset},
    v.val<weight (178+u.val) → weight (178+u.val)<v.val*width →
    (178+u.val=178 ∧ v.val=1) ∨ (178+u.val=186 ∧ v.val=32/31) := by
  decide +kernel

private theorem core_shapes : ∀s : {S : Finset ℕ // S∈fixed.powerset}, Blocks s.val →
    (mass s.val=1 → s.val=∅) ∧ (mass s.val=32/31 → s.val={31}) := by decide +kernel

private theorem boundary {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y)
    (lo : 178≤j) (hi : j≤186) :
    (j=178 ∧ fixed∩X=∅) ∨ (j=186 ∧ fixed∩X={31}) := by
  obtain ⟨bs,ls,lower,upper⟩ := split_bands s.xp s.yp s.dis s.supp s.left s.right s.two s.odd
  have sh := core_shapes ⟨fixed∩X,mem_powerset.mpr inter_subset_left⟩ bs
  let u : Fin 9 := ⟨j-178,by omega⟩
  have eq : 178+u.val=j := by dsimp [u]; omega
  have eqs := boundary_indices u ⟨mass (fixed∩X),List.mem_toFinset.mpr ls⟩
  rw [eq] at eqs
  rcases eqs lower upper with ⟨h,l⟩|⟨h,l⟩
  · exact Or.inl ⟨h,sh.1 l⟩
  · exact Or.inr ⟨h,sh.2 l⟩

private theorem core_right {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y)
    {A : Finset ℕ} (shape : fixed∩X=A) {p : ℕ} (pf : p∈fixed) (pa : p∉A) : p∈Y := by
  exact (mem_union.mp (s.supp pf)).resolve_left fun px => pa (shape ▸ mem_inter.mpr ⟨pf,px⟩)

private theorem parent_right {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (cy : c∈Y) (pc : c.Prime) (c2 : c≠2) (cz : c≠257) (ed : c∣p+1) : p∈Y :=
  (mem_union.mp hp).resolve_left fun px =>
    disjoint_left.mp s.dis ((same_side s hp pc c2 cz ed).mp px) cy

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
private theorem no_empty_178 {a e i i' j' X Y} (s : Sources a e i 178 i' j' X Y)
    (empty : fixed∩X=∅) (branches : 607∈X∪Y ∨ (991∈X∪Y ∧ 1783∈X∪Y)) : False := by
  have right {p : ℕ} (pf : p∈fixed) : p∈Y := core_right s empty pf (by simp)
  have core : fixed⊆Y := fun _ pf => right pf
  rcases branches with p607|⟨p991,p1783⟩
  · have y607 := parent_right s p607 (right (p:=19) (by decide)) (by decide) (by decide) (by decide) (by decide)
    have q := (source_caps s).2 (insert 607 fixed) (insert_subset_iff.mpr ⟨y607,core⟩)
    exact (not_le_of_gt q) (by decide +kernel)
  · have y991 := parent_right s p991 (right (p:=31) (by decide)) (by decide) (by decide) (by decide) (by decide)
    have y1783 := parent_right s p1783 (right (p:=223) (by decide)) (by decide) (by decide) (by decide) (by decide)
    have q := (source_caps s).2 (insert 1783 (insert 991 fixed))
      (insert_subset_iff.mpr ⟨y1783,insert_subset_iff.mpr ⟨y991,core⟩⟩)
    exact (not_le_of_gt q) (by decide +kernel)

/- Between 178 and 186 only 186 can satisfy both source equations. -/
theorem beyond_178 {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) (lo : 178≤j)
    (branches : 607∈X∪Y ∨ (991∈X∪Y ∧ 1783∈X∪Y)) : 186≤j := by
  by_contra! h
  rcases boundary s lo (by omega) with ⟨rfl,empty⟩|⟨eq,_⟩
  · exact no_empty_178 s empty branches
  · omega

/- At 186 the six fixed primes meet X exactly in {31}, 4111 belongs to X,
and 607 belongs to Y. Both 991 and 3967 are absent from the union. -/
theorem at_186 {a e i i' j' X Y} (s : Sources a e i 186 i' j' X Y)
    (branches : (607∈X∪Y ∧ (3967∈X∪Y ∨ 4111∈X∪Y)) ∨ 991∈X∪Y) :
    fixed∩X={31} ∧ 4111∈X ∧ 607∈Y ∧ 991∉X∪Y ∧ 3967∉X∪Y := by
  have shape := ((boundary s (by decide) (by decide)).resolve_left (fun z => (by decide : 186≠178) z.1)).2
  have x31 : 31∈X := (mem_inter.mp (show 31∈fixed∩X from shape ▸ (by decide))).2
  have forbidden (p : ℕ) (u : p∈X∪Y) (ed : 31∣p+1) (too_heavy : weight 186 ≤ mass {31,p}) : False := by
    have xp := (same_side s u (c:=31) (by decide) (by decide) (by decide) ed).mpr x31
    have q := (source_caps s).1 {31,p} (insert_subset_iff.mpr ⟨x31,singleton_subset_iff.mpr xp⟩)
    exact (not_le_of_gt q) too_heavy
  have n991 : 991∉X∪Y := fun u => forbidden 991 u (by decide) (by decide +kernel)
  have n3967 : 3967∉X∪Y := fun u => forbidden 3967 u (by decide) (by decide +kernel)
  obtain ⟨p607,disj⟩ := branches.resolve_right n991
  have p4111 := disj.resolve_left n3967
  have right {p : ℕ} (f : p∈fixed) (n : p≠31) : p∈Y := core_right s shape f (by simpa using n)
  have y607 := parent_right s p607 (right (p:=19) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide)
  refine ⟨shape,?_,y607,n991,n3967⟩
  apply (mem_union.mp p4111).resolve_right
  intro y4111
  have subset : ({3,5,7,19,223,607,4111}:Finset ℕ)⊆Y := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact right (by decide) (by decide)
  have q := (source_caps s).2 _ subset
  exact (not_le_of_gt q) (by decide +kernel)

/- At weight 186 another prime of X exceeds 124715. Every further prime
of the companion Y exceeds 5035. Both cutoffs use the strict source quotas. -/
end OMA.Weight257NextQuota



/- The next six-prime allocation after 186 occurs at 312. The successor
991 of 31 is too large for the companion source at that index. -/
namespace OMA.Weight257NextQuota
open Finset Weight257Bands Weight257SmallCases

private def fit_row (j : ℕ) : Bool := bands.all fun w =>
  decide (w<weight j → weight j<w*width → j=312 ∧ w=32/19)

private theorem in_slice {start size j : ℕ} (valid : (List.range size).all (fun i => fit_row (start+i))=true)
    (left : start≤j) (right : j<start+size) (w : {L : ℚ // L∈bands.toFinset}) :
    w.val<weight j → weight j<w.val*width → j=312 ∧ w.val=32/19 := by
  have it := List.all_eq_true.mp valid (j-start) (List.mem_range.mpr (by omega))
  have eq : start+(j-start)=j := by omega
  rw [eq] at it
  change bands.all _=true at it
  exact of_decide_eq_true (List.all_eq_true.mp it w.val (List.mem_toFinset.mp w.property))

private theorem indices_187_319 (v : Fin 133) (w : {L : ℚ // L∈bands.toFinset}) :
    w.val<weight (187+v.val) → weight (187+v.val)<w.val*width → (187+v.val)=312 ∧ w.val=32/19 := by
  have hi := v.isLt
  exact in_slice (start:=187) (size:=133) (by decide +kernel) (by omega) (by omega) w

private theorem shape_312 : ∀A : {S : Finset ℕ // S∈fixed.powerset},
    Blocks A.val → mass A.val=32/19 → A.val={3,5,19} := by decide +kernel

theorem between_186_320 {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y)
    (lo : 186<j) (hi : j<320) : j=312 ∧ fixed∩X={3,5,19} := by
  obtain ⟨groups,ls,lt,up⟩ := split_bands s.xp s.yp s.dis s.supp s.left s.right s.two s.odd
  let v : Fin 133 := ⟨j-187,by omega⟩
  have eq : 187+v.val=j := by dsimp [v]; omega
  have bound := indices_187_319 v ⟨mass (fixed∩X),List.mem_toFinset.mpr ls⟩
  rw [eq] at bound
  obtain ⟨index,endpoint⟩ := bound lt up
  exact ⟨index,shape_312 ⟨_,mem_powerset.mpr inter_subset_left⟩ groups endpoint⟩

theorem no_991_at_312 {a e i i' j' X Y} (s : Sources a e i 312 i' j' X Y) (m991 : 991∈X∪Y) : False := by
  have shape := (between_186_320 s (by decide) (by decide)).2
  have yin {p : ℕ} (f : p∈fixed) (n : p∉({3,5,19}:Finset ℕ)) : p∈Y :=
    (mem_union.mp (s.supp f)).resolve_left (fun h => n (shape ▸ mem_inter.mpr ⟨f,h⟩))
  have y31 := yin (p:=31) (by decide) (by decide)
  have y991 := (mem_union.mp m991).resolve_left (fun h =>
    disjoint_left.mp s.dis ((same_side s m991 (c:=31) (by decide) (by decide)
      (by decide) (by decide)).mp h) y31)
  have ys : ({7,31,223,991}:Finset ℕ)⊆Y := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> first | assumption | exact yin (by decide) (by decide)
  have q := (source_caps s).2 _ ys
  exact (not_le_of_gt q) (by decide +kernel)

end OMA.Weight257NextQuota



/- Bounds for the actual two source equations. The earlier fixed-weight
result excludes all indices below 178, and the newly weighted first
successor alternatives give the next possible indices and their branches. -/
namespace OMA.Weight257NextQuota
open Finset Weight257SmallCases Weight257Bands

/- Each genuine large companion has index 186, index 312, or index at
least 320. A companion containing 991 has index at least 320. -/
theorem actual_indices_from_178 {a e i j i' j' : ℕ} {X Y : Finset ℕ}
    (s : Sources a e i j i' j' X Y) (pr : ∀p∈X∪Y,p.Prime ∧ p≠2)
    (no257 : 257∉X∪Y) (ha : 32≤a) (he : 32≤e) (big : 178≤j) :
    (j=186 ∨ j=312 ∨ 320≤j) ∧ (991∈X∪Y → 320≤j) := by
  have bal : (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) := calc
    _ = ((2^a+1)*(∏p∈X,(p+1)))*((257^e+1)*(∏p∈Y,(p+1))) := by rw [prod_union s.dis]; ring
    _ = (2^i*2^i')*(257^j*257^j')*((∏p∈X,p)*(∏p∈Y,p)) := by rw [s.left,s.right]; ring
    _ = _ := by rw [←pow_add,←pow_add,s.two,s.odd,prod_union s.dis]
  have first := Weight257Strong.immediate_alternatives pr no257
    (s.supp (by decide) : 5∈X∪Y) ha he bal
  have branches : 607∈X∪Y ∨ (991∈X∪Y ∧ 1783∈X∪Y) := first.elim
    (fun t => Or.inl t.1) (fun t => Or.inr ⟨t.2.1,t.2.2.1⟩)
  have extra := branches.imp_right And.left
  have lo := beyond_178 s big branches
  have kinds : j=186 ∨ j=312 ∨ 320≤j := by
    by_cases eq : j=186
    · exact Or.inl eq
    by_cases high : 320≤j
    · exact Or.inr (Or.inr high)
    exact Or.inr (Or.inl (between_186_320 s (by omega) (by omega)).1)
  refine ⟨kinds,fun m991 => ?_⟩
  rcases kinds with rfl|rfl|h
  · have split : (607∈X∪Y ∧ (3967∈X∪Y ∨ 4111∈X∪Y)) ∨ 991∈X∪Y :=
      first.elim (fun t => Or.inl ⟨t.1,t.2.2.elim (fun z => Or.inl z.1) (fun z => Or.inr z.2)⟩)
        (fun t => Or.inr t.2.1)
    exact ((at_186 s split).2.2.2.1 m991).elim
  · exact (no_991_at_312 s m991).elim
  · exact h


end OMA.Weight257NextQuota

open OMA.Weight257ProofTable

/- Larger verified root window for the 991–1783 branch. The forest bound is
adapted from OMA.Weight257Strong.cap and uses OMA.Weight257Roots.combined_threshold. -/
namespace OMA.Weight257DeepCap
open Finset
open OMA.Weight257Strong (A B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071,263167,524287,528391,2113567}
private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 2,2 => 3
  | 3,1 => 3
  | 4,0 => 3
  | 4,2 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 7,1 => 3
  | 8,0 => 3
  | 8,1 => 11
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 11,1 => 3
  | 12,0 => 3
  | 12,1 => 29
  | 13,1 => 3
  | 14,0 => 3
  | 15,0 => 7
  | 16,0 => 3
  | 18,0 => 3
  | 20,0 => 3
  | 21,0 => 7
  | 22,0 => 3 
  | _, _ => 1
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<4194304)
    (leaf : ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<24 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<3 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 24, ∀ j : Fin 3, let n := 2^k.val*257^j.val-1
      n<4194304 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1<rootDiv k j ∧ rootDiv k j<n ∧ rootDiv k j∣n) ∨ 3∣n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

set_option maxRecDepth 3000 in
theorem cap {a e : ℕ} {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (ha : 32≤a) (he : 32≤e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → w c≠B c → A c*w p≤w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤w p) :
    (2:ℚ)≤ (4294967297/4294967296)^2*(∏p∈R,w p)*(4194304/4194289) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  let U := L.filter (fun p => p<4194304)
  let V := L.filter (fun p => ¬p<4194304)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (4194304/4194289:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=4194304) (L:=2) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have fac : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ)^2 := by
    have x : (4294967296:ℚ)≤2^a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ha)
    have y : (4294967296:ℚ)≤257^e := by
      calc (4294967296:ℚ) ≤ 257^32 := by norm_num
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
    have w₁ : (1:ℚ)/2^a≤1/4294967296 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have w₂ : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [pow_two]
    exact mul_le_mul (by linarith) w₂ (by positivity) (by norm_num)
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  refine ineq.trans ?_
  rw [mul_assoc ((4294967297/4294967296:ℚ)^2)]
  exact mul_le_mul fac (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)
    (mul_nonneg (Finset.prod_nonneg fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1))
      (Finset.prod_nonneg fun p hp => wpos p (vp p hp))) (by positivity)

end OMA.Weight257DeepCap

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257BranchDeep4111

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223,991,1783] [607,4111]

private def tbl : List (ℕ×ℚ) := [(3,(16843002301/10000000000)),
  (5,(505290069/400000000)),
  (7,(11486329403/10000000000)),
  (19,(10526876437/10000000000)),
  (31,(206686369/200000000)),
  (223,(10050538227/10000000000)),
  (991,(5005685499/5000000000)),
  (1783,(1250708719/1250000000)),
  (7927,(1000127889/1000000000)),
  (8191,(1000184877/1000000000)),
  (16381,(10000627841/10000000000)),
  (16447,(625039087/625000000)),
  (19531,(2000106523/2000000000)),
  (131071,(1250011709/1250000000)),
  (228223,(1250007649/1250000000)),
  (263167,(625003461/625000000)),
  (528391,(5000018151/5000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(37,0,0),(151,0,0),(607,0,0),(23,3,5),(1747,23,0),(29,3,5),(2203,29,0),(2887,19,1),(79,5,19),(3001,79,0),(47,3,5),(3571,47,0),(53,3,5),(4027,53,0),(59,3,5),(4483,59,0),(139,5,19),(5281,139,0),(5623,37,0),(5737,151,0),(89,3,5),(6763,89,0),(6991,23,0),(97,7,1),(193,97,0),(7333,193,0),(199,5,1),(7561,199,0),(211,53,0),(8017,211,0),(241,11,1),(9157,241,0),(71,3,5),(283,71,0),(10753,283,0),(11551,19,1),(12007,79,0),(83,3,5),(331,83,0),(12577,331,0),(173,3,5),(13147,173,0),(11,3,5),(373,11,0),(14173,373,0),(379,5,19),(14401,379,0),(409,5,19),(15541,409,0),(16111,53,0),(433,7,223),(16453,433,0),(109,5,19),(16567,109,0),(233,3,5),(17707,233,0),(20101,23,1),(269,3,5),(20443,269,0),(22381,19,1),(307,7,223),(613,307,0),(23293,613,0),(631,79,0),(23977,631,0),(317,3,5),(24091,317,0),(661,331,0),(25117,661,0),(347,3,5),(26371,347,0),(26713,19,1),(359,3,5),(27283,359,0),(27967,23,0),(739,5,19),(28081,739,0),(751,47,0),(28537,751,0),(769,5,19),(29221,769,0),(101,3,5),(30703,101,0),(811,7,223),(30817,811,0),(31957,29,1),(853,7,223),(32413,853,0),(33211,19,1),(449,3,5),(34123,449,0),(113,3,5),(34351,113,0),(229,5,19),(34807,229,0),(467,3,5),(35491,467,0),(61,31,991),(37087,61,0),(127,0,0),(4111,0,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := OMA.Weight257DeepCap.cap (R:=({3,7,31,8191,16447,131071,263167,524287,528391,2113567}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,19,31,223,991,1783,7927,8191,16381,16447,19531,131071,228223,263167,528391] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 19 (by decide +kernel),
      stepSame h 223 (by decide +kernel),
      stepOf h.r rows 1977 (hintAt [1,1,5,5,17,1,7,5,13,7,11,17,5,7,23,1,7,5,5,1,7,11,5,5,47,1,1,5,5,11,7,1,5,29,7,1,41,5,17,1,11,7,5,11,31,17,1,5,7,1,1,7,5,5,11,7,13,5,61,1,13,1,5,5,1,11,1,5,5,7,1,47,5,13,37,31,7,5,5,7,1,73,5,7,11,71,13,5,5,17,7,29,5,5,1,11,79,5,11,13,7,1,5,5,7,1,17,5,53,11,1,7,5,5,7,1,89,5,7,61,11,7,5,17,1,7,1,5,5,23,83,11,5,5,13,7,1,5,13,7,17,1,5,5,1,1,7,5,37,29,11,13,5,7,73,1,71,5,5,41,7,53,5,43,11,47,67,5,31,97,7,1,5,5,7,11,1,5,29,1,61,7,5,5,7,37,11,5,7,113,13,17,5,5,11,7,1,5,23,31,41,59,5,13,1,89,43,5,11,7,1,1,5,83,53,17,7,5,5,11,1,23,5,7,107,17,7,5,5,13,7,1,5,67,1,139,29,5,101,1,7,11,5,5,7,1,1,5,5,43,1,7,5,5,79,13,1,5,7,17,59,31,5,11,13,7,97,5,13,1,1,11,5,5,11,7,17,5,5,7,1,13,5,5,1,11,7,5,5,7,23,1,5,7,13,131,11,5,71,1,7,1,5,151,11,1,47,5,5,179,17,1,5,23,7,103,13,5,11,59,13,7,5,29,7,1,11,5,7,11]) [19531] (bad h) (by decide +kernel),
      stepSame h 991 (by decide +kernel),
      stepSame h 1783 (by decide +kernel),
      stepOf h.r rows 16 (hintAt [7,1,7]) [7927] (bad h) (by decide +kernel),
      stepOf h.r rows 184 (hintAt [5,17,109,13,151,5,7,19,59,11,5,263,37,7,43,5,13,107,17,29,5,1,67,23,73,5,19,7,61,13,5]) [228223] (bad h) (by decide +kernel),
      stepOf h.r rows 146 (hintAt [83,5,7,23,7,29,5,41,5,13,19,5,11,5,31,17,5,59,7,29,653,5,13,11]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [16381] (bad h) (by decide +kernel),
      stepOf h.r rows 71 (hintAt [181,7,13,5,5,19,19,11,7,5,683,73]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 70 (hintAt [7,5,7,13,13,17,5,7,11,7,31,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 50 (hintAt [11,7,7,97,5,31,47,11]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 9 (hintAt [11,13]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 6 (hintAt [5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 5 (hintAt [107]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [11]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257BranchDeep4111

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong
namespace OMA.Weight257BranchDeepFourth

private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223,991,1783,4111] [607,7927,8191]

private def tbl : List (ℕ×ℚ) := [(3,(8421492679/5000000000)),
  (5,(6316119509/5000000000)),
  (7,(1435789731/1250000000)),
  (19,(1315858231/1250000000)),
  (31,(82664077/80000000)),
  (223,(10050528117/10000000000)),
  (991,(5005051537/5000000000)),
  (1783,(10005659687/10000000000)),
  (4111,(5001849637/5000000000)),
  (8221,(10001266467/10000000000)),
  (16447,(10000615331/10000000000)),
  (19531,(2000104511/2000000000)),
  (37657,(1250034109/1250000000)),
  (131071,(2500020903/2500000000)),
  (228223,(10000051133/10000000000)),
  (263071,(10000050063/10000000000)),
  (263167,(2500011329/2500000000)),
  (524287,(1250004491/1250000000)),
  (528391,(10000026243/10000000000)),
  (1048573,(5000008427/5000000000))]
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel
private def L : List (ℕ×ℕ×ℕ) := [(37,0,0),(151,0,0),(607,0,0),(23,3,5),(1747,23,0),(29,3,5),(2203,29,0),(2887,19,1),(79,5,19),(3001,79,0),(47,3,5),(3571,47,0),(53,3,5),(4027,53,0),(59,3,5),(4483,59,0),(139,5,19),(5281,139,0),(5623,37,0),(5737,151,0),(89,3,5),(6763,89,0),(6991,23,0),(97,7,1),(193,97,0),(7333,193,0),(199,5,1),(7561,199,0),(211,53,0),(8017,211,0),(241,11,1),(9157,241,0),(71,3,5),(283,71,0),(10753,283,0),(11551,19,1),(12007,79,0),(83,3,5),(331,83,0),(12577,331,0),(173,3,5),(13147,173,0),(11,3,5),(373,11,0),(14173,373,0),(379,5,19),(14401,379,0),(409,5,19),(15541,409,0),(16111,53,0),(433,7,223),(16453,433,0),(109,5,19),(16567,109,0),(233,3,5),(17707,233,0),(20101,23,1),(269,3,5),(20443,269,0),(22381,19,1),(307,7,223),(613,307,0),(23293,613,0),(631,79,0),(23977,631,0),(317,3,5),(24091,317,0),(661,331,0),(25117,661,0),(347,3,5),(26371,347,0),(26713,19,1),(359,3,5),(27283,359,0),(27967,23,0),(739,5,19),(28081,739,0),(751,47,0),(28537,751,0),(769,5,19),(29221,769,0),(101,3,5),(30703,101,0),(811,7,223),(30817,811,0),(31957,29,1),(853,7,223),(32413,853,0),(33211,19,1),(449,3,5),(34123,449,0),(113,3,5),(34351,113,0),(229,5,19),(34807,229,0),(467,3,5),(35491,467,0),(61,31,991),(37087,61,0),(7927,0,0),(127,0,0),(8191,0,0)]
variable {P : Finset ℕ} (h : H P)
include h
private theorem bad : ∀ x ∈ L.map (·.1), x∉P := chkOut h [] L (by simp) (by decide +kernel)


theorem reject {a e : ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := OMA.Weight257DeepCap.cap (R:=({3,7,31,4111,16447,131071,263167,524287,528391,2113567}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (stepsOf [3,5,7,19,31,223,991,1783,4111,8221,16447,19531,37657,131071,228223,263071,263167,524287,528391,1048573] rfl (by simp only [List.forall_mem_cons]; exact ⟨stepSame h 5 (by decide +kernel),
      stepSame h 19 (by decide +kernel),
      stepSame h 223 (by decide +kernel),
      stepOf h.r rows 2015 (hintAt [1,1,5,5,17,1,7,5,13,7,11,17,5,7,23,1,7,5,5,1,7,11,5,5,47,1,1,5,5,11,7,1,5,29,7,1,41,5,17,1,11,7,5,11,31,17,1,5,7,1,1,7,5,5,11,7,13,5,61,1,13,1,5,5,1,11,1,5,5,7,1,47,5,13,37,31,7,5,5,7,1,73,5,7,11,71,13,5,5,17,7,29,5,5,1,11,79,5,11,13,7,1,5,5,7,1,17,5,53,11,1,7,5,5,7,1,89,5,7,61,11,7,5,17,1,7,1,5,5,23,83,11,5,5,13,7,1,5,13,7,17,1,5,5,1,1,7,5,37,29,11,13,5,7,73,1,71,5,5,41,7,53,5,43,11,47,67,5,31,97,7,1,5,5,7,11,1,5,29,1,61,7,5,5,7,37,11,5,7,113,13,17,5,5,11,7,1,5,23,31,41,59,5,13,1,89,43,5,11,7,1,1,5,83,53,17,7,5,5,11,1,23,5,7,107,17,7,5,5,13,7,1,5,67,1,139,29,5,101,1,7,11,5,5,7,1,1,5,5,43,1,7,5,5,79,13,1,5,7,17,59,31,5,11,13,7,97,5,13,1,1,11,5,5,11,7,17,5,5,7,1,13,5,5,1,11,7,5,5,7,23,1,5,7,13,131,11,5,71,1,7,1,5,151,11,1,47,5,5,179,17,1,5,23,7,103,13,5,11,59,13,7,5,29,7,1,11,5,7,11,1,107,5,13,17,7]) [19531,37657] (bad h) (by decide +kernel),
      stepSame h 991 (by decide +kernel),
      stepSame h 1783 (by decide +kernel),
      stepOf h.r rows 1649 (hintAt [7,1,7,5,5,19,19,7,5,5,31,79,13,5,5,17,7,23,67,5,11,7,37,5,5,13,79,41,7,5,7,11,17,47,5,7,109,139,13,5,23,179,7,19,5,103,31,431,59,5,151,13,157,11,5,73,7,43,5,5,61,23,19,7,5,7,17,149,5,5,7,107,7,271,5,11,229,7,29,5,47,19,13,17,5,67,11,131,433,5,13,7,277,5,5,11,37,11,7,5,17,461,83,13,5,7,11,29,11,5,41,167,7,5,5,571,13,17,43,5,211,61,773,5,5,47,7,47,73,5,11,269,23,7,5,757,29,193,19,5,7,11,13,5,5,109,439,7,103,5,11,17,11,5,5,13,7,19,5,5,13,7,487,11,5,29,59,251,7,5,31,107,11,5,5,7,19,7,23,5,127,13,7,5,5,11,13,281,173,5,571,7,41,5,5,19,7,37,5,5,769,23,17,7,5,937,619,11,5,5,7,317,281,5,5,17,89,7,11,5,13,47,599,29,5,59,7,491,5,5,691,7,31,13,5,197,17,89,7,5,11,251,727,61,5,7,13,23,79,5,751,11,7,17,5,359,71,193,5,5,11,7,11,31,5,199,7,401,47,5,17,19,13,7,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 220 (hintAt [5,17,109,13,151,5,7,19,59,11,5,263,37,7,43,5,13,107,17,29,5,1,67,23,73,5,19,7,61,13,5,11,191,43,7,5,109]) [228223] (bad h) (by decide +kernel),
      stepOf h.r rows 4 (hintAt [1]) [8221] (bad h) (by decide +kernel),
      stepOf h.r rows 49 (hintAt [41,13,11,5,5,1,19,11]) [263071] (bad h) (by decide +kernel),
      stepOf h.r rows 167 (hintAt [7,5,7,13,13,17,5,7,11,7,31,5,37,29,7,23,5,23,5,11,19,5,17,5,73,19,5,41]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 98 (hintAt [11,7,7,97,5,31,47,11,7,5,31,11,421,521,5,7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 73 (hintAt [7,5,11,5,17,769,5,7,23,19,643,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 21 (hintAt [11,13,7,311]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 12 (hintAt [5,17]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 7 (hintAt [7]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 11 (hintAt [107,5]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [1]) [1048573] (bad h) (by decide +kernel),
      stepOf h.r rows 6 (hintAt [11]) [] (bad h) (by decide +kernel),
      stepOf h.r rows 3 (hintAt [5]) [] (bad h) (by decide +kernel),nofun⟩))
    (keepOf (bad h) (by decide +kernel))
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257BranchDeepFourth

/- The repeated-257 branch with 991 and 1783 has a forced next prime 4111.
Its first subsequent prime is 7927 or 8191. -/
namespace OMA.Weight257After1783
open Finset OMA.Weight257Strong

theorem forced {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (core : ({3,5,7,19,31,223}:Finset ℕ)⊆P) (ha : 32≤a) (he : 32≤e)
    (bal : (2^a+1)*(257^e+1)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (absent : 607∉P) (m991 : 991∈P) (m1783 : 1783∈P) :
    4111∈P ∧ (7927∈P ∨ 8191∈P) := by
  have ordinary := fun p hp => And.intro (pr p hp).1 (pr p hp).2.1
  have no257 : 257∉P := fun hp => (pr _ hp).2.2 rfl
  have mb : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p) := by
    simpa only [Nat.add_comm 1 (257^e)] using bal
  have rule := buildRules ordinary no257 (core (by decide) : 5∈P) mb
  have initial : ∀ n∈([3,5,7,19,31,223,991,1783]:List ℕ), n∈P := by
    intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact m991 | exact m1783 | exact core (by decide)
  have q : 4111∈P := by
    by_contra miss
    apply OMA.Weight257BranchDeep4111.reject (P:=P) (a:=a) (e:=e) (pr:=ordinary) (ha:=ha) (he:=he) (bal:=mb)
    refine ⟨rule,initial,?_⟩
    intro n hn
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl|rfl <;> assumption
  have next : 7927∈P ∨ 8191∈P := by
    by_contra! miss
    apply OMA.Weight257BranchDeepFourth.reject (P:=P) (a:=a) (e:=e) (pr:=ordinary) (ha:=ha) (he:=he) (bal:=mb)
    refine ⟨rule,?_,?_⟩
    · intro n hn
      change n∈([3,5,7,19,31,223,991,1783]++[4111]:List ℕ) at hn
      rcases List.mem_append.mp hn with h|h
      · exact initial n h
      · obtain rfl := List.mem_singleton.mp h
        exact q
    · intro n hn
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl|rfl|rfl <;> first | exact absent | exact miss.1 | exact miss.2
  exact ⟨q,next⟩

end OMA.Weight257After1783

/- An explicit bound on each denominator in a finite product of successor
ratios. The finite-companion argument was identified on the project desk by
@Iclicker2020 and @CBaquero. This version uses natural-number inequalities. -/
namespace OMA.Weight257Finite
open Finset

private theorem product_upper (S : Finset ℕ) (m : ℕ)
    (lower : ∀p∈S, m≤p ∧ 0<p) :
    m*(∏p∈S,(p+1)) ≤ (∏p∈S,p)*(m+3^S.card) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S fresh ih =>
    have hp := lower p (mem_insert_self _ _)
    have tail := ih (fun q hq => lower q (mem_insert_of_mem hq))
    have power : 1≤3^S.card := Nat.one_le_pow _ _ (by decide)
    have hpC : p≤p*3^S.card := by simpa using Nat.mul_le_mul_left p power
    have hCp : 3^S.card≤p*3^S.card := by simpa using Nat.mul_le_mul_right (3^S.card) hp.2
    have factor : (p+1)*(m+3^S.card) ≤ p*(m+3^(S.card+1)) := by
      rw [pow_succ]
      nlinarith [hp.1]
    rw [prod_insert fresh,prod_insert fresh,card_insert_of_notMem fresh]
    calc
      _ = (p+1)*(m*(∏q∈S,(q+1))) := by ring
      _ ≤ (p+1)*((∏q∈S,q)*(m+3^S.card)) := Nat.mul_le_mul_left _ tail
      _ = (∏q∈S,q)*((p+1)*(m+3^S.card)) := by ring
      _ ≤ (∏q∈S,q)*(p*(m+3^(S.card+1))) := Nat.mul_le_mul_left _ factor
      _ = _ := by ring

private theorem minimum_bound {u v : ℕ} {S : Finset ℕ} (present : S.Nonempty)
    (vp : 0<v) (pos : ∀p∈S,0<p)
    (bal : v*(∏p∈S,(p+1)) = u*(∏p∈S,p)) : S.min' present≤v*3^S.card := by
  let m := S.min' present
  let Q := ∏p∈S,p
  let T := ∏p∈S,(p+1)
  have qp : 0<Q := prod_pos pos
  have qt : Q<T := prod_lt_prod_of_nonempty pos (fun p _ => Nat.lt_succ_self p) present
  have uv : v<u := by
    by_contra! neg
    have a : v*Q<v*T := Nat.mul_lt_mul_of_pos_left qt vp
    have b : u*Q≤v*Q := Nat.mul_le_mul_right Q neg
    change v*T=u*Q at bal
    omega
  have up := product_upper S m (fun p hp => ⟨Finset.min'_le S p hp,pos p hp⟩)
  change m*T≤Q*(m+3^S.card) at up
  have prod : (m*u)*Q≤(v*(m+3^S.card))*Q := calc
    _ = m*(u*Q) := by ring
    _ = v*(m*T) := by change v*T=u*Q at bal; rw [←bal]; ring
    _ ≤ v*(Q*(m+3^S.card)) := Nat.mul_le_mul_left _ up
    _ = _ := by ring
  have le := Nat.le_of_mul_le_mul_right prod qp
  have step := Nat.mul_le_mul_left m (show v+1≤u by omega)
  change m≤v*3^S.card
  nlinarith

/- A denominator bound obtained by first removing the least factor. -/
def componentBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, V => let M := V*3^(k+1); max M (componentBound k (V*(M+1)))

theorem denominators_bounded (k V : ℕ) (S : Finset ℕ) {u v : ℕ} (num : S.card≤k)
    (vp : 0<v) (vb : v≤V) (pos : ∀p∈S,0<p)
    (bal : v*(∏p∈S,(p+1))=u*(∏p∈S,p)) : ∀p∈S,p≤componentBound k V := by
  classical
  induction k generalizing V S u v with
  | zero =>
    have empty : S=∅ := card_eq_zero.mp (by omega)
    simp [empty]
  | succ k ih =>
    intro p hp
    let m := S.min' ⟨p,hp⟩
    have hm : m∈S := S.min'_mem _
    let M := V*3^(k+1)
    have lim : m≤M := (minimum_bound ⟨p,hp⟩ vp pos bal).trans
      (Nat.mul_le_mul vb (Nat.pow_le_pow_right (by decide) num))
    change p ≤ max M (componentBound k (V*(M+1)))
    by_cases equal : p=m
    · exact equal ▸ lim.trans (le_max_left _ _)
    · have head : insert m (S.erase m)=S := insert_erase hm
      have rest : (v*(m+1))*(∏q∈S.erase m,(q+1))=(u*m)*(∏q∈S.erase m,q) := by
        have input := bal
        conv at input => lhs; arg 2; rw [←head,prod_insert (notMem_erase m S)]
        conv at input => rhs; arg 2; rw [←head,prod_insert (notMem_erase m S)]
        simpa only [Nat.mul_assoc] using input
      have size : (S.erase m).card≤k := by
        rw [card_erase_of_mem hm]
        omega
      have bound := ih (V*(M+1)) (S.erase m) size (Nat.mul_pos vp (by omega))
        (Nat.mul_le_mul vb (by omega)) (fun q h => pos q (mem_of_mem_erase h)) rest p
        (mem_erase.mpr ⟨equal,hp⟩)
      exact bound.trans (le_max_right _ _)

private theorem card_companion {d e j' : ℕ} {Y : Finset ℕ}
    (pr : ∀ p∈Y,p.Prime ∧ p≠2)
    (source : (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p)) : Y.card≤d := by
  have nz (p : ℕ) (h : p∈Y) := (pr p h).1.ne_zero
  have plus (p : ℕ) (_ : p∈Y) : p+1≠0 := by omega
  have off (p : ℕ) (hp : p∈Y) : p.factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (pr p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr p hp).1).mp h).symm)
  have term (p : ℕ) (hp : p∈Y) : 1≤(p+1).factorization 2 := by
    apply Nat.prime_two.factorization_pos_of_dvd (by omega)
    have po := (pr p hp).1.odd_of_ne_two (pr p hp).2
    obtain ⟨k,hk⟩ := po
    exact ⟨k+1,by omega⟩
  have bound : Y.card≤∑p∈Y,(p+1).factorization 2 := by
    simpa using sum_le_sum term
  have first : 0<(257^e+1).factorization 2 := by
    apply Nat.prime_two.factorization_pos_of_dvd (by positivity)
    have p : Odd (257^e : ℕ) := (show Odd (257:ℕ) by decide).pow
    obtain ⟨k,hk⟩ := p
    exact ⟨k+1,by omega⟩
  have z : (257^j').factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬2∣257) (Nat.prime_two.dvd_of_dvd_pow h))
  have val := congrArg (fun k : ℕ => k.factorization 2) source
  change ((257^e+1)*(∏p∈Y,(p+1))).factorization 2 =
    (2^(d+1)*257^j'*(∏p∈Y,p)).factorization 2 at val
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr plus),Finsupp.add_apply,
      Nat.factorization_prod_apply plus,
      Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,z,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_prod_apply nz,sum_eq_zero off] at val
  omega

/- For fixed dyadic weight this bounds the whole odd companion, including
its repeated prime power, entirely in terms of that weight. -/
set_option maxRecDepth 20000 in
theorem companion_bound {e j j' : ℕ} {Y : Finset ℕ} (ep : 0<e) (even : Even e)
    (sum : j+j'=e) (pr : ∀p∈Y,p.Prime ∧ p≠2)
    (source : (257^e+1)*(∏p∈Y,(p+1))=2^((257^j).log2+1)*257^j'*(∏p∈Y,p)) :
    let B := componentBound ((257^j).log2+1) (257^j)
    257^e ≤ B ∧ e ≤ B ∧ ∀p∈Y,p≤B := by
  classical
  let d := (257^j).log2
  let S := insert (257^e) Y
  have cardY := card_companion pr source
  have two : 2≤e := by obtain ⟨k,hk⟩ := even; omega
  have fresh : 257^e∉Y := fun h => Nat.Prime.not_prime_pow two (pr _ h).1
  have card : S.card≤d+1 := by
    change (insert (257^e) Y).card≤d+1
    rw [card_insert_of_notMem fresh]
    exact Nat.add_le_add_right cardY 1
  have pos (p : ℕ) (hp : p∈S) : 0<p := by
    rcases mem_insert.mp hp with rfl|h
    · positivity
    · exact (pr p h).1.pos
  have eq : 257^j*(∏p∈S,(p+1))=2^(d+1)*(∏p∈S,p) := by
    simp only [S,prod_insert fresh]
    rw [source]
    dsimp only [d]
    rw [←sum,pow_add]
    ring
  have all := denominators_bounded (d+1) (257^j) S card (by positivity) le_rfl pos eq
  have power := all (257^e) (mem_insert_self _ _)
  have exp : e≤257^e := (e.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide : 2≤257) e)
  exact ⟨power,exp.trans power,fun p h => all p (mem_insert_of_mem h)⟩

end OMA.Weight257Finite

/- Both registered companion equations after removing the forced prime support. -/

namespace OMA.Weight257CompanionReduction
open Finset Weight257Bands Weight257Paired Weight257SmallCases

/- The large-index classification supplied by the two-source quota calculation. -/
/- The two graph levels following 1783 when 607 is absent. -/
private theorem residual_primes {X Y T : Finset ℕ} (extend : fixed⊆T)
    (base : ∀r∈(X∪Y)\fixed,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) :
    ∀r∈(X\T)∪(Y\T),607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1 := by
  intro r hr
  apply base r
  obtain h|h := mem_union.mp hr
  · obtain ⟨m,n⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_union_left _ m,fun f => n (extend f)⟩
  · obtain ⟨m,n⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_union_right _ m,fun f => n (extend f)⟩

private theorem residual_mem {X Y T : Finset ℕ} {p : ℕ} (hp : p∈X∪Y) (out : p∉T) :
    p∈(X\T)∪(Y\T) := by
  obtain h|h := mem_union.mp hp
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,out⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨h,out⟩)

/- Structural normalization under the original companion hypotheses. -/
theorem finite_records :
  ∀ j : ℕ, 178≤j → ∃ B : ℕ, ∀ (a e j' : ℕ) (X Y : Finset ℕ),
    let d := (257^j).log2
    a%16=8 → d≤a → 0<e → Even e → j+j'=e → Disjoint X Y → (5∈X ∨ 5∈Y) →
    (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) → (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) →
    (2^a+1)*(∏p∈X,(p+1))=2^(a-d)*257^j*(∏p∈X,p) →
    (257^e+1)*(∏p∈Y,(p+1))=2^(d+1)*257^j'*(∏p∈Y,p) →
    let P := X∪Y
    let b := 607∈P
    let F : Finset ℕ := {3,5,7,19,31,223} ∪ (if b then {607} else {991,1783})
    let U := X\F
    let V := Y\F
    let R := U∪V
    let k := if b then 23 else 26
    let D := if b then 4196191 else 33572107
    let C : Finset (ℕ×ℕ) := if b then
      {(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}
      else {(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}
    e≤B ∧ (∀p∈Y,p≤B) ∧ 488≤a ∧ 1024∣e ∧ (j=186 ∨ j=312 ∨ 320≤j) ∧ F⊆P ∧
      (b ↔ 991∉P) ∧ (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) ∧
      (¬b → 320≤j ∧ 4111∈R ∧ (7927∈R ∨ 8191∈R)) ∧
      j=1+∑r∈U,(r+1).factorization 257 ∧ ∃w∈C,
        (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) ∧
        (257^e+1)*2^(k-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^j'*(D/w.2)*(∏r∈V,r) := by
  intro j lo
  refine ⟨Weight257Finite.componentBound ((257^j).log2+1) (257^j),?_⟩
  intro a e j' X Y
  dsimp only
  intro ha da ep even sum dis five xp yp left right
  have B := (Weight257Finite.companion_bound ep even sum
    (fun p hp => ⟨(yp p hp).1,(yp p hp).2.1⟩) right).2
  have hi : (a-(257^j).log2)+((257^j).log2+1)=a+1 := by omega
  have power : (2:ℕ)^(8*j) ≤ 257^j := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) j
  have loglo := (Nat.le_log2 (by positivity : 257^j≠0)).mpr power
  have al : 488≤a := by omega
  have a32 : 32≤a := by omega
  have e32 : 32≤e := by omega
  have pr (p : ℕ) (hp : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 := (mem_union.mp hp).elim (xp p) (yp p)
  obtain ⟨s,_⟩ := from_sources a32 e32 five xp yp dis hi sum left right
  obtain ⟨idx,large991⟩ := Weight257NextQuota.actual_indices_from_178 s (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩)
    (fun h => (pr 257 h).2.2 rfl) a32 e32 lo
  have bal := Weight257Transfer.global_of_sources da sum dis left right
  have lower := (Weight257Residual.residual_system pr s.supp subset_union_left bal left).2.2.2
  have ordinary := Weight257AfterSix.residual_primes pr s.supp bal lower
  obtain ⟨div,_,weight⟩ := Weight257Transfer.companion_sieve ha even da sum dis five xp yp left right
  obtain ⟨no991,data⟩|⟨no607,data⟩ := paired_branches a32 e32 five xp yp dis hi sum left right
  · have yes : 607∈X∪Y := data.1 (by decide)
    simp only [if_pos yes]
    rw [show ({3,5,7,19,31,223}:Finset ℕ)∪{607}=group607 by decide]
    refine ⟨B.1,B.2,al,div,idx,data.1,⟨fun _ => no991,fun _ => yes⟩,
      residual_primes (by decide) ordinary,fun h => (h yes).elim,?_,?_⟩
    · rwa [← data.2.2.1]
    · obtain ⟨w,mem,_,_,_,ex,ey⟩ := data.2.1
      exact ⟨w,mem,ex,ey⟩
  · have yes991 : 991∈X∪Y := data.1 (by decide)
    obtain ⟨d4111,next⟩ := Weight257After1783.forced pr s.supp a32 e32 bal no607 yes991 (data.1 (by decide))
    simp only [if_neg no607]
    rw [show ({3,5,7,19,31,223}:Finset ℕ)∪{991,1783}=group991 by decide]
    refine ⟨B.1,B.2,al,div,idx,data.1,⟨fun h => (no607 h).elim,fun h => (h yes991).elim⟩,
      residual_primes (by decide) ordinary,?_,?_,?_⟩
    · exact fun _ => ⟨large991 yes991,residual_mem d4111 (by decide),
        next.imp (fun m => residual_mem m (by decide)) (fun m => residual_mem m (by decide))⟩
    · rwa [← data.2.2.1]
    · obtain ⟨w,mem,_,_,_,ex,ey⟩ := data.2.1
      exact ⟨w,mem,ex,ey⟩

end OMA.Weight257CompanionReduction

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2.H2 := OMA.Weight257CompanionReduction.finite_records
