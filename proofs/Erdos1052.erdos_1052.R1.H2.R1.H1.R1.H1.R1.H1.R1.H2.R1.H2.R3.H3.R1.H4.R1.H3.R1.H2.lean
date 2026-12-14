import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1

/-!
For each remaining prime p, follow the least prime above three dividing p+1.
Such a supplier may be charged at most once. The sum of 1/(p+1) on a path
whose first member exceeds K is at most 2/K. Mersenne roots together cost
at most 4/K. These estimates give a finite search for the least new prime.
-/

namespace OMA.SuppliersF.Search
open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow mersenne_bound two_pow_of_no_odd_prime)

def core : Bool → Finset ℕ
  | true => {5,7,11,13,19,23,31,37,43,61,103,137,257,547}
  | false => {5,7,11,13,19,23,31,37,43,73,103,137,257,547}

def forbid : Bool → ℕ
  | true => 73
  | false => 61

def cost (p : ℕ) : ℕ :=
  if 27 ∣ p+1 then 3 else if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0

def parents (p : ℕ) : Finset ℕ := (p+1).primeFactors.filter (3 < ·)

def supplier (p : ℕ) : ℕ :=
  if h : (parents p).Nonempty then (parents p).min' h else 1

theorem parent_spec (p : ℕ) (hne : supplier p ≠ 1) :
    (supplier p).Prime ∧ 3 < supplier p ∧ supplier p ∣ p+1 := by
  by_cases h : (parents p).Nonempty
  · simp only [supplier, dif_pos h]
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp (Finset.min'_mem (parents p) h)
    exact ⟨Nat.prime_of_mem_primeFactors hm, hlt, Nat.dvd_of_mem_primeFactors hm⟩
  · simp [supplier,h] at hne

theorem no_supplier (p : ℕ) (h : supplier p = 1) :
    ∀ q, q.Prime → 3 < q → ¬ q ∣ p+1 := by
  intro q hq hq3 hdiv
  have hmem : q ∈ parents p := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq,hdiv,by omega⟩,hq3⟩
  have hne : (parents p).Nonempty := ⟨q,hmem⟩
  have hlt := (Finset.mem_filter.mp (Finset.min'_mem (parents p) hne)).2
  simp only [supplier, dif_pos hne] at h
  omega

structure Conditions (sel : Bool) (a : ℕ) (P : Finset ℕ) : Prop where
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3
  fixed : core sel ⊆ P
  closedEnds : ∀ p ∈ P, ¬257 ∣ p+1 ∧ ¬547 ∣ p+1
  balance : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p)
  hasThirteen : 13 ∈ P
  noNine : ∀ p∈P, p∉core sel → ¬9∣p+1
  no47 : 47∉P
  noForbid : forbid sel∉P
  no127 : 127∉P

theorem budget {sel a P} (C : Conditions sel a P) : ∑ p ∈ P \ core sel, cost p ≤ 2 := by
  have divcost (p : ℕ) : 3^(cost p) ∣ p+1 := by
    unfold cost
    split <;> (first | assumption | skip)
    split <;> (first | assumption | skip)
    split <;> simp_all
  have hd : 3^(∑ p ∈ P, cost p) ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => divcost p)
  have h7 : ∑ p ∈ P, cost p ≤ 7 := by
    by_contra! h
    have hm : 3^8 ∣ 2^(a+1)*2187*(∏ p ∈ P, p) :=
      C.balance ▸ (((Nat.pow_dvd_pow 3 h).trans hd).mul_left ((2^a+1)*2188))
    have hd' : 2187*3 ∣ 2187*(2^(a+1)*(∏ p ∈ P, p)) := by
      convert hm using 1 <;> ring
    have h3 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2187) hd'
    rcases Nat.prime_three.dvd_mul.mp h3 with h2 | hp
    · have := Nat.prime_three.dvd_of_dvd_pow h2
      norm_num at this
    · obtain ⟨p,hpP,hdiv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hp
      exact (C.primes p hpP).2.2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (C.primes p hpP).1).mp hdiv).symm
  have hs := Finset.sum_sdiff (f := cost) C.fixed
  have hc : ∑ p ∈ core sel, cost p = 5 := by cases sel <;> decide
  omega

def ab (p : ℕ) : ℚ := ((p:ℚ)+1)/p
def loss (p : ℕ) : ℚ := 1/((p:ℚ)+1)
def pathWeight (p : ℕ) : ℚ := 1/((p:ℚ)-1)
def upper : ℚ := 4374/2188
def lower : ℚ := upper*((2:ℚ)^64/((2:ℚ)^64+1))

structure Divisors (P : Finset ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ 3<p
  step : ∀ q, q.Prime → 3<q → ∀ p ∈ P, q∣p+1 → q∈P
  single : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ∀ r ∈ P, q∣p+1 → q∣r+1 → p=r
  sq : ∀ q, q.Prime → 3<q → ∀ p ∈ P, ¬q*q∣p+1

theorem divisors {sel a P} (C : Conditions sel a P) : Divisors P := by
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(C.primes p hp).1,(C.primes p hp).2.1⟩
  have eqn : (2^a+1)*(1+3^7)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^7*(∏ p ∈ P, p) := C.balance
  obtain ⟨step,_,single,_,_,sq,_,_⟩ := facts hP
    (prime_dvd_prime_pow (z := 3) (e := 7) Nat.prime_three) eqn
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    have pr := C.primes p hp
    have := pr.1.two_le
    exact ⟨pr.1,by omega⟩
  all_goals intro q pr gt
  · exact step q pr (by omega) (by simpa using (show q ≠ 3 by omega))
  · exact single q pr (by omega) (by simpa using (show q ≠ 3 by omega))
  · exact sq q pr (by omega) (by simpa using (show q ≠ 3 by omega))

theorem mass_interval {sel a P} (C : Conditions sel a P) (ha : 64 ≤ a) :
    lower ≤ ∏ p ∈ P, ab p ∧ (∏ p ∈ P, ab p) < upper := by
  have pos : (0:ℚ) < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos fun p hp => by
    exact_mod_cast (C.primes p hp).1.pos
  have castBal : ((2:ℚ)^a+1)*2188*(∏ p ∈ P, ((p:ℚ)+1)) =
      2^(a+1)*2187*(∏ p ∈ P, (p:ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.balance
    push_cast at h
    exact h
  have mass : (∏ p ∈ P, ab p) = upper*((2:ℚ)^a/((2:ℚ)^a+1)) := by
    simp only [ab,Finset.prod_div_distrib,upper]
    rw [pow_succ] at castBal
    have hp : 0 < (2:ℚ)^a+1 := by positivity
    field_simp
    linarith
  have grow : (2:ℚ)^64 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have hp : 0 < (2:ℚ)^a+1 := by positivity
  rw [mass]
  constructor
  · unfold lower
    apply mul_le_mul_of_nonneg_left _ (by norm_num [upper])
    apply (div_le_div_iff₀ (by positivity) hp).2
    nlinarith
  · have lt : (2:ℚ)^a/((2:ℚ)^a+1) < 1 := by
      apply (div_lt_iff₀ hp).2; linarith
    simpa using mul_lt_mul_of_pos_left lt (by norm_num [upper] : 0 < upper)

theorem mersenne_sum (R : Finset ℕ) :
    ∀ K : ℕ, 0<K → (∀ r ∈ R, K<r ∧ ∃ j : ℕ, r+1=2^j) →
    (∑ r ∈ R, 2*pathWeight r) ≤ 4/(K:ℚ) := by
  classical
  induction R using Finset.strongInduction with
  | H R ih =>
    intro K hk prop
    by_cases hn : R.Nonempty
    · let r := R.min' hn
      have hr : r∈R := Finset.min'_mem _ _
      obtain ⟨hkr,j,hj⟩ := prop r hr
      have rest : ∀ s ∈ R.erase r, 2*K<s ∧ ∃ e : ℕ, s+1=2^e := by
        intro s hs
        obtain ⟨hne,hsR⟩ := Finset.mem_erase.mp hs
        obtain ⟨_,e,he⟩ := prop s hsR
        have hlt : r<s := lt_of_le_of_ne (Finset.min'_le R s hsR) hne.symm
        have powLt : (2:ℕ)^j < 2^e := by omega
        have je : j<e := by
          by_contra! h
          exact (not_le_of_gt powLt) (Nat.pow_le_pow_right (by decide) h)
        have le := Nat.pow_le_pow_right (by decide : 0<2) (show j+1≤e by omega)
        rw [pow_succ,← hj,← he] at le
        exact ⟨by omega,e,he⟩
      have tail := ih _ (Finset.erase_ssubset hr) (2*K) (by omega) rest
      have kr : (K:ℚ)+1 ≤ r := by exact_mod_cast (show K+1≤r by omega)
      have kpos : 0<(K:ℚ) := by exact_mod_cast hk
      have root : 2*pathWeight r ≤ 2/(K:ℚ) := by
        unfold pathWeight
        rw [mul_one_div]
        apply (div_le_div_iff₀ (by linarith) kpos).2
        linarith
      rw [← Finset.sum_erase_add _ _ hr]
      push_cast at tail
      have half : 4/(2*(K:ℚ)) = 2/K := by field_simp; ring
      rw [half] at tail
      refine (add_le_add tail root).trans_eq ?_
      simp only [div_eq_mul_inv]
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
      positivity

structure Prefix (sel : Bool) (P Q : Finset ℕ) (F : List ℕ) (x b : ℕ) : Prop where
  sub : Q ⊆ P
  init : core sel ⊆ Q
  free : F.toFinset ⊆ Q
  cut : ∀ p ∈ P \ Q, x < p
  available : ∀ p ∈ P \ Q, ∀ s ∈ Q, s.Prime → 3<s → s∣p+1 → s∈F
  remaining : ∑ p ∈ P \ Q, cost p ≤ b
  two : b ≤ 2

theorem charged_sum {T F : Finset ℕ} (g : ℕ → ℕ) (v w r : ℕ → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : w 1=0)
    (hparent : ∀ p ∈ T, g p ≠ 1 → g p ∈ T ∪ F)
    (hinj : ∀ p ∈ T, ∀ q ∈ T, g p ≠ 1 → g p = g q → p = q)
    (hlocal : ∀ p ∈ T, v p + w p ≤ r p + w (g p)) :
    (∑ p ∈ T, v p) ≤ (∑ p ∈ T, r p) + ∑ s ∈ F, w s := by
  classical
  let S := T.filter (fun p => g p ≠ 1)
  have hST : S⊆T := Finset.filter_subset _ _
  have hfilter : ∑ p ∈ T, w (g p) = ∑ p ∈ S, w (g p) := by
    symm
    apply Finset.sum_subset hST
    intro p hp hn
    have eq : g p=1 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    rw [eq,hw1]
  have hsub : S.image g ⊆ T ∪ F := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hparent p (hST hp) (Finset.mem_filter.mp hp).2
  have himage : ∑ p ∈ S.image g, w p = ∑ p ∈ S, w (g p) := by
    apply Finset.sum_image
    intro p hp q hq eq
    exact hinj p (hST hp) q (hST hq) (Finset.mem_filter.mp hp).2 eq
  have hmass : ∑ p ∈ T, w (g p) ≤ (∑ p ∈ T, w p) + ∑ s ∈ F, w s := by
    rw [hfilter,←himage]
    calc
      _ ≤ ∑ p ∈ T ∪ F, w p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
      _ ≤ _ := by
        rw [← Finset.union_sdiff_self_eq_union,Finset.sum_union Finset.disjoint_sdiff]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun p _ _ => hw p))
  have h := Finset.sum_le_sum hlocal
  simp only [Finset.sum_add_distrib] at h
  linarith

theorem loss_sum {sel P Q F x b K} (D : Divisors P) (S : Prefix sel P Q F x b)
    (hk : 0<K) (cut : ∀ p ∈ P \ Q, K<p) :
    (∑ p ∈ P \ Q, loss p) ≤ (2*((F.length:ℚ)+b)+4)/K := by
  classical
  let T := P \ Q
  let w (p : ℕ) : ℚ := if p=1 then 0 else if p∈T then pathWeight p else 2/(K:ℚ)
  let pure (p : ℕ) : Prop := supplier p=1 ∧ cost p=0
  let r (p : ℕ) : ℚ := (p |> cost : ℚ) * (2/(K:ℚ)) + if pure p then 2*pathWeight p else 0
  have kpos : 0 < (K:ℚ) := by exact_mod_cast hk
  have ps {p : ℕ} (hp : p∈T) := D.prime p (Finset.mem_sdiff.mp hp).1
  have wk (p : ℕ) : 0 ≤ w p := by
    dsimp only [w]
    split
    · rfl
    · split
      · rename_i h
        have gt : 3<(p:ℚ) := by exact_mod_cast (ps h).2
        unfold pathWeight
        exact one_div_nonneg.mpr (by linarith)
      · positivity
  have inside {p : ℕ} (hp : p∈T) : w p=pathWeight p := by
    have g := (ps hp).2
    simp [w,hp,show p≠1 by omega]
  have pospath {p : ℕ} (hp : p∈T) : 0 ≤ pathWeight p := inside hp ▸ wk p
  have rootpos (p : ℕ) (hp : p∈T) : 0≤r p := by
    dsimp only [r]
    split <;> have := pospath hp <;> positivity
  have ht (p : ℕ) (hp : p∈T) (hne : supplier p≠1) :
      supplier p ∈ T ∪ F.toFinset := by
    obtain ⟨pr,gt,dv⟩ := parent_spec p hne
    by_cases qin : supplier p∈Q
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (S.available p hp _ qin pr gt dv))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨D.step _ pr gt p (Finset.mem_sdiff.mp hp).1 dv,qin⟩)
  have inj (p : ℕ) (hp : p∈T) (q : ℕ) (hq : q∈T) (hn : supplier p≠1)
      (he : supplier p=supplier q) : p=q := by
    obtain ⟨pr,gt,dv⟩ := parent_spec p hn
    exact D.single _ pr gt p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1 dv
      (he ▸ (parent_spec q (he ▸ hn)).2.2)
  have edge (p : ℕ) (hp : p∈T) : loss p+w p ≤ r p+w (supplier p) := by
    have gt : 3<(p:ℚ) := by exact_mod_cast (ps hp).2
    have pk : (K:ℚ)+1 ≤ p := by exact_mod_cast (show K+1≤p from cut p hp)
    have one : loss p ≤ pathWeight p := by
      unfold loss pathWeight
      apply one_div_le_one_div_of_le (by linarith) (by linarith)
    have kk : 2*pathWeight p ≤ 2/(K:ℚ) := by
      rw [pathWeight,mul_one_div]
      apply (div_le_div_iff₀ (by linarith) kpos).2
      linarith
    rw [inside hp]
    by_cases hs : supplier p=1
    · by_cases hz : cost p=0
      · simp [w,r,pure,hs,hz]
        linarith
      · have c1 : 1 ≤ (cost p:ℚ) := by exact_mod_cast (show 1≤cost p by omega)
        have c := le_mul_of_one_le_left (by positivity : 0≤2/(K:ℚ)) c1
        simp [w,r,pure,hs,hz]
        linarith
    · have non := rootpos p hp
      have bound : 2*pathWeight p ≤ w (supplier p) := by
        by_cases hT : supplier p∈T
        · rw [inside hT]
          obtain ⟨pr,hq,dv⟩ := parent_spec p hs
          have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega)
            (ps hp).1 (by have := (ps hp).2; omega) dv
          have le : 2*(supplier p : ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast two
          have gq : 3 < (supplier p:ℚ) := by exact_mod_cast hq
          rw [pathWeight,pathWeight,mul_one_div]
          apply (div_le_div_iff₀ (by linarith) (by linarith)).2
          linarith
        · simpa [w,hs,hT] using kk
      linarith
  have charge := charged_sum (T := T) (F := F.toFinset) supplier loss w r wk (by simp [w]) ht inj edge
  have free (p : ℕ) (hp : p∈F.toFinset) : w p ≤ 2/(K:ℚ) := by
    have ht : p∉T := fun h => (Finset.mem_sdiff.mp h).2 (S.free hp)
    by_cases h : p=1 <;> simp [w,h,ht] <;> positivity
  have fsum := Finset.sum_le_sum free
  simp only [Finset.sum_const,nsmul_eq_mul] at fsum
  have card : (F.toFinset.card:ℚ) ≤ F.length := by exact_mod_cast List.toFinset_card_le F
  have fbound := fsum.trans (mul_le_mul_of_nonneg_right card (by positivity))
  let R := T.filter pure
  have hR (p : ℕ) (hp : p∈R) : K<p ∧ ∃ j : ℕ, p+1=2^j := by
    obtain ⟨hT,hs,hz⟩ := Finset.mem_filter.mp hp
    refine ⟨cut p hT,two_pow_of_no_odd_prime ?_⟩
    intro q hq hn hd
    by_cases h3 : q=3
    · subst q
      by_cases h27 : 27 ∣ p+1 <;> by_cases h9 : 9 ∣ p+1 <;> simp [cost,h27,h9,hd] at hz
    · have := hq.two_le
      exact no_supplier p hs q hq (by omega) hd
  have ms := mersenne_sum R K hk hR
  have rs : ∑ p ∈ T, r p =
      ((∑ p ∈ T, cost p):ℚ) * (2/(K:ℚ)) + ∑ p ∈ R, 2*pathWeight p := by
    simp only [r,Finset.sum_add_distrib,←Finset.sum_mul, Nat.cast_sum,Finset.sum_filter,R]
  have ncost : ((∑ p ∈ T, cost p):ℚ) ≤ b := by exact_mod_cast S.remaining
  have cbound := mul_le_mul_of_nonneg_right ncost (by positivity : 0≤2/(K:ℚ))
  rw [rs] at charge
  change (∑ p ∈ T, loss p) ≤ _
  refine (charge.trans (add_le_add (add_le_add cbound ms) fbound)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

theorem loss_product (T : Finset ℕ) :
    1-(∑ p ∈ T, loss p) ≤ ∏ p ∈ T, (1-loss p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.sum_insert hq,Finset.prod_insert hq]
    have lo (p : ℕ) : 0 ≤ loss p := by unfold loss; positivity
    have hi : loss q ≤ 1 := by
      unfold loss
      apply (div_le_iff₀ (by positivity)).2
      simp
    have sum := Finset.sum_nonneg (s := T) (fun p _ => lo p)
    have bound := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hi)
    nlinarith [mul_nonneg (lo q) sum]

def allowance (F : List ℕ) (b : ℕ) : ℕ := 2*(F.length+b)+4

theorem tail_bound {sel P Q F x b K} (D : Divisors P) (S : Prefix sel P Q F x b)
    (hk : allowance F b<K) (cut : ∀ p ∈ P \ Q, K<p) :
    (∏ p ∈ P \ Q, ab p) ≤ (K:ℚ)/((K:ℚ)-(allowance F b:ℚ)) := by
  have kpos : 0<(K:ℚ) := by exact_mod_cast (show 0<K by omega)
  have slack : 0<(K:ℚ)-(allowance F b:ℚ) := by exact_mod_cast (sub_pos.mpr (show (allowance F b:ℚ)<K by exact_mod_cast hk))
  have sum : (∑ p ∈ P \ Q, loss p) ≤ (allowance F b:ℚ)/K := by
    simpa [allowance] using loss_sum D S (by omega : 0<K) cut
  have prodPos : 0 < ∏ p ∈ P \ Q, ab p := Finset.prod_pos fun p hp => by
    have pos : (0:ℚ)<p := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold ab
    positivity
  have inv : (∏ p ∈ P \ Q, (1-loss p)) = (∏ p ∈ P \ Q, ab p)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pos : 0<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold loss ab
    field_simp
    ring
  have lo := (sub_le_sub_left sum 1).trans (loss_product (P \ Q))
  rw [inv,← one_div,le_div_iff₀ prodPos] at lo
  apply (le_div_iff₀ slack).2
  field_simp at lo
  linarith


def doubles (cap : ℕ) : ℕ → ℕ → List ℕ
  | _,0 => []
  | u,t+1 => if cap<u then [] else u :: doubles cap (2*u) t

theorem doubles_complete {cap u e t : ℕ} (he : e<t) (hc : 2^e*u≤cap) :
    2^e*u ∈ doubles cap u t := by
  induction t generalizing u e with
  | zero => omega
  | succ t ih =>
    have hu : u≤cap := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hc
    rw [doubles,if_neg (by omega : ¬cap<u)]
    cases e with
    | zero => simp
    | succ e =>
      apply List.mem_cons_of_mem
      have eq : 2^(e+1)*u = 2^e*(2*u) := by rw [pow_succ]; ring
      rw [eq] at hc ⊢
      exact ih (by omega) hc

def aboveDoubles (x K u : ℕ) : List ℕ :=
  if K+1<u then []
  else
    let j := if x+1<u then 0 else ((x+1)/u).log2+1
    doubles (K+1) (2^j*u) ((K+1).log2+1-j)

theorem above_complete {x K u e : ℕ} (hu : 0<u) (hlo : x+1<2^e*u) (hhi : 2^e*u≤K+1) :
    2^e*u ∈ aboveDoubles x K u := by
  let j := if x+1<u then 0 else ((x+1)/u).log2+1
  have hj : j≤e := by
    dsimp only [j]
    split
    · omega
    · rename_i h
      have hd : 0<(x+1)/u := Nat.div_pos (by omega) hu
      by_contra! bad
      have bound := (Nat.le_log2 hd.ne').mp (show e≤((x+1)/u).log2 by omega)
      have := (Nat.le_div_iff_mul_le hu).mp bound
      omega
  have el : e≤(K+1).log2 := (Nat.le_log2 (by omega)).mpr ((Nat.le_mul_of_pos_right _ hu).trans hhi)
  have heq : 2^(e-j)*(2^j*u)=2^e*u := by
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel hj]
  have block := doubles_complete (by omega : e-j<(K+1).log2+1-j)
    (heq ▸ hhi : 2^(e-j)*(2^j*u)≤K+1)
  have us : u≤K+1 := (Nat.le_mul_of_pos_left u (by positivity : 0<2^e)).trans hhi
  dsimp only [aboveDoubles]
  rw [if_neg (by omega : ¬K+1<u)]
  rw [←heq]
  exact block


/-- A large factor rules out its whole branch of subset products. -/
def limitedProducts : List ℕ → ℕ → List ℕ
  | [],_ => [1]
  | s::ss,cap =>
    let without := limitedProducts ss cap
    if s=0 ∨ cap<s then without else without ++ (limitedProducts ss (cap/s)).map (s*·)

theorem limited_complete (F : List ℕ) (U : Finset ℕ) (sub : U ⊆ F.toFinset)
    {cap : ℕ} (positive : 0<∏q∈U,q) (limit : (∏q∈U,q)≤cap) :
    (∏ q∈U,q) ∈ limitedProducts F cap := by
  classical
  induction F generalizing U cap with
  | nil =>
    have := Finset.subset_empty.mp (by simpa using sub : U⊆∅)
    simp [this,limitedProducts]
  | cons s tail ih =>
    by_cases mem : s∈U
    · let V := U.erase s
      have sv : V⊆tail.toFinset := by
        intro r hr
        obtain ⟨neq,hin⟩ := Finset.mem_erase.mp hr
        simpa [neq] using sub hin
      have eq : s*(∏r∈V,r) = ∏q∈U,q := by
        rw [mul_comm]; exact Finset.prod_erase_mul U (fun r => r) mem
      have prodPos : 0<s*(∏r∈V,r) := eq ▸ positive
      have posS : 0<s := Nat.pos_of_mul_pos_right prodPos
      have posV : 0<∏r∈V,r := Nat.pos_of_mul_pos_left prodPos
      have fits : s*(∏r∈V,r)≤cap := eq ▸ limit
      have sc : s≤cap := (Nat.le_mul_of_pos_right s posV).trans fits
      have div : (∏r∈V,r)≤cap/s := (Nat.le_div_iff_mul_le posS).mpr (by rwa [mul_comm])
      rw [limitedProducts,if_neg (by omega : ¬(s=0 ∨ cap<s))]
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨_,ih _ sv posV div,eq⟩
    · have st : U⊆tail.toFinset := by
        intro r hr
        have ne : r≠s := fun e => mem (e ▸ hr)
        simpa [ne] using sub hr
      have keep := ih _ st positive limit
      rw [limitedProducts]
      split
      · exact keep
      · exact List.mem_append_left _ keep


def shifts (F : List ℕ) (b x K : ℕ) : List (ℕ×ℕ) :=
  (limitedProducts F.reverse ((K+1)/2)).flatMap fun d =>
    (List.range (b+1)).flatMap fun v =>
      (aboveDoubles x K (2*3^v*d)).map fun y => (y-1,v)

theorem exact_three {p : ℕ} (h : cost p≤2) :
    (p+1).factorization 3 = cost p := by
  have nz : p+1 ≠ 0 := by omega
  have no27 : ¬27∣p+1 := by
    intro hd
    simp [cost,hd] at h
  have not3 : ¬3≤(p+1).factorization 3 := fun hh =>
    no27 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
  by_cases h9 : 9∣p+1
  · have ge : 2≤(p+1).factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp h9
    simp [cost,no27,h9]; omega
  · have lt : ¬2≤(p+1).factorization 3 := fun hh =>
      h9 ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mpr hh)
    by_cases h3 : 3∣p+1
    · have ge : 1≤(p+1).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization nz).mp (by simpa using h3)
      simp [cost,no27,h9,h3]; omega
    · simp [cost,no27,h9,h3,Nat.factorization_eq_zero_of_not_dvd h3]

theorem shift_available {sel P Q F x b K p} (D : Divisors P) (S : Prefix sel P Q F x b)
    (hp : p ∈ P \ Q) (available : parents p ⊆ F.toFinset) (lim : p≤K) :
    (p,cost p) ∈ shifts F b x K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime,pgt⟩ := D.prime p pP
  have hcost : cost p≤b := (Finset.single_le_sum (f := cost)
    (fun i _ => Nat.zero_le (cost i)) hp).trans S.remaining
  have nz : p+1≠0 := by omega
  let U := parents p
  have sub : U⊆F.toFinset := available
  have ones (q : ℕ) (hq : q∈U) : (p+1).factorization q=1 := by
    obtain ⟨hm,gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have ge : 1≤(p+1).factorization q := (pr.pow_dvd_iff_le_factorization nz).mp (by simpa using dv)
    have lt : ¬2≤(p+1).factorization q := fun hh =>
      D.sq q pr gt p pP (by simpa [pow_two] using (pr.pow_dvd_iff_le_factorization nz).mpr hh)
    omega
  have not2 : 2∉U := by simp [U,parents]
  have not3 : 3∉U := by simp [U,parents]
  have ext : (p+1).primeFactors ⊆ insert 2 (insert 3 U) := by
    intro q hq
    have gt := (Nat.prime_of_mem_primeFactors hq).two_le
    by_cases e2 : q=2
    · simp [e2]
    by_cases e3 : q=3
    · simp [e3]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hq,by omega⟩))
  have big := Finset.prod_subset (f := fun q => q^(p+1).factorization q) ext (by
    intro q _ hq
    have z : (p+1).factorization q=0 := Finsupp.notMem_support_iff.mp hq
    simp [z])
  have fac := (Nat.prod_primeFactors_pow_factorization nz).trans big
  rw [Finset.prod_insert (by simp [not2]),Finset.prod_insert not3] at fac
  have expo : (∏ q ∈ U, q^(p+1).factorization q) = ∏ q ∈ U, q :=
    Finset.prod_congr rfl fun q hq => by rw [ones q hq,pow_one]
  rw [expo,exact_three (hcost.trans S.two)] at fac
  have even : 2 ∣ p+1 := by
    obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
    exact ⟨k+1,by omega⟩
  have epos : 1 ≤ (p+1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp (by simpa using even)
  obtain ⟨e,ee⟩ : ∃ e, (p+1).factorization 2=e+1 := ⟨(p+1).factorization 2-1,by omega⟩
  rw [ee,pow_succ] at fac
  let u := 2*3^(cost p)*(∏ q ∈ U, q)
  have eq : 2^e*u=p+1 := by dsimp [u]; rw [fac]; ring
  have nonzero : u≠0 := by intro z; rw [z,mul_zero] at eq; omega
  have low := S.cut p hp
  apply List.mem_flatMap.mpr
  have pU : 0 < ∏q∈U,q := Finset.prod_pos (fun r hr => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos)
  have fU : (∏q∈U,q) ≤ (K+1)/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
    have base : 2*(∏q∈U,q) ≤ u := by
      dsimp only [u]
      have := Nat.one_le_pow (cost p) 3 (by decide)
      nlinarith
    have ue : u≤2^e*u := Nat.le_mul_of_pos_left _ (by positivity)
    rw [eq] at ue
    omega
  refine ⟨_,limited_complete F.reverse U (by simpa using sub) pU fU,List.mem_flatMap.mpr ⟨cost p,List.mem_range.mpr (by omega),?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨_,above_complete (by omega : 0<u) (by omega : x+1<2^e*u) (by omega : 2^e*u≤K+1),by
    change (2^e*u-1,cost p) = (p,cost p)
    simp [eq]⟩

theorem shift_complete {sel P Q F x b K p} (D : Divisors P) (S : Prefix sel P Q F x b)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p≤r) (lim : p≤K) :
    (p,cost p) ∈ shifts F b x K := by
  have pP := (Finset.mem_sdiff.mp hp).1
  obtain ⟨prime,pgt⟩ := D.prime p pP
  let U := parents p
  have sub : U⊆F.toFinset := by
    intro q hq
    obtain ⟨hm,gt⟩ := Finset.mem_filter.mp hq
    have pr := Nat.prime_of_mem_primeFactors hm
    have dv := Nat.dvd_of_mem_primeFactors hm
    have inP := D.step q pr gt p pP dv
    have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega) prime (by omega) dv
    have inQ : q∈Q := by
      by_contra hn
      have := least q (Finset.mem_sdiff.mpr ⟨inP,hn⟩)
      omega
    exact List.mem_toFinset.mpr (S.available p hp q inQ pr gt dv)
  exact shift_available D S hp sub lim

structure State where
  cut : ℕ
  free : List ℕ
  budget : ℕ
  num : ℕ
  den : ℕ
  deriving DecidableEq

def advance (s : State) (z : ℕ × ℕ) : State :=
  ⟨z.1, (s.free.filter (fun i => !(decide (i ∣ z.1+1)))) ++ [z.1],
    s.budget-z.2,s.num*(z.1+1),s.den*z.1⟩

structure Fits {sel a P} (_C : Conditions sel a P) (Q : Finset ℕ) (s : State) : Prop where
  pref : Prefix sel P Q s.free s.cut s.budget
  positive : 0<s.den
  ratio : (∏ q ∈ Q, ab q) = (s.num:ℚ)/s.den

theorem can_advance {sel a P Q s p} {C : Conditions sel a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p ∈ P \ Q) (least : ∀ r ∈ P \ Q, p≤r) :
    Fits C (insert p Q) (advance s (p,cost p)) := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have pg := (D.prime p pP).2
  have old {r : ℕ} (hr : r ∈ P \ insert p Q) : r∈P\Q ∧ r≠p := by
    rw [Finset.sdiff_insert] at hr
    exact ⟨(Finset.mem_erase.mp hr).2,(Finset.mem_erase.mp hr).1⟩
  have costLe : cost p≤ s.budget :=
    (Finset.single_le_sum (f := cost) (fun i _ => Nat.zero_le (cost i)) hp).trans H.pref.remaining
  constructor
  · constructor
    · exact Finset.insert_subset pP H.pref.sub
    · exact H.pref.init.trans (Finset.subset_insert _ _)
    · intro q hq
      simp only [advance,List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton] at hq
      rcases hq with h|eq
      · exact Finset.mem_insert_of_mem (H.pref.free (List.mem_toFinset.mpr h.1))
      · exact eq ▸ Finset.mem_insert_self _ _
    · intro q hq
      exact lt_of_le_of_ne (least q (old hq).1) (old hq).2.symm
    · intro r hr q hq pr gt dv
      simp only [advance,List.mem_append,List.mem_filter,List.mem_singleton]
      rcases Finset.mem_insert.mp hq with eq|qin
      · exact Or.inr eq
      · left
        refine ⟨H.pref.available r (old hr).1 q qin pr gt dv,?_⟩
        have no : ¬q∣p+1 := fun hd => (old hr).2
          (D.single q pr gt r (Finset.mem_sdiff.mp (old hr).1).1 p pP dv hd)
        simp [no]
    · change ∑ r ∈ P \ insert p Q, cost r ≤ s.budget-cost p
      rw [Finset.sdiff_insert]
      have eq := Finset.sum_erase_add (P \ Q) cost hp
      have := H.pref.remaining
      omega
    · exact (Nat.sub_le _ _).trans H.pref.two
  · exact Nat.mul_pos H.positive (by omega)
  · rw [Finset.prod_insert pQ,H.ratio]
    change ab p * ((s.num:ℚ)/s.den) = ((s.num*(p+1):ℕ):ℚ)/((s.den*p:ℕ):ℚ)
    push_cast
    have pp : 0 < (p:ℚ) := by exact_mod_cast (show 0<p by omega)
    have den : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
    unfold ab
    field_simp

def lowNum : ℕ := 4374*2^64
def lowDen : ℕ := 2188*(2^64+1)
def above (s : State) : Bool := decide (4374*s.den ≤ 2188*s.num)
def threshold (s : State) : ℕ := max s.cut
  (allowance s.free s.budget*lowNum*s.den/(lowNum*s.den-lowDen*s.num)+1)
def adequate (s : State) (k : ℕ) : Bool := decide
  (allowance s.free s.budget<k ∧ s.num*lowDen*k < lowNum*s.den*(k-allowance s.free s.budget))

theorem impossible_above {sel a P Q s} {C : Conditions sel a P} (D : Divisors P) (ha : 64≤a)
    (H : Fits C Q s) (high : above s = true) : False := by
  have test : 4374*s.den ≤ 2188*s.num := of_decide_eq_true high
  have den : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
  have qt : upper ≤ (s.num:ℚ)/s.den := by
    unfold upper
    apply (div_le_div_iff₀ (by norm_num) den).2
    exact_mod_cast (by simpa [Nat.mul_comm] using test : 4374*s.den≤ s.num*2188)
  have mass := (mass_interval C ha).2
  have hq := Finset.prod_le_prod_of_subset_of_one_le (f := ab) H.pref.sub
    (fun p h => by unfold ab; positivity)
    (fun p hp _ => by
      have pos : (0:ℚ)<p := by exact_mod_cast (D.prime p hp).1.pos
      unfold ab
      apply (le_div_iff₀ pos).2; linarith)
  rw [H.ratio] at hq
  exact (not_lt_of_ge (qt.trans hq)) mass

theorem least_below {sel a P Q s k} {C : Conditions sel a P} (D : Divisors P) (ha : 64≤a)
    (H : Fits C Q s) (valid : adequate s k=true) :
    ∃ p ∈ P \ Q, (∀ r ∈ P \ Q, p≤r) ∧ p≤k := by
  have facts := of_decide_eq_true valid
  change allowance s.free s.budget<k ∧
    s.num*lowDen*k < lowNum*s.den*(k-allowance s.free s.budget) at facts
  obtain ⟨hk,num⟩ := facts
  have existsSmall : ∃p∈P\Q, p≤k := by
    by_contra! no
    have bd := tail_bound D H.pref hk no
    have eq := Finset.prod_sdiff (f := ab) H.pref.sub
    rw [H.ratio] at eq
    have pos : 0 < (s.den:ℚ) := by exact_mod_cast H.positive
    have ck : (allowance s.free s.budget:ℚ) < k := by exact_mod_cast hk
    have cross : (s.num:ℚ)*lowDen*k < (lowNum:ℚ)*s.den*((k:ℚ)-allowance s.free s.budget) := by
      rw [← Nat.cast_sub hk.le]
      exact_mod_cast num
    have marker : lower = (lowNum:ℚ)/lowDen := by norm_num [lower,upper,lowNum,lowDen]
    have rat : (k:ℚ)/((k:ℚ)-allowance s.free s.budget)*((s.num:ℚ)/s.den) < lower := by
      rw [marker,div_mul_div_comm]
      apply (div_lt_div_iff₀ (mul_pos (sub_pos.mpr ck) pos) (by norm_num [lowDen])).2
      linarith
    have h := (mul_le_mul_of_nonneg_right bd (by positivity : 0≤(s.num:ℚ)/s.den)).trans_lt rat
    rw [eq] at h
    exact (not_lt_of_ge (mass_interval C ha).1) h
  obtain ⟨p,hp,lim⟩ := existsSmall
  let q := (P\Q).min' ⟨p,hp⟩
  exact ⟨q,Finset.min'_mem _ _,fun r hr => Finset.min'_le _ r hr,(Finset.min'_le _ p hp).trans lim⟩

def properFactor (q d : ℕ) : Bool := decide (1<d ∧ d<q ∧ d∣q)


def keep (sel : Bool) (factor : ℕ → ℕ) (s : State) (q : ℕ) : Bool :=
  (decide (547<q) || decide (q∉core sel ∧ q≠47 ∧ q≠forbid sel ∧ q≠127)) && decide (¬9∣q+1) && !(properFactor q (factor q))

theorem keep_prime {sel a P Q s p} {C : Conditions sel a P} (D : Divisors P) (H : Fits C Q s)
    (hp : p∈P\Q) (factor : ℕ → ℕ) : keep sel factor s p = true := by
  obtain ⟨pP,pQ⟩ := Finset.mem_sdiff.mp hp
  have no (d : ℕ) : properFactor p d=false := by
    apply decide_eq_false
    rintro ⟨gt,lt,dv⟩
    rcases (Nat.dvd_prime (D.prime p pP).1).mp dv with eq|eq <;> omega
  have pc : p∉core sel := fun h => pQ (H.pref.init h)
  have nine := C.noNine p pP pc
  have n47 : p≠47 := fun eq => C.no47 (eq ▸ pP)
  have nf : p≠forbid sel := fun eq => C.noForbid (eq ▸ pP)
  have n127 : p≠127 := fun eq => C.no127 (eq ▸ pP)
  simp [keep,pc,nine,no,n47,nf,n127]

def massCut (s : State) : ℕ :=
  max s.cut (2188*s.num/(4374*s.den-2188*s.num))

theorem mass_prefix {sel a P Q s p} {C : Conditions sel a P} (D : Divisors P)
    (H : Fits C Q s) (ha : 64≤a) (hp : p∈P\Q) (least : ∀ r∈P\Q,p≤r) :
    Prefix sel P Q s.free (massCut s) s.budget := by
  have nxt := can_advance D H hp least
  have good : 2188*(s.num*(p+1)) < 4374*(s.den*p) := by
    by_contra! bad
    exact impossible_above D ha nxt (decide_eq_true bad)
  let X := 2188*s.num
  let Y := 4374*s.den
  have bound : X*(p+1)<Y*p := by simpa only [X,Y,Nat.mul_assoc] using good
  have xy : X<Y := by
    by_contra! bad
    have lo := Nat.mul_le_mul_right p bad
    rw [Nat.mul_succ] at bound
    omega
  have split : Y=(Y-X)+X := (Nat.sub_add_cancel xy.le).symm
  have limit : X<(Y-X)*p := by
    have expanded : X*(p+1)<((Y-X)+X)*p := by rwa [←split]
    simp only [Nat.add_mul,Nat.mul_succ] at expanded
    omega
  have low : X/(Y-X)<p := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt xy)).mpr
    (by simpa only [Nat.mul_comm] using limit)
  exact {H.pref with cut := fun r hr => (max_lt (H.pref.cut r hr) (low.trans_le (least r hr)))}

def branches (sel : Bool) (factor : ℕ → ℕ) (s : State) (k : ℕ) : List State :=
  ((shifts s.free s.budget (massCut s) k).filter (fun z => keep sel factor s z.1)).map (advance s)

def impossible (sel : Bool) (s : State) : Prop :=
  ∀ a P, ∀ C : Conditions sel a P, 64≤a → ∀ Q, ¬ Fits C Q s

theorem branch_sound {sel} {s : State} {k : ℕ} (factor : ℕ → ℕ) (valid : adequate s k=true)
    (next : ∀ t ∈ branches sel factor s k, impossible sel t) : impossible sel s := by
  intro a P C ha Q fit
  obtain ⟨p,hp,least,lim⟩ := least_below (divisors C) ha fit valid
  apply next (advance s (p,cost p)) _ a P C ha (insert p Q) (can_advance (divisors C) fit hp least)
  apply List.mem_map.mpr
  refine ⟨(p,cost p),List.mem_filter.mpr ⟨?_,keep_prime (divisors C) fit hp factor⟩,rfl⟩
  exact shift_complete (divisors C) (mass_prefix (divisors C) fit ha hp least) hp least lim


def initial (sel : Bool) : State :=
  ⟨3, if sel then [37,61,103] else [31,73,103], 2, ∏ p ∈ core sel, (p+1), ∏ p ∈ core sel, p⟩

theorem start {sel a P} (C : Conditions sel a P) : Fits C (core sel) (initial sel) := by
  let D := divisors C
  constructor
  · constructor
    · exact C.fixed
    · exact Finset.Subset.rfl
    · cases sel <;> decide
    · intro p hp
      exact (D.prime p (Finset.mem_sdiff.mp hp).1).2
    · intro p hp q hq pr gt dv
      obtain ⟨pP,pc⟩ := Finset.mem_sdiff.mp hp
      have fixed (s t : ℕ) (hs : s.Prime) (hg : 3<s) (ht : t∈core sel) (hd : s∣t+1) (h : s∣p+1) : False :=
        pc ((D.single s hs hg p pP t (C.fixed ht) h hd) ▸ ht)
      cases sel <;> simp only [core,Finset.mem_insert,Finset.mem_singleton] at hq
      · rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (fixed 5 19 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 11 43 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 13 103 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 19 37 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
        · decide
        · exact False.elim (fixed 37 73 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 43 257 pr gt (by decide) (by decide) dv)
        · decide
        · decide
        · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
        · exact False.elim ((C.closedEnds p pP).1 dv)
        · exact False.elim ((C.closedEnds p pP).2 dv)
      · rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact False.elim (fixed 5 19 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 7 13 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 11 43 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 13 103 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 19 37 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 23 137 pr gt (by decide) (by decide) dv)
        · exact False.elim (fixed 31 61 pr gt (by decide) (by decide) dv)
        · decide
        · exact False.elim (fixed 43 257 pr gt (by decide) (by decide) dv)
        · decide
        · decide
        · exact False.elim (fixed 137 547 pr gt (by decide) (by decide) dv)
        · exact False.elim ((C.closedEnds p pP).1 dv)
        · exact False.elim ((C.closedEnds p pP).2 dv)
    · exact budget C
    · cases sel <;> decide
  · cases sel <;> decide
  · cases sel <;> decide +kernel

end OMA.SuppliersF.Search

namespace OMA.SuppliersF.Search

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_of_no_odd_prime)

/-- Each unknown prime follows an unknown factor of its successor if one exists. -/
def inner (T : Finset ℕ) (p : ℕ) : ℕ :=
  if h : (parents p ∩ T).Nonempty then (parents p ∩ T).min' h else 1

theorem inner_mem {T : Finset ℕ} {p : ℕ} (h : inner T p ≠ 1) :
    inner T p ∈ parents p ∩ T := by
  by_cases ne : (parents p ∩ T).Nonempty
  · simpa [inner,ne] using Finset.min'_mem (parents p ∩ T) ne
  · simp [inner,ne] at h

theorem inner_empty {T : Finset ℕ} {p : ℕ} (h : inner T p = 1) :
    ∀ q ∈ parents p, q ∉ T := by
  intro q hp hT
  have ne : (parents p ∩ T).Nonempty := ⟨q,Finset.mem_inter.mpr ⟨hp,hT⟩⟩
  have hm := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.min'_mem _ ne)).1).2
  simp only [inner,dif_pos ne] at h
  omega

theorem parent_divides {p q : ℕ} (hm : q∈parents p) : q.Prime ∧ 3<q ∧ q∣p+1 := by
  obtain ⟨hf,gt⟩ := Finset.mem_filter.mp hm
  exact ⟨Nat.prime_of_mem_primeFactors hf,gt,Nat.dvd_of_mem_primeFactors hf⟩

theorem root_available {sel P Q F x b} (D : Divisors P) (S : Prefix sel P Q F x b)
    {p : ℕ} (hp : p ∈ P\Q) (root : inner (P\Q) p=1) : parents p ⊆ F.toFinset := by
  intro q hq
  obtain ⟨pr,gt,dv⟩ := parent_divides hq
  have inP := D.step q pr gt p (Finset.mem_sdiff.mp hp).1 dv
  have inQ : q ∈ Q := by
    by_contra miss
    exact inner_empty root q hq (Finset.mem_sdiff.mpr ⟨inP,miss⟩)
  exact List.mem_toFinset.mpr (S.available p hp q inQ pr gt dv)

/-- No known prime can be charged by two different roots. -/
theorem total_parent_prices {P R F : Finset ℕ} (D : Divisors P) (Rsub : R ⊆ P)
    (avail : ∀ p ∈ R, parents p ⊆ F) (price : ℕ → ℚ) (pos : ∀ q, 0≤price q) :
    (∑ p ∈ R, ∑ q ∈ parents p, price q) ≤ ∑ q ∈ F, price q := by
  classical
  have expand (p : ℕ) (hp : p∈R) :
      (∑ q ∈ parents p, price q) = ∑ q ∈ F, if q ∈ parents p then price q else 0 := by
    rw [← Finset.sum_filter]
    have eq : F.filter (· ∈ parents p) = parents p := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨avail p hp h,h⟩⟩
    rw [eq]
  calc
    _ = ∑ p ∈ R, ∑ q ∈ F, if q ∈ parents p then price q else 0 := Finset.sum_congr rfl expand
    _ = ∑ q ∈ F, ∑ p ∈ R, if q ∈ parents p then price q else 0 := Finset.sum_comm
    _ ≤ ∑ q ∈ F, price q := by
      apply Finset.sum_le_sum
      intro q _
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have unique : (R.filter (fun p => q∈parents p)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro p hp t ht
        obtain ⟨pR,pq⟩ := Finset.mem_filter.mp hp
        obtain ⟨tR,tq⟩ := Finset.mem_filter.mp ht
        obtain ⟨pr,gt,dv⟩ := parent_divides pq
        exact D.single q pr gt p (Rsub pR) t (Rsub tR) dv (parent_divides tq).2.2
      have k : ((R.filter (fun p => q∈parents p)).card:ℚ) ≤ 1 := by exact_mod_cast unique
      simpa using mul_le_mul_of_nonneg_right k (pos q)

def roots (T : Finset ℕ) : Finset ℕ := T.filter (fun p => inner T p=1)

/-- The unknown primes decompose into paths starting at roots. A potential
for the unused part of each path cancels once along each internal edge. -/
theorem forest_loss {P T : Finset ℕ} (D : Divisors P) (sub : T ⊆ P)
    (weight : ℕ → ℚ) (nonneg : ∀ p∈T, 0≤weight p)
    (edge : ∀ p ∈ T, ∀ q ∈ parents p, q∈T → loss p+weight p ≤ weight q) :
    (∑ p∈T, loss p) ≤ ∑ p∈roots T, (loss p+weight p) := by
  classical
  let g := inner T
  let w (p : ℕ) := if p∈T then weight p else 0
  let r (p : ℕ) := if g p=1 then loss p+weight p else 0
  have one : 1∉T := by
    intro h
    have := (D.prime 1 (sub h)).2
    omega
  have wp (p : ℕ) : 0≤w p := by
    by_cases hp : p∈T <;> simp [w,hp,nonneg p]
  have parent (p : ℕ) (_ : p∈T) (hn : g p≠1) : g p∈T∪(∅:Finset ℕ) := by
    exact Finset.mem_union_left _ (Finset.mem_inter.mp (inner_mem hn)).2
  have inj (p : ℕ) (hp : p∈T) (q : ℕ) (hq : q∈T) (hn : g p≠1) (eq : g p=g q) : p=q := by
    obtain ⟨pr,gt,dv⟩ := parent_divides (Finset.mem_inter.mp (inner_mem hn)).1
    have hnq : g q ≠ 1 := eq ▸ hn
    have dvq := (parent_divides (Finset.mem_inter.mp (inner_mem hnq)).1).2.2
    change g q ∣ q+1 at dvq
    have same : g p ∣ q+1 := eq ▸ dvq
    exact D.single _ pr gt p (sub hp) q (sub hq) dv same
  have local_bound (p : ℕ) (hp : p∈T) : loss p+w p ≤ r p+w (g p) := by
    by_cases hn : g p=1
    · simp [w,r,hp,hn,one]
    · obtain ⟨hm,ht⟩ := Finset.mem_inter.mp (inner_mem hn)
      have ht' : g p ∈ T := ht
      simpa [w,r,hp,hn,ht'] using edge p hp (g p) hm ht
  have bound := charged_sum g loss w r wp (by simp [w,one]) parent inj local_bound
  simpa [roots,r,g,Finset.sum_filter] using bound

abbrev bare (p : ℕ) : Prop := parents p=∅ ∧ cost p=0

theorem bare_power {p : ℕ} (hp : bare p) : ∃ j : ℕ, p+1=2^j := by
  apply two_pow_of_no_odd_prime
  intro q pr odd dv
  by_cases eq : q=3
  · subst q
    obtain ⟨_,hz⟩ := hp
    by_cases h : 27∣p+1 <;> by_cases k : 9∣p+1 <;> simp [cost,h,k,dv] at hz
  · have := pr.two_le
    have hm : q ∈ parents p := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,by omega⟩
    simpa [hp.1] using hm

/-- A separate price for each available odd prime, a common price for a factor
of three, and a geometric estimate for roots of the form 2^j-1. -/
theorem priced_loss {sel P Q F x b M} (D : Divisors P) (S : Prefix sel P Q F x b)
    (weight price : ℕ → ℚ) (price3 : ℚ) (wpos : ∀ p∈P\Q, 0≤weight p)
    (upos : ∀ q, 0≤price q) (tpos : 0≤price3) (mpos : 0<M)
    (edge : ∀ p ∈ P\Q, ∀ q ∈ parents p, q∈P\Q → loss p+weight p ≤ weight q)
    (barebound : ∀ p ∈ roots (P\Q), bare p → M<p ∧ loss p+weight p ≤ 2*pathWeight p)
    (rootbound : ∀ p ∈ roots (P\Q), ¬bare p → loss p+weight p ≤
      (cost p:ℚ)*price3 + ∑ q ∈ parents p, price q) :
    (∑ p∈P\Q, loss p) ≤ (b:ℚ)*price3 + (∑ q∈F.toFinset, price q) + 4/(M:ℚ) := by
  classical
  let T := P\Q
  let R := roots T
  let B := R.filter bare
  have rt : R⊆T := Finset.filter_subset _ _
  have sub : T⊆P := Finset.sdiff_subset
  have sp := total_parent_prices D (rt.trans sub)
    (fun p hp => root_available D S (rt hp) (Finset.mem_filter.mp hp).2) price upos
  have sb : (∑ p∈R, cost p) ≤ b := (Finset.sum_le_sum_of_subset_of_nonneg rt
    (fun p _ _ => Nat.zero_le (cost p))).trans S.remaining
  have sc : ((∑ p∈R, cost p):ℚ)*price3 ≤ (b:ℚ)*price3 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast sb) tpos
  have bm := mersenne_sum B M mpos (fun p hp =>
    ⟨(barebound p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2).1,
      bare_power (Finset.mem_filter.mp hp).2⟩)
  have point (p : ℕ) (hp : p∈R) : loss p+weight p ≤
      (cost p:ℚ)*price3 + (∑ q∈parents p,price q) + (if bare p then 2*pathWeight p else 0) := by
    by_cases hb : bare p
    · rw [if_pos hb]
      have non : 0 ≤ ∑ q∈parents p,price q := Finset.sum_nonneg (fun q _ => upos q)
      have nc : 0≤(cost p:ℚ)*price3 := mul_nonneg (by positivity) tpos
      linarith [(barebound p hp hb).2]
    · simpa [hb] using rootbound p hp hb
  have sums := Finset.sum_le_sum point
  have exactSum : (∑ p∈R, ((cost p:ℚ)*price3+(∑ q∈parents p,price q)+
      (if bare p then 2*pathWeight p else 0))) =
      ((∑ p∈R,cost p):ℚ)*price3 + (∑ p∈R,∑ q∈parents p,price q) +
      (∑ p∈B,2*pathWeight p) := by
    simp only [Finset.sum_add_distrib,Finset.sum_mul,Nat.cast_sum,B,Finset.sum_filter]
  exact (((forest_loss D sub weight wpos edge).trans sums).trans_eq exactSum).trans
    (add_le_add (add_le_add sc sp) bm)

theorem ordinary_edge {P : Finset ℕ} (D : Divisors P) {p q : ℕ} (hp : p∈P)
    (hq : q∈parents p) : loss p+pathWeight p ≤ pathWeight q := by
  obtain ⟨pr,gt,dv⟩ := parent_divides hq
  obtain ⟨pp,pg⟩ := D.prime p hp
  have tw := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pr (by omega)
    pp (by omega) dv
  have h : 2*(q:ℚ) ≤ (p:ℚ)+1 := by exact_mod_cast tw
  have qp : 3<(q:ℚ) := by exact_mod_cast gt
  have pq : 3<(p:ℚ) := by exact_mod_cast pg
  have first : loss p ≤ pathWeight p :=
    one_div_le_one_div_of_le (by linarith : 0<(p:ℚ)-1) (by linarith)
  have second : 2*pathWeight p ≤ pathWeight q := by
    rw [pathWeight,pathWeight,mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    linarith
  linarith

end OMA.SuppliersF.Search


namespace OMA.SuppliersF.Search

def unit : ℕ := 2^128

structure Offer where
  k : ℕ
  h : ℕ
  m : ℕ
  three : ℕ
  tickets : List (ℕ × ℕ)
  deriving Inhabited

def Offer.ticket (o : Offer) (p : ℕ) : ℕ := (o.tickets.lookup p).getD 0

def users (s : State) (p : ℕ) : Finset ℕ := s.free.toFinset.filter (fun q => q∣p+1)

def payment (s : State) (o : Offer) (p v : ℕ) : ℕ :=
  v*o.three + ∑ q∈users s p, o.ticket q

def pool (s : State) (o : Offer) : ℕ := s.budget*o.three + ∑ q∈s.free.toFinset, o.ticket q

def auditRow (sel : Bool) (factor : ℕ → ℕ) (s : State) (o : Offer) (z : ℕ × ℕ) : Bool :=
  !keep sel factor s z.1 ||
  if z.2=0 ∧ users s z.1=∅ then decide (o.m<z.1)
  else decide (2*unit≤(z.1-1)*payment s o z.1 z.2)

def affordable (s : State) (o : Offer) : Bool := decide
  ((pool s o*o.m+4*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit)

def offerOK (sel : Bool) (factor : ℕ → ℕ) (s : State) (o : Offer) : Bool :=
  decide (0<o.m ∧ o.m≤o.h ∧ 2*unit≤o.h*o.three ∧
    ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q) && affordable s o &&
  (shifts s.free s.budget o.k o.h).all (auditRow sel factor s o)

theorem all_users {sel P Q F x b} (D : Divisors P) (S : Prefix sel P Q F x b)
    {p : ℕ} (hp : p∈P\Q) (root : inner (P\Q) p=1) :
    F.toFinset.filter (fun q => q∣p+1) = parents p := by
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hf,dv⟩
    obtain ⟨pr,gt⟩ := D.prime q (S.sub (S.free hf))
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,gt⟩
  · intro hq
    exact ⟨root_available D S hp root hq,(parent_divides hq).2.2⟩

theorem payment_quotient (s : State) (o : Offer) (p v : ℕ) :
    ((payment s o p v:ℕ):ℚ)/(unit:ℚ) =
      (v:ℚ)*((o.three:ℚ)/unit) + ∑ q∈users s p,(o.ticket q:ℚ)/unit := by
  simp only [payment,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div,add_div,mul_div_assoc]

theorem ordinary_price {p credit : ℕ} (g : 3<p) (ok : 2*unit≤(p-1)*credit) :
    loss p+pathWeight p ≤ (credit:ℚ)/unit := by
  have gt : 3<(p:ℚ) := by exact_mod_cast g
  have one : loss p ≤ pathWeight p := one_div_le_one_div_of_le
    (by linarith : 0<(p:ℚ)-1) (by linarith)
  have converted : (2:ℚ)*unit ≤ ((p:ℚ)-1)*credit := by
    rw [←Nat.cast_pred (show 0<p by omega)]
    exact_mod_cast ok
  have hi : 2*pathWeight p ≤ (credit:ℚ)/unit := by
    rw [pathWeight,mul_one_div]
    apply (div_le_div_iff₀ (by linarith) (by norm_num [unit])).2
    linarith
  linarith

theorem far_payment (s : State) (o : Offer) {p : ℕ} (far : o.h<p)
    (t : 2*unit≤o.h*o.three) (tickets : ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q)
    (nonempty : ¬(cost p=0 ∧ users s p=∅)) :
    2*unit≤(p-1)*payment s o p (cost p) := by
  have hh : o.h≤p-1 := by omega
  by_cases hz : cost p=0
  · have hn : (users s p).Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e => nonempty ⟨hz,e⟩)
    obtain ⟨q,hq⟩ := hn
    have pay : o.ticket q ≤ payment s o p (cost p) := by
      have le := Finset.single_le_sum (f := o.ticket) (fun i _ => Nat.zero_le (o.ticket i)) hq
      simp only [payment,hz,Nat.zero_mul,Nat.zero_add]
      exact le
    exact (tickets q (Finset.mem_filter.mp hq).1).trans (Nat.mul_le_mul hh pay)
  · have small := Nat.le_mul_of_pos_left o.three (show 0<cost p by omega)
    have pay : o.three ≤ payment s o p (cost p) := small.trans (Nat.le_add_right _ _)
    exact t.trans (Nat.mul_le_mul hh pay)

theorem gap_lower {sel a P Q s} {C : Conditions sel a P} (D : Divisors P) (H : Fits C Q s)
    (ha : 64≤a) : 1 - ((s.num:ℚ)/s.den)/lower ≤ ∑ p∈P\Q,loss p := by
  have lp : 0<lower := by norm_num [lower,upper]
  have positive (V : Finset ℕ) (sub : V⊆P) : 0<∏ p∈V,ab p := by
    apply Finset.prod_pos
    intro p hp
    have pos : 0<(p:ℚ) := by exact_mod_cast (D.prime p (sub hp)).1.pos
    unfold ab
    positivity
  have totalP := positive P Finset.Subset.rfl
  have tailP := positive (P\Q) Finset.sdiff_subset
  have prefP := positive Q H.pref.sub
  have inverse : (∏ p∈P\Q, (1-loss p)) = (∏ p∈P\Q,ab p)⁻¹ := by
    rw [←Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have pp : 0<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).1.pos
    unfold ab loss
    field_simp
    ring
  have product := Finset.prod_sdiff (f:=ab) H.pref.sub
  have ratio : (∏ p∈P\Q,ab p)⁻¹ = (∏ p∈Q,ab p)/(∏ p∈P,ab p) := by
    rw [←one_div]
    apply (div_eq_div_iff tailP.ne' totalP.ne').2
    simpa [mul_comm] using product.symm
  have low := (mass_interval C ha).1
  have divided := div_le_div_of_nonneg_left prefP.le lp low
  have lossbd := loss_product (P\Q)
  rw [inverse,ratio] at lossbd
  rw [←H.ratio]
  linarith

theorem affordable_bound (s : State) (o : Offer) (hd : 0<s.den) (hm : 0<o.m)
    (enough : affordable s o=true) :
    (pool s o:ℚ)/unit + 4/(o.m:ℚ) < 1-((s.num:ℚ)/s.den)/lower := by
  have n := of_decide_eq_true enough
  change (pool s o*o.m+4*unit)*lowNum*s.den+s.num*lowDen*o.m*unit < lowNum*s.den*o.m*unit at n
  have casted : ((pool s o:ℚ)*o.m+4*unit)*lowNum*s.den+(s.num:ℚ)*lowDen*o.m*unit <
      (lowNum:ℚ)*s.den*o.m*unit := by exact_mod_cast n
  have mpos : 0<(o.m:ℚ) := by exact_mod_cast hm
  have dpos : 0<(s.den:ℚ) := by exact_mod_cast hd
  have upos : 0<(unit:ℚ) := by norm_num [unit]
  have lpos : 0<(lowNum:ℚ) := by norm_num [lowNum]
  have zpos : 0<(lowDen:ℚ) := by norm_num [lowDen]
  have mark : lower=(lowNum:ℚ)/lowDen := by norm_num [lower,upper,lowNum,lowDen]
  rw [mark]
  field_simp
  linarith

theorem useful_offer {sel a P Q s} {C : Conditions sel a P} (D : Divisors P) (H : Fits C Q s)
    (ha : 64≤a) (factor : ℕ → ℕ) (o : Offer) (ok : offerOK sel factor s o=true)
    (cut : ∀ p∈P\Q, o.k<p) : False := by
  obtain ⟨h,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨fallback,afford⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨mpos,mh,nthree,ntick⟩ := of_decide_eq_true fallback
  let S : Prefix sel P Q s.free o.k s.budget := {H.pref with cut := cut}
  let R := roots (P\Q)
  have facts {p : ℕ} (hp : p∈R) : p∈P\Q ∧ inner (P\Q) p=1 := Finset.mem_filter.mp hp
  have shape {p : ℕ} (hp : p∈R) := all_users D S (facts hp).1 (facts hp).2
  have checked {p : ℕ} (hp : p∈R) (small : p≤o.h) :
      (if cost p=0 ∧ users s p=∅ then decide (o.m<p)
       else decide (2*unit≤(p-1)*payment s o p (cost p)))=true := by
    have mem := shift_available D S (facts hp).1 (root_available D S (facts hp).1 (facts hp).2) small
    have row := List.all_eq_true.mp rows (p,cost p) mem
    have keep := keep_prime D H (facts hp).1 factor
    simpa [auditRow,keep] using row
  have barebound (p : ℕ) (hp : p∈R) (hb : bare p) :
      o.m<p ∧ loss p+pathWeight p≤2*pathWeight p := by
    have gp : 3<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2
    have less : loss p≤pathWeight p := one_div_le_one_div_of_le
      (by linarith : 0<(p:ℚ)-1) (by linarith)
    refine ⟨?_,by linarith⟩
    by_cases small : p≤o.h
    · have sub : users s p = parents p := shape hp
      have z : cost p=0 ∧ users s p=∅ := ⟨hb.2,sub.trans hb.1⟩
      simpa only [if_pos z,decide_eq_true_eq] using checked hp small
    · omega
  have rootbound (p : ℕ) (hp : p∈R) (hb : ¬bare p) : loss p+pathWeight p ≤
      (cost p:ℚ)*((o.three:ℚ)/unit)+∑q∈parents p,(o.ticket q:ℚ)/unit := by
    have sub : users s p = parents p := shape hp
    have nz : ¬(cost p=0 ∧ users s p=∅) := fun h => hb ⟨sub.symm.trans h.2,h.1⟩
    have pay : 2*unit ≤ (p-1)*payment s o p (cost p) := by
      by_cases small : p≤o.h
      · simpa only [if_neg nz,decide_eq_true_eq] using checked hp small
      · exact far_payment s o (by omega) nthree ntick nz
    have bound := ordinary_price (D.prime p (Finset.mem_sdiff.mp (facts hp).1).1).2 pay
    rwa [payment_quotient,sub] at bound
  have ppos (p : ℕ) (hp : p∈P\Q) : 0≤pathWeight p := by
    have gt : 3<(p:ℚ) := by exact_mod_cast (D.prime p (Finset.mem_sdiff.mp hp).1).2
    unfold pathWeight
    exact one_div_nonneg.mpr (by linarith)
  have upperBound := priced_loss D S pathWeight (fun q => (o.ticket q:ℚ)/unit) ((o.three:ℚ)/unit)
    ppos (fun _ => by positivity) (by positivity) mpos
    (fun p hp _ hq _ => ordinary_edge D (Finset.mem_sdiff.mp hp).1 hq) barebound rootbound
  have funds : (s.budget:ℚ)*((o.three:ℚ)/unit)+(∑q∈s.free.toFinset,(o.ticket q:ℚ)/unit) =
      (pool s o:ℚ)/unit := by
    simp only [pool,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,←Finset.sum_div,add_div,mul_div_assoc]
  rw [funds] at upperBound
  exact (not_lt_of_ge (gap_lower D H ha)) (upperBound.trans_lt (affordable_bound s o H.positive mpos afford))

end OMA.SuppliersF.Search


namespace OMA.SuppliersF.Search

theorem offered_branch {sel} {s : State} (o : Offer) (factor : ℕ → ℕ)
    (good : offerOK sel factor s o=true) (next : ∀ t∈branches sel factor s o.k, impossible sel t) : impossible sel s := by
  intro a P C ha Q fit
  let D := divisors C
  have found : ∃ p∈P\Q, p≤o.k := by
    by_contra! none
    exact useful_offer D fit ha factor o good none
  obtain ⟨r,hr,rk⟩ := found
  let p := (P\Q).min' ⟨r,hr⟩
  have hp : p∈P\Q := Finset.min'_mem _ _
  have least : ∀ t∈P\Q, p≤t := fun t ht => Finset.min'_le _ t ht
  have pk := (least r hr).trans rk
  apply next (advance s (p,cost p)) _ a P C ha (insert p Q) (can_advance D fit hp least)
  exact List.mem_map.mpr ⟨(p,cost p),List.mem_filter.mpr
    ⟨shift_complete D (mass_prefix D fit ha hp least) hp least pk,keep_prime D fit hp factor⟩,rfl⟩


/-- Check outputs while they are generated, without constructing the lists of
all shifted primes and advanced states. The membership theorem relates it
directly to the original exhaustive enumeration. -/
def testDoubles (cap : ℕ) (test : ℕ → Bool) : ℕ → ℕ → Bool
  | _,0 => true
  | u,t+1 => if cap<u then true else test u && testDoubles cap test (2*u) t

theorem test_double {cap u t y fuel : ℕ} {test : ℕ → Bool} (size : t≤fuel) (pass : testDoubles cap test u fuel=true)
    (mem : y∈doubles cap u t) : test y=true := by
  induction t generalizing u fuel with
  | zero => simp [doubles] at mem
  | succ t ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel≠0)
    by_cases high : cap<u
    · simp [doubles,high] at mem
    · rw [testDoubles,if_neg high] at pass
      rw [doubles,if_neg high,List.mem_cons] at mem
      obtain ⟨now,later⟩ := Bool.and_eq_true_iff.mp pass
      rcases mem with rfl|mem
      · exact now
      · exact ih (by omega) later mem

def testAbove (x K u : ℕ) (test : ℕ → Bool) : Bool :=
  if K+1<u then true
  else
    let j := if x+1<u then 0 else ((x+1)/u).log2+1
    testDoubles (K+1) test (2^j*u) (K+2)

theorem test_above {x K u y : ℕ} {test : ℕ → Bool} (pass : testAbove x K u test=true)
    (mem : y∈aboveDoubles x K u) : test y=true := by
  by_cases high : K+1<u
  · simp [aboveDoubles,high] at mem
  · rw [aboveDoubles,if_neg high] at mem
    rw [testAbove,if_neg high] at pass
    apply test_double _ pass mem
    have bound := Nat.log2_le_self (K+1)
    omega

def testProducts (test : ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [],_,a => test a
  | s::ss,cap,a => testProducts test ss cap a &&
      (s==0 || decide (cap<s) || testProducts test ss (cap/s) (s*a))

theorem test_prod {test : ℕ → Bool} {ss : List ℕ} {cap a u : ℕ}
    (pass : testProducts test ss cap a=true) (mem : u∈limitedProducts ss cap) :
    test (u*a)=true := by
  induction ss generalizing cap a u with
  | nil =>
    have one : u=1 := by simpa [limitedProducts] using mem
    simpa [one,testProducts] using pass
  | cons s ss ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pass
    by_cases excluded : s=0 ∨ cap<s
    · rw [limitedProducts,if_pos excluded] at mem
      exact ih left mem
    · have z : s≠0 := fun eq => excluded (Or.inl eq)
      have h : ¬cap<s := fun eq => excluded (Or.inr eq)
      simp only [beq_iff_eq, Bool.or_eq_true,decide_eq_true_eq,z,h,false_or] at right
      rw [limitedProducts,if_neg excluded,List.mem_append] at mem
      rcases mem with kept|extra
      · exact ih left kept
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp extra
        simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ih right hd

def testShifts (F : List ℕ) (b x K : ℕ) (test : ℕ×ℕ → Bool) : Bool :=
  testProducts (fun d => (List.range (b+1)).all (fun v =>
    testAbove x K (2*3^v*d) (fun y => test (y-1,v)))) F.reverse ((K+1)/2) 1

theorem test_shift {F : List ℕ} {b x K : ℕ} {z : ℕ×ℕ} {test : ℕ×ℕ → Bool}
    (pass : testShifts F b x K test=true) (mem : z∈shifts F b x K) : test z=true := by
  obtain ⟨d,hd,rest⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,rest⟩ := List.mem_flatMap.mp rest
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
  have prod := test_prod pass hd
  simp only [Nat.mul_one] at prod
  exact test_above (List.all_eq_true.mp prod v hv) hy

def testBranches (sel : Bool) (factor : ℕ → ℕ) (s : State) (k : ℕ) (test : State → Bool) : Bool :=
  testShifts s.free s.budget (massCut s) k fun z => !keep sel factor s z.1 || test (advance s z)

theorem test_branch {sel} {factor : ℕ → ℕ} {s t : State} {k : ℕ} {test : State → Bool}
    (pass : testBranches sel factor s k test=true) (mem : t∈branches sel factor s k) : test t=true := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hit,kept⟩ := List.mem_filter.mp hz
  have row := test_shift pass hit
  simpa only [kept,Bool.not_true,Bool.false_or] using row

def testOffer (sel : Bool) (factor : ℕ → ℕ) (s : State) (o : Offer) : Bool :=
  decide (0<o.m ∧ o.m≤o.h ∧ 2*unit≤o.h*o.three ∧
    ∀ q∈s.free.toFinset, 2*unit≤o.h*o.ticket q) && affordable s o &&
    testShifts s.free s.budget o.k o.h (auditRow sel factor s o)

theorem test_offer {sel} {factor : ℕ → ℕ} {s : State} {o : Offer}
    (pass : testOffer sel factor s o=true) : offerOK sel factor s o=true := by
  obtain ⟨funds,rows⟩ := Bool.and_eq_true_iff.mp pass
  exact Bool.and_eq_true_iff.mpr ⟨funds,List.all_eq_true.mpr (fun z hz => test_shift rows hz)⟩

def smartWalk (sel : Bool) (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool) : ℕ → State → Bool
  | 0,s => stop s || above s
  | d+1,s => stop s || above s ||
    match pick s with
    | none => let k := threshold s
              adequate s k && testBranches sel factor s k (smartWalk sel factor pick stop d)
    | some o => testOffer sel factor s o && testBranches sel factor s o.k (smartWalk sel factor pick stop d)

theorem smart_sound (sel : Bool) (factor : ℕ → ℕ) (pick : State → Option Offer) (stop : State → Bool)
    (saved : ∀s, stop s=true → impossible sel s) (d : ℕ) (s : State) :
    smartWalk sel factor pick stop d s=true → impossible sel s := by
  induction d generalizing s with
  | zero =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with hs|ha
    · exact saved s hs
    · intro a P C h64 Q fit
      exact impossible_above (divisors C) h64 fit ha
  | succ d ih =>
    intro h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · rcases Bool.or_eq_true_iff.mp h with hs|ha
      · exact saved s hs
      · intro a P C h64 Q fit
        exact impossible_above (divisors C) h64 fit ha
    · cases e : pick s with
      | none =>
        simp only [e] at h
        obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp h
        exact branch_sound factor ok (fun t ht => ih t (test_branch cont ht))
      | some o =>
        simp only [e] at h
        obtain ⟨ok,cont⟩ := Bool.and_eq_true_iff.mp h
        exact offered_branch o factor (test_offer ok) (fun t ht => ih t (test_branch cont ht))

end OMA.SuppliersF.Search

namespace OMA.SuppliersF.Search

def tryFactors (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | [d] => d
  | d::ds => if d∣q then d else tryFactors q ds

inductive DTree
  | l (ds : List ℕ)
  | n (k : ℕ) (lo hi : DTree)

def DTree.get (r : ℕ) : DTree → List ℕ
  | .l ds => ds
  | .n k lo hi => if r < k then lo.get r else hi.get r

/-- Reconstruct a search boundary from its increasing prime prefix. -/
def follow : State → List ℕ → State
  | s,[] => s
  | s,p::ps => follow (advance s (p,cost p)) ps

/-- Expand small rational upper approximations. Zero denotes the common
fallback price. All expanded prices are checked independently by offerOK. -/
def quoteOffer (s : State) (k h cutoff scale three : ℕ)
    (overrides : List (ℕ×ℕ)) : Offer :=
  let fallback := (2*unit+h-1)/h
  let denom := h*scale
  let expand := fun a => if a=0 then fallback else (a*unit+denom-1)/denom
  ⟨k,h,if cutoff=0 then h else cutoff,expand three,
    s.free.map fun p => (p,expand ((overrides.lookup p).getD 0))⟩

/-- Encode the audit ceiling by its small multiple of the standard bound. -/
def quote (s : State) (start multiple cutoff scale three : ℕ)
    (overrides : List (ℕ×ℕ)) : Option Offer :=
  some (quoteOffer s (if start=0 then massCut s else start)
    (multiple*threshold s+1) cutoff scale three overrides)

def pk (m : ℕ) (rows : List (ℕ×ℕ×ℕ×ℕ×ℕ×ℕ×List (ℕ×ℕ))) (s : State) : Option Offer :=
  let t := s.den % m
  let rec go : List (ℕ×ℕ×ℕ×ℕ×ℕ×ℕ×List (ℕ×ℕ)) → Option Offer
    | [] => none
    | (k,a,b,c,d,e,ov)::rs => if t=k then quote s a b c d e ov else go rs
  go rows

abbrev p4 := pk 4093
abbrev p16 := pk 16381
abbrev p32 := pk 32749

def proofsFor (sel : Bool) : List State → Prop
  | [] => True
  | s::ss => impossible sel s ∧ proofsFor sel ss

theorem fromFront {sel} (front : List State) (proved : proofsFor sel front) (t : State) (mem : t∈front) : impossible sel t := by
  induction front with
  | nil => simp at mem
  | cons s rest ih =>
    rcases List.mem_cons.mp mem with eq|h
    · subst t; exact @proved.1
    · exact @ih proved.2 h

theorem replay (sel : Bool) (w : ℕ → ℕ) (front : List State) (proved : proofsFor sel front)
    (pick : State → Option Offer) (s : State)
    (done : smartWalk sel w pick (fun t => front.contains t) 26 s=true := by decide +kernel) : impossible sel s := by
  intro a P C ha Q fit
  exact smart_sound sel w pick (fun t => front.contains t)
    (fun t ht => @fromFront sel front proved t (List.contains_iff_mem.mp ht)) 26 s done a P C ha Q fit

theorem replay0 (sel : Bool) (w : ℕ → ℕ) (pick : State → Option Offer) (s : State)
    (done : smartWalk sel w pick (fun _ => false) 26 s=true := by decide +kernel) : impossible sel s := by
  intro a P C ha Q fit
  exact smart_sound sel w pick (fun _ => false) (fun _ h => by simp at h) 26 s done a P C ha Q fit

/-- No prime set in this alternative can satisfy the balance. -/
theorem branch_impossible {sel : Bool} {a : ℕ} {P : Finset ℕ} (ha : 64≤a)
    (pr : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠3)
    (base : core sel ⊆ P)
    (ends : ∀ p ∈ P, ¬257∣p+1 ∧ ¬547∣p+1)
    (eqn : (2^a+1)*2188*(∏ p ∈ P, (p+1)) = 2^(a+1)*2187*(∏ p ∈ P, p))
    (nine : ∀ p∈P, p∉({5,7,11,13,23,43,137,257,547} : Finset ℕ) → ¬9∣p+1)
    (n47 : 47∉P) (nf : forbid sel∉P) (n127 : 127∉P)
    (chk : impossible sel (initial sel)) : False := by
  have noNine : ∀ p∈P, p∉core sel → ¬9∣p+1 := by
    have sub : ({5,7,11,13,23,43,137,257,547} : Finset ℕ) ⊆ core sel := by cases sel <;> decide
    exact fun p hp hn => nine p hp (fun h => hn (sub h))
  let C : Conditions sel a P := ⟨pr,base,ends,eqn,base (by cases sel <;> decide : 13∈core sel),noNine,n47,nf,n127⟩
  exact chk a P C ha (core sel) (start C)

end OMA.SuppliersF.Search

namespace OMA.SuppliersT61103F.Search
open OMA.SuppliersF.Search
open DTree (l n)

private def d0 : DTree := n 10 (n 5 (n 2 (n 1 (l [509,23]) (l [317,281,1175857])) (n 3 (l [31,1453,17]) (n 4 (l [827,19,29,89,331]) (l [991,53,131])))) (n 7 (n 6 (l [229,31,17]) (l [103,37])) (n 8 (l [17,31]) (n 9 (l [19,151]) (l [59,23]))))) (n 15 (n 12 (n 11 (l [31,23,19,37]) (l [23,53281,2087])) (n 13 (l [606041]) (n 14 (l [41,27583,401,83]) (l [19,2423])))) (n 17 (n 16 (l [41,53,103]) (l [17,3089,139,10267,211,19])) (n 18 (l [37,353,59,29,43]) (n 19 (l [31,2659,2143]) (l [79,373])))))
private def d1 : DTree := n 30 (n 25 (n 22 (n 21 (l [17,59]) (l [83])) (n 23 (l [223,61,2719,80849,2837,281,137,97,4127]) (n 24 (l [47]) (l [113,23,1487])))) (n 27 (n 26 (l [70901,127]) (l [17,41])) (n 28 (l [31,61,2539,4432591]) (n 29 (l [37]) (l [43,37]))))) (n 35 (n 32 (n 31 (l [41,53,103,29]) (l [157])) (n 33 (l [3833,137,7591]) (n 34 (l [23,83,17]) (l [107,743])))) (n 37 (n 36 (l [139]) (l [1123,1231,2297,1960901,277919])) (n 38 (l [31,67,911,110269]) (n 39 (l []) (l [])))))
private def d2 : DTree := n 50 (n 45 (n 42 (n 41 (l [41,43,109]) (l [79,49697])) (n 43 (l [19]) (n 44 (l [1699]) (l [107,149,47])))) (n 47 (n 46 (l [29,17]) (l [19,13367])) (n 48 (l [23,17,53]) (n 49 (l [137,23,853,47,31,17,43]) (l [229,1483,17,307]))))) (n 55 (n 52 (n 51 (l [19,59,79,181]) (l [])) (n 53 (l [23]) (n 54 (l [71,7193]) (l [227,83,859,1531,47,19267,1567,1483])))) (n 57 (n 56 (l [17,223]) (l [101,337,53,73,61,47])) (n 58 (l [163,241,31]) (n 59 (l [47,19,491,41,61]) (l [53,373,67])))))
private def d3 : DTree := n 70 (n 65 (n 62 (n 61 (l [59,67801,19]) (l [223,67])) (n 63 (l [149,16067]) (n 64 (l [163,367]) (l [383])))) (n 67 (n 66 (l [1019]) (l [197])) (n 68 (l [73,15149,19,74381,8713]) (n 69 (l [23,1423,97,17]) (l [17,28409]))))) (n 75 (n 72 (n 71 (l [67,1447]) (l [157])) (n 73 (l [29,245899,1063]) (n 74 (l [467]) (l [107,73,163,17])))) (n 77 (n 76 (l [41]) (l [79,53,28627])) (n 78 (l [29,19]) (n 79 (l [41,173,179]) (l [17,23])))))
private def d4 : DTree := n 90 (n 85 (n 82 (n 81 (l [53,47]) (l [29,31,43,14303,4133])) (n 83 (l [373,17,1873,4421]) (n 84 (l [131]) (l [61,79,37,43])))) (n 87 (n 86 (l [67,2539,367,53]) (l [719,1049,97,193,23,137])) (n 88 (l [223,229]) (n 89 (l [29,61,79,389,41]) (l [181,691,9403]))))) (n 95 (n 92 (n 91 (l [29,73]) (l [53,269,37,19,173,89])) (n 93 (l [23,857,9227,67931,283]) (n 94 (l [19,43,29]) (l [3617])))) (n 97 (n 96 (l [151,41,23]) (l [971,227,101])) (n 98 (l [17]) (n 99 (l [157,29]) (l [19,1301,25097,2237])))))
private def d5 : DTree := n 110 (n 105 (n 102 (n 101 (l [263,17,52069,19]) (l [17,761,29])) (n 103 (l [17,761,71,59,37,47]) (n 104 (l []) (l [19,113,2477,131,23])))) (n 107 (n 106 (l [193,593,3499,29,19]) (l [83,59])) (n 108 (l [233,107,19]) (n 109 (l [199,79,31]) (l [79,6361]))))) (n 115 (n 112 (n 111 (l [19,41,23,929,71]) (l [757,57557,1394633,211])) (n 113 (l [41,17,15241,257]) (n 114 (l [1847,19,23,73,131,173]) (l [])))) (n 117 (n 116 (l [61,17,457]) (l [41,23])) (n 118 (l [31,55163,7817]) (n 119 (l [19,61,41,89,31]) (l [103,41])))))
private def d6 : DTree := n 130 (n 125 (n 122 (n 121 (l [4099,19,211]) (l [2221,127])) (n 123 (l [41,1427]) (n 124 (l [29,37,18911,31]) (l [17])))) (n 127 (n 126 (l [17,79,37,73]) (l [59,53,79,61,168043])) (n 128 (l [71,9013,17]) (n 129 (l [79,19,191,37273,271]) (l [26111,3527,336653]))))) (n 135 (n 132 (n 131 (l [49207,17,79]) (l [19])) (n 133 (l [23,17,43,59]) (n 134 (l [421,1009,31,23]) (l [181,3371,523,2371,257])))) (n 137 (n 136 (l [17,163,308813,251]) (l [1033,1289])) (n 138 (l [19,89,107]) (n 139 (l [3257,97,431]) (l [41,2531,31])))))
private def d7 : DTree := n 150 (n 145 (n 142 (n 141 (l [43,2213,47,457,31]) (l [263,19])) (n 143 (l [61]) (n 144 (l [47]) (l [43,19,367,89,29,569,1742249])))) (n 147 (n 146 (l [3719,29]) (l [89,449,43])) (n 148 (l [37,19,173,181]) (n 149 (l [1873,19,17,751]) (l [239,29,43]))))) (n 155 (n 152 (n 151 (l [349,29,197,151]) (l [619,31,29])) (n 153 (l [71,19,97,101]) (n 154 (l [541,23]) (l [929,23,47])))) (n 157 (n 156 (l [211,827]) (l [17])) (n 158 (l [109,22643,19]) (n 159 (l [2113,283,23,31,157,41]) (l [])))))
private def d8 : DTree := n 170 (n 165 (n 162 (n 161 (l [17,43,29,31]) (l [41,21323,15683,223])) (n 163 (l [233]) (n 164 (l [7247,1667,127]) (l [1201,3079])))) (n 167 (n 166 (l [71]) (l [71,67,23])) (n 168 (l [1873,8941,23]) (n 169 (l [2633,193,1511,938279]) (l [31,43,119653]))))) (n 175 (n 172 (n 171 (l [59,242161,103]) (l [157])) (n 173 (l [37,257707]) (n 174 (l [26731,53,1487,17]) (l [31])))) (n 177 (n 176 (l [659,757487]) (l [59,137,23])) (n 178 (l []) (n 179 (l [89]) (l [19,41,17,1187])))))
private def d9 : DTree := n 190 (n 185 (n 182 (n 181 (l [3929,113,137]) (l [4391,617])) (n 183 (l [19]) (n 184 (l []) (l [23,37,14891,19])))) (n 187 (n 186 (l [17,181,23]) (l [31,167,5051,619,23])) (n 188 (l [659,401,29,89,557,431]) (n 189 (l [17,23197]) (l [317,347,23]))))) (n 195 (n 192 (n 191 (l [19]) (l [31,19])) (n 193 (l [23,31,37,149,93893]) (n 194 (l [397,197]) (l [3433,42017,2333,4996553])))) (n 197 (n 196 (l [73,1931,19]) (l [233,43,1201])) (n 198 (l [79,761,1153]) (n 199 (l [31,3109]) (l [137,109])))))
private def d10 : DTree := n 210 (n 205 (n 202 (n 201 (l [19,6563,41,137]) (l [4993])) (n 203 (l [19]) (n 204 (l [23,37,19,3691]) (l [463,79,19])))) (n 207 (n 206 (l [191,17]) (l [17,37])) (n 208 (l [29]) (n 209 (l [209717]) (l [17,349,103,41]))))) (n 215 (n 212 (n 211 (l [29,14771,73,2157709]) (l [17123])) (n 213 (l []) (n 214 (l [2243,23,13567,61]) (l [293,47])))) (n 217 (n 216 (l [191,23]) (l [139,367,43])) (n 218 (l [131,41,307,5843]) (n 219 (l [17,157]) (l [19,31,83,41,16451])))))
private def d11 : DTree := n 230 (n 225 (n 222 (n 221 (l [269,1471,5197,19]) (l [1429,17,67])) (n 223 (l [17,47,59]) (n 224 (l [151,1063,17,47]) (l [97,19])))) (n 227 (n 226 (l [643,641,431,709]) (l [821])) (n 228 (l [71,265819]) (n 229 (l [97,7547,122693,677]) (l [29,41,67,409]))))) (n 235 (n 232 (n 231 (l [89,137,421]) (l [17,103,10289])) (n 233 (l [61]) (n 234 (l [107,5821,29,261823]) (l [97,23,307,47,19,17])))) (n 237 (n 236 (l [29,31]) (l [23,290441,1103])) (n 238 (l [23]) (n 239 (l [1783,19]) (l [73,17,29,151,17659,4027])))))
private def d12 : DTree := n 250 (n 245 (n 242 (n 241 (l [89,53171,39359]) (l [127,29,373])) (n 243 (l [31,23]) (n 244 (l [17,29]) (l [17,43])))) (n 247 (n 246 (l [23,18719,29]) (l [17,1237,163])) (n 248 (l [31]) (n 249 (l [47,9403,26387,19,48121,31]) (l [137,19,79]))))) (n 255 (n 252 (n 251 (l [30431,1031]) (l [229,1823,367,823])) (n 253 (l [29,37]) (n 254 (l [151,541,61]) (l [53])))) (n 257 (n 256 (l [23,107]) (l [19,15131,281])) (n 258 (l [23,269,193]) (n 259 (l [19,7069,109,54493]) (l [])))))
private def d13 : DTree := n 270 (n 265 (n 262 (n 261 (l [10223,31,13553]) (l [47,29,53])) (n 263 (l [31,73,16561,149]) (n 264 (l [2027,79,17]) (l [41,25703])))) (n 267 (n 266 (l [853,19,175811]) (l [23])) (n 268 (l [17]) (n 269 (l [41,19,37,47]) (l [19,1109]))))) (n 275 (n 272 (n 271 (l [653,419,17,23]) (l [19,17,83,1091])) (n 273 (l [23]) (n 274 (l [167,19,53,73]) (l [353])))) (n 277 (n 276 (l [181,19,23,12161]) (l [631,1487])) (n 278 (l [157,17,101,31643,41,127]) (n 279 (l [19,17,71,59]) (l [17,29,7229,2617,4133,1249])))))
private def d14 : DTree := n 290 (n 285 (n 282 (n 281 (l [19,283,31,347]) (l [19,101,113,13477])) (n 283 (l [103,1571]) (n 284 (l [47,59,8167,17]) (l [47])))) (n 287 (n 286 (l [19]) (l [151,23])) (n 288 (l [47,23,29,43,151]) (n 289 (l [47,1321]) (l [157,2267,1373,8537,103,281]))))) (n 295 (n 292 (n 291 (l [17,1319,23]) (l [503,29,13789,2309,971])) (n 293 (l [2531,19,43]) (n 294 (l [1423,1627]) (l [4451,1223,31])))) (n 297 (n 296 (l [43,421,379,37,53]) (l [29,349,71,53,47])) (n 298 (l []) (n 299 (l [53]) (l [71,43])))))
private def d15 : DTree := n 310 (n 305 (n 302 (n 301 (l [43,19,47,2797,21407,67]) (l [103,31,17,29])) (n 303 (l [43]) (n 304 (l [2687]) (l [17,607,10667,89])))) (n 307 (n 306 (l [241,571,31]) (l [2551,4679,59,1061])) (n 308 (l [41,53,79]) (n 309 (l [227,19,17]) (l [29,103,149,17]))))) (n 315 (n 312 (n 311 (l [9199,67,31,1439,97]) (l [23])) (n 313 (l [113,131,101]) (n 314 (l [59,2707,23,43]) (l [839,17,37])))) (n 317 (n 316 (l [167,373,19,99233]) (l [31,127])) (n 318 (l [73,659]) (n 319 (l [95723]) (l [29,1777])))))
private def d16 : DTree := n 330 (n 325 (n 322 (n 321 (l [31,47,74887]) (l [2803,773])) (n 323 (l [23]) (n 324 (l [89,61,47]) (l [31,144899,127])))) (n 327 (n 326 (l [17,97]) (l [17,23,124471,127])) (n 328 (l [2953,17]) (n 329 (l [2351,139,79]) (l [47,6761,79,1609]))))) (n 335 (n 332 (n 331 (l [23,379,17,59,20897,43]) (l [103,37])) (n 333 (l [17,479,31]) (n 334 (l [23,149,101,199,197,31]) (l [53])))) (n 337 (n 336 (l [198571]) (l [17,787,19,33601,467])) (n 338 (l [37,19,123803]) (n 339 (l [47,1667,179,113,4793]) (l [47,71,84067,19])))))
private def d17 : DTree := n 350 (n 345 (n 342 (n 341 (l [53]) (l [557,7603])) (n 343 (l [46271,5209,97]) (n 344 (l [59,5521,31]) (l [29,9007,17])))) (n 347 (n 346 (l [151,127]) (l [29,3637,1523,31,151,23])) (n 348 (l [37,8219,41,129229,31]) (n 349 (l [23,883,8803]) (l [179,83]))))) (n 355 (n 352 (n 351 (l [127,37,181,277]) (l [563,113])) (n 353 (l [743,9241,227]) (n 354 (l [167,23]) (l [71,19])))) (n 357 (n 356 (l []) (l [59,19,67,73061])) (n 358 (l [229,15641]) (n 359 (l [61,317,25469]) (l [71,149,19])))))
private def d18 : DTree := n 370 (n 365 (n 362 (n 361 (l [19,17]) (l [17,239,677])) (n 363 (l [43,71,79]) (n 364 (l [547,2423,59,23,47293]) (l [])))) (n 367 (n 366 (l [13007,61,257]) (l [1459,4507,1501961])) (n 368 (l [17,809,8329]) (n 369 (l [53,61967,719,29]) (l [839,19,1249,17,29]))))) (n 375 (n 372 (n 371 (l [19,23,113,53,17,1021]) (l [23,19,9013])) (n 373 (l [353]) (n 374 (l [17,6947,43]) (l [8389,71,7589])))) (n 377 (n 376 (l [6113,19,53,887,521]) (l [29,37061])) (n 378 (l [267913,37,175129]) (n 379 (l [47,17,1571]) (l [257,5059,94781])))))
private def d19 : DTree := n 390 (n 385 (n 382 (n 381 (l [37,41,29,227]) (l [113,17])) (n 383 (l [23,2339]) (n 384 (l [61,1171]) (l [167])))) (n 387 (n 386 (l [431,31,19,233]) (l [9209])) (n 388 (l [71,3917,59,149,163,359]) (n 389 (l [31,457]) (l [2683]))))) (n 395 (n 392 (n 391 (l [239,23,107449]) (l [23,37,1381])) (n 393 (l [41,43,31,677]) (n 394 (l []) (l [23,163,17,73])))) (n 397 (n 396 (l [19,149]) (l [19,97,13103])) (n 398 (l [6733]) (n 399 (l [37,907]) (l [17,47,31,23,1153,653])))))
private def d20 : DTree := n 410 (n 405 (n 402 (n 401 (l [131,29]) (l [53,17])) (n 403 (l [23,43,601,47,18013,4451]) (n 404 (l [19,17,3863]) (l [3847,311,193,401,61])))) (n 407 (n 406 (l [29,1201,11471,31,151,19,79]) (l [1279,317])) (n 408 (l [47,17,33773]) (n 409 (l []) (l [2083,733,1151]))))) (n 415 (n 412 (n 411 (l [19,17,5233,16787]) (l [1663,5507,19,23,53])) (n 413 (l [811,41]) (n 414 (l [43,71,17,127]) (l [59,61,33857,103])))) (n 417 (n 416 (l [271,5521]) (l [1759,139,577])) (n 418 (l [31]) (n 419 (l [29]) (l [23,29,17,41])))))
private def d21 : DTree := n 430 (n 425 (n 422 (n 421 (l [43]) (l [3529,31,40699])) (n 423 (l [367,17,167,53]) (n 424 (l [37,439,773,43]) (l [19,59])))) (n 427 (n 426 (l [1483,3461,953]) (l [223,109,1777])) (n 428 (l [109,17,23,29]) (n 429 (l [139,61]) (l [17,29,43,587,223]))))) (n 435 (n 432 (n 431 (l [19,761,31,47,184553]) (l [19,53,109])) (n 433 (l [4241,19]) (n 434 (l [19,139,3499,34123,133187,3137]) (l [43])))) (n 437 (n 436 (l [2591,127]) (l [41,28477])) (n 438 (l [6581]) (n 439 (l [83,19]) (l [2707])))))
private def d22 : DTree := n 450 (n 445 (n 442 (n 441 (l [59,1607,317,41351]) (l [17,131,137,89])) (n 443 (l [101,61,3037]) (n 444 (l [157]) (l [43,71,31,271,401,2333,127])))) (n 447 (n 446 (l [151,233,29]) (l [19,10837,3833])) (n 448 (l [71,61,31]) (n 449 (l [23,6661,863]) (l [691,601,17,71]))))) (n 455 (n 452 (n 451 (l [67]) (l [17,7237])) (n 453 (l [2683,11971,19,587]) (n 454 (l [17,5003,2389]) (l [73,31,173219])))) (n 457 (n 456 (l [23,967,337,73,491,89,18583]) (l [17,43,479,491,593,21269,26627])) (n 458 (l []) (n 459 (l [467,103]) (l [193])))))
private def d23 : DTree := n 470 (n 465 (n 462 (n 461 (l [107]) (l [67,251,79,41])) (n 463 (l [1129,179,2351]) (n 464 (l [29,563]) (l [107,19,937,23])))) (n 467 (n 466 (l [41,4289,19,8039]) (l [23,757,41,15583,17])) (n 468 (l [1447,1319,31]) (n 469 (l [3259,5563,311]) (l [179,7681,29]))))) (n 475 (n 472 (n 471 (l [197]) (l [23])) (n 473 (l [31,17,1217,37]) (n 474 (l [79,8017,17,127]) (l [19])))) (n 477 (n 476 (l [29,19]) (l [41,67,2731])) (n 478 (l [59,1097,17]) (n 479 (l [19]) (l [67,5639,613,139,353])))))
private def d24 : DTree := n 490 (n 485 (n 482 (n 481 (l [229]) (l [23,59])) (n 483 (l [17,22699,146647,19]) (n 484 (l [113]) (l [19,23,37])))) (n 487 (n 486 (l [61,15601,23,263]) (l [67,53,223])) (n 488 (l [97]) (n 489 (l [353,911,19]) (l [877]))))) (n 495 (n 492 (n 491 (l [37,761,31,47]) (l [103,337])) (n 493 (l [4289,17,157,19]) (n 494 (l [47,79]) (l [9463,503])))) (n 497 (n 496 (l [821,5821,29,17]) (l [1553,83063,31,1109])) (n 498 (l [29,53,229,36947,23]) (n 499 (l [521,347,37]) (l [37,971])))))
private def d25 : DTree := n 504 (n 502 (n 501 (l [19]) (l [373,1237,29])) (n 503 (l [41,15187,7351]) (l [1021,3499,41,31,4409,599]))) (n 506 (n 505 (l [881,17,2063,41,25147]) (l [47])) (n 507 (l [41,23,149,347]) (n 508 (l [29,53,23,17,4019]) (l []))))
private def w (q : ℕ) : ℕ :=
  if q%3=0 then 3 else if q%5=0 then 5 else if q%7=0 then 7 else if q%11=0 then 11 else if q%13=0 then 13 else
  let r := q%509
  tryFactors q (if r < 260 then (if r < 120 then (if r < 60 then (if r < 20 then d0.get r else (if r < 40 then d1.get r else d2.get r)) else (if r < 80 then d3.get r else (if r < 100 then d4.get r else d5.get r))) else (if r < 180 then (if r < 140 then d6.get r else (if r < 160 then d7.get r else d8.get r)) else (if r < 220 then (if r < 200 then d9.get r else d10.get r) else (if r < 240 then d11.get r else d12.get r)))) else (if r < 380 then (if r < 320 then (if r < 280 then d13.get r else (if r < 300 then d14.get r else d15.get r)) else (if r < 340 then d16.get r else (if r < 360 then d17.get r else d18.get r))) else (if r < 440 then (if r < 400 then d19.get r else (if r < 420 then d20.get r else d21.get r)) else (if r < 480 then (if r < 460 then d22.get r else d23.get r) else (if r < 500 then d24.get r else d25.get r)))))
private def f (ps : List ℕ) := follow (initial true) ps
private theorem r0 (s : State) (h : smartWalk true w (fun _ => none) (fun _ => false) 26 s=true := by decide +kernel) : impossible true s := replay0 true w _ s h
private theorem r1 (p : State → Option Offer) (s : State) (h : smartWalk true w p (fun _ => false) 26 s=true := by decide +kernel) : impossible true s := replay0 true w p s h
private theorem rn (fs : List State) (pf : proofsFor true fs) (s : State) (h : smartWalk true w (fun _ => none) (fun t => fs.contains t) 26 s=true := by decide +kernel) : impossible true s := replay true w fs pf _ s h
private theorem rp (fs : List State) (pf : proofsFor true fs) (p : State → Option Offer) (s : State) (h : smartWalk true w p (fun t => fs.contains t) 26 s=true := by decide +kernel) : impossible true s := replay true w fs pf p s h

private def s81:=f [823]
private def s92:=f [887]
private def s9:=follow s81 [4937]
private def s80:=follow s81 [8191]
private def s71:=follow s81 [6143,8191]
private def s79:=follow s81 [7103,8191]
private def s86:=follow s92 [3547,8191]
private def s7:=follow s9 [8191,131071]
private def s8:=follow s9 [8191,262111]
private def s66:=follow s71 [24571]
private def s73:=follow s79 [16381]
private def s85:=follow s86 [131071]
private def s90:=follow s92 [6143,8191,13183]
private def s10:=follow s71 [19751,524287]
private def s63:=follow s66 [131071]
private def s65:=follow s66 [262111]
private def s67:=follow s71 [31231,60901]
private def s68:=follow s71 [31231,131071]
private def s69:=follow s71 [36857,60901]
private def s72:=follow s73 [131071]
private def s76:=follow s79 [28411,31231]
private def s82:=follow s86 [79103,131071]
private def s89:=follow s90 [31231]
private def s91:=follow s92 [6143,8191,16381,24571]
private def s0:=follow s7 [262111,524287]
private def s1:=follow s7 [315967,499711]
private def s5:=follow s7 [315967,524287]
private def s11:=follow s63 [196583]
private def s18:=follow s63 [374783]
private def s29:=follow s63 [499711]
private def s64:=follow s65 [499711]
private def s70:=follow s71 [36857,72223,131071]
private def s74:=follow s79 [19751,113647,131071]
private def s75:=follow s76 [262111]
private def s77:=follow s79 [28411,39503,131071]
private def s78:=follow s79 [28411,56821,131071]
private def s84:=follow s85 [210943,262111]
private def s88:=follow s90 [24571,56767]
private def s4:=follow s5 [1048447]
private def s6:=follow s7 [499711,524287,1048447]
private def s13:=follow s63 [262111,786271]
private def s15:=follow s63 [262111,974431]
private def s16:=follow s18 [524287]
private def s26:=follow s29 [524287]
private def s30:=follow s63 [524287,730823]
private def s48:=follow s63 [524287,786271]
private def s51:=follow s63 [524287,786431]
private def s61:=follow s63 [524287,974431]
private def s12:=follow s13 [1685503]
private def s17:=follow s18 [786271,1048447]
private def s19:=follow s26 [786271]
private def s24:=follow s26 [1048447]
private def s25:=follow s26 [1048573]
private def s33:=follow s48 [786431]
private def s47:=follow s48 [1048447]
private def s49:=follow s51 [974431]
private def s83:=follow s84 [524221,524287]
private def s87:=follow s92 [4943,8191,16381,56767,79087,131071,524287]
private def s3:=follow s4 [4194271,7995391]
private def s14:=follow s15 [1948861,4194271]
private def s20:=follow s24 [1685503]
private def s23:=follow s24 [2096893]
private def s31:=follow s33 [1048447]
private def s32:=follow s33 [1048573]
private def s35:=follow s48 [974431,1048447]
private def s38:=follow s48 [974431,1948861]
private def s42:=follow s47 [1048573]
private def s50:=follow s51 [1048447,1048573]
private def s60:=follow s61 [1048447,1948861]
private def s2:=follow s4 [2096893,10110943,67108351]
private def s21:=follow s23 [3897727]
private def s27:=follow s29 [786271,1048447,1685503,2096893]
private def s36:=follow s48 [974431,1048573,1948861]
private def s40:=follow s42 [1685503]
private def s41:=follow s42 [2096893]
private def s46:=follow s47 [1685503,2096893]
private def s54:=follow s61 [1048447,1048573,1948861]
private def s55:=follow s61 [1048447,1048573,2096893]
private def s59:=follow s60 [2096893]
private def s62:=follow s63 [786271,786431,974431,1048447,1948861]
private def s28:=follow s29 [974431,1048447,1948861,2096893,3897721]
private def s39:=follow s40 [402650111]
private def s58:=follow s59 [3897721]
private def s37:=follow s38 [3897721,4194271,7795441]
private def s45:=follow s46 [4194271,7995391]
private def s22:=follow s23 [4194271,16777183,33554167,63963007]
private def s34:=follow s35 [4194271,7995391,15990781,16777183]
private def s52:=follow s54 [4194271,31981567,33554167]
private def s53:=follow s54 [6291437,7995391,62363551]
private def s57:=follow s58 [4194271,7795441]
private def s43:=follow s46 [3145721,7995391,67108351,124727221]
private def s44:=follow s45 [16777183,33554167]
private def s56:=follow s57 [7995391,33554167,62363527]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor true [s47,s79,s65,s18,s13,s15,s68,s70] := by
  have c12:=r0 s12
  have c13:=rp [s12] ⟨c12,.intro⟩ (p4 [(1255,10113023,2,0,2,6,[(37,11),(61,13),(262111,11),(786271,6),(4194271,12)])]) s13
  have c14:=r1 (p4 [(221,47962591,2,0,2,10,[(24571,5),(262111,7),(1948861,23)])]) s14
  have c15:=rn [s14] ⟨c14,.intro⟩ s15
  have c16:=r0 s16
  have c17:=r0 s17
  have c18:=rp [s16,s17] ⟨c16,c17,.intro⟩ (p4 [(507,1048447,12,0,2,0,[(131071,81),(374783,57),(974431,174)])]) s18
  have c39:=r0 s39
  have c40:=rp [s39] ⟨c39,.intro⟩ (p4 [(2289,0,2,0,2,18,[(37,10),(61,8),(131071,7),(1048447,9),(1048573,8),(1685503,12)])]) s40
  have c41:=r1 (p4 [(2659,1496727403,4,2147483646,2,0,[(37,5),(61,24),(786271,30),(1048573,23)])]) s41
  have c42:=rn [s40,s41] ⟨c40,c41,.intro⟩ s42
  have c43:=r0 s43
  have c44:=r1 (p4 [(3182,150964031,4,2147483646,16,290,[(37,202),(786271,59),(7995391,366),(33554167,176)]),(4070,0,4,2147483646,2,0,[(786271,12),(7995391,76),(33554167,18)]),(3223,201325001,2,0,2,0,[(786271,5),(7995391,30),(33554167,7),(124727221,8)])]) s44
  have c45:=rp [s44] ⟨c44,.intro⟩ (p4 [(3351,80904143,4,0,2,38,[(37,27),(786271,15),(1685503,19),(7995391,22),(16777183,19)])]) s45
  have c46:=rp [s43,s45] ⟨c43,c45,.intro⟩ (p4 [(2687,201326143,2,0,2,0,[(37,7),(3145721,7),(7995391,26),(67108351,12)]),(565,0,4,2147483646,2,0,[(786271,11),(7995391,65),(67108351,31)])]) s46
  have c47:=rp [s42,s46] ⟨c42,c46,.intro⟩ (p32 [(3282,3897727,4,0,2,21,[(37,5),(61,26),(823,11),(131071,50),(524287,13),(1048447,14)]),(23511,4194271,4,0,2,33,[(61,42),(131071,5),(524287,20),(786271,5),(1048447,21),(1685503,17)]),(29719,4194271,2,0,2,11,[(37,7),(61,19),(823,9),(524287,9),(2096893,6)]),(28064,4194271,2,0,2,8,[(61,23),(524287,11),(2096893,8)]),(1308,5846591,4,0,2,25,[(61,48),(823,14),(524287,23),(786271,6),(2096893,15),(4194271,12)]),(9452,0,4,0,2,0,[(61,65),(524287,31),(4194271,16)]),(16024,0,4,0,16,226,[(524287,258),(786271,58),(1685503,201),(4194271,129),(7995391,270)])]) s47
  have c64:=r1 (p4 [(1090,524287,12,0,2,131,[(37,29),(823,77),(24571,131)]),(4077,786431,4,0,2,9,[(37,15),(823,39),(24571,6),(524287,50)]),(3079,0,12,0,2,0,[(37,57),(823,149),(262111,6),(524287,191)]),(3933,1048573,2,0,2,9,[(24571,6),(524287,8),(974431,25)]),(390,0,12,0,2,59,[(24571,37),(499711,8),(974431,232),(1048573,26)]),(3553,3145721,4,0,2,0,[(499711,5),(524287,18),(1948861,76)])]) s64
  have c65:=rp [s64] ⟨c64,.intro⟩ (p4 [(527,786271,12,0,2,145,[(37,32),(61,15),(823,86),(24571,11),(524287,109)]),(2926,786271,4,0,16,0,[(37,117),(823,311),(374783,70),(524287,397)]),(3339,786431,4,0,2,9,[(37,15),(61,7),(823,38),(24571,6),(524287,49)]),(1776,786431,2,0,2,0,[(37,7),(823,17),(524287,22)]),(2251,974431,4,0,256,1329,[(37,1073),(61,1046),(823,4959),(524287,7971)]),(1733,0,2,0,2,5,[(61,7),(974431,28),(1048573,5)])]) s65
  have c68:=r1 (p4 [(2939,524287,2,0,2,18,[(37,5),(823,10),(6143,9)]),(3733,0,2,0,4,33,[(37,10),(823,17),(6143,17),(8191,25),(524287,25)]),(2183,0,4,0,2,0,[(37,11),(823,30),(6143,25),(131071,10),(196583,13),(524287,38)]),(2552,524287,2,0,2,22,[(37,6),(823,12),(6143,11)]),(62,0,12,0,2,143,[(37,31),(823,84),(6143,71),(31231,6),(131071,27),(524287,106)]),(1961,0,2,0,2,0,[(6143,10),(8191,15),(524287,15)]),(4092,0,2,0,2,0,[(37,6),(823,10),(6143,10),(8191,15),(524287,15)]),(3934,0,12,0,2,0,[(37,41),(823,108),(6143,93),(131071,35),(524287,138)]),(3282,786431,12,0,2,40,[(37,40),(823,107),(6143,91),(31231,6),(131071,35),(524287,136)]),(708,974431,12,0,2,0,[(37,21),(823,95),(6143,102),(131071,39),(524287,153)]),(277,974431,12,0,2,0,[(37,23),(823,105),(6143,112),(131071,42),(524287,168)]),(2503,1048573,12,0,2,0,[(6143,161),(131071,61),(524287,16),(974431,130)]),(409,1048573,2,0,2,0,[(6143,21),(131071,8),(974431,17)]),(3364,1572607,4,0,2,0,[(6143,5),(131071,30),(974431,64)]),(2147,0,4,0,2,0,[(6143,48),(131071,18),(974431,39)]),(1817,0,4,0,2,0,[(6143,53),(131071,20),(974431,43)])]) s68
  have c70:=r0 s70
  have c72:=r0 s72
  have c73:=rn [s72] ⟨c72,.intro⟩ s73
  have c74:=r1 (p4 [(3402,0,4,0,2,0,[(61,5),(8191,35),(19751,29),(131071,9),(524287,35)])]) s74
  have c75:=r0 s75
  have c76:=rp [s75] ⟨c75,.intro⟩ (p4 [(1685,524287,4,0,256,4147,[(823,1935),(8191,3111),(28411,3587)]),(2754,909151,12,0,2,48,[(823,67),(8191,107),(28411,35),(31231,5),(524287,107)]),(2360,909151,12,0,2,0,[(823,72),(8191,116),(524287,116)]),(3652,909151,12,0,2,0,[(823,82),(8191,131),(524287,131)]),(3243,0,12,0,2,21,[(823,79),(8191,127),(31231,6),(524287,127)])]) s76
  have c77:=r0 s77
  have c78:=r1 (p4 [(3271,0,2,0,2,16,[(823,8),(8191,12),(524287,12)])]) s78
  have c79:=rp [s73,s74,s76,s77,s78] ⟨c73,c74,c76,c77,c78,.intro⟩ (p4 [(2640,0,2,524286,2,8,[(61,8),(823,6),(8191,15),(28411,6)]),(2605,0,2,524286,16,72,[(823,47),(8191,142),(31231,42)])]) s79
  exact ⟨c47,c79,c65,c18,c13,c15,c68,c70,.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor true [s92,s29,s51,s35,s69,s10,s62,s80] := by
  have c10:=r0 s10
  have c19:=r1 (p4 [(1135,16777183,2,0,2,10,[(37,6),(8191,6),(499711,10),(786271,9),(4194271,19)]),(3410,51539607551,2,0,2,6,[(8191,5),(786271,21),(4194271,15),(124727263,8)])]) s19
  have c20:=r1 (p4 [(2114,16777183,4,0,2,0,[(37,18),(131071,36),(499711,37),(1048447,13),(1685503,10)]),(2899,40452067,2,0,2,0,[(37,8),(131071,17),(499711,18),(1048447,8)]),(1557,0,2,0,2,7,[(37,7),(131071,15),(499711,15),(1048447,7),(1685503,6),(16777183,5)]),(1849,0,4,0,2,0,[(37,18),(131071,42),(499711,44),(1048447,18)])]) s20
  have c21:=r0 s21
  have c22:=r1 (p16 [(15055,15530444543,4,0,4,91,[(37,75),(823,31),(24571,13),(2096893,25),(16777183,52),(63963007,31)]),(10338,56799150203,2,0,2,11,[(823,9),(24571,12),(2096893,9),(2147483647,6),(4733262517,16)])]) s22
  have c23:=rp [s21,s22] ⟨c21,c22,.intro⟩ (p4 [(230,0,2,0,4,17,[(37,11),(24571,13),(499711,66),(524287,10),(33554167,10)])]) s23
  have c24:=rp [s20,s23] ⟨c20,c23,.intro⟩ (p4 [(3593,16777183,12,0,2,0,[(499711,106),(3897727,54),(4194271,201)])]) s24
  have c25:=r1 (p4 [(1032,0,2,0,2,0,[(37,5),(131071,18),(499711,19),(1685503,5)]),(300,40452067,2,0,2,0,[(131071,17),(499711,18)]),(3725,0,12,0,2,0,[(499711,106),(3897727,54),(4194271,201)]),(1983,0,2,0,4,0,[(37,9),(8191,9),(131071,42),(499711,44)])]) s25
  have c26:=rp [s19,s24,s25] ⟨c19,c24,c25,.intro⟩ (p4 [(1432,3145721,4,0,2,23,[(37,22),(823,25),(24571,17),(131071,43),(524287,11)]),(3595,16777183,4,0,2,0,[(131071,30),(499711,31),(1948861,32)]),(2429,0,2,0,2,5,[(131071,13),(499711,13),(1948861,14),(16777183,5)])]) s26
  have c27:=r1 (p4 [(2812,33554167,2,0,2,14,[(499711,16),(786271,12),(1685503,7)]),(1246,0,12,0,2,115,[(37,36),(499711,115),(786271,80),(1685503,41),(33554167,14)])]) s27
  have c28:=r1 (p4 [(3863,33554167,4,0,4,20,[(24571,20),(499711,91),(7795441,93)]),(2556,15590881,4,0,2,0,[(131071,29),(499711,31),(7795441,32)])]) s28
  have c29:=rp [s26,s27,s28] ⟨c26,c27,c28,.intro⟩ (p4 [(512,1048447,2,0,4,11,[(24571,11),(131071,23),(974431,50)]),(2838,1685503,4,0,2,14,[(37,13),(823,15),(24571,9),(131071,26),(1048447,51)]),(3247,4194271,4,0,4,71,[(24571,46),(131071,9),(499711,9),(1048447,34),(3897721,71)]),(321,0,12,0,2,0,[(499711,32),(3897721,262),(4194271,61)]),(2021,15590881,2,0,2,7,[(499711,9),(786271,7),(4194271,16),(7795441,9)])]) s29
  have c34:=r0 s34
  have c35:=rp [s34] ⟨c34,.intro⟩ (p16 [(8102,6290681,4,0,2,8,[(61,69),(131071,9),(524287,33),(786271,8)])]) s35
  have c49:=r1 (p4 [(2435,4194271,12,0,2,0,[(61,153),(24571,13),(131071,19),(524287,73),(3897721,157)]),(1621,15590881,4,0,2,0,[(61,27),(24571,9),(524287,51),(4194271,26),(7795441,14)])]) s49
  have c50:=r0 s50
  have c51:=rp [s49,s50] ⟨c49,c50,.intro⟩ (p4 [(2076,0,4,0,2,0,[(61,63),(24571,6),(524287,30),(4194271,15)]),(1852,0,2,0,2,0,[(7995391,29),(33554167,7),(124727221,8)])]) s51
  have c62:=r0 s62
  have c69:=r1 (p4 [(776,0,4,0,2,0,[(8191,25),(36857,45),(524287,25)]),(1248,0,4,0,2,0,[(60901,45),(589711,19),(7995391,22),(67108351,11)])]) s69
  have c80:=r0 s80
  have c82:=r0 s82
  have c83:=r0 s83
  have c84:=rn [s83] ⟨c83,.intro⟩ s84
  have c85:=rp [s84] ⟨c84,.intro⟩ (p4 [(1219,0,4,0,2,0,[(3547,20),(8191,34),(131071,9),(524287,34)]),(226,524287,4,0,2,41,[(3547,18),(8191,31),(131071,8),(210943,13)]),(282,786431,4,0,2,15,[(61,5),(3547,20),(8191,34),(131071,9),(210943,14),(524287,34)]),(3377,0,2,0,2,17,[(3547,8),(8191,13),(524287,13)]),(2523,0,4,0,2,0,[(61,6),(3547,23),(8191,40),(131071,10),(524287,40)])]) s85
  have c86:=rn [s82,s85] ⟨c82,c85,.intro⟩ s86
  have c87:=r1 (p4 [(1139,7995391,4,0,2,0,[(61,30),(16381,29),(56767,33),(131071,15)]),(3526,7995391,2,0,2,0,[(61,10),(16381,9),(524287,18),(4194271,9)]),(2215,0,12,0,2,0,[(61,163),(16381,39),(56767,45),(524287,78),(2530783,5),(4194271,39)])]) s87
  have c88:=r1 (p4 [(3055,786271,12,0,2,0,[(61,18),(8191,134),(13183,5),(56767,77),(524287,134)])]) s88
  have c89:=r1 (p4 [(1025,0,4,0,2,0,[(6143,40),(56767,35),(131071,15),(1048447,30)])]) s89
  have c90:=rp [s88,s89] ⟨c88,c89,.intro⟩ (p4 [(3760,131071,4,524286,16,0,[(61,144),(887,79),(8191,274),(24571,92)]),(1109,499711,4,524286,2,0,[(887,17),(8191,15),(24571,19)]),(3671,0,12,524286,2,0,[(887,55),(8191,48),(24571,64),(131071,12)])]) s90
  have c91:=r0 s91
  have c92:=rn [s86,s87,s90,s91] ⟨c86,c87,c90,c91,.intro⟩ s92
  exact ⟨c92,c29,c51,c35,c69,c10,c62,c80,.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor true [s9,s61,s33,s38,s30,s67,s36,s11] := by
  have c0:=r1 (p16 [(145,5055487,4,0,2,6,[(37,14),(61,55),(4937,7),(262111,11),(524287,26),(4194271,13)]),(3226,0,2,0,2,0,[(37,6),(61,26),(262111,6),(524287,13)]),(12246,7995391,2,0,2,0,[(37,8),(61,10),(262111,8),(524287,19),(4194271,10)])]) s0
  have c1:=r0 s1
  have c2:=r1 (p4 [(2834,1023408223,2,2147483646,16,33,[(37,33),(61,91),(524287,33),(10110943,143)]),(421,2046820351,2,2147483646,2,6,[(37,6),(524287,6),(2096893,5),(10110943,6)]),(3421,0,2,2147483646,256,845,[(37,790),(524287,734),(2096893,623),(10110943,790)])]) s2
  have c3:=r0 s3
  have c4:=rn [s2,s3] ⟨c2,c3,.intro⟩ s4
  have c5:=rp [s4] ⟨c4,.intro⟩ (p4 [(3269,6291437,4,0,256,708,[(37,708),(61,7723),(8191,708),(131071,921),(315967,6107)])]) s5
  have c6:=r1 (p4 [(1295,46763263,4,0,2,14,[(37,12),(4937,5),(499711,73),(1048573,8),(33554167,10)])]) s6
  have c7:=rp [s0,s1,s5,s6] ⟨c0,c1,c5,c6,.intro⟩ (p4 [(3261,1048573,2,0,2,7,[(61,6),(4937,9),(131071,10),(524287,7),(1048447,19)]),(481,1048573,4,0,4,0,[(61,29),(4937,46),(131071,56),(524287,14),(1048447,111)]),(2028,1806941,4,0,2,12,[(37,5),(61,14),(4937,21),(131071,25),(1048447,49),(1048573,9)]),(3055,0,2,0,4,0,[(37,17),(4937,16),(499711,24),(1048447,10),(4194271,45)]),(3448,0,2,2147483646,16,0,[(37,57),(786431,42),(5055487,47),(33554167,145),(63963007,76)]),(3782,310377607,12,2147483646,2,0,[(37,55),(786431,25),(1048573,54),(5055487,22),(33554167,107),(63963007,56)])]) s7
  have c8:=r0 s8
  have c9:=rn [s7,s8] ⟨c7,c8,.intro⟩ s9
  have c11:=r0 s11
  have c30:=r1 (p4 [(3248,0,4,0,2,0,[(61,44),(524287,21),(730823,30),(4194271,11)])]) s30
  have c31:=r0 s31
  have c32:=r1 (p4 [(1267,310377607,4,2147483646,2,0,[(37,8),(61,30),(786271,19),(786431,9),(1048573,29),(33554167,28)]),(3471,0,4,2147483646,2,0,[(61,19),(8191,5),(786271,24),(786431,6),(33554167,36)]),(3601,0,12,2147483646,2,0,[(61,75),(8191,19),(786271,95),(786431,18),(1048573,72)])]) s32
  have c33:=rn [s31,s32] ⟨c31,c32,.intro⟩ s33
  have c36:=r0 s36
  have c37:=r1 (p4 [(2558,15590881,12,0,2,34,[(61,80),(524287,151),(786271,34),(4194271,76),(7795441,41)])]) s37
  have c38:=rp [s37] ⟨c37,.intro⟩ (p4 [(725,7995391,2,0,2,5,[(61,10),(524287,19),(786271,5),(4194271,10)]),(782,7995391,2,0,2,0,[(61,8),(524287,15),(7795441,16)]),(2299,0,4,2147483646,4,0,[(786271,12),(3145721,95),(3897721,39),(7995391,75)])]) s38
  have c52:=r1 (p4 [(3506,0,2,2147483646,16,54,[(24571,47),(1048573,113),(31981567,40)])]) s52
  have c53:=r1 (p4 [(2883,0,2,0,2,0,[(24571,11),(1048447,16),(511705021,8),(31930137853,9)])]) s53
  have c54:=rp [s52,s53] ⟨c52,c53,.intro⟩ (p4 [(2354,7995391,4,0,2,0,[(61,48),(24571,16),(131071,23),(1948861,25)])]) s54
  have c55:=r0 s55
  have c56:=r1 (p4 [(80,1023410041,2,2147483646,2,5,[(24571,5),(33554167,23)])]) s56
  have c57:=rn [s56] ⟨c56,.intro⟩ s57
  have c58:=rp [s57] ⟨c57,.intro⟩ (p4 [(1596,12581357,4,0,2,0,[(61,22),(24571,8),(131071,11),(524287,41),(7795441,44)]),(1482,0,2,0,2,7,[(61,18),(24571,6),(3897721,7),(4194271,18)]),(123,0,4,2147483646,2,0,[(3897721,26),(7995391,50),(9435263,21)]),(1408,0,4,2147483646,4,0,[(3897721,79),(33554167,37),(255852511,77)])]) s58
  have c59:=rp [s58] ⟨c58,.intro⟩ (p4 [(2654,4717631,4,0,2,25,[(61,45),(24571,14),(131071,6),(524287,22),(1948861,6),(2096893,15)])]) s59
  have c60:=rp [s59] ⟨c59,.intro⟩ (p4 [(357,6290681,4,0,2,15,[(61,36),(24571,15),(131071,5),(524287,17),(3897721,36)]),(3848,4717631,2,0,16,101,[(61,138),(24571,59),(524287,66),(1048447,75),(4194271,33)]),(1429,4194271,4,0,2,0,[(61,46),(131071,6),(3897721,47)]),(2534,0,4,0,2,0,[(61,40),(131071,5),(524287,19),(3897721,41)]),(1319,0,4,0,2,0,[(61,37),(131071,5),(524287,18),(3897721,38)]),(3702,7995391,4,0,2,23,[(61,14),(24571,24),(524287,27),(4194271,14),(7795441,29)]),(2682,7995391,4,0,2,0,[(61,18),(524287,35),(4194271,18),(7795441,37)]),(3428,7995391,2,0,4,0,[(61,16),(524287,31),(4194271,16),(7795441,33)]),(2775,9435263,4,0,2,0,[(524287,33),(4194271,17),(7795441,35),(7995391,34)])]) s60
  have c61:=rp [s54,s55,s60] ⟨c54,c55,c60,.intro⟩ (p4 [(3935,1048573,12,0,2,58,[(61,40),(24571,34),(131071,75),(524287,43),(974431,162)]),(1363,3145721,2,0,4,20,[(61,21),(24571,15),(131071,39),(524287,10),(1048447,13)]),(1920,1948861,2,0,2,10,[(61,11),(24571,8),(131071,20),(1048573,7)]),(1638,4717631,12,0,2,88,[(61,106),(24571,45),(131071,13),(1048573,47),(3897721,108)]),(3241,0,4,0,2,32,[(61,34),(24571,25),(524287,16),(2096893,11),(4194271,8)]),(896,0,12,0,2,0,[(61,153),(24571,13),(3897721,157),(4194271,37)])]) s61
  have c67:=r1 (p4 [(3446,786431,4,0,2,16,[(6143,26),(8191,39),(60901,13)])]) s67
  exact ⟨c9,c61,c33,c38,c30,c67,c36,c11,.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible true (initial true) := by
  obtain ⟨c47,c79,c65,c18,c13,c15,c68,c70,_⟩ := group0
  obtain ⟨c92,c29,c51,c35,c69,c10,c62,c80,_⟩ := group1
  obtain ⟨c9,c61,c33,c38,c30,c67,c36,c11,_⟩ := group2
  have c48:=rp [s33,s35,s36,s38,s47] ⟨c33,c35,c36,c38,c47,.intro⟩ (p4 [(675,1685503,2,0,2,11,[(37,9),(61,8),(823,9),(131071,16),(524287,11)]),(657,3897727,2,0,16,71,[(61,104),(823,41),(131071,197),(1048573,62)])]) s48
  have c63:=rp [s11,s13,s15,s18,s29,s30,s48,s51,s61,s62] ⟨c11,c13,c15,c18,c29,c30,c48,c51,c61,c62,.intro⟩ (p4 [(4050,786431,4,0,2,6,[(37,15),(61,7),(823,38),(8191,49),(24571,6),(131071,13)]),(1349,1685503,4,0,2,19,[(37,19),(61,20),(823,22),(24571,14),(131071,37)]),(3996,1048573,2,0,2,7,[(37,6),(61,6),(823,26),(24571,5),(131071,11),(524287,7)]),(2620,974431,12,0,4,32,[(37,45),(61,55),(823,239),(8191,374),(131071,94)]),(3926,974431,12,0,2,0,[(37,26),(61,25),(823,117),(8191,187),(131071,47)]),(3505,2096893,2,0,2,11,[(37,8),(61,8),(823,8),(24571,6),(131071,14),(524287,8),(1048447,5)]),(3562,0,12,0,2,48,[(37,43),(61,43),(823,202),(24571,25),(131071,82),(1048573,18)]),(410,2096893,12,0,2,78,[(37,64),(61,65),(823,69),(24571,32),(131071,123),(1048447,15),(1048573,26)]),(112,1048447,4,0,2,0,[(61,16),(131071,29),(974431,63)]),(3256,2096893,2,0,2,14,[(61,9),(24571,7),(131071,18),(524287,10),(1048447,6)]),(2236,0,4,0,2,27,[(37,17),(61,18),(823,19),(24571,13),(131071,33),(524287,18),(2096893,6)]),(3459,0,4,0,2,34,[(37,11),(61,35),(24571,26),(262111,8),(1685503,13),(4194271,9)]),(2296,4194271,2,0,16,140,[(61,126),(24571,73),(1048447,49),(1048573,65),(1685503,50)]),(3759,4194271,2,0,2,15,[(61,15),(823,6),(24571,10),(1048573,8),(2096893,5)]),(1074,2096893,2,0,256,679,[(61,1069),(131071,2037),(1048447,679),(1948861,2192)]),(847,2096893,2,0,2,0,[(61,9),(131071,16),(1948861,18)]),(3517,3145721,2,0,16,83,[(37,35),(61,94),(24571,76),(131071,175),(524287,44),(1685503,37)]),(1404,6291437,4,0,2,31,[(37,9),(61,51),(24571,12),(131071,6),(1685503,12),(2096893,16)]),(1067,0,12,0,2,0,[(61,67),(24571,6),(131071,128),(1948861,137)]),(3072,4717631,4,0,2,39,[(37,10),(61,39),(24571,13),(1048447,11),(1048573,17),(1685503,13),(4194271,10)]),(38,4717631,2,0,2,14,[(37,5),(61,18),(823,7),(24571,6),(1048573,9),(2096893,6),(4194271,5)]),(1850,7995391,4,0,2,45,[(37,11),(61,18),(24571,17),(1685503,16),(2096893,23),(4194271,18)]),(1248,4194271,2,0,2,5,[(61,14),(2096893,5),(3897721,14)]),(2554,0,2,0,2,6,[(61,17),(2096893,6),(3897721,18),(4194271,5)])]) s63
  have c66:=rp [s63,s65] ⟨c63,c65,.intro⟩ (p4 [(1766,524287,2,0,2,13,[(37,5),(823,6),(8191,10),(24571,13)]),(1989,524287,2,0,4,29,[(37,9),(823,15),(8191,22),(24571,29)]),(1033,786271,2,0,4,33,[(37,10),(823,17),(8191,25),(524287,25)]),(137,786271,2,0,4,0,[(37,13),(823,29),(196583,13),(524287,39)]),(2343,0,4,0,2,0,[(8191,30),(24571,40),(524287,30)]),(2155,786271,2,0,2,0,[(37,6),(823,10),(8191,14),(524287,14)]),(489,786271,12,0,2,117,[(37,26),(823,69),(8191,88),(24571,10),(524287,88)]),(3023,0,4,0,2,37,[(37,9),(823,22),(8191,28),(524287,28)]),(3646,0,12,0,2,0,[(37,43),(61,20),(823,114),(196583,49),(524287,146)]),(2051,0,4,0,2,0,[(37,10),(823,26),(8191,33),(374783,6),(524287,33)]),(2378,786431,2,0,256,0,[(37,747),(823,1580),(8191,2162),(524287,2162)]),(288,0,4,0,16,0,[(37,95),(823,251),(8191,321),(524287,321)])]) s66
  have c71:=rp [s10,s66,s67,s68,s69,s70] ⟨c10,c66,c67,c68,c69,c70,.intro⟩ (p4 [(513,131071,2,524286,4,0,[(61,17),(8191,32),(36857,15)]),(3712,499711,2,524286,2,0,[(8191,7),(36857,12)]),(1634,0,2,524286,2,6,[(61,9),(8191,17)]),(3133,374771,4,524286,2,18,[(37,6),(823,10),(6143,9),(262111,27)]),(1651,0,2,524286,2,7,[(823,6),(8191,16),(72223,5)]),(816,524221,4,524286,2,0,[(37,6),(823,12),(36857,29)]),(2793,0,2,0,2,0,[(823,6),(8191,10),(36857,18),(524287,10)]),(97,0,4,524286,2,0,[(37,6),(823,11),(8191,15),(36857,26)]),(2043,0,12,0,2,0,[(823,55),(36857,156),(524287,88)]),(810,0,2,0,2,0,[(37,5),(823,9),(36857,22),(524287,12)]),(311,0,2,0,2,0,[(37,5),(823,9),(36857,22),(524287,12)]),(3004,0,4,0,2,0,[(37,9),(823,23),(36857,51),(131071,8),(524287,29)])]) s71
  have c81:=rn [s9,s71,s79,s80] ⟨c9,c71,c79,c80,.intro⟩ s81
  exact rp [s81,s92] ⟨c81,c92,.intro⟩ (p4 [(2496,4513,2,8190,16,95,[(37,41),(103,44)]),(3119,7103,2,8190,4,0,[(37,10),(103,19),(1951,14)]),(3420,0,2,0,2,6,[(37,6),(103,13),(1951,11),(6143,7),(8191,11)]),(305,0,4,0,2,0,[(103,28),(1951,24),(6143,15),(7103,13),(8191,23)]),(3689,0,2,0,2,0,[(1951,12),(6143,8),(7621,12),(8191,11)])]) (initial true)
end OMA.SuppliersT61103F.Search

namespace OMA.SuppliersT73103F.Search
open OMA.SuppliersF.Search
open DTree (l n)

private def d0 : DTree := n 10 (n 5 (n 2 (n 1 (l [89,29,509]) (l [23,2551,20411,263])) (n 3 (l [41,29021,809]) (n 4 (l [31,2609,271]) (l [19,101,61,541,31,29,389,229,3187,59,263,131])))) (n 7 (n 6 (l [283,17,23]) (l [461,41,9011,20873,23,8011,4517])) (n 8 (l [5923,4987,653,311,19,41281,2351,17]) (n 9 (l [101,113,41,983,151]) (l [41,79,19,479,64763]))))) (n 15 (n 12 (n 11 (l [31,17,131,19,839]) (l [23,19,1171,71])) (n 13 (l [137,71,1381,43,199,31,173,73]) (n 14 (l [41,23,103,3803,241]) (l [587,1549,31,23,10883,911,5779,59,29])))) (n 17 (n 16 (l [631,71,283,17]) (l [463,1913,3089,97,211,203821])) (n 18 (l [17,37,67,29]) (n 19 (l [113,31,41,17,4721,4324081]) (l [6427,109,2543,59,163,449,4733,121421])))))
private def d1 : DTree := n 30 (n 25 (n 22 (n 21 (l [661,17,137,283,53,17989]) (l [211,607,17])) (n 23 (l [23,149,37,2837,137,313,4127]) (n 24 (l [17,73,3209,199]) (l [29,23,1193,1607,193,1487,1117])))) (n 27 (n 26 (l [17,193,43,53,7727,2971,941]) (l [17,59,9043,421])) (n 28 (l [17,433,191,7019,347,59,61]) (n 29 (l [37,1319,17,491,29]) (l [71,1213,52561,19,17]))))) (n 35 (n 32 (n 31 (l [107,233,29,10093,1033]) (l [37,109,47,30097])) (n 33 (l [19,397,167]) (n 34 (l [17,107]) (l [277,31,89,251,67,1423,514561,113])))) (n 37 (n 36 (l [19,23,64811]) (l [37,1741,19,20509,2297])) (n 38 (l [61,14723,53,1823,59]) (n 39 (l [37,379,89,113,31,79,283,19]) (l [19,31,71,73,1193,691,29,23])))))
private def d2 : DTree := n 50 (n 45 (n 42 (n 41 (l [41,19,71,269,43,31,109,37,70223]) (l [17,107,131,4021,7549,19,6271,41411,1993])) (n 43 (l [5779,2153,1559,19,37]) (n 44 (l [41,114329,23]) (l [17,881,107,127,19,29,41,821,907])))) (n 47 (n 46 (l [1291,191,199,43,6131,17,1511,29,213881,47]) (l [29,991,1223,149257,17,13367,43])) (n 48 (l [17,107,19]) (n 49 (l [23,17,89,31,587,53,29,47,1430089]) (l [19,23,43,337,1483,5167,17,47,67]))))) (n 55 (n 52 (n 51 (l [163,89,1619,41,113]) (l [61,17,31,229])) (n 53 (l []) (n 54 (l [41,71,571,53,7193,131,73613]) (l [41,227,1531,47,19,23])))) (n 57 (n 56 (l [47,3491,2477,97,199]) (l [53,8089])) (n 58 (l [449,19,23]) (n 59 (l [79,127,23,47,37,17,181]) (l [31,367,67,17,23,1237])))))
private def d3 : DTree := n 70 (n 65 (n 62 (n 61 (l [53,16763,43,223211,109]) (l [79,59,223,571,17])) (n 63 (l [457,31,6151,149,113,23,17,863,55381,5563,47,400199]) (n 64 (l [1103,95929]) (l [19,107,185723,3163,97,29])))) (n 67 (n 66 (l [167,1019,31,317,81049,17,577007]) (l [197,47,17])) (n 68 (l [29,1613,3931,47,2273,101,8713]) (n 69 (l [61,3463,14449,83,179209,47]) (l [31,13291,19]))))) (n 75 (n 72 (n 71 (l [67,19,83,1447,293,271,113,37,8039]) (l [19,1553,137])) (n 73 (l [19,29,23,211,80909,1063,31]) (n 74 (l [43,39443,383,29]) (l [83,223,41,46337,353,61,677,17,43])))) (n 77 (n 76 (l [17,439,107,97]) (l [53,28627,2459])) (n 78 (l [29,17,23,257,48859]) (n 79 (l [263,41,31,47,12799,2707,337,67,617,23,73,179]) (l [127,43,41,571,359,4271,61,15973])))))
private def d4 : DTree := n 90 (n 85 (n 82 (n 81 (l [19,53,47,17,45119,9613]) (l [43,29,137,79,17,139,101,193789,19,18947])) (n 83 (l [37,137,4421]) (n 84 (l [23,401,19,4073,2081,421,6073]) (l [83,127,313,37])))) (n 87 (n 86 (l [103,139,131,367,50321,90599,29,3259]) (l [17,43,719,19,367,41,97,709])) (n 88 (l [281,1201]) (n 89 (l [211,29,61,79,23,109,293,557,8527,18041]) (l [199]))))) (n 95 (n 92 (n 91 (l [19,1009,619,113,59,23,101]) (l [373,3581,59,79])) (n 93 (l [59,23,311,347]) (n 94 (l [23,19,97,41,71,9283]) (l [4027,6037,67,41,37,13159,43991])))) (n 97 (n 96 (l [1409,31,5897]) (l [191,1699,971,227,167])) (n 98 (l [17,43]) (n 99 (l [1997,163,17,47]) (l [1871,449,1301,2719,25097,113,2237])))))
private def d5 : DTree := n 110 (n 105 (n 102 (n 101 (l [263,17,1117,293,71,47,191]) (l [547,17,19,113,109,199])) (n 103 (l [47,761,17,421,49409,131,433,43,22159,491,19]) (n 104 (l [23,1061,31,523,53]) (l [19,2711,113,53,809,67,131,23])))) (n 107 (n 106 (l [29,593,3967,877,17,499,191]) (l [59,283,29,157])) (n 108 (l [2789,137,233,263,41]) (n 109 (l [199,109,19,311,461,31]) (l [89519,397,127,6361]))))) (n 115 (n 112 (n 111 (l [23,2837,17,29311,725723]) (l [1867,211,29,757,57557])) (n 113 (l [41,359]) (n 114 (l [19,1847,103,43]) (l [229,233,41,7069,7417,19])))) (n 117 (n 116 (l [29,17,613,277,71]) (l [17,41,211,137,859,10691])) (n 118 (l [19,23,113,2963,43,55163,37,7817,53881,6521]) (n 119 (l [41,463,67,37,17257,89,17,23,19]) (l [15287,83,24923])))))
private def d6 : DTree := n 130 (n 125 (n 122 (n 121 (l [23,17,53,4099,211,313,19]) (l [67,17,23,281767,2927])) (n 123 (l [23,389,1663,89,37]) (n 124 (l [47,31,17]) (l [19,3359,17,281])))) (n 127 (n 126 (l [41,29,149,17]) (l [61,109,431,131])) (n 128 (l [37,359,272359,199]) (n 129 (l [157,23,37,2617,283,37273,59,271,67]) (l [467,3527,73351,61]))))) (n 135 (n 132 (n 131 (l [17,397,1949,5279,43]) (l [19])) (n 133 (l [41,17,23,101,59]) (n 134 (l [421,1483,31,5527,251,137]) (l [139,41,827,79])))) (n 137 (n 136 (l [23,17,19,719,151,83,199931,61,308813]) (l [19,73,1289,23,17,29,1613,9439])) (n 138 (l [41,28933,677]) (n 139 (l [823,3257,37,9007,431,7823,79,895861,73]) (l [41,29,197,31,71,53777])))))
private def d7 : DTree := n 150 (n 145 (n 142 (n 141 (l [2213,79,1531,59,31]) (l [6091,101,30307,17,331691])) (n 143 (l [59,23,47,61,17,67,277]) (n 144 (l [19,727,1951]) (l [43,19,173,29,97,41])))) (n 147 (n 146 (l [97,463,1301,379,17,53]) (l [17,181,239,23,31,173,449,20341,379])) (n 148 (l [31,193,29,17,145589,67,421]) (n 149 (l [547,17047,13183,683,41,107,17,19,1583,3571,751]) (l [4339,6719,29,79,599,19,163,31]))))) (n 155 (n 152 (n 151 (l [53,197,37,1237,193,73,19]) (l [31,37,19,5281])) (n 153 (l [293,101,47,7949,233,5987]) (n 154 (l [59,19,23,4643,7859191]) (l [19,29,61,2311])))) (n 157 (n 156 (l [313,211,1993]) (l [17,3373,829,19,131,41,221453])) (n 158 (l [23,313,263,19]) (n 159 (l [17,23]) (l [17,43,61,101,107])))))
private def d8 : DTree := n 170 (n 165 (n 162 (n 161 (l [67,359,127,17]) (l [41,15683,1237,2383,61,223,229153,101])) (n 163 (l [23,233,181,67,97973,4733,443,17,1277]) (n 164 (l [23,37,7247,19,1667,167]) (l [19,1051,17,1201,59])))) (n 167 (n 166 (l [23,181,5407,43,37,2663]) (l [683,23,67,211,52153,47])) (n 168 (l [1873,719,8941,37,53]) (n 169 (l [101,2633,449,1511,113]) (l [53,19,281,23,119653,193]))))) (n 175 (n 172 (n 171 (l [193,109,37,1283,1249,43,17]) (l [71,173,17,23,105277,1672963])) (n 173 (l [29,709,23,793901]) (n 174 (l [19,41,31,18013,53,7019,1621,17]) (l [3187,37,113,89,17,3461,31])))) (n 177 (n 176 (l [5923,47,19,23,67,757487,29]) (l [17,311,79,389,137,44699,1429,1259,83])) (n 178 (l [23,467,8111,4201,17,31,37]) (n 179 (l [17,37967,191]) (l [29,191,223,211,2243,4457,306167,97,11243,6197,15643])))))
private def d9 : DTree := n 190 (n 185 (n 182 (n 181 (l [19,3929,6199,8209,113,17]) (l [29,367,1607,41,137,131,149,59359,19,401])) (n 183 (l [113,479,4327,23,2887,19]) (n 184 (l [67,29,14447,197,269,71,19,59]) (l [109,14891,8273,19,1471,593,188677])))) (n 187 (n 186 (l [181,47,521,17,2239,23,89]) (l [73,157,43,83,1039,29,5051,619,23,23789])) (n 188 (l [29,31,40343,557,431]) (n 189 (l [293,587,79,89,17,132103,877,157,10799,37]) (l [313,347,27617,163,23,277]))))) (n 195 (n 192 (n 191 (l [3691,761,43013,29,63667,47,31,23]) (l [43,113,3457,68699,419,12457])) (n 193 (l [29,31,97,37,619,101,93893,71]) (n 194 (l [61,397,337,587,197,41,17]) (l [29,59,31,853,1103])))) (n 197 (n 196 (l [23,167,19,149,83,101,137,36469,31]) (l [233,31,113,23,3061,73])) (n 198 (l [79,89,29,761,54167]) (n 199 (l [61,3109,37,223,23]) (l [173,181,23,109])))))
private def d10 : DTree := n 210 (n 205 (n 202 (n 201 (l [6563,89,829,41]) (l [113,19,31,4993,563,1777,59,53,131])) (n 203 (l [19,1999,6011,863,29,37,107]) (n 204 (l [23,2971,43,53,1129,76379,37,19,1151,3691]) (l [31,17,113,127,181,229,19])))) (n 207 (n 206 (l [17,4909,45341,17417]) (l [19,137,8117,29,43,1217,23,4110269])) (n 208 (l [67]) (n 209 (l [19,209717]) (l [17,73,2269,31,109,139,131,97,41,79]))))) (n 215 (n 212 (n 211 (l [31,29,787,37,30427,53]) (l [241,23,1733,397,59,229])) (n 213 (l [19,47,157,2341]) (n 214 (l [19,271,761,61,349]) (l [271,47,23,257])))) (n 217 (n 216 (l [47,13877,71,251,70717,17]) (l [17,181,29,236507,43])) (n 218 (l [79,83,41,523,109873,5843,37]) (n 219 (l [19,47,1483,59,29,3067,157]) (l [17,19,303469,37])))))
private def d11 : DTree := n 230 (n 225 (n 222 (n 221 (l [661,5197,107,19,1447]) (l [19,191])) (n 223 (l [251,19,431,17,89,109,1381]) (n 224 (l [821,739,51769,4481,257]) (l [17,199,3307,313,191,29,503,1987,97])))) (n 227 (n 226 (l [643,641,17,23]) (l [149,19,18671,29959,47387])) (n 228 (l [71,139,53,26597,8053,19]) (n 229 (l [131,11071,29,151]) (l [17,67]))))) (n 235 (n 232 (n 231 (l [457,83,1933,17,5701,421]) (l [4903,193])) (n 233 (l [61,101,191,17]) (n 234 (l [23,19,5821,373,1019,31,29]) (l [67,71,41,23,1103,59497,137,349313,59,613009,131,947,19])))) (n 237 (n 236 (l [29,31,43,19571,139,1759]) (l [23,10463,43,31])) (n 238 (l [97,6599,3463]) (n 239 (l [23,271,5399,79,37,19]) (l [1361,37,6709,95467,107])))))
private def d12 : DTree := n 250 (n 245 (n 242 (n 241 (l [89,19753,3457,79,43,166259]) (l [19,127,29,3889,32839,23,67])) (n 243 (l [4643,31,19,23,41,29]) (n 244 (l [19,67,443]) (l [12007,1237,389,19])))) (n 247 (n 246 (l [3583,191,6599,2141,107,18719,29]) (l [61,17,41,769,811,113,109,53])) (n 248 (l [29,41,31]) (n 249 (l [9403,17,19,79]) (l [17,137,61,499]))))) (n 255 (n 252 (n 251 (l [23,30431,1031,29]) (l [19,541,3221,1823,37,32423,23,67])) (n 253 (l [29,191,1811,53]) (n 254 (l [19,17,83,47,53]) (l [139,31,673,113])))) (n 257 (n 256 (l [19,1567]) (l [43,53,31,17])) (n 258 (l [47,1187,193,23]) (n 259 (l [461,23,43]) (l [23,43,20399,29741,31,277])))))
private def d13 : DTree := n 270 (n 265 (n 262 (n 261 (l [151,53,227,467,17,23,31,13553]) (l [173,181,17,3137,1777])) (n 263 (l [331,74713,73,149]) (n 264 (l [17,2027,2999]) (l [17,41,37,73,29,53,19,373])))) (n 267 (n 266 (l [17,41,61,107]) (l [181,167,19,17,23,31,4153])) (n 268 (l [5857,2347,37]) (n 269 (l [349,29,239,53]) (l [1109,59]))))) (n 275 (n 272 (n 271 (l [19,16189]) (l [373,251,19,61])) (n 273 (l [41,6203,688573]) (n 274 (l [19,149,17,73,61,142949]) (l [47,11311,653,79,461,41,150889,431])))) (n 277 (n 276 (l [71,1031,43,23,541,149531]) (l [17,53,71,73,67,29])) (n 278 (l [17,157,19,101,31,37,773713]) (n 279 (l [19,151,79,114769,103,223051,43]) (l [17,29,127,20201,79,479,73])))))
private def d14 : DTree := n 290 (n 285 (n 282 (n 281 (l [19,23,347,41]) (l [101,499,61,97,19,691,17,23])) (n 283 (l [223,43,17,89]) (n 284 (l [577,373,71,52747,29,19,227]) (l [3727])))) (n 287 (n 286 (l [17,857,71,46457]) (l [19,23,2927,593,397])) (n 288 (l [23,47,4357,17,149,151]) (n 289 (l [43,31,1321,17]) (l [281,79,157,359,167,103,1889,613]))))) (n 295 (n 292 (n 291 (l [107,23,97]) (l [89,179,37,13789,73,491])) (n 293 (l [227,2531,523]) (n 294 (l [9689,23,227,19,1627,61]) (l [31,4451,1223,23,157,251,61,46141,2399])))) (n 297 (n 296 (l [379,3343,37,17,53,59]) (l [47,349,59,29])) (n 298 (l [79,17,59,1031,103,47,246073,109,23,5503,359,31]) (n 299 (l [17,9697,23,239,2445721]) (l [1307,41,79,11243,23,101])))))
private def d15 : DTree := n 310 (n 305 (n 302 (n 301 (l [1009,37,21407,97,307,563,733]) (l [8123,43,103,19,647,191,17,83,29])) (n 303 (l [349,16097,43,41,29]) (n 304 (l [19,6151,59,17,23]) (l [43,1321,17,139,6983,10667,31039,739,31])))) (n 307 (n 306 (l [521,19,88591,17,983]) (l [439,67,1777,2551,59,211])) (n 308 (l [17,19,67,79]) (n 309 (l [227,331,797,29761]) (l [29,149,113,2137,23609,599,17]))))) (n 315 (n 312 (n 311 (l [37,83,97,43]) (l [41,37,383])) (n 313 (l [113,43,29,29851,83,199,6967]) (n 314 (l [139,2707,19,2293,43,17,71]) (l [23,839,17,919,179,37,61])))) (n 317 (n 316 (l [19,113,17,109,449,373,67,89]) (l [499,109])) (n 318 (l [29,19]) (n 319 (l [229,2683,17,47,67559,2861,95723]) (l [839,23,1069,277,149,8609,37])))))
private def d16 : DTree := n 330 (n 325 (n 322 (n 321 (l [23,67,1223,83,17,503,15263,44819,43,74887]) (l [197,31,34171,77617])) (n 323 (l [23,577,17,3541,31,769,809]) (n 324 (l [89,271,19,113,2129,691]) (l [59,827,43,17,144899,127,46810721])))) (n 327 (n 326 (l [97,887,71,55243]) (l [17,37,31,127])) (n 328 (l [17,281,2333,71,23,83,19]) (n 329 (l [487,71,31,23,353,43,79,4903]) (l [137,6761,1777,17,3769,19]))))) (n 335 (n 332 (n 331 (l [431,359,19,347,59,269,29,20897,109,43]) (l [17,37,797,23,73,47,1723,1663,31])) (n 333 (l [43,23,11827,31]) (n 334 (l [23,14533,19,17,71,31,23497]) (l [53,29,29959,59219,653])))) (n 337 (n 336 (l [83,67,5179,69257,59,71]) (l [787,61,79,33601,467])) (n 338 (l [17,19,9811]) (n 339 (l [97,19,17,263,113,61,47,43]) (l [27917,32569,84067,2437,56687])))))
private def d17 : DTree := n 350 (n 345 (n 342 (n 341 (l [17,53,69427,211,151]) (l [14633,29,3793,42293,19])) (n 343 (l [2593,107,97]) (n 344 (l [19,1019,9661,13789,941,31,167,311,53,326023]) (l [29,193,79])))) (n 347 (n 346 (l [241,31,3863,225263]) (l [31,17,2789,151,1789])) (n 348 (l [1373,41,23,89,29]) (n 349 (l [19,277]) (l [1571,37,53,883,397,61]))))) (n 355 (n 352 (n 351 (l [71,181,829,17,23,170503,150979]) (l [15017,17])) (n 353 (l [17,23,29,887,9241,19,3511]) (n 354 (l [23,37,181,2441]) (l [19,41,71,2677,251])))) (n 357 (n 356 (l [223,53]) (l [17,151,317,73061,20333,29])) (n 358 (l [17,541,827,31,41,101,19759,47]) (n 359 (l [61,29,593,127,1117,3767,31,317]) (l [17,71,59,23,19,83,31793])))))
private def d18 : DTree := n 370 (n 365 (n 362 (n 361 (l [47,2767,19,31]) (l [331,17,3203,19,202613])) (n 363 (l [71,46141]) (n 364 (l [17,73,1693,4229,29,59,137,113717,19,7793,47293,79,23]) (l [23,61,97,43,157])))) (n 367 (n 366 (l [19,257,5059,41,17]) (l [1367,53,17,23,1217,350459,4507,523])) (n 368 (l [109,19,367,9661,37,8329]) (n 369 (l [17]) (l [17,19,1447,67,3671,29,43,181]))))) (n 375 (n 372 (n 371 (l [23,41,83,1747,17,593,5927,47]) (l [37,19,41])) (n 373 (l [27791,22147,41]) (n 374 (l [359,31,41,139,6947]) (l [73,71,313,154619])))) (n 377 (n 376 (l [19,677,23,17,53]) (l [919,19,149,73,197,17])) (n 378 (l [37,41,2467,79,16903,29,109,503]) (n 379 (l [677,17,1087,11093,89,23,37]) (l [83,29,19,17,23,2003,10459,5059,167,3919])))))
private def d19 : DTree := n 390 (n 385 (n 382 (n 381 (l [19,47,17891,113,61]) (l [3271,37,677])) (n 383 (l [23,1993,107,19,317,29,28229,67]) (n 384 (l [61,53,827,823,17,31,1171]) (l [269,94219,52057,29,17,289897])))) (n 387 (n 386 (l [37,88747,233]) (l [31,241,233,5821,751,37,19])) (n 388 (l [71,863,193,163,47,533711,292661]) (n 389 (l [23,577,139,137,293,659,131,653]) (l [23,523]))))) (n 395 (n 392 (n 391 (l [17,89,421,107,53,23,1627,347,145063]) (l [151,37,1381,53549,23,3697])) (n 393 (l [463,131,31,41,23,229]) (n 394 (l [67,1567,1823,139,47,557,97,401]) (l [23,2113,79,173])))) (n 397 (n 396 (l [211,811,852191]) (l [17,71,89,397,107])) (n 398 (l [23,149,751,53,19,1235327]) (n 399 (l [443,139,37,67,263,17]) (l [19,31,569,71,43,23,1997,5119,89])))))
private def d20 : DTree := n 410 (n 405 (n 402 (n 401 (l [131,997,31]) (l [29,53,149,37,1657])) (n 403 (l [47,26261,167,66499]) (n 404 (l [19,257,29,9437,127]) (l [3847,311,193,401,20219,31])))) (n 407 (n 406 (l [17,1201,101,19,577,7351,23]) (l [23,337,37])) (n 408 (l [47,37,349,97,71,33773,317]) (n 409 (l [2879,19,317,211]) (l [17,661,47,1151]))))) (n 415 (n 412 (n 411 (l [17,19,1699,857,16787,251,140449,113]) (l [5881,149,23,397,67,53,48751])) (n 413 (l [157,31,6491,1559,71,23,59,11003,17]) (n 414 (l [17,281,53,43,1373,787,379]) (l [37,1103,277,17,479,211943])))) (n 417 (n 416 (l [157,31,37,17]) (l [179,139,419,257,47,229,577])) (n 418 (l [1289,19,37,2131]) (n 419 (l [17,8297,569]) (l [17,29,22469,23,32803,13451,227,2687,31,41])))))
private def d21 : DTree := n 430 (n 425 (n 422 (n 421 (l [67,163,29,167,23,283,43,127669,271]) (l [257,17,76541])) (n 423 (l [43,37,269,47,107]) (n 424 (l [97,439,29,2833,15551]) (l [17,541,29])))) (n 427 (n 426 (l [41,109,23,953,151,73]) (l [1033,21227,29])) (n 428 (l [67,167]) (n 429 (l [47,71,43,41,17]) (l [17,41,29,191,43,383,223]))))) (n 435 (n 432 (n 431 (l [19,17,2027,59,31,91493,23,5519,101]) (l [19,71,43,419,17])) (n 433 (l [1163,4241,29]) (n 434 (l [173,19,31,133187,1457891]) (l [23,71,83,31,41,19,33359])))) (n 437 (n 436 (l [41,127,3259,191]) (l [41,42227,17,79])) (n 438 (l [19,113,541,2999,6581,17]) (n 439 (l [2063,17,1229,1873]) (l [17,19,311,31,45491,409,211,37,23])))))
private def d22 : DTree := n 450 (n 445 (n 442 (n 441 (l [73,39983,67,853]) (l [17,499,271,73])) (n 443 (l [269,3037,31,29,17,97,23,107]) (n 444 (l [59,277,37,19]) (l [23,163,5807,37,91823])))) (n 447 (n 446 (l [97,1117,10499,37,29,33629,211,17]) (l [47,163,431,246121,67,41,359,3833])) (n 448 (l [71,53,137,43,67,433,83]) (n 449 (l [151,47,41,31,116167,4217]) (l [31,691,23,139,70249,62603,47,21503]))))) (n 455 (n 452 (n 451 (l [107,3221,79,67,764629,752299]) (l [29,17,19])) (n 453 (l [73,1511,2683,367,401,23,587]) (n 454 (l [61,5003,317,10321,19]) (l [50047,44497,19,277,103])))) (n 457 (n 456 (l [23,67,967,73,337,233,16603,193,17,4817,18583]) (l [29,887,17,541,19,26627])) (n 458 (l [101,683,24109,631,211,83]) (n 459 (l [103,29,25463,821]) (l [23,461,11813,17,47,43,31,19,857])))))
private def d23 : DTree := n 470 (n 465 (n 462 (n 461 (l [17]) (l [4643,89,17,97])) (n 463 (l [53,3067,41,55823,23,599,2351]) (n 464 (l [31,2539,6343,3089]) (l [23,2081,131,41,2287])))) (n 467 (n 466 (l [139,137,23,6529,19,443,8039,17]) (l [569,41,751,330887])) (n 468 (l [19,1447,1319,457,83,113]) (n 469 (l [17,4639,137,6361,3259,311,827,51151]) (l [7681,61,907,523]))))) (n 475 (n 472 (n 471 (l [59,17,61,107,47,23]) (l [29,19,53,787,23,347,283,8443,67,8539,2837])) (n 473 (l [37,307,100151,69383,9419,2003]) (n 474 (l [257,201401,31,559201]) (l [17,31,23,2715617])))) (n 477 (n 476 (l [29,17,3037,107,109,809,59]) (l [547,31,1361,41])) (n 478 (l [17,229,2659,31,829,1061,19,29]) (n 479 (l [307,1459,83,863,73,25013,41,36943]) (l [61,5639,53,62983,101,79])))))
private def d24 : DTree := n 490 (n 485 (n 482 (n 481 (l [229,1009,367,5171]) (l [23,8069,239])) (n 483 (l [2953,23,146647,19,83]) (n 484 (l [17,29,113,47,53]) (l [19,337,9209,67])))) (n 487 (n 486 (l [19,193,101,23]) (l [19,101,17,23,10301,103])) (n 488 (l [67,29]) (n 489 (l [19,53,8543,463,32491]) (l [43,103,19]))))) (n 495 (n 492 (n 491 (l [31,761,23,167]) (l [5323,101,41])) (n 493 (l [29,83,3449,101,171427,19,49171,23]) (n 494 (l [59,449,293,61,67,149,1949,43,805061]) (l [17,443,107,43,95189,29,503])))) (n 497 (n 496 (l [109,23,96557]) (l [5693,1109,304961,101])) (n 498 (l [29,229,467,19,50459,66733]) (n 499 (l [47,113,19,1877,277,17,1097]) (l [3061,103,211,173,1283,17,859,23])))))
private def d25 : DTree := n 504 (n 502 (n 501 (l [29,19,43,89]) (l [5303,199,43,17,29,7741,547])) (n 503 (l [907,127,53,139,31]) (l [53,2861,19,23,31,17]))) (n 506 (n 505 (l [233,71,101,41,1663]) (l [2113,17,773])) (n 507 (l [349,2027,193,37,8933,347,213449,1279]) (n 508 (l [4027,67,47,53,233]) (l []))))
private def w (q : ℕ) : ℕ :=
  if q%3=0 then 3 else if q%5=0 then 5 else if q%7=0 then 7 else if q%11=0 then 11 else if q%13=0 then 13 else
  let r := q%509
  tryFactors q (if r < 260 then (if r < 120 then (if r < 60 then (if r < 20 then d0.get r else (if r < 40 then d1.get r else d2.get r)) else (if r < 80 then d3.get r else (if r < 100 then d4.get r else d5.get r))) else (if r < 180 then (if r < 140 then d6.get r else (if r < 160 then d7.get r else d8.get r)) else (if r < 220 then (if r < 200 then d9.get r else d10.get r) else (if r < 240 then d11.get r else d12.get r)))) else (if r < 380 then (if r < 320 then (if r < 280 then d13.get r else (if r < 300 then d14.get r else d15.get r)) else (if r < 340 then d16.get r else (if r < 360 then d17.get r else d18.get r))) else (if r < 440 then (if r < 400 then d19.get r else (if r < 420 then d20.get r else d21.get r)) else (if r < 480 then (if r < 460 then d22.get r else d23.get r) else (if r < 500 then d24.get r else d25.get r)))))
private def f (ps : List ℕ) := follow (initial false) ps
private theorem r0 (s : State) (h : smartWalk false w (fun _ => none) (fun _ => false) 26 s=true := by decide +kernel) : impossible false s := replay0 false w _ s h
private theorem r1 (p : State → Option Offer) (s : State) (h : smartWalk false w p (fun _ => false) 26 s=true := by decide +kernel) : impossible false s := replay0 false w p s h
private theorem rn (fs : List State) (pf : proofsFor false fs) (s : State) (h : smartWalk false w (fun _ => none) (fun t => fs.contains t) 26 s=true := by decide +kernel) : impossible false s := replay false w fs pf _ s h
private theorem rp (fs : List State) (pf : proofsFor false fs) (p : State → Option Offer) (s : State) (h : smartWalk false w p (fun t => fs.contains t) 26 s=true := by decide +kernel) : impossible false s := replay false w fs pf p s h

private def s230:=f [383]
private def s231:=f [617]
private def s70:=follow s230 [823]
private def s75:=follow s230 [991]
private def s229:=follow s230 [1531]
private def s4:=follow s230 [743,8191]
private def s228:=follow s229 [3967]
private def s6:=follow s70 [3967,7933]
private def s65:=follow s70 [4937,8191]
private def s69:=follow s70 [8191,9343]
private def s137:=follow s229 [3061,3967]
private def s226:=follow s229 [3061,6121]
private def s1:=follow s4 [9343,98047]
private def s2:=follow s4 [9343,131071]
private def s3:=follow s4 [11887,23773]
private def s5:=follow s6 [131071]
private def s7:=follow s70 [3967,8191,98047]
private def s9:=follow s70 [3967,8191,120157]
private def s15:=follow s70 [3967,8191,126943]
private def s58:=follow s70 [3967,8191,131071]
private def s62:=follow s70 [3967,8191,149503]
private def s63:=follow s70 [3967,8191,262111]
private def s64:=follow s70 [3967,9343,98047]
private def s67:=follow s70 [6143,8191,16381]
private def s68:=follow s70 [6143,8191,24571]
private def s71:=follow s75 [4943,7927,8191]
private def s74:=follow s75 [6143,7927,8191]
private def s76:=follow s230 [1487,1531,8191,13183]
private def s114:=follow s137 [6121]
private def s148:=follow s229 [3061,4943,6121]
private def s225:=follow s226 [8191]
private def s14:=follow s15 [524287]
private def s18:=follow s58 [262111]
private def s57:=follow s58 [524287]
private def s61:=follow s62 [524287]
private def s66:=follow s67 [47491]
private def s77:=follow s137 [4943,8191]
private def s78:=follow s114 [6143]
private def s115:=follow s137 [6143,7933]
private def s210:=follow s226 [6143,8191]
private def s223:=follow s225 [9343]
private def s224:=follow s225 [12241]
private def s8:=follow s9 [524287,1048447]
private def s10:=follow s14 [786431]
private def s13:=follow s14 [1048447]
private def s19:=follow s57 [720947]
private def s26:=follow s57 [786431]
private def s56:=follow s57 [1048573]
private def s60:=follow s61 [1048447]
private def s72:=follow s74 [9343,16381]
private def s80:=follow s114 [8191,12241]
private def s82:=follow s114 [8191,13183]
private def s101:=follow s114 [8191,16381]
private def s109:=follow s114 [9343,12241]
private def s110:=follow s114 [9343,13183]
private def s113:=follow s114 [12241,13183]
private def s116:=follow s137 [6143,8191,13183]
private def s120:=follow s137 [6143,8191,16381]
private def s132:=follow s137 [7933,8191,9343]
private def s134:=follow s137 [7933,8191,13183]
private def s135:=follow s137 [7933,8191,16381]
private def s136:=follow s137 [8191,9343,13183]
private def s141:=follow s148 [8191,9343]
private def s147:=follow s148 [8191,12241]
private def s209:=follow s210 [12241]
private def s212:=follow s226 [6143,9343,12241]
private def s227:=follow s228 [6143,7933,8191,9343]
private def s0:=follow s1 [131071,190207,524287]
private def s11:=follow s13 [1568767]
private def s16:=follow s18 [1685503,519962623]
private def s17:=follow s18 [2031103,16248823]
private def s36:=follow s57 [1048447,1048573]
private def s43:=follow s57 [1048447,1568767]
private def s48:=follow s57 [1048447,1685503]
private def s50:=follow s57 [1048447,2031103]
private def s59:=follow s60 [1048573]
private def s79:=follow s114 [7933,13183,524287]
private def s98:=follow s101 [126943]
private def s102:=follow s114 [8191,23801,95203]
private def s104:=follow s109 [126943]
private def s130:=follow s132 [131071]
private def s133:=follow s137 [7933,8191,9887,131071]
private def s140:=follow s141 [79087]
private def s143:=follow s147 [24481]
private def s149:=follow s210 [9343,16381]
private def s155:=follow s210 [9343,24571]
private def s182:=follow s209 [13183]
private def s197:=follow s209 [16381]
private def s211:=follow s212 [13183]
private def s222:=follow s223 [12241,16381]
private def s12:=follow s13 [1685503,2096893]
private def s20:=follow s26 [1048447,4194271]
private def s23:=follow s26 [1048573,4194271]
private def s24:=follow s26 [1568767,2031103]
private def s29:=follow s36 [1685503]
private def s34:=follow s36 [2096893]
private def s35:=follow s36 [4194271]
private def s39:=follow s43 [1685503]
private def s41:=follow s43 [2031103]
private def s46:=follow s48 [2031103]
private def s53:=follow s56 [1568767,2031103]
private def s73:=follow s74 [13183,16381,24571,524287]
private def s81:=follow s82 [262111,524287]
private def s86:=follow s101 [90227,131071]
private def s97:=follow s98 [131071]
private def s100:=follow s101 [131071,149503]
private def s105:=follow s109 [131071,146891]
private def s107:=follow s109 [131071,210943]
private def s111:=follow s114 [9887,12241,126943,131071]
private def s112:=follow s113 [28031,131071]
private def s119:=follow s120 [126943,131071]
private def s122:=follow s130 [262111]
private def s129:=follow s130 [524287]
private def s131:=follow s132 [210943,262111]
private def s139:=follow s140 [131071]
private def s145:=follow s147 [63487,79087]
private def s146:=follow s147 [79087,97927]
private def s150:=follow s155 [63487]
private def s177:=follow s182 [131071]
private def s179:=follow s182 [149503]
private def s181:=follow s182 [253951]
private def s187:=follow s197 [63487]
private def s192:=follow s197 [97927]
private def s206:=follow s209 [24481,24571]
private def s208:=follow s209 [24571,63487]
private def s219:=follow s223 [12241,13183,16381]
private def s221:=follow s223 [12241,13183,24481]
private def s25:=follow s26 [1685503,2031103,16248823]
private def s32:=follow s36 [2031103,16248823]
private def s33:=follow s36 [2031103,25100287]
private def s42:=follow s43 [2096893,4194271]
private def s45:=follow s46 [4194271]
private def s47:=follow s48 [2096893,4194271]
private def s49:=follow s50 [2096893,4194271]
private def s52:=follow s56 [1568767,1685503,4194271]
private def s55:=follow s56 [1685503,2031103,4194271]
private def s84:=follow s101 [79103,131071,524287]
private def s85:=follow s101 [79103,131071,783487]
private def s88:=follow s97 [149503]
private def s96:=follow s97 [240607]
private def s103:=follow s104 [131071,786431]
private def s106:=follow s107 [524287]
private def s108:=follow s109 [131071,391711,524287]
private def s123:=follow s129 [587711]
private def s128:=follow s129 [1015423]
private def s138:=follow s139 [253951]
private def s153:=follow s155 [131071,210943]
private def s154:=follow s155 [131071,253951]
private def s167:=follow s177 [262111]
private def s175:=follow s177 [391711]
private def s176:=follow s177 [524287]
private def s178:=follow s179 [253951]
private def s196:=follow s197 [131071,149503]
private def s204:=follow s206 [253951]
private def s205:=follow s206 [262111]
private def s218:=follow s219 [253951]
private def s21:=follow s23 [33554167,200777791]
private def s22:=follow s23 [33554167,229637851]
private def s27:=follow s29 [519962623,612366631]
private def s28:=follow s29 [519962623,984333751]
private def s30:=follow s32 [25100287]
private def s38:=follow s39 [4194271,33554167]
private def s44:=follow s45 [16248823]
private def s54:=follow s55 [10113017]
private def s94:=follow s97 [210943,524287]
private def s99:=follow s100 [210943,524287]
private def s142:=follow s143 [131071,524287,1048447]
private def s144:=follow s145 [131071,149503]
private def s157:=follow s177 [253951,391711]
private def s180:=follow s181 [262111,391711]
private def s186:=follow s187 [131071,391711]
private def s188:=follow s192 [131071,149503]
private def s191:=follow s192 [131071,240607]
private def s198:=follow s206 [131071,786271]
private def s203:=follow s204 [524287]
private def s207:=follow s208 [97927,131071]
private def s216:=follow s219 [131071,524287]
private def s220:=follow s221 [63487,131071]
private def s37:=follow s39 [4194271,16777183,50200543]
private def s40:=follow s41 [4194271,16248823,16777183]
private def s83:=follow s84 [12535807,16777183]
private def s87:=follow s88 [12535807,16248703]
private def s93:=follow s94 [12535807]
private def s95:=follow s96 [524287,3145721]
private def s118:=follow s119 [240607,524287,1048573]
private def s121:=follow s122 [524287,4194271,16777183]
private def s125:=follow s129 [786431,1015423,1048447]
private def s126:=follow s129 [896927,1015423,1048447]
private def s151:=follow s153 [253951,262111]
private def s152:=follow s153 [262111,379501]
private def s164:=follow s177 [253951,524287,1048447]
private def s165:=follow s177 [253951,524287,1048573]
private def s166:=follow s177 [253951,524287,1566847]
private def s168:=follow s175 [524287,761731]
private def s173:=follow s175 [524287,783421]
private def s195:=follow s196 [210943,253951]
private def s199:=follow s206 [131071,1048447,2096893]
private def s201:=follow s204 [507901,524287]
private def s215:=follow s216 [4194271]
private def s217:=follow s218 [391711,524287]
private def s31:=follow s32 [38273023,67108351,536866807]
private def s51:=follow s52 [33554167,38273023,50200543]
private def s92:=follow s93 [16777183]
private def s117:=follow s119 [210943,524287,1572607,16248703]
private def s127:=follow s128 [1048447,1048573,2096893]
private def s158:=follow s177 [253951,507901,1048447,1572607]
private def s159:=follow s164 [1572607]
private def s183:=follow s187 [131071,240607,524287,4194271]
private def s200:=follow s206 [210943,524287,786271,1048447]
private def s213:=follow s215 [16777183]
private def s124:=follow s125 [1048573,306151423]
private def s156:=follow s157 [1572607,4194271,8126431]
private def s163:=follow s164 [2096893,8126431]
private def s214:=follow s215 [33548287,33554167]
private def s89:=follow s93 [16248703,16777183,67108351]
private def s91:=follow s92 [30797677,33548287]
private def s160:=follow s163 [16252861]
private def s162:=follow s163 [16777183]
private def s169:=follow s173 [1048447,1572607,6267367]
private def s170:=follow s173 [1048447,2096893,4194271]
private def s171:=follow s173 [1048447,2096893,6267367]
private def s172:=follow s173 [1048573,1572607,6267367]
private def s174:=follow s175 [524287,1048447,1048573,1572607,2096893]
private def s185:=follow s186 [524287,783421,1572607,6267367]
private def s190:=follow s191 [253951,524287,1048573,1572607]
private def s194:=follow s195 [391711,524287,783421]
private def s90:=follow s93 [16248703,30797677,33548287,67108351]
private def s184:=follow s185 [33548287]
private def s189:=follow s192 [131071,210943,253951,524287,1048573,4194271,8126431]
private def s202:=follow s203 [962431,1048447,1048573,1924861,8126431]
private def s161:=follow s162 [30795487,61590973]
private def s193:=follow s194 [1572607,4194271]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group0 : proofsFor false [s114,s206,s155,s56,s75,s228,s208,s9,s63,s69,s68,s64,s133] := by
  have c8:=r1 (p16 [(15953,12581357,4,0,2,16,[(383,27),(3967,14),(120157,14),(524287,41)]),(9532,0,12,0,2,37,[(383,101),(120157,74),(524287,151)])]) s8
  have c9:=rn [s8] ⟨c8,.intro⟩ s9
  have c51:=r0 s51
  have c52:=rn [s51] ⟨c51,.intro⟩ s52
  have c53:=r0 s53
  have c54:=r1 (p4 [(2531,1073733343,4,2147483646,2,0,[(1048573,21),(10113017,18),(200777791,28)]),(1781,612366631,4,2147483646,2,0,[(73,8),(1048573,17),(16248823,8),(33554167,34),(200777791,23)])]) s54
  have c55:=rp [s54] ⟨c54,.intro⟩ (p4 [(734,0,12,0,2,32,[(73,134),(1048573,5),(1685503,32),(4194271,153),(25100287,103)])]) s55
  have c56:=rp [s52,s53,s55] ⟨c52,c53,c55,.intro⟩ (p4 [(1523,3587657,4,0,2,20,[(73,14),(383,16),(823,19),(3967,13),(8191,5),(131071,50),(1048573,14)]),(1425,10113017,2,0,4,26,[(73,32),(3967,21),(8191,14),(131071,15),(1568767,20)]),(2697,10113017,2,0,256,810,[(73,1448),(383,1753),(8191,810),(131071,656),(2031103,2708)]),(2804,0,4,0,2,0,[(73,47),(131071,27),(1568767,36),(6291437,5)]),(3394,7157503,12,0,2,0,[(73,74),(383,113),(8191,6),(131071,43),(2031103,174),(6291437,8)]),(1432,0,4,0,2,0,[(73,34),(131071,20),(1568767,26),(10113017,33)]),(332,0,12,0,2,0,[(73,62),(383,94),(8191,5),(131071,36),(2031103,146),(10113017,59)])]) s56
  have c63:=r1 (p4 [(2042,524287,2,0,2,20,[(383,10),(823,10),(3967,8)]),(323,786431,12,0,2,25,[(73,12),(383,88),(823,82),(3967,68),(524287,131)]),(66,1048573,12,0,16,283,[(73,128),(383,999),(823,930),(3967,772),(524287,245)])]) s63
  have c64:=r0 s64
  have c68:=r1 (p4 [(622,0,2,524286,2,0,[(31,11),(73,19),(8191,11)]),(3627,0,4,524286,16,0,[(31,213),(73,361),(8191,206),(24571,69)]),(1467,0,12,524286,4,0,[(823,37),(8191,233),(24571,78),(47491,161),(131071,15)]),(3171,0,2,524286,2,0,[(31,15),(8191,15),(24571,5)]),(1787,0,12,524286,2,0,[(823,26),(8191,162),(24571,54),(131071,11)])]) s68
  have c69:=r1 (p4 [(4065,39503,12,131070,16,267,[(31,1008),(383,653),(823,68),(9343,36),(16381,57)])]) s69
  have c71:=r1 (p4 [(1412,524287,4,0,2,0,[(8191,63),(79087,26),(131071,16)])]) s71
  have c72:=r1 (p4 [(2565,25161727,4,0,4,0,[(6143,28),(9343,9),(16381,82),(4194271,82),(25100287,55)])]) s72
  have c73:=r0 s73
  have c74:=rp [s72,s73] ⟨c72,c73,.intro⟩ (p4 [(2251,210943,4,524286,2,0,[(8191,43),(24571,15)]),(1499,210943,2,524286,2,0,[(8191,22),(24571,8)]),(2935,0,12,524286,2,0,[(383,27),(8191,159),(24571,53),(131071,10)]),(1812,0,4,0,2,0,[(8191,35),(24571,47),(131071,9),(524287,35)])]) s74
  have c75:=rn [s71,s74] ⟨c71,c74,.intro⟩ s75
  have c78:=r0 s78
  have c79:=r0 s79
  have c80:=r0 s80
  have c81:=r0 s81
  have c82:=rp [s81] ⟨c81,.intro⟩ (p16 [(9581,1048573,2,0,2,7,[(3967,16),(6121,7),(524287,5),(1048447,15)])]) s82
  have c83:=r0 s83
  have c84:=rp [s83] ⟨c83,.intro⟩ (p4 [(2828,20250367,4,0,2,0,[(73,39),(16381,44),(79103,19),(131071,22)]),(1709,33548287,4,0,2,0,[(73,55),(3967,5),(16381,7),(79103,26),(131071,32)]),(510,0,12,0,2,0,[(79103,105),(131071,127),(37067647,115)])]) s84
  have c85:=r0 s85
  have c86:=r0 s86
  have c87:=r0 s87
  have c88:=rn [s87] ⟨c87,.intro⟩ s88
  have c89:=r0 s89
  have c90:=r0 s90
  have c91:=r1 (p4 [(2233,0,4,0,2,32,[(126943,40),(12535807,26),(30797677,24),(33548287,13)])]) s91
  have c92:=rn [s91] ⟨c91,.intro⟩ s92
  have c93:=rn [s89,s90,s92] ⟨c89,c90,c92,.intro⟩ s93
  have c94:=rp [s93] ⟨c93,.intro⟩ (p4 [(3344,16777183,12,0,2,52,[(73,126),(6121,29),(16381,130),(126943,39),(131071,65),(210943,16)]),(1685,0,4,2147483646,2,0,[(16248703,17),(30797677,36),(75214847,29)])]) s94
  have c95:=r0 s95
  have c96:=rp [s95] ⟨c95,.intro⟩ (p4 [(3574,4194271,12,0,2,13,[(6121,86),(16381,32),(126943,67),(131071,16),(240607,140),(524287,64)]),(2657,7699423,12,0,2,18,[(6121,122),(16381,46),(126943,94),(524287,91),(4194271,46)]),(1328,16777183,2,0,2,0,[(16381,16),(131071,8),(2350463,14),(7699423,9)]),(2049,16777183,12,0,2,0,[(16381,122),(131071,61),(2350463,109),(7699423,67)]),(872,0,12,0,2,0,[(16381,121),(126943,16),(131071,61),(2350463,108),(7699423,66)]),(2044,16248703,4,0,2,9,[(16381,25),(126943,9),(524287,49),(4194271,25),(7699423,14)]),(3314,0,12,0,2,5,[(16381,88),(524287,175),(4194271,88),(7699423,48),(12535807,5)])]) s96
  have c97:=rp [s88,s94,s96] ⟨c88,c94,c96,.intro⟩ (p4 [(1286,0,2,0,2,0,[(73,7),(6121,19),(16381,7),(126943,15),(4194271,7)])]) s97
  have c98:=rp [s97] ⟨c97,.intro⟩ (p4 [(2816,0,2,0,2,15,[(73,6),(103,6),(6121,15),(524287,11)])]) s98
  have c99:=r1 (p4 [(1210,4194271,4,0,2,0,[(16381,18),(131071,9),(524287,35),(2031103,37),(2350463,16)]),(2864,0,4,0,2,0,[(6121,38),(16381,15),(524287,29),(2031103,30),(4194271,15)])]) s99
  have c100:=rn [s99] ⟨c99,.intro⟩ s100
  have c101:=rp [s84,s85,s86,s98,s100] ⟨c84,c85,c86,c98,c100,.intro⟩ (p32 [(4204,0,4,524286,256,3289,[(3967,915),(6121,2372),(16381,1438),(210943,735)]),(13033,0,2,0,4,32,[(73,13),(103,13),(3967,13),(6121,32),(524287,24)]),(7067,783487,4,0,2,51,[(3967,20),(6121,8),(131071,10),(210943,13),(524287,38)]),(5536,0,12,0,2,122,[(3967,48),(6121,123),(210943,28),(524287,92)]),(22426,0,2,0,2,0,[(73,8),(103,8),(3967,7),(6121,18),(524287,14)]),(18,5062591,4,0,2,0,[(6121,32),(16381,12),(79103,20),(524287,24),(2031103,25)])]) s101
  have c102:=r1 (p4 [(716,240607,4,524286,256,0,[(73,732),(103,732),(6121,1798),(8191,5372),(95203,1849)]),(947,210943,2,524286,16,0,[(6121,48),(8191,142),(95203,49)]),(4012,262111,4,524286,2,0,[(6121,20),(8191,15),(95203,21)]),(3488,262111,2,524286,4,0,[(6121,18),(8191,14),(95203,19)]),(2037,524221,4,524286,16,0,[(6121,178),(95203,183),(131071,34)]),(175,0,12,0,2,0,[(6121,111),(8191,83),(95203,115),(131071,21),(524287,83)])]) s102
  have c103:=r1 (p4 [(2741,0,2,0,2,0,[(12241,10),(126943,12),(131071,6),(1296038287,19)])]) s103
  have c104:=rn [s103] ⟨c103,.intro⟩ s104
  have c105:=r0 s105
  have c106:=r1 (p4 [(2028,519962623,2,2147483646,2,0,[(12241,11),(1048573,9),(33554167,17)]),(3449,0,4,2147483646,2,0,[(12241,34),(1048573,25),(519962623,13)])]) s106
  have c107:=rn [s106] ⟨c106,.intro⟩ s107
  have c108:=r1 (p4 [(1929,1048573,2,0,2,8,[(3967,21),(9343,6),(131071,11),(524287,6),(783421,7)]),(2205,2031103,2,0,2,9,[(9343,8),(131071,14),(783421,10),(1048573,5)]),(1050,0,4,0,2,22,[(103,10),(9343,20),(131071,35),(783421,24),(1048573,12),(2031103,9)])]) s108
  have c109:=rp [s104,s105,s107,s108] ⟨c104,c105,c107,c108,.intro⟩ (p4 [(3766,0,2,0,4,33,[(3967,13),(9343,14),(12241,17),(210943,10),(524287,25)])]) s109
  have c110:=r0 s110
  have c111:=r1 (p4 [(1710,0,2,2147483646,2,0,[(1048573,8),(16248703,9),(200555743,11)])]) s111
  have c112:=r0 s112
  have c113:=rp [s112] ⟨c112,.intro⟩ (p4 [(4058,0,4,0,2,0,[(3967,15),(28031,16),(391711,37),(524287,28)])]) s113
  have c114:=rp [s78,s79,s80,s82,s101,s102,s109,s110,s111,s113] ⟨c78,c79,c80,c82,c101,c102,c109,c110,c111,c113,.intro⟩ (p16 [(10284,79103,4,131070,2,0,[(73,21),(103,15),(3967,25),(8191,12)]),(444,79103,2,131070,4,0,[(73,19),(103,13),(3967,22)]),(7100,149503,4,524286,2,0,[(73,16),(103,36),(6121,10),(8191,29)]),(4993,0,4,524286,2,0,[(6121,15),(8191,44)])]) s114
  have c133:=r1 (p4 [(3639,0,2,0,2,0,[(73,7),(7933,15),(8191,14),(524287,14)])]) s133
  have c150:=r1 (p4 [(1784,524287,4,0,2,0,[(6121,36),(8191,27),(24571,36)]),(3834,783487,12,0,2,0,[(103,11),(6121,10),(8191,113),(9343,8),(24571,151),(524287,113)])]) s150
  have c151:=r1 (p4 [(3723,4194271,2,0,2,0,[(6121,13),(253951,20),(524287,10)]),(1145,0,4,0,2,0,[(6121,33),(253951,50),(524287,25),(4194271,13)]),(520,77004334591,2,0,4,0,[(6121,26),(24571,37),(262111,17),(507901,40)])]) s151
  have c152:=r1 (p4 [(2076,524287,12,0,2,0,[(24571,159),(131071,30),(379501,165)])]) s152
  have c153:=rp [s151,s152] ⟨c151,c152,.intro⟩ (p16 [(3722,524287,2,0,2,0,[(6121,15),(8191,11),(24571,15)]),(5541,524287,12,0,2,0,[(6121,128),(8191,96),(24571,127),(131071,24),(253951,13)]),(1854,524287,4,0,2,0,[(8191,25),(24571,33),(131071,7),(379501,34)]),(9589,0,12,0,2,0,[(31,29),(6121,115),(8191,86),(24571,115),(131071,22),(524287,86)]),(12320,759001,4,0,4,0,[(8191,69),(24571,91),(131071,18),(524287,69)]),(1698,786271,12,0,2,0,[(6121,16),(8191,192),(131071,48),(524287,192)]),(5034,786271,4,0,2,0,[(8191,56),(131071,14),(253951,8),(524287,56)]),(11423,786271,4,0,2,0,[(8191,41),(131071,11),(524287,41),(759001,29)]),(2574,1048573,2,0,2,0,[(131071,8),(759001,22),(1048447,16)]),(11437,0,4,0,2,0,[(131071,20),(759001,54),(1048447,39)])]) s153
  have c154:=r1 (p4 [(3420,524287,2,0,2,0,[(6121,17),(8191,13),(24571,17)]),(1653,0,4,0,2,0,[(6121,36),(8191,27),(24571,36),(131071,7),(524287,27)]),(100,783487,4,0,2,0,[(8191,33),(24571,43),(131071,9),(524287,33)]),(494,0,4,0,2,0,[(8191,37),(24571,50),(131071,10),(524287,37)])]) s154
  have c155:=rp [s150,s153,s154] ⟨c150,c153,c154,.intro⟩ (p4 [(1341,408703,4,524286,2,0,[(31,6),(6121,22),(8191,16),(24571,22)]),(3050,262111,2,524286,16,0,[(31,51),(6121,83),(8191,49),(24571,65)]),(2396,262111,4,524286,2,0,[(6121,16),(8191,12),(24571,16),(253951,24)]),(2546,408703,2,524286,2,0,[(6121,8),(24571,8),(262111,12)]),(3509,507901,4,524286,2,0,[(6121,21),(8191,15),(24571,20)]),(315,507901,12,524286,4,0,[(6121,114),(24571,114),(253951,11),(262111,171)]),(3687,0,4,524286,2,0,[(24571,16),(262111,24),(379501,16)]),(2634,0,4,524286,2,0,[(6121,16),(24571,16),(262111,23)]),(3434,0,2,0,2,0,[(31,5),(6121,18),(24571,18),(524287,14)]),(3167,524221,12,524286,2,0,[(24571,63),(379501,65)]),(871,0,2,0,2,0,[(8191,11),(24571,15),(379501,15),(524287,11)]),(2011,0,2,0,2,0,[(6121,15),(8191,11),(24571,15),(524287,11)]),(163,0,12,524286,2,0,[(31,18),(6121,68),(24571,68)]),(1631,524221,4,524286,2,0,[(6121,22),(24571,22)]),(3420,0,4,0,2,0,[(24571,41),(131071,8),(379501,43),(524287,31)]),(3933,0,4,0,2,0,[(31,11),(6121,43),(24571,42),(131071,8),(524287,32)]),(377,0,2,0,16,0,[(6121,119),(8191,89),(24571,119),(524287,89)]),(4031,0,4,0,2,0,[(24571,33),(379501,34),(524287,25)]),(3766,0,4,0,16,0,[(103,34),(9343,34),(131071,123),(524287,490),(759001,339)])]) s155
  have c198:=r1 (p4 [(3188,14296903,2,0,2,0,[(31,5),(73,12),(103,14),(24481,9),(786271,5),(4194271,14)]),(944,0,4,0,2,0,[(31,13),(73,32),(103,23),(786271,12),(4194271,36)])]) s198
  have c199:=r0 s199
  have c200:=r0 s200
  have c201:=r0 s201
  have c202:=r0 s202
  have c203:=rp [s202] ⟨c202,.intro⟩ (p4 [(1132,0,2,0,2,0,[(73,6),(24481,13),(253951,20),(524287,10)]),(3453,0,12,0,2,0,[(24481,98),(253951,151),(524287,74),(1924861,20)])]) s203
  have c204:=rn [s201,s203] ⟨c201,c203,.intro⟩ s204
  have c205:=r0 s205
  have c206:=rp [s198,s199,s200,s204,s205] ⟨c198,c199,c200,c204,c205,.intro⟩ (p16 [(4263,524287,2,0,2,0,[(73,8),(103,8),(8191,13),(24571,18)]),(11841,786271,4,0,2,0,[(31,7),(73,20),(103,20),(8191,37),(524287,37)]),(11516,0,2,0,2,0,[(73,7),(24481,14),(24571,6),(253951,21)]),(1450,4194271,4,0,2,0,[(31,31),(73,15),(103,20),(24481,27),(24571,10),(131071,21)]),(11656,962431,4,0,2,0,[(31,9),(73,9),(103,9),(8191,44),(524287,44)]),(10173,0,12,0,16,0,[(8191,1118),(24481,94),(524287,1118),(962431,609)])]) s206
  have c207:=r1 (p4 [(203,262111,4,524286,2,0,[(73,9),(103,9),(8191,17),(24571,22),(131071,5)]),(2140,0,4,0,4,0,[(8191,76),(24571,101),(131071,19),(524287,76)]),(1330,0,2,0,4,0,[(8191,31),(24571,41),(524287,31)]),(1392,0,4,0,2,0,[(73,19),(103,19),(24571,45),(131071,9),(524287,34)]),(3150,0,4,0,2,0,[(103,46),(97927,38),(131071,28),(149503,16)])]) s207
  have c208:=rp [s207] ⟨c207,.intro⟩ (p4 [(2867,210943,2,524286,4,0,[(73,16),(103,16),(8191,29),(12241,19),(24571,10)]),(1467,240607,2,524286,4,0,[(8191,41),(24571,14)]),(2227,240607,4,524286,2,0,[(73,6),(103,6),(8191,41),(12241,28),(24571,14)]),(2048,210943,4,524286,2,0,[(8191,36),(12241,24),(24571,12)]),(87,0,2,524286,2,0,[(8191,17),(12241,11),(24571,6)]),(2189,262111,4,524286,2,0,[(8191,14),(12241,37),(24571,19)]),(2116,0,12,524286,2,0,[(8191,150),(24571,50)]),(2428,0,4,524286,4,0,[(8191,85),(24571,29)]),(79,262111,2,524286,256,0,[(8191,793),(12241,2121),(24571,1057)]),(787,262111,2,524286,2,0,[(8191,6),(12241,15),(24571,8)]),(2432,391711,4,524286,2,0,[(8191,18),(12241,12),(24571,24),(131071,5)]),(146,391711,12,524286,2,0,[(12241,34),(24571,67),(131071,13),(262111,101)]),(282,391711,4,524286,2,0,[(12241,11),(24571,20),(262111,30)]),(2410,524221,12,524286,2,0,[(24571,80),(131071,15),(391711,80)]),(618,524221,4,524286,2,0,[(24571,24),(131071,5),(391711,24)]),(1390,524221,4,524286,2,0,[(24571,20),(391711,20)]),(3049,0,4,0,2,0,[(8191,28),(24571,37),(131071,7),(391711,38),(524287,28)]),(3535,0,12,524286,2,0,[(24571,79),(131071,15),(391711,80)]),(1560,0,4,524286,2,0,[(24571,22),(391711,23)])]) s208
  have c227:=r1 (p4 [(2859,0,2,524286,2,0,[(1531,20),(8191,15),(24571,5)])]) s227
  have c228:=rp [s227] ⟨c227,.intro⟩ (p4 [(2070,9343,2,0,2,7,[(103,17),(1531,7),(3967,5),(8191,14)]),(585,0,4,131070,256,2018,[(103,5332),(1531,1809),(3967,1309),(8191,4291)])]) s228
  exact ⟨c114,c206,c155,c56,c75,c228,c208,c9,c63,c69,c68,c64,c133,.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group1 : proofsFor false [s182,s36,s148,s48,s4,s120,s67,s6,s212,s19,s65,s135,s116,s76] := by
  have c0:=r0 s0
  have c1:=rp [s0] ⟨c0,.intro⟩ (p4 [(1744,524287,4,0,256,0,[(103,797),(8191,9425),(9343,642),(131071,2356),(190207,1624)]),(2260,2147483647,2,0,2,0,[(743,30),(1048447,11)]),(221,2147483647,12,0,2,0,[(743,257),(9343,26),(210943,26),(1048447,94)]),(2205,0,12,0,2,0,[(743,286),(9343,29),(210943,29),(1048447,104)])]) s1
  have c2:=r1 (p4 [(2203,262111,12,524286,2,0,[(383,60),(743,37),(8191,53),(131071,14)]),(2185,0,4,0,2,0,[(383,27),(8191,40),(131071,10),(190207,7),(524287,40)])]) s2
  have c3:=r1 (p4 [(722,524287,2,0,4,0,[(73,17),(103,17),(383,20),(8191,30),(23773,11)])]) s3
  have c4:=rp [s1,s2,s3] ⟨c1,c2,c3,.intro⟩ (p4 [(3849,98047,4,131070,2,0,[(73,21),(103,15),(743,17)]),(2285,149503,2,524286,2,0,[(73,7),(103,15),(8191,12),(11887,9)]),(2996,0,4,524286,2,0,[(383,11),(743,8),(8191,40)]),(2947,210943,4,524286,2,0,[(73,17),(103,17),(8191,32),(11887,22)]),(3732,0,4,524286,16,0,[(103,263),(8191,211),(11887,146)]),(296,0,4,524286,2,0,[(103,35),(383,5),(8191,28),(11887,20)]),(2542,210943,4,524286,2,0,[(8191,40),(11887,28)]),(88,0,4,524286,2,0,[(8191,37),(11887,26)])]) s4
  have c5:=r0 s5
  have c6:=rn [s5] ⟨c5,.intro⟩ s6
  have c19:=r1 (p4 [(3847,4194271,4,0,2,0,[(383,17),(131071,7),(524287,25),(720947,36),(2031103,26)]),(3943,16777183,4,0,2,0,[(383,34),(4194271,26),(11535151,37)]),(1080,0,4,0,2,0,[(383,32),(524287,47),(4194271,24)])]) s19
  have c27:=r0 s27
  have c28:=r1 (p4 [(2514,4159700983,2,0,2,12,[(383,7),(131071,6),(1048447,16),(1048573,9),(984333751,6)]),(3956,6442432511,12,0,2,92,[(383,69),(131071,58),(1048447,180),(1048573,16),(984333751,46)]),(510,25699532863,2,0,2,22,[(383,6),(131071,15),(1048447,8)])]) s28
  have c29:=rp [s27,s28] ⟨c27,c28,.intro⟩ (p4 [(1953,2147483647,4,0,2,33,[(73,5),(383,14),(131071,6),(1048447,18),(1048573,11),(1685503,27),(519962623,37)]),(2290,3873285893,2,0,2,6,[(73,6),(383,7),(1048447,12),(1685503,5),(519962623,24)]),(846,3873285893,2,0,16,72,[(73,34),(383,52),(131071,34),(1048447,101),(1048573,64),(1685503,41),(519962623,207)]),(3991,4159700983,2,0,2,9,[(73,7),(383,13),(131071,6),(1048447,18),(1685503,7)])]) s29
  have c30:=r0 s30
  have c31:=r0 s31
  have c32:=rn [s30,s31] ⟨c30,c31,.intro⟩ s32
  have c33:=r0 s33
  have c34:=r1 (p4 [(2700,39178091,2,0,16,96,[(73,62),(383,53),(823,74),(3967,67),(131071,159)]),(1946,1204813751,2,2147483646,2,7,[(823,6),(1048573,13),(2096893,5),(50200573,5)])]) s34
  have c35:=r1 (p4 [(1185,10113023,4,0,2,21,[(73,24),(383,36),(823,11),(3967,16),(4194271,27)]),(3665,10113023,4,0,256,3517,[(823,1388),(3967,3385),(4194271,5013),(7157503,3070)]),(718,0,4,0,2,0,[(73,29),(383,45),(4194271,34)]),(1054,33554167,2,0,2,0,[(73,24),(25100287,18)]),(634,33554167,2,0,2,0,[(73,24),(25100287,18)])]) s35
  have c36:=rn [s29,s32,s33,s34,s35] ⟨c29,c32,c33,c34,c35,.intro⟩ s36
  have c44:=r0 s44
  have c45:=rp [s44] ⟨c44,.intro⟩ (p4 [(1957,16777183,12,0,16,215,[(73,885),(383,1349),(1048447,43),(1685503,205),(4194271,1009)])]) s45
  have c46:=rp [s45] ⟨c45,.intro⟩ (p4 [(3264,10113017,4,0,16,34,[(73,144),(383,220),(131071,82),(524287,328),(1685503,34),(2031103,339)]),(2704,16248823,12,0,2,0,[(73,74),(383,113),(131071,43),(524287,169)]),(807,16248823,12,0,2,0,[(73,62),(383,94),(131071,36),(524287,141),(10113017,59)]),(1360,16777183,2,0,4,0,[(73,31),(383,47),(131071,18)]),(2852,16777183,2,0,2,0,[(73,13),(383,19),(131071,8),(10113017,12)]),(104,0,12,0,2,0,[(73,122),(383,186),(131071,70)]),(1133,0,4,0,256,0,[(73,3927),(383,5987),(131071,2240),(10113017,3715)])]) s46
  have c47:=r1 (p4 [(3726,24373247,12,0,16,306,[(73,828),(383,1263),(3967,171),(1685503,196),(4194271,945)]),(622,25100287,4,0,2,17,[(73,46),(383,5),(3967,8),(1685503,9),(4194271,53),(16777183,9)]),(3493,0,4,0,4,40,[(1685503,23),(16777183,25),(25100287,99),(37067647,68)])]) s47
  have c48:=rp [s46,s47] ⟨c46,c47,.intro⟩ (p4 [(3872,12581357,2,0,2,7,[(73,9),(383,14),(3967,7),(131071,5),(524287,20)]),(1800,0,4,0,2,0,[(73,20),(383,31),(131071,12),(524287,45),(10113017,19)]),(1421,0,2,0,4,0,[(73,19),(383,29),(131071,11),(524287,43)])]) s48
  have c65:=r1 (p4 [(2857,0,2,524286,2,0,[(31,10),(73,16),(4937,8),(8191,10)]),(2930,149503,2,524286,2,0,[(4937,11),(8191,13),(47491,9)]),(1937,0,2,524286,4,0,[(31,28),(4937,22),(8191,27)])]) s65
  have c66:=r1 (p32 [(13444,524287,4,0,4,0,[(823,63),(6143,67),(47491,69),(131071,25)]),(23748,0,2,0,2,0,[(823,9),(6143,10),(47491,10),(524287,15)]),(11786,0,2,0,2,0,[(6143,12),(16381,9),(120157,5),(524287,17),(4194271,9)])]) s66
  have c67:=rp [s66] ⟨c66,.intro⟩ (p4 [(3026,0,2,0,4,0,[(383,25),(823,23),(6143,25),(131071,10),(524287,37)])]) s67
  have c76:=r1 (p4 [(589,0,2,0,2,0,[(73,13),(16381,15),(4194271,15)])]) s76
  have c116:=r1 (p4 [(3184,16248703,2,0,2,0,[(73,13),(3061,5),(6143,19),(8191,5)]),(1925,1048573,2,0,2,0,[(3967,14),(6143,18),(1048447,13)]),(513,24285973,4,0,2,0,[(73,28),(3061,11),(3967,5),(6143,41),(8191,11),(13183,6),(4194271,31)]),(2447,0,4,0,2,0,[(73,34),(3061,12),(6143,48),(8191,12),(13183,6)]),(130,2031103,2,0,2,0,[(73,8),(3061,6),(3967,6),(6143,11),(524287,17)]),(984,0,4,0,2,0,[(73,29),(6143,42),(13183,6),(4194271,32)])]) s116
  have c117:=r0 s117
  have c118:=r1 (p4 [(81,16248703,2,0,2,0,[(6143,19),(16381,14),(131071,7),(7699423,8)]),(3956,0,4,0,2,0,[(6143,47),(16381,36),(131071,18),(7699423,20)])]) s118
  have c119:=rp [s117,s118] ⟨c117,c118,.intro⟩ (p4 [(1564,0,2,0,2,0,[(103,6),(6143,11),(16381,9),(126943,17),(4194271,9)]),(1312,0,4,0,2,0,[(73,16),(3061,5),(6143,23),(16381,17),(126943,35),(524287,34),(4194271,17)]),(999,7699423,2,0,4,0,[(16381,17),(126943,35),(524287,34),(4194271,17)]),(1578,0,4,0,2,0,[(16381,27),(524287,53),(4194271,27),(7699423,15)])]) s119
  have c120:=rp [s119] ⟨c119,.intro⟩ (p4 [(1104,0,4,0,2,0,[(103,10),(3061,10),(3967,24),(6143,31),(131071,12),(524287,46)]),(657,16248823,2,0,4,0,[(6143,42),(16381,31),(4194271,31)]),(2454,0,2,0,2,0,[(16381,8),(524287,16),(2031103,16),(4194271,8)])]) s120
  have c135:=r1 (p4 [(3699,0,2,524286,2,8,[(73,19),(103,14),(7933,8)]),(3868,0,2,524286,16,65,[(103,185),(16381,41),(63463,38)])]) s135
  have c138:=r0 s138
  have c139:=rn [s138] ⟨c138,.intro⟩ s139
  have c140:=rp [s139] ⟨c139,.intro⟩ (p4 [(387,0,12,0,16,0,[(6121,1023),(8191,765),(79087,317),(253951,99),(524287,765)]),(1957,0,4,0,2,0,[(8191,24),(79087,10),(379501,33),(524287,24)]),(3641,783487,4,0,2,0,[(8191,43),(79087,18),(524287,43)])]) s140
  have c141:=rp [s140] ⟨c140,.intro⟩ (p16 [(13654,253951,2,524286,2,0,[(31,5),(6121,7),(8191,17)]),(2803,262111,2,524286,16,0,[(31,54),(6121,93),(8191,53)]),(1490,0,4,0,2,0,[(6121,39),(8191,29),(524287,29)]),(4679,507901,4,524286,2,0,[(6121,23),(8191,17),(131071,5)]),(14447,0,12,524286,16,0,[(6121,373),(253951,576),(262111,558)])]) s141
  have c142:=r0 s142
  have c143:=rp [s142] ⟨c142,.intro⟩ (p4 [(918,4194271,2,0,2,0,[(31,10),(73,11),(4943,13),(24481,11),(131071,7),(524287,8)]),(3979,1048573,4,0,2,0,[(73,26),(4943,20),(24481,21),(253951,32),(524287,16)])]) s143
  have c144:=r1 (p4 [(1626,524287,12,0,2,0,[(8191,118),(79087,49),(131071,30),(391711,158)]),(2986,0,12,0,2,0,[(8191,120),(12241,81),(79087,50),(131071,30),(524287,120)])]) s144
  have c145:=rp [s144] ⟨c144,.intro⟩ (p4 [(3359,149503,4,524286,2,0,[(8191,38),(12241,25)]),(2221,262111,12,524286,2,0,[(8191,40),(12241,105),(79087,17)])]) s145
  have c146:=r1 (p4 [(1277,149503,4,524286,2,0,[(31,31),(8191,30)]),(2344,0,4,0,2,0,[(8191,43),(79087,18),(131071,11),(524287,43)])]) s146
  have c147:=rp [s143,s145,s146] ⟨c143,c145,c146,.intro⟩ (p4 [(3327,149503,2,524286,2,0,[(8191,18),(12241,12)]),(1481,149503,4,524286,256,0,[(31,4134),(8191,4005),(12241,2680)]),(1713,0,4,524286,2,0,[(31,28),(8191,27),(12241,18)]),(2526,149503,2,524286,2,0,[(31,15),(8191,15)]),(1007,0,2,524286,2,0,[(31,14),(8191,14),(12241,9)]),(3108,253951,4,524286,2,0,[(31,6),(8191,40),(12241,27),(79087,5)]),(3933,0,4,524286,2,0,[(31,38),(8191,37)]),(1648,0,12,524286,4,0,[(12241,223),(131071,21),(262111,167)]),(1960,262111,12,524286,2,0,[(8191,36),(12241,96),(79087,15),(131071,9),(253951,74)])]) s147
  have c148:=rn [s141,s147] ⟨c141,c147,.intro⟩ s148
  have c156:=r1 (p4 [(3765,2147483647,2,0,2,0,[(73,5),(8191,5),(13183,5),(1572607,16),(260045791,25)]),(3638,0,2,0,2,0,[(73,14),(1572607,11),(33554167,14),(260045791,17)])]) s156
  have c157:=rp [s156] ⟨c156,.intro⟩ (p4 [(352,4194271,4,0,16,0,[(73,155),(13183,35),(131071,87),(253951,715)])]) s157
  have c158:=r0 s158
  have c159:=r0 s159
  have c160:=r1 (p4 [(3117,0,2,0,2,0,[(73,7),(6143,10),(12241,10),(131071,10),(2096893,7)]),(2580,0,2,2147483646,16,0,[(73,82),(12241,125),(524287,82)])]) s160
  have c161:=r0 s161
  have c162:=rp [s161] ⟨c161,.intro⟩ (p4 [(57,0,12,2147483646,2,0,[(12241,78),(13183,11),(65011447,55),(67108351,213)]),(1117,266286891007,12,0,2,0,[(13183,16),(8126431,175),(16777183,11),(25161727,9),(67108351,85),(51342474751,114)])]) s162
  have c163:=rp [s160,s162] ⟨c160,c162,.intro⟩ (p4 [(2891,38273023,4,0,2,0,[(6143,26),(12241,26),(131071,39),(8126431,40)]),(3887,65011447,4,0,2,0,[(6143,32),(12241,32),(131071,47),(8126431,13)]),(314,65011447,4,0,2,0,[(6143,33),(12241,33),(131071,49),(8126431,13)])]) s163
  have c164:=rp [s159,s163] ⟨c159,c163,.intro⟩ (p16 [(827,4194271,2,0,4,0,[(73,12),(6143,18),(253951,55),(524287,27)]),(5089,25161727,2,0,16,0,[(73,136),(6143,52),(12241,52),(13183,33),(131071,78),(253951,160)]),(1748,8126431,4,0,2,0,[(73,18),(6143,27),(12241,7),(13183,5),(253951,21),(524287,40),(4194271,20)]),(4285,16777183,2,0,2,0,[(73,12),(6143,18),(12241,5),(4194271,14),(8126431,7)]),(1807,32505727,2,0,2,0,[(73,23),(6143,9),(12241,9),(131071,13)]),(12281,0,4,0,2,0,[(73,44),(12241,16),(13183,7),(131071,23),(253951,48)]),(15505,16777183,4,0,2,0,[(73,30),(6143,43),(12241,11),(13183,6),(4194271,32)]),(15601,0,4,0,2,0,[(73,29),(6143,42),(12241,11),(13183,6),(4194271,32),(8126431,17)]),(8577,32505727,2,0,2,0,[(6143,10),(12241,10),(131071,14),(30795487,16)]),(5559,0,4,0,2,0,[(73,54),(6143,21),(12241,21),(131071,31)]),(7939,0,12,0,2,0,[(73,115),(6143,158),(12241,40),(13183,15),(4194271,119)]),(14583,0,4,0,2,0,[(6143,23),(12241,24),(131071,35),(30795487,38)])]) s164
  have c165:=r1 (p4 [(555,8126431,2,0,2,0,[(73,9),(6143,14),(253951,11),(4194271,10)]),(2459,0,12,0,2,0,[(73,76),(6143,106),(12241,27),(13183,11),(4194271,79),(8126431,163)])]) s165
  have c166:=r1 (p4 [(1622,8126431,2,0,2,0,[(73,11),(131071,6),(253951,13),(524287,24)]),(724,0,2,0,2,0,[(73,6),(6143,8),(253951,25),(524287,12),(4194271,6)]),(2533,16252861,4,0,16,0,[(73,251),(13183,45),(131071,136),(524287,543),(8126431,141)])]) s166
  have c167:=r1 (p16 [(4908,8126401,12,0,16,0,[(31,407),(73,961),(6143,1462),(13183,297),(131071,548)]),(4474,8126401,2,0,2,0,[(31,8),(73,20),(12241,8),(13183,8),(131071,12)]),(545,4194271,4,0,2,0,[(31,38),(73,16),(13183,6),(131071,37),(524287,37)]),(7071,0,12,0,2,0,[(73,91),(6143,125),(13183,12),(758941,33),(4194271,94)]),(1134,16777183,12,0,2,0,[(73,102),(6143,141),(13183,14),(758941,37),(4194271,106)]),(7431,16777183,2,0,2,0,[(31,10),(73,15),(13183,6),(524287,8),(4194271,17)]),(6216,25161727,12,0,2,0,[(73,135),(6143,47),(13183,17),(758941,49),(4194271,140)]),(13911,0,4,0,2,0,[(73,43),(12241,16),(13183,7),(4194271,46)]),(9791,0,2,0,2,0,[(31,7),(73,19),(13183,7),(4194271,21)])]) s167
  have c168:=r0 s168
  have c169:=r1 (p4 [(3759,67108351,4,0,2,0,[(31,33),(73,19),(1572607,19),(6267367,43)])]) s169
  have c170:=r0 s170
  have c171:=r1 (p4 [(2089,25161727,12,0,2,0,[(31,101),(73,128),(6143,49),(13183,40),(131071,73),(524287,51),(2096893,5),(6267367,25)]),(1428,0,4,2147483646,2,0,[(31,34),(2096893,9),(6267367,43),(61590973,18),(67108351,17)])]) s171
  have c172:=r1 (p4 [(2079,67108351,4,0,2,0,[(31,34),(73,21),(8191,5),(1048573,7),(1572607,18),(6267367,43)]),(1066,260046847,2,2147483646,2,0,[(8191,6),(131071,6),(1048573,12),(200555743,16)])]) s172
  have c173:=rp [s169,s170,s171,s172] ⟨c169,c170,c171,c172,.intro⟩ (p4 [(493,4194271,4,0,2,0,[(31,23),(73,11),(6143,16),(131071,25),(783421,62)]),(122,4194271,2,0,2,0,[(31,9),(131071,9),(524287,9),(783421,23)]),(191,16777183,4,0,2,0,[(31,34),(73,43),(13183,11),(131071,25),(524287,17),(1048447,12)]),(1146,8126401,12,0,2,0,[(31,54),(73,71),(6143,108),(13183,23),(131071,41),(524287,161)]),(1458,6267367,2,0,2,0,[(31,5),(73,8),(6143,11),(524287,17),(4194271,9)]),(2460,0,2,0,16,0,[(31,117),(73,50),(6143,76),(131071,117),(524287,114)]),(2122,0,4,0,2,0,[(31,14),(73,20),(6143,30),(13183,7),(524287,44),(1048447,6),(4194271,22)])]) s173
  have c174:=r1 (p4 [(3637,0,12,2147483646,2,0,[(31,142),(391711,46),(1048573,18),(2096893,36),(67108351,69),(229600621,80)])]) s174
  have c175:=rp [s168,s173,s174] ⟨c168,c173,c174,.intro⟩ (p4 [(2423,0,2,0,2,0,[(31,6),(73,15),(13183,6),(1048447,5),(4194271,17)])]) s175
  have c176:=r1 (p4 [(2977,1048447,12,0,2,0,[(31,11),(73,5),(6143,109),(12241,110),(131071,41),(524287,164)]),(2706,1048573,4,0,2,0,[(6143,43),(131071,16),(758941,45)]),(3151,1048573,12,0,2,0,[(31,13),(73,6),(6143,131),(12241,132),(131071,50),(524287,13),(1048447,99)]),(3125,0,12,0,2,0,[(73,7),(6143,165),(131071,62),(758941,171)])]) s176
  have c177:=rp [s157,s158,s164,s165,s166,s167,s175,s176] ⟨c157,c158,c164,c165,c166,c167,c175,c176,.intro⟩ (p4 [(307,524287,12,0,2,0,[(31,61),(6143,109),(8191,110),(12241,92),(131071,28)]),(3172,25161727,2,0,2,0,[(73,21),(6143,8),(12241,8),(13183,5),(131071,12)]),(1483,0,4,0,2,0,[(73,56),(12241,20),(13183,9),(131071,30)])]) s177
  have c178:=r1 (p4 [(1713,0,4,0,2,0,[(6143,21),(253951,65),(524287,32)])]) s178
  have c179:=rp [s178] ⟨c178,.intro⟩ (p4 [(286,524287,2,0,4,0,[(31,18),(6143,26),(8191,29),(12241,23)]),(1281,1048447,12,0,2,0,[(6143,94),(524287,140),(758941,97)]),(4052,1048573,4,0,2,0,[(6143,38),(758941,40),(1048447,29)])]) s179
  have c180:=r1 (p4 [(2446,0,2,0,256,0,[(253951,2209),(524287,1070),(783421,2864)]),(3881,0,4,0,2,0,[(73,14),(6143,21),(253951,65)]),(3790,16252861,4,0,2,0,[(73,29),(13183,6),(524287,63),(8126431,17)])]) s180
  have c181:=rp [s180] ⟨c180,.intro⟩ (p16 [(10457,524287,2,0,2,0,[(6143,10),(8191,15),(391711,19)]),(2759,0,2,0,2,0,[(6143,10),(8191,15),(12241,10),(524287,15)]),(10555,783421,4,0,2,0,[(6143,28),(8191,41),(253951,6),(524287,41)]),(2595,0,12,0,2,0,[(6143,75),(8191,113),(12241,76),(524287,113)])]) s181
  have c182:=rp [s177,s179,s181] ⟨c177,c179,c181,.intro⟩ (p4 [(908,391711,4,524286,2,0,[(31,10),(6143,15),(8191,17),(12241,13)]),(2139,0,2,0,2,0,[(31,9),(6143,13),(12241,12),(524287,15)]),(3784,0,4,0,2,0,[(31,12),(6143,25),(8191,26),(391711,35),(524287,26)]),(1009,0,12,0,16,0,[(73,474),(13183,70),(97927,334),(253951,2058),(1572607,37)]),(2718,0,4,0,2,0,[(31,21),(6143,36),(12241,30),(524287,37)])]) s182
  have c211:=r0 s211
  have c212:=rn [s211] ⟨c211,.intro⟩ s212
  exact ⟨c182,c36,c148,c48,c4,c120,c67,c6,c212,c19,c65,c135,c116,c76,.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
private theorem group2 : proofsFor false [s225,s197,s132,s43,s26,s15,s18,s62,s50,s149,s134,s231,s136,s115,s77,s7] := by
  have c7:=r0 s7
  have c10:=r1 (p4 [(1092,16248703,2,0,2,0,[(73,10),(383,15),(524287,22)]),(3004,0,4,0,2,0,[(73,23),(383,35),(524287,52)])]) s10
  have c11:=r0 s11
  have c12:=r1 (p4 [(3738,16777183,4,0,2,15,[(73,33),(383,50),(126943,12),(1685503,8)])]) s12
  have c13:=rp [s11,s12] ⟨c11,c12,.intro⟩ (p4 [(1347,10113023,4,0,2,12,[(73,22),(383,33),(823,8),(126943,51)]),(3769,7157503,2,0,4,21,[(73,11),(383,17),(126943,25),(524287,25),(1685503,21)]),(2714,7157503,2,0,2,11,[(73,5),(383,7),(823,8),(126943,11),(524287,11),(2096893,7)])]) s13
  have c14:=rn [s10,s13] ⟨c10,c13,.intro⟩ s14
  have c15:=rp [s14] ⟨c14,.intro⟩ (p4 [(3823,10113023,4,0,2,11,[(73,20),(383,30),(823,7),(126943,46)])]) s15
  have c16:=r0 s16
  have c17:=r0 s17
  have c18:=rp [s16,s17] ⟨c16,c17,.intro⟩ (p4 [(355,10113023,2,0,16,68,[(73,84),(383,129),(823,36),(3967,65),(4194271,96)]),(1424,0,4,0,2,0,[(73,26),(383,40),(4194271,30)])]) s18
  have c20:=r1 (p4 [(270,38553993343,2,0,2,0,[(823,7),(786431,7),(1048447,15),(4194271,15),(74135293,14)])]) s20
  have c21:=r1 (p4 [(3914,1073733343,2,2147483646,2,0,[(1048573,11),(200777791,15)]),(2910,0,4,2147483646,16,0,[(73,75),(823,75),(3967,75),(1048573,199),(200777791,266)])]) s21
  have c22:=r1 (p4 [(2678,1073733343,2,2147483646,16,0,[(383,38),(8191,38),(1048573,112),(459275701,66)]),(2689,2147483647,2,0,2,0,[(383,10),(8191,10),(459275701,17),(519962623,15)])]) s22
  have c23:=rp [s21,s22] ⟨c21,c22,.intro⟩ (p4 [(1039,519962623,2,2147483646,2,0,[(1048573,8),(33554167,15),(492167167,16)]),(2445,0,4,2147483646,2,0,[(383,8),(8191,8),(1048573,22),(33554167,43),(519962623,11)])]) s23
  have c24:=r0 s24
  have c25:=r0 s25
  have c26:=rp [s20,s23,s24,s25] ⟨c20,c23,c24,c25,.intro⟩ (p4 [(3897,16777183,2,0,2,0,[(73,15),(383,23),(131071,9)]),(3916,7157503,2,0,2,0,[(73,15),(383,23),(131071,9)]),(3545,6529681,4,0,2,0,[(73,24),(524287,54),(1568767,18),(4194271,27)]),(3112,7157503,4,0,2,0,[(73,21),(383,32),(524287,48),(4194271,24)]),(376,7157503,4,0,2,0,[(73,17),(383,26),(524287,38),(2031103,40),(4194271,19)]),(611,0,4,0,2,0,[(73,39),(383,58),(131071,22)])]) s26
  have c37:=r0 s37
  have c38:=r0 s38
  have c39:=rp [s37,s38] ⟨c37,c38,.intro⟩ (p4 [(468,16777183,2,0,2,11,[(73,14),(3967,11),(131071,8),(1568767,10)]),(1110,16777183,4,0,2,0,[(73,47),(131071,27),(1568767,36)]),(522,16777183,4,0,2,0,[(73,34),(131071,20),(1568767,26),(10113017,33)]),(1047,0,4,0,2,28,[(73,33),(3967,23),(131071,19),(1568767,25),(1685503,7),(16777183,7)])]) s39
  have c40:=r1 (p4 [(3311,402603647,2,2147483646,2,6,[(73,14),(823,14),(33554167,13),(50200543,6)])]) s40
  have c41:=rp [s40] ⟨c40,.intro⟩ (p4 [(2391,0,2,0,2,0,[(73,12),(131071,7),(524287,27),(1568767,9)]),(1428,0,12,0,2,0,[(73,87),(131071,50),(524287,198),(1568767,66)])]) s41
  have c42:=r1 (p4 [(2532,33554167,2,0,4,16,[(73,43),(823,14),(3967,13),(1568767,33)]),(825,0,4,0,2,20,[(73,50),(823,15),(3967,15),(1568767,38),(33554167,5)]),(1191,602406527,2,2147483646,2,8,[(73,9),(524287,10),(1568767,7),(33554167,13)])]) s42
  have c43:=rp [s39,s41,s42] ⟨c39,c41,c42,.intro⟩ (p4 [(3811,12581357,2,0,2,8,[(73,10),(3967,8),(131071,6),(524287,22),(1568767,8)]),(1077,12581357,4,0,16,0,[(73,213),(131071,122),(524287,485),(1568767,162),(6529681,39)]),(3031,0,2,0,4,0,[(73,23),(131071,13),(524287,51),(1568767,17)])]) s43
  have c49:=r1 (p4 [(3491,16777183,2,0,2,6,[(73,13),(383,19),(823,6),(4194271,14)]),(2958,16777183,4,0,2,0,[(73,31),(383,47),(4194271,36)]),(889,16777183,4,0,2,0,[(73,29),(383,44),(4194271,33)]),(3766,16777183,4,0,2,14,[(73,30),(383,46),(823,14),(4194271,34)]),(2169,0,4,0,2,15,[(73,30),(383,45),(823,13),(4194271,34),(16777183,6)]),(3222,0,12,0,2,0,[(73,111),(383,169),(823,5),(4194271,127)]),(3755,30260063,2,0,2,6,[(73,19),(823,6),(4194271,22)])]) s49
  have c50:=rp [s49] ⟨c49,.intro⟩ (p16 [(12335,4194271,4,0,2,30,[(73,20),(383,24),(823,15),(131071,5),(524287,19),(1048447,19),(2031103,19)]),(2061,12581357,2,0,2,0,[(73,8),(383,11),(131071,5),(524287,17),(2031103,17)]),(1718,0,4,0,2,0,[(73,16),(383,24),(131071,9),(524287,36),(2031103,37)]),(3875,0,4,0,2,0,[(73,15),(383,23),(131071,9),(524287,35),(2031103,36)]),(5651,0,4,0,2,0,[(73,28),(383,34),(524287,26),(2031103,27),(4194271,13)]),(5864,0,4,0,4,0,[(73,75),(383,114),(131071,43),(3145721,15)])]) s50
  have c59:=r0 s59
  have c60:=rn [s59] ⟨c59,.intro⟩ s60
  have c61:=rn [s60] ⟨c60,.intro⟩ s61
  have c62:=rn [s61] ⟨c61,.intro⟩ s62
  have c77:=r0 s77
  have c115:=r0 s115
  have c121:=r0 s121
  have c122:=rn [s121] ⟨c121,.intro⟩ s122
  have c123:=r0 s123
  have c124:=r1 (p4 [(1816,2147483647,4,0,2,0,[(103,38),(3061,14),(131071,14),(786431,29),(1048447,40),(1048573,7)]),(2786,8588877823,2,0,4,0,[(103,29),(3061,29),(131071,29),(1048447,25),(1048573,15)]),(2285,397850854783,2,0,2,0,[(103,6),(3061,6),(131071,21),(2147483647,6),(137422045183,19)])]) s124
  have c125:=rn [s124] ⟨c124,.intro⟩ s125
  have c126:=r1 (p4 [(3173,0,4,0,2,0,[(103,21),(3061,6),(524287,63),(4194271,32)])]) s126
  have c127:=r1 (p4 [(2283,0,4,2147483646,2,20,[(1048573,18),(2096893,6),(2522263,19),(33554167,35)])]) s127
  have c128:=rp [s127] ⟨c127,.intro⟩ (p16 [(16077,1048573,2,0,2,11,[(103,10),(3061,11),(9343,8),(131071,12),(524287,7),(1015423,7)]),(13610,2522263,4,0,2,30,[(103,10),(9343,19),(131071,35),(524287,17),(1015423,18),(1048447,12)]),(8068,2522263,2,0,2,11,[(103,6),(8191,5),(9343,10),(131071,18),(1015423,9),(1048573,6)]),(473,4194271,2,0,2,13,[(103,9),(9343,9),(1015423,16),(1048447,7),(1048573,10)]),(14007,3145721,4,0,16,186,[(103,95),(9343,222),(131071,349),(524287,88),(1015423,180),(2096893,59)]),(7413,0,2,0,2,0,[(103,7),(8191,6),(9343,6),(131071,20),(1015423,10)])]) s128
  have c129:=rp [s123,s125,s126,s128] ⟨c123,c125,c126,c128,.intro⟩ (p4 [(3252,2096893,2,0,2,11,[(103,10),(3061,11),(9343,7),(131071,12),(524287,7)]),(3576,2522263,2,0,2,0,[(103,7),(8191,6),(9343,6),(131071,20),(524287,5),(1015423,11)]),(671,2522263,2,0,16,0,[(103,42),(8191,42),(131071,133),(524287,34),(896927,156),(1015423,69)]),(3329,2522263,2,0,2,11,[(103,5),(9343,9),(131071,17),(1048447,5),(1048573,6)]),(2502,2350847,2,0,256,1455,[(103,1484),(3061,1484),(9343,1043),(131071,1784),(524287,924)]),(2599,3587711,2,0,2,8,[(103,7),(7933,5),(9343,6),(131071,22),(1048573,8)]),(3274,7698631,2,0,2,0,[(103,12),(761567,13),(4194271,19)])]) s129
  have c130:=rp [s122,s129] ⟨c122,c129,.intro⟩ (p4 [(447,1015423,2,0,2,0,[(103,6),(3061,6),(8191,25),(131071,7),(896927,8)]),(3349,0,2,0,2,6,[(103,6),(3061,7),(8191,27),(131071,7)])]) s130
  have c131:=r0 s131
  have c132:=rp [s130,s131] ⟨c130,c131,.intro⟩ (p4 [(2679,524287,2,0,2,12,[(3061,5),(7933,10),(8191,9),(9343,6)]),(3973,524287,12,0,2,121,[(3061,26),(7933,85),(8191,82),(9343,33),(210943,25)]),(2807,0,4,0,2,34,[(103,5),(3061,9),(7933,25),(8191,24),(9343,14),(524287,24)]),(3156,1015423,4,0,2,20,[(3061,8),(8191,39),(9343,6),(210943,13),(524287,39)]),(176,786431,4,0,2,22,[(103,8),(3061,9),(7933,36),(9343,20),(524287,35)]),(2583,896927,4,0,2,10,[(103,10),(3061,11),(7933,47),(9343,7),(524287,46)])]) s132
  have c134:=r1 (p16 [(8386,149503,2,524286,2,9,[(8191,17),(13183,6),(63463,5)]),(16351,149503,2,524286,2,12,[(7933,9),(8191,15),(13183,6)]),(12687,262111,2,524286,16,113,[(8191,52),(13183,57),(63463,53)]),(4351,0,12,0,2,0,[(7933,104),(8191,101),(28031,59),(524287,101)]),(3304,190391,2,524286,2,9,[(7933,5),(8191,18),(13183,7)]),(4952,380777,4,524286,4,54,[(3061,13),(8191,38),(131071,10)]),(10114,380777,4,524286,2,23,[(3061,6),(262111,32)]),(4654,316391,4,524286,16,203,[(3061,40),(63463,87),(262111,210)])]) s134
  have c136:=r0 s136
  have c149:=r1 (p4 [(3233,7698631,4,0,2,0,[(103,7),(6121,30),(6143,15),(16381,12),(253951,46)])]) s149
  have c183:=r1 (p4 [(2845,16777183,4,0,2,0,[(6143,42),(12241,11),(16381,31),(4194271,31)]),(2430,33548287,12,0,2,0,[(6143,58),(12241,59),(4194271,174),(7699423,95)])]) s183
  have c184:=r0 s184
  have c185:=rp [s184] ⟨c184,.intro⟩ (p4 [(2620,108003121,2,0,2,0,[(73,16),(103,5),(16381,10),(63487,8),(1572607,8),(6267367,17)]),(2718,153064063,4,2147483646,2,0,[(73,26),(103,15),(16381,13),(63487,6),(1572607,17),(6267367,49),(67108351,19)])]) s185
  have c186:=rp [s185] ⟨c185,.intro⟩ (p4 [(585,16777183,12,0,2,0,[(73,121),(103,86),(16381,138),(63487,9),(131071,69),(524287,21),(1572607,9)]),(3587,6267367,2,0,2,0,[(73,7),(103,5),(6143,11),(16381,8),(524287,16),(4194271,8)]),(821,0,4,0,2,0,[(73,29),(103,21),(16381,33),(4194271,33)]),(2032,16777183,2,0,16,0,[(6143,142),(16381,107),(1924861,58),(4194271,107)]),(1442,0,12,0,2,0,[(73,57),(103,40),(6143,86),(16381,65),(63487,6),(524287,129),(4194271,65),(6267367,11)]),(348,0,12,0,2,0,[(6143,131),(16381,98),(391711,5),(1924861,54),(4194271,98)])]) s186
  have c187:=rp [s183,s186] ⟨c183,c186,.intro⟩ (p4 [(3116,524287,2,0,16,0,[(73,91),(103,91),(6143,112),(12241,112),(131071,42)]),(1370,0,4,0,2,0,[(73,16),(103,16),(6143,19),(391711,38),(524287,29)])]) s187
  have c188:=r1 (p4 [(1632,0,2,0,2,0,[(103,5),(16381,7),(97927,5),(253951,29),(4194271,7)])]) s188
  have c189:=r1 (p4 [(3507,33548287,12,0,2,0,[(73,115),(6143,44),(16381,15),(97927,88),(210943,5),(4194271,131),(8126431,68)]),(2619,33554167,4,0,2,0,[(73,47),(16381,6),(97927,36),(8126431,28)]),(2177,33548287,4,0,2,0,[(6143,16),(97927,31),(4194271,47),(8126431,24)]),(861,33554167,4,0,2,0,[(73,45),(6143,17),(97927,34),(8126431,27)]),(2040,33554167,4,0,16,0,[(73,449),(97927,343),(8126431,264)]),(3894,0,12,0,2,0,[(73,169),(16381,20),(97927,129),(210943,6),(1048573,6),(8126431,99),(33554167,6)]),(169,0,12,0,2,0,[(73,158),(6143,60),(97927,121),(210943,6),(1048573,5),(8126431,93),(33554167,6)])]) s189
  have c190:=r1 (p4 [(1406,8126431,4,0,2,0,[(16381,30),(97927,20),(253951,31),(4194271,30)]),(1316,33548287,4,0,2,0,[(97927,36),(4194271,54),(7699423,30)]),(1650,16252861,2,0,2,0,[(16381,16),(97927,11),(131071,8),(7699423,9),(8126431,9)]),(3347,0,4,0,2,0,[(16381,41),(97927,27),(131071,21),(7699423,22)])]) s190
  have c191:=rn [s190] ⟨c190,.intro⟩ s191
  have c192:=rp [s188,s189,s191] ⟨c188,c189,c191,.intro⟩ (p4 [(1958,0,2,0,2,0,[(31,8),(73,9),(103,9),(6143,14),(524287,15)]),(2046,0,12,0,2,0,[(73,80),(103,80),(6143,98),(16381,5),(131071,37),(253951,19),(524287,146)]),(1658,4194271,4,0,2,0,[(73,15),(6143,22),(16381,17),(97927,12),(131071,9),(253951,68)]),(179,25161727,4,0,2,0,[(73,26),(6143,10),(16381,28),(97927,19),(210943,5),(253951,29),(4194271,28)]),(1547,0,4,0,2,0,[(73,13),(16381,15),(97927,10),(253951,60),(524287,29),(4194271,15)]),(3747,0,12,0,2,0,[(73,92),(16381,95),(97927,64),(210943,13),(253951,98),(4194271,95)])]) s192
  have c193:=r1 (p4 [(3703,8126431,4,0,256,0,[(16381,3459),(253951,3570),(524287,6916),(4194271,3458)])]) s193
  have c194:=rp [s193] ⟨c193,.intro⟩ (p4 [(1034,4194271,2,0,2,0,[(6143,6),(253951,17),(524287,8),(783421,21)]),(1061,8126431,4,0,2,0,[(6143,47),(16381,35),(131071,18),(253951,36)]),(412,6267367,4,0,2,0,[(16381,17),(131071,9),(253951,67),(524287,33)]),(2995,0,4,0,16,0,[(6143,103),(16381,78),(253951,319),(524287,155),(783421,414),(4194271,78)]),(1397,25161727,12,0,2,0,[(6143,64),(16381,190),(131071,95),(8126431,99)]),(2749,16252861,4,0,2,0,[(16381,31),(131071,16),(524287,62),(6267367,6),(8126431,16)])]) s194
  have c195:=rn [s194] ⟨c194,.intro⟩ s195
  have c196:=rp [s195] ⟨c195,.intro⟩ (p4 [(956,0,2,0,256,0,[(31,1287),(6143,1963),(12241,1714),(131071,543),(524287,2172)]),(2753,0,2,0,2,0,[(31,7),(6143,12),(391711,19),(524287,14)])]) s196
  have c197:=rp [s187,s192,s196] ⟨c187,c192,c196,.intro⟩ (p32 [(13448,240607,2,524286,2,0,[(31,17),(103,6),(12241,11)]),(26130,253951,4,524286,2,0,[(31,17),(73,7),(103,16),(6143,11),(12241,33)]),(22485,253951,2,524286,2,0,[(31,7),(103,7),(12241,15)]),(10335,0,4,524286,2,0,[(31,40),(6143,8),(12241,26)]),(16238,0,4,524286,2,0,[(31,35),(6143,7),(12241,23)]),(21898,253951,4,524286,4,0,[(31,19),(6143,28),(12241,84)]),(6137,253951,4,524286,2,0,[(31,9),(6143,12),(12241,36)]),(15685,253951,4,524286,2,0,[(31,9),(6143,12),(12241,36)]),(6254,391711,2,524286,16,0,[(73,33),(103,33),(6143,40),(12241,40),(253951,124)]),(5344,0,12,524286,2,0,[(6143,26),(12241,102),(253951,79)]),(4398,507901,4,524286,2,0,[(73,10),(103,10),(6143,12),(131071,5),(391711,24)]),(15262,0,2,0,2,0,[(73,7),(103,7),(6143,9),(391711,18),(524287,13)])]) s197
  have c213:=r0 s213
  have c214:=r1 (p4 [(3114,0,2,2147483646,2,6,[(9343,31),(12241,6),(524287,6),(33554167,9)])]) s214
  have c215:=rp [s213,s214] ⟨c213,c214,.intro⟩ (p4 [(2814,52310143,4,0,16,121,[(31,195),(9343,166),(12241,505),(33554167,131)]),(453,0,2,2147483646,16,58,[(32505793,54),(33554167,162),(100278271,37)])]) s215
  have c216:=rp [s215] ⟨c215,.intro⟩ (p4 [(333,16777183,2,0,2,10,[(31,12),(12241,7),(13183,5),(16381,15),(131071,8),(524287,7)]),(194,0,4,0,2,26,[(31,26),(9343,5),(12241,18),(13183,12),(16381,37),(131071,19),(16777183,7)])]) s216
  have c217:=r0 s217
  have c218:=rn [s217] ⟨c217,.intro⟩ s218
  have c219:=rp [s216,s218] ⟨c216,c218,.intro⟩ (p4 [(3838,758941,4,0,256,5898,[(31,615),(9343,2456),(12241,2961),(524287,4424)])]) s219
  have c220:=r1 (p4 [(2930,1048573,2,0,2,8,[(9343,6),(24481,5),(131071,11),(524287,6),(1048447,21)]),(2579,0,4,0,2,21,[(9343,12),(24481,11),(63487,5),(131071,27),(1048447,54),(1048573,9)])]) s220
  have c221:=rp [s220] ⟨c220,.intro⟩ (p4 [(1716,0,2,0,2,15,[(8191,12),(9343,7),(524287,12)]),(4042,316391,12,524286,2,60,[(8191,45),(9343,25),(24481,5),(131071,12),(253951,93)]),(1350,316391,4,524286,2,20,[(9343,9),(262111,30)]),(1121,316391,2,524286,4,15,[(253951,23),(262111,22)])]) s221
  have c222:=r1 (p4 [(1608,0,2,524286,4,11,[(31,31),(103,37),(16381,9)])]) s222
  have c223:=rp [s219,s221,s222] ⟨c219,c221,c222,.intro⟩ (p16 [(9940,97927,2,131070,2,6,[(31,8),(8191,7),(12241,7)]),(179,0,2,524286,2,0,[(31,14),(8191,13),(12241,9)]),(12140,0,12,524286,2,0,[(8191,132),(12241,89),(131071,9)]),(1263,0,4,524286,2,0,[(31,37),(8191,36)])]) s223
  have c224:=r1 (p4 [(4089,28031,4,131070,2,11,[(31,35),(73,15),(12241,23)])]) s224
  have c225:=rn [s223,s224] ⟨c223,c224,.intro⟩ s225
  have c231:=r0 s231
  exact ⟨c225,c197,c132,c43,c26,c15,c18,c62,c50,c149,c134,c231,c136,c115,c77,c7,.intro⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 180000000 in
theorem checkedInitial : impossible false (initial false) := by
  obtain ⟨c114,c206,c155,c56,c75,c228,c208,c9,c63,c69,c68,c64,c133,_⟩ := group0
  obtain ⟨c182,c36,c148,c48,c4,c120,c67,c6,c212,c19,c65,c135,c116,c76,_⟩ := group1
  obtain ⟨c225,c197,c132,c43,c26,c15,c18,c62,c50,c149,c134,c231,c136,c115,c77,c7,_⟩ := group2
  have c57:=rp [s19,s26,s36,s43,s48,s50,s56] ⟨c19,c26,c36,c43,c48,c50,c56,.intro⟩ (p4 [(1789,2031103,2,0,2,12,[(73,7),(383,6),(823,7),(3967,5),(8191,6),(131071,16),(524287,9)]),(3615,4194271,2,0,4,17,[(73,19),(383,23),(823,26),(3967,21),(524287,18),(2096893,12)]),(2042,3587657,2,0,16,45,[(73,62),(383,65),(131071,216),(524287,54),(1685503,45),(2031103,56)]),(1274,10113017,4,0,2,10,[(73,22),(8191,10),(524287,36),(1568767,12),(2031103,37),(4194271,18)]),(1421,16248823,2,0,2,0,[(73,9),(524287,20),(1568767,7),(4194271,10),(10113017,9)]),(2628,0,4,0,2,0,[(73,20),(524287,45),(1568767,15),(4194271,23),(10113017,19)])]) s57
  have c58:=rp [s18,s57] ⟨c18,c57,.intro⟩ (p16 [(12169,1568767,2,0,2,5,[(73,5),(383,5),(823,20),(3967,17),(131071,8)]),(13121,1685503,12,0,2,36,[(73,28),(383,31),(823,23),(3967,124),(131071,60),(1048447,120)]),(3313,0,2,0,2,0,[(73,16),(1568767,12),(4194271,18)]),(7301,0,4,0,2,0,[(73,23),(1568767,17),(2031103,52),(4194271,26)]),(3404,7157503,4,0,2,0,[(73,20),(383,30),(2031103,46),(4194271,23)])]) s58
  have c70:=rp [s6,s7,s9,s15,s58,s62,s63,s64,s65,s67,s68,s69] ⟨c6,c7,c9,c15,c58,c62,c63,c64,c65,c67,c68,c69,.intro⟩ (p4 [(3966,0,4,131070,2,0,[(73,14),(383,22),(23801,22)]),(66,0,4,131070,2,0,[(73,21),(383,31),(823,5),(8191,12)]),(105,786431,2,0,2,0,[(383,10),(823,9),(3967,7),(8191,14),(524287,14)]),(216,1048573,4,0,2,0,[(383,33),(823,31),(3967,25),(196583,17)]),(1304,0,4,0,16,0,[(383,188),(3967,145),(8191,281),(524287,281)]),(3877,0,4,0,2,0,[(823,19),(3967,16),(8191,30),(524287,30)]),(3073,0,4,0,2,0,[(383,21),(823,20),(3967,16),(8191,31),(524287,31)]),(2152,0,4,0,2,38,[(383,19),(823,18),(9343,17),(131071,8),(524287,29)])]) s70
  have c137:=rp [s77,s114,s115,s116,s120,s132,s133,s134,s135,s136] ⟨c77,c114,c115,c116,c120,c132,c133,c134,c135,c136,.intro⟩ (p32 [(21674,24571,4,131070,2,0,[(73,21),(103,15),(3967,25),(8191,12)]),(29300,149503,4,524286,16,0,[(73,40),(7933,91),(8191,349)]),(20921,149503,4,524286,2,0,[(73,17),(103,39),(8191,31),(24571,11)]),(27097,210943,12,524286,2,0,[(73,64),(103,66),(3061,7),(8191,119),(24571,40),(131071,8)]),(29239,0,12,524286,2,0,[(103,127),(3061,6),(8191,102),(24571,34)]),(31491,210943,4,524286,2,0,[(8191,53),(24571,18)]),(10258,0,4,524286,2,0,[(8191,48),(24571,16)]),(32620,0,4,524286,2,0,[(3967,6),(8191,46),(24571,16)])]) s137
  have c209:=rp [s182,s197,s206,s208] ⟨c182,c197,c206,c208,.intro⟩ (p16 [(7855,131071,4,524286,4,0,[(31,41),(73,69),(103,49),(8191,39)]),(11068,0,2,131070,16,0,[(31,50),(73,85),(103,61),(8191,49)]),(10847,149503,4,524286,16,0,[(31,202),(73,91),(103,243),(8191,195),(24571,65)]),(474,149503,4,524286,2,0,[(31,27),(73,13),(103,33),(6143,5),(8191,26)]),(12492,210943,2,524286,4,0,[(31,27),(73,14),(103,15),(8191,26),(12241,18),(24571,9)]),(7559,0,2,524286,16,0,[(31,93),(103,112),(8191,90),(12241,60)]),(3766,240607,4,524286,2,0,[(31,35),(73,5),(103,12),(8191,34),(24571,12)]),(5565,210943,2,524286,2,0,[(31,16),(103,5),(8191,15),(24571,5)]),(216,0,12,524286,2,0,[(31,95),(103,115),(6143,22),(8191,92),(131071,6)]),(10047,210943,4,524286,2,0,[(31,32),(103,10),(8191,31),(12241,21),(24571,11)]),(3153,0,2,524286,2,0,[(31,15),(8191,15),(12241,10),(24571,5)]),(2295,210943,4,524286,2,0,[(6143,10),(8191,55)]),(13328,253951,4,524286,2,0,[(31,14),(103,14),(8191,43),(24571,15)]),(14743,0,12,524286,2,0,[(31,123),(8191,119),(24571,40),(131071,8)]),(10947,0,12,524286,2,0,[(31,107),(8191,104),(24571,35),(131071,7)]),(2573,0,4,524286,4,0,[(31,71),(8191,69),(24571,23)]),(3303,253951,2,524286,2,0,[(8191,18),(12241,12),(24571,6)]),(10036,253951,4,524286,2,0,[(8191,53),(24571,18)]),(327,262111,2,524286,2,0,[(8191,7),(24571,9),(253951,13)]),(11048,262111,2,524286,2,0,[(8191,6),(12241,14),(24571,7),(253951,11)]),(14351,262111,12,524286,2,0,[(8191,49),(24571,65),(131071,13),(253951,100)]),(4905,507901,4,524286,2,0,[(24571,21),(262111,31)]),(1910,391711,2,524286,4,0,[(24571,16),(253951,25),(262111,24)]),(14978,507901,4,524286,2,0,[(24571,18),(262111,27),(391711,18)]),(4778,0,4,524286,2,0,[(24571,20),(262111,29),(391711,20)])]) s209
  have c210:=rp [s149,s155,s209] ⟨c149,c155,c209,.intro⟩ (p4 [(3234,0,2,524286,2,0,[(31,12),(73,20),(8191,12)]),(1751,253951,2,524286,2,0,[(31,7),(6121,11),(6143,5)]),(703,0,4,524286,2,0,[(6121,15),(8191,43),(24571,15)]),(588,0,4,524286,2,0,[(6121,21),(6143,11),(253951,33)])]) s210
  have c226:=rn [s210,s212,s225] ⟨c210,c212,c225,.intro⟩ s226
  have c229:=rp [s137,s148,s226,s228] ⟨c137,c148,c226,c228,.intro⟩ (p4 [(1153,0,2,0,16,54,[(31,52),(73,133),(103,95),(1531,34),(8191,76)])]) s229
  have c230:=rp [s4,s70,s75,s76,s229] ⟨c4,c70,c75,c76,c229,.intro⟩ (p4 [(3326,6143,2,8190,2,0,[(73,9),(103,7),(3967,11)]),(3234,0,4,0,256,0,[(73,3882),(103,2751),(2297,3948),(8191,2214)]),(1638,0,12,524286,2,0,[(103,95),(1487,17),(1531,102),(8191,77),(131071,5)])]) s230
  exact rn [s230,s231] ⟨c230,c231,.intro⟩ (initial false)
end OMA.SuppliersT73103F.Search

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H3_R1_H4_R1_H3_R1.H2 := by
  intro a P ha pr base ends eqn nine n47 n127 alt
  rcases alt with ⟨h61,n73⟩|⟨h73,n61⟩
  · have fixed : OMA.SuppliersF.Search.core true ⊆ P := by
      intro q hq
      simp only [OMA.SuppliersF.Search.core,Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
    exact OMA.SuppliersF.Search.branch_impossible ha pr fixed ends eqn nine n47 n73 n127 OMA.SuppliersT61103F.Search.checkedInitial
  · have fixed : OMA.SuppliersF.Search.core false ⊆ P := by
      intro q hq
      simp only [OMA.SuppliersF.Search.core,Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact base (by decide)
    exact OMA.SuppliersF.Search.branch_impossible ha pr fixed ends eqn nine n47 n61 n127 OMA.SuppliersT73103F.Search.checkedInitial
