import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1

/-!
A prime square greater than 2500 gives two large odd factors of the dyadic exponent.
Their two prime components have incompatible abundancies at every permitted ternary valuation.
-/

namespace E1052E11Composite

namespace E1052ElevenForced
open Finset

private def cap (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1:ℚ)
private def weight (q : ℕ) : ℚ :=
  if q=3 then 1 else
  if q=7 then 1 else
  if q=5 then 128/97 else
  if q=19 then 320/291 else
  if q=37 then 304/291 else
  if q=73 then 296/291 else
  if q=23 then 18/17 else
  if q=47 then 36/35 else
  if q=31 then 256/243 else
  if q=61 then 248/243 else
  if q=127 then 96/95 else
  if q=53 then 36/35 else
  if q=71 then 48/47 else
  cap q
private def small : Finset ℕ := {3,7,5,19,37,73,23,47,31,61,127,53,71}
private def active : Finset ℕ := {5,19,37,73,23,47,31,61,127,53,71}

private lemma cap_mono {q r : ℕ} (hq : 2 ≤ q) (hqr : q ≤ r) : cap r ≤ cap q := by
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have b : (q:ℚ) ≤ r := by exact_mod_cast hqr
  apply (div_le_div_iff₀ (by linarith : (0:ℚ)<r-1) (by linarith : (0:ℚ)<q-1)).2
  nlinarith

private lemma raw_le_cap {q : ℕ} (hq : 2 ≤ q) : 1+1/(q:ℚ) ≤ cap q := by
  have a : (2:ℚ) ≤ q := by exact_mod_cast hq
  have e : (1+1/(q:ℚ)) = ((q:ℚ)+1)/q := by field_simp
  unfold cap
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma weight_eq_of_not_small {p : ℕ} (hp : p ∉ small) : weight p=cap p := by
  simp only [small, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp_all [weight]

private theorem weight_bounds {p : ℕ} (hprime : p.Prime) (h3 : p≠3) (h7 : p≠7) :
    1+1/(p:ℚ) ≤ weight p ∧ weight p ≤ cap p := by
  by_cases hs : p ∈ small
  · simp only [small, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight,cap] at *
  · rw [weight_eq_of_not_small hs]
    exact ⟨raw_le_cap hprime.two_le,le_rfl⟩

private theorem active_closed {c : ℕ} (h : c∈active) :
    (∀ k : Fin 8, (c*k.val-1).Prime → (1+1/(c:ℚ))*weight (c*k.val-1) ≤ weight c) ∧
    2 ≤ 8*c-1 ∧ (1+1/(c:ℚ))*cap (8*c-1) ≤ weight c := by
  simp only [active,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem weight_step {p c : ℕ} (hp : p.Prime)
    (hp3 : p ≠ 3) (hp7 : p ≠ 7) (hc3 : c≠3) (hc7 : c≠7)
    (hd : c ∣ p+1) (hw : weight c ≠ cap c) :
    (1+1/(c:ℚ))*weight p ≤ weight c := by
  have hs : c ∈ small := by
    by_contra h
    exact hw (weight_eq_of_not_small h)
  have ha : c ∈ active := by
    simp only [small,active,Finset.mem_insert,Finset.mem_singleton] at hs ⊢
    tauto
  have h := active_closed ha
  obtain ⟨k,hk⟩ := hd
  have eq : p=c*k-1 := by omega
  by_cases hb : k<8
  · have result := h.1 ⟨k,hb⟩
    change (c*k-1).Prime → (1+1/(c:ℚ))*weight (c*k-1) ≤ weight c at result
    rw [←eq] at result
    exact result hp
  · have mul := Nat.mul_le_mul_left c (by omega : 8≤k)
    rw [Nat.mul_comm c 8] at mul
    have d := (weight_bounds hp hp3 hp7).2.trans (cap_mono h.2.1 (by omega : 8*c-1≤p))
    exact (mul_le_mul_of_nonneg_left d (by positivity)).trans h.2.2

theorem eleven_in_simple_primes {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (h3 : 3∉P) (odd : a%2=1)
    (E : (2^a+1)*(1+3^11)*∏ p∈P,(p+1) = 2^(a+1)*3^11*∏ p∈P,p) : 11∈P := by
  exact _root_.E1052ElevenForced.eleven_in_simple_primes hP h3 odd E

end E1052ElevenForced

namespace E11ThreeTowerData

def bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n

def corr (b u : ℕ) : ℚ := bump (b * u) / bump b

theorem bump_pos (n : ℕ) : 0 < bump n := by
  exact _root_.E11ThreeTowerData.bump_pos n

theorem bump_one (n : ℕ) : 1 ≤ bump n := by
  exact _root_.E11ThreeTowerData.bump_one n

theorem bump_spec (n : ℕ) : bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  exact _root_.E11ThreeTowerData.bump_spec n

theorem bump_anti {a b : ℕ} (h : a ≤ b) : bump b ≤ bump a := by
  exact _root_.E11ThreeTowerData.bump_anti h

theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  exact _root_.E11ThreeTowerData.le_mul b hu

theorem corr_bounds {b u : ℕ} (hb : 5 ≤ b) (hu : 2 ≤ u) :
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  exact _root_.E11ThreeTowerData.corr_bounds hb hu

theorem stage_data {b u : ℕ} (hb : 5 ≤ b) (hu : 2 ≤ u) (ob : Odd b) :
    corr b u ≤ 1 ∧ ∃ b' u' : ℕ, Odd b' ∧ 3 ≤ b' ∧ 2 ≤ u' ∧
      1 / corr b u = (1+1/(2:ℚ)^b')/(1+1/((2:ℚ)^b')^u') := by
  exact _root_.E11ThreeTowerData.stage_data hb hu ob

theorem step_scalar {b u c : ℕ} (hu : 2 ≤ u)
    (hc : 2^(b*u)+1 = (2^b+1)*c) :
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  exact _root_.E11ThreeTowerData.step_scalar hu hc

theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  exact _root_.E11ThreeTowerData.extract_step b ou

end E11ThreeTowerData

namespace E5RemainderLeaves
open Finset

def abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
def cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

def smallMersenne : Finset ℕ := {3,7,31,127,8191,131071,524287}

def j0 : Finset ℕ := ∅
def j1 : Finset ℕ := {524287}
def j2 : Finset ℕ := {131071,524287}
def j3 : Finset ℕ := {8191,131071,524287}
def j4 : Finset ℕ := {127,8191,131071,524287}

def Bad (Q K D : Finset ℕ) : Prop := Disjoint Q D → K ⊆ Q → False

theorem br {Q K D : Finset ℕ} (p : ℕ)
    (hL : Bad Q (insert p K) D) (hR : Bad Q K (insert p D)) : Bad Q K D :=
  fun ban sub => if h : p ∈ Q then hL ban (insert_subset_iff.mpr ⟨h, sub⟩)
    else hR (disjoint_insert_right.mpr ⟨h, ban⟩) sub
def roots (K : Finset ℕ) : Finset ℕ := K.filter (fun q => ∀ p∈K,¬q∣p+1)

private theorem small_mersenne {p e : ℕ} (h : p.Prime) (eq : p+1=2^e)
    (small : p<2^29-1) : p∈smallMersenne := by
  have bound : e≤28 := by
    by_contra! large
    have w : (2:ℕ)^29≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have pform : p=2^e-1 := by omega
  rw [pform] at h ⊢
  interval_cases e <;> first | decide +kernel | norm_num at h

private theorem cap_anti {p q : ℕ} (hp : 2≤p) (h : p≤q) : cap q≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast hp
  have b : (p:ℚ)≤q := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).2
  nlinarith

private theorem one_cap {p : ℕ} (h : 2≤p) : 1≤cap p := by
  have a : (2:ℚ)≤p := by exact_mod_cast h
  apply (one_le_div (by linarith : 0<(p:ℚ)-1)).2
  linarith

private theorem base_product {Q K : Finset ℕ} (sub : K⊆Q) (valid : ∀p∈Q,0<p)
    {p : ℕ} (mem : p∈Q) (outside : p∉K) :
    abundance K*(((p:ℚ)+1)/p) ≤ abundance Q := by
  have inclusion : insert p K⊆Q := insert_subset_iff.mpr ⟨mem,sub⟩
  have good (q : ℕ) (hq : q∈Q) : 1≤((q:ℚ)+1)/q := by
    apply (one_le_div (show (0:ℚ)<q by exact_mod_cast valid q hq)).2
    linarith
  have h := prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ => ((q:ℚ)+1)/q) inclusion
    (fun _ hm => zero_le_one.trans (good _ (inclusion hm))) (fun _ hm _ => good _ hm)
  rw [prod_insert outside, mul_comm] at h
  exact h

private theorem powers_form {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀ q, q.Prime → q≠2 → q∣p+1 → ¬q^2∣p+1) :
    let W := (p+1).primeFactors.erase 2
    p+1=2^(p+1).factorization 2*(∏ q∈W,q) := by
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with bad|good; exact False.elim (ne bad); omega
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have exp (q : ℕ) (hq : q∈(p+1).primeFactors.erase 2) : (p+1).factorization q=1 := by
    obtain ⟨h2, hf⟩ := mem_erase.mp hq
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have x := qp.factorization_pos_of_dvd pos d
    have y : ¬2≤(p+1).factorization q := fun high => simplicity q qp h2 d ((qp.pow_dvd_iff_le_factorization pos).2 high)
    omega
  have rem : (∏q∈(p+1).primeFactors.erase 2,q^(p+1).factorization q)=∏q∈(p+1).primeFactors.erase 2,q := by
    apply prod_congr rfl
    intro q hq
    rw [exp q hq,pow_one]
  have factor := mul_prod_erase (p+1).primeFactors (fun q:ℕ => q^(p+1).factorization q) htwo
  rw [all,rem] at factor
  exact factor.symm

theorem finite_upper {Q K D J : Finset ℕ} {hi : ℚ} (f : ℕ → ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (paid : ∀p∈Q,3∣p+1 → p∈K)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : abundance Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈roots K,2≤f k ∧ f k≤2^30)
    (mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p))
    (cert : ∀W∈(roots K).powerset, ∀ wn : W.Nonempty, ∀e : Fin 32,
      let p := 2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨
        p%3≠1 ∨ ¬p.Prime) :
    abundance Q ≤ abundance K*((∏q∈roots K,cap (f q))*((∏p∈J,cap p)*(536870912/536870908))) := by
  exact _root_.E5RemainderLeaves.finite_upper f sub ban valid paid closed unique square high Jpos sizes mers cert

end E5RemainderLeaves

namespace E11TwoScalar
open Finset

theorem two_blocks (v t d : Fin 2→ℕ) (A F : Fin 2→ℚ)
    (pos : ∀i,1≤v i) (sumv : ∑i,v i=8) (degrees : (∑i,t i)+12=∑i,d i)
    (one : ∀i,1≤A i) (lower : ∀i,32/33≤F i)
    (value : ∀i,A i*F i*2^(d i)=(3:ℚ)^(v i)*2^(t i)) :
    ∀i, (v i=1 ∧ A i*F i=3/2) ∨ (v i=7 ∧ A i*F i=2187/2048) ∨
      (v i=2 ∧ A i*F i=9/8) ∨ (v i=6 ∧ A i*F i=729/512) ∨
      (v i=4 ∧ A i*F i=81/64) := by
  let k (x : ℕ) := if x=7 then 11 else 3*x/2
  have vs : v 0+v 1=8 := by simpa [Fin.sum_univ_two] using sumv
  have ds : (t 0+t 1)+12=d 0+d 1 := by simpa [Fin.sum_univ_two] using degrees
  have p0 := pos 0
  have p1 := pos 1
  have vs7 (i : Fin 2) : v i≤7 := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  have cap (i : Fin 2) : d i≤t i+k (v i) := by
    by_contra! huge
    have table : ∀x : Fin 8,1≤x.val →
        (3:ℚ)^x.val < (32/33)*(2:ℚ)^(k x.val+1) := by decide +kernel
    have small := table ⟨v i,by have := vs7 i; omega⟩ (pos i)
    have exp : (2:ℚ)^(t i+(k (v i)+1))≤2^(d i) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at exp
    have f := (lower i).trans (le_mul_of_one_le_left (by linarith [lower i] : 0≤F i) (one i))
    have comp := mul_le_mul_of_nonneg_right f (by positivity : (0:ℚ)≤2^(d i))
    rw [value i] at comp
    have a := mul_le_mul_of_nonneg_left exp (by norm_num : (0:ℚ)≤32/33)
    have b := mul_lt_mul_of_pos_right small (by positivity : (0:ℚ)<2^(t i))
    nlinarith only [a,b,comp]
  have c0 := cap 0
  have c1 := cap 1
  have ktbl : ∀x y : Fin 8,1≤x.val → 1≤y.val → x.val+y.val=8 →
      k x.val+k y.val≤12 ∧ (12≤k x.val+k y.val →
        (x.val=1 ∨ x.val=2 ∨ x.val=4 ∨ x.val=6 ∨ x.val=7) ∧
        (y.val=1 ∨ y.val=2 ∨ y.val=4 ∨ y.val=6 ∨ y.val=7)) := by decide +kernel
  have tp := ktbl ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ p0 p1 vs
  change k (v 0)+k (v 1)≤12 ∧ _ at tp
  have enough : 12≤k (v 0)+k (v 1) := by omega
  have ks := tp.2 (show 12≤k (v 0)+k (v 1) from enough)
  change (v 0=1 ∨ v 0=2 ∨ v 0=4 ∨ v 0=6 ∨ v 0=7) ∧
      (v 1=1 ∨ v 1=2 ∨ v 1=4 ∨ v 1=6 ∨ v 1=7) at ks
  have eqs (i : Fin 2) : d i=t i+k (v i) := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> omega
  intro i
  have e := value i
  rw [eqs,pow_add] at e
  have cancel : A i*F i*(2:ℚ)^(k (v i))=(3:ℚ)^(v i) := by
    apply mul_right_cancel₀ (show (2:ℚ)^(t i)≠0 by positivity)
    nlinarith only [e]
  have options : v i=1 ∨ v i=2 ∨ v i=4 ∨ v i=6 ∨ v i=7 := by
    fin_cases i
    · exact ks.1
    · exact ks.2
  rcases options with h|h|h|h|h
  · exact Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)))
  · exact Or.inr (Or.inl ⟨h,by rw [h] at cancel; norm_num [k] at cancel; linarith⟩)

theorem window {A F R : ℚ} (a : 0≤A) (b : A≤2) (_r : R≤2) (v : A*F=R)
    (f1 : F≤1+1/(2:ℚ)^51) (f2 : 1≤(1+1/(2:ℚ)^51)*F) :
    R-1/(2:ℚ)^50≤A ∧ A≤R+1/(2:ℚ)^50 := by
  have h1 := mul_le_mul_of_nonneg_left f1 a
  have h2 := mul_le_mul_of_nonneg_left f2 a
  norm_num at h1 h2 ⊢
  constructor <;> nlinarith only [v,h1,h2,b,_r]

end E11TwoScalar

namespace E11TwoTower
open Finset E11ThreeTowerData
theorem two_stages {b r : ℕ} (ob : Odd b) (orr : Odd r)
    (hb : 51≤b) (hr : 2≤r) :
    ∃ (C d : Fin 2 → ℕ) (F : Fin 2 → ℚ),
      3*(∏i,C i)=2^(b*r)+1 ∧ (∑i,d i)=b*r ∧
      (C 0:ℚ)*3=F 0*(2:ℚ)^(d 0) ∧
      (∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) ∧
      (∀i,32/33≤F i) ∧
      (∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Odd b ∧ 3≤b ∧ 2≤u ∧
        1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) ∧
      (∀i,F i≤1+1/(2:ℚ)^51) ∧ (∀i,1≤(1+1/(2:ℚ)^51)*F i) := by
  obtain ⟨c0,h0⟩ : (3:ℕ)∣2^b+1 := by
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow 2 1 ob
  obtain ⟨c1,h1⟩ := extract_step b orr
  have l1 := le_mul b hr
  let C : Fin 2 → ℕ := ![c0,c1]
  let d : Fin 2 → ℕ := ![b,b*r-b]
  let F : Fin 2 → ℚ := ![bump b,corr b r]
  have tel : 3*(c0*c1)=2^(b*r)+1 := by rw [←mul_assoc,←h0,←h1]
  have zeroScalar : (c0:ℚ)*3=bump b*(2:ℚ)^b := by
    rw [bump_spec,mul_comm]
    exact_mod_cast h0.symm
  have haveFirst : (32/33:ℚ)≤bump b := (by norm_num : (32/33:ℚ)≤1).trans (bump_one b)
  have nextUpper {d u : ℕ} (hd : 51≤d) (hu : 2≤u) : corr d u≤bump 51 :=
    (corr_bounds (by omega : 5≤d) hu).2.trans (bump_one 51)
  have nextLower {d u : ℕ} (hd : 51≤d) : 1≤bump 51*corr d u := by
    have pos : 0≤corr d u := by unfold corr; exact div_nonneg (bump_pos _).le (bump_pos _).le
    calc 1 ≤ bump (d*u) := bump_one _
         _ = bump d*corr d u := by unfold corr; field_simp [(bump_pos d).ne']
         _ ≤ bump 51*corr d u := mul_le_mul_of_nonneg_right (bump_anti hd) pos
  refine ⟨C,d,F,?_,?_,zeroScalar,?_,?_,?_,?_,?_⟩
  · simpa [C,Fin.prod_univ_two,Nat.mul_assoc] using tel
  · simp [d,Fin.sum_univ_two]
    omega
  · intro i hi
    fin_cases i <;> first | exact False.elim (hi rfl) | exact step_scalar hr h1
  · intro i
    fin_cases i <;> first | exact haveFirst | exact (corr_bounds (by omega : 5≤b) hr).1
  · intro i hi
    fin_cases i <;> first | exact False.elim (hi rfl) | exact stage_data (by omega : 5≤b) hr ob
  · intro i
    change F i≤bump 51
    fin_cases i <;> first | exact bump_anti hb | exact nextUpper hb hr
  · intro i
    change 1≤bump 51*F i
    fin_cases i
    · exact one_le_mul_of_one_le_of_one_le (bump_one 51) (bump_one b)
    · exact nextLower hb


end E11TwoTower

namespace E11TwoForest

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self two_mul_le)
open BinarySourceComponent (component_set component_primes component_factorization)

private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

private theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (prod_primeFactors_pow_self h6)
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]

private theorem unique_root {I : Type*} [Fintype I] [DecidableEq I] {S q : ℕ}
    (C : I → ℕ) (hprod : 3*∏ i,C i =S) (hq : q.Prime) (hne : q≠3)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS
  have hC : q∣ ∏ i,C i := (hq.dvd_mul.mp hS).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hC
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hsub : ({j,i} : Finset I) ⊆ univ := subset_univ _
  have hd := Finset.prod_dvd_prod_of_subset {j,i} univ C hsub
  rw [Finset.prod_pair hji] at hd
  apply hsq
  rw [←hprod]
  exact ((mul_dvd_mul hj hi).trans hd).mul_left 3

private theorem membership_partition {I : Type*} {Q : Finset ℕ} {S : ℕ} (T : I → Finset ℕ)
    (up : ∀ q∈Q, q∣S ∨ ∃ r∈Q, q∣r+1 ∧ q<r)
    (root : ∀ q∈Q, q∣S → ∃! i, q∈T i)
    (edge : ∀ i, ∀ q∈Q, ∀ r∈Q, q∣r+1 → (q∈T i ↔ r∈T i)) :
    ∀ q∈Q, ∃! i, q∈T i := by
  classical
  intro q hq
  by_contra bad
  let Z := Q.filter (fun x => ¬∃! i, x∈T i)
  have hZ : Z.Nonempty := ⟨q,mem_filter.mpr ⟨hq,bad⟩⟩
  let m := Z.max' hZ
  obtain ⟨hmQ,hm⟩ := mem_filter.mp (Z.max'_mem hZ)
  change ¬∃! i,m∈T i at hm
  rcases up m hmQ with hs | ⟨r,hr,hd,hmr⟩
  · exact hm (root m hmQ hs)
  have hgood : ∃! i,r∈T i := by
    by_contra hn
    have hrZ : r∈Z := mem_filter.mpr ⟨hr,hn⟩
    exact (not_le_of_gt hmr) (Z.le_max' r hrZ)
  obtain ⟨i,hi,uniq⟩ := hgood
  exact hm ⟨i,(edge i m hmQ r hr hd).mpr hi,
    fun j hj => uniq j ((edge j m hmQ r hr hd).mp hj)⟩

private theorem grouped {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3)
    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q))
    (C : Fin 2 → ℕ) (src : 3*∏ i,C i=2^a+1) :
    ∃ T : Fin 2 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) := by
  classical
  let S := 2^a+1
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣6561 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=8) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,_,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 2) : C i∣S := by
    change C i∣2^a+1
    rw [←src]
    exact (dvd_prod_of_mem C (mem_univ i)).mul_left 3
  have groups (i : Fin 2) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*6561*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^13 at hh
        exact False.elim ((hQ q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).mp
          ((hQ q hq).1.dvd_of_dvd_pow hh)))
    · obtain ⟨r,hr,hd⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp h
      have h2 := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ r hr).1 (hQ r hr).2.1 hd
      have := (hQ q hq).1.two_le
      exact Or.inr ⟨r,hr,hd,by omega⟩
  have ru (q : ℕ) (hq : q∈Q) (hs : q∣S) : ∃! i, q∈T i := by
    obtain ⟨i,hi,hu⟩ := unique_root C src (hQ q hq).1 (hQ q hq).2.2 hs
      (sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2))
    exact ⟨i,(rootT i q hq hs).mpr hi,fun j hj => hu j ((rootT j q hq hs).mp hj)⟩
  refine ⟨T,sub,membership_partition T parent ru (fun i q hq => edgeT i q hq),?_,?_,qU⟩
  · intro i
    let X := C i * ∏ q∈T i,(q+1)
    have hC : 0<C i := Nat.pos_of_dvd_of_pos (hcs i) (show 0<S by dsimp [S]; positivity)
    have hX : X≠0 := (Nat.mul_pos hC (Finset.prod_pos fun q _ => by omega)).ne'
    have supp := fun q pr h2 h3 => component_primes (hcs i) (sub i)
      (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
      (rootT i) (edgeT i) (inc i) (q:=q) pr h2 h3
    have hsub : X∣(2^a+1)*8192*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨8192,by change (2^a+1)*8192*(∏ q∈Q,(q+1))=((2^a+1)*(∏ q∈Q,(q+1)))*8192; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp

end E11TwoForest

namespace E11TwoForest

open Finset

private theorem split_product {Q : Finset ℕ} {T : Fin 2 → Finset ℕ}
    (sub : ∀ i,T i ⊆ Q) (part : ∀ q∈Q, ∃! i,q∈T i) (f : ℕ → ℕ) :
    (∏ i, ∏ q∈T i,f q) = ∏ q∈Q,f q := by
  classical
  let color (q : ℕ) := if h : q∈Q then (part q h).choose else (0:Fin 2)
  have hc (q : ℕ) (hq : q∈Q) : q∈T (color q) := by simpa [color,hq] using (part q hq).choose_spec.1
  have fiber (i : Fin 2) : T i=Q.filter (fun q => color q=i) := by
    ext q
    constructor
    · intro hq
      have hQ := sub i hq
      exact mem_filter.mpr ⟨hQ,(part q hQ).unique (hc q hQ) hq⟩
    · intro h
      obtain ⟨hQ,e⟩ := mem_filter.mp h
      exact e ▸ hc q hQ
  simp_rw [fiber]
  exact Finset.prod_fiberwise_of_maps_to (g:=color) (t:=univ) (fun q _ => mem_univ _) f

private theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp

private theorem val_mul {x y : ℕ} (h : 0<x) (k : 0<y) (p : ℕ) :
    (x*y).factorization p=x.factorization p+y.factorization p := by
  rw [Nat.factorization_mul h.ne' k.ne',Finsupp.add_apply]

private theorem budgets {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (X : Fin 2 → ℕ) (hX : ∀i,0<X i)
    (E : 3*(∏i,X i)*8192=2^(a+1)*6561*(∏q∈Q,q)) :
    (∑i,(X i).factorization 2)+12=a ∧ (∑i,(X i).factorization 3)+1=8 := by
  have hpx : 0<∏i,X i := Finset.prod_pos fun i _ => hX i
  have hpq : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have vals (p : ℕ) (pr : p.Prime) (exclude : ∀q∈Q,q≠p) :
      (3:ℕ).factorization p+(∑i,(X i).factorization p)+(8192:ℕ).factorization p =
        (a+1)*(2:ℕ).factorization p+(6561:ℕ).factorization p := by
    have hz : (∏q∈Q,q).factorization p=0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun d => exclude q hq ((Nat.prime_dvd_prime_iff_eq pr (hQ q hq).1).mp d).symm)
    have pv : (2^(a+1)).factorization p=(a+1)*(2:ℕ).factorization p := by
      simp [Nat.factorization_pow]
    have h := congrArg (fun x : ℕ => x.factorization p) E
    change (3*(∏i,X i)*8192).factorization p=(2^(a+1)*6561*(∏q∈Q,q)).factorization p at h
    rw [val_mul (by positivity) (by decide) p, val_mul (by decide) hpx p,
      val_mul (by positivity) hpq p, val_mul (by positivity) (by decide) p, hz,add_zero,pv,
      Nat.factorization_prod_apply (fun i _ => (hX i).ne')] at h
    exact h
  have htwo := vals 2 Nat.prime_two (fun q hq => (hQ q hq).2.1)
  have hthree := vals 3 Nat.prime_three (fun q hq => (hQ q hq).2.2)
  rw [show (3:ℕ).factorization 2=0 by decide +kernel, show (8192:ℕ).factorization 2=13 by decide +kernel,
    show (2:ℕ).factorization 2=1 by decide +kernel, show (6561:ℕ).factorization 2=0 by decide +kernel] at htwo
  rw [show (3:ℕ).factorization 3=1 by decide +kernel, show (8192:ℕ).factorization 3=0 by decide +kernel,
    show (2:ℕ).factorization 3=0 by decide +kernel, show (6561:ℕ).factorization 3=8 by decide +kernel] at hthree
  omega

private theorem abundance_lt_two {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime)
    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q)) :
    (∏ q∈Q,(1+1/(q:ℚ)))<2 := by
  have hp : 0<∏ q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).pos
  rw [abundance hQ]
  apply (div_lt_iff₀ (by exact_mod_cast hp)).mpr
  suffices hn : (∏ q∈Q,(q+1)) < 2*(∏ q∈Q,q) by exact_mod_cast hn
  by_contra! h
  have small : 2^(a+1)*6561 < (2^a+1)*8192*2 := by rw [pow_succ]; omega
  have hlt := Nat.mul_lt_mul_of_pos_right small hp
  have hle := Nat.mul_le_mul_left ((2^a+1)*8192) h
  rw [E] at hle
  nlinarith only [hlt,hle]


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq prime_dvd_prime_pow)
theorem data {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ q≠3)

    (E : (2^a+1)*8192*(∏ q∈Q,(q+1))=2^(a+1)*6561*(∏ q∈Q,q))
    (C d : Fin 2 → ℕ) (F : Fin 2 → ℚ)
    (src : 3*(∏i,C i)=2^a+1) (degree : (∑i,d i)=a)
    (head : (C 0:ℚ)*3=F 0*(2:ℚ)^(d 0))
    (subsequent : ∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i)) (upper : ∀i,32/33≤F i)
    (tail : ∀i,i≠0 → F i≤1 ∧ ∃ b u : ℕ, Odd b ∧ 3≤b ∧ 2≤u ∧
      1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
 :
    ∃ (T : Fin 2→Finset ℕ) (v : Fin 2→ℕ),
      (∀i,T i⊆Q) ∧ (∀q∈Q,∃!i,q∈T i) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧
      (∀i,∀p∈T i,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      (∑i,v i)=8 ∧
      (∀i,(∑q∈T i,(q+1).factorization 3)+(if i=0 then 1 else 0)≤v i) ∧
      (∀i,1≤E5RemainderLeaves.abundance (T i) ∧ E5RemainderLeaves.abundance (T i)<2) ∧
      (∀i,let X:=E5RemainderLeaves.abundance (T i)*F i
        (v i=1 ∧ X=3/2) ∨ (v i=7 ∧ X=2187/2048) ∨ (v i=2 ∧ X=9/8) ∨
        (v i=6 ∧ X=729/512) ∨ (v i=4 ∧ X=81/64)) := by
  classical
  obtain ⟨T,sub,part,fac,closed,unique⟩ := grouped hQ E C src
  let X (i : Fin 2) := C i * ∏ q∈T i,(q+1)
  let t (i : Fin 2) := (X i).factorization 2
  let g (i : Fin 2) := (X i).factorization 3
  let v (i : Fin 2) := g i + if i=0 then 1 else 0
  let A (i : Fin 2) : ℚ := ∏ q∈T i,(1+1/(q:ℚ))
  have cpos (i : Fin 2) : 0<C i := by
    have h : C i∣2^a+1 := by rw [←src]; exact (dvd_prod_of_mem C (mem_univ i)).mul_left 3
    exact Nat.pos_of_dvd_of_pos h (by positivity)
  have xpos (i : Fin 2) : 0<X i :=
    Nat.mul_pos (cpos i) (Finset.prod_pos fun q _ => by omega)
  have ef : 3*(∏i,X i)*8192=2^(a+1)*6561*(∏q∈Q,q) := by
    have hc : (∏i,X i)=(∏i,C i)*(∏q∈Q,(q+1)) := by
      simp only [X,Finset.prod_mul_distrib,split_product sub part]
    calc _ = (3*∏i,C i)*8192*(∏q∈Q,(q+1)) := by rw [hc]; ring
         _ = _ := by rw [src,E]
  obtain ⟨sum2,sum3⟩ := budgets hQ X xpos ef
  have sumv : (∑i,v i)=8 := by
    simp only [v,Finset.sum_add_distrib]
    simpa [g] using sum3
  have sumd : (∑i,t i)+12=∑i,d i := by rw [degree]; exact sum2
  have one (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
  have hA (i : Fin 2) : 1≤A i := Finset.one_le_prod (fun q _ => one q)
  have hAl (i : Fin 2) : A i<2 :=
    (Finset.prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => 1+1/(q:ℚ)) (sub i)
      (fun q _ => by positivity) (fun q _ _ => one q)).trans_lt
        (abundance_lt_two (fun q hq => (hQ q hq).1) E)
  have raw (i : Fin 2) : A i*(C i:ℚ)=3^(g i)*(2:ℚ)^(t i) := by
    have hp : 0<∏q∈T i,q := Finset.prod_pos (fun q hq => (hQ q (sub i hq)).1.pos)
    have he : (C i:ℚ)*((∏q∈T i,(q+1) : ℕ):ℚ) =
        (2:ℚ)^(t i)*3^(g i)*((∏q∈T i,q : ℕ):ℚ) := by exact_mod_cast fac i
    change (∏q∈T i,(1+1/(q:ℚ)))*(C i:ℚ)=_
    rw [abundance (fun q hq => (hQ q (sub i hq)).1)]
    field_simp
    nlinarith only [he]
  have value (i : Fin 2) : A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i) := by
    by_cases h : i=0
    · subst i
      rw [mul_assoc,←head,show v 0=g 0+1 by simp [v],pow_succ]
      nlinarith only [raw 0]
    · rw [mul_assoc,←subsequent i h,show v i=g i by simp [v,h],raw i]
  have positive (i : Fin 2) : 1≤v i := by
    by_cases hi : i=0
    · subst i; simp [v]
    obtain ⟨hF,b,u,hbo,hb,hu,he⟩ := tail i hi
    by_contra! hn
    have hz : (X i).factorization 3=0 := by simpa [v,g,hi] using (show v i=0 by omega)
    have hclosed : ∀p∈T i,∀q,q.Prime → q≠2 → q∣p+1 → q∈T i := by
      intro p hp q pr h2 hdiv
      by_cases h3 : q=3
      · subst q
        have hd : 3∣X i :=
          (hdiv.trans (dvd_prod_of_mem (fun q : ℕ => q+1) hp)).mul_left (C i)
        have hbad := Nat.prime_three.factorization_pos_of_dvd (xpos i).ne' hd
        omega
      · exact closed i p hp q pr h2 h3 hdiv
    have obs : A i ≠ 1/F i := by
      rw [he]
      exact ForestMersenneTail.no_zero_forest hbo hb hu (T i)
        (fun q hq => ⟨(hQ q (sub i hq)).1,(hQ q (sub i hq)).2.1⟩) hclosed
        (fun q hq p hp r hr => unique q (sub i hq) p (sub i hp) r (sub i hr))
    exact (not_le_of_gt hn) (FourGeometricBlocks.positive_charge (hA i) (hAl i)
      (by linarith [upper i]) hF (value i) obs)
  have squares (i : Fin 2) (p : ℕ) (hp : p∈T i) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (q3 : q≠3)
      (_ : q∣p+1) : ¬q^2∣p+1 := by
    intro bad
    have off : q∉({3}:Finset ℕ) := by simpa using q3
    have bk : ∀r, r.Prime → r∣6561 → r∈({3}:Finset ℕ) :=
      prime_dvd_prime_pow (e:=8) Nat.prime_three
    have pair (r : ℕ) (hr : r∈Q) := And.intro (hQ r hr).1 (hQ r hr).2.1
    have dv := (show q*q∣p+1 by simpa [pow_two] using bad).trans
      (dvd_prod_of_mem (fun q : ℕ => q+1) (sub i hp))
    exact S_sq pair bk E pr q2 off (dv.mul_left _)
  have actual (i : Fin 2) : A i=E5RemainderLeaves.abundance (T i) := by
    apply Finset.prod_congr rfl
    intro q hq
    have nz : (q:ℚ)≠0 := by exact_mod_cast (hQ q (sub i hq)).1.ne_zero
    field_simp
  have scalar := E11TwoScalar.two_blocks v t d A F positive sumv sumd hA upper value
  refine ⟨T,v,sub,part,closed,unique,squares,sumv,?_,?_,?_⟩
  · intro i
    have pp : (∏q∈T i,(q+1))≠0 := (Finset.prod_pos (fun q _ => by omega)).ne'
    change (∑q∈T i,(q+1).factorization 3)+(if i=0 then 1 else 0)≤(X i).factorization 3+_
    dsimp only [X]
    rw [Nat.factorization_mul (cpos i).ne' pp,Finsupp.add_apply,
      Nat.factorization_prod_apply (fun q _ => by omega)]
    omega
  · intro i; rw [←actual]; exact ⟨hA i,hAl i⟩
  · intro i; rw [←actual]; exact scalar i

end E11TwoForest

namespace E11Multiplicity


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)

theorem stripped_separated (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) :
    ∃ Q : Finset ℕ, (∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3) ∧ 5∈Q ∧ 11∈Q ∧ Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ) ∧
      (2^(padicValNat 2 n)+1)*8192*(∏q∈Q,(q+1))=
        2^(padicValNat 2 n+1)*6561*(∏q∈Q,q) := by
  classical
  have nz : n≠0 := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr h2 h3
    have pr := Nat.prime_of_mem_primeFactors hr
    have hp := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬2≤n.factorization r := fun hh =>
      h3 ((repeated r).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization nz).mpr hh⟩)
    omega
  have h3n : 3∣n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,nz⟩
  obtain ⟨hP,E⟩ := kernel_balance_one perfect h3pf (by decide) simple
  rw [eleven,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  have hP3 : 3∉P := by simp [P]
  have hp5 : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,five,nz⟩
  have h5P : 5∈P := by simp [P,hp5]
  have kernel : ∀q : ℕ,q.Prime → q∣3^11 → q∈({3}:Finset ℕ) := prime_dvd_prime_pow Nat.prime_three
  obtain ⟨child,_,_,_,_,_,seed,_⟩ := facts hP kernel E
  have fixed := E1052Strip.forced_fixed child seed
  have stripped := E1052Strip.strip_eleven fixed E
  let Q := P \ {7,17,67,83,331,661}
  have h11 := E1052ElevenForced.eleven_in_simple_primes hP hP3 odd E
  refine ⟨Q,?_,?_,?_,?_,stripped⟩
  · intro q hq
    have pm : q∈P := (mem_sdiff.mp hq).1
    exact ⟨(hP q pm).1,(hP q pm).2,fun h => hP3 (h ▸ pm)⟩
  · exact mem_sdiff.mpr ⟨h5P,by decide⟩
  · exact mem_sdiff.mpr ⟨h11,by decide⟩

  · apply Finset.disjoint_left.mpr
    intro q hq hd
    rcases Finset.mem_insert.mp hd with eq|other
    · subst q; exact hP3 (Finset.mem_sdiff.mp hq).1
    · exact (Finset.mem_sdiff.mp hq).2 other

end E11Multiplicity

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime tail_bound)
theorem one_slot_remainder {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (budget : (∑p∈Q\K,(p+1).factorization 3)≤1)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈insert 3 K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈insert 3 K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      abundance Q ≤ abundance K*((∏p∈H,cap p)*(∏p∈M,cap p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈insert 3 K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,cap p := by
    apply path_bound g cap R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈insert 3 K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    exact (hg p).2.1 he q pr q2 hd
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq dp dr
    rcases mem_insert.mp hq with eq|hk
    · subst q
      by_contra different
      let v (x : ℕ) := (x+1).factorization 3
      have hcost := sum_erase_add R v (hH hr)
      have low := single_le_sum (f:=v) (fun x _ => Nat.zero_le (v x))
        (mem_erase.mpr ⟨different,hH hp⟩ : p∈R.erase r)
      have one : 0<v p := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
      have two : 0<v r := Nat.prime_three.factorization_pos_of_dvd (by omega : r+1≠0) dr
      change (∑x∈R,v x)≤1 at budget
      omega
    · exact unique q (sub hk) p (rQ (hH hp)) r (rQ (hH hr)) dp dr
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : abundance R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,cap p)*(∏p∈M,cap p)=∏p∈L,cap p := prod_filter_mul_prod_filter_not _ _ _
    have mult : abundance R*abundance K=abundance Q := prod_sdiff sub
    rw [←mult,mul_comm (abundance R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)


theorem one_slot_upper {Q K D J : Finset ℕ} {hi : ℚ} (f : ℕ → ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (budget : (∑p∈Q\K,(p+1).factorization 3)≤1)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : abundance Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈insert 3 (roots K),2≤f k ∧ f k≤2^30)
    (mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p))
    (cert : ∀W∈(insert 3 (roots K)).powerset, ∀ wn : W.Nonempty, ∀e : Fin 32,
      let p := 2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨
        ¬p.Prime) :
    abundance Q ≤ abundance K*((∏q∈insert 3 (roots K),cap (f q))*((∏p∈J,cap p)*(536870912/536870908))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := one_slot_remainder sub valid budget closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ abundance K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  have resp (p : ℕ) (hp : p∈H) :
      ∃q∈insert 3 (roots K),q∣p+1 ∧ f q≤p := by
    obtain ⟨q,hq,qd⟩ := (support p hp).1
    have r := subH hp
    have pq := (mem_sdiff.mp r).1
    have vu:=valid p pq
    let W := (p+1).primeFactors.erase 2
    have key : q.Prime ∧ q≠2 := by
      rcases mem_insert.mp hq with rfl|hk
      · exact ⟨Nat.prime_three,by decide⟩
      · exact ⟨(valid q (sub hk)).1,(valid q (sub hk)).2.1⟩
    have wmem : q∈W := mem_erase.mpr ⟨key.2,
      Nat.mem_primeFactors.mpr ⟨key.1,qd,by omega⟩⟩
    have wn : W.Nonempty := ⟨q,wmem⟩
    have subW : W⊆insert 3 (roots K) := by
      intro x hx
      obtain ⟨hne,hf⟩:=mem_erase.mp hx
      have d:=Nat.dvd_of_mem_primeFactors hf
      rcases mem_insert.mp ((support p hp).2 x (Nat.prime_of_mem_primeFactors hf) hne d) with eq|hk
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hk,unused p hp x hk d⟩)
    have form := powers_form vu.1 vu.2.1 (fun u pu u2 ud => by
      by_cases h3:u=3
      · subst u
        intro twice
        have x := single_le_sum (f:=fun y : ℕ => (y+1).factorization 3)
          (fun y _ => Nat.zero_le _) r
        have y := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : p+1≠0)).1 twice
        omega
      · exact square p pq u pu u2 h3 ud)
    change p+1=2^(p+1).factorization 2*(∏q∈W,q) at form
    have mk := W.min'_mem wn
    have fr := sizes _ (subW mk)
    refine ⟨_,subW mk,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mk),?_⟩
    by_contra! lt
    have prodPositive : 0<∏q∈W,q := prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos)
    have bpow := Nat.mul_le_mul_left (2^(p+1).factorization 2) (show 1≤∏q∈W,q by omega)
    simp only [Nat.mul_one] at bpow
    have ep : (p+1).factorization 2<32 := by
      by_contra! hh
      have z := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have res := cert W (mem_powerset.mpr subW) wn ⟨_,ep⟩
    change f (W.min' wn)≤2^(p+1).factorization 2*(∏q∈W,q)-1 ∨ _ at res
    have eq : 2^(p+1).factorization 2*(∏q∈W,q)-1=p := by omega
    simp only [eq] at res
    have rem := ok p r
    rcases res with v|v|v|v|v
    · omega
    · exact rem.1 v
    · exact rem.2.1 v
    · exact (not_lt_of_ge rem.2.2) v
    · exact v vu.1
  choose! g gr gd ge using resp
  have inj : Set.InjOn g ↑H := by
    intro x hx y hy eq
    have included : g x∈insert 3 K := by
      rcases mem_insert.mp (gr x hx) with e|hr
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert_of_mem (mem_filter.mp hr).1
    exact uniq x hx y hy (g x) included (gd x hx) (eq ▸ gd y hy)
  have im : H.image g⊆insert 3 (roots K) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
    exact gr p hp
  have hpBound : (∏p∈H,cap p)≤∏q∈insert 3 (roots K),cap (f q) := by
    calc _ ≤ ∏p∈H,cap (f (g p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p hp).two_le))
          (fun p hp => cap_anti (sizes _ (gr p hp)).1 (ge p hp))
      _ = ∏x∈H.image g,cap (f x) := (prod_image (f:=fun x : ℕ => cap (f x)) inj).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le im
         (fun _ hx => zero_le_one.trans (one_cap (sizes _ (im hx)).1)) (fun _ hx _ => one_cap (sizes _ hx).1)
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=cap) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,cap p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,cap p)*(∏p∈V,cap p)=∏p∈M,cap p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,cap p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤∏p∈insert 3 (roots K),cap (f p) := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (sizes p hp).1))
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))


end E5RemainderLeaves

namespace E1052ElevenForced
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/- A component this close to nine eighths, with at most two ordinary
ternary unit and with the four specified small primes absent, must contain 23. -/
theorem twenty_three_near_nine_two {Q : Finset ℕ}
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r)
    (absent : Disjoint Q ({3,5,7,11,17}:Finset ℕ))
    (cost : (∑q∈Q,(q+1).factorization 3)≤2)
    (lo : 9/8-1/(2:ℚ)^50≤E5RemainderLeaves.abundance Q) : 23∈Q := by
  classical
  by_contra n23
  have notQ {p : ℕ} (h : p∈({3,5,7,11,17}:Finset ℕ)) : p∉Q :=
    fun hm => disjoint_left.mp absent hm h
  have hb (p : ℕ) (h : p∈Q) : 1+1/(p:ℚ)≤weight p ∧ weight p≤cap p :=
    weight_bounds (valid p h).1 (valid p h).2.2 (fun e => notQ (by decide : 7∈({3,5,7,11,17}:Finset ℕ)) (e ▸ h))
  have off7 (p : ℕ) (h : p∈Q) : p≠7 := fun e => notQ (by decide) (e ▸ h)
  obtain ⟨L,sub,leaf,path⟩ := E1052FiveLeaves.component_frontier weight
    (fun p h => ⟨(valid p h).1,(valid p h).2.1⟩) closed unique hb
    (fun p hp q hq hd _diff => weight_step (valid p hp).1 (valid p hp).2.2 (off7 p hp)
      (valid q hq).2.2 (off7 q hq) hd _diff)
  let T := L.filter (fun p => 3∣p+1)
  let M := L.filter (fun p => ¬3∣p+1)
  have subT : T⊆Q := (filter_subset _ _).trans sub
  have mform {p : ℕ} (h : p∈M) : ∃e,p+1=2^e := by
    obtain ⟨hL,hn⟩ := mem_filter.mp h
    exact two_pow_of_no_odd_prime (fun c pc c2 hd => hn ((leaf p hL c pc c2 hd) ▸ hd))
  have mers := mersenne_bound weight M (fun p h => (valid p (sub (mem_filter.mp h).1)).1)
    (fun _ h => mform h) (fun p h => ⟨(by positivity : (0:ℚ)<1+1/(p:ℚ)).trans_le
      (hb p (sub (mem_filter.mp h).1)).1,(hb p (sub (mem_filter.mp h).1)).2⟩)
    (by norm_num [weight])
  have large {p : ℕ} (h : p∈T) : 47≤p := by
    by_contra! little
    have t : ∀k : Fin 47,k.val.Prime → k.val≠2 → k.val≠5 → k.val≠11 →
        k.val≠17 → k.val≠23 → 3∣k.val+1 → k.val=29 ∨ k.val=41 := by decide +kernel
    have hm := subT h
    have off {w : ℕ} (hw : w∉Q) : p≠w := fun e => hw (e ▸ hm)
    have bound := t ⟨p,little⟩ (valid p hm).1 (valid p hm).2.1
      (off (w:=5) (notQ (by decide))) (off (w:=11) (notQ (by decide)))
      (off (w:=17) (notQ (by decide))) (off (w:=23) n23) (mem_filter.mp h).2
    change p=29 ∨ p=41 at bound
    rcases bound with rfl|rfl
    · exact notQ (by decide : 5∈({3,5,7,11,17}:Finset ℕ)) (closed 29 hm 5 (by decide) (by decide) (by decide) (by decide))
    · exact notQ (by decide : 7∈({3,5,7,11,17}:Finset ℕ)) (closed 41 hm 7 (by decide) (by decide) (by decide) (by decide))
  let v (p : ℕ) := (p+1).factorization 3
  have one (p : ℕ) (h : p∈T) : 1≤v p :=
    Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (mem_filter.mp h).2
  have sum : (∑p∈T,v p)≤2 :=
    (sum_le_sum_of_subset_of_nonneg subT (fun _ _ _ => Nat.zero_le _)).trans cost
  have cardBound (U : Finset ℕ) (incl : U⊆T) : U.card≤∑p∈U,v p := by
    calc _ = ∑_∈U,(1:ℕ) := by simp
         _ ≤ _ := sum_le_sum (fun p hp => one p (incl hp))
  have two : T.card≤2 := (cardBound T (by rfl)).trans sum
  have pos (p : ℕ) (h : p∈T) : 0≤weight p :=
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (hb p (subT h)).1
  have bySize (U : Finset ℕ) (inc : U⊆T) (c : ℚ) (k : ℕ)
      (sz : U.card≤k) (hc : 1≤c) (all : ∀p∈U,weight p≤c) : (∏p∈U,weight p)≤c^k := by
    calc _ ≤ ∏_∈U,c := prod_le_prod (fun p h => pos p (inc h)) all
         _ = c^U.card := by simp
         _ ≤ _ := pow_le_pow_right₀ hc sz
  have coarse (p : ℕ) (h : p∈T) : weight p≤24/23 :=
    (hb p (subT h)).2.trans ((cap_mono (by decide) (large h)).trans (by norm_num [cap]))
  have mixed : (∏p∈T,weight p)≤(24/23)*(96/95) := by
    by_cases oneLeaf : T.card≤1
    · exact (bySize T (by rfl) (24/23) 1 oneLeaf (by norm_num) coarse).trans (by norm_num)
    have each (p : ℕ) (hp : p∈T) : v p=1 := by
      have x := sum_erase_add T v hp
      have y := cardBound (T.erase p) (erase_subset p T)
      have z := card_erase_of_mem hp
      have w := one p hp
      omega
    have fine (p : ℕ) (hp : p∈T) (off : p≠47) : weight p≤96/95 := by
      have big : 191≤p := by
        by_contra! lt
        have test : ∀j : Fin 191,47≤j.val → j.val≠47 → j.val.Prime →
            (j.val+1).factorization 3=1 →
            (∀q∈(j.val+1).primeFactors,q=2 ∨ q=3) → False := by decide +kernel
        apply test ⟨p,lt⟩ (large hp) off (valid p (subT hp)).1 (each p hp)
        intro q hq
        by_cases isTwo : q=2
        · exact Or.inl isTwo
        · exact Or.inr (leaf p (mem_filter.mp hp).1 q (Nat.prime_of_mem_primeFactors hq)
            isTwo (Nat.dvd_of_mem_primeFactors hq))
      exact (hb p (subT hp)).2.trans ((cap_mono (by decide) big).trans (by norm_num [cap]))
    by_cases has : 47∈T
    · have sz : (T.erase 47).card≤1 := by
        have e := card_erase_of_mem has
        omega
      have tail := bySize (T.erase 47) (erase_subset 47 T) (96/95) 1 sz (by norm_num)
        (fun p hp => fine p (mem_erase.mp hp).2 (mem_erase.mp hp).1)
      rw [pow_one] at tail
      rw [←mul_prod_erase T weight has]
      exact mul_le_mul (coarse 47 has) tail (prod_nonneg (fun p hp => pos p (mem_erase.mp hp).2))
        (by norm_num)
    · exact (bySize T (by rfl) (96/95) 2 two (by norm_num)
        (fun p hp => fine p hp (fun e => has (e ▸ hp)))).trans (by norm_num)
  have split : (∏p∈T,weight p)*(∏p∈M,weight p)=∏p∈L,weight p :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [←split] at path
  have pos : 0≤∏p∈M,weight p := prod_nonneg (fun p h =>
    (by positivity : (0:ℚ)≤1+1/(p:ℚ)).trans (hb p (sub (mem_filter.mp h).1)).1)
  have total := path.trans (mul_le_mul mixed mers pos (by norm_num))
  exact (not_lt_of_ge lo) (total.trans_lt (by norm_num [weight,cap]))

end E1052ElevenForced

namespace E11SquareTwoFinite
open Finset E5RemainderLeaves
private def upperLimit : ℚ := 9/8+1/(2:ℚ)^50

structure Inputs (Q : Finset ℕ) : Prop where
  valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3
  cost : (∑p∈Q,(p+1).factorization 3)≤2
  closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q
  unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r
  square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  lower : (9/8-1/(2:ℚ)^50)≤abundance Q
  high : abundance Q≤upperLimit

private theorem remaining {Q K : Finset ℕ} {u : ℕ}
    (sub : K⊆Q) (cost : (∑p∈Q,(p+1).factorization 3)≤2)
    (used : (∑p∈K,(p+1).factorization 3)=u) :
    (∑p∈Q\K,(p+1).factorization 3)≤2-u := by
  have eq : (∑p∈Q\K,(p+1).factorization 3)+(∑p∈K,(p+1).factorization 3)=∑p∈Q,(p+1).factorization 3 :=
    sum_sdiff sub
  omega

private theorem no_payers {Q K : Finset ℕ}
    (cost : (∑p∈Q\K,(p+1).factorization 3)≤0) :
    ∀p∈Q,3∣p+1 → p∈K := by
  intro p hp pay
  by_contra out
  have hi := single_le_sum (f:=fun k : ℕ => (k+1).factorization 3) (fun k _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨hp,out⟩ : p∈Q\K)
  have one := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) pay
  omega

private theorem fastCert {B K D : Finset ℕ} {hi : ℚ} {f : ℕ→ℕ} (last : ℕ→Prop)
    (z : ℕ) (zpos : 0<z) (atZ : hi<abundance K*(((z:ℚ)+1)/z))
    (cover : ∀ W∈B.powerset,∀ wn : W.Nonempty,∀ e : Fin 32,
      let p:=2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ last p) :
    ∀ W∈B.powerset,∀ wn : W.Nonempty,∀ e : Fin 32,
      let p:=2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨ last p := by
  intro W hw wn e
  let p:=2^e.val*(∏q∈W,q)-1
  rcases cover W hw wn e with a|a|a|a|a
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inl a))
  · apply Or.inr (Or.inr (Or.inr (Or.inl (atZ.trans_le ?_))))
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
    have hz : (0:ℚ)<z := by exact_mod_cast zpos
    have hp : (0:ℚ)<p := by exact_mod_cast a.1
    apply (div_le_div_iff₀ hz hp).2
    have h : (p:ℚ)≤z := by exact_mod_cast a.2
    change ((z:ℚ)+1)*p≤((p:ℚ)+1)*z
    nlinarith only [h]
  · exact Or.inr (Or.inr (Or.inr (Or.inr a)))

private theorem small_factor_cert {B K D : Finset ℕ} {f : ℕ→ℕ} {z : ℕ}
    (last : ℕ→Prop) (factorSet : Finset ℕ) (notprime : ∀p : ℕ,¬p.Prime → last p)
    (cover : ∀W∈B.powerset,∀wn : W.Nonempty,∀e : Fin 32,
       let p:=2^e.val*(∏q∈W,q)-1
       f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨
          ∃d∈factorSet,1<d ∧ d<p ∧ d∣p) :
    ∀W∈B.powerset,∀wn : W.Nonempty,∀e : Fin 32,
       let p:=2^e.val*(∏q∈W,q)-1
       f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ last p := by
  intro W hw wn e
  rcases cover W hw wn e with a|a|a|a|⟨d,_,above,below,dvd⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr (Or.inl a))
  · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
  · apply Or.inr (Or.inr (Or.inr (Or.inr (notprime _ ?_))))
    intro hp
    rcases (Nat.dvd_prime hp).mp dvd with e|e <;> omega


private theorem L1 {Q K D : Finset ℕ} (v : Inputs Q) (J fc : Finset ℕ) (z : ℕ) (f : ℕ → ℕ)
    (ok : (∑ p ∈ K, (p + 1).factorization 3) = 1 ∧
      (∀ p ∈ J, 2 ≤ p) ∧ (∀ q ∈ insert 3 (roots K), 2 ≤ f q ∧ f q ≤ 2^30) ∧
      (∀ p ∈ smallMersenne, p ∈ K ∨ p ∈ D ∨ p ∈ J ∨ upperLimit < abundance K * (((p : ℚ) + 1) / p)) ∧
      0 < z ∧ upperLimit < abundance K * (((z : ℚ) + 1) / z) ∧
      (∀ W ∈ (insert 3 (roots K)).powerset, ∀ wn : W.Nonempty, ∀ e : Fin 32,
        let p := 2^e.val * (∏ q ∈ W, q) - 1
        f (W.min' wn) ≤ p ∨ p ∈ K ∨ p ∈ D ∨ (0 < p ∧ p ≤ z) ∨ ∃ d ∈ fc, 1 < d ∧ d < p ∧ d ∣ p) ∧
      abundance K * ((∏ q ∈ insert 3 (roots K), cap (f q)) * ((∏ p ∈ J, cap p) * (536870912 / 536870908))) < 9/8 - 1/(2:ℚ)^50 := by decide +kernel) :
    Bad Q K D := by
  intro ban sub
  rcases ok with ⟨u, jpos, sz, ms, zp, atZ, cov, gap⟩
  have bounded := E5RemainderLeaves.one_slot_upper (K:=K) (D:=D) (J:=J) f sub ban v.valid
    (remaining sub v.cost u) v.closed v.unique v.square v.high jpos sz ms
    (fastCert (fun p : ℕ => ¬p.Prime) z zp atZ (small_factor_cert (fun p : ℕ => ¬p.Prime) fc (fun _ h => h) cov))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt gap)

private theorem L0 {Q K D : Finset ℕ} (v : Inputs Q) (J fc : Finset ℕ) (z : ℕ) (f : ℕ → ℕ)
    (ok : (∑ p ∈ K, (p + 1).factorization 3) = 2 ∧
      (∀ p ∈ J, 2 ≤ p) ∧ (∀ q ∈ roots K, 2 ≤ f q ∧ f q ≤ 2^30) ∧
      (∀ p ∈ smallMersenne, p ∈ K ∨ p ∈ D ∨ p ∈ J ∨ upperLimit < abundance K * (((p : ℚ) + 1) / p)) ∧
      0 < z ∧ upperLimit < abundance K * (((z : ℚ) + 1) / z) ∧
      (∀ W ∈ (roots K).powerset, ∀ wn : W.Nonempty, ∀ e : Fin 32,
        let p := 2^e.val * (∏ q ∈ W, q) - 1
        f (W.min' wn) ≤ p ∨ p ∈ K ∨ p ∈ D ∨ (0 < p ∧ p ≤ z) ∨ ∃ d ∈ fc, 1 < d ∧ d < p ∧ d ∣ p) ∧
      abundance K * ((∏ q ∈ roots K, cap (f q)) * ((∏ p ∈ J, cap p) * (536870912 / 536870908))) < 9/8 - 1/(2:ℚ)^50 := by decide +kernel) :
    Bad Q K D := by
  intro ban sub
  rcases ok with ⟨u, jpos, sz, ms, zp, atZ, cov, gap⟩
  have bounded := E5RemainderLeaves.finite_upper (K:=K) (D:=D) (J:=J) f sub ban v.valid
    (no_payers (remaining sub v.cost u)) v.closed v.unique v.square v.high jpos sz ms
    (fastCert (fun p : ℕ => p % 3 ≠ 1 ∨ ¬p.Prime) z zp atZ (small_factor_cert (fun p : ℕ => p % 3 ≠ 1 ∨ ¬p.Prime) fc (fun _ h => Or.inr h) cov))
  exact (not_lt_of_ge v.lower) (bounded.trans_lt gap)

theorem exclusion {Q : Finset ℕ} (v : Inputs Q) (h23 : 23∈Q)
    (ban : Disjoint Q ({3,5,7,11,17}:Finset ℕ)) : False := by
  have inc := singleton_subset_iff.mpr h23; revert ban inc; change Bad Q _ _
  exact br 31 (br 47 (br 61 (br 367 (br 487 (br 733 (br 131071 (br 137803 (L0 v j1 {2,3,5,11,23} 97970 (fun x => if x=487 then 939710 else if x=131071 then 939710 else if x=137803 then 939710 else 2)) (L0 v j1 {2,3,5,11,17,23} 57260 (fun x => if x=47 then 586439 else if x=487 then 586439 else if x=733 then 586439 else if x=131071 then 586439 else 2))) (L0 v j1 {2,3,5,17,23} 39850 (fun x => if x=47 then 137803 else if x=487 then 591925 else if x=733 then 591925 else 2))) (br 751 (L0 v j2 {3,5,7,97} 17316 (fun x => if x=367 then 155173 else if x=487 then 155173 else if x=751 then 155173 else 2)) (L0 v j3 {3,5,7,31} 719 (fun x => if x=47 then 5333 else if x=367 then 5333 else if x=487 then 5333 else 2)))) (br 733 (br 751 (br 1951 (br 6007 (br 15607 (br 499423 (L0 v j0 {2,3,5,7,1103} 1342618 (fun x => if x=733 then 8137115 else if x=6007 then 8137115 else if x=499423 then 8137115 else 2)) (br 524287 (L0 v j0 {2,3,5,7,59,1103} 1190800 (fun x => if x=733 then 8806261 else if x=6007 then 9913928 else if x=15607 then 9913928 else if x=524287 then 9913928 else 2)) (L0 v j0 {3,5,1103} 364016 (fun x => if x=733 then 2190045 else if x=6007 then 2190045 else if x=15607 then 2190045 else 2)))) (L0 v j2 {3,5,17,149} 14965 (fun x => if x=733 then 125687 else if x=1951 then 125687 else if x=6007 then 125687 else 2))) (br 8191 (br 15607 (L0 v j2 {3,5,7,17,97} 21218 (fun x => if x=733 then 293880 else if x=751 then 293880 else if x=8191 then 262111 else if x=15607 then 293880 else 2)) (br 16381 (L0 v j2 {3,5,7,17,97,149,181} 19937 (fun x => if x=733 then 260130 else if x=751 then 260130 else if x=1951 then 249727 else if x=16381 then 260130 else 2)) (L0 v j2 {3,5,7,149} 8992 (fun x => if x=733 then 86845 else if x=751 then 86845 else if x=1951 then 86845 else if x=8191 then 86845 else 2)))) (L0 v j2 {3,5,7,11} 4286 (fun x => if x=733 then 46486 else if x=751 then 46486 else if x=1951 then 15607 else 2)))) (L0 v j3 {3,5,11,19,37} 1340 (fun x => if x=61 then 26755 else if x=733 then 26755 else if x=751 then 6007 else 2))) (L0 v j3 {2,3,5,31} 481 (fun x => if x=47 then 5077 else if x=61 then 1951 else if x=733 then 5077 else 2))) (br 751 (L0 v j3 {2,3,5,19} 473 (fun x => if x=61 then 1951 else if x=367 then 4875 else if x=751 then 4875 else 2)) (L0 v j3 {2,3} 290 (fun x => if x=47 then 1889 else if x=61 then 1889 else if x=367 then 1889 else 2))))) (br 487 (br 751 (L0 v j3 {2,3,7,19} 359 (fun x => if x=23 then 1471 else if x=487 then 3461 else if x=751 then 3461 else 2)) (L0 v j3 {2,3,7} 242 (fun x => if x=23 then 1471 else if x=47 then 1609 else if x=487 then 1609 else 2))) (L0 v j3 {2,3,11} 161 (fun x => if x=23 then 1237 else if x=47 then 751 else if x=61 then 1237 else 2)))) (br 127 (L0 v j3 {2,3,7,11,13} 68 (fun x => if x=23 then 367 else if x=31 then 677 else if x=47 then 677 else if x=127 then 677 else 2)) (L0 v j3 {2,3,7,11,13} 44 (fun x => if x=23 then 271 else if x=31 then 271 else if x=47 then 271 else 2)))) (br 61 (br 127 (br 137 (L0 v j3 {2,3,11} 82 (fun x => if x=61 then 487 else if x=127 then 518 else if x=137 then 518 else 2)) (br 191 (L0 v j3 {2,3,7,11} 70 (fun x => if x=23 then 367 else if x=61 then 487 else if x=127 then 924 else if x=191 then 924 else 2)) (L1 v j3 {2,3,5,7,11} 51 (fun x => if x=3 then 383 else if x=23 then 367 else if x=61 then 475 else if x=127 then 475 else 2)))) (L1 v j3 {2,3,5,7,11} 36 (fun x => if x=3 then 137 else if x=23 then 324 else if x=61 then 324 else 2))) (L1 v j4 {2,3,5,7,13} 22 (fun x => if x=3 then 137 else if x=23 then 311 else if x=31 then 311 else 2)))) (L1 v j4 {2,3,7} 12 (fun x => if x=3 then 47 else if x=23 then 121 else 2))

end E11SquareTwoFinite

namespace E11SquareEndpoint
open Finset E5RemainderLeaves
theorem two_charges_impossible {Q : Finset ℕ}
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (away : Disjoint Q ({3,5,7,11,17}:Finset ℕ))
    (cost : (∑p∈Q,(p+1).factorization 3)≤2)
    (low : (9/8-1/(2:ℚ)^50)≤abundance Q)
    (high : abundance Q≤9/8+1/(2:ℚ)^50) : False := by
  have h := E1052ElevenForced.twenty_three_near_nine_two valid closed unique away cost low
  exact E11SquareTwoFinite.exclusion ⟨valid,cost,closed,unique,square,low,high⟩ h away
end E11SquareEndpoint

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime tail_bound)
theorem multi_remainder {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈insert 3 K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      abundance Q ≤ abundance K*((∏p∈H,cap p)*(∏p∈M,cap p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈insert 3 K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,cap p := by
    apply path_bound g cap R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈insert 3 K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    exact (hg p).2.1 he q pr q2 hd
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq dp dr
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr)) dp dr
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : abundance R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,cap p)*(∏p∈M,cap p)=∏p∈L,cap p := prod_filter_mul_prod_filter_not _ _ _
    have mult : abundance R*abundance K=abundance Q := prod_sdiff sub
    rw [←mult,mul_comm (abundance R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)


private theorem multi_powers {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) :
    let W := ((p+1).primeFactors.erase 2).erase 3
    p+1=2^(p+1).factorization 2*3^(p+1).factorization 3*(∏q∈W,q) := by
  classical
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with h|h; exact False.elim (ne h); omega
  let S := (p+1).primeFactors.erase 2
  let W := S.erase 3
  let f (q : ℕ) := q^(p+1).factorization q
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have two := mul_prod_erase (p+1).primeFactors f h2
  change f 2*(∏q∈S,f q)=∏q∈(p+1).primeFactors,q^(p+1).factorization q at two
  rw [all] at two
  have three : f 3*(∏q∈W,f q)=∏q∈S,f q := by
    by_cases h3 : 3∈S
    · exact mul_prod_erase S f h3
    · have z : (p+1).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (fun d =>
        h3 (mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,pos⟩⟩))
      simp [f,W,erase_eq_of_notMem h3,z]
  have ww : (∏q∈W,f q)=∏q∈W,q := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨q3,hS⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp hS
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have lo := qp.factorization_pos_of_dvd pos d
    have hi : ¬2≤(p+1).factorization q := fun h => simplicity q qp q2 q3 d ((qp.pow_dvd_iff_le_factorization pos).2 h)
    have eq : (p+1).factorization q=1 := by omega
    simp [f,eq]
  rw [←three,ww] at two
  change p+1=f 2*f 3*(∏q∈W,q)
  simpa [mul_assoc] using two.symm

theorem multi_upper {Q K D J : Finset ℕ} {hi : ℚ} {t g : ℕ} (f : ℕ→ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (budget : (∑p∈Q\K,(p+1).factorization 3)≤t)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : abundance Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈roots K,2≤f k ∧ f k≤2^30) (gsize : 2≤g ∧ g≤2^30)
    (mers : ∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ hi<abundance K*(((p:ℚ)+1)/p))
    (cert : ∀W∈(roots K).powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ hi<abundance K*(((p:ℚ)+1)/p) ∨ ¬p.Prime) :
    abundance Q≤abundance K*(((∏q∈roots K,cap (f q))*cap g^t)*
      ((∏p∈J,cap p)*(536870912/536870908))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := multi_remainder sub valid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ abundance K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  let W (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3
  let v (p : ℕ) := (p+1).factorization 3
  have ws (p : ℕ) (hp : p∈H) : W p⊆roots K := by
    intro q hq
    obtain ⟨q3,h2⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp h2
    have d := Nat.dvd_of_mem_primeFactors hf
    have hk := (mem_insert.mp ((support p hp).2 q (Nat.prime_of_mem_primeFactors hf) q2 d)).resolve_left q3
    exact mem_filter.mpr ⟨hk,unused p hp q hk d⟩
  have mixed (p : ℕ) (hp : p∈H) : (W p).Nonempty ∨ 0<v p := by
    obtain ⟨q,hq,div⟩ := (support p hp).1
    rcases mem_insert.mp hq with rfl|hk
    · exact Or.inr (Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) div)
    · have e := valid q (sub hk)
      exact Or.inl ⟨q,mem_erase.mpr ⟨e.2.2,mem_erase.mpr ⟨e.2.1,Nat.mem_primeFactors.mpr ⟨e.1,div,by omega⟩⟩⟩⟩
  have minimum (p : ℕ) (hp : p∈H) :
      (if wn : (W p).Nonempty then f ((W p).min' wn) else g)≤p := by
    let b := if wn : (W p).Nonempty then f ((W p).min' wn) else g
    have bs : b≤2^30 := by
      dsimp only [b]; split
      next wn => exact (sizes _ (ws p hp ((W p).min'_mem wn))).2
      next => exact gsize.2
    have rem := subH hp
    have pq := (mem_sdiff.mp rem).1
    have vp := valid p pq
    have cv : v p≤t := (single_le_sum (f:=v) (fun x _ => Nat.zero_le _) rem).trans budget
    have form := multi_powers vp.1 vp.2.1 (square p pq)
    change p+1=2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) at form
    have posW : 0<∏q∈W p,q := prod_pos (fun q hq =>
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hq))).pos)
    have hpower : 2^(p+1).factorization 2≤p+1 := by
      calc _ ≤ 2^(p+1).factorization 2*3^(v p) := Nat.le_mul_of_pos_right _ (by positivity : (0:ℕ)<3^(v p))
           _ ≤ 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) := Nat.le_mul_of_pos_right _ posW
           _ = _ := form.symm
    change b≤p
    by_contra! small
    have eBound : (p+1).factorization 2<32 := by
      by_contra! hh
      have h := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have h := cert (W p) (mem_powerset.mpr (ws p hp)) ⟨v p,by omega⟩ ⟨_,eBound⟩
    change b≤2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1 ∨ _ at h
    have eq : 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1=p := by omega
    simp only [eq] at h
    rcases h with z|z|z|z|z|z
    · omega
    · have non := mixed p hp
      obtain ⟨noW,zero⟩ := z
      change v p=0 at zero
      exact non.elim (fun w => w.ne_empty noW) (fun vv => by omega)
    · exact (ok p rem).1 z
    · exact (ok p rem).2.1 z
    · exact (not_lt_of_ge (ok p rem).2.2) z
    · exact z vp.1
  let O := H.filter (fun p => (W p).Nonempty)
  let Vt := H.filter (fun p => ¬(W p).Nonempty)
  have sO : O⊆H := filter_subset _ _
  have sT : Vt⊆H := filter_subset _ _
  have rg (p : ℕ) (hp : p∈O) :
      ∃q∈roots K,q∣p+1 ∧ f q≤p := by
    have wn := (mem_filter.mp hp).2
    have mem := (W p).min'_mem wn
    have lim := minimum p (sO hp)
    rw [dif_pos wn] at lim
    exact ⟨_,ws p (sO hp) mem,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase mem)),lim⟩
  choose! code lab dvd thresh using rg
  have inj : Set.InjOn code ↑O := by
    intro x hx y hy eq
    exact uniq x (sO hx) y (sO hy) (code x) (mem_filter.mp (lab x hx)).1 (dvd x hx) (eq ▸ dvd y hy)
  have image_mem : O.image code⊆roots K := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact lab q hq
  have aOrd : (∏p∈O,cap p)≤∏q∈roots K,cap (f q) := by
    calc _ ≤ ∏p∈O,cap (f (code p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p (sO hp)).two_le))
          (fun p hp => cap_anti (sizes _ (lab p hp)).1 (thresh p hp))
         _ = ∏q∈O.image code,cap (f q) := (prod_image (f:=fun q : ℕ => cap (f q)) inj).symm
         _ ≤ _ := prod_le_prod_of_subset_of_one_le image_mem
           (fun _ h => zero_le_one.trans (one_cap (sizes _ (image_mem h)).1))
           (fun _ h _ => one_cap (sizes _ h).1)
  have vt : Vt⊆Q\K := sT.trans subH
  have aT : (∏p∈Vt,cap p)≤cap g^t := by
    have card : Vt.card≤t := by
      calc _ = ∑_∈Vt,(1:ℕ) := by simp
           _ ≤ ∑p∈Vt,v p := sum_le_sum (fun p hp => (mixed p (sT hp)).resolve_left (mem_filter.mp hp).2)
           _ ≤ ∑p∈Q\K,v p := sum_le_sum_of_subset_of_nonneg vt (fun _ _ _ => Nat.zero_le _)
           _ ≤ _ := budget
    calc _ ≤ ∏_∈Vt,cap g := prod_le_prod
           (fun p hp => zero_le_one.trans (one_cap (lempr p (sT hp)).two_le))
           (fun p hp => cap_anti gsize.1 (by simpa only [dif_neg (mem_filter.mp hp).2] using minimum p (sT hp)))
         _ = cap g^Vt.card := by simp
         _ ≤ _ := pow_le_pow_right₀ (one_cap gsize.1) card
  have op : 0≤∏q∈roots K,cap (f q) := prod_nonneg (fun _ h => zero_le_one.trans (one_cap (sizes _ h).1))
  have tp : 0≤∏p∈Vt,cap p := prod_nonneg (fun p h => zero_le_one.trans (one_cap (lempr p (sT h)).two_le))
  have hpBound := mul_le_mul aOrd aT tp op
  have st : (∏p∈O,cap p)*(∏p∈Vt,cap p)=∏p∈H,cap p := prod_filter_mul_prod_filter_not _ _ _
  rw [st] at hpBound
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=cap) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,cap p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,cap p)*(∏p∈V,cap p)=∏p∈M,cap p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,cap p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,cap p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤(∏q∈roots K,cap (f q))*cap g^t := mul_nonneg op (pow_nonneg (zero_le_one.trans (one_cap gsize.1)) _)
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves

namespace E11BalancedNumeric
open Finset E5RemainderLeaves

def low : ℚ := 81/64-1/(2:ℚ)^50
def high : ℚ := 81/64+1/(2:ℚ)^50

structure Inputs (Q : Finset ℕ) (v : ℕ) : Prop where
  valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3
  cost : (∑p∈Q,(p+1).factorization 3)≤v
  closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q
  unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r
  square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  lower : low≤abundance Q
  upper : abundance Q≤high

theorem L {Q K D : Finset ℕ} {v : ℕ} (h : Inputs Q v)
    (J R factors : Finset ℕ) (t g z : ℕ) (f : ℕ→ℕ)
    (ok : roots K=R ∧ (∑p∈K,(p+1).factorization 3)+t=v ∧
      (∀p∈J,2≤p) ∧ (∀q∈R,2≤f q ∧ f q≤2^30) ∧ (2≤g ∧ g≤2^30) ∧
      (∀p∈smallMersenne,p∈K ∨ p∈D ∨ p∈J ∨ high<abundance K*(((p:ℚ)+1)/p)) ∧
      0<z ∧ high<abundance K*(((z:ℚ)+1)/z) ∧
      (∀W∈R.powerset,∀c : Fin (t+1),∀e : Fin 32,
        let p:=2^e.val*3^c.val*(∏q∈W,q)-1
        (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
        p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ ∃d∈factors,1<d ∧ d<p ∧ d∣p) ∧
      abundance K*(((∏q∈R,cap (f q))*cap g^t)*((∏p∈J,cap p)*(536870912/536870908)))<low := by decide +kernel) :
    Bad Q K D := by
  intro ban sub
  rcases ok with ⟨root, cost, jpos, sz, gs, ms, zp, cut, cert, gap⟩
  have budget : (∑p∈Q\K,(p+1).factorization 3)≤t := by
    have dif : (∑p∈Q\K,(p+1).factorization 3)+(∑p∈K,(p+1).factorization 3)=∑p∈Q,(p+1).factorization 3 :=
      sum_sdiff sub
    have total := h.cost
    omega
  have s : ∀q∈roots K,2≤f q ∧ f q≤2^30 := root ▸ sz
  have ready := E5RemainderLeaves.multi_upper (K:=K) (D:=D) (J:=J) (hi:=high) (t:=t) (g:=g)
    f sub ban h.valid budget h.closed h.unique h.square h.upper jpos s gs ms (by
      rw [root]
      intro W hw c e
      let p := 2^e.val*3^c.val*(∏q∈W,q)-1
      rcases cert W hw c e with a|a|a|a|a|⟨d,_,above,below,dvd⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cut.trans_le ?_)))))
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
        have hz : (0:ℚ)<z := by exact_mod_cast zp
        have hp : (0:ℚ)<p := by exact_mod_cast a.1
        apply (div_le_div_iff₀ hz hp).2
        have q : (p:ℚ)≤z := by exact_mod_cast a.2
        change ((z:ℚ)+1)*p≤((p:ℚ)+1)*z
        nlinarith only [q]
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        intro hp
        rcases (Nat.dvd_prime hp).mp dvd with d1|de <;> omega)
  rw [root] at ready
  exact (not_lt_of_ge h.lower) (ready.trans_lt gap)

end E11BalancedNumeric

namespace E11BalancedNo23
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4) (has : 11∈Q)
    (ban : Disjoint Q ({3,5,7,17,23,67,83,331,661} : Finset ℕ)) : False := by
  have inc := singleton_subset_iff.mpr has; revert ban inc; change Bad Q _ _
  exact br 31 (br 43 (br 47 (br 61 (br 71 (L h j4 {43,47,61,71} {2,3,5,11} 0 2 23 (fun q => if q=71 then 283 else 309)) (L h j4 {43,47,61} {2,3,5,11} 2 191 17 (fun q => if q=47 then 281 else if q=61 then 431 else 257))) (br 71 (L h j4 {31,43,47,71} {2,3,5,11} 0 2 16 (fun _ => 188)) (L h j4 {31,43,47} {2,3,5,11} 2 177 13 (fun _ => 177)))) (br 53 (L h j4 {31,43,53} {2,3,5} 0 2 12 (fun q => if q=31 then 61 else 152)) (br 61 (br 71 (L h j4 {43,61,71} {2,3,5,11} 1 169 15 (fun _ => 169)) (br 107 (L h j4 {43,61,107} {2,5} 0 2 14 (fun _ => 115)) (L h j4 {43,61} {2,5,11} 3 163 12 (fun _ => 163)))) (br 71 (L h j4 {31,43,71} {2,3,5} 1 126 12 (fun _ => 126)) (L h j4 {31,43} {2,3,5} 3 107 10 (fun _ => 185)))))) (br 47 (br 61 (br 71 (L h j4 {11,47,61,71} {2,3,11} 0 2 14 (fun _ => 162)) (L h j4 {11,47,61} {2,3,5,11} 2 166 12 (fun q => if q=11 then 131 else 166))) (br 71 (L h j4 {11,31,47,71} {2,3} 0 2 11 (fun _ => 122)) (L h j4 {11,31,47} {2,3,5} 2 126 9 (fun _ => 126)))) (br 53 (L h j4 {11,31,53} {2,3} 0 2 9 (fun q => if q=31 then 61 else 82)) (br 61 (br 71 (L h j4 {11,61,71} {2,3,5} 1 114 11 (fun _ => 114)) (L h j4 {11,61} {2,3,5,11} 3 107 9 (fun q => if q=61 then 152 else 131))) (br 71 (L h j4 {11,31,71} {2,3,5} 1 93 9 (fun _ => 93)) (L h j4 {11,31} {2,3,5} 3 100 8 (fun _ => 100))))))) (br 43 (br 47 (L h j4 {43,47} {2,3,5} 2 71 9 (fun _ => 125)) (br 53 (L h j4 {43,53} {2} 0 2 8 (fun _ => 45)) (L h j4 {43} {2,5} 3 71 7 (fun _ => 80)))) (br 47 (L h j4 {11,47} {2,3,5} 2 71 7 (fun _ => 73)) (L h j4 {11} {2,3,5} 3 53 6 (fun _ => 104))))
end E11BalancedNo23

namespace E11BalancedNo31
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4) (has : 11∈Q)
    (ban : Disjoint Q ({3,5,7,17,31,67,83,331,661} : Finset ℕ)) : False := by
  have inc := singleton_subset_iff.mpr has; revert ban inc; change Bad Q _ _
  exact br 23 (br 43 (br 47 (L h j4 {23,43,47} {2,3,5,7,11} 1 191 15 (fun q => if q=23 then 137 else 192)) (br 71 (L h j4 {23,43,71} {2,3,5,7} 0 2 13 (fun _ => 114)) (L h j4 {23,43} {2,3,5,7} 2 120 11 (fun _ => 120)))) (br 47 (L h j4 {11,23,47} {2,3,5,7} 1 117 11 (fun _ => 117)) (L h j4 {11,23} {2,3,5,7} 2 71 8 (fun _ => 119)))) (br 43 (br 47 (L h j4 {43,47} {2,3,5} 2 71 9 (fun _ => 125)) (br 53 (L h j4 {43,53} {2} 0 2 8 (fun _ => 45)) (L h j4 {43} {2,5} 3 71 7 (fun _ => 80)))) (br 47 (L h j4 {11,47} {2,3,5} 2 71 7 (fun _ => 73)) (L h j4 {11} {2,3,5} 3 53 6 (fun _ => 104))))
end E11BalancedNo31

namespace E11BalancedNo47
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 4) (has : 11∈Q)
    (ban : Disjoint Q ({3,5,7,17,47,67,83,331,661} : Finset ℕ)) : False := by
  have inc := singleton_subset_iff.mpr has; revert ban inc; change Bad Q _ _
  exact br 23 (br 31 (br 43 (br 61 (br 71 (br 127 (br 283 (br 367 (br 487 (L h j3 {43,127,283,367,487} {2,3,5,7,11,17,31} 0 2 204 (fun q => if q=367 then 733 else 4266)) (L h j3 {43,61,127,283,367} {2,3,5,7,11} 0 2 144 (fun q => if q=61 then 1951 else if q=367 then 733 else 2068))) (L h j3 {23,43,61,127,283} {2,3,5,7,11} 0 2 103 (fun q => if q=23 then 1471 else if q=61 then 487 else 1535))) (L h j3 {23,43,61,71,127} {2,3,5,7,11} 0 2 75 (fun q => if q=23 then 367 else if q=61 then 487 else 1793))) (L h j3 {23,43,61,71} {2,3,5,7,11} 0 2 47 (fun q => if q=23 then 367 else if q=71 then 283 else 487))) (br 127 (br 137 (br 191 (L h j3 {43,61,127,137,191} {2,3,5,7,11} 0 2 67 (fun q => if q=61 then 487 else if q=137 then 547 else 905)) (br 257 (L h j3 {61,127,137,257} {2,3,11} 0 2 62 (fun q => if q=61 then 487 else 517)) (L h j3 {43,61,127,137} {2,3,5,7,11} 1 383 49 (fun q => if q=61 then 487 else if q=137 then 547 else 604)))) (br 191 (br 257 (L h j3 {23,61,127,191,257} {2,3,7,11} 0 2 54 (fun q => if q=23 then 367 else if q=61 then 487 else 730)) (L h j3 {23,43,61,127,191} {2,3,5,7,11} 1 383 45 (fun q => if q=23 then 367 else if q=61 then 487 else if q=127 then 761 else 939))) (br 257 (L h j3 {23,61,127,257} {2,3,5,7,11} 1 383 42 (fun q => if q=23 then 367 else 487)) (L h j3 {23,43,61,127} {2,3,5,7,11} 2 383 36 (fun q => if q=23 then 367 else if q=61 then 487 else 581))))) (br 137 (L h j3 {43,61,137} {2,3,5,11} 1 191 35 (fun q => if q=43 then 257 else 435)) (br 191 (L h j3 {23,43,61,191} {2,3,5,7,11} 1 369 33 (fun q => if q=23 then 367 else if q=43 then 257 else 369)) (L h j3 {23,43,61} {2,3,5,7,11} 2 297 28 (fun q => if q=43 then 257 else 297)))))) (br 71 (L h j4 {23,31,43,71} {2,3,5,7,13} 0 2 26 (fun q => if q=23 then 367 else if q=71 then 283 else 458)) (br 127 (br 137 (L h j3 {31,43,127,137} {2,3,5,11,13} 1 191 27 (fun q => if q=43 then 257 else 341)) (L h j3 {23,31,43,127} {2,3,5,7,11,13} 2 191 22 (fun q => if q=23 then 367 else if q=43 then 257 else 446))) (L h j3 {23,31,43} {2,3,5,7,11,13} 2 191 19 (fun q => if q=31 then 261 else if q=43 then 257 else 137))))) (br 61 (br 71 (L h j4 {11,23,61,71} {2,3,5,7,11} 0 2 22 (fun q => if q=71 then 283 else 287)) (br 127 (br 131 (L h j3 {23,61,127,131} {2,3,5,7,11} 1 191 23 (fun q => if q=23 then 137 else 349)) (br 137 (L h j3 {11,61,127,137} {2,3,5,11} 1 191 22 (fun _ => 249)) (L h j3 {11,23,61,127} {2,3,5,7,11} 2 191 19 (fun q => if q=11 then 197 else 320)))) (L h j3 {11,23,61} {2,3,5,7,11} 2 191 16 (fun q => if q=23 then 137 else if q=61 then 290 else 131)))) (br 71 (L h j4 {11,23,31,71} {2,3,5,7} 0 2 16 (fun _ => 181)) (L h j4 {11,23,31} {2,3,5,7,11,13} 2 191 12 (fun q => if q=23 then 137 else if q=31 then 270 else 131))))) (br 43 (br 71 (L h j4 {23,43,71} {2,3,5,7} 0 2 13 (fun _ => 114)) (L h j4 {23,43} {2,3,5,7} 2 120 11 (fun _ => 120))) (L h j4 {11,23} {2,3,5,7} 2 71 8 (fun _ => 119)))) (br 31 (br 43 (br 53 (L h j4 {31,43,53} {2,3,5} 0 2 12 (fun q => if q=31 then 61 else 152)) (br 61 (br 71 (L h j4 {43,61,71} {2,3,5,11} 1 169 15 (fun _ => 169)) (br 107 (L h j4 {43,61,107} {2,5} 0 2 14 (fun _ => 115)) (L h j4 {43,61} {2,5,11} 3 163 12 (fun _ => 163)))) (br 71 (L h j4 {31,43,71} {2,3,5} 1 126 12 (fun _ => 126)) (L h j4 {31,43} {2,3,5} 3 107 10 (fun _ => 185))))) (br 53 (L h j4 {11,31,53} {2,3} 0 2 9 (fun q => if q=31 then 61 else 82)) (br 61 (br 71 (L h j4 {11,61,71} {2,3,5} 1 114 11 (fun _ => 114)) (L h j4 {11,61} {2,3,5,11} 3 107 9 (fun q => if q=61 then 152 else 131))) (br 71 (L h j4 {11,31,71} {2,3,5} 1 93 9 (fun _ => 93)) (L h j4 {11,31} {2,3,5} 3 100 8 (fun _ => 100)))))) (br 43 (br 53 (L h j4 {43,53} {2} 0 2 8 (fun _ => 45)) (L h j4 {43} {2,5} 3 71 7 (fun _ => 80))) (L h j4 {11} {2,3,5} 3 53 6 (fun _ => 104))))
end E11BalancedNo47

namespace E11BalancedElevenThree
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 3) (has : 11∈Q)
    (ban : Disjoint Q ({3,5,7,17,67,83,331,661} : Finset ℕ)) : False := by
  have inc := singleton_subset_iff.mpr has; revert ban inc; change Bad Q _ _
  exact br 23 (br 31 (br 43 (br 47 (br 61 (br 127 (br 367 (br 487 (L h j3 {43,47,127,367,487} {2,3,5,7,17,31} 0 2 752 (fun q => if q=43 then 5503 else 11418)) (br 733 (br 751 (br 1951 (br 6007 (br 249727 (br 699007 (br 8806261 (L h j0 {249727,699007,8806261} {2,3,5,7,107} 0 2 4285543 (fun q => if q=699007 then 22368223 else 29308435)) (L h j0 {733,6007,249727,699007} {2,3,5,7} 0 2 2882689 (fun q => if q=699007 then 22368223 else 23996636))) (br 744727 (L h j0 {43,6007,249727,744727} {2,3,5,7,11} 0 2 2300304 (fun _ => 18723332)) (br 1008607 (L h j0 {127,6007,249727,1008607} {3,5,7,11} 0 2 1272212 (fun _ => 10275097)) (L h j0 {43,127,733,6007,249727} {2,3,5,7,11,13,17,367,1103} 0 2 562588 (fun _ => 5649567))))) (br 252151 (L h j0 {127,1951,6007,252151} {2,3,5,7,11,17,797,967} 0 2 550662 (fun q => if q=1951 then 3995647 else 4587164)) (br 524287 (br 699007 (br 1048573 (L h j0 {733,1951,6007,699007,1048573} {2,3,5,7,173,967,1103} 0 2 671034 (fun q => if q=1951 then 3995647 else 8144644)) (L h j0 {733,1951,6007,524287,699007} {2,3,5,7,173,967,1103} 0 2 409179 (fun q => if q=1951 then 3995647 else 4132409))) (br 744727 (br 1048573 (L h j0 {43,1951,6007,744727,1048573} {2,3,5,7,11,967} 0 2 633687 (fun q => if q=1951 then 3995647 else 7476165)) (L h j0 {43,1951,6007,524287,744727} {2,3,5,7,11,359,967} 0 2 394984 (fun _ => 3961513))) (br 1008607 (L h j0 {127,1951,6007,524287,1008607} {2,3,5,7,11,17,277,967} 0 2 346854 (fun q => if q=127 then 7928863 else if q=1951 then 3995647 else if q=524287 then 1048573 else 18565450)) (L h j0 {43,127,733,1951,6007,524287} {2,3,5,7,11,13,17,277,359,367,967,1103} 0 2 258096 (fun q => if q=1951 then 3995647 else if q=524287 then 1048573 else 5482596))))) (br 699007 (L h j0 {733,1951,6007,699007} {2,3,5,173,967,1103} 0 2 229817 (fun _ => 1841701)) (L h j0 {43,127,733,1951,6007} {2,3,5,7,11,19,37,277,359,967,1103} 0 2 172954 (fun q => if q=43 then 1008607 else if q=127 then 744727 else if q=1951 then 3995647 else 6607347)))))) (br 8191 (br 131071 (L h j1 {43,127,733,751,1951,8191,131071} {2,3,5,7,11,13,17,19,29,37,83,97,149} 0 2 23510 (fun q => if q=43 then 252151 else if q=127 then 190753 else if q=1951 then 249727 else if q=8191 then 262111 else 1288800)) (L h j1 {43,127,733,751,1951,8191} {2,3,5,7,13,17,19,37,83,97,149} 0 2 19934 (fun q => if q=43 then 252151 else if q=127 then 190753 else if q=1951 then 249727 else if q=8191 then 262111 else 325603))) (L h j2 {43,127,733,751,1951} {2,3,5,7,11,13,17,19,29,37,67,83,97} 0 2 5805 (fun q => if q=43 then 252151 else if q=127 then 190753 else if q=1951 then 15607 else 606497)))) (br 5503 (br 6007 (br 8191 (br 15493 (L h j2 {733,5503,6007,8191,15493} {2,3,5,7,17,19,41,43} 0 2 6671 (fun q => if q=8191 then 16381 else 918383)) (L h j2 {61,127,733,5503,6007,8191} {2,3,5,7,11,17,19,37,41,43} 0 2 4663 (fun q => if q=61 then 31231 else if q=127 then 744727 else if q=8191 then 16381 else 918881))) (L h j2 {61,127,733,5503,6007} {2,3,5,11,17,37,41} 0 2 2971 (fun q => if q=61 then 15493 else 42478))) (L h j3 {61,127,733,751,5503} {2,3,5,7,11,17,37} 0 2 1987 (fun q => if q=61 then 15493 else 72319))) (br 6007 (L h j3 {43,61,127,733,6007} {2,3,5,7,11,17,19,37,41,67} 0 2 1929 (fun q => if q=43 then 20983 else if q=61 then 15493 else 196394)) (L h j3 {43,61,127,733,751} {2,3,5,7,11,17,19,37,67} 0 2 1460 (fun q => if q=43 then 20983 else if q=61 then 15493 else 30456))))) (L h j3 {43,47,61,127,733} {2,3,5,11,17,31} 0 2 495 (fun q => if q=43 then 5503 else if q=47 then 11467 else if q=61 then 1951 else 21151))) (br 751 (br 1951 (L h j3 {43,127,367,751,1951} {2,3,5,17,19,47} 0 2 650 (fun q => if q=43 then 5503 else if q=751 then 6007 else 10418)) (L h j3 {43,61,127,367,751} {2,3,5,17,19} 0 2 487 (fun q => if q=43 then 5503 else 5629))) (L h j3 {43,47,61,127,367} {2,3,5,7,31} 0 2 295 (fun q => if q=61 then 1951 else 3828))))) (br 487 (br 751 (L h j3 {23,43,127,487,751} {2,3,5,7,17,19} 0 2 367 (fun q => if q=23 then 1471 else if q=43 then 5503 else if q=751 then 6007 else 10037)) (L h j3 {23,43,47,127,487} {2,3,5,7,11,31} 0 2 246 (fun q => if q=23 then 1471 else 3299))) (L h j3 {23,43,47,61,127} {2,3,5,7,11,17} 0 2 163 (fun q => if q=23 then 1471 else if q=47 then 751 else if q=61 then 1951 else 5072)))) (L h j3 {23,43,47,61} {3,5,7,11} 0 2 71 (fun q => if q=43 then 1370 else if q=47 then 751 else if q=61 then 487 else 367))) (L h j4 {23,31,43,47} {2,3,5,7,11,13} 0 2 32 (fun q => if q=23 then 367 else 687))) (br 61 (br 127 (br 137 (L h j3 {43,61,127,137} {2,3,5,7,11} 0 2 49 (fun _ => 408)) (br 191 (L h j3 {23,43,61,127,191} {2,3,5,7,11} 0 2 45 (fun q => if q=23 then 367 else if q=61 then 487 else 496)) (L h j3 {23,43,61,127} {2,3,5,7,11} 1 383 36 (fun q => if q=23 then 367 else if q=43 then 257 else 475)))) (br 137 (L h j3 {43,61,137} {2,3,5,11} 0 2 35 (fun _ => 219)) (L h j3 {23,43,61} {2,3,5,7,11} 1 191 28 (fun _ => 248)))) (br 127 (L h j3 {23,31,43,127} {2,3,5,7,11,13} 1 191 22 (fun q => if q=23 then 137 else if q=43 then 257 else 389)) (L h j3 {23,31,43} {2,3,5,7} 1 165 19 (fun q => if q=23 then 137 else 165))))) (br 47 (br 61 (L h j4 {11,23,47,61} {2,3,5,7,11} 0 2 26 (fun q => if q=23 then 367 else 388)) (L h j4 {11,23,31,47} {2,3,5,7,11} 0 2 18 (fun _ => 216))) (br 61 (br 127 (L h j3 {11,23,61,127} {2,3,5,7,11} 1 191 19 (fun q => if q=11 then 131 else if q=23 then 137 else 420)) (L h j3 {11,23,61} {2,3,5,7,11} 1 144 16 (fun q => if q=23 then 137 else if q=61 then 144 else 131))) (L h j4 {11,23,31} {2,3,5,7} 1 142 12 (fun q => if q=23 then 137 else if q=31 then 142 else 131))))) (br 43 (L h j4 {23,43} {2,3,5,7} 1 47 11 (fun q => if q=43 then 204 else 137)) (L h j4 {11,23} {2,3,5} 1 47 8 (fun _ => 85)))) (br 31 (br 43 (br 47 (br 61 (L h j4 {43,47,61} {2,3,5,11} 1 191 17 (fun _ => 200)) (L h j4 {31,43,47} {2,3,5} 1 141 13 (fun _ => 141))) (br 61 (br 71 (L h j4 {43,61,71} {2,5,11} 0 2 15 (fun _ => 127)) (L h j4 {43,61} {2,5,11} 2 130 12 (fun _ => 130))) (L h j4 {31,43} {2,3,5} 2 71 10 (fun _ => 187)))) (br 47 (L h j4 {11,31,47} {2,3,5} 1 128 9 (fun q => if q=31 then 61 else 128)) (br 61 (L h j4 {11,61} {2,3,5,11} 2 71 9 (fun q => if q=61 then 155 else 131)) (L h j4 {11,31} {2,3,5} 2 71 8 (fun _ => 90))))) (L h j4 {11} {2,3,5} 2 47 6 (fun _ => 43)))
end E11BalancedElevenThree

namespace E11BalancedFiveThree
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : Inputs Q 3) (has : 5∈Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,47,67,83,331,661} : Finset ℕ)) : False := by
  have inc := singleton_subset_iff.mpr has; revert ban inc; change Bad Q _ _
  exact br 19 (br 607 (br 6143 (br 7283 (br 524287 (br 1048573 (L h j0 {6143,7283,1048573} {2,3,5,13,383} 0 2 454978 (fun q => if q=6143 then 1572607 else 4354073)) (L h j0 {6143,7283,524287} {2,3,11,13,383} 0 2 317300 (fun q => if q=6143 then 1572607 else 2136345))) (L h j0 {6143,7283} {3,11,383} 0 2 197669 (fun _ => 791848))) (br 8191 (br 58271 (br 524287 (br 1048447 (L h j0 {6143,58271,524287,1048447} {3,5,7,29,139} 0 2 3912242 (fun q => if q=6143 then 25161727 else if q=524287 then 16777183 else 80870305)) (br 1048573 (L h j0 {6143,8191,58271,1048573} {3,5,7,1531} 0 2 3910489 (fun q => if q=6143 then 25161727 else 35547962)) (br 1572607 (L h j0 {8191,58271,524287,1572607} {3,5,7,389,761} 0 2 1743640 (fun _ => 14132731)) (L h j0 {6143,8191,58271,524287} {3,5,7,389} 0 2 826856 (fun _ => 6655860))))) (br 1048447 (br 1572607 (L h j0 {58271,1048447,1572607} {2,3,5,389,761} 0 2 654847 (fun q => if q=1048447 then 2096893 else 7069274)) (L h j0 {6143,58271,1048447} {2,3,5} 0 2 462329 (fun q => if q=1048447 then 2096893 else 3328575))) (L h j0 {6143,8191,58271} {3,5,11} 0 2 320846 (fun q => if q=6143 then 1572607 else 2176841)))) (br 131071 (br 196583 (L h j1 {607,6143,131071,196583} {2,3,5,7,11,13} 0 2 132248 (fun q => if q=6143 then 1572607 else 2431564)) (br 262111 (br 524221 (br 524287 (br 786431 (br 1048573 (L h j0 {607,6143,131071,524221,786431,1048573} {2,3,5,7,11,13,17,29,41} 0 2 358034 (fun q => if q=6143 then 1572607 else if q=131071 then 4194271 else 7714903)) (L h j0 {607,6143,131071,524221,524287,786431} {2,3,5,7,11,13,17} 0 2 266901 (fun q => if q=6143 then 1572607 else 4052732))) (L h j0 {607,6143,131071,524221,524287} {2,3,5,7,11,13,17,29,41,71,241} 1 14170007 199271 (fun q => if q=6143 then 1572607 else if q=131071 then 4194271 else if q=524221 then 14170007 else if q=524287 then 1048573 else 1864703))) (L h j0 {607,6143,131071,524221} {2,3,5,7,11,13,17,71,241,379,421} 1 786431 144391 (fun q => if q=607 then 1864703 else if q=6143 then 1572607 else 1969767))) (br 524287 (br 786431 (L h j0 {607,6143,131071,262111,524287,786431} {2,3,5,7,11,13} 0 2 176856 (fun q => if q=6143 then 1572607 else if q=524287 then 1048573 else 3241875)) (L h j0 {607,6143,131071,262111,524287} {2,3,5,7,11,13,17,71,241,379,421} 1 2249957 144386 (fun q => if q=607 then 1864703 else if q=6143 then 1572607 else if q=524287 then 1048573 else 2249957))) (L h j0 {607,6143,131071,262111} {2,3,5,7,11,13,17,71,241,379,421} 1 786431 113208 (fun _ => 1273355)))) (L h j1 {607,6143,8191,131071} {2,3,5,7,11,13,17,19,71,197,227,241,379,421} 1 786431 79061 (fun q => if q=8191 then 1048447 else 1371272)))) (L h j1 {607,6143,8191} {3,5,7,11,17,71,197,227,241,379,421} 1 786431 49314 (fun q => if q=8191 then 196583 else 1069895)))) (br 19423 (br 24571 (L h j2 {19423,24571} {2,3,5,7,23,157,197,421} 1 287130 19930 (fun q => if q=24571 then 287130 else 116537)) (br 36857 (L h j2 {19423,36857} {2,3,5} 0 2 15688 (fun _ => 89568)) (L h j2 {6143,19423} {2,3,5,11,23} 1 83577 11004 (fun _ => 83577)))) (L h j2 {607,6143} {2,3,5,7,11,23,197,421} 1 264714 7024 (fun q => if q=6143 then 24571 else 58271))))) (br 7283 (br 8191 (br 29131 (br 131071 (br 524287 (br 786431 (L h j0 {8191,29131,131071,524287,786431} {2,3,5,7,11,67,1289,1531,1889} 0 2 1614497 (fun q => if q=131071 then 4194271 else if q=524287 then 16777183 else 377674665)) (br 1048447 (br 2096893 (br 3145721 (L h j0 {29131,131071,2096893,3145721} {3,5,7,19,67,71} 0 2 7023702 (fun _ => 59292442)) (br 4194271 (br 12581357 (br 16777183 (L h j0 {29131,4194271,12581357,16777183} {2,3,5,7,13,19,61,67,1889} 0 2 12083239 (fun q => if q=4194271 then 33554167 else 382078894)) (L h j0 {29131,524287,4194271,12581357} {2,3,5,7,61,67,1889} 0 2 7024246 (fun q => if q=4194271 then 33554167 else 79672469))) (L h j0 {29131,524287,2096893,4194271} {2,3,5,7,11,13,17,19,23,31,47,61,67,1889,6563} 1 168627058 4507616 (fun q => if q=524287 then 16777183 else if q=4194271 then 33554167 else 168627058))) (L h j0 {29131,131071,524287,2096893} {2,3,5,7,11,13,19,23,31,47,61,67,71,233,1873} 1 34356065 2172650 (fun q => if q=524287 then 16777183 else if q=2096893 then 12581357 else 34356065)))) (br 3145721 (L h j0 {29131,131071,1048447,3145721} {2,3,5,7,19,29,67} 0 2 1614801 (fun q => if q=131071 then 4194271 else 44451201)) (L h j0 {29131,131071,524287,1048447} {2,3,5,7,11,13,17,19,23,31,47,61,67,71,1223,1889,6563} 1 438878437 1067049 (fun q => if q=131071 then 4194271 else if q=524287 then 16777183 else if q=1048447 then 6290681 else 178980863)))) (br 1048573 (L h j0 {8191,29131,131071,1048573} {2,3,5,7,11,13,19,23,31,61,67,71,787,1531} 1 44413590 1066919 (fun q => if q=131071 then 4194271 else if q=1048573 then 6291437 else 44413590)) (L h j0 {8191,29131,131071,524287} {2,3,5,7,11,13,19,23,61,71} 1 7783328 528833 (fun q => if q=131071 then 4194271 else if q=524287 then 3145721 else 7783328))))) (br 786431 (L h j0 {8191,29131,131071,786431} {2,3,5,7,13,67} 0 2 395766 (fun q => if q=8191 then 1048447 else if q=131071 then 4194271 else 29659651)) (L h j0 {8191,29131,131071} {2,3,5,7,11,13,17,19,71} 1 3185947 263274 (fun q => if q=8191 then 1048447 else 3185947)))) (br 196583 (L h j1 {29131,196583} {2,3,7,13,241} 0 2 157707 (fun _ => 1588136)) (br 262111 (br 524221 (br 524287 (br 786431 (L h j0 {29131,524221,524287,786431} {2,3,7,13,17,41} 0 2 395874 (fun q => if q=524287 then 1048573 else 9816019)) (L h j0 {29131,524221,524287} {2,3,5,11,13,17,19,71} 1 3186723 263322 (fun q => if q=524287 then 1048573 else 3186723))) (L h j0 {29131,524221} {2,3,5,13,17,19,241,421} 1 786431 175285 (fun _ => 1268078))) (L h j1 {29131,262111} {2,3,5,7,11,13,17,19,241,421} 1 786431 131361 (fun _ => 3207009))) (L h j1 {8191,29131} {3,5,17,19,197,227,241,421} 1 786431 87505 (fun _ => 790134))))) (L h j2 {7283,8191} {2,3,5,7,19,23,37,103,197,227,421} 1 242425 21855 (fun q => if q=8191 then 196583 else 242425))) (L h j2 {7283} {2,3,5,11} 1 26891 5957 (fun _ => 26891))) (br 8191 (br 16381 (br 19423 (br 73727 (L h j2 {16381,19423,73727} {2,3,5,7,181} 0 2 17555 (fun q => if q=19423 then 155383 else 159956)) (L h j2 {16381,19423} {2,3,5,7,23,181,191,197} 2 175030 14179 (fun q => if q=19423 then 116537 else 175030))) (br 21851 (L h j2 {16381,21851} {2,3,181} 0 2 13115 (fun _ => 69976)) (L h j2 {607,16381} {2,3,5,7,11,23,181,191} 2 73727 8195 (fun q => if q=16381 then 139380 else 58271)))) (br 19423 (L h j2 {8191,19423} {2,3,5,7,11,23,191} 2 71120 7600 (fun _ => 71120)) (L h j2 {607,8191} {2,3,5,7,11,23,191,227} 2 73727 5462 (fun q => if q=8191 then 109968 else 21851)))) (L h j2 {607} {2,3,5,7,11,17} 2 21849 3276 (fun _ => 19423))))) (br 683 (br 2731 (L h j2 {2731} {3} 0 2 8191 (fun _ => 19421)) (L h j3 {683} {3} 0 2 2047 (fun _ => 8893))) (br 911 (br 3643 (br 6143 (L h j3 {3643,6143} {2,3,5} 0 2 2398 (fun q => if q=6143 then 24571 else 27684)) (L h j3 {3643} {2,5,11,37} 1 12642 1724 (fun _ => 12642))) (L h j3 {911} {2,3,5,37} 1 6143 1170 (fun _ => 7539))) (br 1151 (L h j3 {19,1151} {2,3,11} 0 2 923 (fun q => if q=1151 then 4603 else 5195)) (br 1367 (L h j3 {1367} {2} 0 2 819 (fun _ => 2091)) (br 1823 (L h j3 {1823} {2,5,13,37} 1 3511 712 (fun _ => 3511)) (L h j3 {19} {3,5,7,11,13,37} 2 3555 511 (fun _ => 3555)))))))) (br 29 (br 127 (br 173 (L h j3 {127,173} {3,11} 0 2 173 (fun q => if q=173 then 691 else 776)) (br 191 (L h j3 {29,127,191} {2,3,5,7,11} 0 2 158 (fun q => if q=29 then 463 else 2360)) (br 347 (L h j3 {127,347} {2,11} 0 2 115 (fun _ => 479)) (br 383 (L h j3 {29,127,383} {2,3,5,11} 0 2 111 (fun q => if q=29 then 463 else 929)) (L h j3 {29,127} {2,3,5,11} 1 579 86 (fun q => if q=127 then 579 else 463)))))) (br 173 (L h j3 {173} ∅ 0 2 73 (fun _ => 151)) (L h j3 {29} {2,3,5} 1 191 51 (fun _ => 233)))) (br 59 (L h j4 {59} {2,3,5} 1 191 26 (fun _ => 201)) (br 71 (br 79 (br 127 (br 157 (br 283 (L h j3 {127,157,283} {2,3,5,11} 0 2 111 (fun q => if q=157 then 313 else 1735)) (L h j3 {71,127,157} {2,3,11} 0 2 79 (fun q => if q=157 then 313 else 686))) (L h j3 {71,79,127} {2,3,11} 0 2 52 (fun q => if q=71 then 283 else 348))) (L h j3 {71,79} {2,3} 0 2 36 (fun _ => 152))) (L h j4 {5,71} {2,3} 0 2 24 (fun _ => 173))) (br 79 (br 127 (br 157 (br 191 (L h j3 {127,157,191} {2,3,5,11} 1 383 46 (fun q => if q=157 then 313 else 427)) (L h j3 {127,157} {2,5,7,11} 2 306 37 (fun _ => 306))) (L h j3 {79,127} {2,3,5,11} 2 191 29 (fun _ => 345))) (L h j3 {79} {2,5,11} 2 149 24 (fun _ => 149))) (br 89 (L h j4 {89} ∅ 0 2 23 (fun _ => 77)) (L h j4 {5} {2,3,5,7,11} 2 162 18 (fun _ => 162)))))))
end E11BalancedFiveThree

namespace E11PairFinal
open Finset E5RemainderLeaves

theorem impossible {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (five : 5∈Q) (eleven : 11∈Q) (fixed : Disjoint Q ({3,7,17,67,83,331,661}:Finset ℕ))
    (E : (2^a+1)*8192*(∏q∈Q,(q+1))=2^(a+1)*6561*(∏q∈Q,q))
    (C d : Fin 2→ℕ) (F : Fin 2→ℚ) (source : 3*(∏i,C i)=2^a+1) (degrees : (∑i,d i)=a)
    (head : (C 0:ℚ)*3=F 0*(2:ℚ)^(d 0)) (next : ∀i,i≠0 → (C i:ℚ)=F i*(2:ℚ)^(d i))
    (lowerF : ∀i,32/33≤F i)
    (tail : ∀i,i≠0 → F i≤1 ∧ ∃b u : ℕ,Odd b ∧ 3≤b ∧ 2≤u ∧
         1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (upperF : ∀i,F i≤1+1/(2:ℚ)^51) (recipF : ∀i,1≤(1+1/(2:ℚ)^51)*F i) : False := by
  classical
  obtain ⟨T,v,sub,part,closed,unique,square,sumv,spend,arange,rates⟩ :=
    E11TwoForest.data hQ E C d F source degrees head next lowerF tail
  let A (i : Fin 2) := abundance (T i)
  let W (i : Fin 2) := ∑q∈T i,(q+1).factorization 3
  let rate (u : ℕ) : ℚ := if u=1 then 3/2 else if u=2 then 9/8 else if u=4 then 81/64
    else if u=6 then 729/512 else 2187/2048
  have choice (i : Fin 2) : v i=1 ∨ v i=2 ∨ v i=4 ∨ v i=6 ∨ v i=7 := by
    rcases rates i with h|h|h|h|h <;> omega
  have value (i : Fin 2) : A i*F i=rate (v i) := by
    rcases rates i with h|h|h|h|h <;> obtain ⟨eq,eq'⟩ := h <;> simpa [rate,A,eq] using eq'
  have bound (i : Fin 2) : rate (v i)-1/(2:ℚ)^50≤A i ∧ A i≤rate (v i)+1/(2:ℚ)^50 := by
    apply E11TwoScalar.window (zero_le_one.trans (arange i).1) (arange i).2.le _ (value i) (upperF i) (recipF i)
    rcases choice i with h|h|h|h|h <;> norm_num [rate,h]
  have sum : v 0+v 1=8 := by simpa [Fin.sum_univ_two] using sumv
  have indices (i : Fin 2) : i=0 ∨ i=1 := by omega
  have both {i j : Fin 2} (sep : i≠j) : v i+v j=8 := by
    rcases indices i with rfl|rfl <;> rcases indices j with rfl|rfl <;> omega
  have ordinary (i : Fin 2) (q : ℕ) (hq : q∈T i) := hQ q (sub i hq)
  have uniq (i : Fin 2) (q : ℕ) (hq : q∈T i) (p : ℕ) (hp : p∈T i) (r : ℕ) (hr : r∈T i) :=
    unique q (sub i hq) p (sub i hp) r (sub i hr)
  have incA (i : Fin 2) {S : Finset ℕ} (inc : S⊆T i) : abundance S≤A i := by
    have one (q : ℕ) (hq : q∈T i) : (1:ℚ)≤((q:ℚ)+1)/q :=
      (one_le_div (show (0:ℚ)<q by exact_mod_cast (ordinary i q hq).1.pos)).2 (by linarith)
    exact prod_le_prod_of_subset_of_one_le inc (fun q h => zero_le_one.trans (one q (inc h)))
      (fun q h _ => one q h)
  have separate {i j : Fin 2} (diff : i≠j) {q : ℕ} (hi : q∈T i) : q∉T j := by
    intro hj
    exact diff ((part q (sub i hi)).unique hi hj)
  have across {q : ℕ} (hq : q∈Q) (away : q∉T 0) : q∈T 1 := by
    obtain ⟨i,hi,_⟩ := part q hq
    rcases indices i with rfl|rfl
    · exact False.elim (away hi)
    · exact hi
  have cost (i : Fin 2) : W i≤v i := by
    have h:=spend i
    change W i+_≤v i at h
    omega
  have cost0 : W 0+1≤v 0 := by simpa [W] using spend 0
  have bans (i : Fin 2) : Disjoint (T i) ({3,7,17,67,83,331,661}:Finset ℕ) :=
    disjoint_left.mpr (fun _ h => disjoint_left.mp fixed (sub i h))
  have abFive : abundance {5}=6/5 := by decide +kernel
  have abEleven : abundance {11}=12/11 := by decide +kernel
  have abBoth : abundance {5,11}=72/55 := by decide +kernel
  have nineteen (i : Fin 2) (hc : v i=1) : False := by
    have atI (q : ℕ) (qh : q∈Q) (ql : 12/11≤abundance {q}) : q∈T i := by
      by_contra outside
      obtain ⟨j,qj,_⟩:=part q qh
      have diff : i≠j := by rintro rfl; exact outside qj
      have g7 : v j=7 := by have s := both diff; omega
      have hL := ql.trans (incA j (show ({q}:Finset ℕ)⊆T j by simpa using qj))
      have hU := (bound j).2
      rw [g7] at hU
      norm_num [rate] at hU
      linarith
    have f := atI 5 five (by rw [abFive]; norm_num)
    have e := atI 11 eleven (by rw [abEleven])
    have take : ({5,11}:Finset ℕ)⊆T i := by simp [insert_subset_iff,f,e]
    have two := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3) take
      (fun _ _ _ => Nat.zero_le _)
    rw [show (∑p∈({5,11}:Finset ℕ),(p+1).factorization 3)=2 by decide +kernel] at two
    change 2≤W i at two
    have c := cost i
    omega
  have lowTwo (i : Fin 2) (hc : v i=2) : False := by
    have win : (9/8-1/(2:ℚ)^50)≤A i ∧ A i≤9/8+1/(2:ℚ)^50 := by simpa [rate,hc] using bound i
    have awayFive : 5∉T i := by
      intro h5
      have h := incA i (show ({5}:Finset ℕ)⊆T i by simpa using h5)
      rw [abFive] at h
      linarith [win.2]
    have wc : W i≤2 := (cost i).trans hc.le
    by_cases has : 11∈T i
    · have form : (∏q∈T i,(1+1/(q:ℚ)))=A i := by
        apply prod_congr rfl
        intro q hq
        have nz : (q:ℚ)≠0 := by exact_mod_cast (ordinary i q hq).1.ne_zero
        field_simp
      apply E11NineEnd.no_window (T i) (ordinary i) has (closed i) (uniq i) (square i) wc
      · intro w2
        have ni : i≠0 := by
          rintro rfl
          change W 0=2 at w2
          omega
        rw [form]
        have mon := mul_le_mul_of_nonneg_left (tail i ni).1 (zero_le_one.trans (arange i).1)
        have val : A i*F i=9/8 := by simpa [rate,hc] using value i
        change A i*F i≤A i*1 at mon
        linarith
      · rw [form]; linarith [win.1]
      · exact form ▸ win.2
    · apply E11SquareEndpoint.two_charges_impossible (ordinary i) (closed i) (uniq i) (square i) _ wc win.1 win.2
      apply disjoint_left.mpr
      intro q hq mem
      simp only [mem_insert,mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl
      · exact disjoint_left.mp (bans i) hq (by decide)
      · exact awayFive hq
      · exact disjoint_left.mp (bans i) hq (by decide)
      · exact has hq
      · exact disjoint_left.mp (bans i) hq (by decide)
  have v4 (i : Fin 2) : v i=4 := by
    have atLeast (x : ℕ) (c : x=1 ∨ x=2 ∨ x=4 ∨ x=6 ∨ x=7) (n1 : x≠1) (n2 : x≠2) : 4≤x := by
      rcases c with bad|bad|eq|eq|eq
      · exact False.elim (n1 bad)
      · exact False.elim (n2 bad)
      · omega
      · omega
      · omega
    have lo0 := atLeast (v 0) (choice 0) (nineteen 0) (lowTwo 0)
    have lo1 := atLeast (v 1) (choice 1) (nineteen 1) (lowTwo 1)
    have z0 : v 0=4 := by omega
    have z1 : v 1=4 := by omega
    rcases indices i with rfl|rfl
    · exact z0
    · exact z1
  have inp (i : Fin 2) (u : ℕ) (wc : W i≤u) : E11BalancedNumeric.Inputs (T i) u := by
    have win := bound i
    rw [v4] at win
    exact ⟨ordinary i,wc,closed i,uniq i,square i,by simpa [rate,E11BalancedNumeric.low,A] using win.1,
      by simpa [rate,E11BalancedNumeric.high,A] using win.2⟩
  have cannotShare (i : Fin 2) (e : 11∈T i) : 5∉T i := by
    intro f
    have s : ({5,11}:Finset ℕ)⊆T i := by simp [insert_subset_iff,f,e]
    have bothA := incA i s
    rw [abBoth] at bothA
    have upper := (bound i).2
    rw [v4] at upper
    norm_num [rate] at upper
    linarith
  have thr : W 0≤3 := by have h:=v4 0; omega
  have four : W 1≤4 := (cost 1).trans (v4 1).le
  have bz : 11∉T 0 := by
    intro ee
    have missing := cannotShare 0 ee
    apply E11BalancedElevenThree.exclusion (inp 0 3 thr) ee
    rw [show ({3,5,7,17,67,83,331,661}:Finset ℕ)=insert 5 {3,7,17,67,83,331,661} by decide]
    exact disjoint_insert_right.mpr ⟨missing,bans 0⟩
  have e1 := across eleven bz
  have no51 := cannotShare 1 e1
  have f0 : 5∈T 0 := by
    by_contra no
    exact no51 (across five no)
  let D : Finset ℕ := insert 5 {3,7,17,67,83,331,661}
  have d1 : Disjoint (T 1) D := disjoint_insert_right.mpr ⟨no51,bans 1⟩
  have imp (q : ℕ) (reject : Disjoint (T 1) (insert q D) → False) : q∈T 1 := by
    by_contra out
    exact reject (disjoint_insert_right.mpr ⟨out,d1⟩)
  have h23 : 23∈T 1 := imp 23 (fun h => E11BalancedNo23.exclusion (inp 1 4 four) e1 (by
    rwa [show ({3,5,7,17,23,67,83,331,661}:Finset ℕ)=insert 23 D by decide]))
  have h31 : 31∈T 1 := imp 31 (fun h => E11BalancedNo31.exclusion (inp 1 4 four) e1 (by
    rwa [show ({3,5,7,17,31,67,83,331,661}:Finset ℕ)=insert 31 D by decide]))
  have h47 : 47∈T 1 := imp 47 (fun h => E11BalancedNo47.exclusion (inp 1 4 four) e1 (by
    rwa [show ({3,5,7,17,47,67,83,331,661}:Finset ℕ)=insert 47 D by decide]))
  apply E11BalancedFiveThree.exclusion (inp 0 3 thr) f0
  rw [show ({3,7,11,17,23,31,47,67,83,331,661}:Finset ℕ)=
    insert 47 (insert 31 (insert 23 (insert 11 {3,7,17,67,83,331,661}))) by decide]
  exact disjoint_insert_right.mpr ⟨separate (by decide : (1:Fin 2)≠0) h47,disjoint_insert_right.mpr
    ⟨separate (by decide : (1:Fin 2)≠0) h31,disjoint_insert_right.mpr
    ⟨separate (by decide : (1:Fin 2)≠0) h23,disjoint_insert_right.mpr ⟨bz,bans 0⟩⟩⟩⟩

theorem no_two_factors (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) {b r : ℕ} (ob : Odd b) (orr : Odd r)
    (hb : 51≤b) (hr : 2≤r) (eq : padicValNat 2 n=b*r) : False := by
  obtain ⟨Q,hQ,h5,h11,missing,E⟩:=E11Multiplicity.stripped_separated n perfect repeated eleven five odd
  obtain ⟨C,d,F,source,deg,head,next,lower,tail,upper,recip⟩:=E11TwoTower.two_stages ob orr hb hr
  rw [eq] at E
  exact impossible hQ h5 h11 missing E C d F source deg head next lower tail upper recip

end E11PairFinal

namespace E11PairFinal

private theorem two_large_factors {a : ℕ} (oa : Odd a) (large : 50^2<a) (composite : ¬a.Prime) :
    ∃ b r : ℕ, Odd b ∧ Odd r ∧ 51≤b ∧ 2≤r ∧ a=b*r := by
  have nz : a≠0 := by omega
  have equation := Nat.prod_primeFactorsList nz
  have factors : ∀p∈a.primeFactorsList,p.Prime := fun _ h => Nat.prime_of_mem_primeFactorsList h
  generalize he : a.primeFactorsList=L at equation factors
  rcases L with _|⟨p,L⟩
  · simp at equation; omega
  rcases L with _|⟨q,L⟩
  · have pp := factors p (by simp)
    simp at equation
    exact False.elim (composite (equation ▸ pp))
  have p2 := (factors p (by simp)).two_le
  have q2 := (factors q (by simp)).two_le
  let u := q*L.prod
  have eq : a=p*u := by simpa [u] using equation.symm
  have nl : L.prod≠0 := by intro h; simp [u,h] at eq; omega
  have u2 : 2≤u := q2.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero nl))
  obtain ⟨op,ou⟩ := Nat.odd_mul.mp (eq ▸ oa)
  by_cases h : 51≤p
  · exact ⟨p,u,op,ou,h,u2,eq⟩
  · have hu : 51≤u := by
      by_contra! w
      have hi := Nat.mul_le_mul (show p≤50 by omega) (show u≤50 by omega)
      norm_num at hi large
      omega
    exact ⟨u,p,ou,op,hu,p2,eq.trans (Nat.mul_comm _ _)⟩

theorem prime_when_large (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) (large : 50^2<padicValNat 2 n) :
    (padicValNat 2 n).Prime := by
  by_contra composite
  obtain ⟨b,r,ob,orr,hb,hr,eq⟩:=two_large_factors (Nat.odd_iff.mpr odd) large composite
  exact no_two_factors n perfect repeated eleven five odd ob orr hb hr eq

theorem square_bound (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (five : 5∣n) (odd : padicValNat 2 n%2=1) (square : ∃p : ℕ, p.Prime ∧ padicValNat 2 n=p^2) :
    padicValNat 2 n≤2500 := by
  by_contra! huge
  have h := prime_when_large n perfect repeated eleven five odd (by norm_num; exact huge)
  obtain ⟨p,pp,eq⟩:=square
  rw [eq,pow_two] at h
  exact (Nat.not_prime_mul pp.ne_one pp.ne_one) h

end E11PairFinal

end E1052E11Composite

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  refine ⟨2500,?_⟩
  intro n perfect repeated eleven _ _ _ five _ _ odd _ _ square
  exact E1052E11Composite.E11PairFinal.square_bound n perfect repeated eleven five odd square
