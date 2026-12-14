import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H4_R1

/-!
For the exponent-eleven normalized balance in the class eight modulo
sixteen, nineteen is forced by the published certificate of @kaleidoKurt
for the sibling reduction ending H3.R3.H1 (the public no-nineteen proof
is included below with its certificate). The normalization and its prime
successor rules are from #41536 and #35627. The numerical checker in that
proof credits #42675.

Splitting off any proper divisor of the odd cofactor forces Mersenne
membership in the zero-charge geometric quotient. The other orientation
would require two disjoint components to contain 8191, as the three new
finite certificates verify. The common source above five then excludes
two distinct head primes. A prime cube fails the residue condition for
its square. Thus the three- and four-factor cases here are impossible.
The dyadic and component decomposition follows #54273.
-/

namespace E11Even19Reduction
open Finset
/-- Three abundance windows for simple odd primes with unique incoming edges. -/
def LocalTest : Prop :=
  ∀ T : Finset ℕ, (∀ p∈T,p.Prime ∧ p≠2 ∧ p≠3) →
    Disjoint T ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) →
    (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) →
    (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) →
    (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) →
    let w := ∑p∈T,(p+1).factorization 3
    let A : ℚ := ∏p∈T,((p:ℚ)+1)/p
    let window (r : ℚ) := r-1/(2:ℚ)^50≤A ∧ A≤r+1/(2:ℚ)^50
    (w≤2 → window (9/8) → 5∉T → False) ∧
    (w≤2 → window (2313/2048) → 5∉T → 8191∈T) ∧
    (w≤4 → window (81/64) → 5∈T → 19∈T → 8191∈T)
end E11Even19Reduction

/- Generic finite certificate checker adapted from PR #42675. -/
namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => Nat.ble d H)
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,Nat.ble_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => Nat.blt lo p && Nat.ble p hi)
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    by simp [Nat.blt_eq, Nat.ble_eq, hlo, hhi]⟩
private theorem list_prod_pos (l : List Nat) (hp : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    exact Nat.mul_pos (hp c (by simp)).pos (ih (fun d hd => hp d (by simp [hd])))
private theorem list_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hc := hp c (by simp)
    have hcs : ∀ d ∈ cs, d.Prime := fun d hd => hp d (by simp [hd])
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (list_prod_pos cs hcs).ne',
      Finsupp.add_apply, ih hnd hcs, hc.factorization, Finsupp.single_apply]
    by_cases he : q=c
    · subst q
      simp [hnot]
    · simp [he,Ne.symm he]
private theorem form_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k*3^j*l.prod).factorization q =
      (if q=2 then k else 0)+(if q=3 then j else 0)+(if q∈l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (3:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (list_prod_pos l hp).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
    list_factorization l hn hp]
  simp only [Finsupp.single_apply]
  by_cases hq2 : q=2 <;> by_cases hq3 : q=3 <;> simp_all [eq_comm]
theorem divisor_form {n K b : Nat} {slots : List Nat}
    (hn : n ≠ 0) (heven : 2 ∣ n) (hnd : slots.Nodup)
    (hp : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (hdvd : n ∣ 2^K*3^b*slots.prod) :
    ∃ k j : Nat, 1 ≤ k ∧ k ≤ K ∧ j ≤ b ∧
      n = 2^k*3^j*(slots.filter (fun c => decide (c ∣ n))).prod := by
  classical
  let k := n.factorization 2
  let j := n.factorization 3
  let C := slots.filter (fun c => decide (c ∣ n))
  have hpr : ∀ c ∈ slots, c.Prime := fun c hc => (hp c hc).1
  have hCpr : ∀ c ∈ C, c.Prime := fun c hc => hpr c (List.mem_filter.mp hc).1
  have hCnd : C.Nodup := List.Nodup.filter _ hnd
  have hM : 2^K*3^b*slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (list_prod_pos slots hpr).ne'
  have hD := (Nat.factorization_prime_le_iff_dvd hn hM).mpr hdvd
  have hbound (q : Nat) (hq : q.Prime) :
      n.factorization q ≤ (if q=2 then K else 0)+(if q=3 then b else 0)+
        (if q∈slots then 1 else 0) := by
    have h := hD q hq
    rwa [form_factorization slots hnd hpr] at h
  have h2 : 2 ∉ slots := fun hc => by have := (hp 2 hc).2; omega
  have h3 : 3 ∉ slots := fun hc => by have := (hp 3 hc).2; omega
  have hC2 : 2 ∉ C := fun hc => h2 (List.mem_filter.mp hc).1
  have hC3 : 3 ∉ C := fun hc => h3 (List.mem_filter.mp hc).1
  have hk : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven
  have hkK : k ≤ K := by simpa [k,h2] using hbound 2 Nat.prime_two
  have hjb : j ≤ b := by simpa [j,h3] using hbound 3 Nat.prime_three
  refine ⟨k,j,hk,hkK,hjb,?_⟩
  apply Nat.eq_of_factorization_eq hn
    (mul_ne_zero (by positivity) (list_prod_pos C hCpr).ne')
  intro q
  rw [form_factorization C hCnd hCpr]
  by_cases hq2 : q=2
  · subst q
    simp [k,hC2]
  · by_cases hq3 : q=3
    · subst q
      simp [j,hC3]
    · simp only [if_neg hq2,if_neg hq3,zero_add]
      by_cases hq : q.Prime
      · have hb := hbound q hq
        simp only [if_neg hq2,if_neg hq3,zero_add] at hb
        by_cases hqn : q ∣ n
        · have hl := (hq.dvd_iff_one_le_factorization hn).mp hqn
          have hmem : q ∈ slots := by
            by_contra hnot
            rw [if_neg hnot] at hb
            omega
          have hmC : q ∈ C := List.mem_filter.mpr ⟨hmem,decide_eq_true_eq.mpr hqn⟩
          rw [if_pos hmC]
          rw [if_pos hmem] at hb
          omega
        · have hnot : q ∉ C := fun hm => hqn (decide_eq_true_eq.mp (List.mem_filter.mp hm).2)
          rw [if_neg hnot,Nat.factorization_eq_zero_of_not_dvd hqn]
      · have hnot : q ∉ C := fun hc => hq (hCpr q hc)
        rw [if_neg hnot,Nat.factorization_eq_zero_of_not_prime _ hq]
theorem candidate_of_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (heven : 2 ∣ p+1) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*3^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  obtain ⟨k,j,hk,hkK,hj,hf⟩ := divisor_form (by omega : p+1 ≠ 0) heven hnd hs hdvd
  exact candidate_of_form (fun c => decide (c ∣ p+1))
    (fun c hc => (hs c hc).1.pos) hk hkK hj hlo hhi hf
theorem candidate_of_prime_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 5 ≤ c)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*3^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact candidate_of_dvd hnd hs (Nat.dvd_of_mod_eq_zero (by omega)) hlo hhi hdvd
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if Nat.beq e 0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(if Nat.beq (e%2) 0 then 1 else a)) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      have hbe : Nat.beq e 0 = false := by cases e with | zero => exact absurd rfl he0 | succ _ => rfl
      have hpow : (if Nat.beq (e%2) 0 then 1 else a) = a^(e%2) := by
        rcases Nat.mod_two_eq_zero_or_one e with hm | hm <;> simp [hm]
      simp only [modPow, hbe, Bool.false_eq_true, ↓reduceIte, hpow]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  Nat.blt 1 a && Nat.blt a p && Nat.blt (p-1) (2^fuel) && !(Nat.beq (modPow p a fuel (p-1)) 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  simp only [fermatReject, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨ha,hap⟩,hfuel⟩,hbad⟩ := h
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def fermatBases : List Nat := [2]
def trialReject (p : Nat) : Bool :=
  (Nat.beq (p % 3) 0 && Nat.blt 3 p) || (Nat.beq (p % 5) 0 && Nat.blt 5 p) ||
  (let g := Nat.gcd p 1086305282573001491; Nat.blt 1 g && Nat.blt g p)
def autoReject (fuel p : Nat) : Bool :=
  trialReject p || fermatBases.any (fermatReject fuel p)
theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  intro hp
  simp only [trialReject, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h1) with h | h <;> omega
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h1) with h | h <;> omega
  · rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p 1086305282573001491) with h | h <;> omega
theorem autoReject_sound {fuel p : Nat} (h : autoReject fuel p = true) : ¬ p.Prime := by
  unfold autoReject at h
  rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp h with h | h
  · exact trialReject_sound h
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
    exact fermatReject_sound ha
def cover (ps : List Nat) (skip reject : Nat → Bool) (edges : List Nat) : Bool :=
  ps.all fun p => edges.contains p || skip p || reject p
theorem cover_sound {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps)
    (hskip : skip p = false) (hreject : reject p = false) : p ∈ edges := by
  unfold cover at hcheck
  have h := (List.all_eq_true.mp hcheck) p hp
  simpa [hskip,hreject] using h
theorem cover_prime {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps) (hpr : p.Prime)
    (hskip : skip p = false) (hr : ∀ q, reject q = true → ¬ q.Prime) :
    p ∈ edges := by
  cases hb : reject p with
  | false => exact cover_sound hcheck hp hskip hb
  | true => exact False.elim (hr p hb hpr)
end Core243Event
namespace Core243Large
structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩
structure Cfg where
  lower : Frac
  upper : Frac
  K : Nat
  fixed : List Nat
  lowerDen : 0 < lower.d
  upperDen : 0 < upper.d
def ltL (cfg : Cfg) (a : Frac) : Bool :=
  Nat.blt (a.n*cfg.lower.d) (cfg.lower.n*a.d)
def ltU (cfg : Cfg) (a : Frac) : Bool :=
  Nat.blt (a.n*cfg.upper.d) (cfg.upper.n*a.d)
structure St where
  last : Nat
  slots : List Nat
  b : Nat
  w : Frac
  deriving DecidableEq, Repr
structure Edge where
  p : Nat
  k : Nat
  j : Nat
  consumed : List Nat
  deriving DecidableEq, Repr
def init (cfg : Cfg) : St :=
  ⟨3,[],3,cfg.fixed.foldl (fun acc p => acc.mul (aWeight p)) ⟨1,1⟩⟩
def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩
def cap (s : St) (x : Nat) : Frac :=
  s.slots.foldl (fun acc c => acc.mul (bWeight (max (x+1) (2*c-1))))
    ((s.w.mul (mt x)).mul ((bWeight (x+1)).pow s.b))
def next (s : St) (e : Edge) : St :=
  let slots := s.slots.filter (fun c => !(e.consumed.contains c))
  ⟨e.p, slots ++ [e.p], s.b-e.j, s.w.mul (aWeight e.p)⟩
def cand (cfg : Cfg) (s : St) (lo hi : Nat) : List Nat :=
  Core243Event.candidates cfg.K s.b lo hi s.slots
def skip (cfg : Cfg) (s : St) (p : Nat) : Bool :=
  cfg.fixed.contains p || !(ltU cfg (s.w.mul (aWeight p)))
def shape (s : St) (e : Edge) : Bool :=
  decide (1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup) &&
  e.consumed.all s.slots.contains &&
  decide (e.p+1 = 2^e.k * 3^e.j * e.consumed.prod)
def checkPrune (cfg : Cfg) (s : St) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n) &&
  ltL cfg s.w && ltL cfg (cap s s.last)
def checkBranch (cfg : Cfg) (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  ltL cfg (cap s hi) &&
  Core243Event.cover (cand cfg s lo hi) (skip cfg s)
    (Core243Event.autoReject cfg.K) (es.map Edge.p) && es.all (shape s)
structure Rules (cfg : Cfg) (V : St → Prop) : Prop where
  prune : ∀ s, checkPrune cfg s = true → ¬ V s
  branch : ∀ s lo hi es, checkBranch cfg s lo hi es = true →
    (∀ e ∈ es, ¬ V (next s e)) → ¬ V s
structure Valid (cfg : Cfg) (s : St) (T : Finset Nat) : Prop where
  last_ge : 3 ≤ s.last
  slots_nodup : s.slots.Nodup
  slots_prime : ∀ q ∈ s.slots, q.Prime ∧ 5 ≤ q ∧ q ≤ s.last
  future_prime : ∀ p ∈ T, p.Prime ∧ 5 ≤ p ∧ s.last < p
  children : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 →
    c ∈ s.slots.toFinset ∪ T
  unique_supply : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
    c ∣ p+1 → c ∣ p'+1 → p = p'
  square_free_supply : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
    ¬ c*c ∣ p+1
  excluded : ∀ p ∈ T, p ∉ cfg.fixed
  budget : ¬ 3^(s.b+1) ∣ ∏ p ∈ T, (p+1)
  weight_pos : 0 < s.w.n ∧ 0 < s.w.d
  weight_lo : cfg.lower.val ≤ s.w.val * ∏ p ∈ T, (1+1/(p:ℚ))
  weight_hi : s.w.val * ∏ p ∈ T, (1+1/(p:ℚ)) < cfg.upper.val
def Viable (cfg : Cfg) (s : St) : Prop := ∃ T : Finset Nat, Valid cfg s T
variable {cfg : Cfg}
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
theorem budget_kernel3 {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h : 3 ^ (e + 1) ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) : False := by
  have h1 : (2 ^ m + 1) * ∏ p ∈ S, (p + 1) ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := by
    have := mul_dvd_mul_left (2 ^ m + 1) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
    exact this.trans ⟨1 + 3 ^ e, by ring⟩
  have h2 := h.trans h1
  rw [E, pow_succ] at h2
  have e1 : 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p = 3 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [e1] at h2
  exact three_not_dvd_rhs hP h3P (Nat.dvd_of_mul_dvd_mul_left (by positivity) h2)
private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem aw_anti {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) :
    AW q ≤ AW p := by
  unfold AW
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hq' : (0 : ℚ) < q := by linarith
  exact add_le_add_right (one_div_le_one_div_of_le hp' hpq') _
private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]
private theorem val_pow (a : Frac) (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp [Frac.pow, Frac.val, div_pow]
private theorem val_a {p : Nat} (hp : 0 < p) : (aWeight p).val = AW p := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [aWeight, Frac.val, AW, Nat.cast_add, Nat.cast_one]
  field_simp
private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]
private theorem val_pos {a : Frac} (hn : 0 < a.n) (hd : 0 < a.d) :
    0 < a.val := by
  exact div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)
private theorem ltL_iff {a : Frac} (hd : 0 < a.d) :
    ltL cfg a = true ↔ a.val < cfg.lower.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hL : (0:ℚ) < cfg.lower.d := by exact_mod_cast cfg.lowerDen
  rw [ltL, Nat.blt_eq]
  change (a.n*cfg.lower.d < cfg.lower.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.lower.n:ℚ)/cfg.lower.d
  rw [div_lt_div_iff₀ hd' hL]
  constructor <;> intro h <;> exact_mod_cast h
private theorem ltU_iff {a : Frac} (hd : 0 < a.d) :
    ltU cfg a = true ↔ a.val < cfg.upper.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hU : (0:ℚ) < cfg.upper.d := by exact_mod_cast cfg.upperDen
  rw [ltU, Nat.blt_eq]
  change (a.n*cfg.upper.d < cfg.upper.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.upper.n:ℚ)/cfg.upper.d
  rw [div_lt_div_iff₀ hd' hU]
  constructor <;> intro h <;> exact_mod_cast h
private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]
private theorem fold_den (l : List Nat) (f : Nat → Frac) (a : Frac)
    (ha : 0 < a.d) (hf : ∀ p ∈ l, 0 < (f p).d) :
    0 < (l.foldl (fun acc p => acc.mul (f p)) a).d := by
  induction l generalizing a with
  | nil => exact ha
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.mul_pos ha (hf p (by simp))
    · intro q hq
      exact hf q (by simp [hq])
private theorem mt_den (x : Nat) : 0 < (mt x).d := by
  unfold mt
  apply fold_den
  · decide
  · intro p hp
    have hp2 := mValues_ge p hp
    split
    · change 0 < p-1
      omega
    · decide
private theorem cap_den {s : St} {x : Nat} (hx : 3 ≤ x) (hd : 0 < s.w.d) :
    0 < (cap s x).d := by
  unfold cap
  apply fold_den
  · change 0 < (s.w.d * (mt x).d) * (x+1-1)^s.b
    exact Nat.mul_pos (Nat.mul_pos hd (mt_den x)) (pow_pos (by omega) _)
  · intro p hp
    change 0 < max (x+1) (2*p-1)-1
    have := le_max_left (x+1) (2*p-1)
    omega
private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))
private theorem cap_val {s : St} {x : Nat} (hx : 3 ≤ x) (hn : s.slots.Nodup) :
    (cap s x).val = s.w.val * (mt x).val * BW (x+1)^s.b *
      ∏ c ∈ s.slots.toFinset, BW (max (x+1) (2*c-1)) := by
  unfold cap
  rw [fold_val, val_mul, val_mul, val_pow, val_b (by omega)]
  rw [List.prod_toFinset _ hn]
  have hmap : s.slots.map (fun p => (bWeight (max (x+1) (2*p-1))).val) =
      s.slots.map (fun p => BW (max (x+1) (2*p-1))) := by
    apply List.map_congr_left
    intro p hp
    exact val_b (by have := le_max_left (x+1) (2*p-1); omega)
  rw [hmap]
private theorem weight_prod_ge (T : Finset Nat) : 1 ≤ ∏ p ∈ T, AW p := by
  exact Finset.one_le_prod (fun p hp => aw_ge p)
private theorem budget_sum {s : St} {T : Finset Nat} (h : Valid cfg s T) :
    ∑ p ∈ T, (p+1).factorization 3 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_three.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega
private theorem budget_card {s : St} {T R : Finset Nat} (h : Valid cfg s T)
    (hR : R ⊆ T) (h3 : ∀ p ∈ R, 3 ∣ p+1) : R.card ≤ s.b := by
  calc
    R.card = ∑ p ∈ R, (1 : Nat) := by simp
    _ ≤ ∑ p ∈ R, (p+1).factorization 3 :=
      Finset.sum_le_sum (fun p hp => one_le_fact3 (by omega) (h3 p hp))
    _ ≤ ∑ p ∈ T, (p+1).factorization 3 :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => Nat.zero_le _)
    _ ≤ s.b := budget_sum h
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega
theorem sharp_sound {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {x : Nat} (hx : s.last ≤ x) (hTx : ∀ p ∈ T, x < p) :
    s.w.val * (∏ p ∈ T, AW p) ≤ (cap s x).val := by
  classical
  have hx3 : 3 ≤ x := h.last_ge.trans hx
  let O := s.slots.toFinset
  have hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p ∧ p ≤ x := by
    intro p hp
    have h' := h.slots_prime p (List.mem_toFinset.mp hp)
    exact ⟨h'.1,h'.2.1,h'.2.2.trans hx⟩
  have hdis : Disjoint O T := Finset.disjoint_left.mpr (fun p hp hpt =>
    (not_lt_of_ge (hO p hp).2.2) (hTx p hpt))
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2.1
    · exact (h.future_prime p hp).2.1
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact h.children p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
      rw [if_pos ho]
      have hb := bw_ge (p := max (x+1) (2*p-1)) (by have := le_max_left (x+1) (2*p-1); omega)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (h.future_prime p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact h.unique_supply p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (h.future_prime p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (max (x+1) (2*g p-1)) from if_pos hco]
        have hmax : max (x+1) (2*g p-1) ≤ p := max_le (by have := hTx p ht; omega) (by omega)
        exact mul_le_mul_of_nonneg_left (B_anti (by have := le_max_left (x+1) (2*g p-1); omega) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (max (x+1) (2*p-1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (max (x+1) (2*p-1))) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR
  have hb3 : (∏ p ∈ R3, BW p) ≤ BW (x+1)^s.b := by
    apply prod_le_pow_of_card (bw_ge (by omega))
    · intro p hp
      have hpx := hTx p (hR3 hp)
      exact ⟨(bw_pos (by omega)).le, B_anti (by omega) (by omega)⟩
    · exact budget_card h hR3 (fun p hp => (Finset.mem_filter.mp hp).2)
  have hbM : (∏ p ∈ RM, BW p) ≤ (mt x).val := by
    have hmer : ∀ p ∈ RM, ∃ k, p+1 = 2^k := by
      intro p hp
      have hr := (Finset.mem_filter.mp hp).1
      have hg1 := (Finset.mem_filter.mp hr).2
      have h3 := (Finset.mem_filter.mp hp).2
      have hno : ∀ c : Nat, c.Prime → c ≠ 2 → ¬ c ∣ p+1 := by
        intro c hc hc2 hd
        have h' := (hg p).2.1 hg1 c hc hc2 hd
        have : c = 3 := by simpa using h'
        exact h3 (this ▸ hd)
      exact two_pow_of_no_odd_prime hno
    exact mersenne_large x RM (fun p hp => (h.future_prime p (hRM hp)).1)
      hmer (fun p hp => hTx p (hRM hp))
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := hTx p (hRM hp); omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ BW (x+1)^s.b * (mt x).val := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg (pow_nonneg (bw_pos (by omega)).le _)
  have hslotnonneg : 0 ≤ ∏ p ∈ O, BW (max (x+1) (2*p-1)) :=
    Finset.prod_nonneg (fun p _ => (bw_pos (by have := le_max_left (x+1) (2*p-1); omega)).le)
  have hfinal := mul_le_mul_of_nonneg_left (hTbound.trans
    (mul_le_mul_of_nonneg_left hRcap hslotnonneg)) (val_pos h.weight_pos.1 h.weight_pos.2).le
  rw [cap_val hx3 h.slots_nodup]
  calc
    _ ≤ s.w.val * ((∏ p ∈ O, BW (max (x + 1) (2 * p - 1))) * (BW (x + 1) ^ s.b * (mt x).val)) := hfinal
    _ = _ := by ring
private theorem prime_list_pos (l : List Nat) (hl : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    exact Nat.mul_pos (hl c (by simp)).pos (ih (fun q hq => hl q (by simp [hq])))
private theorem prime_list_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (by simp)
    have htl : ∀ a ∈ l, a.Prime := fun a ha => hl a (by simp [ha])
    have hnd := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (prime_list_pos l htl).ne',
      Finsupp.add_apply, ih hnd.2 htl, hc.factorization, Finsupp.single_apply]
    by_cases hqc : q = c
    · subst q
      simp [hnd.1]
    · simp [hqc, Ne.symm hqc]
private theorem form_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k * 3^j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 3 then j else 0) +
        (if q ∈ l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (3:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (prime_list_pos l hl).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    prime_list_fact l hn hl]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq3 : q = 3 <;> simp_all [eq_comm]
private theorem least_children {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r)
    {c : Nat} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) (hd : c ∣ p+1) :
    c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc3 hd) with ho | ht
  · exact List.mem_toFinset.mp ho
  · have hlt := child_lt (h.future_prime p hp).1
      (by have := (h.future_prime p hp).2.1; omega) hc hc2 hd
    exact False.elim ((not_lt_of_ge (hmin c ht)) hlt)
private theorem least_dvd {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r) (hhi : p+1 ≤ 2^cfg.K) :
    p+1 ∣ 2^cfg.K * 3^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^cfg.K * 3^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2:Nat) ≠ 3 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq3 : q = 3
    · subst q
      have hbound : (p+1).factorization 3 ≤ s.b :=
        (Finset.single_le_sum (f := fun p => (p+1).factorization 3)
          (fun _ _ => Nat.zero_le _) hp).trans (budget_sum h)
      simp only [show (3:Nat) ≠ 2 by decide, if_false, if_true, zero_add]
      exact hbound.trans (Nat.le_add_right _ _)
    · simp only [if_neg hq2, if_neg hq3, zero_add]
      by_cases hd : q ∣ p+1
      · have hm := least_children h hp hmin hq hq2 hq3 hd
        rw [if_pos hm]
        have hs := h.square_free_supply p hp q hq hq2 hq3
        rw [← pow_two, hq.pow_dvd_iff_le_factorization (by omega)] at hs
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
private theorem edge_shape {s : St} {e : Edge} (hs : shape s e = true) :
    1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup ∧
    (∀ c ∈ e.consumed, c ∈ s.slots) ∧
    e.p+1 = 2^e.k * 3^e.j * e.consumed.prod := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc] at hs
  rcases hs with ⟨hk,hj,hn,hsub,he⟩
  exact ⟨hk,hj,hn,fun c hc => by simpa using hsub c hc,he⟩
private theorem next_slots_mem {s : St} {e : Edge} {c : Nat} :
    c ∈ (next s e).slots ↔
      (c ∈ s.slots ∧ c ∉ e.consumed) ∨ c = e.p := by
  simp [next,List.mem_filter]
private theorem advance {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {e : Edge} (hp : e.p ∈ T) (hmin : ∀ r ∈ T, e.p ≤ r)
    (hs : shape s e = true) : Valid cfg (next s e) (T.erase e.p) := by
  classical
  obtain ⟨hk,hj,hn,hsub,he⟩ := edge_shape hs
  have hpp := h.future_prime e.p hp
  have hcons : ∀ c ∈ e.consumed, c.Prime ∧ 5 ≤ c ∧ c ≤ s.last :=
    fun c hc => h.slots_prime c (hsub c hc)
  have hjexact : (e.p+1).factorization 3 = e.j := by
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    have h3 : 3 ∉ e.consumed := fun hc => by have := (hcons 3 hc).2.1; omega
    simp [h3]
  have hdcons : ∀ c ∈ e.consumed, c ∣ e.p+1 := by
    intro c hc
    have hc' := hcons c hc
    have hc2 : c ≠ 2 := by omega
    have hc3 : c ≠ 3 := by omega
    apply (hc'.1.dvd_iff_one_le_factorization (by omega)).mpr
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    simp [hc2,hc3,hc]
  have hnewnodup : (next s e).slots.Nodup := by
    let l := s.slots.filter (fun c => !(e.consumed.contains c))
    have hl : l.Nodup := List.Nodup.filter _ h.slots_nodup
    have hnp : e.p ∉ l := by
      intro hm
      have ho : e.p ∈ s.slots := (List.mem_filter.mp hm).1
      have hle := (h.slots_prime e.p ho).2.2
      omega
    change (l ++ [e.p]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hl,by simp,?_⟩
    intro a ha b hb hab
    have hb' : b = e.p := by simpa using hb
    exact hnp ((hab.trans hb') ▸ ha)
  have hnextprime : ∀ r ∈ T.erase e.p, r.Prime ∧ 5 ≤ r ∧ e.p < r := by
    intro r hr
    obtain ⟨hne,hrT⟩ := Finset.mem_erase.mp hr
    have hr' := h.future_prime r hrT
    exact ⟨hr'.1,hr'.2.1,lt_of_le_of_ne (hmin r hrT) (Ne.symm hne)⟩
  have hweight : (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) =
      s.w.val * ∏ r ∈ T, AW r := by
    change (s.w.mul (aWeight e.p)).val * _ = _
    rw [val_mul, val_a (by omega), mul_assoc, ← Finset.mul_prod_erase T AW hp]
  refine ⟨?_,hnewnodup,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 3 ≤ e.p
    omega
  · intro c hc
    rcases next_slots_mem.mp hc with ⟨ho,_⟩ | rfl
    · obtain ⟨hpr,h5,hle⟩ := h.slots_prime c ho
      exact ⟨hpr,h5,by change c ≤ e.p; omega⟩
    · exact ⟨hpp.1,hpp.2.1,le_rfl⟩
  · exact hnextprime
  · intro r hr c hc hc2 hc3 hd
    have hrT := Finset.mem_of_mem_erase hr
    have hrne := Finset.ne_of_mem_erase hr
    rcases Finset.mem_union.mp (h.children r hrT c hc hc2 hc3 hd) with ho | ht
    · apply Finset.mem_union.mpr
      left
      apply List.mem_toFinset.mpr
      apply next_slots_mem.mpr
      left
      refine ⟨List.mem_toFinset.mp ho,?_⟩
      intro hccons
      exact hrne (h.unique_supply r hrT e.p hp c hc hc2 hc3 hd (hdcons c hccons))
    · by_cases hcp : c = e.p
      · subst c
        apply Finset.mem_union.mpr
        left
        apply List.mem_toFinset.mpr
        apply next_slots_mem.mpr
        right
        exact rfl
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hcp,ht⟩))
  · intro r hr r' hr' c hc hc2 hc3 hd hd'
    exact h.unique_supply r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') c hc hc2 hc3 hd hd'
  · intro r hr c hc hc2 hc3
    exact h.square_free_supply r (Finset.mem_of_mem_erase hr) c hc hc2 hc3
  · intro r hr
    exact h.excluded r (Finset.mem_of_mem_erase hr)
  · intro hbad
    have h0 : (∏ r ∈ T.erase e.p, (r+1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r _ => by omega)
    change 3^(s.b-e.j+1) ∣ ∏ r ∈ T.erase e.p, (r+1) at hbad
    have hf := (Nat.prime_three.pow_dvd_iff_le_factorization h0).mp hbad
    have hall := budget_sum h
    rw [Nat.factorization_prod_apply (fun r _ => by omega)] at hf
    rw [← Finset.add_sum_erase T (fun r => (r+1).factorization 3) hp, hjexact] at hall
    omega
  · change 0 < s.w.n*(e.p+1) ∧ 0 < s.w.d*e.p
    exact ⟨Nat.mul_pos h.weight_pos.1 (by omega),Nat.mul_pos h.weight_pos.2 (by omega)⟩
  · change cfg.lower.val ≤ (next s e).w.val * ∏ r ∈ T.erase e.p, AW r
    rw [hweight]
    exact h.weight_lo
  · change (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) < cfg.upper.val
    rw [hweight]
    exact h.weight_hi
theorem rulesViable (cfg : Cfg) : Rules cfg (Viable cfg) := by
  classical
  constructor
  · intro s hck hv
    obtain ⟨T,h⟩ := hv
    simp only [checkPrune, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    have hlt := (ltL_iff (cfg := cfg) (cap_den h.last_ge h.weight_pos.2)).mp hck.2.2.2.2
    have hcap := sharp_sound h (le_refl _) (fun p hp => (h.future_prime p hp).2.2)
    exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt
  · intro s lo hi es hck hclosed hv
    obtain ⟨T,h⟩ := hv
    simp only [checkBranch, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    rcases hck with ⟨hx,hd,hn,hlo,hhi,hhiK,hw,hloCheck,hhiCheck,hcand,hshape⟩
    have hwlt := (ltL_iff (cfg := cfg) h.weight_pos.2).mp hw
    have hT : T.Nonempty := by
      by_contra hne
      have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hWL := h.weight_lo
      rw [hzero, Finset.prod_empty, mul_one] at hWL
      exact (not_lt_of_ge hWL) hwlt
    let p := T.min' hT
    have hp : p ∈ T := Finset.min'_mem T hT
    have hmin : ∀ r ∈ T, p ≤ r := fun r hr => Finset.min'_le T r hr
    obtain ⟨hppPrime,hpp5,hppLast⟩ := h.future_prime p hp
    have hwpos := val_pos h.weight_pos.1 h.weight_pos.2
    have hweight : s.w.val * AW p ≤ s.w.val * ∏ r ∈ T, AW r := by
      rw [← Finset.mul_prod_erase T AW hp]
      apply mul_le_mul_of_nonneg_left _ hwpos.le
      have hh := weight_prod_ge (T.erase p)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hh)]
    have hltU : s.w.val * AW p < cfg.upper.val := hweight.trans_lt h.weight_hi
    have hplo : lo < p := by
      rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hloCheck with he | he
      · have he' : lo = s.last := by simpa using he
        omega
      · have hnlt : ltU cfg (s.w.mul (aWeight lo)) ≠ true := by
          intro hh
          simp [hh] at he
        have hlo0 : 0 < lo := by omega
        have hloDen : 0 < (s.w.mul (aWeight lo)).d :=
          Nat.mul_pos h.weight_pos.2 hlo0
        have hge : cfg.upper.val ≤ s.w.val * AW lo := by
          by_contra! hlt
          apply hnlt
          apply (ltU_iff (cfg := cfg) hloDen).mpr
          rw [val_mul,val_a hlo0]
          exact hlt
        by_contra! hple
        have hl := mul_le_mul_of_nonneg_left (aw_anti (by omega : 0 < p) hple) hwpos.le
        exact (not_lt_of_ge (hge.trans hl)) hltU
    have hphi : p ≤ hi := by
      by_contra! hlt
      have hcap := sharp_sound h hhi (fun r hr => lt_of_lt_of_le hlt (hmin r hr))
      have hlt' := (ltL_iff (cfg := cfg) (cap_den (by omega : 3 ≤ hi) h.weight_pos.2)).mp hhiCheck
      exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt'
    have hdiv := least_dvd h hp hmin (by omega : p+1 ≤ 2^cfg.K)
    have hraw : p ∈ cand cfg s lo hi :=
      Core243Event.candidate_of_prime_dvd h.slots_nodup
        (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩)
        hppPrime hpp5 hplo hphi hdiv
    have hdpos : 0 < (s.w.mul (aWeight p)).d :=
      Nat.mul_pos h.weight_pos.2 (by omega : 0 < p)
    have hpass : ltU cfg (s.w.mul (aWeight p)) = true := by
      apply (ltU_iff (cfg := cfg) hdpos).mpr
      rw [val_mul,val_a (by omega)]
      exact hltU
    have hskip : skip cfg s p = false := by
      simp [skip,h.excluded p hp,hpass]
    have hpcand : p ∈ es.map Edge.p :=
      Core243Event.cover_prime hcand hraw hppPrime hskip
        (fun q hq => Core243Event.autoReject_sound hq)
    obtain ⟨e,he,hep⟩ := List.mem_map.mp hpcand
    have hp' : e.p ∈ T := by rw [hep]; exact hp
    have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
    exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩
end Core243Large

/- Numerical search parameters for the exponent-eleven case without 19. -/
namespace ElevenNo19Cert
open Core243Large
def cfg : Cfg := ⟨⟨8857349999999955713,4428700000000000000⟩,⟨177147,88574⟩,
  41,[7,11,17,43,67,83,257,331,661,19],by decide,by decide⟩
def root : St := ⟨3,[],6,⟨24626369560117248,17600441976049009⟩⟩
end ElevenNo19Cert

/- The exponent-eleven balance supplies the numerical search's initial state.
The nine-prime normalization is due to the authors of PRs 35627 and 41536. -/
namespace OMA.ElevenInitial
open Core243Large Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

abbrev fixedPrimes : Finset ℕ := {7,17,67,83,331,661,257,43,11}
abbrev NineBalance (a : ℕ) (R : Finset ℕ) : Prop :=
  (2^a+1)*2^18*(∏ p ∈ R,(p+1)) = 2^(a+1)*(3^6*257)*(∏ p ∈ R,p)
def root : St := ⟨3,[],6,⟨24626369560117248,17600441976049009⟩⟩

theorem balance_weight {a : ℕ} {R : Finset ℕ} (hR : ∀ p∈R,p.Prime)
    (E : NineBalance a R) :
    root.w.val * (∏ p ∈ R,(1+1/(p:ℚ))) =
      (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) := by
  have pr : 0 < ∏ p ∈ R,(p:ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast (hR p hp).pos)
  have eq : (∏ p ∈ R,(1+1/(p:ℚ))) = (∏ p ∈ R,((p:ℚ)+1))/(∏ p ∈ R,(p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (hR p hp).ne_zero
    field_simp
  rw [eq]
  have hc := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hc
  rw [pow_succ] at hc
  change (24626369560117248/17600441976049009:ℚ)*_ = _
  field_simp [pr.ne', (show (2:ℚ)^a+1 ≠ 0 by positivity)]
  norm_num at hc ⊢
  nlinarith only [hc]

theorem valid (cfg : Cfg) {a : ℕ} {R : Finset ℕ}
    (hR : ∀ p∈R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 fixedPrimes)
    (used : ∀ p∈R, ¬257 ∣ p+1) (E : NineBalance a R)
    (budget : ∑ p ∈ R,(p+1).factorization 3 ≤ 6)
    (excluded : ∀ p∈R, p ∉ cfg.fixed)
    (low : cfg.lower.val ≤ (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1))
    (high : (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) < cfg.upper.val) :
    Valid cfg root R := by
  have all (p : ℕ) (hp : p∈R) := And.intro (hR p hp).1 (hR p hp).2.1
  have denom (c : ℕ) (hc : c.Prime) (hd : c ∣ 3^6*257) : c ∈ ({3,257}:Finset ℕ) := by
    rcases hc.dvd_mul.mp hd with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp h]
  obtain ⟨child,_,unique,_,_,square,_,_⟩ := facts all denom E
  have weight := balance_weight (fun p hp => (hR p hp).1) E
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_, excluded, ?_, by decide, ?_, ?_⟩
  · simp [root]
  · intro p hp
    obtain ⟨prime,h2,hf⟩ := hR p hp
    have h3 : p ≠ 3 := fun e => hf (mem_insert.mpr (Or.inl e))
    have ge : 5 ≤ p := by
      have := prime.two_le
      by_contra! small
      have h4 : p=4 := by omega
      rw [h4] at prime
      norm_num at prime
    exact ⟨prime,ge,show 3<p by omega⟩
  · intro p hp c hc h2 h3 div
    have ne : c ≠ 257 := by rintro rfl; exact used p hp div
    have here := child c hc h2 (by simp [h3,ne]) p hp div
    exact mem_union.mpr (Or.inr here)
  · intro p hp p' hp' c hc h2 h3 div div'
    have ne : c ≠ 257 := by rintro rfl; exact used p hp div
    exact unique c hc h2 (by simp [h3,ne]) p hp p' hp' div div'
  · intro p hp c hc h2 h3 div
    have d := (dvd_mul_right c c).trans div
    have ne : c ≠ 257 := by rintro rfl; exact used p hp d
    exact square c hc h2 (by simp [h3,ne]) p hp div
  · intro dv
    have nz (p : ℕ) (_ : p∈R) : p+1 ≠ 0 := by omega
    have v := (Nat.prime_three.pow_dvd_iff_le_factorization (n:=∏ p ∈ R,(p+1))
      (Finset.prod_ne_zero_iff.mpr nz)).mp dv
    rw [Nat.factorization_prod_apply nz] at v
    change 6+1 ≤ _ at v
    omega
  · exact weight.symm ▸ low
  · exact weight.symm ▸ high

end OMA.ElevenInitial

namespace OMA.ElevenInitial
open Core243Large Finset

theorem no19_window {a : Nat} (ha : 262 ≤ a) :
    ElevenNo19Cert.cfg.lower.val ≤ (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) ∧
    (2*3^11/(3^11+1):ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) < ElevenNo19Cert.cfg.upper.val := by
  have pw : (2:ℚ)^64 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) (by omega)
  have hd : 0 < (2:ℚ)^a + 1 := by positivity
  constructor
  · rw [le_div_iff₀ hd]
    norm_num [ElevenNo19Cert.cfg, Frac.val] at pw ⊢
    linarith
  · rw [div_lt_iff₀ hd]
    norm_num [ElevenNo19Cert.cfg, Frac.val]

end OMA.ElevenInitial

/- Consequences of a closed no-19 certificate. -/
namespace OMA.ElevenInitial
open Core243Large Finset

theorem nineteen_in_normalized
    (closed : ¬Viable ElevenNo19Cert.cfg ElevenNo19Cert.root) {a : ℕ} {R : Finset ℕ}
    (ha : 262 ≤ a) (hR : ∀ p∈R, p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 fixedPrimes)
    (used : ∀ p∈R, ¬257 ∣ p+1) (bal : NineBalance a R)
    (budget : ∑ p ∈ R,(p+1).factorization 3 ≤ 6) : 19 ∈ R := by
  by_contra miss
  obtain ⟨low,high⟩ := no19_window ha
  apply closed
  refine ⟨R,valid ElevenNo19Cert.cfg hR used bal budget ?_ low high⟩
  intro p hp
  have exc := (hR p hp).2.2
  have ne19 : p ≠ 19 := by rintro rfl; exact miss hp
  simp only [ElevenNo19Cert.cfg,List.mem_cons,List.not_mem_nil,or_false]
  simp only [fixedPrimes,mem_insert,mem_singleton,not_or] at exc
  tauto

end OMA.ElevenInitial

namespace ElevenNo19Cert
open Core243Large

private def divPow (d : Nat) : Nat → Nat → Nat × Nat
  | 0, x => (0, x)
  | fuel + 1, x => if Nat.beq (x % d) 0 then let (k, r) := divPow d fuel (x / d); (k + 1, r) else (0, x)

private def mkEdge (K b : Nat) (slots : List Nat) (p : Nat) : Edge :=
  let (k, r1) := divPow 2 K (p + 1)
  let (j, r2) := divPow 3 b r1
  ⟨p, k, j, slots.filter (fun c => Nat.beq (r2 % c) 0)⟩

private def findLo (cfg : Cfg) (s : St) : Nat :=
  let num := s.w.n * cfg.upper.d
  let lhs := cfg.upper.n * s.w.d
  if Nat.blt num lhs then
    let lo := num / (lhs - num)
    if Nat.blt s.last lo && !(ltU cfg (s.w.mul (aWeight lo))) then lo else s.last
  else s.last

private def mtFast (x : Nat) : Frac :=
  if Nat.blt x 3 then ⟨822752278660603021077484591278675252491367932816789931674304512, 284654391015671825885041607400842687625539941245720936424921875⟩
  else if Nat.blt x 7 then ⟨411376139330301510538742295639337626245683966408394965837152256, 284654391015671825885041607400842687625539941245720936424921875⟩
  else if Nat.blt x 31 then ⟨102844034832575377634685573909834406561420991602098741459288064, 94884797005223941961680535800280895875179980415240312141640625⟩
  else if Nat.blt x 127 then ⟨6427752177035961102167848369364650410088811975131171341205504, 6325653133681596130778702386685393058345332027682687476109375⟩
  else if Nat.blt x 8191 then ⟨100433627766186892221372630771322662657637687111424552206336, 100407192598120573504423847407704651719767175042582340890625⟩
  else if Nat.blt x 131071 then ⟨24519928653854221733733552434404946937899825954937634816, 24519460951921995971776275313236789186756330901729509375⟩
  else if Nat.blt x 524287 then ⟨374144419156711147060143317175368453031918731001856, 374142991560570625952182426386462030773729013530625⟩
  else if Nat.blt x 2147483647 then ⟨1427247692705959881058285969449495136382746624, 1427247691376731882797490020280770536591589375⟩
  else if Nat.blt x 2305843009213693951 then ⟨1329227995784915872903807060280344576, 1329227995784915870597964051066650625⟩
  else ⟨1152921504606846976, 1152921504606846975⟩

private def capFast (s : St) (x : Nat) : Frac :=
  s.slots.foldl (fun acc c =>
    let m := if Nat.blt (x + 1) (2 * c - 1) then 2 * c - 1 else x + 1
    acc.mul ⟨m + 1, m - 1⟩)
    ((s.w.mul (mtFast x)).mul ((bWeight (x + 1)).pow s.b))

private def binHi (cfg : Cfg) (s : St) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if Nat.blt (lo + 1) hi then
      let mid := (lo + hi) / 2
      if ltL cfg (capFast s mid) then binHi cfg s fuel lo mid else binHi cfg s fuel mid hi
    else hi

private def growHi (cfg : Cfg) (s : St) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x => if ltL cfg (capFast s x) then x else growHi cfg s fuel (2 * x)

private def findHi (cfg : Cfg) (s : St) : Nat :=
  if ltL cfg (capFast s s.last) then s.last
  else
    let gap := cfg.lower.n * s.w.d - s.w.n * cfg.lower.d
    let est := max (s.last + 1) ((2 * (s.b + s.slots.length + 1) * s.w.n * cfg.lower.d) / max 1 gap)
    binHi cfg s 2 s.last (growHi cfg s 40 est)

private def checkHead (cfg : Cfg) (s : St) (lo hi : Nat) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi + 1 ≤ 2 ^ cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  ltL cfg (cap s hi)

private def findEdges (cfg : Cfg) (s : St) (lo hi : Nat) : List Edge :=
  ((cand cfg s lo hi).filter (fun p =>
    !(skip cfg s p) && !(Core243Event.autoReject cfg.K p))).map (mkEdge cfg.K s.b s.slots)

private theorem cover_filter (ps : List Nat) (sk rej : Nat → Bool) (f : Nat → Edge)
    (hf : ∀ p, (f p).p = p) :
    Core243Event.cover ps sk rej (((ps.filter (fun p => !sk p && !rej p)).map f).map Edge.p) = true := by
  rw [Core243Event.cover, List.all_eq_true]
  intro p hp
  cases hsk : sk p with
  | true => simp
  | false =>
    cases hrej : rej p with
    | true => simp
    | false =>
      have hmem : p ∈ ((ps.filter (fun q => !sk q && !rej q)).map f).map Edge.p :=
        List.mem_map.mpr ⟨f p, List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hsk, hrej]⟩, rfl⟩, hf p⟩
      rw [List.contains_iff_mem.mpr hmem]; simp

private theorem checkBranch_of_head (cfg : Cfg) (s : St) (lo hi : Nat)
    (h1 : checkHead cfg s lo hi = true)
    (h2 : (findEdges cfg s lo hi).all (shape s) = true) :
    checkBranch cfg s lo hi (findEdges cfg s lo hi) = true := by
  simp only [checkBranch, checkHead, Bool.and_eq_true] at h1 ⊢
  exact ⟨⟨⟨⟨⟨h1.1.1.1, h1.1.1.2⟩, h1.1.2⟩, h1.2⟩, cover_filter _ _ _ _ (fun _ => rfl)⟩, h2⟩

private def dfs (cfg : Cfg) : Nat → St → Bool
  | 0, _ => false
  | fuel + 1, s =>
    let lo := findLo cfg s
    let hi := findHi cfg s
    let es := findEdges cfg s lo hi
    checkHead cfg s lo hi && es.all (shape s) && es.all (fun e => dfs cfg fuel (next s e))

private theorem dfs_sound (cfg : Cfg) : ∀ fuel s, dfs cfg fuel s = true → ¬ Viable cfg s
  | 0, _, h => by simp [dfs] at h
  | fuel + 1, s, h => by
    simp only [dfs, Bool.and_eq_true] at h
    exact (rulesViable cfg).branch s _ _ _ (checkBranch_of_head cfg s _ _ h.1.1 h.1.2)
      fun e he => dfs_sound cfg fuel (next s e) (List.all_eq_true.mp h.2 e he)

private def step (cfg : Cfg) (s : St) : List Edge :=
  let lo := findLo cfg s; findEdges cfg s lo (findHi cfg s)

private def go (cfg : Cfg) (s : St) (i : Nat) : St :=
  match (step cfg s)[i]? with | some e => next s e | none => s

private def checkSkip (cfg : Cfg) (s : St) (skip : List Nat) : Bool :=
  let lo := findLo cfg s
  let hi := findHi cfg s
  let es := findEdges cfg s lo hi
  checkHead cfg s lo hi && es.all (shape s) &&
    es.zipIdx.all (fun (e, i) => skip.contains i || dfs cfg 30 (next s e))

private theorem checkSkip_sound (s : St) (skip : List Nat)
    (h : checkSkip cfg s skip = true)
    (hs : ∀ i ∈ skip, ¬ Viable cfg (go cfg s i)) : ¬ Viable cfg s := by
  simp only [checkSkip, Bool.and_eq_true] at h
  refine (rulesViable cfg).branch s _ _ _ (checkBranch_of_head cfg s _ _ h.1.1 h.1.2) ?_
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hmem : ((findEdges cfg s (findLo cfg s) (findHi cfg s))[i]'hi, i) ∈
      (findEdges cfg s (findLo cfg s) (findHi cfg s)).zipIdx := by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩
  have hchk := List.all_eq_true.mp h.2 _ hmem
  rcases Bool.or_eq_true_iff.mp hchk with hskip | hdfs
  · have hgo : go cfg s i = next s ((findEdges cfg s (findLo cfg s) (findHi cfg s))[i]'hi) := by
      simp [go, step, hi]
    exact hgo ▸ hs i (List.contains_iff_mem.mp hskip)
  · exact dfs_sound cfg 30 _ hdfs

private theorem cut1 (s : St) (i : Nat) (h1 : ¬ Viable cfg (go cfg s i))
    (h : checkSkip cfg s [i] = true) : ¬ Viable cfg s :=
  checkSkip_sound s [i] h fun j hj => by simp at hj; subst hj; exact h1

private theorem cut2 (s : St) (i j : Nat)
    (h1 : ¬ Viable cfg (go cfg s i)) (h2 : ¬ Viable cfg (go cfg s j))
    (h : checkSkip cfg s [i, j] = true) : ¬ Viable cfg s :=
  checkSkip_sound s [i, j] h fun k hk => by
    simp at hk; rcases hk with rfl | rfl; exact h1; exact h2

private theorem cut3 (s : St) (i j l : Nat)
    (h1 : ¬ Viable cfg (go cfg s i)) (h2 : ¬ Viable cfg (go cfg s j))
    (h3 : ¬ Viable cfg (go cfg s l))
    (h : checkSkip cfg s [i, j, l] = true) : ¬ Viable cfg s :=
  checkSkip_sound s [i, j, l] h fun k hk => by
    simp at hk; rcases hk with rfl | rfl | rfl; exact h1; exact h2; exact h3

private theorem cut4 (s : St) (i j l m : Nat)
    (h1 : ¬ Viable cfg (go cfg s i)) (h2 : ¬ Viable cfg (go cfg s j))
    (h3 : ¬ Viable cfg (go cfg s l)) (h4 : ¬ Viable cfg (go cfg s m))
    (h : checkSkip cfg s [i, j, l, m] = true) : ¬ Viable cfg s :=
  checkSkip_sound s [i, j, l, m] h fun k hk => by
    simp at hk; rcases hk with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4

private theorem cut5 (s : St) (i j l m n : Nat)
    (h1 : ¬ Viable cfg (go cfg s i)) (h2 : ¬ Viable cfg (go cfg s j))
    (h3 : ¬ Viable cfg (go cfg s l)) (h4 : ¬ Viable cfg (go cfg s m))
    (h5 : ¬ Viable cfg (go cfg s n))
    (h : checkSkip cfg s [i, j, l, m, n] = true) : ¬ Viable cfg s :=
  checkSkip_sound s [i, j, l, m, n] h fun k hk => by
    simp at hk; rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

private def s0 := go cfg root 1
private def s1 := go cfg s0 1
private def s2 := go cfg s1 0
private def s3 := go cfg s2 1
private def s4 := go cfg s3 3
private def s5 := go cfg s4 1
private def s6 := go cfg s5 2
private def s7 := go cfg s6 0
private def s8 := go cfg s7 0
private def s9 := go cfg s8 2
private def s10 := go cfg s9 1
private def s11 := go cfg s3 5
private def s12 := go cfg s11 2
private def s13 := go cfg s12 3
private def s14 := go cfg s13 0
private def s15 := go cfg s14 2
private def s16 := go cfg s11 5
private def s17 := go cfg s1 6
private def s18 := go cfg s17 0
private def s19 := go cfg s18 1
private def s20 := go cfg s19 4
private def s21 := go cfg s20 0
private def s22 := go cfg s21 6
private def s23 := go cfg s21 10
private def s24 := go cfg s23 10
private def s25 := go cfg s20 3
private def s26 := go cfg s25 0
private def s27 := go cfg s26 0
private def s28 := go cfg s27 3
private def s29 := go cfg s28 1
private def s30 := go cfg s29 2
private def s31 := go cfg s26 4
private def s32 := go cfg s31 4
private def s33 := go cfg s32 0
private def s34 := go cfg s33 2
private def s35 := go cfg s34 0
private theorem g0 : dfs cfg 30 (go cfg s30 2) = true ∧ checkSkip cfg s2 [1, 5] = true ∧ dfs cfg 30 (go cfg s22 8) = true ∧ checkSkip cfg s34 [0] = true ∧ checkSkip cfg s9 [1] = true ∧ checkSkip cfg s17 [0] = true := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
private theorem g1 : dfs cfg 30 (go cfg s10 3) = true ∧ checkSkip cfg s21 [0, 6, 9, 10] = true ∧ dfs cfg 30 (go cfg s15 3) = true ∧ checkSkip cfg s7 [0] = true ∧ checkSkip cfg s12 [3] = true ∧ checkSkip cfg root [1] = true := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
private theorem g2 : dfs cfg 30 (go cfg s35 4) = true ∧ checkSkip cfg s23 [1, 10] = true ∧ checkSkip cfg s32 [0] = true ∧ checkSkip cfg s30 [2] = true ∧ checkSkip cfg s11 [2, 5] = true ∧ checkSkip cfg s8 [2] = true := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
private theorem g3 : dfs cfg 30 (go cfg s24 2) = true ∧ checkSkip cfg s3 [3, 5] = true ∧ checkSkip cfg s20 [0, 3] = true ∧ checkSkip cfg s35 [4] = true ∧ checkSkip cfg s1 [0, 6] = true ∧ checkSkip cfg s28 [1] = true := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
private theorem g4 : dfs cfg 30 (go cfg s16 0) = true ∧ checkSkip cfg s22 [8] = true ∧ checkSkip cfg s27 [3] = true ∧ checkSkip cfg s25 [0] = true ∧ checkSkip cfg s6 [0] = true ∧ checkSkip cfg s10 [3] = true := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
private theorem g5 : dfs cfg 30 (go cfg s21 0) = true ∧ checkSkip cfg s0 [1] = true ∧ dfs cfg 30 (go cfg s21 9) = true ∧ dfs cfg 30 (go cfg s23 1) = true ∧ checkSkip cfg s24 [2] = true ∧ checkSkip cfg s4 [1] = true := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
private theorem g6 : checkSkip cfg s31 [4] = true ∧ checkSkip cfg s18 [1] = true ∧ checkSkip cfg s13 [0] = true ∧ checkSkip cfg s19 [4] = true ∧ checkSkip cfg s16 [0] = true ∧ checkSkip cfg s33 [2] = true := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
private theorem g7 : checkSkip cfg s15 [3] = true ∧ checkSkip cfg s14 [2] = true ∧ dfs cfg 30 (go cfg s2 5) = true ∧ checkSkip cfg s29 [2] = true ∧ checkSkip cfg s26 [0, 4] = true ∧ checkSkip cfg s5 [2] = true := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem close : ¬ Viable cfg root := cut1 root 1 (cut1 s0 1 (cut2 s1 0 6 (cut2 s2 1 5 (cut2 s3 3 5 (cut1 s4 1 (cut1 s5 2 (cut1 s6 0 (cut1 s7 0 (cut1 s8 2 (cut1 s9 1 (cut1 s10 3 (dfs_sound cfg 30 (go cfg s10 3) (g1.1)) (g4.2.2.2.2.2)) (g0.2.2.2.2.1)) (g2.2.2.2.2.2)) (g1.2.2.2.1)) (g4.2.2.2.2.1)) (g7.2.2.2.2.2)) (g5.2.2.2.2.2)) (cut2 s11 2 5 (cut1 s12 3 (cut1 s13 0 (cut1 s14 2 (cut1 s15 3 (dfs_sound cfg 30 (go cfg s15 3) (g1.2.2.1)) (g7.1)) (g7.2.1)) (g6.2.2.1)) (g1.2.2.2.2.1)) (cut1 s16 0 (dfs_sound cfg 30 (go cfg s16 0) (g4.1)) (g6.2.2.2.2.1)) (g2.2.2.2.2.1)) (g3.2.1)) (dfs_sound cfg 30 (go cfg s2 5) (g7.2.2.1)) (g0.2.1)) (cut1 s17 0 (cut1 s18 1 (cut1 s19 4 (cut2 s20 0 3 (cut4 s21 0 6 9 10 (dfs_sound cfg 30 (go cfg s21 0) (g5.1)) (cut1 s22 8 (dfs_sound cfg 30 (go cfg s22 8) (g0.2.2.1)) (g4.2.1)) (dfs_sound cfg 30 (go cfg s21 9) (g5.2.2.1)) (cut2 s23 1 10 (dfs_sound cfg 30 (go cfg s23 1) (g5.2.2.2.1)) (cut1 s24 2 (dfs_sound cfg 30 (go cfg s24 2) (g3.1)) (g5.2.2.2.2.1)) (g2.2.1)) (g1.2.1)) (cut1 s25 0 (cut2 s26 0 4 (cut1 s27 3 (cut1 s28 1 (cut1 s29 2 (cut1 s30 2 (dfs_sound cfg 30 (go cfg s30 2) (g0.1)) (g2.2.2.2.1)) (g7.2.2.2.1)) (g3.2.2.2.2.2)) (g4.2.2.1)) (cut1 s31 4 (cut1 s32 0 (cut1 s33 2 (cut1 s34 0 (cut1 s35 4 (dfs_sound cfg 30 (go cfg s35 4) (g2.1)) (g3.2.2.2.1)) (g0.2.2.2.1)) (g6.2.2.2.2.2)) (g2.2.2.1)) (g6.1)) (g7.2.2.2.2.1)) (g4.2.2.2.1)) (g3.2.2.1)) (g6.2.2.2.1)) (g6.2.1)) (g0.2.2.2.2.2)) (g3.2.2.2.2.1)) (g5.2.1)) (g1.2.2.2.2.2)
end ElevenNo19Cert

namespace E11Even19Numerics

namespace E5RemainderLeaves
open Finset

def abundance (S : Finset ℕ) : ℚ := ∏p∈S,(((p:ℚ)+1)/p)
def cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

def smallMersenne : Finset ℕ := {3,7,31,127,8191,131071,524287}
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

end E5RemainderLeaves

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

def lowerAt (target : ℚ) : ℚ := target-1/(2:ℚ)^50
def upperAt (target : ℚ) : ℚ := target+1/(2:ℚ)^50
abbrev low := lowerAt (81/64)
abbrev high := upperAt (81/64)

structure ComponentInputs (target : ℚ) (Q : Finset ℕ) (v : ℕ) : Prop where
  valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3
  cost : (∑p∈Q,(p+1).factorization 3)≤v
  closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q
  unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r
  square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1
  lower : lowerAt target≤abundance Q
  upper : abundance Q≤upperAt target

abbrev Inputs (Q : Finset ℕ) (v : ℕ) := ComponentInputs (81/64) Q v

def j0 : Finset ℕ := ∅
def j1 : Finset ℕ := {524287}
def j2 : Finset ℕ := {131071,524287}
def j3 : Finset ℕ := {8191,131071,524287}
def j4 : Finset ℕ := {127,131071,524287}
def j5 : Finset ℕ := {127,8191,131071,524287}

def Bad (Q K D : Finset ℕ) : Prop := K ⊆ Q → Disjoint Q D → False

theorem br {Q K D : Finset ℕ} (p : ℕ)
    (hL : Bad Q (insert p K) D) (hR : Bad Q K (insert p D)) : Bad Q K D :=
  fun sub ban => if h : p ∈ Q then hL (insert_subset_iff.mpr ⟨h, sub⟩) ban
    else hR sub (disjoint_insert_right.mpr ⟨h, ban⟩)

def gcdFac (p M : ℕ) : Bool :=
  let g := Nat.gcd p M; 1 < g && g < p

def hasFac (p : ℕ) : Bool :=
  (p % 2 == 0 && 2 < p) || (p % 3 == 0 && 3 < p) || (p % 5 == 0 && 5 < p) ||
  (p % 7 == 0 && 7 < p) || (p % 11 == 0 && 11 < p) || (p % 13 == 0 && 13 < p) ||
  (p % 19 == 0 && 19 < p) || gcdFac p 8250429840029849 || gcdFac p 813861513039240375552966733661

private theorem not_prime_of_mod {p d : ℕ} (hd : 1 < d) (h : (p % d == 0 && d < p) = true) : ¬ p.Prime := by
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.1) with h1 | h2 <;> omega

private theorem not_prime_of_gcd {p M : ℕ} (h : gcdFac p M = true) : ¬ p.Prime := by
  dsimp only [gcdFac] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro hp
  rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p M) with h1 | h2 <;> omega

private theorem not_prime_of_hasFac {p : ℕ} (h : hasFac p = true) : ¬ p.Prime := by
  unfold hasFac at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((((((h|h)|h)|h)|h)|h)|h)|h)|h
  · exact not_prime_of_mod (by omega) h
  · exact not_prime_of_mod (by omega) h
  · exact not_prime_of_mod (by omega) h
  · exact not_prime_of_mod (by omega) h
  · exact not_prime_of_mod (by omega) h
  · exact not_prime_of_mod (by omega) h
  · exact not_prime_of_mod (by omega) h
  · exact not_prime_of_gcd h
  · exact not_prime_of_gcd h

/- The known odd part already scales every candidate. Only exponents up to the
first power of two that passes the particular parent threshold need testing. -/
def validFast (target : ℚ) (K D J : Finset ℕ) (v g z : ℕ) (f : ℕ → ℕ) : Prop :=
  let R := roots K
  let used := ∑ p ∈ K, (p + 1).factorization 3
  let t := v - used
  used ≤ v ∧
  (∀ p ∈ J, 2 ≤ p) ∧ (∀ q ∈ R, 2 ≤ f q ∧ f q ≤ 2^30) ∧ (2 ≤ g ∧ g ≤ 2^30) ∧
  (∀ p ∈ smallMersenne, p ∈ K ∨ p ∈ D ∨ p ∈ J ∨ upperAt target < abundance K * (((p : ℚ) + 1) / p)) ∧
  0 < z ∧ upperAt target < abundance K * (((z : ℚ) + 1) / z) ∧
  (∀ W ∈ R.powerset, ∀ c : Fin (t + 1),
    let scale := 3 ^ c.val * (∏ q ∈ W, q)
    let limit := if wn : W.Nonempty then f (W.min' wn) else g
    let endExp := (limit / scale).log2 + 1
    limit < 2 ^ endExp * scale ∧
      ∀ e : Fin endExp, let p := 2 ^ e.val * scale - 1
        limit ≤ p ∨ (W = ∅ ∧ c.val = 0) ∨ p ∈ K ∨ p ∈ D ∨
        (0 < p ∧ p ≤ z) ∨ hasFac p = true) ∧
  abundance K * (((∏ q ∈ R, cap (f q)) * cap g ^ t) * ((∏ p ∈ J, cap p) * (536870912 / 536870908))) < lowerAt target

instance (target : ℚ) (K D J : Finset ℕ) (v g z : ℕ) (f : ℕ → ℕ) :
    Decidable (validFast target K D J v g z f) := by
  unfold validFast
  dsimp only
  infer_instance

theorem L {target : ℚ} {Q K D : Finset ℕ} {v : ℕ} (h : ComponentInputs target Q v)
    (J : Finset ℕ) (g z : ℕ) (f : ℕ → ℕ)
    (ok : validFast target K D J v g z f := by decide +kernel) : Bad Q K D := by
  intro sub ban
  obtain ⟨hused, jpos, sz, gs, ms, zp, cut, verified, gap⟩ := ok
  have budget : (∑ p ∈ Q \ K, (p + 1).factorization 3) ≤ v - ∑ p ∈ K, (p + 1).factorization 3 := by
    have dif : (∑ p ∈ Q \ K, (p + 1).factorization 3) + (∑ p ∈ K, (p + 1).factorization 3) =
        ∑ p ∈ Q, (p + 1).factorization 3 := sum_sdiff sub
    have total := h.cost
    omega
  have ready := E5RemainderLeaves.multi_upper (K := K) (D := D) (J := J) (hi := upperAt target)
    (t := v - ∑ p ∈ K, (p + 1).factorization 3) (g := g)
    f sub ban h.valid budget h.closed h.unique h.square h.upper jpos sz gs ms (by
      intro W hw c e
      let scale := 3 ^ c.val * (∏ q ∈ W, q)
      let limit := if wn : W.Nonempty then f (W.min' wn) else g
      let endExp := (limit / scale).log2 + 1
      have localCover := verified W hw c
      change limit < 2 ^ endExp * scale ∧ _ at localCover
      simp only [Nat.mul_assoc]
      by_cases inside : e.val < endExp
      · rcases localCover.2 ⟨e.val, inside⟩ with a | a | a | a | a | hf
        · exact Or.inl a
        · exact Or.inr (Or.inl a)
        · exact Or.inr (Or.inr (Or.inl a))
        · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
        · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cut.trans_le ?_)))))
          apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
          let p := 2 ^ e.val * scale - 1
          have hz : (0 : ℚ) < z := by exact_mod_cast zp
          have hp : (0 : ℚ) < p := by exact_mod_cast a.1
          apply (div_le_div_iff₀ hz hp).2
          have q : (p : ℚ) ≤ z := by exact_mod_cast a.2
          change ((z : ℚ) + 1) * p ≤ ((p : ℚ) + 1) * z
          nlinarith only [q]
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (not_prime_of_hasFac hf)))))
      · left
        have grow : (2 : ℕ) ^ endExp * scale ≤ 2 ^ e.val * scale :=
          Nat.mul_le_mul_right scale (Nat.pow_le_pow_right (by decide) (by omega))
        have lt : limit < 2 ^ e.val * scale := lt_of_lt_of_le localCover.1 grow
        change limit ≤ 2 ^ e.val * scale - 1
        omega)
  exact (not_lt_of_ge h.lower) (ready.trans_lt gap)

theorem Lc {target : ℚ} {Q K D : Finset ℕ} {v : ℕ} (h : ComponentInputs target Q v)
    (J : Finset ℕ) (g z c : ℕ)
    (ok : validFast target K D J v g z (fun _ => c) := by decide +kernel) : Bad Q K D :=
  L h J g z (fun _ => c) ok

end E11BalancedNumeric

namespace Even257Low8191
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : ComponentInputs (2313/2048) Q 2)
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  revert ban inc; change Bad Q _ _
  exact br 23 (br 31 (br 47 (br 61 (br 127 (br 487 (br 8647 (Lc h j2 2 20270 198337) (br 15583 (L h j2 2 9919 (fun q => if q=23 then 34591 else 251015)) (L h j2 2 6061 (fun q => if q=23 then 34591 else 68125)))) (br 751 (br 1471 (br 6007 (br 31231 (Lc h j1 2 132847 2159110) (L h j2 2 25286 (fun q => if q=61 then 179461 else 643722))) (L h j2 2 4853 (fun q => if q=61 then 15493 else 103747))) (br 1951 (br 6007 (L h j2 2 4837 (fun q => if q=23 then 94207 else if q=1951 then 15607 else 104603)) (L h j2 2 2679 (fun q => if q=1951 then 15607 else 26558))) (L h j2 2 1128 (fun q => if q=751 then 6007 else 11246)))) (br 1471 (L h j2 2 650 (fun q => if q=47 then 11467 else if q=61 then 1951 else 12576)) (L h j2 2 450 (fun q => if q=47 then 11467 else if q=61 then 1951 else if q=127 then 27721 else 2161))))) (br 367 (br 487 (br 733 (L h j2 2 254 (fun q => if q=47 then 751 else 3222)) (L h j2 2 188 (fun q => if q=47 then 751 else 1536))) (L h j2 2 135 (fun q => if q=61 then 1038 else if q=367 then 733 else 751))) (L h j2 2 98 (fun q => if q=61 then 487 else 675)))) (L h j4 2 37 (fun q => if q=31 then 820 else if q=47 then 751 else 367))) (br 61 (br 127 (br 137 (Lc h j2 2 62 376) (L h j2 191 42 (fun q => if q=61 then 487 else if q=127 then 621 else 367))) (L h j2 191 31 (fun q => if q=61 then 333 else 137))) (L h j4 191 20 (fun q => if q=31 then 307 else 137)))) (Lc h j4 47 12 97)) (br 31 (br 47 (L h j4 191 14 (fun q => if q=47 then 204 else 61)) (br 71 (L h j4 2 12 (fun q => if q=71 then 74 else 61)) (Lc h j4 97 10 61))) (Lc h j4 38 7 2))
end Even257Low8191


namespace Even257High8191
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : ComponentInputs (81/64) Q 4)
    (inc : ({5,19} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  revert ban inc; change Bad Q _ _
  exact br 607 (br 6143 (br 7283 (br 524287 (br 786431 (br 1048573 (br 1572607 (Lc h j0 2 3442918 28268485) (Lc h j0 2 1079519 8706183)) (L h j0 2 531910 (fun q => if q=6143 then 1572607 else 9986847))) (br 1048573 (L h j0 6657925 454978 (fun q => if q=7283 then 6657925 else if q=1048573 then 6291437 else 1572607)) (L h j0 3234748 317300 (fun q => if q=7283 then 3234748 else if q=524287 then 3145721 else 1572607)))) (L h j0 786431 197669 (fun q => if q=7283 then 1617374 else 1572607))) (br 19423 (br 24571 (br 73727 (L h j2 2 27314 (fun q => if q=24571 then 786271 else if q=73727 then 945902 else 155383)) (br 116537 (Lc h j2 266525 24041 266525) (L h j2 294911 19930 (fun q => if q=24571 then 429362 else 155383)))) (br 36857 (L h j2 145471 15688 (fun q => if q=36857 then 145471 else 116537)) (br 73727 (Lc h j2 2 12934 103045) (L h j2 111726 11004 (fun q => if q=19423 then 111726 else 110573))))) (br 21851 (br 24571 (L h j2 2 17890 (fun q => if q=24571 then 143565 else 87403)) (Lc h j2 2 10352 51606)) (br 73727 (L h j2 2 7763 (fun q => if q=6143 then 24571 else 141272)) (br 24571 (L h j2 124341 9836 (fun q => if q=24571 then 124341 else 58271)) (L h j2 115313 7024 (fun q => if q=6143 then 36857 else 58271))))))) (br 6911 (L h j2 2 6232 (fun q => if q=6911 then 52096 else 19423)) (br 7283 (Lc h j2 49940 5957 29131) (br 27647 (Lc h j2 2 3717 16008) (Lc h j2 32774 3276 19423))))) (br 683 (br 2731 (Lc h j2 47674 8191 32771) (Lc h j2 6143 2047 13937)) (br 863 (Lc h j2 2 1260 5168) (br 911 (br 6143 (L h j2 47759 1445 (fun q => if q=6143 then 24571 else 3643)) (Lc h j2 13984 1170 3643)) (br 1151 (br 1823 (L h j2 2 1870 (fun q => if q=1823 then 24750 else 4603)) (L h j2 6143 923 (fun q => if q=1151 then 4603 else 6587))) (br 1367 (Lc h j2 3331 819 3331) (br 1823 (Lc h j2 4337 712 4337) (Lc h j2 4141 511 4141)))))))
end Even257High8191


namespace Even257TailNine
open Finset E5RemainderLeaves E11BalancedNumeric

theorem exclusion {Q : Finset ℕ} (h : ComponentInputs (9/8) Q 2)
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := by
  revert ban inc; change Bad Q _ _
  exact br 23 (br 31 (br 47 (br 61 (br 367 (br 487 (br 733 (br 131071 (br 137803 (Lc h j1 2 97970 939710) (Lc h j1 2 57260 586439)) (L h j1 2 39850 (fun q => if q=47 then 137803 else 591925))) (br 751 (Lc h j2 2 17316 155173) (Lc h j3 2 719 5333))) (br 733 (br 751 (br 1951 (br 6007 (br 15607 (br 499423 (Lc h j0 2 1342618 8137115) (br 524287 (L h j0 2 1190800 (fun q => if q=733 then 8806261 else 9913928)) (Lc h j0 2 364016 2190045))) (Lc h j2 2 14965 125687)) (br 8191 (br 15607 (L h j2 2 21218 (fun q => if q=8191 then 262111 else 293880)) (br 16381 (L h j2 2 19937 (fun q => if q=1951 then 249727 else 260130)) (Lc h j2 2 8992 86845))) (L h j2 2 4286 (fun q => if q=1951 then 15607 else 46486)))) (L h j3 2 1340 (fun q => if q=751 then 6007 else 26755))) (L h j3 2 481 (fun q => if q=61 then 1951 else 5077))) (br 751 (L h j3 2 473 (fun q => if q=61 then 1951 else 4875)) (Lc h j3 2 290 1889)))) (br 487 (br 751 (L h j3 2 359 (fun q => if q=23 then 1471 else 3461)) (L h j3 2 242 (fun q => if q=23 then 1471 else 1609))) (L h j3 2 161 (fun q => if q=47 then 751 else 1237)))) (br 127 (L h j3 2 68 (fun q => if q=23 then 367 else 677)) (Lc h j3 2 44 271))) (br 61 (br 127 (br 137 (L h j3 2 82 (fun q => if q=61 then 487 else 518)) (br 191 (L h j3 2 70 (fun q => if q=23 then 367 else if q=61 then 487 else 924)) (L h j3 383 51 (fun q => if q=23 then 367 else 475)))) (br 137 (Lc h j3 2 49 204) (Lc h j3 191 36 243))) (br 127 (L h j3 191 27 (fun q => if q=23 then 137 else 389)) (L h j3 140 22 (fun q => if q=31 then 140 else 137))))) (Lc h j5 47 12 121)) (br 31 (br 47 (br 61 (Lc h j5 184 20 184) (Lc h j5 123 14 123)) (br 71 (L h j5 2 13 (fun q => if q=71 then 87 else 61)) (Lc h j5 108 11 61))) (Lc h j5 40 7 2))
end Even257TailNine

open Finset E5RemainderLeaves E11BalancedNumeric
theorem numerical : E11Even19Reduction.LocalTest := by
  intro T valid outside closed unique square
  dsimp only
  let D : Finset ℕ := {3,7,11,17,43,67,83,257,331,661}
  have profile (v : ℕ) (r : ℚ) (cost : (∑p∈T,(p+1).factorization 3)≤v)
      (win : lowerAt r≤abundance T ∧ abundance T≤upperAt r) : ComponentInputs r T v :=
    ⟨valid,cost,closed,unique,square,win.1,win.2⟩
  refine ⟨?_,?_,?_⟩
  · intro w hw h5
    apply Even257TailNine.exclusion (profile 2 (9/8) w hw) (Finset.empty_subset _)
    rw [show ({3,5,7,11,17,43,67,83,257,331,661}:Finset ℕ)=insert 5 D by decide]
    exact disjoint_insert_right.mpr ⟨h5,outside⟩
  · intro w hw h5
    by_contra no
    apply Even257Low8191.exclusion (profile 2 (2313/2048) w hw) (Finset.empty_subset _)
    rw [show ({3,5,7,11,17,43,67,83,257,331,661,8191}:Finset ℕ)=insert 8191 (insert 5 D) by decide]
    exact disjoint_insert_right.mpr ⟨no,disjoint_insert_right.mpr ⟨h5,outside⟩⟩
  · intro w hw h5 h19
    by_contra no
    apply Even257High8191.exclusion (profile 4 (81/64) w hw) (Finset.insert_subset_iff.mpr ⟨h5, by simpa using h19⟩)
    rw [show ({3,7,11,17,43,67,83,257,331,661,8191}:Finset ℕ)=insert 8191 D by decide]
    exact disjoint_insert_right.mpr ⟨no,outside⟩

end E11Even19Numerics


namespace E11Even19

namespace BinarySourceComponent

open Finset

/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

/-- After grouping, only two and three can occur outside the simple component. -/
theorem component_primes {P T : Finset ℕ} {C S : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

/-- Factor a component product into its powers of two and three and its simple primes. -/
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

end BinarySourceComponent

namespace EvenMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Even b) (blocked : q≠2^(b+1)-1) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (8*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have avoid : e≠b+1 := by
    intro same
    have qq : q=2^(b+1)-1 := by rw [same] at he; omega
    exact blocked qq
  have bb := Nat.even_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-3)/2
  have hade : e=b+3+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

/- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (L : Finset ℕ) (blocked : (2^(b+1)-1)∉L)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (8*(2:ℚ)^b)/(8*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(8*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb (fun e => blocked (e ▸ hq)) hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (8*(2:ℚ)^b*4^j)/(8*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=8*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=8*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 8*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 8*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

/- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
theorem no_zero_component {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (blocked : (2^(b+1)-1)∉L) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  have ht := leaf_bound hb hb3 L blocked (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hcmp : 8*B/(8*B-3)≤4*B/(4*B-3) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith only [hB]
  have hA : A ≤ 4*B/(4*B-3) := (graham.trans ht).trans hcmp
  have hn := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

/- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
theorem no_zero_forest {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (blocked : (2^(b+1)-1)∉Q) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply no_zero_component hb hb3 hu L (fun h => blocked (Finset.mem_filter.mp h).1) _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end EvenMersenneTail

namespace FourGeometricBlocks

/-- A block of zero charge would have the reciprocal of its correction as its
abundance. The Mersenne-tail bound excludes precisely that value. -/
theorem positive_charge {v t d : ℕ} {A F : ℚ} (hA : 1 ≤ A) (hAs : A < 2)
    (hF : 1/2 < F) (hFs : F ≤ 1)
    (value : A*F*(2:ℚ)^d=3^v*2^t) (obstruction : A ≠ 1/F) : 1 ≤ v := by
  by_contra! hzero
  have hv : v=0 := by omega
  rw [hv,pow_zero,one_mul] at value
  have hFp : 0 < F := by linarith
  have hupper : A*F < 2 := by
    have h := mul_le_mul_of_nonneg_left hFs (show 0 ≤ A by linarith)
    linarith
  have hlower : 1/2 < A*F := hF.trans_le (le_mul_of_one_le_left hFp.le hA)
  have he : d=t := by
    rcases lt_trichotomy d t with h | e | h
    · have hpow : (2:ℚ)^(d+1) ≤ 2^t :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ, ←value] at hpow
      have hlt := mul_lt_mul_of_pos_right hupper (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow]
    · exact e
    · have hpow : (2:ℚ)^(t+1) ≤ 2^d :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at hpow
      have hlt := mul_lt_mul_of_pos_right hlower (show (0:ℚ) < 2^d by positivity)
      nlinarith only [hlt,hpow,value]
  rw [he] at value
  apply obstruction
  apply (eq_div_iff hFp.ne').mpr
  apply mul_right_cancel₀ (show (2:ℚ)^t ≠ 0 by positivity)
  simpa using value

end FourGeometricBlocks

namespace E11ThreeTowerData

theorem bump_pos :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    0 < bump n := by
  intro bump n
  unfold bump
  positivity

theorem bump_one :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    1 ≤ bump n := by
  intro bump n
  unfold bump
  have h : 0 ≤ 1 / (2 : ℚ)^n := by positivity
  linarith

theorem bump_spec :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ (n : ℕ),
    bump n * (2 : ℚ)^n = (2 : ℚ)^n + 1 := by
  intro bump n
  unfold bump
  field_simp

theorem bump_anti :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    ∀ {a b : ℕ} (_h : a ≤ b),
    bump b ≤ bump a := by
  intro bump a b h
  unfold bump
  have hh := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^a)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) h)
  linarith

theorem le_mul (b : ℕ) {u : ℕ} (hu : 2 ≤ u) : b ≤ b * u := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1 ≤ u by omega)

theorem corr_bounds :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u),
    32 / 33 ≤ corr b u ∧ corr b u ≤ 1 := by
  intro bump corr b u hb hu
  have hbound : bump b ≤ 33/32 := (bump_anti hb).trans (by norm_num [bump])
  constructor
  · apply (le_div_iff₀ (bump_pos b)).2
    linarith [bump_one (b*u)]
  · exact (div_le_one (bump_pos b)).2 (bump_anti (le_mul b hu))

theorem reciprocal :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ (b u : ℕ),
    1 / corr b u = (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^u) := by
  intro bump corr b u
  simp [corr, bump, pow_mul]

theorem stage_data :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u : ℕ} (_hb : 5 ≤ b) (_hu : 2 ≤ u) (_ob : Odd b),
    corr b u ≤ 1 ∧ ∃ b' u' : ℕ, Odd b' ∧ 3 ≤ b' ∧ 2 ≤ u' ∧
      1 / corr b u = (1+1/(2:ℚ)^b')/(1+1/((2:ℚ)^b')^u') := by
  intro bump corr b u hb hu ob
  exact ⟨(corr_bounds hb hu).2, b, u, ob, by omega, hu, reciprocal b u⟩
theorem step_scalar :
    let bump (n : ℕ) : ℚ := 1 + 1 / (2 : ℚ)^n
    let corr (b u : ℕ) : ℚ := bump (b * u) / bump b
    ∀ {b u c : ℕ} (_hu : 2 ≤ u) (_hc : 2^(b*u)+1 = (2^b+1)*c),
    (c:ℚ) = corr b u * (2:ℚ)^(b*u-b) := by
  intro bump corr b u c hu hc
  have hb := le_mul b hu
  have degrees : (2:ℚ)^b * (2:ℚ)^(b*u-b) = (2:ℚ)^(b*u) := by
    rw [←pow_add, show b+(b*u-b)=b*u by omega]
  have hcast : (2:ℚ)^(b*u)+1 = ((2:ℚ)^b+1)*(c:ℚ) := by exact_mod_cast hc
  have v : bump (b*u)*(2:ℚ)^(b*u) = (bump b*(2:ℚ)^b)*(c:ℚ) := by
    have spec (m : ℕ) : bump m*(2:ℚ)^m=(2:ℚ)^m+1 := bump_spec m
    simpa only [spec] using hcast
  rw [←degrees] at v
  have vv : (c:ℚ)*bump b = bump (b*u)*(2:ℚ)^(b*u-b) := by
    apply mul_right_cancel₀ (show (2:ℚ)^b ≠ 0 by positivity)
    calc _ = (bump b*(2:ℚ)^b)*(c:ℚ) := by ring
      _ = bump (b*u)*((2:ℚ)^b*(2:ℚ)^(b*u-b)) := v.symm
      _ = _ := by ring
  calc (c:ℚ) = (bump (b*u)*(2:ℚ)^(b*u-b))/bump b :=
          (eq_div_iff (bump_pos b).ne').2 vv
    _ = _ := by unfold corr; ring

theorem extract_step (b : ℕ) {u : ℕ} (ou : Odd u) :
    ∃ c : ℕ, 2^(b*u)+1 = (2^b+1)*c := by
  have hd : (2^b+1 : ℕ) ∣ 2^(b*u)+1 := by
    simpa only [one_pow, ←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 ou
  obtain ⟨c,hc⟩ := hd
  exact ⟨c,hc⟩

end E11ThreeTowerData

namespace GeometricForest

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prime_dvd_prime_pow prod_primeFactors_pow_self two_mul_le)
open BinarySourceComponent (component_set component_primes component_factorization)

theorem S_mem {m S K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : S * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ S * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m S K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : S * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ S * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m S K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : S * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ S → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ S → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ S) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (S * ∏ p ∈ P, (p + 1)) = S * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      S
    rwa [← mul_assoc] at h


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
    (C : I → ℕ) (hprod : ∏ i,C i =S) (hq : q.Prime) (_hne : q≠3)
    (hS : q∣S) (hsq : ¬q*q∣S) : ∃! i, q∣C i := by
  rw [←hprod] at hS
  have hC : q∣∏i,C i := hS
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hC
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hji
  have hsub : ({j,i} : Finset I) ⊆ univ := subset_univ _
  have hd := Finset.prod_dvd_prod_of_subset {j,i} univ C hsub
  rw [Finset.prod_pair hji] at hd
  apply hsq
  rw [←hprod]
  exact (mul_dvd_mul hj hi).trans hd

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

theorem grouped {a S : ℕ} (hS : 0<S) {Q : Finset ℕ}
    (hQ : ∀ q∈Q, q.Prime ∧ q≠2 ∧ q≠3)
    (E : S*262144*(∏ q∈Q,(q+1))=2^(a+1)*729*(∏ q∈Q,q))
    (C : Fin 2 → ℕ) (src : ∏ i,C i=S) :
    ∃ T : Fin 2 → Finset ℕ,
      (∀ i, T i ⊆ Q) ∧ (∀ q∈Q, ∃! i,q∈T i) ∧
      (∀i,∀q∈Q,q∣S → (q∈T i ↔ q∣C i)) ∧
      (∀ i, let X := C i * ∏ q∈T i,(q+1)
        X=2^X.factorization 2*3^X.factorization 3*(∏ q∈T i,q)) ∧
      (∀ i, ∀ p∈T i, ∀ q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T i) ∧
      (∀ q∈Q, ∀ p∈Q, ∀ r∈Q, q∣p+1 → q∣r+1 → p=r) ∧
      (∀i,∀q∈Q,∀r∈Q,q∣r+1 → (q∈T i ↔ r∈T i)) ∧
      (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
      (∀q∈Q,q∣S ∨ ∃r∈Q,q∣r+1 ∧ q<r) := by
  classical
  have pair (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 := ⟨(hQ q hq).1,(hQ q hq).2.1⟩
  have kernel : ∀ q, q.Prime → q∣729 → q∈({3}:Finset ℕ) :=
    prime_dvd_prime_pow (e:=6) Nat.prime_three
  have off {q : ℕ} (h : q≠3) : q∉({3}:Finset ℕ) := by simpa using h
  obtain ⟨child,root,unique,sep,sq,sqSucc,_,_⟩ := facts pair kernel E
  have qU (q : ℕ) (hq : q∈Q) := unique q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have qS (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have hcs (i : Fin 2) : C i∣S := by
    rw [←src]
    exact dvd_prod_of_mem C (mem_univ i)
  have groups (i : Fin 2) := component_set (P:=Q) (D:=1) (hcs i) qU qS
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose T sub rootT edgeT missT inc using groups
  have parent (q : ℕ) (hq : q∈Q) : q∣S ∨ ∃ r∈Q,q∣r+1 ∧ q<r := by
    have hd : q∣2^(a+1)*729*(∏ p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h | h
    · rcases (hQ q hq).1.dvd_mul.mp h with hs | hh
      · exact Or.inl hs
      · change q∣2^18 at hh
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
  refine ⟨T,sub,membership_partition T parent ru (fun i q hq => edgeT i q hq),rootT,?_,?_,qU,edgeT,(fun p hp q pr h2 h3 _ => by simpa only [pow_two] using sqSucc q pr h2 (off h3) p hp),parent⟩
  · intro i
    let X := C i * ∏ q∈T i,(q+1)
    have hC : 0<C i := Nat.pos_of_dvd_of_pos (hcs i) (show 0<S by exact hS)
    have hX : X≠0 := (Nat.mul_pos hC (Finset.prod_pos fun q _ => by omega)).ne'
    have supp := fun q pr h2 h3 => component_primes (hcs i) (sub i)
      (fun q pr h2 h3 => root q pr h2 (off h3)) (fun q pr h2 h3 => child q pr h2 (off h3))
      (rootT i) (edgeT i) (inc i) (q:=q) pr h2 h3
    have hsub : X∣S*262144*(∏ q∈Q,(q+1)) :=
      (mul_dvd_mul (hcs i) (Finset.prod_dvd_prod_of_subset (T i) Q (fun q : ℕ => q+1) (sub i))).trans
        ⟨262144,by change S*262144*(∏ q∈Q,(q+1))=(S*(∏ q∈Q,(q+1)))*262144; ring⟩
    apply component_factor_all hX (fun q hq => hQ q (sub i hq)) supp
    intro q hq hsq
    have e := hQ q (sub i hq)
    exact S_sq pair kernel E e.1 e.2.1 (off e.2.2) ((show q*q∣X by simpa [pow_two] using hsq).trans hsub)
  · intro i p hp q hq h2 h3 hd
    have hmem := child q hq h2 (off h3) p (sub i hp) hd
    exact (edgeT i q hmem p (sub i hp) hd).mpr hp

end GeometricForest

namespace GeometricForest

open Finset

theorem split_product {Q : Finset ℕ} {T : Fin 2 → Finset ℕ}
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

theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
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

theorem budgets {a : ℕ} {Q : Finset ℕ} (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (X : Fin 2 → ℕ) (hX : ∀i,0<X i)
    (E : 1*(∏i,X i)*262144=2^(a+1)*729*(∏q∈Q,q)) :
    (∑i,(X i).factorization 2)+17=a ∧ (∑i,(X i).factorization 3)=6 := by
  have hpx : 0<∏i,X i := Finset.prod_pos fun i _ => hX i
  have hpq : 0<∏q∈Q,q := Finset.prod_pos fun q hq => (hQ q hq).1.pos
  have vals (p : ℕ) (pr : p.Prime) (exclude : ∀q∈Q,q≠p) :
      (1:ℕ).factorization p+(∑i,(X i).factorization p)+(262144:ℕ).factorization p =
        (a+1)*(2:ℕ).factorization p+(729:ℕ).factorization p := by
    have hz : (∏q∈Q,q).factorization p=0 := by
      rw [Nat.factorization_prod_apply (fun q hq => (hQ q hq).1.ne_zero)]
      apply Finset.sum_eq_zero
      intro q hq
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun d => exclude q hq ((Nat.prime_dvd_prime_iff_eq pr (hQ q hq).1).mp d).symm)
    have pv : (2^(a+1)).factorization p=(a+1)*(2:ℕ).factorization p := by
      simp [Nat.factorization_pow]
    have h := congrArg (fun x : ℕ => x.factorization p) E
    change (1*(∏i,X i)*262144).factorization p=(2^(a+1)*729*(∏q∈Q,q)).factorization p at h
    rw [val_mul (by positivity) (by decide) p, val_mul (by decide) hpx p,
      val_mul (by positivity) hpq p, val_mul (by positivity) (by decide) p, hz,add_zero,pv,
      Nat.factorization_prod_apply (fun i _ => (hX i).ne')] at h
    exact h
  have htwo := vals 2 Nat.prime_two (fun q hq => (hQ q hq).2.1)
  have hthree := vals 3 Nat.prime_three (fun q hq => (hQ q hq).2.2)
  rw [show (1:ℕ).factorization 2=0 by decide +kernel, show (262144:ℕ).factorization 2=18 by decide +kernel,
    show (2:ℕ).factorization 2=1 by decide +kernel, show (729:ℕ).factorization 2=0 by decide +kernel] at htwo
  rw [show (1:ℕ).factorization 3=0 by decide +kernel, show (262144:ℕ).factorization 3=0 by decide +kernel,
    show (2:ℕ).factorization 3=0 by decide +kernel, show (729:ℕ).factorization 3=6 by decide +kernel] at hthree
  omega


end GeometricForest

end E11Even19

namespace E11Even19
open Finset

theorem degree_cap {v t d : ℕ} (hv : 1 ≤ v) (hv6 : v ≤ 6)
    {A F : ℚ} (hA : 1 ≤ A) (hF : 32/33 ≤ F)
    (value : A * F * 2^d = (3:ℚ)^v * 2^t) : d ≤ t + 3*v/2 := by
  by_contra! h
  have small : (3:ℚ)^v < (32/33)*(2:ℚ)^(3*v/2+1) := by
    interval_cases v <;> norm_num
  have large : (2:ℚ)^(t+(3*v/2+1)) ≤ 2^d :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add] at large
  have hFpos : 0 ≤ F := by linarith
  have mult := hF.trans (le_mul_of_one_le_left hFpos hA)
  have hcomp := mul_le_mul_of_nonneg_right mult (show (0:ℚ) ≤ 2^d by positivity)
  rw [value] at hcomp
  have hfrac := mul_le_mul_of_nonneg_left large (show (0:ℚ) ≤ 32/33 by norm_num)
  have tiny := mul_lt_mul_of_pos_right small (show (0:ℚ) < 2^t by positivity)
  nlinarith only [tiny,hcomp,hfrac]



end E11Even19

namespace E11Even19
open Finset

theorem two_layers {c e : ℕ} (oc : Odd c) (oe : Odd e) (hc : 2≤c) (he : 2≤e) :
    ∃ (C d : Fin 2→ℕ) (F : Fin 2→ℚ),
      257*(∏i,C i)=2^(8*c*e)+1 ∧ (∑i,d i)+8=8*c*e ∧
      (∀i,(C i:ℚ)=F i*(2:ℚ)^(d i)) ∧ (∀i,32/33≤F i ∧ F i≤1) ∧
      F 0=(1+1/(2:ℚ)^(8*c))/(257/256) ∧
      F 1=(1+1/(2:ℚ)^(8*c*e))/(1+1/(2:ℚ)^(8*c)) ∧
      257*C 0=2^(8*c)+1 := by
  let bump (n : ℕ) : ℚ := 1+1/(2:ℚ)^n
  let corr (b u : ℕ) := bump (b*u)/bump b
  obtain ⟨C0,h0⟩ := E11ThreeTowerData.extract_step 8 oc
  obtain ⟨C1,h1⟩ := E11ThreeTowerData.extract_step (8*c) oe
  have base : 257*C0=2^(8*c)+1 := by norm_num at h0; omega
  let C : Fin 2→ℕ := ![C0,C1]
  let d : Fin 2→ℕ := ![8*c-8,8*c*e-8*c]
  let F : Fin 2→ℚ := ![corr 8 c,corr (8*c) e]
  have le0 := E11ThreeTowerData.le_mul 8 hc
  have le1 := E11ThreeTowerData.le_mul (8*c) he
  refine ⟨C,d,F,?_,?_,?_,?_,?_,?_,base⟩
  · simp [C,Fin.prod_univ_two]
    norm_num at h0
    rw [h1,h0]
    ring
  · simp [d,Fin.sum_univ_two]
    omega
  · intro i
    fin_cases i
    · exact E11ThreeTowerData.step_scalar hc h0
    · exact E11ThreeTowerData.step_scalar he h1
  · intro i
    fin_cases i
    · exact E11ThreeTowerData.corr_bounds (b:=8) (by decide) hc
    · exact E11ThreeTowerData.corr_bounds (b:=8*c) (by omega) he
  · norm_num [F,corr,bump]
  · rfl

theorem two_charges {v t d : Fin 2→ℕ} {A F : Fin 2→ℚ}
    (charged : ∀i,1≤v i) (total : ∑i,v i=6) (degrees : (∑i,t i)+9=∑i,d i)
    (one : ∀i,1≤A i) (wide : ∀i,32/33≤F i)
    (eq : ∀i,A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i)) :
    (v 0=2 ∧ A 0*F 0=9/8 ∧ v 1=4 ∧ A 1*F 1=81/64) ∨
    (v 0=4 ∧ A 0*F 0=81/64 ∧ v 1=2 ∧ A 1*F 1=9/8) := by
  have ht : v 0+v 1=6 := by simpa [Fin.sum_univ_two] using total
  have hd : t 0+t 1+9=d 0+d 1 := by simpa [Fin.sum_univ_two] using degrees
  have v0 := charged 0
  have v1 := charged 1
  have c0 := degree_cap v0 (by omega) (one 0) (wide 0) (eq 0)
  have c1 := degree_cap v1 (by omega) (one 1) (wide 1) (eq 1)
  have table : ∀x y:Fin 7, 1≤x.val → 1≤y.val → x.val+y.val=6 →
      9≤3*x.val/2+3*y.val/2 → (x.val=2 ∧ y.val=4) ∨ (x.val=4 ∧ y.val=2) := by decide +kernel
  have which := table ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ v0 v1 ht (by change 9≤3*v 0/2+3*v 1/2; omega)
  change (v 0=2 ∧ v 1=4) ∨ (v 0=4 ∧ v 1=2) at which
  have rate (i : Fin 2) (den : ℕ) (di : d i=t i+den) :
      A i*F i=(3:ℚ)^(v i)/2^den := by
    have h := eq i
    rw [di,pow_add] at h
    apply (eq_div_iff (by positivity)).2
    apply mul_right_cancel₀ (show (2:ℚ)^(t i)≠0 by positivity)
    nlinarith only [h]
  rcases which with ⟨s0,s1⟩|⟨s0,s1⟩
  · left
    rw [s0] at c0; rw [s1] at c1
    norm_num at c0 c1
    exact ⟨s0,((rate 0 3 (by omega)).trans (by norm_num [s0])),s1,((rate 1 6 (by omega)).trans (by norm_num [s1]))⟩
  · right
    rw [s0] at c0; rw [s1] at c1
    norm_num at c0 c1
    exact ⟨s0,((rate 0 6 (by omega)).trans (by norm_num [s0])),s1,((rate 1 3 (by omega)).trans (by norm_num [s1]))⟩

theorem head_window {A F X : ℚ} (pos : 0≤A) (two : A≤2) (large : 2^52≤X)
    (corr : F=(1+1/X)/(257/256)) (rate : A*F=9/8) :
    2313/2048-1/(2:ℚ)^50≤A ∧ A≤2313/2048+1/(2:ℚ)^50 := by
  rw [corr] at rate
  have eq : A*(1+1/X)=2313/2048 := by linear_combination (257/256)*rate
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^52) large
  have iz : 0≤1/X := by positivity
  have small := mul_le_mul two inv iz (by norm_num : (0:ℚ)≤2)
  have lower : 0≤A*(1/X) := mul_nonneg pos iz
  constructor <;> nlinarith only [eq,small,lower]

theorem tail_window {A F X Y r : ℚ} (pos : 0≤A) (rpos : 0≤r) (rtwo : r≤2)
    (large : 2^52≤X) (xy : X≤Y) (corr : F=(1+1/Y)/(1+1/X)) (rate : A*F=r) :
    r-1/(2:ℚ)^50≤A ∧ A≤r+1/(2:ℚ)^50 := by
  have xp : 0<X := by linarith
  have yp : 0<Y := xp.trans_le xy
  have bp : 0<1+1/X := by positivity
  have cp : 0<1+1/Y := by positivity
  rw [corr,←mul_div_assoc] at rate
  have eq := (div_eq_iff bp.ne').mp rate
  have ix := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^52) large
  have iy := one_div_le_one_div_of_le xp xy
  have lo : r≤A := by
    apply (le_of_mul_le_mul_right _ cp : _)
    rw [eq]
    exact mul_le_mul_of_nonneg_left (by linarith) rpos
  have hi : A≤r*(1+1/X) := by
    rw [←eq]
    exact le_mul_of_one_le_right pos (by linarith [show 0≤1/Y by positivity])
  have small := mul_le_mul rtwo ix (show 0≤1/X by positivity) (by norm_num : (0:ℚ)≤2)
  constructor <;> nlinarith only [lo,hi,small]
end E11Even19

namespace E11Even19
open Finset GeometricForest

theorem proper_head (tests : E11Even19Reduction.LocalTest) {a c e r : ℕ} {Q : Finset ℕ}
    (power : a=8*c*e) (oc : Odd c) (oe : Odd e) (hc : 7≤c) (he : 2≤e)
    (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (outside : Disjoint Q ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ))
    (five : 5∈Q) (nineteen : 19∈Q)
    (E : (2^a+1)*2^18*(∏q∈Q,(q+1))=2^(a+1)*(3^6*257)*(∏q∈Q,q))
    (rin : r∈Q) (root : r∣2^a+1)
    (anchor : ∀T : Finset ℕ,5∈T → (∀q∈Q,∀p∈Q,q∣p+1 → (q∈T ↔ p∈T)) → r∈T) :
    2^(8*c+1)-1∈Q ∧ r∣2^(8*c)+1 := by
  classical
  obtain ⟨C,d,F,source,degree,approx,wide,firstF,secondF,head⟩ := two_layers oc oe (by omega) he
  rw [←power] at source degree
  let S := ∏i,C i
  have source' : 257*S=2^a+1 := source
  have hS : 0<S := by
    apply Nat.pos_of_ne_zero
    intro eq
    have hp : 0<2^a+1 := by positivity
    rw [←source',eq,mul_zero] at hp
    exact Nat.lt_irrefl 0 hp
  have stripped : S*262144*(∏q∈Q,(q+1))=2^(a+1)*729*(∏q∈Q,q) := by
    rw [←source'] at E
    norm_num at E
    nlinarith only [E]
  obtain ⟨T,sub,part,roots,fac,closed,unique,edge,square,_⟩:=GeometricForest.grouped hS hQ stripped C rfl
  let X (i : Fin 2) := C i * ∏q∈T i,(q+1)
  let t (i : Fin 2) := (X i).factorization 2
  let v (i : Fin 2) := (X i).factorization 3
  let A (i : Fin 2) : ℚ := ∏q∈T i,(1+1/(q:ℚ))
  have cpos (i : Fin 2) : 0<C i := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem C (mem_univ i)) hS
  have xpos (i : Fin 2) : 0<X i := Nat.mul_pos (cpos i) (prod_pos fun q _ => by omega)
  have ef : 1*(∏i,X i)*262144=2^(a+1)*729*(∏q∈Q,q) := by
    have hcprod : (∏i,X i)=(∏i,C i)*(∏q∈Q,(q+1)) := by
      simp only [X,Finset.prod_mul_distrib,GeometricForest.split_product sub part]
    rw [one_mul,hcprod,←stripped]
    dsimp only [S]
    ring
  obtain ⟨sum2,sumv⟩:=GeometricForest.budgets hQ X xpos ef
  have sumd : (∑i,t i)+9=∑i,d i := by dsimp only [t]; omega
  have one (q : ℕ) : (1:ℚ)≤1+1/(q:ℚ) := le_add_of_nonneg_right (by positivity)
  have hA (i : Fin 2) : 1≤A i := Finset.one_le_prod (fun q _ => one q)
  have whole : (∏q∈Q,(1+1/(q:ℚ)))<2 := by
    rw [GeometricForest.abundance (fun q hq=>(hQ q hq).1)]
    have denominator : 0<∏q∈Q,q := prod_pos (fun q hq=>(hQ q hq).1.pos)
    apply (div_lt_iff₀ (by exact_mod_cast denominator)).2
    suffices h : (∏q∈Q,(q+1))<2*(∏q∈Q,q) by exact_mod_cast h
    by_contra! h
    have small : 2^(a+1)*(3^6*257)<(2^a+1)*2^18*2 := by rw [pow_succ 2 a]; omega
    have hi := Nat.mul_lt_mul_of_pos_right small denominator
    have lo := Nat.mul_le_mul_left ((2^a+1)*2^18) h
    rw [E] at lo
    nlinarith only [hi,lo]
  have upper (i : Fin 2) : A i<2 :=
    (prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ=>1+1/(q:ℚ)) (sub i)
      (fun q _=>by positivity) (fun q _ _=>one q)).trans_lt whole
  have raw (i : Fin 2) : A i*(C i:ℚ)=3^(v i)*(2:ℚ)^(t i) := by
    have hp : 0<∏q∈T i,q := prod_pos (fun q hq=>(hQ q (sub i hq)).1.pos)
    have hcast : (C i:ℚ)*((∏q∈T i,(q+1):ℕ):ℚ)=
        (2:ℚ)^(t i)*3^(v i)*((∏q∈T i,q:ℕ):ℚ) := by exact_mod_cast fac i
    change (∏q∈T i,(1+1/(q:ℚ)))*(C i:ℚ)=_
    rw [GeometricForest.abundance (fun q hq=>(hQ q (sub i hq)).1)]
    field_simp
    nlinarith only [hcast]
  have value (i : Fin 2) : A i*F i*(2:ℚ)^(d i)=3^(v i)*2^(t i) := by
    rw [mul_assoc,←approx i,raw i]
  have cost (i : Fin 2) : (∑p∈T i,(p+1).factorization 3)≤v i := by
    change _≤(C i*(∏p∈T i,(p+1))).factorization 3
    rw [Nat.factorization_mul (cpos i).ne' (Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)),
      Finsupp.add_apply,Nat.factorization_prod_apply (fun p _=>by omega)]
    omega
  have same (i : Fin 2) : (∏p∈T i,((p:ℚ)+1)/p)=A i := by
    apply Finset.prod_congr rfl
    intro p hp
    have ppos : 0<(p:ℚ) := by exact_mod_cast (hQ p (sub i hp)).1.pos
    field_simp
  let window (z y : ℚ) := z-1/(2:ℚ)^50≤y ∧ y≤z+1/(2:ℚ)^50
  have certified (i : Fin 2) :
      (v i≤2 → window (9/8) (A i) → 5∉T i → False) ∧
      (v i≤2 → window (2313/2048) (A i) → 5∉T i → 8191∈T i) ∧
      (v i≤4 → window (81/64) (A i) → 5∈T i → 19∈T i → 8191∈T i) := by
    have h:=tests (T i) (fun p hp => hQ p (sub i hp)) (outside.mono_left (sub i)) (closed i)
      (fun q hq p hp u hu => unique q (sub i hq) p (sub i hp) u (sub i hu))
      (fun p hp => square p (sub i hp))
    dsimp only at h
    rw [same i] at h
    exact ⟨fun w => h.1 ((cost i).trans w),fun w=>h.2.1 ((cost i).trans w),fun w=>h.2.2 ((cost i).trans w)⟩
  have ea : Even 8 := by decide
  have blocked_charge (i : Fin 2) {b u : ℕ} (eb : Even b) (hb : 3≤b) (hu : 2≤u)
      (miss : 2^(b+1)-1∉T i) (ratio : 1/F i=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) : 1≤v i := by
    by_contra! zero
    have clear : ∀p∈T i,∀q,q.Prime → q≠2 → q∣p+1 → q∈T i := by
      intro p hp q qp q2 hd
      by_cases q3 : q=3
      · subst q
        have dx : 3∣X i := (hd.trans (dvd_prod_of_mem (fun p:ℕ=>p+1) hp)).mul_left (C i)
        have pos : 1≤v i := Nat.prime_three.factorization_pos_of_dvd (xpos i).ne' dx
        omega
      · exact closed i p hp q qp q2 q3 hd
    have obs : A i≠1/F i := by
      rw [ratio]
      exact EvenMersenneTail.no_zero_forest eb hb hu (T i) miss
        (fun q h=>⟨(hQ q (sub i h)).1,(hQ q (sub i h)).2.1⟩) clear
        (fun q h p hp z hz => unique q (sub i h) p (sub i hp) z (sub i hz))
    exact (not_le_of_gt zero) (FourGeometricBlocks.positive_charge (hA i) (upper i)
      (by linarith [(wide i).1]) (wide i).2 (value i) obs)
  have first : 1≤v 0 := by
    apply blocked_charge 0 ea (by decide : 3≤8) (show 2≤c by omega)
    · intro h
      exact (by norm_num : ¬Nat.Prime (2^(8+1)-1)) (hQ _ (sub 0 h)).1
    · rw [firstF,pow_mul (2:ℚ) 8 c]
      norm_num
  have lastRatio : 1/F 1=(1+1/(2:ℚ)^(8*c))/(1+1/((2:ℚ)^(8*c))^e) := by
    rw [secondF,pow_mul]
    simp
  have size : (2:ℚ)^52≤2^(8*c) := pow_le_pow_right₀ (by norm_num) (by omega)
  have grow : (2:ℚ)^(8*c)≤2^(8*c*e) :=
    pow_le_pow_right₀ (by norm_num) (E11ThreeTowerData.le_mul (8*c) he)
  have away_five (i : Fin 2) (small : A i<6/5) : 5∉T i := by
    intro mem
    have sin : ({5}:Finset ℕ)⊆T i := by simpa using mem
    have big:=Finset.prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ=>1+1/(q:ℚ)) sin
      (fun q _=>by positivity) (fun q _ _=>one q)
    norm_num at big
    exact (not_lt_of_ge big) (by simpa only [A,one_div] using small)
  have emptyTail : v 1=0 := by
    by_contra! positive
    have both (i : Fin 2) : 1≤v i := by
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · exact first
      · omega
    rcases two_charges both sumv sumd hA (fun i => (wide i).1) value with ⟨v0,b,v1,z⟩|⟨_,_,v1,z⟩
    · have wb := head_window (by linarith [hA 0]) (upper 0).le size firstF b
      have wt := tail_window (by linarith [hA 1]) (by norm_num : (0:ℚ)≤81/64)
        (by norm_num : (81/64:ℚ)≤2) size grow secondF z
      have no5 := away_five 0 (by linarith [wb.2])
      obtain ⟨j,member,_⟩ := part 5 five
      have noZero : j≠0 := fun e => no5 (e ▸ member)
      have oneIndex : j=1 := by omega
      have f1 : 5∈T 1 := oneIndex ▸ member
      have n1 := (edge 1 5 five 19 nineteen (by decide)).mp f1
      have left := (certified 0).2.1 v0.le wb no5
      have right := (certified 1).2.2 v1.le wt f1 n1
      have impossible : (0:Fin 2)=1 := (part 8191 (sub 0 left)).unique left right
      omega
    · have wt := tail_window (by linarith [hA 1]) (by norm_num : (0:ℚ)≤9/8)
        (by norm_num : (9/8:ℚ)≤2) size grow secondF z
      exact (certified 1).1 v1.le wt (away_five 1 (by linarith [wt.2]))
  have required : 2^(8*c+1)-1∈T 1 := by
    by_contra absent
    have positive := blocked_charge 1 (ea.mul_right c) (by omega) he absent lastRatio
    omega
  have h5n : 5∉T 1 := by
    intro got
    have dx : 3∣X 1 :=
      ((by decide : 3∣5+1).trans (dvd_prod_of_mem (fun p:ℕ=>p+1) got)).mul_left (C 1)
    have add : 1≤v 1 := Nat.prime_three.factorization_pos_of_dvd (xpos 1).ne' dx
    omega
  obtain ⟨k,member,_⟩ := part 5 five
  have noOne : k≠1 := fun e => h5n (e ▸ member)
  have k0 : k=0 := by omega
  have r0 := anchor (T 0) (k0 ▸ member) (edge 0)
  have r257 : r≠257 := by
    intro h
    rw [h] at rin
    exact disjoint_left.mp outside rin (by decide)
  have rs : r∣S := by
    rw [←source'] at root
    rcases (hQ r rin).1.dvd_mul.mp root with h|h
    · exact False.elim (r257 ((Nat.prime_dvd_prime_iff_eq (hQ r rin).1 (by norm_num : Nat.Prime 257)).mp h))
    · exact h
  have rc := (roots 0 r rin rs).mp r0
  refine ⟨sub 1 required,?_⟩
  rw [←head]
  exact rc.mul_left _
end E11Even19

namespace E11Even19
open Finset

/-- The same binary-source prime lies above five in every successor-closed coloring. -/
theorem anchored_root {Q : Finset ℕ} {S : ℕ} (five : 5∈Q)
    (up : ∀q∈Q,q∣S ∨ ∃r∈Q,q∣r+1 ∧ q<r) :
    ∃r∈Q,r∣S ∧ ∀T : Finset ℕ, 5∈T →
      (∀q∈Q,∀p∈Q,q∣p+1 → (q∈T ↔ p∈T)) → r∈T := by
  classical
  let edge (r q : ℕ) := r∈Q ∧ q∈Q ∧ q∣r+1
  let Z := Q.filter (fun r => Relation.ReflTransGen edge r 5)
  have zz : 5∈Z := mem_filter.mpr ⟨five,Relation.ReflTransGen.refl⟩
  have ne : Z.Nonempty := ⟨5,zz⟩
  let r := Z.max' ne
  obtain ⟨rin,path⟩ := mem_filter.mp (Z.max'_mem ne)
  change Relation.ReflTransGen edge r 5 at path
  have source : r∣S := by
    rcases up r rin with h|⟨s,hs,div,greater⟩
    · exact h
    · have sz : s∈Z := mem_filter.mpr ⟨hs,path.head ⟨hs,rin,div⟩⟩
      exact False.elim ((not_lt_of_ge (Z.le_max' s sz)) greater)
  refine ⟨r,rin,source,?_⟩
  intro T has sides
  have lift {p q : ℕ} (h : Relation.ReflTransGen edge p q) : q∈T → p∈T := by
    induction h with
    | refl => exact id
    | tail earlier step ih => exact fun x=>ih ((sides _ step.2.1 _ step.1 step.2.2).mp x)
  exact lift path has

/-- An ordinary prime shared by two distinct prime-indexed heads would have to be 257. -/
theorem no_common_head {r p q : ℕ} (pr : r.Prime) (r257 : r≠257)
    (pp : p.Prime) (pq : q.Prime) (op : Odd p) (different : p≠q)
    (hp : r∣2^(8*p)+1) (hq : r∣2^(8*q)+1) : False := by
  let x : ZMod r := (2:ZMod r)^8
  have oneRoot (k : ℕ) (div : r∣2^(8*k)+1) : x^k=-1 := by
    have zero := (ZMod.natCast_eq_zero_iff (2^(8*k)+1) r).mpr div
    push_cast at zero
    rw [pow_mul] at zero
    change x^k+1=0 at zero
    linear_combination zero
  have pRoot := oneRoot p hp
  have qRoot := oneRoot q hq
  have squareRoot (k : ℕ) (h : x^k=-1) : (x^2)^k=1 := by
    rw [←pow_mul,Nat.mul_comm 2 k,pow_mul,h]
    norm_num
  have opd := orderOf_dvd_of_pow_eq_one (squareRoot p pRoot)
  have oqd := orderOf_dvd_of_pow_eq_one (squareRoot q qRoot)
  have cop : p.Coprime q := pp.coprime_iff_not_dvd.mpr (fun h => different ((Nat.prime_dvd_prime_iff_eq pp pq).mp h))
  have gr := Nat.dvd_gcd opd oqd
  rw [cop.gcd_eq_one] at gr
  have squ : x^2=1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one gr)
  obtain ⟨j,jp⟩ := op
  have xp : x^p=x := by rw [jp,pow_add,pow_mul,squ,one_pow,pow_one,one_mul]
  rw [xp] at pRoot
  have zero : (257:ZMod r)=0 := by
    have constant : (257:ZMod r)=(2:ZMod r)^8+1 := by norm_num
    rw [constant]
    change x+1=0
    rw [pRoot]
    simp
  exact r257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp
    ((ZMod.natCast_eq_zero_iff 257 r).mp zero))
end E11Even19

namespace E11Even19
open Finset

private theorem mersenne_residue {c : ℕ} (large : 2≤c) (noThree : ¬3∣c)
    (candidate : (2^(8*c+1)-1).Prime) : c%3=2 := by
  have expPrime := (Nat.prime_of_pow_sub_one_prime (a:=2) (by omega : 8*c+1≠1) candidate).2
  have noFirst : c%3≠1 := by
    intro r
    have divides : 3∣8*c+1 := by omega
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three expPrime).mp divides
    omega
  omega

/-- Every proper prime divisor has the same first binary source. The residue
condition also excludes its third power, since its square is one modulo three. -/
theorem prime_or_square {m r : ℕ} (om : Odd m) (size : 2 ≤ m) (noThree : ¬ 3 ∣ m)
    (pr : r.Prime) (r257 : r≠257)
    (each : ∀c e : ℕ, 2≤c → 2≤e → m=c*e →
      (2^(8*c+1)-1).Prime ∧ r∣2^(8*c)+1) :
    m.Prime ∨ ∃p,p.Prime ∧ p%3=2 ∧ m=p^2 ∧ (2^(8*p+1)-1).Prime := by
  let p := m.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k,mk⟩ := Nat.minFac_dvd m
  change m=p*k at mk
  have kp : 1≤k := by
    by_contra! small
    have z : k=0 := by omega
    rw [z,mul_zero] at mk
    omega
  by_cases one : k=1
  · left
    simpa only [mk,one,mul_one] using pp
  have k2 : 2≤k := by omega
  have ep := each p k pp.two_le k2 mk
  have op : Odd p := (Nat.odd_mul.mp (mk ▸ om)).1
  have p3 : ¬3∣p := fun h=>noThree (h.trans ⟨k,mk⟩)
  have residue := mersenne_residue pp.two_le p3 ep.1
  let q := k.minFac
  have qp : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨l,kl⟩ := Nat.minFac_dvd k
  change k=q*l at kl
  have lp : 1≤l := by
    by_contra! small
    have z : l=0 := by omega
    rw [z,mul_zero] at kl
    omega
  have pGrow : p≤p*l := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p lp
  have eqm : m=q*(p*l) := by rw [mk,kl]; ring
  have eq := each q (p*l) qp.two_le (pp.two_le.trans pGrow) eqm
  have same : p=q := by
    by_contra h
    exact no_common_head pr r257 pp qp op h ep.2 eq.2
  rw [←same] at kl
  have mpl : m=p^2*l := by rw [mk,kl]; ring
  have unit : l=1 := by
    by_contra ne
    have ptwo : 2≤p^2 := by nlinarith only [pp.two_le]
    have sr := (each (p^2) l ptwo (by omega) mpl).1
    have ps3 : ¬3∣p^2 := fun h=>p3 (Nat.prime_three.dvd_of_dvd_pow h)
    have bad := mersenne_residue ptwo ps3 sr
    rw [pow_two,Nat.mul_mod,residue] at bad
    contradiction
  exact Or.inr ⟨p,pp,residue,by simpa only [unit,mul_one] using mpl,ep.1⟩

end E11Even19

namespace E11Even19
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

theorem even_shape (tests : E11Even19Reduction.LocalTest) {a : ℕ} {Q : Finset ℕ}
    (modEight : a%16=8) (large : 262≤a) (block3 : a%48≠24) (block5 : a%80≠40)
    (hQ : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (outside : Disjoint Q ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ))
    (five : 5∈Q) (nineteen : 19∈Q)
    (E : (2^a+1)*2^18*(∏q∈Q,(q+1))=2^(a+1)*(3^6*257)*(∏q∈Q,q)) :
    (a/8).Prime ∨ ∃p,p.Prime ∧ p%3=2 ∧ a/8=p^2 ∧ 2^(8*p+1)-1∈Q := by
  let m:=a/8
  have ma : a=8*m := by dsimp [m]; omega
  have om : Odd m := ⟨a/16,by dsimp [m]; omega⟩
  have three : ¬ 3 ∣ m := by dsimp [m]; omega
  have nofive : ¬5∣m := by dsimp [m]; omega
  have up (q : ℕ) (hq : q∈Q) : q∣2^a+1 ∨ ∃p∈Q,q∣p+1 ∧ q<p := by
    have hd : q∣2^(a+1)*(3^6*257)*(∏p∈Q,p) := (dvd_prod_of_mem id hq).mul_left _
    rw [←E] at hd
    rcases (hQ q hq).1.dvd_mul.mp hd with h|h
    · rcases (hQ q hq).1.dvd_mul.mp h with h|h
      · exact Or.inl h
      · exact False.elim ((hQ q hq).2.1 ((Nat.prime_dvd_prime_iff_eq (hQ q hq).1 Nat.prime_two).mp
          ((hQ q hq).1.dvd_of_dvd_pow h)))
    · obtain ⟨p,hp,div⟩ := ((hQ q hq).1.prime.dvd_finsetProd_iff _).mp h
      have grow:=two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ p hp).1 (hQ p hp).2.1 div
      have := (hQ q hq).1.two_le
      exact Or.inr ⟨p,hp,div,by omega⟩
  obtain ⟨r,rin,root,anchor⟩:=anchored_root five up
  have r257 : r≠257 := by
    intro h
    rw [h] at rin
    exact disjoint_left.mp outside rin (by decide)
  have each (c e : ℕ) (hc : 2≤c) (he : 2≤e) (eq : m=c*e) :
      2^(8*c+1)-1∈Q ∧ r∣2^(8*c)+1 := by
    obtain ⟨oc,oe⟩ := Nat.odd_mul.mp (eq ▸ om)
    have cne3 : c≠3 := by
      intro h
      exact three ⟨e,by simpa only [h] using eq⟩
    have cne5 : c≠5 := by
      intro h
      exact nofive ⟨e,by simpa only [h] using eq⟩
    have dim := Nat.odd_iff.mp oc
    have c7 : 7≤c := by omega
    have form : a=8*c*e := by rw [ma,eq]; ring
    exact proper_head tests form oc oe c7 he hQ outside five nineteen E rin root anchor
  have cases:=prime_or_square om (show 2 ≤ m by dsimp [m];omega) three (hQ r rin).1 r257
    (fun c e hc he eq => ⟨(hQ _ (each c e hc he eq).1).1,(each c e hc he eq).2⟩)
  rcases cases with prime|⟨p,pp,rp,form,_⟩
  · exact Or.inl prime
  · have div : m=p*p := by simpa only [pow_two] using form
    exact Or.inr ⟨p,pp,rp,form,(each p p pp.two_le pp.two_le div).1⟩

end E11Even19

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H4_R1.H2 := by
  refine ⟨0,?_⟩
  intro a Q modEight large sieve shape reserved E budget five _twentyThree _thirtyOne many _four _separated
  have hQ (p : ℕ) (hp : p∈Q) : p.Prime ∧ p≠2 ∧ p≠3 := by
    obtain ⟨pr,nt,m⟩ := shape p hp
    exact ⟨pr,nt,fun eq => m (eq ▸ by simp)⟩
  have out : Disjoint Q ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) := by
    apply Finset.disjoint_left.mpr
    intro p hp bad
    apply (shape p hp).2.2
    rwa [show insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ)=
      ({3,7,11,17,43,67,83,257,331,661}:Finset ℕ) by decide]
  have nineteen := OMA.ElevenInitial.nineteen_in_normalized ElevenNo19Cert.close large shape reserved E budget
  have res:=E11Even19.even_shape E11Even19Numerics.numerical modEight large
    (sieve 24 (by decide) (by decide) (by decide)) (sieve 40 (by decide) (by decide) (by decide))
    hQ out five nineteen E
  rcases res with prime | ⟨p,pr,_,eq,_⟩
  · rw [Nat.primeFactorsList_prime prime] at many
    simp at many
  · rw [eq,pr.primeFactorsList_pow] at many
    simp at many
