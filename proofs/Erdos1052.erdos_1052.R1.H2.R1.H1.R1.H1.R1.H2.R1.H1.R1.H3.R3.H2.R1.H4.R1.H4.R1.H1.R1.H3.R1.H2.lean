import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib
/-! Exclude the mixed triple 61, 71, 73. The search method follows submission #139668. The proof bounds the next prime and checks every remaining choice. The tail estimate uses the geometric inequality in the imported reductions. -/
open Finset
open scoped BigOperators
namespace TernarySearch

def allowance (n : ℕ) : ℚ := ((n:ℚ)+1)/(n-1)
def wt (n p : ℕ) : ℚ :=
  if p ≤ 2 then 1 else min ((p:ℚ)/(p-1)) (allowance n)

theorem allowance_ge (n : ℕ) (hn : 4 ≤ n) : 1 ≤ allowance n := by
  have h : (4:ℚ)≤n := by exact_mod_cast hn
  unfold allowance
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

theorem wt_ge {n : ℕ} (hn : 4≤n) (q : ℕ) : 1 ≤ wt n q := by
  unfold wt
  split
  · rfl
  · apply le_min _ (allowance_ge n hn)
    have h : (2:ℚ)<q := by exact_mod_cast (show 2<q by omega)
    apply (le_div_iff₀ (by linarith)).mpr
    linarith

theorem wt_cap {n : ℕ} (hn : 4≤n) (q : ℕ) : wt n q ≤ allowance n := by
  unfold wt
  split
  · exact allowance_ge _ hn
  · exact min_le_right _ _

theorem wt_big {n p : ℕ} (hn : 4≤n) (h : n≤p) : wt n p = (p:ℚ)/(p-1) := by
  have hn' : (4:ℚ)≤n := by exact_mod_cast hn
  have hp' : (n:ℚ)≤p := by exact_mod_cast h
  simp only [wt,if_neg (show ¬p≤2 by omega)]
  apply min_eq_left
  unfold allowance
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

def value (w : ℕ → ℚ) (n : ℕ) : ℚ := (n.primeFactorsList.map w).prod

theorem value_ge {w : ℕ → ℚ} (hw : ∀ p, 1 ≤ w p) (n : ℕ) : 1 ≤ value w n := by
  unfold value
  generalize n.primeFactorsList = L
  induction L with
  | nil => simp
  | cons p L h =>
    simp only [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hw p) h

theorem value_mul (w : ℕ → ℚ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    value w (a*b) = value w a * value w b := by
  unfold value
  rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq, List.map_append, List.prod_append]

theorem value_prime (w : ℕ → ℚ) {q : ℕ} (hq : q.Prime) : value w q = w q := by
  simp [value, Nat.primeFactorsList_prime hq]

theorem value_dvd {w : ℕ → ℚ} (hw : ∀ p, 1 ≤ w p) {a b : ℕ}
    (hb : b ≠ 0) (h : a ∣ b) : value w a ≤ value w b := by
  obtain ⟨c, rfl⟩ := h
  rw [value_mul w (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
  exact le_mul_of_one_le_right (by linarith [value_ge hw a]) (value_ge hw c)

theorem value_prod (w : ℕ → ℚ) (T : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ p ∈ T, f p ≠ 0) :
    value w (∏ p ∈ T, f p) = ∏ p ∈ T, value w (f p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [value]
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, value_mul]
    · rw [ih (fun q hq => hf q (mem_insert_of_mem hq))]
    · exact hf p (mem_insert_self p T)
    · exact Finset.prod_ne_zero_iff.mpr (fun q hq => hf q (mem_insert_of_mem hq))


theorem value_twopow (n b : ℕ) : value (wt n) (2^b) = 1 := by
  induction b with
  | zero => simp [value]
  | succ b h => rw [pow_succ,value_mul _ (by positivity) (by decide),h,value_prime _ Nat.prime_two]; norm_num [wt]

theorem value_slots (n : ℕ) (hn : 4≤n) {B : List ℕ} (hp : ∀ p∈B,p.Prime) :
    value (wt n) B.prod ≤ (allowance n)^B.length := by
  induction B with
  | nil => simp [value]
  | cons p B ih =>
    have pr := hp p (by simp)
    have ps : ∀ q∈B,q.Prime := fun q h => hp q (by simp [h])
    have pos : B.prod ≠ 0 := List.prod_ne_zero (fun hz => (ps _ hz).ne_zero rfl)
    simp only [List.prod_cons,List.length_cons,pow_succ',value_mul _ pr.ne_zero pos,value_prime _ pr]
    exact mul_le_mul (wt_cap hn p) (ih ps) (zero_le_one.trans (value_ge (wt_ge hn) _))
      (zero_le_one.trans (allowance_ge n hn))

def gain (p : ℕ) : ℚ := ((p:ℚ)+1)/p

theorem tail_product (T : Finset ℕ) (b n : ℕ) (B : List ℕ) (hn : 4≤n)
    (hpB : ∀ p∈B,p.Prime) (ht : ∀ p ∈ T,p.Prime ∧ n≤p)
    (hd : (∏ p∈T,(p+1)) ∣ 2^b*B.prod*(∏ p∈T,p)) :
    (∏ p∈T,gain p) ≤ allowance n ^ B.length * (((n:ℚ)+1)/(n-3)) := by
  classical
  have hr : (4:ℚ) ≤ n := by exact_mod_cast hn
  let L := T.filter (fun p => ∃ j:ℕ,p+1=2^j)
  let tail := fun p:ℕ => if p∈L then allowance p else 1
  have inL {p : ℕ} (h : p∈L) := (mem_filter.mp h).2
  have leTail : ∏ p∈T, tail p ≤ ((n:ℚ)+1)/(n-3) := by
    rw [← Finset.prod_subset (f:=tail) (Finset.filter_subset (fun p => ∃ j:ℕ,p+1=2^j) T)
      (fun p _ h => by change (if p∈L then allowance p else 1)=1; rw [if_neg h])]
    calc
      _ = ∏ p∈L, allowance p := Finset.prod_congr rfl (fun p h => by simp [tail,h])
      _ ≤ _ := by
        apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.tail_bound L.card L n rfl hn
        · exact fun p h => (ht p (mem_filter.mp h).1).2
        · intro p h q hq lt
          obtain ⟨i,hi⟩ := inL h
          obtain ⟨j,hj⟩ := inL hq
          have ij : i<j := by
            by_contra! rev
            have := Nat.pow_le_pow_right (by decide : 0<2) rev
            omega
          have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j from ij)
          rw [pow_succ] at hpow
          omega
  have point (p:ℕ) (h:p∈T) : gain p * wt n p ≤ value (wt n) (p+1) * tail p := by
    obtain ⟨pr,le⟩ := ht p h
    have pR : (n:ℚ)≤p := by exact_mod_cast le
    have ident : gain p * wt n p = allowance p := by
      rw [wt_big hn le]; unfold gain allowance; field_simp [show (p:ℚ) ≠ 0 by linarith, show (p:ℚ)-1 ≠ 0 by linarith]
    rw [ident]
    by_cases hm : p∈L
    · simpa [tail,hm] using le_mul_of_one_le_left
        (zero_le_one.trans (allowance_ge p (by omega))) (value_ge (wt_ge hn) (p+1))
    · simp only [tail,if_neg hm,mul_one]
      have oddfac : ∃ q : ℕ,q.Prime ∧ q≠2 ∧ q∣p+1 := by
        by_contra! hno
        exact hm (mem_filter.mpr ⟨h,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime hno⟩)
      obtain ⟨q,qp,q2,qd⟩ := oddfac
      have even : 2 ∣ p+1 := by
        obtain ⟨k,e⟩ := pr.odd_of_ne_two (by omega)
        exact ⟨k+1,by omega⟩
      have co := (Nat.coprime_primes Nat.prime_two qp).mpr (Ne.symm q2)
      have small := Nat.le_of_dvd (by omega : 0<p+1) (co.mul_dvd_of_dvd_of_dvd even qd)
      have qR : (2:ℚ)<q := by exact_mod_cast (lt_of_le_of_ne qp.two_le (Ne.symm q2))
      have smR : 2*(q:ℚ)≤p+1 := by exact_mod_cast small
      have dv := value_dvd (wt_ge hn) (Nat.succ_ne_zero p) qd
      rw [value_prime _ qp] at dv
      apply le_trans _ dv
      simp only [wt,if_neg (not_le_of_gt (lt_of_le_of_ne qp.two_le (Ne.symm q2)))]
      apply le_min
      · unfold allowance; apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith
      · unfold allowance; apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; nlinarith
  have pp : 0 < ∏ p∈T,p := Finset.prod_pos (fun p h => (ht p h).1.pos)
  have pb : B.prod ≠ 0 := List.prod_ne_zero (fun hz => (hpB _ hz).ne_zero rfl)
  have dv := value_dvd (wt_ge hn) (by positivity : 2^b*B.prod*(∏ p∈T,p)≠0) hd
  have expandU := value_prod (wt n) T (fun p : ℕ => p+1) (fun p _ => Nat.succ_ne_zero p)
  have expandV := value_prod (wt n) T id (fun p h => (ht p h).1.ne_zero)
  change value (wt n) (∏ p∈T,p) = (∏ p∈T,value (wt n) p) at expandV
  rw [value_mul _ (by positivity) pp.ne',value_mul _ (by positivity) pb,value_twopow, one_mul,expandU,expandV] at dv
  rw [Finset.prod_congr rfl (fun p h => value_prime (wt n) (ht p h).1)] at dv
  have allprod := Finset.prod_le_prod (s:=T) (fun p h => show 0≤gain p*wt n p from
    mul_nonneg (by unfold gain; positivity) (zero_le_one.trans (wt_ge hn p))) point
  simp only [Finset.prod_mul_distrib] at allprod
  have wpos : 0<∏ p∈T,wt n p := Finset.prod_pos (fun p _ => zero_lt_one.trans_le (wt_ge hn p))
  have tpos : 0≤∏ p∈T,tail p := Finset.prod_nonneg (fun p h => by
    dsimp [tail]; split_ifs
    · exact zero_le_one.trans (allowance_ge p (hn.trans (ht p h).2))
    · norm_num)
  apply le_of_mul_le_mul_right _ wpos
  calc
    _ ≤ _ := allprod
    _ ≤ (allowance n^B.length * (∏ p∈T, wt n p)) * (((n:ℚ)+1)/(n-3)) :=
      mul_le_mul (dv.trans (mul_le_mul_of_nonneg_right (value_slots n hn hpB) wpos.le))
        leTail tpos (mul_nonneg (pow_nonneg (zero_le_one.trans (allowance_ge n hn)) _) wpos.le)
    _ = _ := by ring
theorem tail_linear (T : Finset ℕ) (b n : ℕ) (B : List ℕ) (hn : 4≤n)
    (hpB : ∀ p∈B,p.Prime) (ht : ∀ p ∈ T,p.Prime ∧ n≤p)
    (hd : (∏ p∈T,(p+1)) ∣ 2^b*B.prod*(∏ p∈T,p)) :
    (∏ p∈T,gain p) * (1-(2*(B.length:ℚ)+4)/((n:ℚ)+1)) ≤ 1 := by
  have nR : (4:ℚ)≤n := by exact_mod_cast hn
  let x : ℚ := 2/((n:ℚ)+1)
  have hx : 0≤x := by dsimp [x]; positivity
  have hle : x≤1 := by dsimp [x]; rw [div_le_iff₀ (by linarith)]; linarith
  have hz : 0≤1-2*x := by dsimp [x]; field_simp; linarith
  have bern (k:ℕ) : 1-(k:ℚ)*x ≤ (1-x)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      calc
        _ ≤ (1-(k:ℚ)*x)*(1-x) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) (sq_nonneg x)]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith)
  have inv : 1-x = ((n:ℚ)-1)/(n+1) := by dsimp [x]; field_simp; ring
  have inv' : 1-2*x = ((n:ℚ)-3)/(n+1) := by dsimp [x]; field_simp; ring
  have lower : 1-(2*(B.length:ℚ)+4)/((n:ℚ)+1) ≤ (1-x)^B.length*(1-2*x) := by
    calc
      _ = 1-((B.length:ℚ)+2)*x := by dsimp [x]; ring
      _ ≤ (1-(B.length:ℚ)*x)*(1-2*x) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) B.length) (sq_nonneg x)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (bern _) hz
  have hprod : 0≤∏ p∈T,gain p := Finset.prod_nonneg (fun p _ => by unfold gain; positivity)
  apply (mul_le_mul_of_nonneg_left lower hprod).trans
  apply (mul_le_mul_of_nonneg_right (tail_product T b n B hn hpB ht hd)
    (mul_nonneg (pow_nonneg (by linarith : 0≤1-x) _) hz)).trans
  rw [inv,inv']
  have hi : allowance n * (((n:ℚ)-1)/(n+1)) = 1 := by unfold allowance; field_simp [show (n:ℚ)-1 ≠ 0 by linarith,show (n:ℚ)+1≠0 by linarith]
  have hz' : (((n:ℚ)+1)/(n-3))*(((n:ℚ)-3)/(n+1))=1 := by field_simp [show (n:ℚ)-3≠0 by linarith,show (n:ℚ)+1≠0 by linarith]
  calc
    _ = (allowance n * (((n:ℚ)-1)/(n+1)))^B.length * ((((n:ℚ)+1)/(n-3))*(((n:ℚ)-3)/(n+1))) := by rw [mul_pow]; ring
    _ ≤ 1 := by rw [hi,hz']; simp

def loNum : ℕ := (2*3^5*257*37*31*47)*2^262
def loDen : ℕ := (2^27*48)*(2^262+1)
def hiNum : ℕ := 2*3^5*257*37*31*47
def hiDen : ℕ := 2^27*48

theorem upperIndex {T : Finset ℕ} {b n u v : ℕ} {B : List ℕ} (hn : 4≤n)
    (hpB : ∀ p∈B,p.Prime) (ht : ∀ p∈T,p.Prime ∧ n≤p)
    (hd : (∏ p∈T,(p+1)) ∣ 2^b*B.prod*(∏ p∈T,p))
    (low : (loNum:ℚ)*v ≤ (loDen:ℚ)*u*(∏ p∈T,gain p))
    (gap : loDen*u<loNum*v) :
    n+1 ≤ ((2*B.length+4)*(loNum*v))/(loNum*v-loDen*u) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have nR : (4:ℚ)≤n := by exact_mod_cast hn
  have ub := tail_linear T b n B hn hpB ht hd
  have need : ((n:ℚ)+1)*((loNum:ℚ)*v-loDen*u) ≤ (2*(B.length:ℚ)+4)*(loNum*v) := by
    by_cases pos : 0≤1-(2*(B.length:ℚ)+4)/((n:ℚ)+1)
    · have H := mul_le_mul_of_nonneg_right low pos
      have H' := mul_le_mul_of_nonneg_left ub (by positivity : 0≤(loDen:ℚ)*u)
      have res : (loNum:ℚ)*v*(1-(2*(B.length:ℚ)+4)/((n:ℚ)+1)) ≤ (loDen:ℚ)*u := by nlinarith only [H,H']
      field_simp at res
      linarith only [res]
    · have r : (n:ℚ)+1 < 2*(B.length:ℚ)+4 := by
        have := lt_of_not_ge pos
        have h : 1 < (2*(B.length:ℚ)+4)/((n:ℚ)+1) := by linarith
        have hh := (lt_div_iff₀ (by linarith)).mp h
        linarith
      calc
        _ ≤ ((n:ℚ)+1)*(loNum*v) := mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg (Nat.cast_nonneg (α:=ℚ) loDen) (Nat.cast_nonneg u))) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right r.le (by positivity)
  have ce : ((loNum*v-loDen*u:ℕ):ℚ)=(loNum:ℚ)*v-loDen*u := by rw [Nat.cast_sub gap.le]; push_cast; rfl
  rw [←ce] at need
  exact_mod_cast need
def nonOdd3 (p : ℕ) : ℕ := (p+1).factorization 3

def Shape (T : Finset ℕ) (t : ℕ) : Prop :=
  (∑ p∈T,nonOdd3 p)=t ∧ ∀ p∈T, nonOdd3 p≤1

def costs (t : ℕ) : List ℕ := if 0<t then [0,1] else [0]

theorem take_cost {T : Finset ℕ} {p t : ℕ} (hs : Shape T t) (hp : p∈T) :
    nonOdd3 p ∈ costs t ∧ nonOdd3 p ≤ t ∧ Shape (T.erase p) (t-nonOdd3 p) := by
  obtain ⟨hs,hc⟩ := hs
  have hsum : nonOdd3 p + (∑ r∈T.erase p,nonOdd3 r) = t := by
    rw [←hs]; exact Finset.add_sum_erase T nonOdd3 hp
  have h := hc p hp
  refine ⟨?_,by omega,by omega,fun q hq => hc q (Finset.mem_of_mem_erase hq)⟩
  unfold costs; split_ifs <;> simp <;> omega

def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1,[])]
  | p::ps =>
    let l := splits ps
    (l.map (fun v => (v.1,p::v.2))) ++ (l.map (fun v => (p*v.1,v.2)))

theorem splits_cover {B : List ℕ} (hB : ∀ p∈B,p.Prime) {d : ℕ} (hd : d ∣ B.prod) :
    ∃ rest : List ℕ, (d,rest) ∈ splits B ∧ ∀ p∈rest,p.Prime := by
  induction B generalizing d with
  | nil =>
    have e : d=1 := Nat.eq_one_of_dvd_one (by simpa using hd)
    exact ⟨[],by simp [splits,e],by simp⟩
  | cons q qs ih =>
    have qp := hB q (by simp)
    have listP : ∀ p∈qs,p.Prime := fun p h => hB p (by simp [h])
    simp only [List.prod_cons] at hd
    by_cases h : q∣d
    · obtain ⟨v,rfl⟩ := h
      have dv : v∣qs.prod := Nat.dvd_of_mul_dvd_mul_left qp.pos hd
      obtain ⟨l,hm,hl⟩ := ih listP dv
      refine ⟨l,?_,hl⟩
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨(v,l),hm,rfl⟩
    · have co := (qp.coprime_iff_not_dvd.mpr h).symm
      obtain ⟨l,hm,hl⟩ := ih listP (co.dvd_of_dvd_mul_left hd)
      refine ⟨q::l,?_,?_⟩
      · apply List.mem_append_left
        exact List.mem_map.mpr ⟨(d,l),hm,rfl⟩
      · simpa using And.intro qp hl

theorem split_prod {B L : List ℕ} {d : ℕ} (h : (d,L) ∈ splits B) : d*L.prod=B.prod := by
  induction B generalizing d L with
  | nil => simp [splits] at h; simp [h.1,h.2]
  | cons p B ih =>
    simp only [splits,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨v,l⟩,hv,e⟩ | ⟨⟨v,l⟩,hv,e⟩
    · cases e
      simpa [List.prod_cons,mul_left_comm,mul_assoc,mul_comm] using congrArg (p * ·) (ih hv)
    · cases e
      simpa [List.prod_cons,mul_left_comm,mul_assoc,mul_comm] using congrArg (p * ·) (ih hv)
theorem extract_min {S : Finset ℕ} {p b t : ℕ} {B : List ℕ}
    (hB : ∀ q∈B,q.Prime) (hp : p∈S) (hbig : 4≤p) (hle : ∀ q∈S, p≤q)
    (pr : ∀ q∈S,q.Prime) (sh : Shape S t)
    (hd : (∏ q∈S,(q+1)) ∣ 2^b*(3^t*B.prod)*(∏ q∈S,q)) :
    ∃ j ∈ costs t, ∃ d : ℕ, ∃ rest : List ℕ,
      (d,rest) ∈ splits B ∧ (∀ q∈rest,q.Prime) ∧ ∃ k : ℕ, 1 ≤ k ∧
      p+1 = 2^k*(3^j*d) ∧ Shape (S.erase p) (t-j) ∧
      (∏ q∈S.erase p,(q+1)) ∣ 2^b*(3^(t-j)*(p::rest).prod)*(∏ q∈S.erase p,q) := by
  let u := ordCompl[2] (p+1)
  let d := ordCompl[3] u
  let j := nonOdd3 p
  let k := (p+1).factorization 2
  obtain ⟨hm,hjt,sh'⟩ := take_cost sh hp
  have nz : p+1 ≠ 0 := by omega
  have unz : u≠0 := (Nat.ordCompl_pos 2 nz).ne'
  have hj : u.factorization 3 = j := by simp [u,j,nonOdd3,Nat.factorization_ordCompl]
  have hu : 2^k*u=p+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hu' : 3^j*d=u := by simpa only [←hj] using Nat.ordProj_mul_ordCompl_eq_self u 3
  have eq : p+1 = 2^k*(3^j*d) := by rw [hu',hu]
  have oddp := (pr p hp).odd_of_ne_two (by omega)
  have even : 2 ∣ p+1 := by obtain ⟨v,hv⟩ := oddp; exact ⟨v+1,by omega⟩
  have hk : 1≤k := (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp (by simpa using even : 2^1∣p+1)
  have dpu : d∣u := Nat.ordCompl_dvd u 3
  have dp : d∣p+1 := dpu.trans (Nat.ordCompl_dvd _ 2)
  have pD : p+1 ∣ 2^b*(3^t*B.prod)*(∏ q∈S,q) :=
    (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans hd
  have co : (p+1).Coprime (∏ q∈S,q) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    have hnd : ¬q ∣ p+1 := by
      intro hdiv
      have q2 := hle q hq
      have co := (Nat.coprime_primes Nat.prime_two (pr q hq)).mpr (by omega)
      have leq := Nat.le_of_dvd (by omega : 0<p+1) (co.mul_dvd_of_dvd_of_dvd even hdiv)
      omega
    exact ((pr q hq).coprime_iff_not_dvd.mpr hnd).symm
  have dc2 : d.Coprime 2 := ((Nat.coprime_ordCompl Nat.prime_two nz).coprime_dvd_right dpu).symm
  have dc3 : d.Coprime 3 := (Nat.coprime_ordCompl Nat.prime_three unz).symm
  have dB : d∣B.prod := (dc3.pow_right t).dvd_of_dvd_mul_left <|
    (dc2.pow_right b).dvd_of_dvd_mul_left (dp.trans (co.dvd_of_dvd_mul_right pD))
  obtain ⟨rest,mem,hpr⟩ := splits_cover hB dB
  refine ⟨j,hm,d,rest,mem,hpr,k,hk,eq,sh',?_⟩
  have dpos : 0<d := Nat.ordCompl_pos 3 unz
  have divpos : 0<3^j*d := by positivity
  have hC := split_prod mem
  have pow3 : 3^t = 3^j*3^(t-j) := by rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase S (fun q : ℕ => q+1) hp,
    ←Finset.mul_prod_erase S (fun q : ℕ => q) hp] at hd
  change (p+1)*(∏ q∈S.erase p,(q+1)) ∣ 2^b*(3^t*B.prod)*(p*(∏ q∈S.erase p,q)) at hd
  obtain ⟨z,hz⟩ := hd
  refine ⟨2^k*z,?_⟩
  apply Nat.eq_of_mul_eq_mul_left divpos
  rw [eq,←hC,pow3] at hz
  simp only [List.prod_cons]
  nlinarith only [hz]

def window (m low high : ℕ) : List ℕ :=
  let start := ((low+1)/m).log2+1
  let stop := ((high+1)/m).log2+1
  (List.range (stop-start)).map (fun i => 2^(start+i)*m-1)

theorem mem_window {low high m p k : ℕ} (h : p+1=2^k*m) (hm : 0 < m)
    (hk : 1≤k) (lo : low<p) (hi : p≤high) : p ∈ window m low high := by
  let st := ((low+1)/m).log2+1
  let en := ((high+1)/m).log2+1
  have stle : st≤k := by
    dsimp [st]
    rw [Nat.log2_eq_log_two]
    apply Nat.log_lt_of_lt_pow' (by omega)
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    omega
  have kstop : k<en := by
    dsimp [en]
    rw [Nat.log2_eq_log_two]
    apply Nat.lt_succ_of_le
    apply Nat.le_log_of_pow_le (by decide : 1<2)
    apply (Nat.le_div_iff_mul_le hm).mpr
    omega
  unfold window
  apply List.mem_map.mpr
  refine ⟨k-st,List.mem_range.mpr (by change k-st<en-st; omega),?_⟩
  change 2^(st+(k-st))*m-1=p
  rw [Nat.add_sub_of_le stle]
  omega

theorem gain_one (S : Finset ℕ) (hp : ∀p∈S,0<p) :
    1≤∏ p∈S,gain p := by
  apply Finset.one_le_prod
  intro p h
  unfold gain
  apply (le_div_iff₀ (by exact_mod_cast hp p h)).mpr
  linarith

theorem lowerIndex {S : Finset ℕ} {u v p : ℕ} (hp : p∈S) (hs : ∀p∈S,0<p)
    (high : (hiDen:ℚ)*u*(∏ x∈S,gain x) < (hiNum:ℚ)*v) :
    hiDen*u/(hiNum*v-hiDen*u) < p := by
  have hden : hiDen*u<hiNum*v := by
    have le := mul_le_mul_of_nonneg_left (gain_one S hs) (show 0≤(hiDen:ℚ)*u by positivity)
    rw [mul_one] at le
    exact_mod_cast le.trans_lt high
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  have hpp : (0:ℚ)<p := by exact_mod_cast hs p hp
  have hgain : gain p ≤ ∏ x∈S,gain x := by
    rw [←Finset.mul_prod_erase S gain hp]
    apply le_mul_of_one_le_right (by unfold gain; positivity)
    exact gain_one _ (fun x h => hs x (Finset.mem_of_mem_erase h))
  have hineq := (mul_le_mul_of_nonneg_left hgain (show 0≤(hiDen:ℚ)*u by positivity)).trans_lt high
  unfold gain at hineq
  field_simp at hineq
  have real : (hiDen:ℚ)*u < p*((hiNum:ℚ)*v-hiDen*u) := by nlinarith only [hineq]
  have ce : ((hiNum*v-hiDen*u:ℕ):ℚ)=(hiNum:ℚ)*v-hiDen*u := by rw [Nat.cast_sub hden.le]; push_cast; rfl
  rw [←ce] at real
  exact_mod_cast real
def factorTableBlocks : ℕ → ℕ
  | 0 => 0x3eb5e7a95dec3000000000000000000000000c7410d8999b31196ac477700000000000000000079a06326c07fc42f8c32db29fd5700000000000000dd5b6959860cd0c62b1cda063d38c14d000000000000000000000000000000007e7788f306c3ff000000000000000000000000000017e7f2ad996595f39b000000000000000000000000025d9e3d73c71209e7bea90000000000000000000000000000119134e99788a5bb2700000000000000000000a4f18fd868d8131dfaf43c2bdd000000059e843bdc3a421388f260bf91c6aa50b7d2a5e3000000000000000000000000000093f6ab5c2cb6676db500000000000000000000000000aee161c1d2cc93e68ca50000000000000000000003f8ced7bf1844a67b5f9483a7000000000000000000000000000000019db0f1277af527000000000002f5d2ea5c832a4a591537c17a5c778793f7000000000000000000000000000005398083942da64a0b
  | 1 => 0x32e0f631a3a54c63507b000000000000000000000da1d6bff627d46758be23012500000000000000007e8b0a349225b8c9dc095c0ea1b0cb00000000000000000001007a0e04be8c3a3cfc10a24bb50000002ab60c1e432cbf99af4791145c6fbb4e5c89dc6f00000000000005ffb856144ccc6df65255e419ff321f6300000000000000000114f51fc1460fcbb077f3c3cfcd7500000000000000000000000000000026129c867cd3292b0000000000000000000065f47b71ffe1acd7e055caf35d00000000000000009d03cf88a8de583fa1b1d03fc989310000000000000000000071f98e2dcad3b7b2f9341c109300000000000000000000000000001976a7c8d31593a3670000000000000000001f3aa9ce1cd9fa79017905bcd5b100000000000000000000000001e85a5b89221b535c145d00000000a4adfbf24a124881b58850d0830498c9d0c2f7000000000000000000027c276929ca24270d9bcc5024c7
  | 2 => 0xc7fa1f397f2414f000000000000000000000000000008697fd19c83cb050100000000002157282ee58ffce5434fe87841b973f299ad0000000000000000000002acf19dc0ff69513407cc5ce1000000000000000000000002cfa4b2caf9e57c0de0a6ed0000000000000015c5e53f75a2c0c42e42d08b1a4172c7000000000000000000000184d074157abd1719df701e2b0000000000000133af4a58fe0a1d19267aaf431f6f0207000000000000000000127f6cb3c32bdf17f492f64f5f3b000000000000000000000014726cabf76863d364a4e0df000000000000000000000000000af64d21f4ca807e6c65000000000000000000000005677cb9d93dc69ddd69a7c50000000000000000000d68f3b37d62d1fa1b3e5071db3f0000000000000000000000000c87bf8ba30f83a8f2ed6100000000000000000000000460d0718d1e3d4c30bfe95900000000000000000000000329b43cbf4202521b66cfb3
  | 3 => 0x21d900714438d9381be900000000000000000004264c542e8740353ee8e4d2cae700000000000000804bd39fc92270fb419a8beb4ed85a9300000000000000000000011f520eac5c430d245972de570000000000000000000000fa77be4371dba4231c75a3230000000000000000000010bb029fd34f8246c6c5c9e26d000000000000000000000000190473234ec853c6c3018300000000000000000000000012747269f6232d65b177130000000000000000000000000018e1d90a253e5f9c239f00000000000000000000000000000000bfd7da6ade7ec5000000000000000000000000001c1ef31c539cdd2bdb59000000000000000000000000000000000010060e67cd1f0000000000000000000000004d0109cd99fdb1e9ea69ad0000000000000000000000000001459dfa7d56b3c2784f0000000000000000000000000000118dc2d0c5cbb108910000000000000000000000000000001e1beed1788863a1
  | 4 => 0x216e9e4a8c17b428466b5bb7159c90000000000000006142a20b45975d65c98ee1f776f75e1000000000000000000000000004d1d8900e568d9bcf72f00000000000000003604ce54e94f2e3ed65deff2889e7300000000000000000000000007d42d76e14738da6de4f1000000000000000000000020230088185ac73285671dbd0000000000000000000000000000000000680cbd0397330000000000000000000000000000000504abcc672d965300000000000000000000001a1963ee7cdb919fc4b62a4b000000000000000000000000001a16270b8a1ab1f19fb50000000000000000003f757b1b562bc703122e2a480547000000000000000000053ca24ef674f0151d7518ad93250000000000000000000000000000000000000cf8d40b1b0000000000000000000000000000001b268d449b40f91700000000000000001df0cba6708001e532b670f3b8bfe10000000000000000000000000008230c44e292eefa061f
  | 5 => 0x182f4b4b5d81f3a4d8ac594556edb754757d1990a8a0500000000000000000001940bbd4f9235d702a96c5e4af100000000000000000113ddd368422002f5ed9f4e68979b00000000000000000000a374d09576c566bb2f831488d3000000000000000000000000063761d60baba4b6a564410000000000007373645cede777c4f6125a6874a23d1d0900000000000000000000132e7d433330f6e7f644ed3d5500000000000000002d3d9391f29c7dcddede3ec9b41dfd000385023a29713ec3683658db267969c2a6756fc0149f00000000000000000000000000107438ed9c86556d4e2100000000000000000000161461ce122aa2c5f81b94b89f0000000000000000002ab2c13be714180a9f844dea1c71000000000000000000000000000013ce42bf9ec8bfdf150000000000000000000000006aae092d5190fb0fc9fbfd00000000000000000000000000a9d730e1ce1ea2b724b500000000000000000051106025b5c3b31993a030008b3d
  | 6 => 0xd980114c9deca1026bc30e42810cf49000000000000000000fe4e72f758ec366b69dff2221fe30000000000000000526b4850555853670f98b82438b9070000000000000000000001195407259e361de677d01f25000000000000000000000000603376c15ef1fa132a107d0000000000000000000000000000189da85a3f0c0096bf00000000000000000000000000063e5af3ee175df152c50000000000000000000000000000000000440f6caca1f10000000000000000000001bfa72a30fc69fa82a263cf8300000000005349936a3c35088abeb87e38f56ae507f3f100000000000000000000000009816105d289659b9e37db00000000000000034e7a57c5ebcfdb1e25d9aaaf9f452300000000000000000000015a6ce78426765128254357f5000000000000000000065d0e1afe75dca941e81cf3a39b0000000000000000000000dd2c027a340cf732d5fdcda900000000000012156270569ea44f303e198d27b7de0941
  | 7 => 0x2e54b280f6b07fd38e828d00b0000000001e9e03163076632c9d98a2fd98407af1cc1af00000000000000000000000000019518f3f660ca38af5300000000000000000000000000000000000f8ebc19a6e5000000000000000000000000000021dd21d5786d55daf300000000000000000000d5ab2c8753d59d081f31f378d500000000000000000000000fa4417966b07257580682ed00000000000000000000000a5c1701bc3583b78e414c83000000000000000000160ee05816d94d2a62f77f75666700000000000000000000071883a867ba2c2e6cadeae133000000000000000000000000000cdd1fe520988ca96eb3000000000000000000010816f057bfe6e1aa916fdee59f0000000000000000000000000e57a2a674a11a0d570fad00000000000000000014b02aa320782c7615aab01cadf700000000000000000000000021a5c02ae3867dfa48f72b00000001737424798516a6c48e60ce95c03e2ee3332dad
  | 8 => 0xd08ff70dc2a2dad588eea801cf831000000000000007516764e62939adc6568ff9a7b5110b100000000000000e4fda3d592cc1f4c7dce082d1b14ca5d0000000000003eb6b87ef897380509a44fe771743387e90000000000000000adbdaf353c5e3cdeae1f089b6789970000000000000002be6506a7453409e153827de4a48277000000000000001384ae5f8a7d6b86130c5951e9d4e8490000000000000000000000104e4792e28f7954ef0a127b000000000000000000196f37abaf108e074008c1f7d16b0000000000000000015152adb4a5cce7d4dcf22ad582770000000000000000000000aae8ffb476e05214ccb3f97f00000000000001892465a10040192a4f2a5b52f2ab0bf5000000000000000000000d9cec917e36afc01f04ca576d0000000000000000000000000000047ba7b7199be770f5000000000000000000000018ba6b5decd0ee8830fa24df00000000000000000000000000014e3904bf4614841277
  | 9 => 0x63f10619a88739198dac4e5abb61d11943e9000000000000000000000000000037a318a25a7b355e970000000000000000002237a0b6820e539c6c2804c8c949000000000000000000008ee0d47887111156bd7a662f7500000000001a996329a7f04430f87c3287a09ac352801b000000000000000009eb5fdce06500d568b76df789b8f9000000000000000000000000006b5365f7ba6fe1c8197d00000000328e8cbd94735deadbff34a3214b5db8ba33ad000000000000000000000000000000156eba05775da8f30000000000000000002c78815d448db2c4a369d54bef1500000000000000000000000000155fbe2cba31d6defb030000000000000000000000000000000842496fcd72318b00000000000000000001fc807bdd67b2207a212aab2359000000000000000000002646684a88d4df31996ad8a2a70000000000000092d69503eac2a3d76952ca6d21ae31df00000000000000000000000a52cb0b4028b86981b50605
  | 10 => 0x36a8011851b6ffa3d883000bdf2915f8f4a60d4c8f166b0549bdda49f27c78af1f00000000000000000000000000aca435fce294f844c6010000000000000000000009a9dcee93cfebea6afa5bfa8b000000000000e79434063739bfd83b11257c64bb5d020f000000000000000027dfcacf45cb8044644851c122e0c5000000000000000001ec278cf4741c1030e30135280d4900000000000000000000000000000005cd448daf3ff0210000000000000000000000001849147de3ad99e42d864900000000000000000000001df0d945ec9bc32d89b60c85000000000000009ed13875a79036320a3cd2953833818700000000000000000000216113289c680843afb0a0618f0000000000000000000000000000000010aa356b0e1d5b000000000000000000000001551b5b92a4839637959b7900000000000000155303c0299cd7e569718546754987090000000004526d5c1912e0ba1c2e2afb7f9d80f4c5c689
  | 11 => 0x528d05fb2be0c3787e9c1e700000000000000000000000016b60926d37466d81edc81000000000000000000000000afe20b2811a0e6fc6c64d3000000000000000010da3d114cfe9d02e90b85f56367af000000000000000000000022bb9f050cfd283f04b0257d000000000000000000000010d8639bd365db4c6a37041100000000000066fe565b131562ed56e94aef0d90d8e0cb000000000000000005718e2a18fc18fc94eca6288a5c15000000000000000000000000011b7ff1531841d5914e7900000000000000000000000000002261b07305ed2ff6b7000000003fbc639b9ec70ff23d6765a38cac5a56acb89f00000000000000670f3c541f4a25fbd9a79c17d543cc5300000000000000000000000000312e887eecd1facab19f000000000000000000bb97a33109679abd13239ec2e1950000000000000000057633fce1881c6773f6b5abba08d7000000000000012534ef4b23b572f4f50fbee4a9dab745
  | 12 => 0x18cd419716ca1e9aa7b473ff373700000000000000000000000000068f369f5b36404a6a7700000000000000000000000000000c6d428a9138009d61000000000000000000226467d51898e59feb24aed6e75b0000000000000000000741019bcea04474a69415c27e610000000000000000000000000000001300324fff9cfab500000000001186c5ac109eef6db5b7b32997f592d98a1b00000000000011359b04e3bbb5e40c8786d69420d38cd900000000000000000278f8a42c202cd9b499c73f53b3390000000000000000000000000006ce9f81bf99cb1e589b00000000000000000000000001eb18c634fd9a4b460f99000000000000000000001c0fd9d74df842a6f2dd6b1e99000000000000000000000000865364c2341b410775c1b700000000000000000000000001fb64ecfb10ec1f9af30b00000000000000000000000008cc56dd40cf21b0bb74d5000000000000000000000000000063722ff72c5c4760c3
  | 13 => 0x820076a1875fb00d2cd65091637c2bd000000000000000000000000023c25b1f993dc80e08afd00000000000000000000000000021a80f22347f07fa5ef000000000000000000000000000230561632f9fda5cfc10000000000000000000239e615d003caba66cab04ac37f00000000000000000000beb8367c56f8bf13cfc057dded00000000000000019102b509564c2850fe0b7416c4a36700000000000000000052ac8fc2decd30a723a6e3e6d1c30000000000000000000006cb3833ac404332d421c1812700000000000000031c75527d1367369ec1a5187445ef0500000013204e5720b4c1cd1e9df0942db30e98f9a4f367000000000000000001072be85f5aca57994388a9899bd30000000000000000000000000000000000a3c48684d33100000000000036043621fb6585fb28258e8c1b361acfe700000000000000000000000006e0e4c72434e4b07bce9d0000000000000257a79c15bf057d452d39f043dda9abf7
  | 14 => 0x5dd52a5c96f7da7f30bcb028cc4168210000000000000000018f442bf7876ca17eade9c22f412900b0bdfc87606458fe55d28b7c55f4275e8cfd547ed7bb0000000184c1978a6bd79bda5deca0fda2a772c3494215000000000000000000000000000000085d00c18ca9e0c1000000000000000000638a7e387977e51612f3c90f208d00000000000000000000000000000295fd652121088733000000000000000000ae9c8eb1d7f8141e60e12f28785f0000000000000000000000004d84d281e2dd858c07f40b000000000000000000020fd0be132edfe11eddc7ff9afd0000000000000000000000524b95ee9897570a45a5223f0000000000000000000000012aa9e76e4d2bf4253848c100000000000000000000000000059ee17976f46d86dbc500000000000000000000000ff99235ea56ee29154945d7000000000000054ba71b4d5043fefe2b325cabb6c8ad7b0000000000000000000016043b87a10ddd0f78be7fafd5
  | 15 => 0x100000000000000000012e6f2b0dbd69d6b4311093e9e6d0000000000000000000000000000006b89d6325004e9c3000000000000000000000000000035cbd72497620f4b8100000000000000000000000000008bb6ed0f958df7ffa5000000000088601489303c979c457ac5b1f527fa03594b0000000000000000000000002645dcc1b70c3d101350810000000000000000164f0bb1fe602f398d7d9c9c2add1500000000000000001211395ff95cf076f6b87740b1678d0000000000000000000000000000092e25f387232a3d9d0000000000297b60a073d01472de1eaa555fa4827f46af
  | _ => 0

def factorTable (i : ℕ) := (factorTableBlocks (i/16)).shiftRight (184*(i%16)) % 24519928653854221733733552434404946937899825954937634816

def extraTableBlocks : ℕ → ℕ
  | 0 => 0x1011f01010101010101010101010101
  | 1 => 0x1010101010101010101010101010101
  | 2 => 0x1010101010101010101010101014701
  | 3 => 0x1010101010101010101010101010101
  | _ => 0

def extraTable (i : ℕ) := (extraTableBlocks (i/16)).shiftRight (8*(i%16)) % 256

def extraWitness (_ : ℕ) := (0:ℕ)

/-- A rejection requires an actual proper divisor, regardless of the table entry. -/
def rejects (p w : ℕ) : Bool :=
  let g := p.gcd w
  1 < g && g < p

def discarded (p : ℕ) : Bool :=
  p ∈ ([67,83,257,331,661] : List ℕ) || (p+1)%5 == 0 || (p+1)%19 == 0 || (p+1)%257 == 0 ||
  rejects p (factorTable (p%251)) || rejects p (extraTable ((p/251)%64)) ||
  rejects p (extraWitness p)

theorem prime_not_rejected {p : ℕ} (hp : p.Prime) (w : ℕ) : rejects p w = false := by
  have h := (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p w)
  rcases h with e|e <;> simp [rejects,e]


/- Prechecked exponent lists for frequently occurring odd parts. The general window covers all other inputs. -/
def rowBlocks : ℕ → ℕ
  | 0 => 0x80000b6f8585ff000000000000000000007001e266d3b3690000000000000000001460000119f6900500000000000000000000800143e51f085b02b9a248b2071840c206f000000000000300000000000000000000f000000b6fa0af01f4d134b2071440c207800000000000010000000000000000000000000000000000
  | 1 => 0x800003ffcf400900000000000000000a08d00000046fdc3900000000000000000e09000000467dac01000000000000000000000000000000000000000000000000000704700000001e5e39000000000000000010316000000006d7b700000000000000000000c0000048fff6df0000000000000000000500000011274849
  | 2 => 0x9100000002c98cd000000000000000000004000000198c55100000000000000000004800000003cbc710000000000000000000890000000cb03c30000000000005532c5055000000079ffff00000000000000000000a0002effe48001000000000000025745065000000007ffff000000000000000000012000006a7b8fb9
  | 3 => 0x5450560000003cfff7f000000000000000000012000000050fbed00000000000000000000b0000079ffffff0000000000000000000080008cffbfffff0000000000000000003150000000a1f7b900000000000000000001900000000bffff000000000000000000147000036bfe7fbf0000000000000000004940000002efff73
  | 4 => 0x2cb00001664e738900000001b69230b20709d00000000f2f3d0000000000000000000180000000f3fffd00000000000000000000e00000091f528300000000000000e3080a300000000017ff00000000000000000001a0000000ffffdf0000000000000000172de00000000ffffd00000000000000000e1100000000b6fa0b
  | 5 => 0x38612b000000000002f0000000000000000004510000003b78e6f00000000000000000000707ffbc00085ff00000000000000000000e00123ff7fffff0000000000000000001cb000003cfe011f00000000000000000000900010cc78b7ff00000000001a2c714205b00000000027ed0000000000000000001c80000005069cdd
  | 6 => 0x14a0000011bf70e300000000000000000000a00001ffe7c00300000000000000000000f000000000cb030000000000000000000d2000000022c9b70000000000000132c9058000000017fffd000000000000000008088000237ff957b90000000000000000002cb00177ffdfffff0000000000000000050890000000164c8b
  | 7 => 0x110000000f3f82300000000000000000028f0000017fff3ff0000009e565344d2450e7000000000003d000000000000000000000000000000000000000000000000000018d0000002dbffc300000000000000000d0520000000138cbb00000000000000000e08f00000016dfffd0000000000000000000170000000001a11
  | 8 => 0xe0aa000000000004700000000000000000000d000002ffe6fff00000000000000001409900000000daf9f000000000000000545057000000011ff1d0000000000000000001870000141a7e46f00000000000000000020c000000d4f90c900000000000000000b1530000001e7f00900000000000000000049200011ff3f3ff9
  | 9 => 0x5560000001e7ffff00000000000f38a1c3091000000023fffd0000000000000000000000000000000000000000000000000011252000000009fb3d000000000000000000454000001fffeff700000000000000044915200000000f3f490000000000004cb1c3068000000000004900000000000000000000b00000010cbccd
  | 10 => 0x6000016dfffffd00000000000000000000c00000bff7e8010000000000000134090d50000000353ffd000000000000000000190000000237ed6b00000000000000000020a000009c6bb8b900000000000000000028c0000043abff2b00000000000000000d30d0000001e5e72b0000000000000185c9219000000006d7fd
  | 11 => 0x608a0000119f42801000000000000000003050000000134c08300000000000000001f2df0000000003ffd00000000000000000d14d00000091fb6250000000000000000002ce0000000b263330000000000000000002d6000000063646300000000000000000000800000685dff2500000000000000000000d0000000467ff9
  | 12 => 0x44d1510000daff9feff0000000000000000100570000002ffff9d00000000000000000019400000002ffff9000000000000000000000000000000000000000000000000048c196000000005b7c3000000000000000011052000000f3fffdf0000000000000000000140000001ffe7ff00000000000000000000d0000000a0d3b7
  | 13 => 0xf0de00000003fffdf0000000000000000000840000b6ffe91c300000000000000060c11a000000002ffe700000000000000000004c0000091ffb46f00000000000000000008700000000eddfd0000000000000000002080003cbafee9230000000000006544c705a00000000047fd0000000000000000000110000008cffa7f
  | 14 => 0x4881130000006d7fcff00000000000000001715900000000467d1000000000000000000010000008757ee3f0000000000000003c304f0000005fffce50000000000000000000060000000271975000000000000000000451000123ff5b80100000000000000000000e000002fffe7f3000000000000000000145000bff7e00101
  | 15 => 0xc000000bbff9f100000000000000001419600000000a1f390000000000006581c305a000000000342f0000000000000000002d300000014876e3000000000000000000008000000951694700000000000000000000000000000000000000000000000000000040006a7afc00450000000000000000103920000003423fb9
  | 16 => 0x24a0003ffde7ffff0000000000000000000c4000004331ff730000000000000000001c800002834fc8dd00000000000000000010c00000164d580700000000000000000000400000c6c934cd000000000000000000411000000467d0d100000000000000000710900000b6fa035d000000000000000013295000000016dffd
  | 17 => 0x38e0000001d520b900000000000000e30808e000000004e32f00000000000d2ca1c2061000000000008d0000000000000000001d80000000119ff500000000000000000001400000123f7fff0000000000000000001d2000005ffcddff000000000000000000009000017fefb80300000000000000000011100000008663c3
  | 18 => 0x28a00000003cbcf30000000000000000000950000000119fff00000000000000000a1ca00000b6fffe6b00000000000000000001100000000467ef00000000000000000038f000000005b7f30000000000000000002ce0000006d7cf5f00000000000000000019500000021d5fb900000000000000000038f0000003423fd1
  | 19 => 0x386110000000005b7ff00000000000000000000500000290e484700000000000000000a08e000000013f67f0000000000000000000ce000007970aac300000000000000000030d0000000032bd30000000000000000001cc000000f3ff82300000000000000000000a0000079ffc0db00000000000000000018c000002ffff9ff
  | 20 => 0xd000006d7b6fb70000000000000000002cb00005fffedffb000000000000000006110000010eafdc3900000000000001c69631c00000000467ff000000000000000000052000017fffb3ff00000000000000614308700005ffb740090000000000000000005de00000000d08f70000000000000103c60d00000006d7ff25
  | 21 => 0x10000000b6f8585000000000000000000209000000005dfd100000000000000000000a00003cfff7e7f00000000000000000000800002dbe17dff000000000000000000017000000271ae9d000000000000000000089000017fffb7ff0000000144d030b1c40550000000004e33
  | 22 => 0x8df58b1030a500000000000b700000000000000000001800000000079ff00000000000000001f3df000000000247f0000000000000000000c9000008b27ffc30000000000000000001c7000000233edd300000000000000000000e000005ff8e82100000000000000000030d00000d376b8050000000000000000000000000000000000
  | 23 => 0x10b000000059322b00000000000000000904a000287debf801000000000000000000411000000237ffb900000000000000001911a000000004e35d00000000000000000038e0000bffffffff00000000000000000000c000001a102f7700000000000000000000b0000247ecc00700000000000000000000c003cfff7ef7ff
  | 24 => 0x9000008cf924030000000000000000001db000000011bfff00000000000000048a19900000005fffed00000000000000000000b000004331dbe7000000000000000000017000000005ffb700000000000000000010700000b26acac500000000000000000f0d1000177ffdffff00000000000000000000700000bbffa1d1
  | 25 => 0xf3430500000000290edd0000000000000000000cc000fff7effff7000000000000000000010000000023fe7f000000000000000000013000000233ffd100000000000000000c2100000005ffff390000000000003cd2470d000000050fbfb700000000000000000000c000004593e17f000000000000000000008000007547ed75
  | 26 => 0x14a0000123ff68dd00000000000000000504e000000f3ff85f0000000000007932840df00000000000d500000000000000000025500000008cfa1f0000000000000000000050005935613fff00000000000000000000b000237e54001700000000000001230a1140000000008ff900000000000000000000b000008ff9f9ff
  | 27 => 0x153c7155000000247ffb700000000000000028710b00000002dbddb00000000000000000000a000001e7e91ff00000000000000000608d00000001a177f0000000000000008470e300000000000db00000000000000030b1cc00000001a177d00000000000000000b24b0000d08f65ee100000000000000001525600000002ffe6f
  | 28 => 0x3d00000005997dff00000000000000f38704f00000002ffe7d00000000000000000001000003cb855617000000000000000000044000008663f4cd0000000000000003c905000000016df0bf0000000000000000000c40003ffde400630000000000000000111d2000005fffcfe500000000000000000028a00003423e5d39
  | 29 => 0x38818e000000daff9ff0000000000000000001460000271975fff00000000000000048f1520000005b7fffd0000000000000001c50c700000bbffa1fd00000000000000000034e00000023fe3ff000000000000000000249000008cffdffd000000000000000000000000000000000000000000000001640a119000000000467f
  | 30 => 0x15449055000000002ccbf00000000000000000008e0000011bff6d900000000000000000020a000005067a78100000000000000000030c00000bfff9cff0000000000000000002d2000046fdad5f7000000000000000000013000000177f3b3000000000000000000009000177ffb97d100000000000000000000b00002198edfff
  | 31 => 0xb0000000c6c91100000000000000000000b000006a7ff9ff00000000000000000000600001a16c69a300000000000000000000c0000006a7c841000000000000000000046000001dbc7af7000000000000000000000000000000000000000000000000000c08c000000000685d000000000000000000005000a0cd0602c1
  | 32 => 0x13000048ffbb8010000000000000000000c5000247fed1b9f00000000000000000014700000e2bcf07300000000000000000000504e3256edf66300000000000000001219800000000353ff0000000000008d74c9165000000001ffff000000000000000000004000016dee9ae700000000000000000d04d00000a1f2d041
  | 33 => 0x1050000685df230100000000000001934505b0000000287df70000000000000000000130000000002ccb00000000000000001009000000000032c10000000000000000000d300000001b5fbf00000000000000000010900000000c6c4d0000000000000004d2296000000005fffd00000000000000000f0db0000003fffdff
  | 34 => 0x6170db000000000bff70000000000000000000870000005069dcb00000000000000000000800001a9ee3fb900000000000000000710700000000994a1000000000000000011153000000036be7b000000000000000000016000001b5edad900000000000000000004500000021729990000000000000000000050000002198bff
  | 35 => 0x140000000043abf000000000000000000004000001a1749250000000000000000170d7000008dfb5abf0000000000000000001d1000000123f6970000000000000212450620000000000d090000000000000000060860000007979e7f00000000000000024714900000005067c90000000000000000050450000daff32803
  | 36 => 0x174d9000000247ffff00000000000000000028c000002dbfff9d00000000000000000018d000000004fd9f0000000000000000002ce0000000521f3d00000000000000000018e0000005ffb7fd000000000000000000014000000177ffd1000000000000000009054000000008ff8f000000000000000008188000f2e9760429
  | 37 => 0x17157000000002718100000000000000000024a000001dbbb6530000000000000002c908b00000007979e500000000000000038a10f00000000086630000000000000004c50550000000233ffd00000000000034a2450cf000000000866100000000000000000000e00000353dc7ff0000000000000000001c7000006d7feb75
  | 38 => 0xd20000002834e9300000000000000000008a0000016dffb7900000000000000000a08b000036bbeb12300000000000000000049300000008ff9f900000000000000000811400000046fff2b00000000000000000035d000000017feff0000000000000000001da0000005ffbfff000000000000000000007000000b629193
  | 39 => 0x3cf000000353ffb900000000000000000000d0000079fa47c3000000000000000000000000000000000000000000000000000000b0000000a43b7100000000000000000000e006b37c7e003d0000000000000000002510000ffff6000100000000000000000020800001a9ee280100000000000000000020a0000011fffe7f
  | 40 => 0x30c00000271946e100000000000000000000a0003cffff78fd00000000000000075b05d000000008cffb00000000000000000001100000d08f7fff00000000000000000024b0000001dbbb7700000000000000000001e00000001ffefd00000000000000040e21000000bff1b84300000000000000000000800008dffb680f
  | 41 => 0x1221d0000000009c650000000000000000000060000006fc8cad0000000000000004881d70000000bfff9d00000000000000000019600000011bf6d90000000000000000131d30000001e7e91f00000000000000000001800000017fefff0000000000000003cd14f000000013f72b0000000000000000071870000000a43b7d
  | 42 => 0x30b0cd00000036be3c50000000000000004490520000005b7c2c30000000000000000002ce000036bda000f000000000000000447053000000000271b00000000000000000001200000001a11ff000000000000000000005000023fffcbff00000000000000000024c00000048fdb3700000000000001628809d00000000233ff
  | 43 => 0x1cb000019607cabd0000000000000000001c8000000031b06700000000000000000038e0000001a6eb4100000000000000040e2900000006a7b8b900000000000001649029b000000004330700000000000000000a10e00002dbff9f3900000000000000000a18b000000353d80f0000000000000000000ca0001ffefdffff
  | 44 => 0x12000000198c4a5000000000000000000009000271aec0c0100000000000000000034d0000011ff1dff00000000000000000018700001931a5b8900000000000000000015700002ffdfff7f00000000000000000b20b00000000d377300000000001e71a50609e0000000000d4f0000000000000000000df0000000050fbf
  | 45 => 0x4000005b7f3f7d0000000000000000235e400000000247ff0000000000000000000c500023fffcffbf000000000000000004087000000d4ff957000000000000000012097000000006b351000000000000000016517000000017ff3700000000000000000608600002ffe7a00300000000000000000b08b0000009c6bf2b
  | 46 => 0x2cb00000000bff5f0000000000000000071490000247ef928300000000000000000f0d000000048fff2500000000000000024704a00000467fefff0000000000000000002cd00000043abfc300000000000000000c10e000008dffb68100000000000000000000e0000022c9ffb7000000000000000008049000005506e0b1
  | 47 => 0x7000008cf94c7f0000000000000007db1e00000000079fff0000000000000000001dc00000000011650000000000000001c3087000000009516f0000000000000000000090000048fddb810000000000000000151570000001fffef70000000000000000000130000000091fb700000000000000000000c000006d7fcfef
  | 48 => 0x24c0000017fffb3f00000000000000000000a000123f5f284300000000000000024714f000003cffff790000000000000000003d2000003fffdedf000000000000512388194000011ff3ffcf00000000000000a18408a00000141a7e47000000000000000000147000091ffb6d6f00000000000000000030c000001665ffd1
  | 49 => 0x2130000000bbf9f100000000000000000000c0000123f6c49f000000000000000000008000009fb83bb90000000000000000003cf0000004331d610000000000000000003d1000007fffe7ff0000000000000000000050000000daf92700000000000000000018a0000271ae4fff00000000000000000504d000000daf6d6d
  | 50 => 0xb00002ffff9ffb00000000000000038a1100000011ff3ffd00000000000000000049400000006b37d10000000000000000144940000000bff9ed000000000000000000005000010eafcd3f0000000000000000000150000008dfff7f00000000000000000000a0000003cba7810000000000000000002cf00000022c9fb7
  | 51 => 0xf0cf0000001164db70000000000000000003cf000002fffe72300000000000000000008e0000000521db9000000000000000000016000000008b27f000000000000000000004000138c037b0100000000000000000039000000001665d1000000000000000349058000000047fcfd000000000000000000005000bfffe7ffff
  | 52 => 0x808900000002834ff00000000000000000014700005069cdc6d00000000000000000008d000001e5c2ab10000000000000154c50d5000001b5ffdb500000000000000000021500000005dffd1000000000000000000291000002fffe72700000000000000000014f0000036be7ffd00000000000000044d05b00000000fff7f
  | 53 => 0x19000007fffffff000000000000000000148000237fee36030000000000000000000000000000000000000000000000000000252000000287ce3f0000000000000000002cb000001e7ff0bd0000000000000000001c70011bffbac00300000000000000000e28f0000359a87fd100000000000000000014700000662e6ec1
  | 54 => 0x1545c00000000bbfff00000000000000000001300000247ff92700000000000000058f1da00000000bff9d0000000000000000000060000f2e9760470000000000000000002ce00002ffdfdfff00000000000000000014c0000008ff8fff00000000000000000001500000001acd4300000000000000000014b00003b78eb7ff
  | 55 => 0xc5000009a6053df00000000000000000000d0000048fff6970000000000000000000d30002dbff9f38f0000000000000001840c600000000d37cd000000000000000000011000000b6fffdb00000000000000000001000000009c6bb900000000000000000a1ca00000001127d9000000000000000008149000000b6ffddb
  | 56 => 0x8000000025458d00000000000000000610d0000005ffce7f00000000000000000f3510000002dbe17d00000000000000000000700001a9ffb01900000000000000000004e0000006d7b6b700000000000000000000000000000000000000000000000000002d7000000006a7b90000000000000000080ca0000009fbff2b
  | 57 => 0xa091000000010cc7900000000000000000039300000004e35cf000000000000000000354000000010cc7700000000000000001b4e2000000007ffbd00000000000000000000d00000005ffcf900000000000000000000900000865e1e830000000000000002c904e00000005ffcf70000000000000000000000000000000000
  | 58 => 0xa0000a0d39500100000000000000000f0d00000008663b7d0000000000000000000080000119ffe7bf000000000000000011151000000079ffc300000000000040e2040900000000353d8100000000000000000000c0000000031b2500000000000000000004a000000daffedb0000000000000000000000000000000000
  | 59 => 0x8000000148724f00000000000000000004c0000036bff80300000000000000d30910d00000001127fd00000000000000000000504a881782b01700000000000000000020800000138c039b00000000000000000000e0000046ffdb6300000000000000000000a00000069bb95100000000000000000028b000000b264537
  | 60 => 0x8000000d0b634f0000000000000000000cf0000003cfff490000000000000007d505f000000003ffdf00000000000000000f0cf000000237fee30000000000000005103140000000271ae50000000000000000002d30000079ffefdf00000000000000000034e00000047fcffd00000000000000000010500000004e45c9
  | 61 => 0x15000000247ece500000000000000000b20b000000449ff3d0000000000000006d71db000000005997d00000000000000000000a0000000f2e17700000000000000000000900000d4efffff000000000000000000492000000001a17700000000000000000905000000bff7a00300000000000000000000e0000008cffbff
  | 62 => 0x12000000233feff0000000000000000000c400000b6ffddff00000000000000000000800000432f1b4100000000000000000018a000000271afe70000000000000000081ca0000000069bfd00000000000000000d050000000daf8da70000000000000000002090000002dbddaf0000000000000000001d60000002ccbe7f
  | 63 => 0xcc00000004e35fd00000000000000000914d00000005b7fef00000000000000000018700017fedb403900000000000000000000b0016dffcf9c770000000000000000000ce00000016dffbf
  | _ => 0
def entry (i : ℕ) : ℕ := (rowBlocks (i/8) >>> (136*(i%8))) % 2^136
def wheel : ℕ := 0x8390b8820ad16d02e5e427d0db809ad90bc181d416fc4fecf9cf077fe783924a8145

def key (r : ℕ) := r % 4503599627370496
def lastExp (r : ℕ) := (r >>> 52)%64
def exps : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, z => if z=0 then [] else z%64 :: exps n (z >>> 6)
def exponents (r : ℕ) := exps 64 (r >>> 58)

def rowOK (i : ℕ) : Bool :=
  let r := entry i
  (List.range (lastExp r+1)).all fun k =>
    k==0 || discarded (2^k*key r-1) || rejects (2^k*key r-1) wheel || (exponents r).contains k
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region0 : (List.range 32).all (fun j => rowOK (0*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region1 : (List.range 32).all (fun j => rowOK (1*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region2 : (List.range 32).all (fun j => rowOK (2*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region3 : (List.range 32).all (fun j => rowOK (3*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region4 : (List.range 32).all (fun j => rowOK (4*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region5 : (List.range 32).all (fun j => rowOK (5*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region6 : (List.range 32).all (fun j => rowOK (6*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region7 : (List.range 32).all (fun j => rowOK (7*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region8 : (List.range 32).all (fun j => rowOK (8*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region9 : (List.range 32).all (fun j => rowOK (9*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region10 : (List.range 32).all (fun j => rowOK (10*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region11 : (List.range 32).all (fun j => rowOK (11*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region12 : (List.range 32).all (fun j => rowOK (12*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region13 : (List.range 32).all (fun j => rowOK (13*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region14 : (List.range 32).all (fun j => rowOK (14*32+j))=true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem region15 : (List.range 32).all (fun j => rowOK (15*32+j))=true := by decide +kernel

theorem row_valid (i : ℕ) (hi : i<509) : rowOK i = true := by
  have cells : ∀ b : Fin 16, (List.range 32).all (fun j => rowOK (b.val*32+j))=true := by
    intro b
    fin_cases b
    · exact region0
    · exact region1
    · exact region2
    · exact region3
    · exact region4
    · exact region5
    · exact region6
    · exact region7
    · exact region8
    · exact region9
    · exact region10
    · exact region11
    · exact region12
    · exact region13
    · exact region14
    · exact region15

  have h := List.all_eq_true.mp (cells ⟨i/32,by omega⟩) (i%32) (List.mem_range.mpr (by omega))
  simpa [Nat.div_add_mod'] using h

def limited (m lo hi : ℕ) : List ℕ → List ℕ
  | [] => []
  | k::ks =>
    let p := (m <<< k)-1
    if p<hi+1 ∧ lo<p then p::limited m lo hi ks else limited m lo hi ks

theorem limited_mem {m lo hi k : ℕ} {ks : List ℕ} (h : k∈ks)
    (lo' : lo < (m <<< k)-1) (hi' : (m <<< k)-1≤hi) :
    (m <<< k)-1∈limited m lo hi ks := by
  induction ks with
  | nil => simp at h
  | cons t ts ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl|h
    · simp [limited,lo',show (m <<< k)-1<hi+1 by omega]
    · simp only [limited]; split
      · exact List.mem_cons_of_mem _ (ih h)
      · exact ih h

def candidates (m low high : ℕ) : List ℕ :=
  if high+1 < 2*m then [] else
  let r := entry (m%509)
  if key r=m ∧ high+1 < (m <<< (lastExp r+1)) then
    limited m low high (exponents r)
  else (window m low high).filter (fun p => !discarded p)

theorem mem_candidates {low high m p k : ℕ} (h : p+1=2^k*m) (hm : 0 < m)
    (hk : 1≤k) (lo : low<p) (hi : p≤high) (good : discarded p=false) (prime : p.Prime) :
    p∈candidates m low high := by
  let r := entry (m%509)
  have hk2 : 2≤2^k := (Nat.pow_le_pow_right (by decide : 0<2) hk : 2^1≤2^k)
  have bot : ¬high+1<2*m := by have := Nat.mul_le_mul_right m hk2; omega
  unfold candidates
  rw [if_neg bot]
  change p ∈ (if key r=m ∧ high+1 < (m <<< (lastExp r+1)) then
    limited m low high (exponents r) else (window m low high).filter (fun q => !discarded q))
  split
  next z =>
    change key r=m ∧ high+1 < m <<< (lastExp r+1) at z
    have lim : k≤lastExp r := by
      by_contra! large
      have he : 2^(lastExp r+1)*m ≤ 2^k*m :=
        Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
      rw [Nat.shiftLeft_eq,mul_comm m] at z
      omega
    have ok := row_valid (m%509) (Nat.mod_lt _ (by decide))
    unfold rowOK at ok
    have okk := List.all_eq_true.mp ok k (List.mem_range.mpr (Nat.lt_succ_of_le lim))
    change (k==0 || discarded (2^k*key r-1) || rejects (2^k*key r-1) wheel || (exponents r).contains k)=true at okk
    rw [z.1,←h] at okk
    have keep : k∈exponents r := by simpa [show k≠0 by omega,good,prime_not_rejected prime] using okk
    have eq : (m <<< k)-1=p := by rw [Nat.shiftLeft_eq,mul_comm,←h]; omega
    rw [←eq] at lo hi ⊢
    exact limited_mem keep lo hi
  next => exact List.mem_filter.mpr ⟨mem_window h hm hk lo hi,by simp [good]⟩

def limit (u v m : ℕ) := (2*m+4)*(loNum*v)/(loNum*v-loDen*u)
def lower (u v last : ℕ) := max last (hiDen*u/(hiNum*v-hiDen*u))

def visit (top : ℕ) (test : ℕ → List ℕ → Bool) : List ℕ → ℕ → List ℕ → Bool
  | [], d, keep => test d keep.reverse
  | c::cs,d,keep =>
      visit top test cs d (c::keep) &&
        (if d*c ≤ top then visit top test cs (d*c) keep else true)

theorem visit_covers {top : ℕ} {test : ℕ → List ℕ → Bool} {L rem : List ℕ} {d : ℕ}
    (h : (d,rem)∈splits L) (hL : ∀q∈L,q.Prime) (a : ℕ) (keep : List ℕ)
    (bound : a*d≤top) (ok : visit top test L a keep=true) :
    test (a*d) (keep.reverse ++ rem) = true := by
  induction L generalizing d rem a keep with
  | nil =>
    simp [splits] at h
    simpa [h.1,h.2,visit] using ok
  | cons c cs ih =>
    simp only [visit,Bool.and_eq_true] at ok
    have hcs : ∀q∈cs,q.Prime := fun q hq => hL q (by simp [hq])
    simp only [splits,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨e,l⟩,he,eq⟩|⟨⟨e,l⟩,he,eq⟩
    · cases eq
      simpa using ih he hcs a (c::keep) bound ok.1
    · cases eq
      have hprod := split_prod he
      have hn : cs.prod ≠ 0 := List.prod_ne_zero (fun h0 => (hcs 0 h0).ne_zero rfl)
      have ep : 0<e := Nat.pos_of_ne_zero (fun hz => hn (by rw [←hprod,hz,zero_mul]))
      have ec : a*c ≤ a*(c*e) := by
        rw [←Nat.mul_assoc]
        exact Nat.le_mul_of_pos_right _ ep
      have hb := ec.trans bound
      have yes := ok.2
      rw [if_pos hb] at yes
      simpa [Nat.mul_assoc] using ih he hcs (a*c) keep (by simpa [Nat.mul_assoc] using bound) yes

abbrev Stamp := ℕ × ℕ × ℕ × ℕ × List ℕ

def Closes (s : Stamp) : Prop :=
  let (last,u,v,t,B) := s
  ∀ (b : ℕ) (S : Finset ℕ),
    (∀p∈B,p.Prime) → Shape S t →
    (∀ p∈S, last < p ∧ p.Prime ∧ p ∉ ({67,83,257,331,661} : Finset ℕ) ∧
      ¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1) → 47≤last →
    (∏ p∈S,(p+1)) ∣ 2^b*(3^t*B.prod)*(∏ p∈S,p) →
    (loNum:ℚ)*v ≤ (loDen:ℚ)*u*(∏ p∈S,gain p) →
    (hiDen:ℚ)*u*(∏ p∈S,gain p) < (hiNum:ℚ)*v → False

def search (holes : List Stamp) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1,u,v,B,t,last =>
    if holes.contains (last,u,v,t,B) then true else
    if hiNum*v ≤ hiDen*u then true else
    if loNum*v ≤ loDen*u then false else
    let bot := lower u v last
    let top := limit u v (B.length+t)
    if top ≤ bot then true else
    visit (top/2+1) (fun d rest =>
      (costs t).all fun j =>
        (candidates (3^j*d) bot top).all fun p =>
          search holes f (u*(p+1)) (v*p) (p::rest) (t-j) p) B 1 []

theorem search_sound (holes : List Stamp) (proofs : ∀ s∈holes, Closes s) (f : ℕ) {u v b last t : ℕ} {B : List ℕ} {S : Finset ℕ}
    (h : search holes f u v B t last = true) (hB : ∀p∈B,p.Prime) (hs : Shape S t)
    (hP : ∀ p∈S, last < p ∧ p.Prime ∧ p ∉ ({67,83,257,331,661} : Finset ℕ) ∧
      ¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1)
    (lowerCut : 47≤last)
    (hd : (∏ p∈S,(p+1)) ∣ 2^b*(3^t*B.prod)*(∏ p∈S,p))
    (low : (loNum:ℚ)*v ≤ (loDen:ℚ)*u*(∏ p∈S,gain p))
    (high : (hiDen:ℚ)*u*(∏ p∈S,gain p) < (hiNum:ℚ)*v) : False := by
  classical
  induction f generalizing u v last t B S with
  | zero => simp [search] at h
  | succ f ih =>
    by_cases hole : (last,u,v,t,B) ∈ holes
    · exact proofs _ hole b S hB hs hP lowerCut hd low high
    have noHole : holes.contains (last,u,v,t,B) = false := by simp [hole]
    have allp : ∀ p∈S,0<p := fun p hh => (hP p hh).2.1.pos
    have hh := gain_one S allp
    have hhi : hiDen*u < hiNum*v := by
      have le := mul_le_mul_of_nonneg_left hh (show 0≤(hiDen:ℚ)*u by positivity)
      rw [mul_one] at le
      exact_mod_cast le.trans_lt high
    simp only [search,noHole,Bool.false_eq_true,if_false,if_neg (not_le.mpr hhi)] at h
    by_cases gap : loNum*v ≤ loDen*u
    · simp [gap] at h
    rw [if_neg gap] at h
    have strict := lt_of_not_ge gap
    have ne : S.Nonempty := by
      by_contra! h0
      rw [h0,prod_empty,mul_one] at low
      exact gap (by exact_mod_cast low)
    let p := S.min' ne
    have hp : p∈S := Finset.min'_mem S ne
    have least : ∀r∈S,p≤r := fun r hr => Finset.min'_le _ _ hr
    obtain ⟨larger,prime,off,free⟩ := hP p hp
    have pre : ∀z∈(List.replicate t 3 ++ B),Nat.Prime z := by
      intro z hz
      rcases List.mem_append.mp hz with h|h
      · have := List.eq_of_mem_replicate h
        rw [this]; decide
      · exact hB z h
    have budget : (∏ r∈S,(r+1)) ∣ 2^b*(List.replicate t 3 ++ B).prod*(∏ r∈S,r) := by simpa using hd
    have cap := upperIndex (n:=p) (by omega) pre (fun r hr => ⟨(hP r hr).2.1,least r hr⟩) budget low strict
    have cut : p≤limit u v (B.length+t) := by
      apply Nat.le_of_succ_le
      simpa [limit, Nat.add_comm t B.length] using cap
    have bot : lower u v last < p := max_lt larger (lowerIndex hp allp high)
    rw [if_neg (by omega : ¬limit u v (B.length+t) ≤ lower u v last)] at h
    obtain ⟨j,hj,d,rest,hit,hr,k,hk,eq,hs',hd'⟩ :=
      extract_min hB hp (by omega) least (fun q hq => (hP q hq).2.1) hs hd
    have hrest := split_prod hit
    have nzB : B.prod ≠ 0 := List.prod_ne_zero (fun h0 => (hB 0 h0).ne_zero rfl)
    have hdpos : 0<d := Nat.pos_of_ne_zero (fun e => nzB (by rw [←hrest,e,zero_mul]))

    have dcap : d ≤ (limit u v (B.length+t))/2+1 := by
      have h2 : 2 ≤ (2:ℕ)^k := calc
        _ = 2^1 := by decide
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hk
      have hj' : 1≤(3:ℕ)^j := Nat.one_le_pow _ _ (by decide)
      have bd : 2*d≤p+1 := by nlinarith only [eq,Nat.mul_le_mul h2 (Nat.le_mul_of_pos_left d hj')]
      omega
    have groups := visit_covers hit hB 1 [] (by simpa using dcap) h
    simp only [one_mul,List.reverse_nil,List.nil_append] at groups
    have good : discarded p = false := by
      obtain ⟨h5,h19,h257⟩ := free
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off
      simp only [Nat.dvd_iff_mod_eq_zero] at h5 h19 h257
      simp [discarded,prime_not_rejected prime,h5,h19,h257,List.mem_cons] <;> tauto
    have hwin := mem_candidates eq (Nat.mul_pos (by positivity) hdpos) hk bot cut good prime
    have stateChild := List.all_eq_true.mp (List.all_eq_true.mp groups j hj) p hwin
    have hpR : (0:ℚ)<p := by exact_mod_cast prime.pos
    have same : (p:ℚ)*(∏ x∈S,gain x)=((p:ℚ)+1)*(∏ x∈S.erase p,gain x) := by
      rw [← Finset.mul_prod_erase S gain hp]
      change _ * ((((p:ℚ)+1)/p)*_) = _
      field_simp
    apply ih stateChild (by simpa using And.intro prime hr) hs' _ (by omega) hd'
    · push_cast
      calc
        _ = ((loNum:ℚ)*v)*p := by ring
        _ ≤ ((loDen:ℚ)*u*(∏ r∈S,gain r))*p := mul_le_mul_of_nonneg_right low hpR.le
        _ = (loDen:ℚ)*u*((p:ℚ)*(∏ r∈S,gain r)) := by ring
        _ = _ := by rw [same]; ring
    · push_cast
      calc
        _ = (hiDen:ℚ)*u*((p:ℚ)*(∏ r∈S,gain r)) := by rw [same]; ring
        _ = ((hiDen:ℚ)*u*(∏ r∈S,gain r))*p := by ring
        _ < ((hiNum:ℚ)*v)*p := mul_lt_mul_of_pos_right high hpR
        _ = _ := by ring
    · intro r hR
      obtain ⟨diff,mem⟩ := Finset.mem_erase.mp hR
      exact ⟨lt_of_le_of_ne (least r mem) diff.symm, (hP r mem).2⟩

def run (holes : List Stamp) (fuel : ℕ) (s : Stamp) : Bool :=
  let (last,u,v,t,B) := s
  search holes fuel u v B t last

theorem certify {s : Stamp} (holes : List Stamp) (fuel : ℕ)
    (sub : ∀ x∈holes, Closes x) (ok : run holes fuel s = true) : Closes s := by
  rcases s with ⟨last,u,v,t,B⟩
  exact fun b S hB sh pr lb hd low high =>
    search_sound holes sub fuel (u:=u) (v:=v) (b:=b) (last:=last) (t:=t) (B:=B) (S:=S) ok hB sh pr lb hd low high
theorem ratio_bounds {h d f x z : ℚ} (hh : 0<h) (hx : 0≤x) (le : x≤z)
    (e : d*f=h*(z/(z+1))) : h*x ≤ d*(x+1)*f ∧ d*f<h := by
  have xp : 0<x+1 := by linarith
  have zp : 0<z+1 := by linarith
  have rat : x/(x+1) ≤ z/(z+1) := (div_le_div_iff₀ xp zp).mpr (by nlinarith only [le])
  constructor
  · calc
      _ = (h*(x/(x+1)))*(x+1) := by field_simp
      _ ≤ (h*(z/(z+1)))*(x+1) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rat hh.le) xp.le
      _ = _ := by rw [←e]; ring
  · rw [e]
    exact mul_lt_of_lt_one_right hh ((div_lt_one zp).mpr (by linarith))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem root_math
    (a : ℕ) (R : Finset ℕ) (ha : 262 ≤ a)
    (pr : ∀ p∈R, 47<p ∧ p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ))
    (balance : (2^a+1)*2^27*(47+1)*(∏ p∈R,(p+1)) = 2^(a+1)*(3^5*257*37*31*47)*(∏ p∈R,p))
    (free : ∀ p∈R,¬5∣p+1 ∧ ¬19∣p+1 ∧ ¬257∣p+1)
    (total : (∑ p∈R,(p+1).factorization 3)+(47+1 : ℕ).factorization 3=5) :
    (R.filter (fun r => 9∣r+1)).card=1 →
    R.filter (·≤73)=({61,71,73}:Finset ℕ) →
    ¬Closes (73,62*72*74,61*71*73,2,[47,61,71,73]) := by
  classical
  intro one triple
  let T := R.filter (73<·)
  have orig {p : ℕ} (h : p∈T) : p∈R := (Finset.mem_filter.mp h).1
  have big {p : ℕ} (h : p∈T) : 73<p := (Finset.mem_filter.mp h).2
  have splitR : R = insert 61 (insert 71 (insert 73 T)) := by
    ext p
    by_cases le : p≤73
    · have h : p∈R.filter (·≤73) ↔ p∈({61,71,73}:Finset ℕ) := by rw [triple]
      simpa [T,Finset.mem_filter,le,Nat.not_lt.mpr le] using h
    · have pbig : 73<p := by omega
      have h61 : p≠61 := by omega
      have h71 : p≠71 := by omega
      have h73 : p≠73 := by omega
      simp [T,h61,h71,h73,pbig]
  have n61 : 61∉insert 71 (insert 73 T) := by
    simp only [Finset.mem_insert,not_or]
    exact ⟨by decide,by decide,fun h => by have := big h; omega⟩
  have n71 : 71∉insert 73 T := by
    simp only [Finset.mem_insert,not_or]
    exact ⟨by decide,fun h => by have := big h; omega⟩
  have n73 : 73∉T := fun h => by have := big h; omega
  have in71 : 71∈R := by rw [splitR]; simp
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp one
  have h71 : 71∈R.filter (fun r => 9∣r+1) := Finset.mem_filter.mpr ⟨in71,by decide⟩
  rw [hv,Finset.mem_singleton] at h71
  have sh : Shape T 2 := by
    constructor
    · change (∑ p∈T,nonOdd3 p)=2
      change (∑ p∈R,nonOdd3 p)+(47+1 : ℕ).factorization 3=5 at total
      rw [splitR,Finset.sum_insert n61,Finset.sum_insert n71,Finset.sum_insert n73] at total
      rw [show nonOdd3 61=0 by decide +kernel,show nonOdd3 71=2 by decide +kernel,
        show nonOdd3 73=0 by decide +kernel,show (47+1 : ℕ).factorization 3=1 by decide +kernel] at total
      omega
    · intro p hp
      by_contra! contra
      have dvd : 9∣p+1 := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr contra
      have mem : p∈R.filter (fun r => 9∣r+1) := Finset.mem_filter.mpr ⟨orig hp,dvd⟩
      rw [hv,Finset.mem_singleton] at mem
      have := big hp
      omega
  have bs := balance
  rw [splitR,Finset.prod_insert n61,Finset.prod_insert n71,Finset.prod_insert n73,
    Finset.prod_insert n61,Finset.prod_insert n71,Finset.prod_insert n73] at bs
  have div0 : (∏ p∈T,(p+1)) ∣ 257*(2^(a+1)*(3^2*([47,61,71,73] : List ℕ).prod)*(∏ p∈T,p)) := by
    use (2^a+1)*2^36
    simp only [List.prod_cons,List.prod_nil,mul_one]
    nlinarith only [bs]
  have co : (∏ p∈T,(p+1)).Coprime 257 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    exact ((show Nat.Prime 257 by decide).coprime_iff_not_dvd.mpr (free p (orig hp)).2.2).symm
  have exactD := co.dvd_of_dvd_mul_left div0
  have rp : 0 < ∏ p∈R,p := Finset.prod_pos (fun p h => (pr p h).2.1.pos)
  have rr : (0:ℚ) < ((∏ p∈R,p:ℕ):ℚ) := by exact_mod_cast rp
  let z : ℚ := ((2^a:ℕ):ℚ)
  have zpos : 0<z := by dsimp [z]; positivity
  have e : (z+1)*(hiDen:ℚ)*((∏ p∈R,(p+1):ℕ):ℚ)=z*(hiNum:ℚ)*((∏ p∈R,p:ℕ):ℚ) := by
    rw [pow_succ (2:ℕ) a,mul_comm (2^a) 2] at balance
    dsimp [z,hiNum,hiDen]
    exact_mod_cast (by nlinarith only [balance] :
      (2^a+1)*(2^27*48)*(∏ p∈R,(p+1)) = 2^a*(2*3^5*257*37*31*47)*(∏ p∈R,p))
  have e' : (hiDen:ℚ)*(∏ p∈R,gain p) = (hiNum:ℚ)*(z/(z+1)) := by
    have gainEq : (∏ p∈R,gain p) = ((∏ p∈R,(p+1):ℕ):ℚ)/((∏ p∈R,p:ℕ):ℚ) := by
      unfold gain
      rw [Finset.prod_div_distrib]
      push_cast
      rfl
    rw [gainEq]
    field_simp
    nlinarith only [e]
  have enough : (2:ℚ)^262 ≤ z := by
    dsimp [z]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) ha
  have limits := ratio_bounds (show (0:ℚ)<hiNum by norm_num [hiNum]) (show (0:ℚ)≤2^262 by positivity) enough e'
  have cn : (loNum:ℚ) = (hiNum:ℚ)*(2:ℚ)^262 := by unfold loNum hiNum; push_cast; rfl
  have cd : (loDen:ℚ) = (hiDen:ℚ)*((2:ℚ)^262+1) := by unfold loDen hiDen; push_cast; rfl
  have low : (loNum:ℚ)*1 ≤ (loDen:ℚ)*1*(∏ p∈R,gain p) := by rw [cn,cd,mul_one,mul_one]; exact limits.1
  have high : (hiDen:ℚ)*1*(∏ p∈R,gain p) < (hiNum:ℚ)*1 := by simpa only [mul_one] using limits.2
  have gains : (∏ p∈R,gain p) = (62*72*74:ℚ)/(61*71*73)*(∏ p∈T,gain p) := by
    rw [splitR,Finset.prod_insert n61,Finset.prod_insert n71,Finset.prod_insert n73]
    norm_num [gain]
    ring
  rw [gains] at low high
  have initPrime : ∀ p ∈ ([47,61,71,73] : List ℕ), p.Prime := by decide +kernel
  intro closed
  refine closed (a+1) T initPrime sh ?_ (by decide) exactD ?_ ?_
  · intro p hp
    obtain ⟨_,prime,_,off⟩ := pr p (orig hp)
    refine ⟨big hp,prime,?_,free p (orig hp)⟩
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at off ⊢
    tauto
  · norm_num at low ⊢
    nlinarith only [low]
  · norm_num at high ⊢
    nlinarith only [high]

def Covered (xs : List Stamp) := ∀ s ∈ xs, Closes s

theorem baseCover : Covered [] := by simp [Covered]

theorem extendCover {s : Stamp} {xs : List Stamp} (v : Closes s) (h : Covered xs) : Covered (s::xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hmem
  · exact v
  · exact h y hmem

/- Arithmetic is checked in small groups. Each boundary assumption is subsequently discharged by its own checked piece. -/
def n0 : Stamp := (0x79fff,0x6a5f64dff39f659800000000000000000,0x65c72e85f2ce5151dea2a6cb18a1bbf6d,1,[0x79fff,0x467ef,0x3ffdf,0x1ffff,9343,71])
def n1 : Stamp := (0x43abf,0xd6441696029db000000000000000,0xcd02f227137babdad0fea049fa23,1,[0x43abf,0x3ffdf,0x1ffff,0x467f,9343])
def n2 : Stamp := (0x467ef,0xdf35492e0ffebc00000000000000,0xd5914712f1d4fcb6f01d8e452093,1,[0x467ef,0x3ffdf,0x1ffff,9343,61,71])
def n3 : Stamp := (0x353ff,0x2a27e460d800000000000000,0x2855cdc0eeafd43d09fe09fd,0,[0x353ff,0x1ffff,0x467f,9343,8191,61])
def n4 : Stamp := (0x467ef,0x37cf10c40a20000000000000,0x35660a4e917d6f7893aa25cd,1,[0x467ef,0x1ffff,9343,8191,61,71])
def n5 : Stamp := (0x3ffdf,0x32a8f423b440000000000000,0x3078d9aafbf50ae40219cd9d,1,[0x3ffdf,0x1ffff,0x467f,9343,61,71])
def n6 : Stamp := (0x2ffe7,0x25feb71ac730000000000000,0x245aa038965df9f6cbb65db5,0,[0x2ffe7,0x1ffff,0x467f,9343,61,71])
def n7 : Stamp := (0x3ffdf,0x19547a11da2000000000,0x183c78f3ba7462ac3263,1,[0x3ffdf,0x467f,9343,61,71])
def n8 : Stamp := (0x1ffff,0xcaaa25e000000000000,0xc1e9a6738d0d773f203,1,[0x1ffff,0x467f,9343,8191,61,71])
def n9 : Stamp := (0xbffff,0x5059887840fb2200000000000000000000000000000,0x4ce0ec12a7482287c2c26b169426d656b0752518377,0,[0xbffff,0xbbfff,0x7ffff,0x79fff,0x353ff,0x1ffff,0x3ffd,9343])
def n10 : Stamp := (0xbbfff,0x6b220b4b014ed8000000000000000000000000,0x6681434e4f515f5120f4a6dd28c636841a7c89,1,[0xbbfff,0x7ffff,0x79fff,0x353ff,0x1ffff,0x3ffd,9343])
def n11 : Stamp := (0x3fffdf,0xa0b2c096f97e0304de0000000000000000000000000,0x99c17fde46f7b734238b4a27070d959be726c84da57,0,[0x3fffdf,0x7ffff,0x79fff,0x467ff,0x353ff,0x3ffd,9343])
def n12 : Stamp := (0x5ffb7,0xe58b6eb2b5e37f00000000000000,0xdba10d98c5c14d358bb1f048e311,0,[0x5ffb7,0x353ff,0x1ffff,9343,47,61])
def n13 : Stamp := (0x79fff,0x123c4348ae8540000000000000000,0x11729cbd3d39d6a79b9722fac3c89,1,[0x79fff,0x353ff,0x1ffff,0x3ffd,9343,47])
def n14 : Stamp := (0x7ffff,0x1321d97a6b9000000000000000000,0x124e483b7c7f99c5970f9dcf8dc89,1,[0x7ffff,0x353ff,0x1ffff,0x3ffd,9343,47,61])
def n15 : Stamp := (0x7ffff,0x2bd55d3a208000000000000000000,0x29f0ac976dde9e02e59525cec3089,2,[0x7ffff,0x79fff,0x1ffff,0x3ffd,9343,47,71])
def n16 : Stamp := (0x7ffff,0x185059b63e0700000000000000000,0x17437d48f48add0bef278e1015fc9,2,[0x7ffff,0x43abf,0x1ffff,0x3ffd,9343,47])
def n17 : Stamp := (0x1ffe7ff,0x282ac90822d8e4b3dbe88031d340000000000000000000000000000000000,0x266e8d99ee2bb813d8db32c45ead202cd5ea1db447473bdff7515e595f0fb,0,[0x1ffe7ff,0x79ffff,0x3fffdf,0x11bfff,0xffffd,0xbffff,0x233ff,9343])
def n18 : Stamp := (0x79ffff,0x14165590142d647aa3b3ec880000000000000000000000000000000,0x13382d78b4d512613385343a64ad65698299e2d2126de41fe419705,0,[0x79ffff,0x3fffdf,0x11bfff,0xffffd,0xbffff,0x233ff,0x3ffd,9343])
def n19 : Stamp := (0x1ffe7ff,0x148e6865cb8e7dd58f8ca052f038d5d8c4000000000000000000000000000,0x13ab104ec3cff0d048c9d2ab5203197a83db1140d647acd6f7f526cba2407,0,[0x1ffe7ff,0x3fffdf,0x36be7b,0x11bfff,0xffffd,0x233ff,61])
def n20 : Stamp := (0x1fffef7,0x148f548453edf0075702966d7aafd239506c0000000000000000000000000,0x13abf239ea8f4823d1f7ee8706c5024767051ff2f5cd1d0721e3fdb61633f,0,[0x1fffef7,0x36be7b,0x11bfff,0xffffd,0x233ff,0x3ffd,61])
def n21 : Stamp := (0x3fffdf,0xa47af8f207cc4c400f65bb5c4a1a28000000000000000000000000,0x9d5fe343759aab7d1d81b5fdd8d9f4f807735f72e54fdfe8e683f9,0,[0x3fffdf,0x36be7b,0x11bfff,0xffffd,0x233ff,0x3ffd,61])
def n22 : Stamp := (0xffffd,0xad554de89cffb0d1bcc0000000000000000000,0xa5d85e7fa216da0e0f422fcc38e4453bcb7fbb,0,[0xffffd,0xdaf9f,0x233ff,0x1ffff,0x3ffd,61,71])
def n23 : Stamp := (0x3fffdf,0x14ed36e37141b53ca0e6000000000000000000000000,0x1405c69529b751660db7136a48e5a90b1157fd808bb3,0,[0x3fffdf,0xbffff,0x8cffb,0x7ffff,0x3ffd,9343,61,71])
def n24 : Stamp := (0x36be7b,0x146a51b74dc0e1957ab413da00000000000000000000,0x138889330ceab9c4fea5a2eaf21edc404f8ba9b07ebf,0,[0x36be7b,0x8cffb,0x7ffff,0x1ffff,0x3ffd,61,71])
def n25 : Stamp := (0x3fffdf,0x1be6f05d0ddc5ec5e2fde52f00000000000000000000,0x1ab25b544d9628916bfc0a1f9d2f9c43f9e2e27da319,1,[0x3fffdf,0xffffd,0x8cffb,0x3ffd,9343,61,71])
def n26 : Stamp := (0x3fffdff,0x40ff8adc4aa10ff5dd8e9af157200000000000000000000000000000,0x3e30b02ce473fc469ca42a21670718ea75aae6ad1acd95f0305cb091,1,[0x3fffdff,0x1e7ffff,0x11bfff,0x119ff5,0x7ffff,0x3ffd,9343])
def n27 : Stamp := (0x123f7fff,0x2ad45cee81a1a9e195df64521e28cf5b6aa59800000000000000000000000000000000,0x28faaf70342ec97fb105b4e331d9339ea7546f4330ead552ece31a956153bed6d9e611,1,[0x123f7fff,0x8cffa7f,0x3fffdff,0x1ffe7ff,0x11bfff,0x7ffff,61])
def n28 : Stamp := (0x8dfff7f,0x25d1e2fd37c1040845660ef8057d21008700000000000000000000000000000,0x242f9d2e87acd1420cefc8d0f5b4d22f920335ab63d664876604b484a696eef,1,[0x8dfff7f,0x3fffdff,0x1ffe7ff,0x119ff5,0x7ffff,9343,61])
def n29 : Stamp := (0x8cffa7f,0x258d9eff8a2f539a799997c6e4461665cd00000000000000000000000000000,0x23ee4c2e511de19a22cfb03aa1e5102b33b90a4c0d06e9766315bc325ee99ef,1,[0x8cffa7f,0x3fffdff,0x1ffe7ff,0x11bfff,0x7ffff,9343,61])
def n30 : Stamp := (0x34dfdef,0x38548aa9949bc7b59a4130caeece9900000000000000000000000000,0x35e58d3b8835528b79033bb88d7095b54e80dbc91df022abb476b1a1,0,[0x34dfdef,0x1ffe7ff,0x11bfff,0x7ffff,0x1ffff,9343,61])
def n31 : Stamp := (0x8cffa7f,0x9636c7198c4a148ef0add7727cd19800000000000000000000000000,0x8fb978b9ef32ac7dae28b76a6d775203d5ba9502ed425d360b894411,1,[0x8cffa7f,0x1ffe7ff,0x11bfff,0x7ffff,0x1ffff,9343,61])
def n32 : Stamp := (0x8cffa7f,0x23cafb8b8fb51baf3be664a99192cd590764000000000000000000000000000,0x223f209b4db096067682ca1bc589eac61814aca65c4241c87b489a8ac1e6d0f,1,[0x8cffa7f,0x3fffdff,0x1e7e91f,0x11bfff,0x7ffff,9343])
def n33 : Stamp := (0x1e7e91f,0x103f27d805ff6719fb0f0b980ac00000000000000000000000,0xf8b7942c7b426bf1f91eea66b71f98073f4694f0931e33c8f,1,[0x1e7e91f,0x11bfff,0x119ff5,0x7ffff,0x1ffff,9343])
def n34 : Stamp := (0x1ffe7ff,0x110bb44b90c8d0e4b378b40870000000000000000000000000,0x104f2f7d05da1341b22c2d0e79cf6e935991a79a0db2fad96f,1,[0x1ffe7ff,0x11bfff,0x119ff5,0x7ffff,0x1ffff,9343,61])
def n35 : Stamp := (0x34dfdef,0x1c2b975fe2cc85710e6d4584b9a00000000000000000000000,0x1af40a1bb76c50353528365967044bc1b67adc82227ff0665f,0,[0x34dfdef,0x11bfff,0x7ffff,0x1ffff,0x3ffd,9343,61])
def n36 : Stamp := (0x1a9ffe7,0xe2f666f20390db183dae3a408700000000000000000000000,0xd92849c28a10cdd6e35a584c03226c7e312075d721bed13d7,0,[0x1a9ffe7,0x119ff5,0x7ffff,0x1ffff,0x3ffd,9343,61])
def n37 : Stamp := (0x1e7ffff,0x103fead70813c8075b67547000000000000000000000000000,0xf8c33d536148f6974019ee6299c94934ed985ebc00ac0716f,1,[0x1e7ffff,0x11bfff,0x119ff5,0x7ffff,0x1ffff,0x3ffd,9343])
def n38 : Stamp := (0x11bfff,0x8864070cdae0c9af0ffa60000000000000000000000,0x827f9a24a855906480dfa52ffc8de33fba7b9a78e91,1,[0x11bfff,0x119ff5,0x7ffff,0x1ffff,0x3ffd,9343,61])
def n39 : Stamp := (0x3fffdf,0x1ebc572db5f04e7a4a9f49eb00000000000000000000,0x1d686bc3d2e22ae35d1a4a5e7a226cf89a43ce9f20b1,1,[0x3fffdf,0x119ff5,0x7ffff,0x3ffd,9343,61,71])
def n40 : Stamp := (0x36be7f,0x1a4a734f4939f41dc107650400000000000000000000,0x1927b040d402e76975f822609cd4ed5f5ed5aea86811,0,[0x36be7f,0x119ff5,0x7ffff,0x1ffff,0x3ffd,61,71])
def n41 : Stamp := (0x11bfff,0x7bd117ff94c490090000000000000000000000,0x7677c1e5aa56a865bf39bb9a08a6d753e8dead,1,[0x11bfff,0x8cffb,0x7ffff,0x1ffff,0x3ffd,9343,61])
def n42 : Stamp := (0x119ff5,0x7af19a2fa4d90c55b0a8000000000000000000,0x75a1ebb6c912eb3b35b3b12a8fe3a613cab16f,1,[0x119ff5,0x7ffff,0x1ffff,0x3ffd,9343,61,71])
def n43 : Stamp := (0xffffd,0x6f9bf94234129520d688000000000000000000,0x6ac9a4612f1abe8f7a3223804f0c99d266dc07,1,[0xffffd,0x8cffb,0x1ffff,0x3ffd,9343,61,71])
def n44 : Stamp := (0x8cffb,0x6f9c0735b4f94bc000000000000000000,0x6ac9b86701ae0ee01cfc28ef96b986153,1,[0x8cffb,0x7ffff,0x1ffff,0x3ffd,9343,61,71])
def n45 : Stamp := (0xbffff,0x97fadc6b1cc0000000000000000000000,0x916a1b5c3e3f6c091fe6844890ed90377,0,[0xbffff,0x7ffff,0x233ff,0x1ffff,0x3ffd,9343,61,71])
def n46 : Stamp := (0x3fffdf,0x5ba36f0b17edf7c0ba8888000000000000000000000000000,0x57adf3ce637408f3da099a99df3845d482a93b7273c71eb29,0,[0x3fffdf,0x36be7f,0x11bfff,0x7ffff,0x79fff,0x233ff,0x3ffd])
def n47 : Stamp := (0x1fffef7,0x14155a290998595e02fde166f8932789800000000000000000000000000000,0x13373ce4ef8f51b3c90b1b8b9163b6cba093396ba0e7d689825e6b8a1f0397,0,[0x1fffef7,0x1ffe7ff,0x2ffff9,0x11bfff,0x79fff,0x233ff,9343])
def n48 : Stamp := (0x1fffef7,0xa0b259a48078d099df2580f9d04f000000000000000000000000000,0x99c11c81b31d33d644fe036732f5cd7c21521946df9dd321c772469,0,[0x1fffef7,0x2ffff9,0x11bfff,0x79fff,0x233ff,0x3ffd,9343])
def n49 : Stamp := (0x2ffff9,0x14165f9b43fb067826f0000000000000000000000000,0x1338376bc6856a5d3fc411d223f9d6519f3bb539b841,0,[0x2ffff9,0x11bfff,0x79fff,0x233ff,0x1ffff,0x3ffd,9343])
def n50 : Stamp := (0x1ffe7ff,0x23528425b1e007b1e87b4505d6b95000000000000000000000000000,0x21cbdd936edc0933da5ea7605bf7da0f8c3a7afd1897e1f2f04fa953,0,[0x1ffe7ff,0xffffdf,0x36be7b,0x79fff,0x233ff,0x1ffff,71])
def n51 : Stamp := (0xffffdf,0x11aa160be17e95c7f99d55e2f2000000000000000000000000,0x10e6b9a2de6d432849b45c495b9a5cf1eea2e618a6e6d01ead,0,[0xffffdf,0x36be7b,0x79fff,0x233ff,0x1ffff,0x3ffd,71])
def n52 : Stamp := (0x36be7b,0x11aa18412486ba58d0e8700000000000000000000000,0x10e6bbd09ca3275951c6dfd3fe74b0bef96b843f82f3,0,[0x36be7b,0x7ffff,0x79fff,0x233ff,0x1ffff,0x3ffd,71])
def n53 : Stamp := (0x3fffdf,0x14a6a209b61191f8f3f3800000000000000000000000,0x13c23e2f1396792653fd683a15aeac38ae40f1b622f7,0,[0x3fffdf,0xdaf9f,0x7ffff,0x79fff,0x233ff,0x3ffd,71])
def n54 : Stamp := (0x3fffdf,0x1824754232b125d5803e680000000000000000000000,0x171974554d61f2af40ef4779ce4667af0fd57bf23705,1,[0x3fffdf,0xffffd,0x79fff,0x233ff,0x3ffd,9343,71])
def n55 : Stamp := (0xffffd,0x60920551cd6d7e0cc000000000000000000000,0x5c6600f9ce0898f9729dbd008e8de83d6b159b,1,[0xffffd,0x79fff,0x233ff,0x1ffff,0x3ffd,9343,71])
def n56 : Stamp := (0xbffff,0x486d8d0b0bb380000000000000000000000000,0x454c87f353f475986273490c2cccadab925c89,0,[0xbffff,0x7ffff,0x79fff,0x233ff,0x1ffff,0x3ffd,9343,71])
def n57 : Stamp := (0x8cffb,0x6a60b6df307d9c3300000000000000000,0x65c84321fef145d6027f13b4b90178153,1,[0x8cffb,0x79fff,0x1ffff,0x3ffd,9343,71])
def n58 : Stamp := (0x233feff,0xb9b0d8159144ec559316941440000000000000000000000000,0xb1ab2dc07600af7dc016268b68c7a33d4e5cee7b06bdbfd631,0,[0x233feff,0xffffdf,0x11bfff,0x5ffb7,0x1ffff,9343,61])
def n59 : Stamp := (0x8cffbff,0x29d8873af1dd0d98b15f3a9c000000000000000000000,0x2809baf301ad9555f6e6b31a60ade354e62de193f2acd,0,[0x8cffbff,0xffffd,0x5ffb7,0x1ffff,9343,61,71])
def n60 : Stamp := (0x11bfff,0x544932a59ec988a20000000000000000000000,0x50a507febc5058a6d49b598d711b35c7464311,0,[0x11bfff,0x7ffff,0x5ffb7,0x233ff,0x1ffff,9343,61])
def n61 : Stamp := (0x119ff5,0x5c30e1254ff5fd9ed57aca1800000000000000,0x58354a6a39378cc6b76351c4a57ef0416a98a7,0,[0x119ff5,0x5ffb7,0x1ffff,9343,61,71])
def n62 : Stamp := (0x7ffff,0x4bf9de5463dd538000000000000000000,0x48b19f221b46bd9df93394d8f024bfcef,0,[0x7ffff,0x5ffb7,0x233ff,0x1ffff,9343,61,71])
def n63 : Stamp := (0x8cffb,0xdf380e6b69f29780000000000000,0xd5938b8074cc2c59bf8389cf9ead,1,[0x8cffb,0x1ffff,0x3ffd,9343,61,71])
def n64 : Stamp := (0x79fff,0xc12422c81f340000000000000000,0xb8cc3bb36a6479cc16cce6465c89,1,[0x79fff,0x233ff,0x1ffff,0x3ffd,9343,71])
def n65 : Stamp := (0x5b7ff,0x90db1a1617670000000000000000,0x8a9926b7780f0934ae6657ab8489,0,[0x5b7ff,0x233ff,0x1ffff,0x3ffd,9343,71])
def n66 : Stamp := (0x5ffb7,0x97f3bca8c7baa700000000000000,0x91635070a09b8f4f6451163c0311,0,[0x5ffb7,0x233ff,0x1ffff,9343,61,71])
def n67 : Stamp := (0x7ffff,0xcaa3d08ed1000000000000000000,0xc1e2df4de59b0dd9165ac792fc89,1,[0x7ffff,0x233ff,0x1ffff,0x3ffd,9343,61,71])
def n68 : Stamp := (0xdaf9f,0xdc472e8b2d56566000000000000000000,0xd2c333ff64aa63b583f19c6658492c6d7,1,[0xdaf9f,0x7ffff,0x2ccbf,0x1ffff,0x3ffd,71])
def n69 : Stamp := (0xbffff,0xc12422c81f34000000000000000000000,0xb8cc3f502edbb12cda6b4b11ada46c237,1,[0xbffff,0x7ffff,0x2ccbf,0x1ffff,0x3ffd,9343,71])
def n70 : Stamp := (0x3fffdf,0xd643ab73f752aeb12800000000000000000000,0xcd020003d3d7a7aa7cc848777f6ffcd7cd82e9,1,[0x3fffdf,0x7ffff,0x353ff,0x2ccbf,0x3ffd,9343])
def n71 : Stamp := (0xffffd,0x608d7e798d97dcead767000000000000000000,0x5c61b1d8bc9c3f132ed21a556a712d4ba9daf3,1,[0xffffd,0x5ffb7,0x2ccbf,0x1ffff,9343,71])
def n72 : Stamp := (0x1ffe7ff,0x95f2788ce4fc9c75dfe4bbf65e00000000000000000000000000000,0x8f781dd902102049e5d4dacdaa9d22f0b6059056732cfccc8e088c5,1,[0x1ffe7ff,0xffffdf,0x11bfff,0xbffff,0x5997d,0x1ffff,9343])
def n73 : Stamp := (0xffffdf,0x4afcc01f73f7bdd7d61066c00000000000000000000000000,0x47bf6c09712f63162fa634491bd6040e76b25fc30feb1ef3b,1,[0xffffdf,0x11bfff,0xbffff,0x5997d,0x1ffff,0x3ffd,9343])
def n74 : Stamp := (0x123f7fff,0x35f5979c431d1396264f3a7ac2a7f126c800000000000000000000000000000,0x33a0d2c4bff3a46eca61a326ae3b813fa156c4caf94395516c9c723900b5711,1,[0x123f7fff,0x3fffdff,0x2ccbe7f,0xffffd,0xbffff,0x3ffd,71])
def n75 : Stamp := (0x3fffdff,0x2f4fd7c382d36ea2b9550f0656aaa700000000000000000000000000,0x2d44979a9439a4baeace43c06a33c6eb62218cc232596268e53d28ef,1,[0x3fffdff,0x2ccbe7f,0xffffd,0xbffff,0x3ffd,9343,71])
def n76 : Stamp := (0x1ffe7ff,0x8729e3a6aa5ab11752d564ec8000000000000000000000000,0x81530895c619905cea28ccc56553610e0d66424675ffdb391,1,[0x1ffe7ff,0xffffd,0xbffff,0x5997d,0x1ffff,9343,71])
def n77 : Stamp := (0x287ce3f,0xab0be67bbe95e99882d8095f9400000000000000000000000,0xa3a831df9a3a9aa3017d9761b188eeed089b3555973bb8951,1,[0x287ce3f,0xffffd,0xbffff,0x5997d,0x1ffff,0x3ffd])
def n78 : Stamp := (0xffffd,0x43981cf4b0a5a04f2d20d0000000000000000000000,0x40ac8c81cf68c1ff416c7718fe1125d3d534097e46f,1,[0xffffd,0xbffff,0x5997d,0x1ffff,0x3ffd,9343,71])
def n79 : Stamp := (0x11bfff,0x4afcc97f0d279f7cca0000000000000000000000000,0x47bf75491f4dd01f377a3a6fdd5e6f97a314ebc8c25,1,[0x11bfff,0xbffff,0x7ffff,0x5997d,0x1ffff,0x3ffd,9343])
def n80 : Stamp := (0x3fffdf,0x156174cae8045e4a3d8ac0afca00000000000000000000000,0x1474fe9c5a49290964c40b36389c0f96abea2b10e8378155b,1,[0x3fffdf,0x11bfff,0xdaf9f,0x7ffff,0x5997d,0x3ffd])
def n81 : Stamp := (0x11bfff,0x5585fdee9f08c8ad5a81b0000000000000000000000,0x51d424a2cc08955a001294e2773503d205a0f72aa05,1,[0x11bfff,0xdaf9f,0x7ffff,0x5997d,0x1ffff,0x3ffd])
def n82 : Stamp := (0x2ccbe7f,0x347c6e75529848df7464e60738e7bbff4be5cb9b530000000000000000000000000,0x3237f4dfc4691a9d8822f8b4f5de80e176d6e46196bf6b8aa563ea8ba52387b5f45,1,[0x2ccbe7f,0x1fffef7,0x5fffed,0x11bfff,0x3ffd,9343])
def n83 : Stamp := (0x1ffe7ff,0x12be422ec8054f4aad396c168538821fe31a0000000000000000000000000,0x11eef760d4c50d220787596a2d670c378250229c103c88782f974f1758c23,1,[0x1ffe7ff,0x5fffed,0x3fffdf,0x11bfff,0x5997d,9343])
def n84 : Stamp := (0xdaf9f,0x4d176de91f94899fde34000000000000000000,0x49c2d9760fe31ef55bf34e172422ab56b495fb,1,[0xdaf9f,0x7ffff,0x5997d,0x1ffff,0x3ffd,71])
def n85 : Stamp := (0xffffd,0x5a20269b96322b143c2bc00000000000000000,0x563b6d32084fd8b053f4a5cb0b3d1e0a341b91,2,[0xffffd,0x5997d,0x1ffff,0x3ffd,9343,71])
def n86 : Stamp := (0x7ffff,0x5a2031df9c6e1ea200000000000000000,0x563b7d5d2fd151a793441167ce8094c25,2,[0x7ffff,0x5997d,0x1ffff,0x3ffd,9343,71])
def n87 : Stamp := (0x5ffb7,0xc11b15167dd28990000000000000,0xb8c39d6e9616775ccb6cad709e51,1,[0x5ffb7,0x2ccbf,0x1ffff,9343,71])
def n88 : Stamp := (0x353ff,0x6b220b4b014ed800000000000000,0x668141acb16320bd1dee67cc49c9,1,[0x353ff,0x2ccbf,0x1ffff,0x3ffd,9343])
def n89 : Stamp := (0x5997d,0xb44063bf38dc3d44000000000000,0xac77104941abcb849ff8b6ceb3db,2,[0x5997d,0x1ffff,0x3ffd,9343,71])
def n90 : Stamp := (0x7ffff,0x106f3db5a8aa6dc0000000000000000000,0xfb9815eb5c095f9652ab6b50ca3dc28ef,1,[0x7ffff,0x79fff,0x5ffb7,0x1ffff,9343,47,71])
def n91 : Stamp := (0x43abf,0x30a0b36c7c0e000000000000,0x2e870062c922133c20b6a037,2,[0x43abf,0x1ffff,0x3ffd,9343,47])
def n92 : Stamp := (0x5b7ff,0x41c00bd730c0000000000000,0x3ee908003a2058a95146a777,1,[0x5b7ff,0x1ffff,0x3ffd,9343,47,71])
def n93 : Stamp := (0x233ff,0x19547a11da20000000000000,0x183c5ef148918acd54250377,1,[0x233ff,0x1ffff,0x3ffd,9343,61,71])
def n94 : Stamp := (0x467ff,0x32a8f423b440000000000000,0x3078c8e2c1398a19bf92d777,1,[0x467ff,0x1ffff,0x3ffd,9343,61,71])
def n95 : Stamp := (0x5ffb7,0x44f89e41b740c00000000000,0x41fdfd79049353773f7288ef,1,[0x5ffb7,0x1ffff,9343,47,61,71])
def n96 : Stamp := (0x2ccbf,0x2030b076afde000000000000,0x1eccbba2ae945ff20692c237,2,[0x2ccbf,0x1ffff,0x3ffd,9343,71])
def n97 : Stamp := (0x353ff,0x2643b2f4d720000000000000,0x249c950a8ba084ff3ebf2377,1,[0x353ff,0x1ffff,0x3ffd,9343,47,61])
def n98 : Stamp := (0x79fff,0x609211640f9a000000000000,0x5c664c0cdb38aa8260a7a377,1,[0x79fff,0x233ff,0x3ffd,9343,71])
def n99 : Stamp := (0x43abf,0x359105a580a76c0000000000,0x3340b8c9adc2fb80b02b7437,1,[0x43abf,0x233ff,0x3ffd,9343])
def n100 : Stamp := (0x2ffff9,0x1c19b3e8970e0640900000000000000000,0x1ae2edbf77d96f4f97ece7c88f192ae321,1,[0x2ffff9,0x1ffff,0x1a11f,0x3ffd,9343,61])
def n101 : Stamp := (0x36be7f,0x200c74693b946e24000000000000000000,0x1eaa04005d045492137bc8a6a2b85b8c17,1,[0x36be7f,0x7ffff,0x1ffff,0x1a11f,0x3ffd,61])
def n102 : Stamp := (0x3fffdf,0x2dc933ff2b22b4aa3185c000000000000000000,0x2bced5036944fd434cfd1dd9f4036948484aed1,1,[0x3fffdf,0xd08f7,0xbffff,0x3ffd,9343,61])
def n103 : Stamp := (0x3fffdf,0x1ac8756e7eea55d6250000000000000000,0x19a03fd96df12368357413cf44e1051477,1,[0x3fffdf,0x5b7ff,0x1a11f,0x3ffd,9343])
def n104 : Stamp := (0x36be7b,0x2caad05125687eaf2afab632400000000000000,0x2abcd0fdadcde87c6344a1683f25eb04a5eb0d5,1,[0x36be7b,0xd08f7,0x1ffff,0x3ffd,61])
def n105 : Stamp := (0xbffff,0xe0cdbb5e6fdc0000000000000000,0xd71796502a6b1d5601b385939669,1,[0xbffff,0x1ffff,0x1a11f,0x3ffd,9343,61])
def n106 : Stamp := (0xd08f7,0xf4318f69adc34518000000000000,0xe9a4fc03a3ad5df1498206dd98b1,2,[0xd08f7,0x1ffff,0x3ffd,9343,61])
def n107 : Stamp := (0x7ffff,0x95de7ce99fe80000000000000000,0x8f6508e6907e9c104bb1df379669,2,[0x7ffff,0x1ffff,0x1a11f,0x3ffd,9343,61])
def n108 : Stamp := (0x1ffff,0x12bbcf9d33fd000000000000,0x11eca35a667b20516d806997,2,[0x1ffff,0x1a11f,0x3ffd,9343,61])
def n109 : Stamp := (0x5ffb7,0x3830cc6e69dbb06c00000000,0x35c376b3a4679699f8321c0f,1,[0x5ffb7,0x1a11f,9343,61])
def n110 : Stamp := (0x1ffff,0xb7f4f02a80000000000,0xb003016747f1748d089,2,[0x1ffff,0x3ffd,9343,47,61,71])
def n111 : Stamp := (0x233ff,0xcaa3d08ed1000000000,0xc1e3587bf0ca4ecfc89,1,[0x233ff,0x3ffd,9343,61,71])
def n112 : Stamp := (0x2ccbf,0x1018583b57ef00000000,0xf6665848a0c74ff3dc9,2,[0x2ccbf,0x3ffd,9343,71])
def n113 : Stamp := (0x1a11f,0x95de7ce99fe80000000,0x8f656285e51bf519669,2,[0x1a11f,0x3ffd,9343,61])
def n114 : Stamp := (0x353ff,0x1321d97a6b9000000000,0x124e53ac6fa67a52dc89,1,[0x353ff,0x3ffd,9343,47,61])
def n115 : Stamp := (0x5ffb7,0x227c4f20dba060000000,0x20ff0f3c09e7aeaf7711,1,[0x5ffb7,9343,47,61,71])
def n116 : Stamp := (0x43abf,0x185059b63e0700000000,0x17438bd32a7a9edb5fc9,2,[0x43abf,0x3ffd,9343,47])
def n117 : Stamp := (0x79fff,0x2bd55d3a208000000000,0x29f0c6cde78042463089,2,[0x79fff,0x3ffd,9343,47,71])
def n118 : Stamp := (0x467ff,0x19547a11da2000000000,0x183c708f98e4917f2889,1,[0x467ff,0x3ffd,9343,61,71])
def n119 : Stamp := (0x79ff,0xaf5aefc00000000,0xa7c9aea5861e87d,2,[0x79ff,9343,8191,47,71])
def n120 : Stamp := (0x3ffd,0x5bfa78154000000,0x5801acb47a52f77,2,[0x3ffd,9343,47,61,71])
def n121 : Stamp := (0x467f,0x655512f00000000,0x60f503b44860dfd,1,[0x467f,9343,8191,61,71])
def n122 : Stamp := (0x1ffff,0x80c2c1dabf7800000000000,0x7b332bd1f23089b5e30b773,2,[0x1ffff,0x79ff,0x3ffd,0x359b,71])
def n123 : Stamp := (0x7ffff,0x1824845903e6800000000000,0x171985a4be0e8044a322eda3,1,[0x7ffff,0x6d7f,0x3ffd,0x2ccb,71])
def n124 : Stamp := (0x79ff,0x54aa2449b2800000000,0x51029afdb4b2a7a5489,1,[0x79ff,0x467f,0x3ffd,71,73])
def n125 : Stamp := (0x6d7f,0x4bfd6e358e600000000,0x48b5ae2704189b80509,0,[0x6d7f,0x467f,0x3ffd,61,71])
def n126 : Stamp := (0x467f,0xb1a82a924000000,0xa9fe77933f86177,1,[0x467f,0x3ffd,61,71,73])
def n127 : Stamp := (9343,0x16ff56000000,0x1601733e8583,2,[9343,8191,47,61,71])
def n128 : Stamp := (0x3ffd,0x2851bd680000,0x2695142c9909,2,[0x3ffd,47,61,71,73])
def n129 : Stamp := (0x2ccb,0x1c3998900000,0x1b0222d4489f,2,[0x2ccb,8191,71,73])
def n130 : Stamp := (0x8b27f,0x838433d000000000000000000,0x7dd6222de29266c65a4576c7d,1,[0x8b27f,0x7ffff,0x1ffff,8191,6143,47,71])
def n131 : Stamp := (0xbbfff,0x195544bc0000000000000000000000,0x183d248d232bc895cbb22c6b3c1303,1,[0xbbfff,0x7ffff,0x247ff,0x1ffff,8191,6143,61,71])
def n132 : Stamp := (0xfff7f,0x227ded07f800000000000000000000,0x210087109f34f9264427449a18d483,1,[0xfff7f,0x7ffff,0x247ff,0x1ffff,6143,47,61,71])
def n133 : Stamp := (0xffffd,0x544d1bb9c52a12c1b000000000000000000000000000,0x50a8cbe309d4e58f1185d56ac0ac6dac26aa73bb3677,0,[0xffffd,0xfff7f,0xbbfff,0x353ff,0x247ff,0x1ffff,6143,61])
def n134 : Stamp := (0xfff7f,0x282cc43c207d91000000000000000000000000000000,0x26707354bb9127f4177e9b043f8c4c2391d92415477d,0,[0xfff7f,0xbbfff,0x7ffff,0x79fff,0x353ff,0x247ff,0x1ffff,6143])
def n135 : Stamp := (0xffffd,0x36b4c30372547e8e0800000000000000000000000000,0x3457bdd0852eb54114e08d80bdb8932ca9e67c661677,0,[0xffffd,0xfff7f,0x79fff,0x353ff,0x247ff,0x1ffff,6143,47])
def n136 : Stamp := (0xfff7f,0x36b4c9da0b8fc00000000000000000000000000,0x3457c7a0fa9ce43e7fac45710abdc5303edf883,0,[0xfff7f,0x7ffff,0x79fff,0x353ff,0x247ff,0x1ffff,6143,47])
def n137 : Stamp := (0x79ffff,0x36b4ae7fa6a2ba3820000000000000000000000000000,0x3457a942780d603c854434647f3827cab08db8b2edc3d,0,[0x79ffff,0x3fffdf,0x7ffff,0x3ffdf,0x353ff,0x247ff,6143,47])
def n138 : Stamp := (0x3fffdf,0x72cadf78f8f0bd5000000000000000000000000,0x6dd55347fa7f47cb940864a8fafd83b7fbf23c3,0,[0x3fffdf,0x7ffff,0x3ffdf,0x353ff,0x247ff,6143,47,61])
def n139 : Stamp := (0x7ffbd,0x1cb1d974be0d0cea000000000000000000,0x1b748071f8c51e8f55baf9ac36e9598117,0,[0x7ffbd,0x353ff,0x247ff,0x1ffff,6143,47,61])
def n140 : Stamp := (0x7ffff,0x1cb2c637a1580000000000000000000000,0x1b7562fa85a8fede086c95823bd687c89d,0,[0x7ffff,0x3ffdf,0x353ff,0x247ff,0x1ffff,6143,47,61])
def n141 : Stamp := (0x7ffff,0x72ceaf54000000000000000000000,0x6dd916290d76aa8b20ae23a595703,0,[0x7ffff,0x353ff,0x247ff,0x1ffff,8191,6143,47,61])
def n142 : Stamp := (0x79fff,0x6d6cff1c100000000000000000000,0x68b2e87a5b1f4441ae5ccbafa7703,0,[0x79fff,0x353ff,0x247ff,0x1ffff,8191,6143,47])
def n143 : Stamp := (0xfff7f,0xc12422c81f34000000000000000000000000000,0xb8cc4c58f20108caaae0dbafb939d5c4caeb483,1,[0xfff7f,0xbbfff,0x7ffff,0x79fff,0x247ff,0x1ffff,6143,71])
def n144 : Stamp := (0xffffd,0x107000e7cbd1467a000000000000000000000000,0xfba3b5af7bf9a244302a6036c16d5b688e5dd89,1,[0xffffd,0xfff7f,0x79fff,0x247ff,0x1ffff,6143,47,71])
def n145 : Stamp := (0xbbfff,0xc12a2c1980000000000000000000000000,0xb8d21e7707a0b64a6898c6ff7da5baccfd,1,[0xbbfff,0x7ffff,0x79fff,0x247ff,0x1ffff,8191,6143,71])
def n146 : Stamp := (0xfff7f,0x107002f5cc3000000000000000000000000,0xfba3e4de36e34c8ece8526efb8ba4e0b7d,1,[0xfff7f,0x7ffff,0x79fff,0x247ff,0x1ffff,6143,47,71])
def n147 : Stamp := (0x7ffff,0x1070867a0000000000000000000000,0xfbabd1f783bee2c1d2bfda1a87303,1,[0x7ffff,0x79fff,0x247ff,0x1ffff,8191,6143,47,71])
def n148 : Stamp := (0xbbfff,0x90dfa11320000000000000000000000000,0x8a9d90c9fc953fecdc4d225313217d14fd,0,[0xbbfff,0x7ffff,0x5b7ff,0x247ff,0x1ffff,8191,6143,71])
def n149 : Stamp := (0xfff7f,0x6b220b4b014ed80000000000000000000000000,0x6681478e72fc3f12265c97b0f1ec678d3348443,1,[0xfff7f,0xbbfff,0x7ffff,0x43abf,0x247ff,0x1ffff,6143])
def n150 : Stamp := (0xfff7f,0x91e21a45742a0000000000000000000000,0x8b94da41064cad919f9ad13f7beab83bbd,1,[0xfff7f,0x7ffff,0x43abf,0x247ff,0x1ffff,6143,47])
def n151 : Stamp := (0x7ffff,0x91e6a97ac00000000000000000000,0x8b993fc4986dba864f75b1e4662c3,1,[0x7ffff,0x43abf,0x247ff,0x1ffff,8191,6143,47])
def n152 : Stamp := (0xfff7f,0x486d8d0b0bb3800000000000000000000000000,0x454c92ccf3cfb5271f16be50b1f052f2850bc83,0,[0xfff7f,0x7ffff,0x79fff,0x467ff,0x247ff,0x1ffff,6143,71])
def n153 : Stamp := (0x11bfff,0x707b2e3e93bb6f3b2f00000000000000000000000000,0x6b9f352ab938a89a9f73f690a3c1f2d2cfb957bbe1ab,0,[0x11bfff,0x10cc79,0xfff7f,0x7ffff,0x247ff,0x1ffff,6143])
def n154 : Stamp := (0x3fffdf,0x358f344ab0df5a21c43db723a294000000000000000000000000000,0x333edc35478e9efbc2b94834994dbe6feba53f950aa495c277fcb45,1,[0x3fffdf,0x1ffefd,0x11bfff,0xffffd,0x2ccbf,0x247ff,6143])
def n155 : Stamp := (0x11bfff,0x6b21fde6bfe577d62500000000000000000000000000,0x66812ae8f0c16744b6c50297f0ad283fc4c2dc4e9537,1,[0x11bfff,0xffffd,0xfff7f,0x2ccbf,0x247ff,0x1ffff,6143])
def n156 : Stamp := (0xffffd,0x60920551cd6d7e0cc0000000000000000000000,0x5c6607d41df794dc1ce941432bf2cc9db212ac9,1,[0xffffd,0xfff7f,0x2ccbf,0x247ff,0x1ffff,6143,71])
def n157 : Stamp := (0x11bfff,0x6b220b4b014ed80000000000000000000000000,0x66813e212c679f9824b189793a73e3357f5ce43,1,[0x11bfff,0xfff7f,0x7ffff,0x2ccbf,0x247ff,0x1ffff,6143])
def n158 : Stamp := (0xbffff,0x486fd08990000000000000000000000000,0x454ebbe1db3db87c5ff4f8e4cd322f533d,0,[0xbffff,0x7ffff,0x2ccbf,0x247ff,0x1ffff,8191,6143,71])
def n159 : Stamp := (0xfff7f,0x609211640f9a0000000000000000000000,0x5c66192742aef15cea2aad2b2c6ae4f1bd,1,[0xfff7f,0x7ffff,0x2ccbf,0x247ff,0x1ffff,6143,71])
def n160 : Stamp := (0x3fffdf,0xcac5ee01e47704d13a0d000000000000000000000000,0xc20356cab588375015bad22293d89ae351086e49c417,1,[0x3fffdf,0x17feff,0x7ffff,0x5997d,0x247ff,8191,71])
def n161 : Stamp := (0x11bfff,0x257f90bc0c74336000000000000000000000000,0x23e0d963092aa597103cee3ebc60129d5c859c9,1,[0x11bfff,0x7ffff,0x5997d,0x247ff,0x1ffff,8191,6143])
def n162 : Stamp := (0xfff7f,0x43982567b55296f9800000000000000000,0x40ac9c2a751369320bcb28bf0c4ec301b7,1,[0xfff7f,0x5997d,0x247ff,0x1ffff,6143,71])
def n163 : Stamp := (0x7ffff,0x21cd211ce3906800000000000000000000,0x20574eca5c06933cd26cd430426087e637,1,[0x7ffff,0x5997d,0x247ff,0x1ffff,8191,6143,71])
def n164 : Stamp := (0x7ffff,0x6095160cc00000000000000000000,0x5c690235e48173b09eeaae6f4acc3,1,[0x7ffff,0x2ccbf,0x247ff,0x1ffff,8191,6143,71])
def n165 : Stamp := (0x5997d,0x439a4239c720d0000000000000000,0x40aea5aa8cc27811f3dbe6dc019c9,1,[0x5997d,0x247ff,0x1ffff,8191,6143,71])
def n166 : Stamp := (0x3ffdf,0x304908b207cd00000000000000000,0x2e3309b02a58708d604e73b964523,1,[0x3ffdf,0x2ccbf,0x247ff,0x1ffff,6143,71])
def n167 : Stamp := (0xfff7f,0xc12422c81f3400000000000000000,0xb8cc49680e8ae48b30e6c07330e43,1,[0xfff7f,0x2ccbf,0x247ff,0x1ffff,6143,71])
def n168 : Stamp := (0xbffff,0x4bfd6e358e60000000000000000000000000000,0x48b50faf09b905dde4ffee9051dfa6c1e0e7363,0,[0xbffff,0xbbfff,0x7ffff,0x3ffdf,0x247ff,0x1ffff,6143,61,71])
def n169 : Stamp := (0xbbfff,0x6551e84768800000000000000000000000,0x60f17252d67d99b253796fb536794d8c9d,1,[0xbbfff,0x7ffff,0x3ffdf,0x247ff,0x1ffff,6143,61,71])
def n170 : Stamp := (0xffffd,0x89f7a2e0e97c0400000000000000000000,0x8401eac0ef49b4564ee137cfafaeb6e5d7,1,[0xffffd,0x3ffdf,0x247ff,0x1ffff,6143,47,61,71])
def n171 : Stamp := (0x11bfff,0x36b4c30372547e8e080000000000000000000000000000000,0x3457bc6a6ae30533aadc30de287c5dbcf22a2bca5b78cba29,0,[0x11bfff,0xffffd,0xbffff,0x79fff,0x3ffdf,0x247ff,0x1ffff,6143,47])
def n172 : Stamp := (0x3fffdf,0x141581cf33bbc90ded0ed8000000000000000000000000000000000,0x13376308dba5541a8d0b84da470d0701081ebd260295fa44f3b7d3d,1,[0x3fffdf,0x17feff,0x11bfff,0xbbfff,0x7ffff,0x79fff,0x3ffdf,0x247ff])
def n173 : Stamp := (0x17fefff,0x5056255d20b61ab4dd0ed8000000000000000000000000000000000,0x4cdda85cf630313bce0050b47f001990e194fbefa128b11e7c675d7,1,[0x17fefff,0x11bfff,0xffffd,0xbbfff,0x79fff,0x3ffdf,0x247ff,0x1ffff])
def n174 : Stamp := (0x11bfff,0x3590fef35ff2bbeb128000000000000000000000000000000,0x33409310efe1802d218c6468369a9cf6326365903e616fa29,1,[0x11bfff,0xffffd,0xbbfff,0x79fff,0x3ffdf,0x247ff,0x1ffff,6143])
def n175 : Stamp := (0xffffd,0x304902a8e6b6bf066000000000000000000000000000,0x2e3301c2d11e5b43a194639c6219969e76ceb19145d7,1,[0xffffd,0xbbfff,0x79fff,0x3ffdf,0x247ff,0x1ffff,6143,71])
def n176 : Stamp := (0xffffd,0x41c0039f2f4519e800000000000000000000000,0x3ee8e19fd35d10fc8651efaae63c482e9d07a29,1,[0xffffd,0x79fff,0x3ffdf,0x247ff,0x1ffff,6143,47,71])
def n177 : Stamp := (0xbbfff,0x304908b207cd000000000000000000000000000,0x2e330a6c6312add7222cba04c4fa7b8d6df9363,1,[0xbbfff,0x7ffff,0x79fff,0x3ffdf,0x247ff,0x1ffff,6143,71])
def n178 : Stamp := (0xbffff,0x315008e16490000000000000000000000000000,0x2f2eae22111232bafd30bad430ba50e2206d363,0,[0xbffff,0x7ffff,0x79fff,0x3ffdf,0x247ff,0x1ffff,6143,47,71])
def n179 : Stamp := (0x8dfff7f,0x153bbce94b3045b3ba2f40970c3a34febc80db3b6736ca00000000000000000000000000000000000,0x1450e7d13b2eb5e870763b6f92c586f7b77f9df7d9f760e232b689bbb9b32bb8839ee85d429b693af,1,[0x8dfff7f,0x3cfff7f,0x1fffef7,0xffffdf,0x8cfa1f,0x7ffbd,0x247ff])
def n180 : Stamp := (0x1fffef7,0xa0a67a0348b522e3494e78ae681306b3db280000000000000000000000000000000,0x99b5bfce69e01d6c3cdf2aaa88dbcd6db3299c1ccc3668b7e25cde02c4f7eb624af,1,[0x1fffef7,0xffffdf,0x8cfa1f,0x11bfff,0x7ffbd,0x79fff,0x247ff])
def n181 : Stamp := (0x17fefff,0xdac27389ed63a50f42350531825a800000000000000000000000000000000,0xd14f1069e8b6c45b72dbc19cb031afda712b42280502de982991019f88129,1,[0x17fefff,0xffffdf,0x3fffdf,0x11bfff,0x7ffbd,0x79fff,0x247ff,47])
def n182 : Stamp := (0xffffdf,0x91dd0b91c45546ed20af601a5800000000000000000000000000000,0x8b8fdbf77ab199f52d305bdfbf065554888614b68f0058c879a0ed7,1,[0xffffdf,0x3fffdf,0x11bfff,0x7ffbd,0x79fff,0x247ff,6143,47])
def n183 : Stamp := (0x8cfa1f,0x5053707713397902c96fd1162800000000000000000000000000000,0x4cdb1196cfae5a43696bf487da9d9e29a4ef410f2460e5e5deadb17,1,[0x8cfa1f,0x3fffdf,0x11bfff,0x7ffff,0x7ffbd,0x79fff,0x247ff])
def n184 : Stamp := (0x2ffff9,0x6d65ff6052f01ea9e7d87c000000000000000000000000000,0x68ac192cc53aeccf11e2ebd853ce5be9a95ae76de4407045f,0,[0x2ffff9,0x11bfff,0x7ffbd,0x79fff,0x247ff,0x1ffff,6143,47])
def n185 : Stamp := (0x8757ee3f,0x2647ab6616e88984bab6a0e6e7b0911c3198a00000000000000000000000000000000000,0x24a04ef16dd131a1645f5ed98bcb28ffef2761ebb732f1a9ea2682caffa8b33230bc3e0f,1,[0x8757ee3f,0x1fffeff7,0x5ffbfff,0xbbfff,0x7ffff,0x7ffbd,0x247ff])
def n186 : Stamp := (0x1fffeff7,0x4867ea915fab1ab56744a92b2ad1b68000000000000000000000000000000000,0x454722b138916488ca3862a68f5b9e85e30ae20769efbd65a231dc0f10775c31,1,[0x1fffeff7,0x5ffbfff,0xbbfff,0x7ffff,0x7ffbd,0x79fff,0x247ff,71])
def n187 : Stamp := (0x5ffbfff,0x2434076bc08d48917b3d3693000000000000000000000000000000000,0x22a3a2b42ba88ac4f1e5b1aa291cdbacef79b163e7e3b6bde48345b17,1,[0x5ffbfff,0x3fffdff,0xbbfff,0x7ffff,0x7ffbd,0x79fff,0x247ff,71])
def n188 : Stamp := (0x2dbff9f39,0xd0a0ac149fcf84498583b18047e3b6b92247c81ac8e660000000000000000000000000000000000000000000,0xc79d555d42401bad3c80efa2e42b1c01fb8ca028e46ddef9e3e42837220a83b0051c9694cf7e2171810c5ec1,0,[0x2dbff9f39,0x8dfb5abf,0x7fffffff,0x5ffbfff,0xbbfff,0x7ffff,0x247ff,0x1ffff])
def n189 : Stamp := (0x7fffffff,0x838e2f1a4d9c8c7e65ff74a1c097fb400000000000000000000000000000000000000000,0x7ddf3bc248a8c2b86e1b312c728eb3401cee877924667ccc4a1fb60f1321ddde32e13b77,1,[0x7fffffff,0x79ffefdf,0x5ffbfff,0xbbfff,0x7ffff,0x7ffbd,0x247ff,0x1ffff,71])
def n190 : Stamp := (0x5ffbfff,0x2281a3cd047fb358da1095a4c00000000000000000000000000000000,0x21040340defeb17ad37d6650920faedf4ceed232c93a2585ef540b897,1,[0x5ffbfff,0x3cfff7f,0xbbfff,0x7ffff,0x7ffbd,0x247ff,0x1ffff,71])
def n191 : Stamp := (0x79ffefd,0x2bdbe38794da6298e85ed57ed02600000000000000000000000000000,0x29f6d38bbd225f55a3ce32e52b1d9fb34e8612201cf739bdcdee980c5,1,[0x79ffefd,0xbbfff,0x7ffff,0x7ffbd,0x247ff,0x1ffff,6143,71])
def n192 : Stamp := (0x6d7fcff,0x275d7179c1a337c927702253b90000000000000000000000000000000,0x25aa14f5a2a3cd39e9169fbf74f561ce15da2782fbc5a3c99c89cbd97,0,[0x6d7fcff,0x3cfff7f,0xbbfff,0x7ffff,0x7ffbd,0x1ffff,6143,71])
def n193 : Stamp := (0x3fffdff,0x608ec46785c8ff39405b400000000000000000000000000000,0x5c62e0b9374933f890f3380040d8fd8d3350e9475ad49164e9,1,[0x3fffdff,0xbbfff,0x7ffff,0x7ffbd,0x79fff,0x247ff,6143,71])
def n194 : Stamp := (0x3cfff7f,0x5c083524ed89194dfe16d00000000000000000000000000000,0x580e5eaa46cf3e4b4450f6172949e3ee836851f6143ee50769,1,[0x3cfff7f,0xbbfff,0x7ffff,0x7ffbd,0x247ff,0x1ffff,6143,71])
def n195 : Stamp := (0x7fffe7ff,0x41c6e21b6f7d5c2da19eca0c09417d43cb0cb4f1dc0720000000000000000000000000000000,0x3eef6abf71684ce6727465663b2ee88cebf36d441132fce3db87bcf0a4bcb3fa0312c3cef7b1,1,[0x7fffe7ff,0x79ffefd,0x8cfa1f,0x3fffdf,0x7ffbd,0x247ff,71])
def n196 : Stamp := (0x46ffdb63,0x247c45726ae1b4607ec2fec59a8dbf307b6e67c7d120de500000000000000000000000000000,0x22e8c1c1935ee316553f638e22b4529276d442d29c6b20ec431d94021bbacb8cc94153ed938d,1,[0x46ffdb63,0x79ffefd,0x8cfa1f,0xffffd,0x7ffbd,0x247ff])
def n197 : Stamp := (0x5fffce7f,0x315519649ef046d1cbd8c841445ab32f86713964b5ceb2000000000000000000000000000000,0x2f3380928769d5db8436687e00484bc3a56f882646244def655934e6cb0aad44d5cd3e571931,0,[0x5fffce7f,0x79ffefd,0x8cfa1f,0xffffd,0x7ffbd,0x247ff,71])
def n198 : Stamp := (0x79ffefd,0x838ddce17864feee330a3da9fe12da2b1f017fb40000000000000000000000000000,0x7ddeed19ab034410d7b27b5f9ce4b543f3ad02c07a4416356fc1ab407918d529a04f,1,[0x79ffefd,0x8cfa1f,0x3fffdf,0xffffd,0x7ffbd,0x247ff,71])
def n199 : Stamp := (0x6d7fcff,0x76131ef2fb9b3bf186adc1eafcc14b39e2088e000000000000000000000000000000,0x70f942ff1ba97cddc2e4194192304ed6acf8eecce80307458a4ac9bb8f236a1542c5,0,[0x6d7fcff,0x3cfff7f,0x8cfa1f,0x3fffdf,0xffffd,0x7ffbd,71])
def n200 : Stamp := (0x8cfa1f,0x486805ca7f3fa0ffa4560e56b25b400000000000000000000000000,0x45473cda4f7df1d711adc0c889bfb5e33878787c396dcfecad95145,1,[0x8cfa1f,0x3fffdf,0xffffd,0x7ffbd,0x79fff,0x247ff,71])
def n201 : Stamp := (0x17fefff,0xc5311537d261082a996d16b5a460000000000000000000000000000,0xbcac39a32f9210c72cf80c026760c7d3d742995e2abf1427cf73fe5,1,[0x17fefff,0x3fffdf,0xffffd,0x7ffbd,0x79fff,0x247ff,47,71])
def n202 : Stamp := (0x3fffdf,0x837b88a03d989678009e15ba0000000000000000000000000,0x7dcd64a4da2d9051951674a9daf76b6e590d105ad3a87101b,1,[0x3fffdf,0xffffd,0x7ffbd,0x79fff,0x247ff,6143,47,71])
def n203 : Stamp := (0x17feff,0x314c641db01609d69180000000000000000000000000,0x2f2b2dbb61436db72bde570e655b15593cb3f8e7c417,1,[0x17feff,0x7ffff,0x7ffbd,0x79fff,0x247ff,0x1ffff,47,71])
def n204 : Stamp := (0xbffff,0x18a739068da6412e0000000000000000000000000000,0x1796917d8f5a71e14a29592e0a049c64dd83b34ead17,0,[0xbffff,0x7ffff,0x7ffbd,0x79fff,0x247ff,0x1ffff,6143,47,71])
def n205 : Stamp := (0x11bfff,0x247759af06db40696000000000000000000000000000,0x22e40d7ad90ae3ebf1de0c8dd3197816ef4c500a6d17,1,[0x11bfff,0x7ffff,0x7ffbd,0x79fff,0x247ff,0x1ffff,6143,47])
def n206 : Stamp := (0x119fff,0x24359bc1a00c2fbb9000000000000000000000000000,0x22a5269c4c4f6701f95a1eea59dbcc5b6958a5ad4d17,0,[0x119fff,0x7ffff,0x7ffbd,0x79fff,0x247ff,0x1ffff,6143,71])
def n207 : Stamp := (0xbbfff,0x1823bd2bc0081fd26000000000000000000000000000,0x1718c3c075e3780d59217de7178944edd19c5e946d17,1,[0xbbfff,0x7ffff,0x7ffbd,0x79fff,0x247ff,0x1ffff,6143,71])
def n208 : Stamp := (0x7ffff,0x20def6b3678856e800000000000000000000000,0x1f736f465dbe74fc41f6d1bc9ed5ddc2f9d52e9,1,[0x7ffff,0x7ffbd,0x79fff,0x247ff,0x1ffff,6143,47,71])
def n209 : Stamp := (0x7ffbd,0x41bded66cf10add0000000000000000000,0x3ee6e669984a1d01c78ddc6af9391aad17,1,[0x7ffbd,0x79fff,0x247ff,0x1ffff,6143,47,71])
def n210 : Stamp := (0x11bfff,0x282cc43c207d91000000000000000000000000000000,0x267073d39a9e62c3e6a4b93fe0e159cb21bb3748f49d,0,[0x11bfff,0xbbfff,0x7ffff,0x5b7ff,0x3ffdf,0x247ff,0x1ffff,6143])
def n211 : Stamp := (0xbbfff,0x2436c68585d9c00000000000000000000000000,0x22a6464d8484b707633ac235adfd07d02d44b63,0,[0xbbfff,0x7ffff,0x5b7ff,0x3ffdf,0x247ff,0x1ffff,6143,71])
def n212 : Stamp := (0x7ffff,0x18a739068da6412e00000000000000000000000,0x1796926ccaeaf6d8038d8aa02ed985cc6a97ae9,0,[0x7ffff,0x7ffbd,0x5b7ff,0x247ff,0x1ffff,6143,47,71])
def n213 : Stamp := (0x7ffff,0x315008e164900000000000000000000000,0x2f2eb00097dae57948f2d832305760749d,0,[0x7ffff,0x5b7ff,0x3ffdf,0x247ff,0x1ffff,6143,47,71])
def n214 : Stamp := (0xbbfff,0x1ac882d2c053b60000000000000000000000000,0x19a04d1566a5ce35160db89be407056452b7b23,1,[0xbbfff,0x7ffff,0x43abf,0x3ffdf,0x247ff,0x1ffff,6143])
def n215 : Stamp := (0x7ffff,0x247886915d0a8000000000000000000000,0x22e530051295f43f432868965aa3f944dd,1,[0x7ffff,0x43abf,0x3ffdf,0x247ff,0x1ffff,6143,47])
def n216 : Stamp := (0x3fffdf,0xfcdc6ab700d786fadf2800000000000000000000000000000,0xf1efe0787e4a43a96251ec92f415938e49028183e3d1b6ac3,0,[0x3fffdf,0x17feff,0x11bfff,0x7ffff,0x467ff,0x3ffdf,0x247ff,61])
def n217 : Stamp := (0x7ffff,0x25feb71ac7300000000000000000000000,0x245a85b6fc4c0c836bcc4526eb5bee849d,0,[0x7ffff,0x467ff,0x3ffdf,0x247ff,0x1ffff,6143,61,71])
def n218 : Stamp := (0x79ffff,0x1b597fd814bc07aa79f61f000000000000000000000000000000000,0x1a2b063d77044b245f829d06e631dfca2a7339fbb76969243ff6745,0,[0x79ffff,0x11bfff,0xffffd,0xbffff,0x7ffbd,0x247ff,0x1ffff,6143,47])
def n219 : Stamp := (0x11bfff,0x3963abbd05bcea50bcc580000000000000000000000000000,0x36e8f88f79addb8667975f54f6b2cb06029bcda02851e98bb,0,[0x11bfff,0xffffd,0xbffff,0x7ffbd,0x247ff,0x1ffff,6143,47,61])
def n220 : Stamp := (0xffffd,0x33bb323e37a6af2853a0000000000000000000000000,0x317f155267ac2d131432fcee1b7fb4f35f79b3ea2745,0,[0xffffd,0xbffff,0x7ffbd,0x247ff,0x1ffff,6143,47,61,71])
def n221 : Stamp := (0xf3fffd,0x991f0d21aee3b2606a191b6c7cfba7600000000000000000000000000000000000,0x92819834c86c1f32390022c62ce3ccc1ded0cf3bb83ee141cc1be75b5d7ac174e5,1,[0xf3fffd,0x3fffdf,0x17feff,0x11bfff,0xbbfff,0x7ffff,0x7ffbd,0x247ff])
def n222 : Stamp := (0x79ffff,0xa0a6e0ee2672f20592dfa22c500000000000000000000000000000000000,0x99b623ae13c45dd36f516e3f163938aca213c23ccd233e985a1075f0d909,1,[0x79ffff,0x3fffdf,0x17feff,0x11bfff,0xbbfff,0x7ffff,0x7ffbd,0x247ff])
def n223 : Stamp := (0x3fffdf,0x1511b062615ed000bb2186948000000000000000000000000000000,0x1428acb6a37bc64d0189365709a7b17aa34d0a0681ce1e41bc526f7,1,[0x3fffdf,0x17feff,0x11bfff,0xbbfff,0x7ffff,0x7ffbd,0x247ff,61])
def n224 : Stamp := (0x17feff,0x5446ebacfb51bdabcb5c00000000000000000000000000000,0x50a2dc6e8798171e72108c2caee5d0190c81128c94c8f5be9,1,[0x17feff,0x11bfff,0xbbfff,0x7ffff,0x7ffbd,0x247ff,0x1ffff,61])
def n225 : Stamp := (0x7fffffff,0x2647ab520220859c396afcd177cd7828c6eb7294cec0000000000000000000000000000000000000000000000,0x24a04ede55afba7e39bfa589d7d6399fee1aa1a04c835c52b81cb1db38b42676b0f83835a317ac5e43fcb1db9,1,[0x7fffffff,0x1fffeff7,0x5ffbfff,0xf3fffd,0x11bfff,0xffffd,0xbbfff,0x7ffbd,0x247ff])
def n226 : Stamp := (0x5ffbfff,0x2647be7f734fdf20fcf3438a566385f022c500000000000000000000000000000000000000,0x24a061391ca83e9fa641c6086c9ace4d6ef92a27103b99339fa20463a50171194c6972ac31,1,[0x5ffbfff,0x3fffdff,0xf3fffd,0x11bfff,0xffffd,0xbbfff,0x7ffbd,0x247ff])
def n227 : Stamp := (0x3fffdff,0x6618e7b2daf3727cbd1094cc6ee3594ec0000000000000000000000000000000000,0x61afbffb3ed899e549016bb1c941d12e14d180d1019476e4369b7837d440b9993cf,1,[0x3fffdff,0xf3fffd,0x11bfff,0xffffd,0xbbfff,0x7ffbd,0x247ff,6143])
def n228 : Stamp := (0x17fefff,0x2829c74b363ae66b405d5c22c500000000000000000000000000000000000,0x266d9707d449c2f85ed98b343b2257f514ffae7a08e50890949bcbf3b08bb,1,[0x17fefff,0x79ffff,0x11bfff,0xffffd,0xbbfff,0x7ffbd,0x247ff,0x1ffff])
def n229 : Stamp := (0xf3fffd,0x198646afda14c9a99418ef3f9358a00000000000000000000000000000000,0x186bfc3ae8d2a99cdbb92ffff89c7097e49c787ba3c10e82852bc14520a31,1,[0xf3fffd,0x11bfff,0xffffd,0xbbfff,0x7ffbd,0x247ff,0x1ffff,6143])
def n230 : Stamp := (0x17fefff,0x1f9a8e808f5e013f1d3dd615fa898f0000000000000000000000000000000,0x1e3d08305908f4e417326fbe30d9b1e95a510077d2a66581d2dcbf87ba5e1,0,[0x17fefff,0x5fffed,0x11bfff,0xbbfff,0x7ffbd,0x247ff,0x1ffff,61])
def n231 : Stamp := (0x5fffed,0x1512951beb687a8483aeb600e710000000000000000000000000000,0x1429873df99fdde7b907eff97aeb9168e84b496322c14dd0f626a1f,0,[0x5fffed,0x11bfff,0xbbfff,0x7ffbd,0x247ff,0x1ffff,6143,61])
def n232 : Stamp := (0x79ffff,0x1ac7a283944d722c421653b00000000000000000000000000000000,0x199f76108ddb20d02f538b12d53c7f0c2c2ba8eb2cd5d611dd0a745,1,[0x79ffff,0x11bfff,0xffffd,0xbbfff,0x7ffbd,0x247ff,0x1ffff,6143])
def n233 : Stamp := (0x79ffff,0x90d00b94fe7f41ff48ac1cad64b680000000000000000000000000000000,0x8a8e7a286934826de13de2a92e9e9e20495097d30cce7438786ba661cb1b,1,[0x79ffff,0x3fffdf,0x17feff,0xffffd,0xbbfff,0x7ffbd,0x247ff,71])
def n234 : Stamp := (0x3fffdf,0x12fde856b010b086337f7d7743c4000000000000000000000000000,0x122bddcf1a1b78239e864f49a63d465cde20507c77d8f2d8ec034e5,1,[0x3fffdf,0x17feff,0xffffd,0xbbfff,0x7ffbd,0x247ff,61,71])
def n235 : Stamp := (0x11bfff,0x38319829159e5019b8d6b8000000000000000000000000000,0x35c41df414ed4938e3e86d09f2b37bcb469e5457b2b4d58bb,1,[0x11bfff,0xffffd,0xbbfff,0x7ffbd,0x247ff,0x1ffff,6143,61])
def n236 : Stamp := (0xffffd,0x32a74bdcebd3362cd1e2000000000000000000000000,0x30771a2005e9b9527a21e027b8872e4442433dbb6745,1,[0xffffd,0xbbfff,0x7ffbd,0x247ff,0x1ffff,6143,61,71])
def n237 : Stamp := (0x11bfff,0x38319f2f4984394a4000000000000000000000000000,0x35c42808dc6ef28db162fe4c8261d43d9e69e20b8d17,1,[0x11bfff,0xbbfff,0x7ffff,0x7ffbd,0x247ff,0x1ffff,6143,61])
def n238 : Stamp := (0xbffff,0x25fd7da5609314b40000000000000000000000000000,0x24595761532f8a3829eec85871f37c886627bd4fcd17,0,[0xbffff,0xbbfff,0x7ffff,0x7ffbd,0x247ff,0x1ffff,6143,61,71])
def n239 : Stamp := (0x3fffdf,0x15128e861b93a9fbf64bb257bd80000000000000000000000000000,0x1429816889107b6dacfbc4f1c7204986d6a11d0adde1bc904662fe5,0,[0x3fffdf,0x11bfff,0x119fff,0xffffd,0x7ffbd,0x247ff,6143,61])
def n240 : Stamp := (0x119fff,0x4bfaf1cb61bcd1433ad3000000000000000000000000,0x48b2a93fff4359809eb4045dce578b5770c317060745,0,[0x119fff,0xffffd,0x7ffbd,0x247ff,0x1ffff,6143,61,71])
def n241 : Stamp := (0x11bfff,0x4c84e4fc07a68dc0fbb2000000000000000000000000,0x4936a6d930249360ebbc92c0ffd3ceaeff5e521d6745,1,[0x11bfff,0xffffd,0x7ffbd,0x247ff,0x1ffff,6143,47,61])
def n242 : Stamp := (0xbffff,0x33bb38b59ebd630000000000000000000000000,0x317f1e9a3d691896c8cf4294f7fba3728e1f2e9,0,[0xbffff,0x7ffff,0x7ffbd,0x247ff,0x1ffff,6143,47,61,71])
def n243 : Stamp := (0xffffd,0x44f99852f4de3ee06f800000000000000000000,0x41fecc98709cf02684473198be21abc74d9d8bb,1,[0xffffd,0x7ffbd,0x247ff,0x1ffff,6143,47,61,71])
def n244 : Stamp := (0x119fff,0x4bfafb4ac126296800000000000000000000000,0x48b2b6e1818da1cb2d0a1ccfb3be7d0b28352e9,0,[0x119fff,0x7ffff,0x7ffbd,0x247ff,0x1ffff,6143,61,71])
def n245 : Stamp := (0xbbfff,0x32a75231d61970f000000000000000000000000,0x307723365c83eaab3621fa4e1775d2aa59c32e9,1,[0xbbfff,0x7ffff,0x7ffbd,0x247ff,0x1ffff,6143,61,71])
def n246 : Stamp := (0x7ffff,0x44f9a0f228fc8400000000000000000000,0x41fed8f8394b7ae4ab5211b82174320d17,1,[0x7ffff,0x7ffbd,0x247ff,0x1ffff,6143,47,61,71])
def n247 : Stamp := (0x79fff,0x838017ae618000000000000000000,0x7dd1ea913d14999015326a5c2d363,1,[0x79fff,0x3ffdf,0x247ff,0x1ffff,6143,47,71])
def n248 : Stamp := (0x467ff,0x4bfd6e358e6000000000000000000,0x48b514849b28ac6bed2607f297b63,0,[0x467ff,0x3ffdf,0x247ff,0x1ffff,6143,61,71])
def n249 : Stamp := (0x43abf,0x48f10d22ba1500000000000000000,0x45ca68c3724456c71129b351ebb23,1,[0x43abf,0x3ffdf,0x247ff,0x1ffff,6143,47])
def n250 : Stamp := (0x5b7ff,0x62a011c2c92000000000000000000,0x5e5d6bccdd2f66987eb8c03b78b63,0,[0x5b7ff,0x3ffdf,0x247ff,0x1ffff,6143,47,71])
def n251 : Stamp := (0x7ffff,0x89f7b41fe00000000000000000000,0x840203814ff1f353ac80e827db363,1,[0x7ffff,0x3ffdf,0x247ff,0x1ffff,6143,47,61,71])
def n252 : Stamp := (0xffffd,0x4bfd64b5e0994e3400000000000000000000000,0x48b5020ce4ca2207c07e9a854f970990ace91e1,0,[0xffffd,0xbbfff,0x2ffe7,0x247ff,0x1ffff,6143,61,71])
def n253 : Stamp := (0xbbfff,0x4bfd6e358e600000000000000000000000,0x48b50faed7baea7acc75a0db5dc02b24b5,0,[0xbbfff,0x7ffff,0x2ffe7,0x247ff,0x1ffff,6143,61,71])
def n254 : Stamp := (0x3cfff7f,0xcf117a2051146f67a37cab306dad705fd44400000000000000000000000000000000,0xc61f625e7ee394dc56d49074013b42f249bfdf2c4531bb4f73ce9fe46a7385ebb66d,0,[0x3cfff7f,0x1fffef7,0xffffdf,0x2ffe6f,0xbbfff,0x247ff,6143,71])
def n255 : Stamp := (0x8cfa1f,0x1e204e02ec444a03d2e5910000000000000000000000000000,0x1cd31f0ebe5fa0f91905b695289f303185d896da22e554fbc1,0,[0x8cfa1f,0x11bfff,0xffffd,0x79fff,0x2ffe7,0x247ff,0x1ffff])
def n256 : Stamp := (0x17feff,0x49f4ef12e9b785e7c920000000000000000000000000,0x46c30210891074a73088ededd0466bc6c10581d76d1f,0,[0x17feff,0xffffd,0x79fff,0x2ffe7,0x247ff,0x1ffff,47,71])
def n257 : Stamp := (0xbbfff,0x2436c68585d9c00000000000000000000000000,0x22a644ee01d42642d6c861e1309fdeb37b8fb4b,0,[0xbbfff,0x7ffff,0x79fff,0x2ffe7,0x247ff,0x1ffff,6143,71])
def n258 : Stamp := (0xffffd,0x315002b76373d36e00000000000000000000000,0x2f2ea5492ffaaf8be2d53b9f3ea2dbe9c8eb1e1,0,[0xffffd,0x79fff,0x2ffe7,0x247ff,0x1ffff,6143,47,71])
def n259 : Stamp := (0x7ffff,0x315008e164900000000000000000000000,0x2f2eae21f0a10caa15351f99348f95c4b5,0,[0x7ffff,0x79fff,0x2ffe7,0x247ff,0x1ffff,6143,47,71])
def n260 : Stamp := (0x7ffff,0x6779c717e80000000000000000000,0x63017a6097aa26124aaca00861b4b,0,[0x7ffff,0x2ffe7,0x247ff,0x1ffff,6143,47,61,71])
def n261 : Stamp := (0x3ffdf,0x113ef683fc000000000000000,0x10804280324e44b43e26a4c9d,1,[0x3ffdf,0x247ff,0x1ffff,6143,47,61,71])
def n262 : Stamp := (0x2ffe7,0xcef38e2fd000000000000000,0xc6030d8191047e452521e4b5,0,[0x2ffe7,0x247ff,0x1ffff,6143,47,61,71])
def n263 : Stamp := (0x467ff,0x12fff38d00000000000000000,0x122ddb1b766cbc1c0b30de4fd,0,[0x467ff,0x247ff,0x1ffff,8191,6143,61,71])
def n264 : Stamp := (0x5b7ff,0x18a8c9b700000000000000000,0x17981d9a2b83c0a515001d4fd,0,[0x5b7ff,0x247ff,0x1ffff,8191,6143,47,71])
def n265 : Stamp := (0x79fff,0x20e10cf400000000000000000,0x1f757e2da03d905fec63f8cfd,1,[0x79fff,0x247ff,0x1ffff,8191,6143,47,71])
def n266 : Stamp := (0x43abf,0x123cd52f58000000000000000,0x11732a26f852965b1cba19d3d,1,[0x43abf,0x247ff,0x1ffff,8191,6143,47])
def n267 : Stamp := (0x2ccbf,0xc12a2c198000000000000000,0xb8d21b860c73a8efb2f3533d,1,[0x2ccbf,0x247ff,0x1ffff,8191,6143,71])
def n268 : Stamp := (0x353ff,0xe59d5ea80000000000000000,0xdbb247c863e661930d8ea8fd,0,[0x353ff,0x247ff,0x1ffff,8191,6143,47,61])
def n269 : Stamp := (0x7ffff,0x227f010000000000000000000,0x2101912d41b1dad038560acfd,1,[0x7ffff,0x247ff,0x1ffff,8191,6143,47,61,71])
def n270 : Stamp := (0x3ffdf,0x192901f1a6000000000000000,0x1812cd8b0b9a029be2855f09d,0,[0x3ffdf,0x353ff,0x1ffff,6143,47,61,73])
def n271 : Stamp := (0x79fff,0x48f354bd60000000000000000,0x45ccc0c3cff4832a4970d243d,1,[0x79fff,0x50fbf,0x1ffff,8191,6143,47])
def n272 : Stamp := (0x3ffdf,0x1cb2c637a1580000000000000,0x1b757376fff8595bdc6c2360d,0,[0x3ffdf,0x3cbcf,0x1ffff,6143,47,61])
def n273 : Stamp := (0x7ffff,0x734d540000000000000000000,0x6e5285631589a171bbb38b4fd,1,[0x7ffff,0x79fff,0x1ffff,8191,6143,47,71,73])
def n274 : Stamp := (0x8cffb,0x1259585c5b60000000000000000000,0x118e71bc192d060b524f2fd19f5b0f,0,[0x8cffb,0x7ffff,0x1ffff,8191,6143,61,71,73])
def n275 : Stamp := (0x8b27f,0x121bf4226400000000000000000000,0x1153b4576f4fca7da981aaf6abf783,0,[0x8b27f,0x7ffff,0x233ff,0x1ffff,8191,6143,71])
def n276 : Stamp := (0xf3fffd,0x264aaab8f56f35f304de0000000000000000000000000000000,0x24a32d6960f0080f6f3c467cb67c3ad1dcb83fe8ee7c852e989,0,[0xf3fffd,0x11bfff,0xfff7f,0x7ffff,0x247ff,0x233ff,0x1ffff,6143])
def n277 : Stamp := (0x1fffef7,0x2a2668529268f6218ba84280000000000000000000000000000,0x28543ecf19b02ded55b1e10b69c9e8c6c962b06a239840b32fb,0,[0x1fffef7,0x11bfff,0xfff7f,0x7ffff,0x247ff,0x233ff,6143,61])
def n278 : Stamp := (0x17fefff,0x1f9b8d56e01af0df5be50000000000000000000000000000000,0x1e3dfc0c47a048762e44ef815c020eaffc796c023e7008038e3,0,[0x17fefff,0x3fffdf,0x11bfff,0xfff7f,0x7ffff,0x247ff,0x233ff,61])
def n279 : Stamp := (0x3fffdf,0x15133f0735b432c1b0000000000000000000000000000,0x142a29d75f800fe47312ae14dffec252c0452cb8df71d,0,[0x3fffdf,0x11bfff,0xfff7f,0x7ffff,0x247ff,0x233ff,6143,61])
def n280 : Stamp := (0x1ffefd,0xe3e79d3da027e2477cc0000000000000000000000000,0xda0f14d6b4c75a67761264c23bca12eea0e2121a4a77,0,[0x1ffefd,0x17feff,0x7ffff,0x247ff,0x233ff,0x1ffff,61,71])
def n281 : Stamp := (0x233feff,0x77a7c23d89f0b9532c613e4c800000000000000000000000000000000,0x727c6b5407954f26331789019147e1b112a0b0a8c72c5cf9c6f433d77,0,[0x233feff,0x17fefff,0x79ffff,0xffffd,0xfff7f,0x247ff,0x1ffff,71])
def n282 : Stamp := (0x3fffdff,0x8a107d70dc65f5fca79ee0bd132000000000000000000000000000000,0x84198d8705ae5a6107aa3ab41954e6ce14daced47b7bd319b97decd65,0,[0x3fffdff,0xf3fffd,0xffffd,0xfff7f,0x247ff,0x233ff,6143,71])
def n283 : Stamp := (0xf3fffd,0x2284309e4f68a5337c817670000000000000000000000000000,0x210673ed3cff306719ea35689b96e1a5dbc20b0d14e8427fc9b,0,[0xf3fffd,0xffffd,0xfff7f,0x247ff,0x233ff,0x1ffff,6143,71])
def n284 : Stamp := (0x79ffff,0x2436c1fead090f44c8000000000000000000000000000,0x22a63f4cc92b1c138580757adf709975b1e52a1c15677,0,[0x79ffff,0xffffd,0xfff7f,0x247ff,0x233ff,0x1ffff,6143,71])
def n285 : Stamp := (0x11bfff,0x544d264369f2800000000000000000000000000,0x50a8d0f489be5697f0f1108fcc852ebfad2f883,0,[0x11bfff,0xfff7f,0x7ffff,0x247ff,0x233ff,0x1ffff,6143,61])
def n286 : Stamp := (0x1ffefd,0x97f613148ba0683400000000000000000000000,0x9165782db4c3abf44ab98e0478a143089912c89,0,[0x1ffefd,0x7ffff,0x247ff,0x233ff,0x1ffff,6143,61,71])
def n287 : Stamp := (0x17feff,0x71f7657972371a0000000000000000000000000,0x6d0afcfc49fda410a2efd9266373be681d8bb83,0,[0x17feff,0xfff7f,0x7ffff,0x247ff,0x233ff,0x1ffff,61,71])
def n288 : Stamp := (0x17fefff,0x1f9c8647a0ad1a44cfef9400000000000000000000000000000,0x1e3eea3be8e1009e35aa5781d0a06f7d1c99233e2654b159629,0,[0x17fefff,0x3fffdf,0x11bfff,0xffffd,0x247ff,0x233ff,8191,61])
def n289 : Stamp := (0x1fffef7,0x2a27b44b67b9e1a379ffe10a000000000000000000000000000,0x28557c708934ab54f27243b3516d8573f1b43764a11fad16071,0,[0x1fffef7,0x11bfff,0xffffd,0x247ff,0x233ff,8191,6143,61])
def n290 : Stamp := (0x3fffdf,0x1513e503f5f2fba306c00000000000000000000000000,0x142ac8a86975803fca1a25f4315ba645e8694a7ccf9d7,0,[0x3fffdf,0x11bfff,0xffffd,0x247ff,0x233ff,8191,6143,61])
def n291 : Stamp := (0xffffd,0x4bffc4b406398000000000000000000000,0x48b74533c4066db6257b2d3d4b08f9daf7,0,[0xffffd,0x247ff,0x233ff,0x1ffff,8191,6143,61,71])
def n292 : Stamp := (0x8cffb,0x29dbd192b0730000000000000000000000,0x280ce1e6a7b29c9ccdb952c703b61adcf1,0,[0x8cffb,0x7ffff,0x247ff,0x1ffff,8191,6143,61,71])
def n293 : Stamp := (0xfff7f,0x4bfd6e358e600000000000000000000000,0x48b5089017b015b355003efc3a1a17c77d,0,[0xfff7f,0x7ffff,0x247ff,0x233ff,0x1ffff,6143,61,71])
def n294 : Stamp := (0x17fefff,0x3651921e74966b09900000000000000000000000000000,0x33f8d41a992fea81249757ac78605e978767a2ff09189d,0,[0x17fefff,0xffffdf,0x79fff,0x247ff,0x233ff,0x1ffff,8191,71])
def n295 : Stamp := (0xffffdf,0x2437e3bdcaf76700000000000000000000000000,0x22a75477054dceeceb78a816f6fa98d00a00b763,0,[0xffffdf,0x79fff,0x247ff,0x233ff,0x1ffff,8191,6143,71])
def n296 : Stamp := (0x7ffff,0x2437e844c8000000000000000000000000,0x22a758ee97c4907d4218cd9c297bba28fd,0,[0x7ffff,0x79fff,0x247ff,0x233ff,0x1ffff,8191,6143,71])
def n297 : Stamp := (0x17fefff,0x1b27f32df03721320000000000000000000000000,0x19fb9d7595c079d24e6a5a4445d7e22302e27c763,0,[0x17fefff,0x79ffff,0x3ffdf,0x247ff,0x233ff,0x1ffff,71])
def n298 : Stamp := (0x79ffff,0x121b6342c2ece0000000000000000000000,0x115321d0ae9e22ecbce60e415ffd6ce689d,0,[0x79ffff,0x3ffdf,0x247ff,0x233ff,0x1ffff,6143,71])
def n299 : Stamp := (0x119ff5,0x5c3533a3bba2c940447e0000000000000000000,0x58396e408902eda3e252fec63b3f487a1d8f425,0,[0x119ff5,0xfff7f,0x247ff,0x1ffff,6143,61,71])
def n300 : Stamp := (0xfff7f,0x53b5056847baf8d0000000000000000000,0x501748007dbdf8d13d2c57e73ba0015571,0,[0xfff7f,0x8cffb,0x247ff,0x1ffff,6143,61,71])
def n301 : Stamp := (0x79fff,0x486fd089900000000000000000000,0x454eba8706da01d5c46c53c5dd703,0,[0x79fff,0x247ff,0x233ff,0x1ffff,8191,6143,71])
def n302 : Stamp := (0x8cffb,0x53b7a32560e600000000000000000,0x5019cdd0891f4a5d84be5625d230f,0,[0x8cffb,0x247ff,0x1ffff,8191,6143,61,71])
def n303 : Stamp := (0x7ffff,0x4bffce34000000000000000000000,0x48b752d6238e9460e14d577bcb703,0,[0x7ffff,0x247ff,0x233ff,0x1ffff,8191,6143,61,71])
def n304 : Stamp := (0x79ffff,0x3dad7f9840e097a9dde84e88da0c20145448d63e5400000000000000000000000000000,0x3b035e4d587c451263568d04f493867c19372e604d6b4dfdfc231768f0b0398c118c495,0,[0x79ffff,0x3fffdf,0x287df7,0x1ffefd,0x119ff5,0xffffd,6143])
def n305 : Stamp := (0x1ffefd,0xcc8f7f879fea851659eb64a8ba277f200000000000000000000000,0xc3b92e40b368a71ded8b635ec6125a7667e65387274ab5b5c61073,0,[0x1ffefd,0x119ff5,0xffffd,0x50fbf,0x1ffff,6143,61])
def n306 : Stamp := (0x17feff,0x996a1010dd3adc2729b97c8ae27790000000000000000000000000,0x92c962d7431523690a9a5c90fbb2123eab1104c54d3f7df23490d1,0,[0x17feff,0x119ff5,0xffffd,0xfff7f,0x50fbf,0x1ffff,61])
def n307 : Stamp := (0x119ff5,0x664b0549a42897434bfbc80000000000000000000000,0x61dfc1a4c0c89eadd244b2297cd77eb3cf3f2e3eea9b,0,[0x119ff5,0xfff7f,0x7ffff,0x50fbf,0x1ffff,6143,61])
def n308 : Stamp := (0xffffd,0x5cdcc66415537614527f280000000000000000000000,0x58d9cd816574d2ddfa166f5c9fc559ff2afeff0b3d13,0,[0xffffd,0xfff7f,0x8cffb,0x50fbf,0x1ffff,6143,61])
def n309 : Stamp := (0x8cffb,0x5cdfb8fd777f2800000000000000000000,0x58dcaa9d5eb18a2ac7d0fbfa128385d131,0,[0x8cffb,0x7ffff,0x50fbf,0x1ffff,8191,6143,61])
def n310 : Stamp := (0x1ffefd,0x587fae8bca986cfccf1d21100000000000000000000000000,0x54acef37ac8a62053bd3a6cbeb51cb9104e6abdf5d4ebf1ed,0,[0x1ffefd,0x8cffb,0x7ffff,0x79fff,0x50fbf,0x1ffff,6143])
def n311 : Stamp := (0x17feff,0x425f160a0544c774bb8c88000000000000000000000000000,0x3f810d59643c2b13864abb89facc64aa2789818be2255854f,0,[0x17feff,0xfff7f,0x8cffb,0x7ffff,0x79fff,0x50fbf,0x1ffff])
def n312 : Stamp := (0xfff7f,0x2c413c13d9ac417b3780000000000000000000000000,0x2a57ce5284310eefaecdc2375198a233e3474d78c9b1,0,[0xfff7f,0x8cffb,0x7ffff,0x79fff,0x50fbf,0x1ffff,6143])
def n313 : Stamp := (0x8cffb,0x2c429e28caf2991000000000000000000000000,0x2a5923c13476c5ed4a96eb981d130c9d78fcecf,0,[0x8cffb,0x7ffff,0x79fff,0x50fbf,0x1ffff,8191,6143])
def n314 : Stamp := (0x7ffff,0x505c0b589bc00000000000000000000000,0x4ce35fd4e583462c2540d87c25a14ec03d,0,[0x7ffff,0x79fff,0x50fbf,0x233ff,0x1ffff,8191,6143])
def n315 : Stamp := (0x79fff,0xa0b816b1378000000000000000000,0x99c6d2e2a562e104a6a245cc93fc3,0,[0x79fff,0x50fbf,0x233ff,0x1ffff,8191,6143])
def n316 : Stamp := (0xffffd,0x8be4d0f98e6b74c8b8bc000000000000000000000000,0x85d9c14486d0843791cf3b63ee78d5f3e08c16607853,0,[0xffffd,0xfff7f,0x8cffb,0x79fff,0x1ffff,6143,71,73])
def n317 : Stamp := (0x11bfff,0x59ae70a88f5721f76da7c693c000000000000000000000000,0x55ce9cb8ea308dadf5fcfb84eb1b2c8c64cecb7f8c51efacf,0,[0x11bfff,0x119ff5,0xffffd,0x3ffdf,0x1ffff,6143,61,73])
def n318 : Stamp := (0xffffd,0x49630d19ff2bc7c16d800000000000000000000,0x4637766952c9263999053abbfcd3719fcfc36cd,0,[0xffffd,0x8cffb,0x3ffdf,0x1ffff,6143,61,71,73])
def n319 : Stamp := (0x8cffb,0x4963164661f49400000000000000000000,0x46378393bb74d95f81c723115366b14311,0,[0x8cffb,0x7ffff,0x3ffdf,0x1ffff,6143,61,71,73])
def n320 : Stamp := (0x3fffdf,0x1aab01f6ff195b948d02f6c16d800000000000000000000000,0x198412a94709d2ad12e6691e872a97bb029ae2469313aa93d1,0,[0x3fffdf,0x287df7,0xffffd,0x3ffdf,0x233ff,6143,61])
def n321 : Stamp := (0x17feff,0x3f373262761164c0adf2800000000000000000000000,0x3c7c10356eae02492be04bb35a0ea34a6eae2a374e97,0,[0x17feff,0xffffd,0x50fbf,0x3ffdf,0x233ff,0x1ffff,61])
def n322 : Stamp := (0x8cffb,0x1737347febe4db01b0000000000000000000000,0x1636736037c7cf3c84fc02df7ced1b4508408af,0,[0x8cffb,0x7ffff,0x50fbf,0x3ffdf,0x1ffff,6143,61])
def n323 : Stamp := (0xffffdf,0x1512990f681b5e09a5508500000000000000000000000,0x14298af80a69e32213d46bc9a6f8e84713153dbbf89b7,0,[0xffffdf,0x7ffbd,0x50fbf,0x233ff,0x1ffff,6143,61])
def n324 : Stamp := (0x7ffff,0x15129bb1bb91957bd8000000000000000000000,0x14298d9165a9a13cf19d46eeed1db4d7e765129,0,[0x7ffff,0x7ffbd,0x50fbf,0x233ff,0x1ffff,6143,61])
def n325 : Stamp := (0x8cffb,0x2e6e68ffd7c9b603600000000000000000,0x2c6cec4e0d19601c35fb8c7e6b6a03f751,0,[0x8cffb,0x50fbf,0x3ffdf,0x1ffff,6143,61])
def n326 : Stamp := (0x7ffff,0x2a269321b4f94000000000000000000000,0x28546ce5db584f7d7cf584660f1227e7dd,0,[0x7ffff,0x50fbf,0x3ffdf,0x233ff,0x1ffff,6143,61])
def n327 : Stamp := (0xffffdf,0x9b318a3bee14c88f12293987b800000000000000000000000000000,0x947d2a54a8e0894377ec34096210f746acc6c60442625217ba6eb51,0,[0xffffdf,0x3fffdf,0x11bfff,0x8cffb,0x79fff,0x3ffdf,6143,73])
def n328 : Stamp := (0x247ffff,0x27e41713634ff66f1e898cbb9734c238000000000000000000000000000000,0x262ae9740c3ebb2886e3effee628a86a54e16dfee9dd41fd409563302be0d5,0,[0x247ffff,0x1fffef7,0xffffd,0x8cffb,0x79fff,0x3ffdf,6143,71])
def n329 : Stamp := (0x17fefff,0xd1ce12420873a571a4538ff8c5e0000000000000000000000000000,0xc8bdb69df8707c0ae96d49f64766367f6a01314f775347bd8753f93,0,[0x17fefff,0x3fffdf,0xffffd,0x8cffb,0x79fff,0x3ffdf,71,73])
def n330 : Stamp := (0x17fefff,0xe71c7cfbf1e61ef6e79d05e3cffd445400000000000000000000000000000,0xdd207e1c7f2e8b5560f238805b2294e71b13d7c56b5a977593ab90e789385,0,[0x17fefff,0xffffdf,0x3fffdf,0x119ff5,0x79fff,0x3ffdf,71,73])
def n331 : Stamp := (0xffffdf,0x9a1969b708e4737ebfb0ab49adbac00000000000000000000000000,0x937123d6c929f87eb73971df21af09fb9be50bcc08c49fdae3fbc7b,0,[0xffffdf,0x3fffdf,0x119ff5,0x79fff,0x3ffdf,6143,71,73])
def n332 : Stamp := (0xffffd,0x22f9343e639add322e2f000000000000000000000000,0x21766a0aba0d470ae088e46d42d10458f1e924dee933,0,[0xffffd,0x8cffb,0x79fff,0x3ffdf,0x1ffff,6143,71,73])
def n333 : Stamp := (0x119ff5,0x26867281c761d254b6eb000000000000000000000000,0x24dc60b7ba2db3416c1b95876a9884d6e065f66061bb,0,[0x119ff5,0x7ffff,0x79fff,0x3ffdf,0x1ffff,6143,71,73])
def n334 : Stamp := (0x17fefff,0x34d13e31d015591951231a7ae0000000000000000000000000000000,0x32891b0affff09d10ea5980c93fec3f050c16924ec113d190436cbf7,0,[0x17fefff,0xffffdf,0x11bfff,0x7ffbd,0x79fff,0x233ff,0x1ffff,73])
def n335 : Stamp := (0xffffdf,0x2337a11d414648fe9608520000000000000000000000000000,0x21b22434a39e503bcb21aea1bfdb979bc40e2e87ec7f08a409,0,[0xffffdf,0x11bfff,0x7ffbd,0x79fff,0x233ff,0x1ffff,6143,73])
def n336 : Stamp := (0x17fefff,0x2f9c29a3e33ae7c049233f8800000000000000000000000000,0x2d8d9daeb5145ea0e6db48528c9138961e6ba261aaa46244bb,0,[0x17fefff,0xffffd,0x7ffbd,0x79fff,0x233ff,0x1ffff,71,73])
def n337 : Stamp := (0xffffd,0x1fbec3b569b6576e8007800000000000000000000000,0x1e5fad2fefd5b29d4441711e9547c7c541afac696b45,0,[0xffffd,0x7ffbd,0x79fff,0x233ff,0x1ffff,6143,71,73])
def n338 : Stamp := (0x17feff,0x2f9c2f97692dd4e603c0000000000000000000000000,0x2d8da471a8c3df381b3e966e7325236de05bad999017,0,[0x17feff,0x7ffff,0x7ffbd,0x79fff,0x233ff,0x1ffff,71,73])
def n339 : Stamp := (0x8cffb,0x22f81815779ad667e81e0000000000000000000,0x21755c3fadfe9711beaf5fff2d4596a8318528d,0,[0x8cffb,0x7ffbd,0x79fff,0x1ffff,6143,71,73])
def n340 : Stamp := (0x7ffff,0x3f7f9b3745e00000000000000000000000,0x3cc162975c73c007f59945a10f17f1709d,0,[0x7ffff,0x79fff,0x3ffdf,0x233ff,0x1ffff,6143,71,73])
def n341 : Stamp := (0xffffdf,0x4d9644f19cd32e31cdc671d9ceb0290000000000000000000000000000000,0x4a3c307ec7e793e9847db2e16c5411e35fbfd7c728d3225a016894ce189cd,0,[0xffffdf,0x79ffff,0x3fffdf,0x11bfff,0x8cffb,0x7ffbd,6143,73])
def n342 : Stamp := (0x79ffff,0x4d964ea466a7bb06c5274a7eb800000000000000000000000000000,0x4a3c3a108b63b5e15eefc01e5417faba7711e12076d851abe3efbd3,0,[0x79ffff,0x3fffdf,0x11bfff,0x8cffb,0x7ffff,0x7ffbd,6143,73])
def n343 : Stamp := (0x7fffe7ff,0x1a38d77bbc499ad373e7c2d23ac6ddcecf5211758cc000000000000000000000000000000000,0x1916d61e8d448b8164ed5c1f4a8afd5ceabf2fcb12076a9dfc0c791e14f1681206937bbfdfbf,0,[0x7fffe7ff,0x5ffbfff,0x1fffef7,0x79ffff,0x8cffb,0x7ffbd,71,73])
def n344 : Stamp := (0x1e7fffbd,0xfe22e4ec14ae817ca7d0338c803e6322b70a40d39d661880000000000000000000000000000,0xf3283f7548ad76a909d5922f270de3772a66374a2a2489b96adf3fc3e9818271f7f15a3769d,0,[0x1e7fffbd,0x1fffef7,0xffffd,0x8cffb,0x7ffbd,6143,71,73])
def n345 : Stamp := (0x141a7497,0xa78202df2213e61105c52af0b97bba21b1d5c82403147a00000000000000000000000000000,0xa04570e46f47cbd4c7db363e35edde31253347e26148bd5b0e11ae6a4607435741d818edd37,0,[0x141a7497,0xf3fffdf,0x1fffef7,0xffffd,0x7ffbd,6143,71])
def n346 : Stamp := (0x5ffbfff,0x3471b8cccb399bc1b503d7952df9b43c706f78000000000000000000000000000000,0x322db5a610f3a57c9ac9603d8cb44596bbf32e0134956b1a6558bb7197b9937a0841,0,[0x5ffbfff,0x1fffef7,0x79ffff,0xffffd,0x8cffb,0x7ffbd,71,73])
def n347 : Stamp := (0x1fffef7,0x8bdfc0ca265b387c3d377688159ac71422000000000000000000000000000,0x85d4cd59b468cc9d8a20dc4454de4e38b1f2438e5a8825ac6176f589637bf,0,[0x1fffef7,0x79ffff,0xffffd,0x8cffb,0x7ffbd,6143,71,73])
def n348 : Stamp := (0x247ffff,0x9f8b8a2a86fdfa08aabfbb3e15308e0000000000000000000000000000000,0x98a708f9db862ea8704d5a98e9c3940bf5f16980d93cb43b466187cd74c87,0,[0x247ffff,0x79ffff,0x3fffdf,0xffffd,0x8cffb,0x7ffbd,6143,71])
def n349 : Stamp := (0x3fffdf,0x92c115f0f681ca1b2c7033bbc760000000000000000000000,0x8c6a0c4ad282881a285991b671e065f57bbb61ac589254c87,0,[0x3fffdf,0xffffd,0x8cffb,0x7ffbd,6143,61,71,73])
def n350 : Stamp := (0xffffdf,0x4d0a3932b05f3511036d7eec144d735da8000000000000000000000000000,0x49b63191b9a89a3bffe844775c82c9062b08777c6a72de2181a38828e0bcf,0,[0xffffdf,0x79ffff,0x3fffdf,0x119ff5,0x7ffbd,6143,71,73])
def n351 : Stamp := (0x79ffff,0x4d0a42d3f8b9b42839f2862a6512c00000000000000000000000000,0x49b63b123745f35c0447210487c45e867b37cd5e9bec103aefbb211,0,[0x79ffff,0x3fffdf,0x119ff5,0x7ffff,0x7ffbd,6143,71,73])
def n352 : Stamp := (0x3fffdf,0xa1a86aa7cf295875fbb15cace4e0000000000000000000000,0x9aac8e01de10b2d63468d8990de074a03a11af6a574ea4def,0,[0x3fffdf,0x119ff5,0x7ffff,0x7ffbd,6143,61,71,73])
def n353 : Stamp := (0x11bfff,0x28b3a68619e694d544ba000000000000000000000000,0x26f18298e440af926a7220a70a794d34b7bef9234d73,0,[0x11bfff,0x8cffb,0x7ffff,0x7ffbd,0x1ffff,6143,61,73])
def n354 : Stamp := (0x119ff5,0x286a2edf0b39dbba6cc98d9000000000000000000000,0x26ab3770c01a4fc31e3ad1bc979d5b55319c596f33f1,0,[0x119ff5,0x7ffff,0x7ffbd,0x1ffff,6143,61,71,73])
def n355 : Stamp := (0xffffd,0x24b057d4698aa74c1ec21c5000000000000000000000,0x231a952c698b88727c716c981876861a7c148065a859,0,[0xffffd,0x8cffb,0x7ffbd,0x1ffff,6143,61,71,73])
def n356 : Stamp := (0xffffd,0x429ce202f700b7768ec00000000000000000000,0x3fbc34d134be79848e5ff3728755e74cda874bb,0,[0xffffd,0x7ffbd,0x233ff,0x1ffff,6143,61,71,73])
def n357 : Stamp := (0x8cffb,0x24b05c6a7517f5ef1d800000000000000000000,0x231a9bc166bfcbb672a3a216c6dacb63823728d,0,[0x8cffb,0x7ffff,0x7ffbd,0x1ffff,6143,61,71,73])
def n358 : Stamp := (0x7ffff,0x429cea56944b8a00000000000000000000,0x3fbc40c480e351af2db0cc03ad9697d917,0,[0x7ffff,0x7ffbd,0x233ff,0x1ffff,6143,61,71,73])
def n359 : Stamp := (0x50fbf,0x544d264369f280000000000000000,0x50a8e3e0d32cb96091171aef01823,0,[0x50fbf,0x3ffdf,0x233ff,0x1ffff,6143,61])
def n360 : Stamp := (0x79fff,0x7eff366e8bc000000000000000000,0x7982d45f1373627e5782563268f63,0,[0x79fff,0x3ffdf,0x233ff,0x1ffff,6143,71,73])
def n361 : Stamp := (0x7ffff,0x853e1fedb00000000000000000000,0x7f7cad3d2ca6f954c3877d9616f63,0,[0x7ffff,0x3ffdf,0x233ff,0x1ffff,6143,61,71,73])
def n362 : Stamp := (0x7ffbd,0x8539d4ad289714000000000000000,0x7f78917813f5a5dd101d3a0b026e9,0,[0x7ffbd,0x233ff,0x1ffff,6143,61,71,73])
def n363 : Stamp := (0x79fff,0x1fc0cba200000000000000000,0x1e61afbdaeb9ba1bd546350fd,0,[0x79fff,0x233ff,0x1ffff,8191,6143,71,73])
def n364 : Stamp := (0x3ffdf,0x10a7c3fdb6000000000000000,0xfef97a59889923bcab86909d,0,[0x3ffdf,0x233ff,0x1ffff,6143,61,71,73])
def n365 : Stamp := (0x43abf,0x119cf0f3dc000000000000000,0x10da2db4fbe5aed416b0a613d,0,[0x43abf,0x233ff,0x1ffff,8191,6143,73])
def n366 : Stamp := (0x247ff,0x97ff9c680000000000000000,0x916eb7da1e186c84d02b48fd,0,[0x247ff,0x233ff,0x1ffff,8191,6143,61,71])
def n367 : Stamp := (0x50fbf,0x1513f2306c000000000000000,0x142adf59e770e3bb7b107e03d,0,[0x50fbf,0x233ff,0x1ffff,8191,6143,61])
def n368 : Stamp := (0x5997d,0x62a02c03a28248000000000000000,0x5e5d87785367e32e19bb9ec61adc9,0,[0x5997d,0x353ff,0x1ffff,8191,6143,73])
def n369 : Stamp := (0xffffd,0x4afcc01f73f7bdd7d61066c000000000000000000000,0x47bf7819ee8f3a1d3c31e1324cc05af03e1c7b7d6665,1,[0xffffd,0xfff7f,0x5997d,0x50fbf,0x1ffff,6143])
def n370 : Stamp := (0xbffff,0x383f591a12ae4d1000000000000000000000000,0x35d151960b243a42074c8d4858093c1ffbd8409,0,[0xbffff,0x7ffff,0x5997d,0x50fbf,0x1ffff,8191,6143])
def n371 : Stamp := (0x7ffff,0x4aff217818e866c0000000000000000000,0x47c1c81834dcfcbfc9760d2a4bcfd67bf7,1,[0x7ffff,0x5997d,0x50fbf,0x1ffff,8191,6143])
def n372 : Stamp := (0x7ffff,0xd64ac8ec4a0000000000000000000,0xcd092e4655a7be73831f3a2178583,1,[0x7ffff,0x50fbf,0x2ccbf,0x1ffff,8191,6143])
def n373 : Stamp := (0x5997d,0x707eb234255c9a200000000000000,0x6ba2b281fdf1b860d5693f809cb79,0,[0x5997d,0x3cbcf,0x1ffff,8191,6143])
def n374 : Stamp := (0xffffd,0x3590fef35ff2bbeb12800000000000000000000,0x33409b1287181fd43e2c04992b2c85a0ec4a1a9,1,[0xffffd,0x50fbf,0x3ffdf,0x2ccbf,0x1ffff,6143])
def n375 : Stamp := (0xffffdf,0xbdc5e25618f042d04c277907891f85b000000000000000000000000,0xb59312add020b079966c40cfe60fcefdc0011a87efab6fbfe4a1f4f,1,[0xffffdf,0x3fffdf,0x287df7,0x5997d,0x3ffdf,6143])
def n376 : Stamp := (0x3fffdf,0xbdc5fa0ed8321dd68fe24b03d280000000000000000000000,0xb5932a15c88d7f53d3d60f1e7e02bd3c1a65d9ef10c340e91,1,[0x3fffdf,0x287df7,0x7ffff,0x5997d,0x3ffdf,6143])
def n377 : Stamp := (0x50fbed,0xf022f6ccf5c438b5b4a7eaa87668000000000000000000000,0xe5c328a1e0eb8cbd95a28c05e94996355eecee90e095ccc63,1,[0x50fbed,0x7ffff,0x5997d,0x3ffdf,0x1ffff,6143])
def n378 : Stamp := (0x17feff,0x1c1d9f9c7ef2a7304dccd80000000000000000000000,0x1ae6acecb2818cdec5f5d9fa4805279b1d57209cd1d7,1,[0x17feff,0x7ffff,0x5997d,0x50fbf,0x3ffdf,0x1ffff])
def n379 : Stamp := (0x7ffff,0x12bf325fc349e7df32800000000000000000000,0x11efde06608552282911f3c717ccb9425360529,1,[0x7ffff,0x5997d,0x50fbf,0x3ffdf,0x1ffff,6143])
def n380 : Stamp := (0x287df7,0x43c5ed04edafb52b08aa1fffe028000000000000000000000,0x40d862a9970a56ccfdee6ca716852213c3005af202569bf13,1,[0x287df7,0xffffd,0x7ffbd,0x2ccbf,0x1ffff,6143])
def n381 : Stamp := (0x17feff,0x2829cc506fc4f463dee9d80000000000000000000000,0x266d9e033ecc048b5c990fda6354d635c3c612d37c97,1,[0x17feff,0x7ffff,0x7ffbd,0x50fbf,0x2ccbf,0x1ffff])
def n382 : Stamp := (0x10cc79,0x1c1de391958dcb1c3655ef1000000000000000000000,0x1ae6eee82b0ef2dd8891538590d2d8de2b1e3e4227a1,0,[0x10cc79,0x7ffff,0x7ffbd,0x50fbf,0x1ffff,6143])
def n383 : Stamp := (0x7ffff,0x1ac7a5dc8909034d62800000000000000000000,0x199f7bb8a16118774e639ca6efb42af7cea1a69,1,[0x7ffff,0x7ffbd,0x50fbf,0x2ccbf,0x1ffff,6143])
def n384 : Stamp := (0x5997d,0x257e64bf8693cfbe650000000000000000,0x23dfc088b91bbb73c99260c07bb181fad7,1,[0x5997d,0x50fbf,0x3ffdf,0x1ffff,6143])
def n385 : Stamp := (0x7ffff,0x359105a580a76c00000000000000000000,0x3340a4aea5f8def2e7f99017f63103ca1d,1,[0x7ffff,0x50fbf,0x3ffdf,0x2ccbf,0x1ffff,6143])
def n386 : Stamp := (0x3fffdff,0x127ca388522858de86f40bb852c2480000000000000000000000000000000,0x11b02e70bb31e9f4be4a7c2601c6a8363d3d74ef97d07855b85db83c581bb,0,[0x3fffdff,0x17feff,0x11bfff,0xffffd,0xbffff,0x5997d,0x3ffdf,73])
def n387 : Stamp := (0xbffff,0x2c721194d96ae88800000000000000000000000,0x2a868b8f6cf75627cc6724d4728544927cedae9,0,[0xbffff,0x7ffff,0x5997d,0x3ffdf,0x1ffff,6143,71,73])
def n388 : Stamp := (0xffffdf,0xc52b202b357ccb671302191f6b668d374000000000000000000000000000,0xbca685e51ec117f549d5374a41355a135766944c0dd5b48bb871de5470bb,1,[0xffffdf,0x3fffdf,0x17feff,0x11bfff,0x7ffbd,0x5997d,73])
def n389 : Stamp := (0x2ffff9,0x93e0a210b925f52048d1b7406c2d20000000000000000000000000,0x8d7d2afb43b82f7133e8c1d221910f8d2f35a8cac99b5cca72d623,0,[0x2ffff9,0x17feff,0x11bfff,0x7ffbd,0x5997d,0x1ffff,73])
def n390 : Stamp := (0x17feff,0x314ae6d99a928507be3c34dd0000000000000000000000000,0x2f29bfdf2d389bbdfd594ae310c6ccf6b84b3323e553b05fb,1,[0x17feff,0x11bfff,0x7ffff,0x7ffbd,0x5997d,0x1ffff,73])
def n391 : Stamp := (0x7fffffff,0x314aaf5916a7c976d386ed76679423ea47f0448c0000000000000000000000000000000000000,0x2f2989b38a5b4ed68d9ef08bd353e2c78988b5e40a6591badaa2ee0258831aba13f8c35576a79,1,[0x7fffffff,0x1fffeff7,0x5ffbfff,0x11bfff,0xffffd,0x7ffbd,0x5997d,73])
def n392 : Stamp := (0x287dfdb7,0x7cbf19fb2cf9c288cc0eaf47a5d64b7484fd67d800000000000000000000000000000,0x775b74711bb2de9f6a578c57ea74d5cee3339f3cac58a0955613adf970dfedf5f0747,1,[0x287dfdb7,0x5ffbfff,0x3fffdff,0xffffd,0x7ffbd,0x5997d])
def n393 : Stamp := (0x5ffbfff,0x314ac80acd5f32d9c4c08647dad9a34dd00000000000000000000000000000,0x2f29a155fd0ec0f4eb9c6fb90d273f77fee528c7a77b7cca790ba5457642f1,1,[0x5ffbfff,0x3fffdff,0x11bfff,0xffffd,0x7ffbd,0x5997d,73])
def n394 : Stamp := (0x2ccbe7f,0x5c053ca5f16bd2c9f074d971bcbce90000000000000000000000000,0x580b86fe2a1f4b0c18d24c75df0749e61a64ec34cc480e94817358f,1,[0x2ccbe7f,0x11bfff,0xffffd,0x7ffbd,0x1ffff,6143,73])
def n395 : Stamp := (0x17feff,0x2c6ec353259a6db591ac62544228000000000000000000000,0x2a835ba9111a7012f46b22d941b98389f374c9bc7ae76d1f1,1,[0x17feff,0xffffd,0x7ffbd,0x5997d,0x1ffff,71,73])
def n396 : Stamp := (0x11bfff,0x20ddf45fad216d32d5db11d9ba00000000000000000000000,0x1f72756e8fa9c49183af5461b413b989840930f0f3e7820f1,1,[0x11bfff,0xffffd,0x7ffbd,0x5997d,0x1ffff,6143,73])
def n397 : Stamp := (0x7ffff,0x1da06c9a859499e401140000000000000000000,0x1c58c74d235fdbfd8ee659e0f0dec26179f4afb,1,[0x7ffff,0x7ffbd,0x5997d,0x1ffff,6143,71,73])
def n398 : Stamp := (0x7ffbd,0xa94ed39c0e3ffec00000000000000,0xa1fe9ddedcb98e069f550e499a029,1,[0x7ffbd,0x2ccbf,0x1ffff,6143,71,73])
def n399 : Stamp := (0x5997d,0x76858437991d16c00000000000000,0x7166e11e904b86cc365224202dae9,1,[0x5997d,0x3ffdf,0x1ffff,6143,71,73])
def n400 : Stamp := (0x50fbf,0x6b220b4b014ed8000000000000000,0x6681562d76b76cbcbd8ab7e1435e3,1,[0x50fbf,0x3ffdf,0x2ccbf,0x1ffff,6143])
def n401 : Stamp := (0x7ffff,0x282cc43c207d9100000000000000000000,0x2670784ed7c18ddf8f015e057bbc3cf635,0,[0x7ffff,0x50fbf,0x2ffe7,0x2ccbf,0x1ffff,6143])
def n402 : Stamp := (0x3fffdff,0x127ca388522858de86f40bb852c24800000000000000000000000000,0x11b02e70af0864ad44a1166b3d838547b52f462d704359292211311d,0,[0x3fffdff,0x17feff,0x11bfff,0xffffd,0x5997d,0x2ffe7,73])
def n403 : Stamp := (0x2ffe6f,0x93e6bf5ae9c0977424e5ad237c00000000000000000000000,0x8d8307990c9a621eeef6316816d7697f93f388e52021a5893,0,[0x2ffe6f,0x11bfff,0xffffd,0x5997d,0x1ffff,6143,73])
def n404 : Stamp := (0x7ffff,0x2c721194d96ae888000000000000000000,0x2a868b8f4fb9e28a8223438a38f7d1335f,0,[0x7ffff,0x5997d,0x2ffe7,0x1ffff,6143,71,73])
def n405 : Stamp := (0x2ffe7,0xfdfe6cdd1780000000000000,0xf305cbde5bacc4072c7b08f5,0,[0x2ffe7,0x2ccbf,0x1ffff,6143,71,73])
def n406 : Stamp := (0x5997d,0x1da24e20574a0000000000000,0x1c5aa2335e3aab171112d5e37,1,[0x5997d,0x1ffff,8191,6143,71,73])
def n407 : Stamp := (0x353ff,0x119cf0f3dc000000000000000,0x10da2e420d6d0890829ef773d,0,[0x353ff,0x2ccbf,0x1ffff,8191,6143,73])
def n408 : Stamp := (0x3cbcf,0x141702d626f00000000000000,0x1338dd79a1985a36ce461faad,0,[0x3cbcf,0x2ccbf,0x1ffff,8191,6143])
def n409 : Stamp := (0x7ffff,0x2a5664d800000000000000000,0x288243d27ae22974f222e7b3d,1,[0x7ffff,0x2ccbf,0x1ffff,8191,6143,71,73])
def n410 : Stamp := (0x3ffdf,0x152a89126ca00000000000000,0x14407d57f557d880891f1e2dd,1,[0x3ffdf,0x2ccbf,0x1ffff,6143,71,73])
def n411 : Stamp := (0x8b27f,0x20e005eb9860000000000000000000,0x1f748501d225f663a2984382af03e3,1,[0x8b27f,0x7ffff,0x3ffdf,0x1ffff,6143,47,71])
def n412 : Stamp := (0xffffd,0x358f4507289ae458842ca7600000000000000000000000000,0x333ef50e1b0995dc37e4b60cf28ad63dfedfd5847a47ecf7b,1,[0xffffd,0xbbfff,0x7ffbd,0x79fff,0x50fbf,0x1ffff,6143])
def n413 : Stamp := (0xbbfff,0x358f4bb91212069ac500000000000000000000000000,0x333efea9eac971e1fd3f1588c6947b79d606ada5bad7,1,[0xbbfff,0x7ffff,0x7ffbd,0x79fff,0x50fbf,0x1ffff,6143])
def n414 : Stamp := (0x7ffbd,0x91dd66bc1b6d01a5800000000000000000,0x8b9070d543f091855a702803d547bbfad7,1,[0x7ffbd,0x79fff,0x50fbf,0x1ffff,6143,47])
def n415 : Stamp := (0x5b7ff,0xdad327682e3f00000000000000000,0xd15f7998a5d7dec59f60c43a50c23,0,[0x5b7ff,0x50fbf,0x3ffdf,0x1ffff,6143,47])
def n416 : Stamp := (0x79fff,0x123c4348ae85400000000000000000,0x1172a03aa66943e243d4fd18425423,1,[0x79fff,0x50fbf,0x3ffdf,0x1ffff,6143,47])
def n417 : Stamp := (0x7ffbd,0x13213ba3295e089c00000000000000,0x124db4ded0e4a3fd1d2bb5239ca529,1,[0x7ffbd,0x50fbf,0x1ffff,6143,47,61])
def n418 : Stamp := (0x7ffbd,0x1cd1809d493bea0000000000000000,0x1b92da4b97ed75e39caffcfa48dae9,1,[0x7ffbd,0x79fff,0x1ffff,6143,47,71,73])
def n419 : Stamp := (0x287df7,0x32d471c3b243c7e0467f97ffe81e00000000000000000000000000,0x30a249f39e267d97c21d30e319036877c7e4bd40072c943327b6ad,0,[0x287df7,0xffffd,0x7ffbd,0x79fff,0x467ff,0x1ffff,6143])
def n420 : Stamp := (0x79fff,0x5059887840fb2200000000000000000000,0x4ce1008fcd052cb3b700375de72a77e3dd,0,[0x79fff,0x50fbf,0x467ff,0x3ffdf,0x1ffff,6143])
def n421 : Stamp := (0x50fbf,0xa89a4c86d3e500000000000000000,0xa151ec5e42b6b2175c9a99812fc23,0,[0x50fbf,0x467ff,0x3ffdf,0x1ffff,6143,61])
def n422 : Stamp := (0x8b27f,0x106f7b59b3c42b740000000000000000000,0xfb9bec8fc1b5b32d98ae8e3bcceb49fb97,1,[0x8b27f,0x7ffff,0x7ffbd,0x1ffff,6143,47,71])
def n423 : Stamp := (0x7ffff,0x1e3c54943c0c800000000000000000,0x1cee0296053542acae76af6c317ae9,1,[0x7ffff,0x7ffbd,0x1ffff,6143,47,61,71,73])
def n424 : Stamp := (0x43abf,0x1ff972786da00000000000000,0x1e97e72b8ce7674ffcb396cdd,1,[0x43abf,0x3ffdf,0x1ffff,6143,47,73])
def n425 : Stamp := (0x467ff,0x214f87fb6c000000000000000,0x1fdf3686ef346e4d4ea9cac9d,0,[0x467ff,0x3ffdf,0x1ffff,6143,61,71,73])
def n426 : Stamp := (0x7ffff,0x3c7a9c1c00000000000000000,0x39dde9ce908c7ff20c788749d,1,[0x7ffff,0x3ffdf,0x1ffff,6143,47,61,71,73])
def n427 : Stamp := (0x79fff,0x39a4dccab0000000000000000,0x3727828214dc5a7caf343549d,1,[0x79fff,0x3ffdf,0x1ffff,6143,47,71,73])
def n428 : Stamp := (0x7ffbd,0x3c78a92878190000000000000,0x39dc0c678bf776d84bc868517,1,[0x7ffbd,0x1ffff,6143,47,61,71,73])
def n429 : Stamp := (0x5b7ff,0x2b3ba59804000000000000000,0x295da012a01cf1681518e9c9d,0,[0x5b7ff,0x3ffdf,0x1ffff,6143,47,71,73])
def n430 : Stamp := (0x50fbf,0x1cb2c637a1580000000000000,0x1b7572fc12d97b789837da9f5,0,[0x50fbf,0x2ffe7,0x1ffff,6143,47,61])
def n431 : Stamp := (0x233ff,0x42a12500000000000000,0x3fc06c89e197ce138f03,0,[0x233ff,0x1ffff,8191,6143,61,71,73])
def n432 : Stamp := (0x467ff,0x85424a00000000000000,0x7f80f603aa6ff750f303,0,[0x467ff,0x1ffff,8191,6143,61,71,73])
def n433 : Stamp := (0x7ffff,0xf1f20000000000000000,0xe77f1d12f20e4cbe2b03,1,[0x7ffff,0x1ffff,8191,6143,47,61,71,73])
def n434 : Stamp := (0x2ffe7,0x5ab7ea2a000000000000,0x56cce2537c3497e1334b,0,[0x2ffe7,0x1ffff,6143,47,61,71,73])
def n435 : Stamp := (0x3ffdf,0x78f53838000000000000,0x73bbe2149d5b938f8b63,1,[0x3ffdf,0x1ffff,6143,47,61,71,73])
def n436 : Stamp := (0x353ff,0x64a72d00000000000000,0x604e50b24826ddb02f03,0,[0x353ff,0x1ffff,8191,6143,47,61,73])
def n437 : Stamp := (0x50fbf,0x99139470000000000000,0x927729cc162ca0a1bbc3,1,[0x50fbf,0x1ffff,8191,6143,47,61])
def n438 : Stamp := (0x43abf,0x7fe9c930000000000000,0x7a638e638a52d26b3ac3,1,[0x43abf,0x1ffff,8191,6143,47,73])
def n439 : Stamp := (0x247ff,0x44fe0200000000000000,0x42032a9ae8b712b75303,1,[0x247ff,0x1ffff,8191,6143,47,61,71])
def n440 : Stamp := (0x2ccbf,0x54acc9b0000000000000,0x510491c587fd03e984c3,1,[0x2ccbf,0x1ffff,8191,6143,71,73])
def n441 : Stamp := (0x3cbcf,0x72ceaf54000000000000,0x6dd9581d16d161aed793,0,[0x3cbcf,0x1ffff,8191,6143,47,61])
def n442 : Stamp := (0x5997d,0x87304acf6aa52df30000000000000,0x815960c01c66ebcea076e647152e9,1,[0x5997d,0x3ffdf,0x247ff,6143,71])
def n443 : Stamp := (0x353ff,0x141702d626f00000000000000,0x1338ddf2af28aea2a80664f3d,0,[0x353ff,0x2ccbf,0x247ff,8191,6143])
def n444 : Stamp := (0x3ffdf,0x1824845903e68000000000000,0x17199064dd5ea6f603a23badd,1,[0x3ffdf,0x2ccbf,0x247ff,6143,71])
def n445 : Stamp := (0x5997d,0x21cd211ce3906800000000000,0x20576300f7e1b7f9d5eade637,1,[0x5997d,0x247ff,8191,6143,71])
def n446 : Stamp := (0x7ffbd,0x20def6b3678856e800000000000000,0x1f7382ee8d9c554f0e6e756cb752e9,1,[0x7ffbd,0x79fff,0x247ff,6143,47,71])
def n447 : Stamp := (0x43abf,0x247886915d0a8000000000000,0x22e545d45c0c5969b549b44dd,1,[0x43abf,0x3ffdf,0x247ff,6143,47])
def n448 : Stamp := (0x79fff,0x41c00bd730c00000000000000,0x3ee914bd28e8e13c7b3772c9d,1,[0x79fff,0x3ffdf,0x247ff,6143,47,71])
def n449 : Stamp := (0x7ffbd,0x44f9a0f228fc8400000000000,0x41ff0237968e48da1f7180d17,1,[0x7ffbd,0x247ff,6143,47,61,71])
def n450 : Stamp := (0x5b7ff,0x315008e164900000000000000,0x2f2ecd7dd5569df78e582749d,0,[0x5b7ff,0x3ffdf,0x247ff,6143,47,71])
def n451 : Stamp := (0x2ccbf,0x6095160cc00000000000,0x5c693bf7a435a692acc3,1,[0x2ccbf,0x247ff,8191,6143,71])
def n452 : Stamp := (0x3ffdf,0x89f7b41fe00000000000,0x84025602bd73845bb363,1,[0x3ffdf,0x247ff,6143,47,61,71])
def n453 : Stamp := (0x353ff,0x72ceaf54000000000000,0x6dd95ad0df5ba0775703,0,[0x353ff,0x247ff,8191,6143,47,61])
def n454 : Stamp := (0x79fff,0x1070867a0000000000000,0xfbac6f43398e1fc67303,1,[0x79fff,0x247ff,8191,6143,47,71])
def n455 : Stamp := (0x2ffe7,0x6779c717e80000000000,0x6301b841a4a311741b4b,0,[0x2ffe7,0x247ff,6143,47,61,71])
def n456 : Stamp := (0x43abf,0x91e6a97ac00000000000,0x8b9997048e16f9e462c3,1,[0x43abf,0x247ff,8191,6143,47])
def n457 : Stamp := (0x7ffff,0x62a011c2c92000000000000000000,0x5e5d6001287a0db8bfd420661f1fb,0,[0x7ffff,0x3ffdf,0x1ffff,0x1a177,6143,47,71])
def n458 : Stamp := (0x7ffff,0x18a8c9b700000000000000000,0x17981aa726017cfa77075e165,0,[0x7ffff,0x1ffff,0x1a177,8191,6143,47,71])
def n459 : Stamp := (0x1ffff,0x3151936e000000000000,0x2f303b34536984621e9b,0,[0x1ffff,0x1a177,8191,6143,47,71])
def n460 : Stamp := (0x7ffbd,0x97f5f695824c52d00000000000000,0x91658ee37579e1f2446bf05be9ee9,0,[0x7ffbd,0x247ff,0x233ff,6143,61,71])
def n461 : Stamp := (0x3ffdf,0x12ff5b8d63980000000000000,0x122d4a17bb35fc22682da689d,0,[0x3ffdf,0x247ff,0x233ff,6143,61,71])
def n462 : Stamp := (0x79fff,0x2437e844c8000000000000000,0x22a76e973ab89e473159c28fd,0,[0x79fff,0x247ff,0x233ff,8191,6143,71])
def n463 : Stamp := (0x7ffff,0x25ffe71a00000000000000000,0x245bbb98ef93c1fa51a3d48fd,0,[0x7ffff,0x247ff,0x233ff,8191,6143,61,71])
def n464 : Stamp := (0x50fbf,0x2a269321b4f94000000000000,0x2854861aaca3b302220c9e7dd,0,[0x50fbf,0x3ffdf,0x233ff,6143,61])
def n465 : Stamp := (0x7ffbd,0x429cea56944b8a00000000000,0x3fbc689a3e47f2128117dd917,0,[0x7ffbd,0x233ff,6143,61,71,73])
def n466 : Stamp := (0x79fff,0x3f7f9b3745e00000000000000,0x3cc188904e01d84017e13709d,0,[0x79fff,0x3ffdf,0x233ff,6143,71,73])
def n467 : Stamp := (0x3ffdf,0x853e1fedb00000000000,0x7f7cfceb42c2333f6f63,0,[0x3ffdf,0x233ff,6143,61,71,73])
def n468 : Stamp := (0x247ff,0x4bffce34000000000000,0x48b78048cf309ddab703,0,[0x247ff,0x233ff,8191,6143,61,71])
def n469 : Stamp := (0x7ffff,0x10a849400000000000000,0xff0211c858fe74018f03,0,[0x7ffff,0x233ff,8191,6143,61,71,73])
def n470 : Stamp := (0xd08f7,0xae94e22b9c937b00000000000000000000,0xa70a3a5eb878e7e6a1d74bcca7bccc79c5,1,[0xd08f7,0x8b27f,0x7ffff,0x1ffff,8191,6143])
def n471 : Stamp := (0xbffff,0xa0b816b137800000000000000000000000,0x99c6bb23988d80c0b9b9d6faa3b3563fdd,0,[0xbffff,0x8b27f,0x7ffff,0x1ffff,0x1a11f,8191,6143])
def n472 : Stamp := (0xd08f7,0x1412ba6666be000000000000000000,0x1334c0a7ceeb36a6d0f90e84c469bb,1,[0xd08f7,0x7ffff,0x1ffff,8191,6143,61,73])
def n473 : Stamp := (0x8b27f,0xd64ac8ec4a0000000000000000000,0xcd090a9ae19ee9238b1014e4dc023,1,[0x8b27f,0x7ffff,0x1ffff,0x1a11f,8191,6143])
def n474 : Stamp := (0x2dbfffff,0x1e2051c6f67d28d378000000000000000000000000,0x1cd322966462be37ff793bfb276d9e83917e460423,0,[0x2dbfffff,0x17feff,0xfff7f,0x247ff,0x1ffff,0x1a11f])
def n475 : Stamp := (0xdaff9ff,0x896e9ff2b4514f7d9447f641c27308800000000000000000000000000000,0x837eae24e7c93c4265d40a6dc20a8e657f5fa43178551130ca5cb438b197,0,[0xdaff9ff,0x5ffbfff,0x3fffdff,0x79ffff,0x1ffefd,0x1a11f])
def n476 : Stamp := (0x5ffbfff,0xa0a6ff0e6929bf9f407485c294000000000000000000000000000,0x99b63eeac9f5baa504e24b7bd1d0e6117939f2d7fedae0be4d869,1,[0x5ffbfff,0x3fffdff,0x79ffff,0x1ffefd,0x247ff,0x1a11f])
def n477 : Stamp := (0x79ffff,0x6b1eab8886421d74528000000000000000000000,0x667df7ee67f79fbfe887e59524456f5f043dc669,1,[0x79ffff,0x1ffefd,0x247ff,0x1ffff,0x1a11f,6143])
def n478 : Stamp := (0x17feff,0xa8934618f8f18120000000000000000000,0xa14ae5ec8a172c2a2d1fa749314079fbdd,1,[0x17feff,0xfff7f,0x247ff,0x1ffff,0x1a11f,61])
def n479 : Stamp := (0x3fffdf,0x1c19a95ef24599024000000000000000000,0x1ae2e30891129a503e2a405a9649d36fa7d,1,[0x3fffdf,0xfff7f,0x247ff,0x1a11f,6143,61])
def n480 : Stamp := (0x79ffff,0xae948ae12b7dacb6428000000000000000000000,0xa709c1bbe72c42ba4f0a7dff18e0c7fc6906091b,1,[0x79ffff,0x3fffdf,0xd08f7,0x247ff,8191,6143])
def n481 : Stamp := (0xfff7f,0x7066ddaf37ee00000000000000000,0x6b8bc3965523ed277ef15edece123,1,[0xfff7f,0x247ff,0x1ffff,0x1a11f,6143,61])
def n482 : Stamp := (0xdaffedb,0x1765916c7a1515ccd129d04f4822bf4e2000000000000000000000000000000,0x1662cf2eb4b42b9b27b0ec620727617380125ff108fd0474e6026f370d93e15,0,[0xdaffedb,0x3cfff7f,0xffffd,0xfff7f,0xd08f7,0x1ffff,6143])
def n483 : Stamp := (0xffffd,0x72c77547db4d9a13498e90000000000000000000000000000,0x6dd20c0f832c9c118bb335a5d54a22b309b391631ac7a35b1,0,[0xffffd,0xfff7f,0xd08f7,0xbffff,0x79fff,0x1ffff,6143,73])
def n484 : Stamp := (0x17feff,0xac2418f8f795d136074800000000000000000000000000000,0xa4b44cfb3178d8646f45d167497adfdccb2af45866b42a23b,0,[0x17feff,0xfff7f,0xd08f7,0xbffff,0x7ffff,0x79fff,0x1ffff,73])
def n485 : Stamp := (0xd08f7,0x72cb19f99b8e900000000000000000000000000,0x6dd59630f43698c7f6f66220347d5d669ce89bb,0,[0xd08f7,0xbffff,0x7ffff,0x79fff,0x1ffff,8191,6143,73])
def n486 : Stamp := (0x1ffefd,0x1cafc3edaec4a13662a5c589d339180000000000000000000000000,0x1b7281200d14b758354103d3015b14b85672464d661d946a70d9aed,1,[0x1ffefd,0x17feff,0xffffd,0xd08f7,0x79fff,0x1ffff,73])
def n487 : Stamp := (0xfff7f,0x990a04d6650244ba00000000000000000000000,0x926d8d125826bc6d99415b6d196b5fb8c27673b,1,[0xfff7f,0xd08f7,0x7ffff,0x79fff,0x1ffff,6143,73])
def n488 : Stamp := (0xfff7f,0xbbd98083840c0000000000000000000000,0xb3bc1dfa367c1a2d25a4678908187e26dd,1,[0xfff7f,0x7ffff,0x79fff,0x1ffff,0x1a11f,6143,73])
def n489 : Stamp := (0x7ffff,0xbbdf5f7e800000000000000000000,0xb3c1c7448d14cba4cf8530aae07a3,1,[0x7ffff,0x79fff,0x1ffff,0x1a11f,8191,6143,73])
def n490 : Stamp := (0x17feff,0xac2418f8f795d1360748000000000000000000000000,0xa4b45381a2a28ebcfe0d5ffd74937ccdc9c1c1b8e5c5,0,[0x17feff,0xfff7f,0xd08f7,0x7ffff,0x5b7ff,0x1ffff,73])
def n491 : Stamp := (0xd08f7,0x72cb19f99b8e9000000000000000000000,0x6dd59a8ae6a9519ec4697a0e34b7e0fe45,0,[0xd08f7,0x7ffff,0x5b7ff,0x1ffff,8191,6143,73])
def n492 : Stamp := (0xffffdf,0x3c3645eaf0f226dbf43a0000000000000000000000000,0x399c5a639b5f5312d49ec6cfcee53e845455a0daa3b85,0,[0xffffdf,0xd08f7,0xbffff,0x3ffdf,0x1ffff,6143,61,73])
def n493 : Stamp := (0x3fffdf,0x127a11e124ab3825d75e8000000000000000000000000,0x11adb94b5286cd588be9eaf240be5bbb0c9f9aa3bead7,0,[0x3fffdf,0xffffd,0xbffff,0x3ffdf,0x1a11f,6143,61,73])
def n494 : Stamp := (0xd08f7,0x3c364d71baa05e3000000000000000000000000,0x399c61d0c3fb3c563765e3f3f147b09e921a11b,0,[0xd08f7,0xbffff,0x7ffff,0x3ffdf,0x1ffff,6143,61,73])
def n495 : Stamp := (0x2ffff9,0x1693695f02af0ac9e025ef18000000000000000000000,0x1599bbfcb4c1b1995ec0f04efc9ba0f092599fa98db43,0,[0x2ffff9,0x17feff,0xd08f7,0x3ffdf,0x1ffff,61,73])
def n496 : Stamp := (0x1fffef7,0x1cb08e1aace39e252104951e6e4d33b5fd00000000000000000000000000000,0x1b73423df386eeb12fbe230c35e0e64c4e1dea32ecbfb7c8bf8d009500ab9f9,1,[0x1fffef7,0x17fefff,0x79ffff,0xffffd,0xd08f7,0x3ffdf,73])
def n497 : Stamp := (0x5ffbfff,0x105cb10b3699d0312cd49d0b5ae8077dca4a0000000000000000000000000000000000,0xfa7bbc84c43cc27506cf7218a106d196d0032f66576c342bc95994ca46f21389e9607,1,[0x5ffbfff,0x247ffff,0x1fffef7,0x79ffff,0xffffd,0xd08f7,0x3ffdf])
def n498 : Stamp := (0x1fffef7,0x13212ac8e64c01ee2a9a29d607c920300000000000000000000000000,0x124d9a1bec9537f62d90a1829472755ab97f3deadc72468666d14d607,1,[0x1fffef7,0x79ffff,0xffffd,0xd08f7,0x3ffdf,6143,73])
def n499 : Stamp := (0x17fefff,0xe584e72dee50a00a9aaa20b32b460000000000000000000000000000,0xdb9a8399155431139157b91b9655f9b1f0abeaa860f1e4732f25a28f,1,[0x17fefff,0x79ffff,0x3fffdf,0xffffd,0xd08f7,0x3ffdf,73])
def n500 : Stamp := (0x1fffef7,0xf0d7f5e6ff43379a3562b6be6c607646c90000000000000000000000,0xe670538e55a74163b90e598c242c8ea921f4331d6bc0c6e7c94de285,0,[0x1fffef7,0x5fffed,0xd08f7,0x3ffdf,6143,61,73])
def n501 : Stamp := (0x79ffff,0x9909a5302b8ce5e5fb5be44ba0000000000000000000000000,0x926d1ca8ddff2697fbfeb601f8c7b019269ef3d428c5834d71,1,[0x79ffff,0x3fffdf,0xffffd,0xd08f7,0x3ffdf,6143,73])
def n502 : Stamp := (0x5fffed,0x786c390b4d0b6f870032f7797dcae000000000000000000000,0x73386569db50eab53e01fb5e18b07b1be8b20b7edcd38cbf63,0,[0x5fffed,0x3fffdf,0xd08f7,0x3ffdf,6143,61,73])
def n503 : Stamp := (0x3fffdf,0x14120d4544a98f764aeeaca1000000000000000000000,0x133414b3f35119f0eccd58c2fdaeac0f38d6052a2b28f,1,[0x3fffdf,0xffffd,0xd08f7,0x3ffdf,6143,61,73])
def n504 : Stamp := (0xffffd,0x50485d394142de7a9af80000000000000000000,0x4cd07a6b4c63bb271fb58f6594ab10e5180e351,1,[0xffffd,0xd08f7,0x3ffdf,0x1ffff,6143,61,73])
def n505 : Stamp := (0xd08f7,0x504867424e2b2840000000000000000000,0x4cd088d2660b2e49386349f832899a5ee5,1,[0xd08f7,0x7ffff,0x3ffdf,0x1ffff,6143,61,73])
def n506 : Stamp := (0xbffff,0x49e875b5d7a00000000000000000000000,0x46b716e5ff5eb97a0da114efb8e0aa23fd,0,[0xbffff,0x7ffff,0x3ffdf,0x1ffff,0x1a11f,6143,61,73])
def n507 : Stamp := (0xffffd,0x628b3b4bb68c5c10000000000000000000,0x5e496a0b0245b7a6331b7219a571c26bf7,1,[0xffffd,0x3ffdf,0x1ffff,0x1a11f,6143,61,73])
def n508 : Stamp := (0x4e35cf,0x3963a51e84f8a6d5531d2000000000000000000000000,0x36e8f1cd5ac468cce7b99b9c305eb2eadc26e666d130d,0,[0x4e35cf,0x3fffdf,0x7ffff,0x79fff,0x3ffdf,6143,73])
def n509 : Stamp := (0x3fffdf,0xbbd92296c3ca3dfa00000000000000000000000,0xb3bb9f98f30b37a52299fbe778a5ec57d827c63,1,[0x3fffdf,0x7ffff,0x79fff,0x3ffdf,0x1a11f,6143,73])
def n510 : Stamp := (0x7ffff,0x2ef66020e1030000000000000000000000,0x2ceeff117847cfee4fdd602803be1d03fd,1,[0x7ffff,0x79fff,0x3ffdf,0x1ffff,0x1a11f,6143,73])
def n511 : Stamp := (0x7ffbd,0x2ef4dcb047f3bfa7400000000000000000,0x2ced8c5d91a132c908caa46352fb680b37,1,[0x7ffbd,0x79fff,0x1ffff,0x1a11f,6143,73])
def n512 : Stamp := (0x1e7ff0b85,0x23360a9e5dddba93d549b7f72f1fd8c00000000000000000000000,0x21b09ee5c1121559639bfcaba99fc72dd609b62de37fd6c4aac993,1,[0x1e7ff0b85,0x17feff,0x7ffff,0x7ffbd,0x1a11f,73])
def n513 : Stamp := (0x3fffdff,0x1278b6b16de9eaf61eccbc200000000000000000000000,0x11ac6cff42851d0f5498f33c5ff8c16544a985eabb1037,1,[0x3fffdff,0x17feff,0x7ffff,0x7ffbd,0x1a11f,61,73])
def n514 : Stamp := (0x4e35cf,0x3c343e978d5d3ca9e9b18486000000000000000000000,0x399a6a1b0314ec13819b3e056174c32623ca316b55c67,0,[0x4e35cf,0x3fffdf,0x7ffff,0x7ffbd,6143,61,73])
def n515 : Stamp := (0x79ffff,0x5de98a6bb337375ac058c000000000000000000000000,0x59daea370778da07bae59ed01c8e8d2eaf7d22cead217,1,[0x79ffff,0x3fffdf,0x7ffff,0x7ffbd,0x1a11f,6143,73])
def n516 : Stamp := (0x2ffff9,0x93cc15769409970f0cba0000000000000000000,0x8d69847aa59f5cc245f31480bd4c44933e8117f,0,[0x2ffff9,0x7ffbd,0x1ffff,0x1a11f,6143,61,73])
def n517 : Stamp := (0x17feff,0x49e2ffb73783479a1f000000000000000000000,0x46b1d767a23e1f44f18e16f4eee33a426895dc9,1,[0x17feff,0x7ffff,0x7ffbd,0x1ffff,0x1a11f,61,73])
def n518 : Stamp := (0x3fffdf,0xc50fd2b806bf679043e00000000000000000000,0xbc8c6aea2157a402401434977b4df09b41f2de9,1,[0x3fffdf,0x7ffff,0x7ffbd,0x1a11f,6143,61,73])
def n519 : Stamp := (0x23fe7f,0x6ed47f92d344eb672e800000000000000000000,0x6a0ac4948cf5745c9d6d954829f5cb39367c249,0,[0x23fe7f,0x7ffff,0x7ffbd,0x1ffff,0x1a11f,61,73])
def n520 : Stamp := (0x7ffff,0x31440d500857de10000000000000000000,0x2f233308aea6630e5b18741e7ab3336b37,1,[0x7ffff,0x7ffbd,0x1ffff,0x1a11f,6143,61,73])
def n521 : Stamp := (0xbffff,0x49e613f80c83cd18000000000000000000,0x46b4cf7f398865f1c9011beacd06576b37,0,[0xbffff,0x7ffbd,0x1ffff,0x1a11f,6143,61,73])
def n522 : Stamp := (0x7ffbd,0x62881aa010afbc200000000000000,0x5e4671da2b880b8db7a29f31494c9,1,[0x7ffbd,0x1ffff,0x1a11f,6143,61,73])
def n523 : Stamp := (0x79fff,0x5decc041c20600000000000000000,0x59de095eb1bb76140e7d421fafc03,1,[0x79fff,0x3ffdf,0x1ffff,0x1a11f,6143,73])
def n524 : Stamp := (0x7ffff,0x628b479d1f8000000000000000000,0x5e497bb8c9785d6cc49fd6f79dc03,1,[0x7ffff,0x3ffdf,0x1ffff,0x1a11f,6143,61,73])
def n525 : Stamp := (0x1fffef7,0xa63df3e1f825e723956ca3738dd6b63ac000000000000000000000000,0x9f0f61dee17381fb23f2f0e1a9b140a2a5899f2d03cd67c4f68138a4d,0,[0x1fffef7,0xffffdf,0x2ffe6f,0x17feff,0x1a11f,61,73])
def n526 : Stamp := (0xffffdf,0x3c3645eaf0f226dbf43a00000000000000000000,0x399c5a6373c28ad3f052438b291b4a81b6a7bba3,0,[0xffffdf,0xd08f7,0x2ffe7,0x1ffff,6143,61,73])
def n527 : Stamp := (0xf3ff85f,0x4f39af136e881525201cea73fa7c2000000000000000000000000,0x4bcd7bb553f2bb74438c9b25f117ad816fc4ae618cb18375cb3f1,0,[0xf3ff85f,0x5ffbfff,0x2ffe6f,0xffffd,0x1a11f,73])
def n528 : Stamp := (0x5ffbfff,0x531f4e5cb23b0661d73e78b00000000000000000000000,0x4f8801b5a0cd01821c69a8bad40bcffc23472d1071f5af,0,[0x5ffbfff,0x2ffe6f,0xffffd,0x1ffff,0x1a11f,61,73])
def n529 : Stamp := (0x3fffdf,0x127a11e124ab3825d75e80000000000000000000,0x11adb94b465ef8a8df2600482e75a32b6aac74e1,0,[0x3fffdf,0xffffd,0x2ffe7,0x1a11f,6143,61,73])
def n530 : Stamp := (0x17feff,0x6ed8120968128600000000000000000000,0x6a0e327bd6539df0a4969e9c6840937615,0,[0x17feff,0x7ffff,0x2ffe7,0x1ffff,0x1a11f,61,73])
def n531 : Stamp := (0xffffd,0x49e86c78c8e9450c000000000000000000,0x46b709a37a742dc76432d0caed7f2f233f,0,[0xffffd,0x2ffe7,0x1ffff,0x1a11f,6143,61,73])
def n532 : Stamp := (0x7ffff,0x49e875b5d7a000000000000000000,0x46b716e5cebf448b410cecfd59eeb,0,[0x7ffff,0x2ffe7,0x1ffff,0x1a11f,6143,61,73])
def n533 : Stamp := (0x247ff,0x706a61024000000000000000,0x6b8f26c87dd463a7e26af05d,1,[0x247ff,0x1ffff,0x1a11f,8191,6143,61])
def n534 : Stamp := (0x7ffff,0x18a3970400000000000000000,0x1793216c061949abd0f17185d,1,[0x7ffff,0x1ffff,0x1a11f,8191,6143,61,73])
def n535 : Stamp := (0x2ffe7,0x93d0eb6baf40000000000000,0x8d6e3f79656db5c438d26115,0,[0x2ffe7,0x1ffff,0x1a11f,6143,61,73])
def n536 : Stamp := (0x3ffdf,0xc5168f3a3f00000000000000,0xbc930f03f4d13973b06e23fd,1,[0x3ffdf,0x1ffff,0x1a11f,6143,61,73])
def n537 : Stamp := (0x5b7ff,0x119cf0f3dc000000000000000,0x10da2c0d19b0361cafeab405d,0,[0x5b7ff,0x1ffff,0x1a11f,8191,6143,73])
def n538 : Stamp := (0x3cfe011f,0x14143b76a892801efb4d908a70ae671000000000000000000000,0x13362a892e9d982bbbe19047f29130cd30c82f18fd9a6bcefafb,1,[0x3cfe011f,0x17feff,0xffffd,0x247ff,0x1a11f])
def n539 : Stamp := (0x4593e17f,0x16e7c99e731ac9da711a6e747d514ec000000000000000000000,0x15ea76750f54eadc1e34a758b8ef7d213d89503d1d2520b7d8db,1,[0x4593e17f,0x17feff,0xffffd,0x7ffbd,0x1a11f])
def n540 : Stamp := (0x17feff,0x5446e1241ddc1e4193a6869480000000000000000000,0x50a2cf8c2ef06442b40ac7b30c16ad1d566800157ea5,1,[0x17feff,0xffffd,0x7ffbd,0x247ff,0x1a11f,61])
def n541 : Stamp := (0x7ffff,0x38319f2f4984394a400000000000000000,0x35c429866274a2e37fd276cfc54d0bf337,1,[0x7ffff,0x7ffbd,0x247ff,0x1a11f,6143,61])
def n542 : Stamp := (0x7ffff,0x7066ddaf37ee00000000000000000,0x6b8bd7bff3d0dfbc516e179990403,1,[0x7ffff,0x3ffdf,0x247ff,0x1a11f,6143,61])
def n543 : Stamp := (0x79fff,0x1ac9591d89400000000000000,0x19a125b1df9e479f81a5fd05d,1,[0x79fff,0x247ff,0x1a11f,8191,6143])
def n544 : Stamp := (0x3ffdf,0xe0cdbb5e6fdc000000000000,0xd717ca62e0ee1b96664efbfd,1,[0x3ffdf,0x247ff,0x1a11f,6143,61])
def n545 : Stamp := (0x2ffe7,0xa89a4c86d3e5000000000000,0xa151ca583d208f2d3d847915,0,[0x2ffe7,0x247ff,0x1a11f,6143,61])
def n546 : Stamp := (0x7ffbd,0x31440d500857de10000000000,0x2f23507ebe0364c88e3596b37,1,[0x7ffbd,0x1a11f,6143,61,73])
def n547 : Stamp := (0x247ff,0x38353081200000000000,0x35c7ae48160e3cdb0fa3,1,[0x247ff,0x1a11f,8191,6143,61])
def n548 : Stamp := (0x1ffff,0x31472e08000000000000,0x2f2648bcd54a2e00e7a3,1,[0x1ffff,0x1a11f,8191,6143,61,73])
def n549 : Stamp := (0x3ffdf,0x628b479d1f8000000000,0x5e49b6a6d5bc0797dc03,1,[0x3ffdf,0x1a11f,6143,61,73])
def n550 : Stamp := (0x7ffff,0xc51cb820000000000000,0xbc9969ace5a0c02ee7a3,1,[0x7ffff,0x1a11f,8191,6143,61,73])
def n551 : Stamp := (0x1a177,0x282e05ac4de000000000,0x2671b6dc8f08c4b9d03b,0,[0x1a177,0x1a11f,8191,6143])
def n552 : Stamp := (0x3ffdf,0xa9544893650000000000,0xa2043bc1c89fa8541d23,1,[0x3ffdf,0x2ccbf,6143,71,73])
def n553 : Stamp := (0x50fbf,0x1321d97a6b90000000000,0x124e5755cb5602e133423,1,[0x50fbf,0x3ffdf,6143,47,61])
def n554 : Stamp := (0x79fff,0x1cd26e655800000000000,0x1b93cf0af1f3a6382ab63,1,[0x79fff,0x3ffdf,6143,47,71,73])
def n555 : Stamp := (0x467ff,0x10a7c3fdb600000000000,0xfefa33b4937dbc295363,0,[0x467ff,0x3ffdf,6143,61,71,73])
def n556 : Stamp := (0x2ccbf,0x2a5664d800000000,0x28825d23f2907b3d,1,[0x2ccbf,8191,6143,71,73])
def n557 : Stamp := (0x3ffdf,0x3c7a9c1c00000000,0x39de0df955aa749d,1,[0x3ffdf,6143,47,61,71,73])
def n558 : Stamp := (0x1ffff,0x1e3e400000000000,0x1cefe7405b29d4fd,1,[0x1ffff,8191,6143,47,61,71,73])
def n559 : Stamp := (0x233ff,0x2150928000000000,0x1fe0463513e670fd,0,[0x233ff,8191,6143,61,71,73])
def n560 : Stamp := (0x247ff,0x227f010000000000,0x2101a5ce4742acfd,1,[0x247ff,8191,6143,47,61,71])
def n561 : Stamp := (0x1a11f,0x18a3970400000000,0x1793302802b9185d,1,[0x1a11f,8191,6143,61,73])
def n562 : Stamp := (0xcb03,0xbfdeadc80000000,0xb794f5486afe209,0,[0xcb03,8191,6143,47,73])
def n563 : Stamp := (0x1a177,0x18a8c9b700000000,0x179829663e67e165,0,[0x1a177,8191,6143,47,71])
def n564 : Stamp := (0x353ff,0x3253968000000000,0x3027406cc449d0fd,0,[0x353ff,8191,6143,47,61,73])
def n565 : Stamp := (0x2ffe7,0x2d5bf51500000000,0x2b6686dd0188ccb5,0,[0x2ffe7,6143,47,61,71,73])
def n566 : Stamp := (0x17feff,0x18a7c2ae98600000000000000,0x1797152e8ad11281263c44d7d,1,[0x17feff,0x1ffff,0x79ff,9343,47,71])
def n567 : Stamp := (0x1acd43,0x1b89c21f76a68000000000000,0x1a5932c84986e4c0c87625649,1,[0x1acd43,0x1ffff,0x79ff,6143,71])
def n568 : Stamp := (0xbbfff,0x304a8b0660000000000000000,0x2e3485a75e45789510f01107d,1,[0xbbfff,0x7ffff,0x79ff,9343,6143,71])
def n569 : Stamp := (0x7ffff,0x41c219e8000000000000,0x3eeaf1d1c5f89f422f83,1,[0x7ffff,0x79ff,9343,6143,47,71])
def n570 : Stamp := (0x1ffff,0x1070867a000000000000,0xfbab68e6a15bc542f83,1,[0x1ffff,0x79ff,9343,6143,47,71])
def n571 : Stamp := (0x5b7f3,0x2f015de1b12400000000,0x2cf9923e5dd7a3df41a7,0,[0x5b7f3,9343,6143,47,71])
def n572 : Stamp := (0x1ffff,0x121bf422640000000000,0x1153b0730ecc81a48457,0,[0x1ffff,0x8663,9343,6143,71])
def n573 : Stamp := (0x11ff1d,0x6ceb02455764ba0946e80000000000000000000,0x68366d006ea7cbb4b9d124905f9ece4bed88baf,0,[0x11ff1d,0x11bfff,0x7ffff,0x1ffff,9343,47,61])
def n574 : Stamp := (0x3fffdff,0xb896cfe5be979692c678cc88e00000000000000000000000000,0xb09d5489f08d3c3b6f9ed906e09eacb04afda96e70f79c35d4f,0,[0x3fffdff,0x79ffff,0x11bfff,0xffffd,0x8ff8f,9343,47])
def n575 : Stamp := (0x123f7fff,0x726a68f0dfa9043b06be7d399687333fcb2d4d000000000000000000000000000,0x6d7904a62dba994aaec3731ebde675da169e9ad71e33f7a3da7fcc8fc94edf18d,0,[0x123f7fff,0xf3fffdf,0x23fe39f,0xffffd,0x1ffff,47,71])
def n576 : Stamp := (0xf3fffdf,0x645203126265c75fc969e469d786f50306600000000000000000000000,0x5ffc823f573964dc4e3bca4edd05453669c6580e72e4e02bded6988e73,0,[0xf3fffdf,0x23fe39f,0xffffd,0x1ffff,9343,47,71])
def n577 : Stamp := (0x79ffff,0x2ec9e3b0b7ac81155645de38800000000000000000000,0x2cc46d17cdb69ae16c5775ee0c34ac81424f2d4719cf3,0,[0x79ffff,0x11ff1d,0xffffd,0x1ffff,9343,47,71])
def n578 : Stamp := (0x11bfff,0x60d599480ada5ccf29680000000000000000000,0x5ca6a7108b105fefa0a2a435e5c779357eabf4f,0,[0x11bfff,0xffffd,0x8ff8f,0x1ffff,9343,47,61])
def n579 : Stamp := (0x1acd43,0xa47645fce6da3d8f19e79580000000000000000,0x9d5b692de37d6734697068583e04c1191bb8e33,0,[0x1acd43,0x11ff1d,0x7ffff,0x1ffff,61,71])
def n580 : Stamp := (0x23fe39,0xdcdc9288b0db1bc194844bc0000000000000000,0xd351f7cfa683cf4e95c664788e188aad5e40409,0,[0x23fe39,0x7ffff,0x1ffff,9343,47,61,71])
def n581 : Stamp := (0x11ff1d,0x622dfad5f107ddc7760000000000000000,0x5df02ddb71256b112f54ed8a87a1c53451,0,[0x11ff1d,0x7ffff,0x1ffff,9343,47,61,71])
def n582 : Stamp := (0xffffd,0x57498dc6591b5e79d60000000000000000,0x53843657431e7e50b4c26bb9bbf45b00b1,0,[0xffffd,0x8ff8f,0x1ffff,9343,47,61,71])
def n583 : Stamp := (0x8ff8f,0x574998af8c3150000000000000000,0x53844600103e815c6d03c02a6ffc5,0,[0x8ff8f,0x7ffff,0x1ffff,9343,47,61,71])
def n584 : Stamp := (0x3fffdf,0xd945f6ff6cfcb09900000000000000000000000,0xcfe303c7b4bb1417cf62489bf5d6b938faf9135,0,[0x3fffdf,0xbbfff,0x7ffff,0x79fff,0x8ff9,9343,71])
def n585 : Stamp := (0x7ffff,0x49f7480bc92000000000000000000,0x46c54708f3a557ca7194ec54e7e95,0,[0x7ffff,0x79fff,0x1ffff,0x8ff9,9343,47,71])
def n586 : Stamp := (0x8ff8f,0xae93315f1862a00000000000,0xa708a0e13499294bff31003b,0,[0x8ff8f,0x1ffff,9343,47,61,71])
def n587 : Stamp := (0x79fff,0x93ee90179240000000000000,0x8d8a9fc33b4316fd4609816b,0,[0x79fff,0x1ffff,0x8ff9,9343,47,71])
def n588 : Stamp := (0x7ffff,0x9b350cafd000000000000000,0x9480a88860e68a2bc181616b,0,[0x7ffff,0x1ffff,0x8ff9,9343,47,61,71])
def n589 : Stamp := (0x79fff,0x49f7480bc92000000000,0x46c573445743b7207e95,0,[0x79fff,0x8ff9,9343,47,71])
def n590 : Stamp := (0x1ffff,0x1366a195fa0000000000,0x129017630f0933269e95,0,[0x1ffff,0x8ff9,9343,47,61,71])
def n591 : Stamp := (0x2ccbf,0x1b28cc7453d9c0000000,0x19fc7a737db4b850f2d5,0,[0x2ccbf,0x8ff9,9343,71])
def n592 : Stamp := (0x8ff9,0x9b350cafd000000,0x94810558faf616b,0,[0x8ff9,9343,47,61,71])
def n593 : Stamp := (0x79ff,0x838433d00000000,0x7dd5f35e4a5d07d,1,[0x79ff,9343,6143,47,71])
def n594 : Stamp := (0x1ffff,0xbe7cd599178000000000000,0xb642a869d44b52b17303071,0,[0x1ffff,0x79ff,0x5ffb,0x467f,71,73])
def n595 : Stamp := (0x50fb,0xa89f91836000000,0xa158777e5cb5d71,0,[0x50fb,0x467f,6143,61])
def n596 : Stamp := (0x7ffff,0x121b32f837e680000000000000000,0x1152f72bbc1ae6a199c33091f0b1b,1,[0x7ffff,0x247ff,0x1ffff,0x5ffb,0x2ccb,71])
def n597 : Stamp := (0x7ffff,0x7efde3bb6500000000000000,0x7981b83700d4c92ce2cb5ce5,1,[0x7ffff,0x1ffff,0x5ffb,0x2ccb,71,73])
def n598 : Stamp := (0x1ffff,0xfdfbc776ca000000000,0xf3038ece738360ca31b,1,[0x1ffff,0x5ffb,0x2ccb,71,73])
def n599 : Stamp := (0x50fb,0x6b2564762500000,0x6684b6508f40be5,1,[0x50fb,0x2ccb,6143])
def n600 : Stamp := (0x359b,0x195544bc0000,0x183d8e90362f,1,[0x359b,6143,61,71])
def n601 : Stamp := (8191,0xf1f20000000,0xe77fadc2b03,1,[8191,6143,47,61,71,73])
def n602 : Stamp := (0x2ccb,0x152b326c0000,0x14416419409f,1,[0x2ccb,6143,71,73])
def n603 : Stamp := (0x50fb,0x2644e51c0000,0x249e9532c40f,1,[0x50fb,6143,47,61])
def n604 : Stamp := (9343,0x113f80800000,0x1080ea6a9d83,1,[9343,6143,47,61,71])
def n605 : Stamp := (0x467f,0x215092800000,0x1fe0dff43783,0,[0x467f,6143,61,71,73])
def n606 : Stamp := (0x7970aac3,0x3bed6d3bdbca67f3c2292958230e6cb134ad293c0eaaf00000000000000000000000,0x3956a7250a4e44db3dac47d673b7bc2afc4b7f1df76a41b4b50a2f3289a66201d90d,1,[0x7970aac3,0x3cffff79,0xffffdf,0x3fffdf,47])
def n607 : Stamp := (0x3cffff79,0x7e5443e9b7e8314c946902935bfc83d4740d7c0000000000000000000000,0x78df1d6bc40fe7e8762b819c3b9266b9036dc8bd9fca16b9dd8231db0fef,1,[0x3cffff79,0xffffdf,0x3fffdf,0x247ff,3407,47])
def n608 : Stamp := (0xffffdf,0x123cc9c953e63652f5800000000000000000000,0x117316d9b33405181623cc4e215518027de8c2d,1,[0xffffdf,0x79ffff,0x3fffdf,0x247ff,3407,47])
def n609 : Stamp := (0x79ffff,0x123ccc10ed68540000000000000000000,0x1173191989704fcf906d8dec40a08c573,1,[0x79ffff,0x3fffdf,0x7ffff,0x247ff,3407,47])
def n610 : Stamp := (0x4e301f,0x2ec0be08678e000000000000000,0x2cbbad2f0d7b5ce1968cd5f8f4d,1,[0x4e301f,0x7ffff,0x247ff,0x1ffff,61])
def n611 : Stamp := (0x3fffdf,0x2644d1f98d72000000000000000,0x249d957e38b40ca86e1dd293a8d,1,[0x3fffdf,0x7ffff,0x247ff,3407,47,61])
def n612 : Stamp := (0x79fff,0x91e6a97ac000000000000,0x8b991110735e803718313,1,[0x79fff,0x247ff,0x1ffff,3407,47])
def n613 : Stamp := (0xbbfff,0xe0d4c2048000000000000,0xd71e45c6193822ac32313,1,[0xbbfff,0x247ff,0x1ffff,3407,61])
def n614 : Stamp := (0x7ffff,0x93d58a180000000000000,0x8d728f3e1722830e7df13,0,[0x7ffff,0x233ff,0x1ffff,3407,61,73])
def n615 : Stamp := (0x195e905f,0x367053b7884987d45003cffbc1a1f205ac57500000000000000000000,0x3416417a15e3f9e2a57632f9133c3375a1b46db3d4971b98616805c93,1,[0x195e905f,0x6b37f6d,0x1fffef7,0xffffd])
def n616 : Stamp := (0x3fffdedf,0x89553ecdb2573d0c450ee39facbcbfc25872100000000000000000000,0x836665a66f57f7fbd8a2af92c25f2e6b0d3d81a13b6eeec37176cf913,1,[0x3fffdedf,0x6b37f6d,0xffffd,0x353bf,61])
def n617 : Stamp := (0x13f679ff,0x2ad64a44e0c027bc0c9a14f876caf932a0cb000000000000000000000,0x28fc87749d03be7ccbd7c3ed863be38cb29e5f1cee3aa9cf6422ba1b3,0,[0x13f679ff,0x6b37f6d,0x1fffef7,0xffffd,61])
def n618 : Stamp := (0x6b37f6d,0x225561789d88bccc56fb7bed14d36538000000000000000000,0x20d9aa6ac7f0ec2648262cd5936509badc6cbe6a091c97104d,1,[0x6b37f6d,0x1fffef7,0xffffd,0x353bf,61])
def n619 : Stamp := (0x1fffef7,0x51f9ec323279fb9b45a576a44000000000000000000,0x4e6f4c497b048b622288dd54ce714f32c9cbedde861,1,[0x1fffef7,0xffffd,0xbbfff,0x353bf,61,73])
def n620 : Stamp := (0x3fffdf,0x28fd0b3b9307b59d9c7800000000000000000,0x2737ba711581cd52c009c30f74ae277d88567,1,[0x3fffdf,0xffffd,0xbbfff,0x353bf,61,73])
def n621 : Stamp := (0xbffff,0xa7719bfc600000000000000000,0xa035cc9bc3e92f94fa2c02bc2d,0,[0xbffff,0x7ffff,0x353bf,0x1ffff,47,61,73])
def n622 : Stamp := (0xbbfff,0xa3f493671e0000000000000000,0x9cdf581150c8ca5481db0dfc2d,1,[0xbbfff,0x7ffff,0x353bf,0x1ffff,61,73])
def n623 : Stamp := (0x7ffff,0xdf4225508000000000000,0xd59d229cc819501e143d3,1,[0x7ffff,0x353bf,0x1ffff,47,61,73])
def n624 : Stamp := (0x353bf,0x1be844aa100000000,0x1ab3a7aa0df86bc2d,1,[0x353bf,0x1ffff,47,61,73])
def n625 : Stamp := (0x2ccbf,0x177bebefd00000000,0x167837bca79dfb72d,1,[0x2ccbf,0x1ffff,3407,73])
def n626 : Stamp := (0x247ff,0x1322728e000000000,0x124ed6799c91d9ced,1,[0x247ff,0x1ffff,3407,47,61])
def n627 : Stamp := (0x233ff,0x127ab143000000000,0x11ae541d8d68020ed,0,[0x233ff,0x1ffff,3407,61,73])
def n628 : Stamp := (0x7ffff,0x431a1e00000000000,0x40341ccc58ef244ed,1,[0x7ffff,0x1ffff,3407,47,61,73])
def n629 : Stamp := (0x79fff,0x3ff4e498000000000,0x3d31ab12768cb24ed,1,[0x79fff,0x1ffff,3407,47,73])
def n630 : Stamp := (0x353bf,0x1fd4ee51fa4000000,0x1e74ed1e9aa9a142d,1,[0x353bf,0x247ff,47,61])
def n631 : Stamp := (0x247ff,0x991394700000,0x9276fd086313,1,[0x247ff,3407,47,61])
def n632 : Stamp := (0x1ffff,0x86343c000000,0x806849a5bb13,1,[0x1ffff,3407,47,61,73])
def n633 : Stamp := (0x233ff,0x93d58a180000,0x8d72e7a5df13,0,[0x233ff,3407,61,73])
def n634 : Stamp := (0x353bf,0xdf4225508000,0xd59da81f43d3,1,[0x353bf,47,61,73])
def n635 : Stamp := (0x247ff,0x4af19601800000000000,0x47b52d47e229ed0866cd,2,[0x247ff,0x1ffff,8191,6673,61])
def n636 : Stamp := (0x7ffff,0x38353081200000000000,0x35c78ff7e49eeaa95f4d,1,[0x7ffff,0x6d7f,8191,6673,61])
def n637 : Stamp := (0x7ffff,0x1321298830668000000000000,0x124d9a3ee54b1a8911f9ed0a3,1,[0x7ffff,0x4e32f,0x79ff,8191,73])
def n638 : Stamp := (0x7ffff,0x3e9fca7f800000000000,0x3beb420b4c0c02f05ccd,2,[0x7ffff,0x79ff,8191,6673,73])
def n639 : Stamp := (0x3ffdf,0x1f4eeac0960200000000,0x1df4ad99cb4aa12ff66d,2,[0x3ffdf,0x79ff,6673,73])
def n640 : Stamp := (0x5b7f3,0x2cc3dbd174c0c0000000,0x2ad4d032621086c85e69,1,[0x5b7f3,8191,6673,73])
def n641 : Stamp := (0x3fffdf,0x1e19fec0dacd3129262e6468000000000000000000000,0x1ccd1604b36bf7f3bfa845c37c44dd90ed6a7dc8fde83,0,[0x3fffdf,0xffffd,0xfff7f,0xbffff,0x9c65,61,73])
def n642 : Stamp := (0xffffd,0x7868373786d0880cdcc00000000000000000000,0x73349379e9babc5347bc080ae539147524365dd,0,[0xffffd,0xfff7f,0xbffff,0x1ffff,0x9c65,61,73])
def n643 : Stamp := (0xfff7f,0x57449342f0e8c162c00000000000000000,0x537f72bbc81696d47b4ffe0ee7c2f510e1,1,[0xfff7f,0x8b27f,0x7ffff,0x1ffff,0x9c65])
def n644 : Stamp := (0xffffd,0xa08af44a09160abbd10000000000000000,0x999b7c1a2ca5d42786a8ab473fe7609a23,1,[0xffffd,0xfff7f,0x1ffff,0x9c65,61,73])
def n645 : Stamp := (0xbffff,0x786c09a4dcc000000000000000000,0x73384a099e5bfeddb3fc02a0d3d1f,0,[0xbffff,0x7ffff,0x1ffff,0x9c65,8191,61,73])
def n646 : Stamp := (0xffffdf,0x5d7821d2f77bb54c75ec9c30a4a7c0000000000000000000000,0x596e66c4275019ee1cddbd44441d260ea02fe3486f43b662f7d,1,[0xffffdf,0x9c64ff,0x1ffefd,0x79fff,0x1ffff,73])
def n647 : Stamp := (0x3fffdf,0x263fd970b803839da644b62cc00000000000000000000,0x2498d384864490773b696f823b32fe388207630fc7f83,1,[0x3fffdf,0x1ffefd,0x7ffff,0x79fff,0x9c65,73])
def n648 : Stamp := (0x754bbf,0x461a22217de0f7b577682411800000000000000000000,0x4312d593f2227a01aa6310927e2aca3b76e52f1d27fe3,0,[0x754bbf,0x1ffefd,0x7ffff,0x79fff,0x1ffff,73])
def n649 : Stamp := (0x9c64ff,0x5d782d81fd2bf4f1f48adac2000000000000000000000,0x596e724b640bd1d3a2ea05446ecaf856ca33135904c23,1,[0x9c64ff,0x1ffefd,0x7ffff,0x79fff,0x1ffff,73])
def n650 : Stamp := (0x2ffff9,0xe586a941d8fd835884ce0000000000000000000,0xdb9c37c6c838bdd1b271d82f3fc0edd13d7f859,0,[0x2ffff9,0xfff7f,0x79fff,0x1ffff,0x9c65,73])
def n651 : Stamp := (0x3fffdf,0x132086ee9be58ab9819a00000000000000000000,0x124cfde169faba00ef2c478f80caf98714a1007f,1,[0x3fffdf,0xfff7f,0x7ffff,0x79fff,0x9c65,73])
def n652 : Stamp := (0x1ffefd,0x98ffb242b92f6b0e4e9a0000000000000000000,0x9263998d743f31cd8353b5c01683047d966e4dd,1,[0x1ffefd,0x7ffff,0x79fff,0x1ffff,0x9c65,73])
def n653 : Stamp := (0xbffff,0x39637c9891338000000000000000000000,0x36e8cc1510d73d8fe7d83e00e4c7ff22e1,0,[0xbffff,0x7ffff,0x79fff,0x1ffff,0x9c65,8191,73])
def n654 : Stamp := (0xffffd,0x4c849c902cd5e7ccc00000000000000000,0x49365dd115eb2508537d0a558d119168a3,1,[0xffffd,0x79fff,0x1ffff,0x9c65,8191,73])
def n655 : Stamp := (0xbffff,0x3c34232247cc8d000000000000000,0x399a50efe7e44f2fe89177f30e0ff,0,[0xbffff,0x3ffdf,0x1ffff,0x9c65,61,73])
def n656 : Stamp := (0x2ffe6f,0xb496884f690ca4063b00000000000,0xacc94f23b4620550f298841bd82f7,0,[0x2ffe6f,0x1ffff,0x9c65,61,73])
def n657 : Stamp := (0x5b7ff,0x72c6f9312267000000000000,0x6dd1aa3e20eb819c65100ae1,0,[0x5b7ff,0x1ffff,0x9c65,8191,73])
def n658 : Stamp := (0x7ffff,0xa0900cdbd100000000000000,0x99a06f84dc706630f87ec2e1,1,[0x7ffff,0x1ffff,0x9c65,8191,61,73])
def n659 : Stamp := (0x79fff,0x99094c418334000000000000,0x926ce96431570c03819322e1,1,[0x79fff,0x1ffff,0x9c65,8191,73])
def n660 : Stamp := (0x2ffe7,0x3c34232247cc8d0000000000,0x399a50efc048ed7c3b8607f9,0,[0x2ffe7,0x1ffff,0x9c65,61,73])
def n661 : Stamp := (0x79fff,0xae8e9afab9a7500000000000,0xa7044481f5d62bf38fc3dae1,1,[0x79fff,0x247ff,0x9c65,8191])
def n662 : Stamp := (0x3ffdf,0x5b8f4ac42287167000000000,0x579abd203ab7a2dfc422d701,1,[0x3ffdf,0x247ff,0x9c65,61])
def n663 : Stamp := (0x247ff,0x16e489d5574c80000000,0x15e763fd07956748851f,1,[0x247ff,0x9c65,8191,61])
def n664 : Stamp := (0x1ffff,0x1412019b7a2000000000,0x133410571d98f0793d1f,1,[0x1ffff,0x9c65,8191,61,73])
def n665 : Stamp := (0x9c65,0xa0900cdbd100000,0x99a0cf89548c2e1,1,[0x9c65,8191,61,73])
def n666 : Stamp := (0x6d7f,0x706a61024000000,0x6b8f2d61aeea0b3,1,[0x6d7f,8191,6673,61])
def n667 : Stamp := (0x79ff,0x7d3f94ff0000000,0x77d693116a7a333,2,[0x79ff,8191,6673,73])
def n668 : Stamp := (0x1ffff,0x20da1eb000000000,0x1f6f09149133f133,2,[0x1ffff,8191,6673,61,73])
def n669 : Stamp := (8191,0x106d0f580000,0xfb78c660ecd,2,[8191,6673,61,73])
def n670 : Stamp := (3407,0x431a1e00,0x403444ed,1,[3407,47,61,73])
def n671 : Stamp := (6143,0x78f90000,0x73c374fd,1,[6143,47,61,71,73])
def n672 : Stamp := (8191,0xa14c0000,0x9a5b8cfd,2,[8191,47,61,71,73])
def n673 : Stamp := (73,0x50a60,0x4d303,2,[47,61,71,73])

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group0 :
  run [] 40 n0=true ∧
  run [] 40 n1=true ∧
  run [n0] 40 n2=true ∧
  run [] 40 n3=true ∧
  run [] 40 n4=true ∧
  run [n1,n2] 40 n5=true ∧
  run [] 40 n6=true ∧
  run [] 40 n7=true ∧
  run [n3,n4,n5,n6] 40 n8=true ∧
  run [] 40 n9=true ∧
  run [n9] 40 n10=true ∧
  run [] 40 n11=true ∧
  run [] 40 n12=true ∧
  run [n10] 40 n13=true ∧
  run [] 40 n14=true ∧
  run [] 40 n15=true ∧
  run [] 40 n16=true ∧
  run [] 40 n17=true ∧
  run [n17] 40 n18=true ∧
  run [] 40 n19=true ∧
  run [] 40 n20=true ∧
  run [n19,n20] 40 n21=true ∧
  run [n21] 40 n22=true ∧
  run [] 40 n23=true ∧
  run [] 40 n24=true ∧
  run [] 40 n25=true ∧
  run [] 40 n26=true ∧
  run [] 40 n27=true ∧
  run [] 40 n28=true ∧
  run [n27] 40 n29=true ∧
  run [] 40 n30=true ∧
  run [] 40 n31=true ∧
  run [] 40 n32=true ∧
  run [n32] 40 n33=true ∧
  run [n30,n31,n28,n29] 40 n34=true ∧
  run [] 40 n35=true ∧
  run [] 40 n36=true ∧
  run [n26] 40 n37=true ∧
  run [n33,n34,n35,n36,n37] 40 n38=true ∧
  run [] 40 n39=true ∧
  run [] 40 n40=true ∧
  run [] 40 n41=true ∧
  run [n38,n39,n40] 40 n42=true ∧
  run [n25] 40 n43=true ∧
  run [n41,n42,n43,n23,n24] 40 n44=true ∧
  run [n18] 40 n45=true ∧
  run [] 40 n46=true ∧
  run [] 40 n47=true ∧
  run [] 40 n48=true ∧
  run [n48,n47] 40 n49=true ∧
  run [] 40 n50=true ∧
  run [n50] 40 n51=true ∧
  run [n51] 40 n52=true ∧
  run [] 40 n53=true ∧
  run [] 40 n54=true ∧
  run [n54] 40 n55=true ∧
  run [] 40 n56=true ∧
  run [] 40 n57=true ∧
  run [] 40 n58=true ∧
  run [] 40 n59=true ∧
  run [n58] 40 n60=true ∧
  run [] 40 n61=true ∧
  run [n60,n59] 40 n62=true ∧
  run [] 40 n63=true ∧
  run [n57,n55,n56,n49,n46,n52,n53] 40 n64=true ∧
  run [] 40 n65=true ∧
  run [n62,n61] 40 n66=true ∧
  run [n44,n45,n22] 40 n67=true ∧
  run [] 40 n68=true ∧
  run [] 40 n69=true ∧
  run [] 40 n70=true ∧
  run [] 40 n71=true ∧
  run [] 40 n72=true ∧
  run [n72] 40 n73=true ∧
  run [] 40 n74=true ∧
  run [n74] 40 n75=true ∧
  run [] 40 n76=true ∧
  run [] 40 n77=true ∧
  run [n76,n77,n75] 40 n78=true ∧
  run [n73] 40 n79=true ∧
  run [] 40 n80=true ∧
  run [n80] 40 n81=true ∧
  run [] 40 n82=true ∧
  run [] 40 n83=true := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group1 :
  run [n81] 40 n84=true ∧
  run [n83,n82] 40 n85=true ∧
  run [n84,n85,n78,n79] 40 n86=true ∧
  run [n71] 40 n87=true ∧
  run [n70] 40 n88=true ∧
  run [n86] 40 n89=true ∧
  run [] 40 n90=true ∧
  run [n16] 40 n91=true ∧
  run [] 40 n92=true ∧
  run [n63,n64,n65,n66,n67] 40 n93=true ∧
  run [] 40 n94=true ∧
  run [n90] 40 n95=true ∧
  run [n87,n88,n89,n68,n69] 40 n96=true ∧
  run [n12,n13,n14,n11] 40 n97=true ∧
  run [] 40 n98=true ∧
  run [] 40 n99=true ∧
  run [] 40 n100=true ∧
  run [] 40 n101=true ∧
  run [] 40 n102=true ∧
  run [] 40 n103=true ∧
  run [] 40 n104=true ∧
  run [n102] 40 n105=true ∧
  run [n104] 40 n106=true ∧
  run [n100,n101] 40 n107=true ∧
  run [n105,n106,n107,n103] 40 n108=true ∧
  run [] 40 n109=true ∧
  run [n91,n92,n93,n94,n95,n96,n97,n15] 40 n110=true ∧
  run [n98,n99] 40 n111=true ∧
  run [] 40 n112=true ∧
  run [n108,n109] 40 n113=true ∧
  run [] 40 n114=true ∧
  run [] 40 n115=true ∧
  run [] 40 n116=true ∧
  run [] 40 n117=true ∧
  run [] 40 n118=true ∧
  run [] 40 n119=true ∧
  run [n110,n111,n112,n113,n114,n115,n116,n117,n118] 40 n120=true ∧
  run [n7,n8] 40 n121=true ∧
  run [] 40 n122=true ∧
  run [] 40 n123=true ∧
  run [] 40 n124=true ∧
  run [] 40 n125=true ∧
  run [n124,n125] 40 n126=true ∧
  run [n119,n120,n121] 40 n127=true ∧
  run [n126] 40 n128=true ∧
  run [n123] 40 n129=true ∧
  run [] 40 n130=true ∧
  run [] 40 n131=true ∧
  run [] 40 n132=true ∧
  run [] 40 n133=true ∧
  run [] 40 n134=true ∧
  run [] 40 n135=true ∧
  run [n135] 40 n136=true ∧
  run [] 40 n137=true ∧
  run [n137] 40 n138=true ∧
  run [] 40 n139=true ∧
  run [n138] 40 n140=true ∧
  run [n133] 40 n141=true ∧
  run [n136,n134] 40 n142=true ∧
  run [] 40 n143=true ∧
  run [] 40 n144=true ∧
  run [n143] 40 n145=true ∧
  run [n144] 40 n146=true ∧
  run [n145,n146] 40 n147=true ∧
  run [] 40 n148=true ∧
  run [] 40 n149=true ∧
  run [] 40 n150=true ∧
  run [n150,n149] 40 n151=true ∧
  run [] 40 n152=true ∧
  run [] 40 n153=true ∧
  run [] 40 n154=true ∧
  run [n154] 40 n155=true ∧
  run [n155] 40 n156=true ∧
  run [] 40 n157=true ∧
  run [] 40 n158=true ∧
  run [n156,n157,n153] 40 n159=true ∧
  run [] 40 n160=true ∧
  run [] 40 n161=true ∧
  run [] 40 n162=true ∧
  run [n161,n160] 40 n163=true ∧
  run [n158,n159] 40 n164=true ∧
  run [n162,n163] 40 n165=true ∧
  run [] 40 n166=true ∧
  run [] 40 n167=true := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group2 :
  run [] 40 n168=true ∧
  run [n168] 40 n169=true ∧
  run [] 40 n170=true ∧
  run [] 40 n171=true ∧
  run [] 40 n172=true ∧
  run [] 40 n173=true ∧
  run [n173] 40 n174=true ∧
  run [n174] 40 n175=true ∧
  run [] 40 n176=true ∧
  run [n175,n172] 40 n177=true ∧
  run [n171] 40 n178=true ∧
  run [] 40 n179=true ∧
  run [n179] 40 n180=true ∧
  run [] 40 n181=true ∧
  run [n181] 40 n182=true ∧
  run [n180] 40 n183=true ∧
  run [] 40 n184=true ∧
  run [] 40 n185=true ∧
  run [n185] 40 n186=true ∧
  run [n186] 40 n187=true ∧
  run [] 40 n188=true ∧
  run [n188] 40 n189=true ∧
  run [n189] 40 n190=true ∧
  run [] 40 n191=true ∧
  run [] 40 n192=true ∧
  run [n187] 40 n193=true ∧
  run [n190,n191,n192] 40 n194=true ∧
  run [] 40 n195=true ∧
  run [] 40 n196=true ∧
  run [] 40 n197=true ∧
  run [n195,n196,n197] 40 n198=true ∧
  run [] 40 n199=true ∧
  run [n198,n199] 40 n200=true ∧
  run [] 40 n201=true ∧
  run [n200,n201] 40 n202=true ∧
  run [] 40 n203=true ∧
  run [] 40 n204=true ∧
  run [n184,n182,n183] 40 n205=true ∧
  run [] 40 n206=true ∧
  run [n193,n194] 40 n207=true ∧
  run [n203,n204,n205,n206,n207,n202] 40 n208=true ∧
  run [n208] 40 n209=true ∧
  run [] 40 n210=true ∧
  run [n210] 40 n211=true ∧
  run [] 40 n212=true ∧
  run [n211] 40 n213=true ∧
  run [] 40 n214=true ∧
  run [n214] 40 n215=true ∧
  run [] 40 n216=true ∧
  run [n216] 40 n217=true ∧
  run [] 40 n218=true ∧
  run [n218] 40 n219=true ∧
  run [n219] 40 n220=true ∧
  run [] 40 n221=true ∧
  run [n221] 40 n222=true ∧
  run [n222] 40 n223=true ∧
  run [n223] 40 n224=true ∧
  run [] 40 n225=true ∧
  run [n225] 40 n226=true ∧
  run [n226] 40 n227=true ∧
  run [] 40 n228=true ∧
  run [n227] 40 n229=true ∧
  run [] 40 n230=true ∧
  run [n230] 40 n231=true ∧
  run [n228,n229] 40 n232=true ∧
  run [] 40 n233=true ∧
  run [n233] 40 n234=true ∧
  run [n231,n232] 40 n235=true ∧
  run [n235,n234] 40 n236=true ∧
  run [n224] 40 n237=true ∧
  run [] 40 n238=true ∧
  run [] 40 n239=true ∧
  run [n239] 40 n240=true ∧
  run [] 40 n241=true ∧
  run [n220] 40 n242=true ∧
  run [n240,n241] 40 n243=true ∧
  run [] 40 n244=true ∧
  run [n236,n237,n238] 40 n245=true ∧
  run [n242,n243,n244,n245] 40 n246=true ∧
  run [n209,n176,n177,n178] 40 n247=true ∧
  run [n217] 40 n248=true ∧
  run [n215] 40 n249=true ∧
  run [n213,n212] 40 n250=true ∧
  run [n169,n170] 40 n251=true := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group3 :
  run [] 40 n252=true ∧
  run [n252] 40 n253=true ∧
  run [] 40 n254=true ∧
  run [] 40 n255=true ∧
  run [] 40 n256=true ∧
  run [n254] 40 n257=true ∧
  run [n256,n255] 40 n258=true ∧
  run [n257,n258] 40 n259=true ∧
  run [n253] 40 n260=true ∧
  run [n247,n248,n249,n250,n251,n246] 40 n261=true ∧
  run [n260,n259] 40 n262=true ∧
  run [n152] 40 n263=true ∧
  run [n148] 40 n264=true ∧
  run [n147] 40 n265=true ∧
  run [n151] 40 n266=true ∧
  run [n164,n165,n166,n167] 40 n267=true ∧
  run [n141,n142,n139,n140] 40 n268=true ∧
  run [n131,n132] 40 n269=true ∧
  run [] 40 n270=true ∧
  run [] 40 n271=true ∧
  run [] 40 n272=true ∧
  run [] 40 n273=true ∧
  run [] 40 n274=true ∧
  run [] 40 n275=true ∧
  run [] 40 n276=true ∧
  run [] 40 n277=true ∧
  run [] 40 n278=true ∧
  run [n277,n278] 40 n279=true ∧
  run [] 40 n280=true ∧
  run [] 40 n281=true ∧
  run [] 40 n282=true ∧
  run [n282] 40 n283=true ∧
  run [n283,n281] 40 n284=true ∧
  run [n279,n276] 40 n285=true ∧
  run [] 40 n286=true ∧
  run [n280] 40 n287=true ∧
  run [] 40 n288=true ∧
  run [] 40 n289=true ∧
  run [n288,n289] 40 n290=true ∧
  run [n290] 40 n291=true ∧
  run [] 40 n292=true ∧
  run [n285,n286,n287,n284] 40 n293=true ∧
  run [] 40 n294=true ∧
  run [n294] 40 n295=true ∧
  run [n295] 40 n296=true ∧
  run [] 40 n297=true ∧
  run [n297] 40 n298=true ∧
  run [] 40 n299=true ∧
  run [n299] 40 n300=true ∧
  run [n296] 40 n301=true ∧
  run [n300] 40 n302=true ∧
  run [n291,n292,n293] 40 n303=true ∧
  run [] 40 n304=true ∧
  run [n304] 40 n305=true ∧
  run [] 40 n306=true ∧
  run [] 40 n307=true ∧
  run [n305,n306] 40 n308=true ∧
  run [n307,n308] 40 n309=true ∧
  run [] 40 n310=true ∧
  run [] 40 n311=true ∧
  run [n310,n311] 40 n312=true ∧
  run [n312] 40 n313=true ∧
  run [n313] 40 n314=true ∧
  run [n314] 40 n315=true ∧
  run [] 40 n316=true ∧
  run [] 40 n317=true ∧
  run [n317] 40 n318=true ∧
  run [n318] 40 n319=true ∧
  run [] 40 n320=true ∧
  run [] 40 n321=true ∧
  run [] 40 n322=true ∧
  run [] 40 n323=true ∧
  run [n323] 40 n324=true ∧
  run [] 40 n325=true ∧
  run [n322,n321,n320] 40 n326=true ∧
  run [] 40 n327=true ∧
  run [] 40 n328=true ∧
  run [] 40 n329=true ∧
  run [] 40 n330=true ∧
  run [n330] 40 n331=true ∧
  run [n329,n328] 40 n332=true ∧
  run [n331] 40 n333=true ∧
  run [] 40 n334=true ∧
  run [n334] 40 n335=true := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group4 :
  run [] 40 n336=true ∧
  run [n336] 40 n337=true ∧
  run [] 40 n338=true ∧
  run [] 40 n339=true ∧
  run [n332,n333,n327] 40 n340=true ∧
  run [] 40 n341=true ∧
  run [n341] 40 n342=true ∧
  run [] 40 n343=true ∧
  run [] 40 n344=true ∧
  run [] 40 n345=true ∧
  run [n343] 40 n346=true ∧
  run [n346,n344,n345] 40 n347=true ∧
  run [] 40 n348=true ∧
  run [n347,n348] 40 n349=true ∧
  run [] 40 n350=true ∧
  run [n350] 40 n351=true ∧
  run [n351] 40 n352=true ∧
  run [n342] 40 n353=true ∧
  run [n352] 40 n354=true ∧
  run [n349] 40 n355=true ∧
  run [] 40 n356=true ∧
  run [n353,n354,n355] 40 n357=true ∧
  run [n356,n357] 40 n358=true ∧
  run [n325,n326,n324] 40 n359=true ∧
  run [n340,n339,n337,n338,n335] 40 n360=true ∧
  run [n319] 40 n361=true ∧
  run [n358] 40 n362=true ∧
  run [n316] 40 n363=true ∧
  run [n359,n360,n361,n362] 40 n364=true ∧
  run [] 40 n365=true ∧
  run [n301,n302,n303,n298] 40 n366=true ∧
  run [n315,n309] 40 n367=true ∧
  run [] 40 n368=true ∧
  run [] 40 n369=true ∧
  run [] 40 n370=true ∧
  run [n370,n369] 40 n371=true ∧
  run [] 40 n372=true ∧
  run [] 40 n373=true ∧
  run [] 40 n374=true ∧
  run [] 40 n375=true ∧
  run [n375] 40 n376=true ∧
  run [] 40 n377=true ∧
  run [] 40 n378=true ∧
  run [n378,n376,n377] 40 n379=true ∧
  run [] 40 n380=true ∧
  run [] 40 n381=true ∧
  run [] 40 n382=true ∧
  run [n381,n382,n380] 40 n383=true ∧
  run [n379] 40 n384=true ∧
  run [n374] 40 n385=true ∧
  run [] 40 n386=true ∧
  run [n386] 40 n387=true ∧
  run [] 40 n388=true ∧
  run [] 40 n389=true ∧
  run [n389,n388] 40 n390=true ∧
  run [] 40 n391=true ∧
  run [] 40 n392=true ∧
  run [n392,n391] 40 n393=true ∧
  run [] 40 n394=true ∧
  run [] 40 n395=true ∧
  run [n394,n393] 40 n396=true ∧
  run [n390,n395,n396] 40 n397=true ∧
  run [] 40 n398=true ∧
  run [n387,n397] 40 n399=true ∧
  run [n384,n385,n383] 40 n400=true ∧
  run [] 40 n401=true ∧
  run [] 40 n402=true ∧
  run [] 40 n403=true ∧
  run [n403,n402] 40 n404=true ∧
  run [n401,n404] 40 n405=true ∧
  run [] 40 n406=true ∧
  run [n368] 40 n407=true ∧
  run [n373] 40 n408=true ∧
  run [] 40 n409=true ∧
  run [n398,n399,n400] 40 n410=true ∧
  run [] 40 n411=true ∧
  run [] 40 n412=true ∧
  run [n412] 40 n413=true ∧
  run [n413] 40 n414=true ∧
  run [] 40 n415=true ∧
  run [n414] 40 n416=true ∧
  run [] 40 n417=true ∧
  run [] 40 n418=true ∧
  run [] 40 n419=true := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group5 :
  run [n419] 40 n420=true ∧
  run [n420] 40 n421=true ∧
  run [] 40 n422=true ∧
  run [n422] 40 n423=true ∧
  run [] 40 n424=true ∧
  run [n421] 40 n425=true ∧
  run [n411] 40 n426=true ∧
  run [n418] 40 n427=true ∧
  run [n423] 40 n428=true ∧
  run [] 40 n429=true ∧
  run [] 40 n430=true ∧
  run [n363,n364,n365,n366,n367,n274,n275] 40 n431=true ∧
  run [] 40 n432=true ∧
  run [n130] 40 n433=true ∧
  run [n430] 40 n434=true ∧
  run [n424,n425,n426,n427,n428,n429,n415,n416,n417] 40 n435=true ∧
  run [n270] 40 n436=true ∧
  run [n271] 40 n437=true ∧
  run [] 40 n438=true ∧
  run [n261,n262,n263,n264,n265,n266,n267,n268,n269] 40 n439=true ∧
  run [n405,n406,n407,n408,n409,n410,n372,n371] 40 n440=true ∧
  run [n272] 40 n441=true ∧
  run [] 40 n442=true ∧
  run [] 40 n443=true ∧
  run [n442] 40 n444=true ∧
  run [] 40 n445=true ∧
  run [] 40 n446=true ∧
  run [] 40 n447=true ∧
  run [n446] 40 n448=true ∧
  run [] 40 n449=true ∧
  run [] 40 n450=true ∧
  run [n443,n444,n445] 40 n451=true ∧
  run [n447,n448,n449,n450] 40 n452=true ∧
  run [] 40 n453=true ∧
  run [] 40 n454=true ∧
  run [] 40 n455=true ∧
  run [] 40 n456=true ∧
  run [] 40 n457=true ∧
  run [] 40 n458=true ∧
  run [n458,n457] 40 n459=true ∧
  run [] 40 n460=true ∧
  run [n460] 40 n461=true ∧
  run [] 40 n462=true ∧
  run [] 40 n463=true ∧
  run [] 40 n464=true ∧
  run [] 40 n465=true ∧
  run [] 40 n466=true ∧
  run [n464,n465,n466] 40 n467=true ∧
  run [n461,n462,n463] 40 n468=true ∧
  run [] 40 n469=true ∧
  run [] 40 n470=true ∧
  run [] 40 n471=true ∧
  run [] 40 n472=true ∧
  run [n470,n471] 40 n473=true ∧
  run [] 40 n474=true ∧
  run [] 40 n475=true ∧
  run [n475] 40 n476=true ∧
  run [n476] 40 n477=true ∧
  run [n474] 40 n478=true ∧
  run [] 40 n479=true ∧
  run [] 40 n480=true ∧
  run [n478,n479,n477] 40 n481=true ∧
  run [] 40 n482=true ∧
  run [n482] 40 n483=true ∧
  run [] 40 n484=true ∧
  run [n483,n484] 40 n485=true ∧
  run [] 40 n486=true ∧
  run [n486] 40 n487=true ∧
  run [] 40 n488=true ∧
  run [n488,n485,n487] 40 n489=true ∧
  run [] 40 n490=true ∧
  run [n490] 40 n491=true ∧
  run [] 40 n492=true ∧
  run [] 40 n493=true ∧
  run [n492] 40 n494=true ∧
  run [] 40 n495=true ∧
  run [] 40 n496=true ∧
  run [] 40 n497=true ∧
  run [n497] 40 n498=true ∧
  run [n496] 40 n499=true ∧
  run [] 40 n500=true ∧
  run [n498,n499] 40 n501=true ∧
  run [n500] 40 n502=true ∧
  run [n501,n502] 40 n503=true := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group6 :
  run [n503] 40 n504=true ∧
  run [n504,n495] 40 n505=true ∧
  run [n494,n493] 40 n506=true ∧
  run [] 40 n507=true ∧
  run [] 40 n508=true ∧
  run [n508] 40 n509=true ∧
  run [n509] 40 n510=true ∧
  run [] 40 n511=true ∧
  run [] 40 n512=true ∧
  run [n512] 40 n513=true ∧
  run [] 40 n514=true ∧
  run [] 40 n515=true ∧
  run [] 40 n516=true ∧
  run [n513] 40 n517=true ∧
  run [n514,n515] 40 n518=true ∧
  run [] 40 n519=true ∧
  run [n516,n517,n518,n519] 40 n520=true ∧
  run [] 40 n521=true ∧
  run [n520,n521] 40 n522=true ∧
  run [n510,n511] 40 n523=true ∧
  run [n505,n506,n507] 40 n524=true ∧
  run [] 40 n525=true ∧
  run [] 40 n526=true ∧
  run [] 40 n527=true ∧
  run [n527] 40 n528=true ∧
  run [] 40 n529=true ∧
  run [n525] 40 n530=true ∧
  run [n529,n528] 40 n531=true ∧
  run [n530,n531,n526] 40 n532=true ∧
  run [n481,n480] 40 n533=true ∧
  run [n472,n473] 40 n534=true ∧
  run [n532] 40 n535=true ∧
  run [n522,n523,n524] 40 n536=true ∧
  run [n491] 40 n537=true ∧
  run [] 40 n538=true ∧
  run [] 40 n539=true ∧
  run [n538,n539] 40 n540=true ∧
  run [n540] 40 n541=true ∧
  run [] 40 n542=true ∧
  run [] 40 n543=true ∧
  run [n542,n541] 40 n544=true ∧
  run [] 40 n545=true ∧
  run [] 40 n546=true ∧
  run [n543,n544,n545] 40 n547=true ∧
  run [n533,n534,n535,n536,n537,n489] 40 n548=true ∧
  run [n546] 40 n549=true ∧
  run [] 40 n550=true ∧
  run [] 40 n551=true ∧
  run [] 40 n552=true ∧
  run [] 40 n553=true ∧
  run [] 40 n554=true ∧
  run [] 40 n555=true ∧
  run [n552] 40 n556=true ∧
  run [n553,n554,n555] 40 n557=true ∧
  run [n431,n432,n433,n434,n435,n436,n437,n438,n439,n440,n441,n273] 40 n558=true ∧
  run [n467,n468,n469] 40 n559=true ∧
  run [n451,n452,n453,n454,n455,n456] 40 n560=true ∧
  run [n547,n548,n549,n550,n551] 40 n561=true ∧
  run [] 40 n562=true ∧
  run [n459] 40 n563=true ∧
  run [] 40 n564=true ∧
  run [] 40 n565=true ∧
  run [] 40 n566=true ∧
  run [] 40 n567=true ∧
  run [] 40 n568=true ∧
  run [n568] 40 n569=true ∧
  run [n566,n567] 40 n570=true ∧
  run [] 40 n571=true ∧
  run [] 40 n572=true ∧
  run [] 40 n573=true ∧
  run [] 40 n574=true ∧
  run [] 40 n575=true ∧
  run [n575] 40 n576=true ∧
  run [n576] 40 n577=true ∧
  run [n574] 40 n578=true ∧
  run [] 40 n579=true ∧
  run [] 40 n580=true ∧
  run [n579,n580] 40 n581=true ∧
  run [n578,n577] 40 n582=true ∧
  run [n581,n582,n573] 40 n583=true ∧
  run [] 40 n584=true ∧
  run [n584] 40 n585=true ∧
  run [] 40 n586=true ∧
  run [n585] 40 n587=true := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group7 :
  run [n583] 40 n588=true ∧
  run [] 40 n589=true ∧
  run [n586,n587,n588] 40 n590=true ∧
  run [] 40 n591=true ∧
  run [n589,n590,n591] 40 n592=true ∧
  run [n569,n570,n571] 40 n593=true ∧
  run [] 40 n594=true ∧
  run [] 40 n595=true ∧
  run [] 40 n596=true ∧
  run [] 40 n597=true ∧
  run [n597,n596] 40 n598=true ∧
  run [] 40 n599=true ∧
  run [] 40 n600=true ∧
  run [n556,n557,n558,n559,n560,n561,n562,n563,n564,n565] 40 n601=true ∧
  run [n599,n598] 40 n602=true ∧
  run [] 40 n603=true ∧
  run [n592,n593,n572] 40 n604=true ∧
  run [n595,n594] 40 n605=true ∧
  run [] 40 n606=true ∧
  run [n606] 40 n607=true ∧
  run [n607] 40 n608=true ∧
  run [n608] 40 n609=true ∧
  run [] 40 n610=true ∧
  run [n609] 40 n611=true ∧
  run [] 40 n612=true ∧
  run [] 40 n613=true ∧
  run [] 40 n614=true ∧
  run [] 40 n615=true ∧
  run [] 40 n616=true ∧
  run [] 40 n617=true ∧
  run [n615,n616,n617] 40 n618=true ∧
  run [n618] 40 n619=true ∧
  run [n619] 40 n620=true ∧
  run [] 40 n621=true ∧
  run [n620] 40 n622=true ∧
  run [n621,n622] 40 n623=true ∧
  run [n623] 40 n624=true ∧
  run [] 40 n625=true ∧
  run [n612,n613,n610,n611] 40 n626=true ∧
  run [n614] 40 n627=true ∧
  run [] 40 n628=true ∧
  run [] 40 n629=true ∧
  run [] 40 n630=true ∧
  run [n630] 40 n631=true ∧
  run [n624,n625,n626,n627,n628,n629] 40 n632=true ∧
  run [] 40 n633=true ∧
  run [] 40 n634=true ∧
  run [] 40 n635=true ∧
  run [] 40 n636=true ∧
  run [] 40 n637=true ∧
  run [] 40 n638=true ∧
  run [] 40 n639=true ∧
  run [] 40 n640=true ∧
  run [] 40 n641=true ∧
  run [n641] 40 n642=true ∧
  run [] 40 n643=true ∧
  run [] 40 n644=true ∧
  run [n642] 40 n645=true ∧
  run [] 40 n646=true ∧
  run [] 40 n647=true ∧
  run [] 40 n648=true ∧
  run [n646] 40 n649=true ∧
  run [] 40 n650=true ∧
  run [] 40 n651=true ∧
  run [n647,n648,n649] 40 n652=true ∧
  run [] 40 n653=true ∧
  run [] 40 n654=true ∧
  run [] 40 n655=true ∧
  run [] 40 n656=true ∧
  run [] 40 n657=true ∧
  run [n645,n643,n644] 40 n658=true ∧
  run [n653,n654,n650,n651,n652] 40 n659=true ∧
  run [n656] 40 n660=true ∧
  run [] 40 n661=true ∧
  run [] 40 n662=true ∧
  run [n661,n662] 40 n663=true ∧
  run [n657,n658,n659,n660,n655] 40 n664=true ∧
  run [n663,n664] 40 n665=true ∧
  run [n636] 40 n666=true ∧
  run [n638,n639,n640,n637] 40 n667=true ∧
  run [n635] 40 n668=true ∧
  run [n665,n666,n667,n668] 40 n669=true ∧
  run [n631,n632,n633,n634] 40 n670=true ∧
  run [n600,n601,n602,n603,n604,n605] 40 n671=true := by
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem group8 :
  run [n127,n128,n129,n122] 40 n672=true ∧
  run [n670,n671,n672,n669] 40 n673=true := by
  refine ⟨?_ , ?_ ⟩
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tree : Closes n673 := by
  have z0 : Closes n0 := certify _ 40 baseCover group0.1
  have z1 : Closes n1 := certify _ 40 baseCover group0.2.1
  have z2 : Closes n2 := certify _ 40 (extendCover z0 baseCover) group0.2.2.1
  have z3 : Closes n3 := certify _ 40 baseCover group0.2.2.2.1
  have z4 : Closes n4 := certify _ 40 baseCover group0.2.2.2.2.1
  have z5 : Closes n5 := certify _ 40 (extendCover z1 (extendCover z2 baseCover)) group0.2.2.2.2.2.1
  have z6 : Closes n6 := certify _ 40 baseCover group0.2.2.2.2.2.2.1
  have z7 : Closes n7 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.1
  have z8 : Closes n8 := certify _ 40 (extendCover z3 (extendCover z4 (extendCover z5 (extendCover z6 baseCover)))) group0.2.2.2.2.2.2.2.2.1
  have z9 : Closes n9 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.1
  have z10 : Closes n10 := certify _ 40 (extendCover z9 baseCover) group0.2.2.2.2.2.2.2.2.2.2.1
  have z11 : Closes n11 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.1
  have z12 : Closes n12 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z13 : Closes n13 := certify _ 40 (extendCover z10 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z14 : Closes n14 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z15 : Closes n15 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z16 : Closes n16 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z17 : Closes n17 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z18 : Closes n18 := certify _ 40 (extendCover z17 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z19 : Closes n19 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z20 : Closes n20 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z21 : Closes n21 := certify _ 40 (extendCover z19 (extendCover z20 baseCover)) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z22 : Closes n22 := certify _ 40 (extendCover z21 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z23 : Closes n23 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z24 : Closes n24 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z25 : Closes n25 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z26 : Closes n26 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z27 : Closes n27 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z28 : Closes n28 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z29 : Closes n29 := certify _ 40 (extendCover z27 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z30 : Closes n30 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z31 : Closes n31 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z32 : Closes n32 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z33 : Closes n33 := certify _ 40 (extendCover z32 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z34 : Closes n34 := certify _ 40 (extendCover z30 (extendCover z31 (extendCover z28 (extendCover z29 baseCover)))) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z35 : Closes n35 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z36 : Closes n36 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z37 : Closes n37 := certify _ 40 (extendCover z26 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z38 : Closes n38 := certify _ 40 (extendCover z33 (extendCover z34 (extendCover z35 (extendCover z36 (extendCover z37 baseCover))))) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z39 : Closes n39 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z40 : Closes n40 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z41 : Closes n41 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z42 : Closes n42 := certify _ 40 (extendCover z38 (extendCover z39 (extendCover z40 baseCover))) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z43 : Closes n43 := certify _ 40 (extendCover z25 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z44 : Closes n44 := certify _ 40 (extendCover z41 (extendCover z42 (extendCover z43 (extendCover z23 (extendCover z24 baseCover))))) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z45 : Closes n45 := certify _ 40 (extendCover z18 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z46 : Closes n46 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z47 : Closes n47 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z48 : Closes n48 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z49 : Closes n49 := certify _ 40 (extendCover z48 (extendCover z47 baseCover)) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z50 : Closes n50 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z51 : Closes n51 := certify _ 40 (extendCover z50 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z52 : Closes n52 := certify _ 40 (extendCover z51 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z53 : Closes n53 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z54 : Closes n54 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z55 : Closes n55 := certify _ 40 (extendCover z54 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z56 : Closes n56 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z57 : Closes n57 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z58 : Closes n58 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z59 : Closes n59 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z60 : Closes n60 := certify _ 40 (extendCover z58 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z61 : Closes n61 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z62 : Closes n62 := certify _ 40 (extendCover z60 (extendCover z59 baseCover)) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z63 : Closes n63 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z64 : Closes n64 := certify _ 40 (extendCover z57 (extendCover z55 (extendCover z56 (extendCover z49 (extendCover z46 (extendCover z52 (extendCover z53 baseCover))))))) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z65 : Closes n65 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z66 : Closes n66 := certify _ 40 (extendCover z62 (extendCover z61 baseCover)) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z67 : Closes n67 := certify _ 40 (extendCover z44 (extendCover z45 (extendCover z22 baseCover))) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z68 : Closes n68 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z69 : Closes n69 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z70 : Closes n70 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z71 : Closes n71 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z72 : Closes n72 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z73 : Closes n73 := certify _ 40 (extendCover z72 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z74 : Closes n74 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z75 : Closes n75 := certify _ 40 (extendCover z74 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z76 : Closes n76 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z77 : Closes n77 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z78 : Closes n78 := certify _ 40 (extendCover z76 (extendCover z77 (extendCover z75 baseCover))) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z79 : Closes n79 := certify _ 40 (extendCover z73 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z80 : Closes n80 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z81 : Closes n81 := certify _ 40 (extendCover z80 baseCover) group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z82 : Closes n82 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z83 : Closes n83 := certify _ 40 baseCover group0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have z84 : Closes n84 := certify _ 40 (extendCover z81 baseCover) group1.1
  have z85 : Closes n85 := certify _ 40 (extendCover z83 (extendCover z82 baseCover)) group1.2.1
  have z86 : Closes n86 := certify _ 40 (extendCover z84 (extendCover z85 (extendCover z78 (extendCover z79 baseCover)))) group1.2.2.1
  have z87 : Closes n87 := certify _ 40 (extendCover z71 baseCover) group1.2.2.2.1
  have z88 : Closes n88 := certify _ 40 (extendCover z70 baseCover) group1.2.2.2.2.1
  have z89 : Closes n89 := certify _ 40 (extendCover z86 baseCover) group1.2.2.2.2.2.1
  have z90 : Closes n90 := certify _ 40 baseCover group1.2.2.2.2.2.2.1
  have z91 : Closes n91 := certify _ 40 (extendCover z16 baseCover) group1.2.2.2.2.2.2.2.1
  have z92 : Closes n92 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.1
  have z93 : Closes n93 := certify _ 40 (extendCover z63 (extendCover z64 (extendCover z65 (extendCover z66 (extendCover z67 baseCover))))) group1.2.2.2.2.2.2.2.2.2.1
  have z94 : Closes n94 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.1
  have z95 : Closes n95 := certify _ 40 (extendCover z90 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.1
  have z96 : Closes n96 := certify _ 40 (extendCover z87 (extendCover z88 (extendCover z89 (extendCover z68 (extendCover z69 baseCover))))) group1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z97 : Closes n97 := certify _ 40 (extendCover z12 (extendCover z13 (extendCover z14 (extendCover z11 baseCover)))) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z98 : Closes n98 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z99 : Closes n99 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z100 : Closes n100 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z101 : Closes n101 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z102 : Closes n102 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z103 : Closes n103 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z104 : Closes n104 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z105 : Closes n105 := certify _ 40 (extendCover z102 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z106 : Closes n106 := certify _ 40 (extendCover z104 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z107 : Closes n107 := certify _ 40 (extendCover z100 (extendCover z101 baseCover)) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z108 : Closes n108 := certify _ 40 (extendCover z105 (extendCover z106 (extendCover z107 (extendCover z103 baseCover)))) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z109 : Closes n109 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z110 : Closes n110 := certify _ 40 (extendCover z91 (extendCover z92 (extendCover z93 (extendCover z94 (extendCover z95 (extendCover z96 (extendCover z97 (extendCover z15 baseCover)))))))) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z111 : Closes n111 := certify _ 40 (extendCover z98 (extendCover z99 baseCover)) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z112 : Closes n112 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z113 : Closes n113 := certify _ 40 (extendCover z108 (extendCover z109 baseCover)) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z114 : Closes n114 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z115 : Closes n115 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z116 : Closes n116 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z117 : Closes n117 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z118 : Closes n118 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z119 : Closes n119 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z120 : Closes n120 := certify _ 40 (extendCover z110 (extendCover z111 (extendCover z112 (extendCover z113 (extendCover z114 (extendCover z115 (extendCover z116 (extendCover z117 (extendCover z118 baseCover))))))))) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z121 : Closes n121 := certify _ 40 (extendCover z7 (extendCover z8 baseCover)) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z122 : Closes n122 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z123 : Closes n123 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z124 : Closes n124 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z125 : Closes n125 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z126 : Closes n126 := certify _ 40 (extendCover z124 (extendCover z125 baseCover)) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z127 : Closes n127 := certify _ 40 (extendCover z119 (extendCover z120 (extendCover z121 baseCover))) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z128 : Closes n128 := certify _ 40 (extendCover z126 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z129 : Closes n129 := certify _ 40 (extendCover z123 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z130 : Closes n130 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z131 : Closes n131 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z132 : Closes n132 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z133 : Closes n133 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z134 : Closes n134 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z135 : Closes n135 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z136 : Closes n136 := certify _ 40 (extendCover z135 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z137 : Closes n137 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z138 : Closes n138 := certify _ 40 (extendCover z137 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z139 : Closes n139 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z140 : Closes n140 := certify _ 40 (extendCover z138 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z141 : Closes n141 := certify _ 40 (extendCover z133 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z142 : Closes n142 := certify _ 40 (extendCover z136 (extendCover z134 baseCover)) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z143 : Closes n143 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z144 : Closes n144 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z145 : Closes n145 := certify _ 40 (extendCover z143 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z146 : Closes n146 := certify _ 40 (extendCover z144 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z147 : Closes n147 := certify _ 40 (extendCover z145 (extendCover z146 baseCover)) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z148 : Closes n148 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z149 : Closes n149 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z150 : Closes n150 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z151 : Closes n151 := certify _ 40 (extendCover z150 (extendCover z149 baseCover)) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z152 : Closes n152 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z153 : Closes n153 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z154 : Closes n154 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z155 : Closes n155 := certify _ 40 (extendCover z154 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z156 : Closes n156 := certify _ 40 (extendCover z155 baseCover) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z157 : Closes n157 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z158 : Closes n158 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z159 : Closes n159 := certify _ 40 (extendCover z156 (extendCover z157 (extendCover z153 baseCover))) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z160 : Closes n160 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z161 : Closes n161 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z162 : Closes n162 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z163 : Closes n163 := certify _ 40 (extendCover z161 (extendCover z160 baseCover)) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z164 : Closes n164 := certify _ 40 (extendCover z158 (extendCover z159 baseCover)) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z165 : Closes n165 := certify _ 40 (extendCover z162 (extendCover z163 baseCover)) group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z166 : Closes n166 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z167 : Closes n167 := certify _ 40 baseCover group1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have z168 : Closes n168 := certify _ 40 baseCover group2.1
  have z169 : Closes n169 := certify _ 40 (extendCover z168 baseCover) group2.2.1
  have z170 : Closes n170 := certify _ 40 baseCover group2.2.2.1
  have z171 : Closes n171 := certify _ 40 baseCover group2.2.2.2.1
  have z172 : Closes n172 := certify _ 40 baseCover group2.2.2.2.2.1
  have z173 : Closes n173 := certify _ 40 baseCover group2.2.2.2.2.2.1
  have z174 : Closes n174 := certify _ 40 (extendCover z173 baseCover) group2.2.2.2.2.2.2.1
  have z175 : Closes n175 := certify _ 40 (extendCover z174 baseCover) group2.2.2.2.2.2.2.2.1
  have z176 : Closes n176 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.1
  have z177 : Closes n177 := certify _ 40 (extendCover z175 (extendCover z172 baseCover)) group2.2.2.2.2.2.2.2.2.2.1
  have z178 : Closes n178 := certify _ 40 (extendCover z171 baseCover) group2.2.2.2.2.2.2.2.2.2.2.1
  have z179 : Closes n179 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.1
  have z180 : Closes n180 := certify _ 40 (extendCover z179 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z181 : Closes n181 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z182 : Closes n182 := certify _ 40 (extendCover z181 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z183 : Closes n183 := certify _ 40 (extendCover z180 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z184 : Closes n184 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z185 : Closes n185 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z186 : Closes n186 := certify _ 40 (extendCover z185 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z187 : Closes n187 := certify _ 40 (extendCover z186 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z188 : Closes n188 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z189 : Closes n189 := certify _ 40 (extendCover z188 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z190 : Closes n190 := certify _ 40 (extendCover z189 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z191 : Closes n191 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z192 : Closes n192 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z193 : Closes n193 := certify _ 40 (extendCover z187 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z194 : Closes n194 := certify _ 40 (extendCover z190 (extendCover z191 (extendCover z192 baseCover))) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z195 : Closes n195 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z196 : Closes n196 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z197 : Closes n197 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z198 : Closes n198 := certify _ 40 (extendCover z195 (extendCover z196 (extendCover z197 baseCover))) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z199 : Closes n199 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z200 : Closes n200 := certify _ 40 (extendCover z198 (extendCover z199 baseCover)) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z201 : Closes n201 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z202 : Closes n202 := certify _ 40 (extendCover z200 (extendCover z201 baseCover)) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z203 : Closes n203 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z204 : Closes n204 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z205 : Closes n205 := certify _ 40 (extendCover z184 (extendCover z182 (extendCover z183 baseCover))) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z206 : Closes n206 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z207 : Closes n207 := certify _ 40 (extendCover z193 (extendCover z194 baseCover)) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z208 : Closes n208 := certify _ 40 (extendCover z203 (extendCover z204 (extendCover z205 (extendCover z206 (extendCover z207 (extendCover z202 baseCover)))))) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z209 : Closes n209 := certify _ 40 (extendCover z208 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z210 : Closes n210 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z211 : Closes n211 := certify _ 40 (extendCover z210 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z212 : Closes n212 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z213 : Closes n213 := certify _ 40 (extendCover z211 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z214 : Closes n214 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z215 : Closes n215 := certify _ 40 (extendCover z214 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z216 : Closes n216 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z217 : Closes n217 := certify _ 40 (extendCover z216 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z218 : Closes n218 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z219 : Closes n219 := certify _ 40 (extendCover z218 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z220 : Closes n220 := certify _ 40 (extendCover z219 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z221 : Closes n221 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z222 : Closes n222 := certify _ 40 (extendCover z221 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z223 : Closes n223 := certify _ 40 (extendCover z222 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z224 : Closes n224 := certify _ 40 (extendCover z223 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z225 : Closes n225 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z226 : Closes n226 := certify _ 40 (extendCover z225 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z227 : Closes n227 := certify _ 40 (extendCover z226 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z228 : Closes n228 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z229 : Closes n229 := certify _ 40 (extendCover z227 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z230 : Closes n230 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z231 : Closes n231 := certify _ 40 (extendCover z230 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z232 : Closes n232 := certify _ 40 (extendCover z228 (extendCover z229 baseCover)) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z233 : Closes n233 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z234 : Closes n234 := certify _ 40 (extendCover z233 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z235 : Closes n235 := certify _ 40 (extendCover z231 (extendCover z232 baseCover)) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z236 : Closes n236 := certify _ 40 (extendCover z235 (extendCover z234 baseCover)) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z237 : Closes n237 := certify _ 40 (extendCover z224 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z238 : Closes n238 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z239 : Closes n239 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z240 : Closes n240 := certify _ 40 (extendCover z239 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z241 : Closes n241 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z242 : Closes n242 := certify _ 40 (extendCover z220 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z243 : Closes n243 := certify _ 40 (extendCover z240 (extendCover z241 baseCover)) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z244 : Closes n244 := certify _ 40 baseCover group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z245 : Closes n245 := certify _ 40 (extendCover z236 (extendCover z237 (extendCover z238 baseCover))) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z246 : Closes n246 := certify _ 40 (extendCover z242 (extendCover z243 (extendCover z244 (extendCover z245 baseCover)))) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z247 : Closes n247 := certify _ 40 (extendCover z209 (extendCover z176 (extendCover z177 (extendCover z178 baseCover)))) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z248 : Closes n248 := certify _ 40 (extendCover z217 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z249 : Closes n249 := certify _ 40 (extendCover z215 baseCover) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z250 : Closes n250 := certify _ 40 (extendCover z213 (extendCover z212 baseCover)) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z251 : Closes n251 := certify _ 40 (extendCover z169 (extendCover z170 baseCover)) group2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have z252 : Closes n252 := certify _ 40 baseCover group3.1
  have z253 : Closes n253 := certify _ 40 (extendCover z252 baseCover) group3.2.1
  have z254 : Closes n254 := certify _ 40 baseCover group3.2.2.1
  have z255 : Closes n255 := certify _ 40 baseCover group3.2.2.2.1
  have z256 : Closes n256 := certify _ 40 baseCover group3.2.2.2.2.1
  have z257 : Closes n257 := certify _ 40 (extendCover z254 baseCover) group3.2.2.2.2.2.1
  have z258 : Closes n258 := certify _ 40 (extendCover z256 (extendCover z255 baseCover)) group3.2.2.2.2.2.2.1
  have z259 : Closes n259 := certify _ 40 (extendCover z257 (extendCover z258 baseCover)) group3.2.2.2.2.2.2.2.1
  have z260 : Closes n260 := certify _ 40 (extendCover z253 baseCover) group3.2.2.2.2.2.2.2.2.1
  have z261 : Closes n261 := certify _ 40 (extendCover z247 (extendCover z248 (extendCover z249 (extendCover z250 (extendCover z251 (extendCover z246 baseCover)))))) group3.2.2.2.2.2.2.2.2.2.1
  have z262 : Closes n262 := certify _ 40 (extendCover z260 (extendCover z259 baseCover)) group3.2.2.2.2.2.2.2.2.2.2.1
  have z263 : Closes n263 := certify _ 40 (extendCover z152 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.1
  have z264 : Closes n264 := certify _ 40 (extendCover z148 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z265 : Closes n265 := certify _ 40 (extendCover z147 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z266 : Closes n266 := certify _ 40 (extendCover z151 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z267 : Closes n267 := certify _ 40 (extendCover z164 (extendCover z165 (extendCover z166 (extendCover z167 baseCover)))) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z268 : Closes n268 := certify _ 40 (extendCover z141 (extendCover z142 (extendCover z139 (extendCover z140 baseCover)))) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z269 : Closes n269 := certify _ 40 (extendCover z131 (extendCover z132 baseCover)) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z270 : Closes n270 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z271 : Closes n271 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z272 : Closes n272 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z273 : Closes n273 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z274 : Closes n274 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z275 : Closes n275 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z276 : Closes n276 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z277 : Closes n277 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z278 : Closes n278 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z279 : Closes n279 := certify _ 40 (extendCover z277 (extendCover z278 baseCover)) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z280 : Closes n280 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z281 : Closes n281 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z282 : Closes n282 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z283 : Closes n283 := certify _ 40 (extendCover z282 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z284 : Closes n284 := certify _ 40 (extendCover z283 (extendCover z281 baseCover)) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z285 : Closes n285 := certify _ 40 (extendCover z279 (extendCover z276 baseCover)) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z286 : Closes n286 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z287 : Closes n287 := certify _ 40 (extendCover z280 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z288 : Closes n288 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z289 : Closes n289 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z290 : Closes n290 := certify _ 40 (extendCover z288 (extendCover z289 baseCover)) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z291 : Closes n291 := certify _ 40 (extendCover z290 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z292 : Closes n292 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z293 : Closes n293 := certify _ 40 (extendCover z285 (extendCover z286 (extendCover z287 (extendCover z284 baseCover)))) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z294 : Closes n294 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z295 : Closes n295 := certify _ 40 (extendCover z294 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z296 : Closes n296 := certify _ 40 (extendCover z295 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z297 : Closes n297 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z298 : Closes n298 := certify _ 40 (extendCover z297 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z299 : Closes n299 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z300 : Closes n300 := certify _ 40 (extendCover z299 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z301 : Closes n301 := certify _ 40 (extendCover z296 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z302 : Closes n302 := certify _ 40 (extendCover z300 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z303 : Closes n303 := certify _ 40 (extendCover z291 (extendCover z292 (extendCover z293 baseCover))) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z304 : Closes n304 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z305 : Closes n305 := certify _ 40 (extendCover z304 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z306 : Closes n306 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z307 : Closes n307 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z308 : Closes n308 := certify _ 40 (extendCover z305 (extendCover z306 baseCover)) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z309 : Closes n309 := certify _ 40 (extendCover z307 (extendCover z308 baseCover)) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z310 : Closes n310 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z311 : Closes n311 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z312 : Closes n312 := certify _ 40 (extendCover z310 (extendCover z311 baseCover)) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z313 : Closes n313 := certify _ 40 (extendCover z312 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z314 : Closes n314 := certify _ 40 (extendCover z313 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z315 : Closes n315 := certify _ 40 (extendCover z314 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z316 : Closes n316 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z317 : Closes n317 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z318 : Closes n318 := certify _ 40 (extendCover z317 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z319 : Closes n319 := certify _ 40 (extendCover z318 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z320 : Closes n320 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z321 : Closes n321 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z322 : Closes n322 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z323 : Closes n323 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z324 : Closes n324 := certify _ 40 (extendCover z323 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z325 : Closes n325 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z326 : Closes n326 := certify _ 40 (extendCover z322 (extendCover z321 (extendCover z320 baseCover))) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z327 : Closes n327 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z328 : Closes n328 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z329 : Closes n329 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z330 : Closes n330 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z331 : Closes n331 := certify _ 40 (extendCover z330 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z332 : Closes n332 := certify _ 40 (extendCover z329 (extendCover z328 baseCover)) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z333 : Closes n333 := certify _ 40 (extendCover z331 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z334 : Closes n334 := certify _ 40 baseCover group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z335 : Closes n335 := certify _ 40 (extendCover z334 baseCover) group3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have z336 : Closes n336 := certify _ 40 baseCover group4.1
  have z337 : Closes n337 := certify _ 40 (extendCover z336 baseCover) group4.2.1
  have z338 : Closes n338 := certify _ 40 baseCover group4.2.2.1
  have z339 : Closes n339 := certify _ 40 baseCover group4.2.2.2.1
  have z340 : Closes n340 := certify _ 40 (extendCover z332 (extendCover z333 (extendCover z327 baseCover))) group4.2.2.2.2.1
  have z341 : Closes n341 := certify _ 40 baseCover group4.2.2.2.2.2.1
  have z342 : Closes n342 := certify _ 40 (extendCover z341 baseCover) group4.2.2.2.2.2.2.1
  have z343 : Closes n343 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.1
  have z344 : Closes n344 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.1
  have z345 : Closes n345 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.1
  have z346 : Closes n346 := certify _ 40 (extendCover z343 baseCover) group4.2.2.2.2.2.2.2.2.2.2.1
  have z347 : Closes n347 := certify _ 40 (extendCover z346 (extendCover z344 (extendCover z345 baseCover))) group4.2.2.2.2.2.2.2.2.2.2.2.1
  have z348 : Closes n348 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z349 : Closes n349 := certify _ 40 (extendCover z347 (extendCover z348 baseCover)) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z350 : Closes n350 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z351 : Closes n351 := certify _ 40 (extendCover z350 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z352 : Closes n352 := certify _ 40 (extendCover z351 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z353 : Closes n353 := certify _ 40 (extendCover z342 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z354 : Closes n354 := certify _ 40 (extendCover z352 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z355 : Closes n355 := certify _ 40 (extendCover z349 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z356 : Closes n356 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z357 : Closes n357 := certify _ 40 (extendCover z353 (extendCover z354 (extendCover z355 baseCover))) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z358 : Closes n358 := certify _ 40 (extendCover z356 (extendCover z357 baseCover)) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z359 : Closes n359 := certify _ 40 (extendCover z325 (extendCover z326 (extendCover z324 baseCover))) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z360 : Closes n360 := certify _ 40 (extendCover z340 (extendCover z339 (extendCover z337 (extendCover z338 (extendCover z335 baseCover))))) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z361 : Closes n361 := certify _ 40 (extendCover z319 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z362 : Closes n362 := certify _ 40 (extendCover z358 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z363 : Closes n363 := certify _ 40 (extendCover z316 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z364 : Closes n364 := certify _ 40 (extendCover z359 (extendCover z360 (extendCover z361 (extendCover z362 baseCover)))) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z365 : Closes n365 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z366 : Closes n366 := certify _ 40 (extendCover z301 (extendCover z302 (extendCover z303 (extendCover z298 baseCover)))) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z367 : Closes n367 := certify _ 40 (extendCover z315 (extendCover z309 baseCover)) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z368 : Closes n368 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z369 : Closes n369 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z370 : Closes n370 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z371 : Closes n371 := certify _ 40 (extendCover z370 (extendCover z369 baseCover)) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z372 : Closes n372 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z373 : Closes n373 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z374 : Closes n374 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z375 : Closes n375 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z376 : Closes n376 := certify _ 40 (extendCover z375 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z377 : Closes n377 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z378 : Closes n378 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z379 : Closes n379 := certify _ 40 (extendCover z378 (extendCover z376 (extendCover z377 baseCover))) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z380 : Closes n380 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z381 : Closes n381 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z382 : Closes n382 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z383 : Closes n383 := certify _ 40 (extendCover z381 (extendCover z382 (extendCover z380 baseCover))) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z384 : Closes n384 := certify _ 40 (extendCover z379 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z385 : Closes n385 := certify _ 40 (extendCover z374 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z386 : Closes n386 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z387 : Closes n387 := certify _ 40 (extendCover z386 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z388 : Closes n388 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z389 : Closes n389 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z390 : Closes n390 := certify _ 40 (extendCover z389 (extendCover z388 baseCover)) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z391 : Closes n391 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z392 : Closes n392 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z393 : Closes n393 := certify _ 40 (extendCover z392 (extendCover z391 baseCover)) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z394 : Closes n394 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z395 : Closes n395 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z396 : Closes n396 := certify _ 40 (extendCover z394 (extendCover z393 baseCover)) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z397 : Closes n397 := certify _ 40 (extendCover z390 (extendCover z395 (extendCover z396 baseCover))) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z398 : Closes n398 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z399 : Closes n399 := certify _ 40 (extendCover z387 (extendCover z397 baseCover)) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z400 : Closes n400 := certify _ 40 (extendCover z384 (extendCover z385 (extendCover z383 baseCover))) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z401 : Closes n401 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z402 : Closes n402 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z403 : Closes n403 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z404 : Closes n404 := certify _ 40 (extendCover z403 (extendCover z402 baseCover)) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z405 : Closes n405 := certify _ 40 (extendCover z401 (extendCover z404 baseCover)) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z406 : Closes n406 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z407 : Closes n407 := certify _ 40 (extendCover z368 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z408 : Closes n408 := certify _ 40 (extendCover z373 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z409 : Closes n409 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z410 : Closes n410 := certify _ 40 (extendCover z398 (extendCover z399 (extendCover z400 baseCover))) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z411 : Closes n411 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z412 : Closes n412 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z413 : Closes n413 := certify _ 40 (extendCover z412 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z414 : Closes n414 := certify _ 40 (extendCover z413 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z415 : Closes n415 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z416 : Closes n416 := certify _ 40 (extendCover z414 baseCover) group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z417 : Closes n417 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z418 : Closes n418 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z419 : Closes n419 := certify _ 40 baseCover group4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have z420 : Closes n420 := certify _ 40 (extendCover z419 baseCover) group5.1
  have z421 : Closes n421 := certify _ 40 (extendCover z420 baseCover) group5.2.1
  have z422 : Closes n422 := certify _ 40 baseCover group5.2.2.1
  have z423 : Closes n423 := certify _ 40 (extendCover z422 baseCover) group5.2.2.2.1
  have z424 : Closes n424 := certify _ 40 baseCover group5.2.2.2.2.1
  have z425 : Closes n425 := certify _ 40 (extendCover z421 baseCover) group5.2.2.2.2.2.1
  have z426 : Closes n426 := certify _ 40 (extendCover z411 baseCover) group5.2.2.2.2.2.2.1
  have z427 : Closes n427 := certify _ 40 (extendCover z418 baseCover) group5.2.2.2.2.2.2.2.1
  have z428 : Closes n428 := certify _ 40 (extendCover z423 baseCover) group5.2.2.2.2.2.2.2.2.1
  have z429 : Closes n429 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.1
  have z430 : Closes n430 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.1
  have z431 : Closes n431 := certify _ 40 (extendCover z363 (extendCover z364 (extendCover z365 (extendCover z366 (extendCover z367 (extendCover z274 (extendCover z275 baseCover))))))) group5.2.2.2.2.2.2.2.2.2.2.2.1
  have z432 : Closes n432 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z433 : Closes n433 := certify _ 40 (extendCover z130 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z434 : Closes n434 := certify _ 40 (extendCover z430 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z435 : Closes n435 := certify _ 40 (extendCover z424 (extendCover z425 (extendCover z426 (extendCover z427 (extendCover z428 (extendCover z429 (extendCover z415 (extendCover z416 (extendCover z417 baseCover))))))))) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z436 : Closes n436 := certify _ 40 (extendCover z270 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z437 : Closes n437 := certify _ 40 (extendCover z271 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z438 : Closes n438 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z439 : Closes n439 := certify _ 40 (extendCover z261 (extendCover z262 (extendCover z263 (extendCover z264 (extendCover z265 (extendCover z266 (extendCover z267 (extendCover z268 (extendCover z269 baseCover))))))))) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z440 : Closes n440 := certify _ 40 (extendCover z405 (extendCover z406 (extendCover z407 (extendCover z408 (extendCover z409 (extendCover z410 (extendCover z372 (extendCover z371 baseCover)))))))) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z441 : Closes n441 := certify _ 40 (extendCover z272 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z442 : Closes n442 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z443 : Closes n443 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z444 : Closes n444 := certify _ 40 (extendCover z442 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z445 : Closes n445 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z446 : Closes n446 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z447 : Closes n447 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z448 : Closes n448 := certify _ 40 (extendCover z446 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z449 : Closes n449 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z450 : Closes n450 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z451 : Closes n451 := certify _ 40 (extendCover z443 (extendCover z444 (extendCover z445 baseCover))) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z452 : Closes n452 := certify _ 40 (extendCover z447 (extendCover z448 (extendCover z449 (extendCover z450 baseCover)))) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z453 : Closes n453 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z454 : Closes n454 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z455 : Closes n455 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z456 : Closes n456 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z457 : Closes n457 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z458 : Closes n458 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z459 : Closes n459 := certify _ 40 (extendCover z458 (extendCover z457 baseCover)) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z460 : Closes n460 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z461 : Closes n461 := certify _ 40 (extendCover z460 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z462 : Closes n462 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z463 : Closes n463 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z464 : Closes n464 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z465 : Closes n465 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z466 : Closes n466 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z467 : Closes n467 := certify _ 40 (extendCover z464 (extendCover z465 (extendCover z466 baseCover))) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z468 : Closes n468 := certify _ 40 (extendCover z461 (extendCover z462 (extendCover z463 baseCover))) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z469 : Closes n469 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z470 : Closes n470 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z471 : Closes n471 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z472 : Closes n472 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z473 : Closes n473 := certify _ 40 (extendCover z470 (extendCover z471 baseCover)) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z474 : Closes n474 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z475 : Closes n475 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z476 : Closes n476 := certify _ 40 (extendCover z475 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z477 : Closes n477 := certify _ 40 (extendCover z476 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z478 : Closes n478 := certify _ 40 (extendCover z474 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z479 : Closes n479 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z480 : Closes n480 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z481 : Closes n481 := certify _ 40 (extendCover z478 (extendCover z479 (extendCover z477 baseCover))) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z482 : Closes n482 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z483 : Closes n483 := certify _ 40 (extendCover z482 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z484 : Closes n484 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z485 : Closes n485 := certify _ 40 (extendCover z483 (extendCover z484 baseCover)) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z486 : Closes n486 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z487 : Closes n487 := certify _ 40 (extendCover z486 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z488 : Closes n488 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z489 : Closes n489 := certify _ 40 (extendCover z488 (extendCover z485 (extendCover z487 baseCover))) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z490 : Closes n490 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z491 : Closes n491 := certify _ 40 (extendCover z490 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z492 : Closes n492 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z493 : Closes n493 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z494 : Closes n494 := certify _ 40 (extendCover z492 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z495 : Closes n495 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z496 : Closes n496 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z497 : Closes n497 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z498 : Closes n498 := certify _ 40 (extendCover z497 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z499 : Closes n499 := certify _ 40 (extendCover z496 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z500 : Closes n500 := certify _ 40 baseCover group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z501 : Closes n501 := certify _ 40 (extendCover z498 (extendCover z499 baseCover)) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z502 : Closes n502 := certify _ 40 (extendCover z500 baseCover) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z503 : Closes n503 := certify _ 40 (extendCover z501 (extendCover z502 baseCover)) group5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have z504 : Closes n504 := certify _ 40 (extendCover z503 baseCover) group6.1
  have z505 : Closes n505 := certify _ 40 (extendCover z504 (extendCover z495 baseCover)) group6.2.1
  have z506 : Closes n506 := certify _ 40 (extendCover z494 (extendCover z493 baseCover)) group6.2.2.1
  have z507 : Closes n507 := certify _ 40 baseCover group6.2.2.2.1
  have z508 : Closes n508 := certify _ 40 baseCover group6.2.2.2.2.1
  have z509 : Closes n509 := certify _ 40 (extendCover z508 baseCover) group6.2.2.2.2.2.1
  have z510 : Closes n510 := certify _ 40 (extendCover z509 baseCover) group6.2.2.2.2.2.2.1
  have z511 : Closes n511 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.1
  have z512 : Closes n512 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.1
  have z513 : Closes n513 := certify _ 40 (extendCover z512 baseCover) group6.2.2.2.2.2.2.2.2.2.1
  have z514 : Closes n514 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.1
  have z515 : Closes n515 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.1
  have z516 : Closes n516 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z517 : Closes n517 := certify _ 40 (extendCover z513 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z518 : Closes n518 := certify _ 40 (extendCover z514 (extendCover z515 baseCover)) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z519 : Closes n519 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z520 : Closes n520 := certify _ 40 (extendCover z516 (extendCover z517 (extendCover z518 (extendCover z519 baseCover)))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z521 : Closes n521 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z522 : Closes n522 := certify _ 40 (extendCover z520 (extendCover z521 baseCover)) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z523 : Closes n523 := certify _ 40 (extendCover z510 (extendCover z511 baseCover)) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z524 : Closes n524 := certify _ 40 (extendCover z505 (extendCover z506 (extendCover z507 baseCover))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z525 : Closes n525 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z526 : Closes n526 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z527 : Closes n527 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z528 : Closes n528 := certify _ 40 (extendCover z527 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z529 : Closes n529 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z530 : Closes n530 := certify _ 40 (extendCover z525 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z531 : Closes n531 := certify _ 40 (extendCover z529 (extendCover z528 baseCover)) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z532 : Closes n532 := certify _ 40 (extendCover z530 (extendCover z531 (extendCover z526 baseCover))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z533 : Closes n533 := certify _ 40 (extendCover z481 (extendCover z480 baseCover)) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z534 : Closes n534 := certify _ 40 (extendCover z472 (extendCover z473 baseCover)) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z535 : Closes n535 := certify _ 40 (extendCover z532 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z536 : Closes n536 := certify _ 40 (extendCover z522 (extendCover z523 (extendCover z524 baseCover))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z537 : Closes n537 := certify _ 40 (extendCover z491 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z538 : Closes n538 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z539 : Closes n539 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z540 : Closes n540 := certify _ 40 (extendCover z538 (extendCover z539 baseCover)) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z541 : Closes n541 := certify _ 40 (extendCover z540 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z542 : Closes n542 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z543 : Closes n543 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z544 : Closes n544 := certify _ 40 (extendCover z542 (extendCover z541 baseCover)) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z545 : Closes n545 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z546 : Closes n546 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z547 : Closes n547 := certify _ 40 (extendCover z543 (extendCover z544 (extendCover z545 baseCover))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z548 : Closes n548 := certify _ 40 (extendCover z533 (extendCover z534 (extendCover z535 (extendCover z536 (extendCover z537 (extendCover z489 baseCover)))))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z549 : Closes n549 := certify _ 40 (extendCover z546 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z550 : Closes n550 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z551 : Closes n551 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z552 : Closes n552 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z553 : Closes n553 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z554 : Closes n554 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z555 : Closes n555 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z556 : Closes n556 := certify _ 40 (extendCover z552 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z557 : Closes n557 := certify _ 40 (extendCover z553 (extendCover z554 (extendCover z555 baseCover))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z558 : Closes n558 := certify _ 40 (extendCover z431 (extendCover z432 (extendCover z433 (extendCover z434 (extendCover z435 (extendCover z436 (extendCover z437 (extendCover z438 (extendCover z439 (extendCover z440 (extendCover z441 (extendCover z273 baseCover)))))))))))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z559 : Closes n559 := certify _ 40 (extendCover z467 (extendCover z468 (extendCover z469 baseCover))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z560 : Closes n560 := certify _ 40 (extendCover z451 (extendCover z452 (extendCover z453 (extendCover z454 (extendCover z455 (extendCover z456 baseCover)))))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z561 : Closes n561 := certify _ 40 (extendCover z547 (extendCover z548 (extendCover z549 (extendCover z550 (extendCover z551 baseCover))))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z562 : Closes n562 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z563 : Closes n563 := certify _ 40 (extendCover z459 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z564 : Closes n564 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z565 : Closes n565 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z566 : Closes n566 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z567 : Closes n567 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z568 : Closes n568 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z569 : Closes n569 := certify _ 40 (extendCover z568 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z570 : Closes n570 := certify _ 40 (extendCover z566 (extendCover z567 baseCover)) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z571 : Closes n571 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z572 : Closes n572 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z573 : Closes n573 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z574 : Closes n574 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z575 : Closes n575 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z576 : Closes n576 := certify _ 40 (extendCover z575 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z577 : Closes n577 := certify _ 40 (extendCover z576 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z578 : Closes n578 := certify _ 40 (extendCover z574 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z579 : Closes n579 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z580 : Closes n580 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z581 : Closes n581 := certify _ 40 (extendCover z579 (extendCover z580 baseCover)) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z582 : Closes n582 := certify _ 40 (extendCover z578 (extendCover z577 baseCover)) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z583 : Closes n583 := certify _ 40 (extendCover z581 (extendCover z582 (extendCover z573 baseCover))) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z584 : Closes n584 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z585 : Closes n585 := certify _ 40 (extendCover z584 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z586 : Closes n586 := certify _ 40 baseCover group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z587 : Closes n587 := certify _ 40 (extendCover z585 baseCover) group6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have z588 : Closes n588 := certify _ 40 (extendCover z583 baseCover) group7.1
  have z589 : Closes n589 := certify _ 40 baseCover group7.2.1
  have z590 : Closes n590 := certify _ 40 (extendCover z586 (extendCover z587 (extendCover z588 baseCover))) group7.2.2.1
  have z591 : Closes n591 := certify _ 40 baseCover group7.2.2.2.1
  have z592 : Closes n592 := certify _ 40 (extendCover z589 (extendCover z590 (extendCover z591 baseCover))) group7.2.2.2.2.1
  have z593 : Closes n593 := certify _ 40 (extendCover z569 (extendCover z570 (extendCover z571 baseCover))) group7.2.2.2.2.2.1
  have z594 : Closes n594 := certify _ 40 baseCover group7.2.2.2.2.2.2.1
  have z595 : Closes n595 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.1
  have z596 : Closes n596 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.1
  have z597 : Closes n597 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.1
  have z598 : Closes n598 := certify _ 40 (extendCover z597 (extendCover z596 baseCover)) group7.2.2.2.2.2.2.2.2.2.2.1
  have z599 : Closes n599 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.1
  have z600 : Closes n600 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z601 : Closes n601 := certify _ 40 (extendCover z556 (extendCover z557 (extendCover z558 (extendCover z559 (extendCover z560 (extendCover z561 (extendCover z562 (extendCover z563 (extendCover z564 (extendCover z565 baseCover)))))))))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z602 : Closes n602 := certify _ 40 (extendCover z599 (extendCover z598 baseCover)) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z603 : Closes n603 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z604 : Closes n604 := certify _ 40 (extendCover z592 (extendCover z593 (extendCover z572 baseCover))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z605 : Closes n605 := certify _ 40 (extendCover z595 (extendCover z594 baseCover)) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z606 : Closes n606 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z607 : Closes n607 := certify _ 40 (extendCover z606 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z608 : Closes n608 := certify _ 40 (extendCover z607 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z609 : Closes n609 := certify _ 40 (extendCover z608 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z610 : Closes n610 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z611 : Closes n611 := certify _ 40 (extendCover z609 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z612 : Closes n612 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z613 : Closes n613 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z614 : Closes n614 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z615 : Closes n615 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z616 : Closes n616 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z617 : Closes n617 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z618 : Closes n618 := certify _ 40 (extendCover z615 (extendCover z616 (extendCover z617 baseCover))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z619 : Closes n619 := certify _ 40 (extendCover z618 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z620 : Closes n620 := certify _ 40 (extendCover z619 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z621 : Closes n621 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z622 : Closes n622 := certify _ 40 (extendCover z620 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z623 : Closes n623 := certify _ 40 (extendCover z621 (extendCover z622 baseCover)) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z624 : Closes n624 := certify _ 40 (extendCover z623 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z625 : Closes n625 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z626 : Closes n626 := certify _ 40 (extendCover z612 (extendCover z613 (extendCover z610 (extendCover z611 baseCover)))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z627 : Closes n627 := certify _ 40 (extendCover z614 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z628 : Closes n628 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z629 : Closes n629 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z630 : Closes n630 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z631 : Closes n631 := certify _ 40 (extendCover z630 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z632 : Closes n632 := certify _ 40 (extendCover z624 (extendCover z625 (extendCover z626 (extendCover z627 (extendCover z628 (extendCover z629 baseCover)))))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z633 : Closes n633 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z634 : Closes n634 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z635 : Closes n635 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z636 : Closes n636 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z637 : Closes n637 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z638 : Closes n638 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z639 : Closes n639 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z640 : Closes n640 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z641 : Closes n641 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z642 : Closes n642 := certify _ 40 (extendCover z641 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z643 : Closes n643 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z644 : Closes n644 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z645 : Closes n645 := certify _ 40 (extendCover z642 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z646 : Closes n646 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z647 : Closes n647 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z648 : Closes n648 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z649 : Closes n649 := certify _ 40 (extendCover z646 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z650 : Closes n650 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z651 : Closes n651 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z652 : Closes n652 := certify _ 40 (extendCover z647 (extendCover z648 (extendCover z649 baseCover))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z653 : Closes n653 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z654 : Closes n654 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z655 : Closes n655 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z656 : Closes n656 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z657 : Closes n657 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z658 : Closes n658 := certify _ 40 (extendCover z645 (extendCover z643 (extendCover z644 baseCover))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z659 : Closes n659 := certify _ 40 (extendCover z653 (extendCover z654 (extendCover z650 (extendCover z651 (extendCover z652 baseCover))))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z660 : Closes n660 := certify _ 40 (extendCover z656 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z661 : Closes n661 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z662 : Closes n662 := certify _ 40 baseCover group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z663 : Closes n663 := certify _ 40 (extendCover z661 (extendCover z662 baseCover)) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z664 : Closes n664 := certify _ 40 (extendCover z657 (extendCover z658 (extendCover z659 (extendCover z660 (extendCover z655 baseCover))))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z665 : Closes n665 := certify _ 40 (extendCover z663 (extendCover z664 baseCover)) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z666 : Closes n666 := certify _ 40 (extendCover z636 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z667 : Closes n667 := certify _ 40 (extendCover z638 (extendCover z639 (extendCover z640 (extendCover z637 baseCover)))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z668 : Closes n668 := certify _ 40 (extendCover z635 baseCover) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z669 : Closes n669 := certify _ 40 (extendCover z665 (extendCover z666 (extendCover z667 (extendCover z668 baseCover)))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z670 : Closes n670 := certify _ 40 (extendCover z631 (extendCover z632 (extendCover z633 (extendCover z634 baseCover)))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have z671 : Closes n671 := certify _ 40 (extendCover z600 (extendCover z601 (extendCover z602 (extendCover z603 (extendCover z604 (extendCover z605 baseCover)))))) group7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have z672 : Closes n672 := certify _ 40 (extendCover z127 (extendCover z128 (extendCover z129 (extendCover z122 baseCover)))) group8.1
  have z673 : Closes n673 := certify _ 40 (extendCover z670 (extendCover z671 (extendCover z672 (extendCover z669 baseCover)))) group8.2
  exact z673

end TernarySearch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro a R ha pr E free total _ one triple
  exact TernarySearch.root_math a R ha pr E free total one triple TernarySearch.tree
