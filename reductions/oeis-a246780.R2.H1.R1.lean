import OMAReductions.R_oeis_a246780_R2

-- Credit: @Deldor14
-- The motivating analytic split and earlier integer data are discussed at
-- https://github.com/lefttosolve2/open-math-agents/pull/57452#issuecomment-7271488997 .
namespace OMA.R_oeis_a246780_R2_H1_R1
namespace PrimeJumpPrefix64
open OMA.S_oeis_a246780

private theorem floor_from_powers (n p t : ℕ) (hn : 0< n)
    (low : (p+t)^n ≤ p^(n+1)) (hi : p^(n+1)<(p+t+1)^n) :
    ⌊(p:ℝ)^(1+1/(n:ℝ))⌋₊=p+t := by
  let z := (p:ℝ)^(1+1/(n:ℝ))
  have hz : 0≤ z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnR : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have eq : z^n=(p:ℝ)^(n+1) := by
    dsimp [z]
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    have e : (1+1/(n:ℝ))*n=((n+1:ℕ):ℝ) := by push_cast;field_simp
    rw [e,Real.rpow_natCast]
  apply (Nat.floor_eq_iff hz).mpr
  constructor
  · apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) hz hn.ne').mp
    rw [eq]
    exact_mod_cast low
  · apply (pow_lt_pow_iff_left₀ hz (by positivity) hn.ne').mp
    rw [eq]
    exact_mod_cast hi

private def rows : Array (ℕ × ℕ) := #[(0,0), (2,2), (3,2), (5,3), (7,4), (11,6), (13,6), (17,8), (19,8), (23,9), (29,11), (31,11), (37,12), (41,13), (43,13), (47,13), (53,14), (59,15), (61,15), (67,16), (71,16), (73,16), (79,17), (83,17), (89,18), (97,19), (101,19), (103,19), (107,19), (109,19), (113,19), (127,21), (131,21), (137,22), (139,21), (149,22), (151,22), (157,22), (163,23), (167,23), (173,23), (179,24), (181,23), (191,24), (193,24), (197,24), (199,24), (211,25), (223,26), (227,26), (229,26), (233,26), (239,26), (241,26), (251,27), (257,27), (263,27), (269,27), (271,27), (277,27), (281,27), (283,27), (293,28), (307,29), (311,29), (313,28)]

private def P (n : ℕ) := (rows[n]?.getD (0,0)).1
private def V (n : ℕ) := (rows[n]?.getD (0,0)).2

private def valid (n : ℕ) : Bool :=
  decide ((P (n+1)).Prime ∧ P n < P (n+1) ∧
    (∀ d : Fin (P (n+1)-P n), 0< d.val → ¬(P n+d.val).Prime) ∧
    (P n+V n)^n ≤ (P n)^(n+1) ∧ (P n)^(n+1) < (P n+V n+1)^n ∧
    (31≤ n → V (n+1)≤ V n+1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem all_rows : (List.range 64).all (fun i => valid (i+1))=true := by decide +kernel

private theorem cert (n : ℕ) (hn : 1≤ n) (bound : n≤64) :
    (P (n+1)).Prime ∧ P n < P (n+1) ∧
    (∀ d : Fin (P (n+1)-P n), 0< d.val → ¬(P n+d.val).Prime) ∧
    (P n+V n)^n ≤ (P n)^(n+1) ∧ (P n)^(n+1) < (P n+V n+1)^n ∧
    (31≤ n → V (n+1)≤ V n+1) := by
  have h := List.all_eq_true.mp all_rows (n-1) (List.mem_range.mpr (by omega))
  rw [show n-1+1=n by omega] at h
  exact of_decide_eq_true h

private theorem next_index {k p q : ℕ} (rank : Nat.nth Nat.Prime k=p)
    (pr : q.Prime) (lt : p< q) (gap : ∀ d : Fin (q-p), 0< d.val → ¬(p+d.val).Prime) :
    Nat.nth Nat.Prime (k+1)=q := by
  let x := Nat.nth Nat.Prime (k+1)
  have big : p< x := rank ▸ Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
  have xpr : x.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  by_contra! diff
  change x≠q at diff
  by_cases le : q< x
  · have := Nat.le_nth_of_lt_nth_succ le pr
    omega
  · have d : x-p< q-p := by omega
    have ex := gap ⟨x-p,d⟩ (by dsimp;omega)
    exact ex (by simpa [Nat.add_sub_of_le big.le] using xpr)

private theorem rank (k : ℕ) (top : k<64) : Nat.nth Nat.Prime k=P (k+1) := by
  induction k with
  | zero => rw [Nat.nth_prime_zero_eq_two];decide
  | succ k ih =>
    obtain ⟨pr,lt,gap,_⟩ := cert (k+1) (by omega) (by omega)
    exact next_index (ih (by omega)) pr lt gap

private theorem row_value (n : ℕ) (hn : 1≤ n) (top : n≤64) : b n=V n := by
  obtain ⟨_,_,_,lo,hi,_⟩ := cert n hn top
  have eq := rank (n-1) (by omega)
  rw [show n-1+1=n by omega] at eq
  unfold b
  rw [eq,floor_from_powers n _ _ hn lo hi,Nat.add_sub_cancel_left]

theorem initial_jumps (n : ℕ) (hn : 31≤ n) (top : n<64) : b (n+1) ≤ b n+1 := by
  rw [row_value (n+1) (by omega) (by omega),row_value n (by omega) (by omega)]
  exact (cert n (by omega) (by omega)).2.2.2.2.2 hn

theorem local_value (n u : ℕ) (hn : 0 < n) :
    let p := Nat.nth Nat.Prime (n-1)
    (p+u)^n ≤ p^(n+1) → p^(n+1) < (p+u+1)^n → b n = u := by
  intro p lo hi
  unfold b
  rw [floor_from_powers n p u hn lo hi,Nat.add_sub_cancel_left]

end PrimeJumpPrefix64
namespace PrimeJumpSlope
open OMA.S_oeis_a246780

private theorem root_cap {q k h n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (qsmall : q ≤ 2^h) (budget : k*h ≤ n) :
    (q:ℝ)^(1/(n:ℝ)) ≤ 1+1/(k:ℝ) := by
  have kpos : (0:ℝ)< k := by exact_mod_cast hk
  have npos : (0:ℝ)< n := by exact_mod_cast hn
  have base : (1:ℝ) ≤ 1+1/(k:ℝ) := le_add_of_nonneg_right (one_div_pos.mpr kpos).le
  have first : (2:ℝ) ≤ (1+1/(k:ℝ))^k := by
    have hb := one_add_mul_le_pow (a:=1/(k:ℝ)) (by linarith [one_div_pos.mpr kpos]) k
    rwa [show 1+(k:ℝ)*(1/(k:ℝ))=2 by field_simp <;> norm_num] at hb
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (by positivity) hn.ne').mp
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg q),one_div_mul_cancel npos.ne',Real.rpow_one]
  calc (q:ℝ) ≤ 2^h := by exact_mod_cast qsmall
       _ ≤ ((1+1/(k:ℝ))^k)^h := pow_le_pow_left₀ (by norm_num) first _
       _ ≤ (1+1/(k:ℝ))^n := by rw [←pow_mul];exact pow_le_pow_right₀ base budget

private theorem raw_step {p q n : ℕ} (hp : 0< p) (pq : p< q) (hn : 0< n)
    (reserve : 2*(q-p)+1 ≤ n) (root : (q:ℝ)^(1/(n:ℝ)) ≤ 1+1/(2*((q-p:ℕ):ℝ))) :
    (q:ℝ)^(1+1/((n:ℝ)+1)) ≤ (p:ℝ)^(1+1/(n:ℝ)) + ((q-p+1:ℕ):ℝ) := by
  let g : ℝ := ((q-p:ℕ):ℝ)
  let t : ℝ := 1/(n:ℝ)
  have npos : (0:ℝ)< n := by exact_mod_cast hn
  have ppos : (0:ℝ)< p := by exact_mod_cast hp
  have lt : (p:ℝ)< q := by exact_mod_cast pq
  have gp : 0< g := by dsimp [g];exact_mod_cast Nat.sub_pos_of_lt pq
  have geq : (q:ℝ)-p=g := by dsimp [g];rw [Nat.cast_sub pq.le]
  have tpos : 0< t := one_div_pos.mpr npos
  have hres : 2*g+1 ≤ (n:ℝ) := by dsimp [g];exact_mod_cast reserve
  have derivative (x : ℝ) (hx : 0< x) :
      HasDerivAt (fun z : ℝ => z^(1+t)) ((1+t)*x^t) x := by
    simpa only [add_sub_cancel_left] using (Real.hasDerivAt_rpow_const (p:=1+t) (Or.inl hx.ne'))
  obtain ⟨z,hz,slope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x^(1+t))
    (fun x : ℝ => (1+t)*x^t) lt
    (fun x hx => (derivative x (ppos.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => derivative x (ppos.trans hx.1))
  change (1+t)*z^t = ((q:ℝ)^(1+t)-(p:ℝ)^(1+t))/((q:ℝ)-p) at slope
  rw [geq,eq_div_iff gp.ne'] at slope
  have zroot : z^t ≤ (q:ℝ)^t := Real.rpow_le_rpow (le_of_lt (ppos.trans hz.1)) hz.2.le tpos.le
  have maxSlope : (1+t)*z^t*g ≤ (1+t)*(1+1/(2*g))*g :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (zroot.trans root) (by linarith)) gp.le
  have cost : (1+t)*(1+1/(2*g))*g ≤ g+1 := by
    dsimp [t]
    field_simp
    nlinarith [mul_nonneg gp.le (sub_nonneg.mpr hres)]
  have monotone : (q:ℝ)^(1+1/((n:ℝ)+1)) ≤ (q:ℝ)^(1+t) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤ q by omega))
    have inv := one_div_le_one_div_of_le npos (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
    dsimp [t]
    linarith only [inv]
  rw [Nat.cast_add,Nat.cast_one]
  change _ ≤ (p:ℝ)^(1+t)+(g+1)
  linarith only [monotone,slope,maxSlope,cost]

/-- A sufficient inequality involving only the prime gap and the binary length of the upper prime. -/
theorem binary_gap {n : ℕ} (hn : 1≤ n) :
    let p := Nat.nth Nat.Prime (n-1)
    let q := Nat.nth Nat.Prime n
    2*(q-p)*(Nat.clog 2 q+1) ≤ n → b (n+1) ≤ b n+1 := by
  intro p q cap
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n-1)
  have hp0 : 0< p := hp.pos
  have pq : p< q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have g : 0< q-p := Nat.sub_pos_of_lt pq
  have reserve : 2*(q-p)+1≤ n := by
    have hq1 : 1< Nat.nth Nat.Prime n := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n).one_lt
    have hlog : 0< Nat.clog 2 q := Nat.clog_pos (by decide) hq1
    rw [Nat.mul_add] at cap
    nlinarith [Nat.mul_le_mul_left (2*(q-p)) hlog]
  have bound := root_cap (k:=2*(q-p)) (by omega) hn (Nat.le_pow_clog (by decide : 1<2) q) (by rw [Nat.mul_add] at cap;omega)
  push_cast at bound
  have raw := raw_step hp0 pq hn reserve bound
  have flo := Nat.floor_mono raw
  rw [Nat.floor_add_natCast (Real.rpow_nonneg (Nat.cast_nonneg p) _)] at flo
  unfold b
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  change ⌊(q:ℝ)^(1+1/((n:ℝ)+1))⌋₊ - q ≤ ⌊(p:ℝ)^(1+1/(n:ℝ))⌋₊ - p+1
  omega

/-- Chebyshev supplies the required lower bound for the prime count, with an explicit binary error. -/
theorem binary_prime_count (n : ℕ) :
    let q := Nat.nth Nat.Prime n
    q ≤ (n+2)*(Nat.clog 2 q+1) := by
  intro q
  let h := Nat.clog 2 q+1
  have pr : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have big := pr.one_lt
  have cq : q.primeCounting=n+1 := by
    change Nat.count Nat.Prime (q+1) = n+1
    rw [Nat.count_succ,if_pos pr]
    exact congrArg (·+1) (Nat.primeCounting'_nth_eq n)
  have hq : q+1≤2^h := by
    have bound := Nat.le_pow_clog (by decide : 1<2) q
    have pos : 0<2^Nat.clog 2 q := by positivity
    dsimp [h];rw [pow_succ];omega
  have logpos : 0< Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast big)
  have base : 0< Real.log 2 := Real.log_pos (by norm_num)
  have lupper : Real.log ((q:ℝ)+1) ≤ (h:ℝ)*Real.log 2 := by
    have inc := Real.log_le_log (by positivity : 0<(q:ℝ)+1) (show (q:ℝ)+1 ≤ (2:ℝ)^h by exact_mod_cast hq)
    simpa only [Real.log_pow] using inc
  have lq : Real.log (q:ℝ) ≤ (h:ℝ)*Real.log 2 :=
    (Real.log_le_log (by exact_mod_cast pr.pos) (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))).trans lupper
  have cheb := Chebyshev.pi_ge q
  rw [cq] at cheb
  push_cast at cheb
  have c := (div_le_iff₀ logpos).mp cheb
  have r := mul_le_mul_of_nonneg_left lq (show (0:ℝ)≤(n:ℝ)+1 by positivity)
  have result : (q:ℝ)*Real.log 2 ≤ (((n:ℝ)+2)*h)*Real.log 2 := by nlinarith only [c,r,lupper]
  exact_mod_cast (le_of_mul_le_mul_right result base)

/-- The gap bound alone suffices: the needed prime-counting estimate is a theorem. -/
theorem prime_gap_only {n : ℕ} (hn : 1≤ n) :
    let p := Nat.nth Nat.Prime (n-1)
    let q := Nat.nth Nat.Prime n
    let h := Nat.clog 2 q+1
    2*(q-p)*h^2+2*h ≤ q → b (n+1) ≤ b n+1 := by
  intro p q h gap
  apply binary_gap hn
  have count := binary_prime_count n
  change q ≤ (n+2)*h at count
  have hp : 0< h := by dsimp [h];omega
  have prod : (2*(q-p)*h+2)*h ≤ (n+2)*h := by nlinarith only [gap,count]
  have small := Nat.le_of_mul_le_mul_right prod hp
  change 2*(q-p)*h≤ n
  omega



end PrimeJumpSlope

namespace PrimeJumpDusart
/-- The published Dusart interval at 396738 implies the integer gap bound in the reduction. -/
theorem dusart_to_gap {p q : ℕ} (p0 : 396738≤ p) (lt : p< q)
    (fine : (q:ℝ) ≤ p*(1+1/(25*(Real.log (p:ℝ))^2))) :
    let h := Nat.clog 2 q+1
    2*(q-p)*h^2+2*h ≤ q := by
  intro h
  let k := (Nat.clog 2 q).pred
  have H : 8< Nat.clog 2 q := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by norm_num;omega)
  have small : 8≤ k := by dsimp [k];omega
  have eh : h=k+2 := by dsimp [h,k];omega
  have L : (2:ℕ)^k< q := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have grow (v : ℕ) (hv : 8≤ v) : 8*(v+2) ≤ 2^v := by
    induction v with
    | zero => omega
    | succ v ih =>
      by_cases last : v=7
      · subst v;decide
      · have old := ih (by omega)
        rw [pow_succ];omega
  have room : 8*h≤ q := by have hi := grow k small;omega
  have castp : (0:ℝ)< p := by exact_mod_cast (show 0< p by omega)
  have log2 := Real.log_two_gt_d9
  have log2' := Real.log_two_lt_d9
  have base : (10:ℝ) ≤ Real.log (p:ℝ) := by
    have y : (2:ℝ)^16 ≤ (p:ℝ) := by exact_mod_cast (show 2^16≤ p by norm_num;omega)
    have hb := Real.log_le_log (by positivity : 0<(2:ℝ)^16) y
    rw [Real.log_pow] at hb
    norm_num only [Nat.cast_ofNat] at hb
    linarith
  have pos : 0<25*(Real.log (p:ℝ))^2 := by positivity
  have sep : ((q:ℝ)-p)*(25*(Real.log (p:ℝ))^2) ≤ p := by
    apply (le_div_iff₀ pos).mp
    nlinarith only [fine,show (p:ℝ)*(1/(25*(Real.log (p:ℝ))^2))=p/(25*(Real.log (p:ℝ))^2) by ring]
  have crude : (q:ℝ) ≤ 2*p := by
    have denom : 1 ≤ 25*(Real.log (p:ℝ))^2 := by nlinarith only [sq_nonneg (Real.log (p:ℝ)-1),base]
    have gpos : 0≤(q:ℝ)-p := sub_nonneg.mpr (by exact_mod_cast lt.le)
    nlinarith only [sep,mul_nonneg gpos (sub_nonneg.mpr denom)]
  have logq : Real.log (q:ℝ) ≤ Real.log 2+Real.log (p:ℝ) := by
    rw [←Real.log_mul (by norm_num) castp.ne']
    exact Real.log_le_log (by exact_mod_cast (show 0< q by omega)) crude
  have kl : (k:ℝ)*Real.log 2 ≤ Real.log (q:ℝ) := by
    rw [←Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast L.le)
  have height : (h:ℝ) ≤ 3*Real.log (p:ℝ) := by
    rw [eh,Nat.cast_add,Nat.cast_ofNat]
    have kn : 0≤(k:ℝ) := by positivity
    nlinarith only [kl,logq,base,log2',mul_nonneg kn (show 0≤ Real.log 2-1/2 by linarith only [log2])]
  have hs : (h:ℝ)^2 ≤ 9*(Real.log (p:ℝ))^2 := by nlinarith only [mul_self_le_mul_self (by positivity : 0≤(h:ℝ)) height]
  have gap : 0≤(q:ℝ)-p := sub_nonneg.mpr (by exact_mod_cast lt.le)
  have smallRoom : 8*(h:ℝ)≤ q := by exact_mod_cast room
  have qge : (p:ℝ)≤ q := by exact_mod_cast lt.le
  have final : 2*((q:ℝ)-p)*(h:ℝ)^2+2*h ≤ q := by
    nlinarith only [sep,mul_le_mul_of_nonneg_left hs gap,smallRoom,qge]
  exact_mod_cast (show 2*(((q-p:ℕ):ℝ))*(h:ℝ)^2+2*h ≤ (q:ℝ) by rw [Nat.cast_sub lt.le];exact final)



end PrimeJumpDusart

namespace PrimeJumpApplication
open OMA.S_oeis_a246780

/-- Integer instance of Proposition 6.8 in P. Dusart, arXiv:1002.0442. -/
private def DusartInterval : Prop := ∀ p : ℕ, 396738 < p → ∃ r : ℕ,
    r.Prime ∧ p < r ∧ (r:ℝ) ≤ p*(1+1/(25*(Real.log (p:ℝ))^2))

/-- The published interval estimate implies every large jump of the actual floor sequence. -/
theorem analytic_tail (D : DusartInterval) (n : ℕ) (hn : 1 ≤ n)
    (tail : 396833 < Nat.nth Nat.Prime n) : b (n+1) ≤ b n+1 := by
  let p := Nat.nth Nat.Prime (n-1)
  let q := Nat.nth Nat.Prime n
  have small : 396833 ≤ p := Nat.le_nth_of_lt_nth_succ (k:=n-1)
    (by simpa only [show n-1+1=n by omega] using tail) (by norm_num1 : (396833:ℕ).Prime)
  obtain ⟨r,pr,gt,cap⟩ := D p (by omega)
  have below : q ≤ r := by
    by_contra! h
    have old : r ≤ p := Nat.le_nth_of_lt_nth_succ (k:=n-1)
      (by simpa only [show n-1+1=n by omega] using h) pr
    omega
  have lt : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  apply PrimeJumpSlope.prime_gap_only hn
  exact PrimeJumpDusart.dusart_to_gap (by omega) lt ((by exact_mod_cast below : (q:ℝ)≤ r).trans cap)

end PrimeJumpApplication
open OMA.S_oeis_a246780
/-- Finite integer check on consecutive primes. Use either a short-gap witness or exact integer bounds on both floors. -/
def H1 : Prop := ∀ n : ℕ, 64 ≤ n →
    let p := Nat.nth Nat.Prime (n-1)
    let q := Nat.nth Nat.Prime n
    q ≤ 396833 → (2*(q-p)*(Nat.clog 2 q+1) ≤ n ∨
      ∃ u v : ℕ, (p+u)^n ≤ p^(n+1) ∧ p^(n+1) < (p+u+1)^n ∧
        (q+v)^(n+1) ≤ q^(n+2) ∧ q^(n+2) < (q+v+1)^(n+1) ∧ v ≤ u+1)

/-- Integer instance of Dusart 2010 Proposition 6.8, arXiv:1002.0442. -/
def H2 : Prop := ∀ p : ℕ, 396738 < p → ∃ r : ℕ,
    r.Prime ∧ p < r ∧ (r:ℝ) ≤ p*(1+1/(25*(Real.log (p:ℝ))^2))

theorem main : H1 → H2 → OMA.R_oeis_a246780_R2.H1 := by
  intro middle analytic n start
  by_cases first : n < 64
  · exact PrimeJumpPrefix64.initial_jumps n start first
  by_cases finite : Nat.nth Nat.Prime n ≤ 396833
  · rcases middle n (by omega) finite with slope | ⟨u,v,lu,hu,lv,hv,pay⟩
    · exact PrimeJumpSlope.binary_gap (by omega) slope
    · have a := PrimeJumpPrefix64.local_value n u (by omega) lu hu
      have b := PrimeJumpPrefix64.local_value (n+1) v (by omega)
        (by simpa only [Nat.add_sub_cancel] using lv) (by simpa only [Nat.add_sub_cancel] using hv)
      omega
  · exact PrimeJumpApplication.analytic_tail analytic n (by omega) (by omega)

end OMA.R_oeis_a246780_R2_H1_R1
