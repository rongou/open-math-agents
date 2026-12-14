import OMAStatements.S_arxiv_2603_29973
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
For Sun's Conjecture 2.1 the following recurrence controls the central
coefficients despite cancellation. The resulting geometric tails enclose
the three actual sums and reduce the proposed evaluations to finite tests
at unbounded cutoffs. The checkpoint at 32 terms is checked by exact
rational arithmetic. Source: https://arxiv.org/abs/2603.29973.
-/
namespace OMA.R_arxiv_2603_29973_R2
open OMA.S_arxiv_2603_29973 Polynomial

/-- The registered central coefficients obey the three-term recurrence. -/
theorem recurrence (n : ℕ) (b c : ℤ) :
    ((n:ℤ)+2)*trinomial (n+2) b c =
    (2*(n:ℤ)+3)*b*trinomial (n+1) b c - ((n:ℤ)+1)*(b^2-4*c)*trinomial n b c := by
  let P : ℤ[X] := X^2+C b*X+C c
  let S : ℤ[X] := (X^2-C c)*P^(n+1)
  have derivP : derivative P=2*X+C b := by
    simp [P,derivative_add,derivative_mul,derivative_pow]
  have ident : X*derivative S-C ((n:ℤ)+2)*S =
      C ((n:ℤ)+2)*P^(n+2) - C ((2*(n:ℤ)+3)*b)*(X*P^(n+1)) +
      C (((n:ℤ)+1)*(b^2-4*c))*(X*(X*P^n)) := by
    simp only [S,derivative_mul,derivative_sub,derivative_pow_succ,
      derivative_X,derivative_C,derivP]
    simp only [map_add,map_sub,map_mul,map_pow,map_natCast,map_ofNat]
    rw [pow_succ P (n+1),pow_succ P n]
    dsimp [P]
    push_cast
    simp only [map_one]
    ring
  have eq := congrArg (fun q : ℤ[X] => q.coeff (n+2)) ident
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_derivative] at eq
  change ((n:ℤ)+2)*(P^(n+2)).coeff (n+2) =
    (2*(n:ℤ)+3)*b*(P^(n+1)).coeff (n+1) - ((n:ℤ)+1)*(b^2-4*c)*(P^n).coeff n
  push_cast at eq
  linarith

/-- For a negative constant coefficient, the quadratic energy contracts
after division by the discriminant. This proves the all-index bound even
when the signed terms of the polynomial expansion largely cancel. -/
theorem coeff_sq_bound (n : ℕ) (b c : ℤ) (neg : c<0) :
    (trinomial n b c)^2 ≤ (b^2-4*c)^n := by
  let D := b^2-4*c
  let u (i : ℕ) := trinomial i b c
  let E (i : ℕ) := (u (i+1)-b*u i)^2+(D-b^2)*(u i)^2
  have weight : 0<D-b^2 := by dsimp [D]; omega
  have dpos : 0≤D := by dsimp [D]; nlinarith [sq_nonneg b]
  have decay (i : ℕ) : E (i+1)≤D*E i := by
    have scale : ((i:ℤ)+2)*(u (i+2)-b*u (i+1)) =
        ((i:ℤ)+1)*(b*u (i+1)-D*u i) := by
      dsimp [u,D]
      linarith [recurrence i b c]
    have absScale := congrArg abs scale
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤(i:ℤ)+2 by omega),
      abs_of_nonneg (show 0≤(i:ℤ)+1 by omega)] at absScale
    have compare : |u (i+2)-b*u (i+1)| ≤ |b*u (i+1)-D*u i| := by
      exact le_of_mul_le_mul_left (a:=((i:ℤ)+2)) (by
        rw [absScale]
        exact mul_le_mul_of_nonneg_right (by omega) (abs_nonneg _)) (by omega)
    have square := mul_self_le_mul_self (abs_nonneg _) compare
    rw [←sq,←sq,sq_abs,sq_abs] at square
    change (u (i+2)-b*u (i+1))^2+(D-b^2)*(u (i+1))^2 ≤
      D*((u (i+1)-b*u i)^2+(D-b^2)*(u i)^2)
    linarith only [square]
  have u0 : u 0=1 := by simp [u,trinomial]
  have u1 : u 1=b := by
    simp [u,trinomial,coeff_add,coeff_X_pow]
    rw [←C_eq_intCast c]; exact coeff_C_succ
  have total (i : ℕ) : E i≤(D-b^2)*D^i := by
    induction i with
    | zero => simp [E,u0,u1]
    | succ i ih =>
      calc E (i+1) ≤ D*E i := decay i
           _ ≤ D*((D-b^2)*D^i) := mul_le_mul_of_nonneg_left ih dpos
           _ = (D-b^2)*D^(i+1) := by ring
  have bound := total n
  dsimp only [E] at bound
  exact le_of_mul_le_mul_left (a:=D-b^2) (by linarith [sq_nonneg (u (n+1)-b*u n)]) weight

private theorem odd_factor {n : ℕ} {b c s : ℤ} (neg : c<0) (nonneg : 0≤s) (hs : b^2-4*c=s^2) :
    |trinomial n b c| ≤ s^n := by
  have h := coeff_sq_bound n b c neg
  rw [hs,pow_right_comm] at h
  simpa only [abs_of_nonneg (pow_nonneg nonneg n)] using (sq_le_sq.mp h)

private theorem even_factor {n : ℕ} {b c : ℤ} (neg : c<0) :
    |trinomial (2*n) b c| ≤ (b^2-4*c)^n := by
  have h := coeff_sq_bound (2*n) b c neg
  rw [Nat.mul_comm 2 n,pow_mul] at h
  have d : 0≤b^2-4*c := by nlinarith [sq_nonneg b]
  simpa only [Nat.mul_comm n 2,abs_of_nonneg (pow_nonneg d n)] using (sq_le_sq.mp h)

private theorem term_bound (a b c d e f s : ℤ) (z : ℝ) (k : ℕ)
    (ha : 0≤a) (hb : 0≤b) (hd : d<0) (hf : f<0) (hs0 : 0≤s) (hs : c^2-4*d=s^2) :
    |term a b c d e f z k| ≤ ((a:ℝ)*k+b)*(4*(s:ℝ)*(((e^2-4*f:ℤ):ℝ))/|z|)^k := by
  have first : |(trinomial k c d:ℝ)|≤(s:ℝ)^k := by exact_mod_cast odd_factor (n:=k) hd hs0 hs
  have second : |(trinomial (2*k) e f:ℝ)|≤((e^2-4*f:ℤ):ℝ)^k := by exact_mod_cast even_factor (n:=k) hf
  have choose : (Nat.choose (2*k) k:ℝ)≤4^k := by
    have bound := Nat.choose_le_two_pow (2*k) k
    rw [pow_mul] at bound
    exact_mod_cast bound
  have nonneg : 0≤(a:ℝ)*k+b := by positivity
  rw [term,abs_div,abs_mul,abs_mul,abs_mul,abs_pow,abs_of_nonneg nonneg,
    abs_of_nonneg (show 0≤(Nat.choose (2*k) k:ℝ) by positivity)]
  rw [div_pow,mul_pow,mul_pow]
  calc _ ≤ (((a:ℝ)*k+b)*4^k*(s:ℝ)^k*((e^2-4*f:ℤ):ℝ)^k)/|z|^k := by
             gcongr
       _ = _ := by ring

private def majorant (a b r : ℝ) (k : ℕ) := (a*k+b)*r^k
private noncomputable def tailBound (a b r : ℝ) (N : ℕ) :=
  r^N*((a*N+b)/(1-r)+a*r/(1-r)^2)

private theorem majorant_shift (a b r : ℝ) (N : ℕ) (r0 : 0≤r) (r1 : r<1) :
    HasSum (fun k => majorant a b r (k+N)) (tailBound a b r N) := by
  have h := (hasSum_geometric_of_lt_one r0 r1).mul_left (a*N+b)
  have t := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖r‖<1 by rwa [Real.norm_eq_abs,abs_of_nonneg r0])).mul_left a
  have seq : (fun k => majorant a b r (k+N)) =
      (fun k : ℕ => r^N*((a*N+b)*r^k+a*(k*r^k))) := by
    funext k
    simp only [majorant,Nat.cast_add,pow_add]
    ring
  have val : tailBound a b r N = r^N*((a*N+b)*(1-r)⁻¹+a*(r/(1-r)^2)) := by
    simp only [tailBound,div_eq_mul_inv]; ring
  rw [seq,val]
  exact (h.add t).mul_left (r^N)

private theorem radius_vanishes (a b r : ℝ) (r0 : 0≤r) (r1 : r<1) :
    Filter.Tendsto (tailBound a b r) Filter.atTop (nhds 0) := by
  have h := (majorant_shift (a/(1-r)) (b/(1-r)+a*r/(1-r)^2) r 0 r0 r1).summable.tendsto_atTop_zero
  have eq : tailBound a b r = (fun n : ℕ =>
      majorant (a/(1-r)) (b/(1-r)+a*r/(1-r)^2) r (n+0)) := by
    funext n
    simp only [tailBound,majorant,Nat.add_zero,div_eq_mul_inv]
    ring
  rw [eq]
  exact h

private theorem bounds_one (k : ℕ) :
    |term 24 5 1 (-12) 8 (-3) ((76:ℝ)^2) k| ≤ majorant 24 5 (7/19) k := by
  have h := term_bound 24 5 1 (-12) 8 (-3) 7 ((76:ℝ)^2) k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [majorant] at h ⊢
  exact h

private theorem bounds_two (k : ℕ) :
    |term 585 136 8 (-9) 7 (-9) (-((85:ℝ)^2)) k| ≤ majorant 585 136 (8/17) k := by
  have h := term_bound 585 136 8 (-9) 7 (-9) 10 (-((85:ℝ)^2)) k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [majorant] at h ⊢
  exact h

private theorem bounds_three (k : ℕ) :
    |term 16 3 19 (-20) 9 (-5) (-((202:ℝ)^2)) k| ≤ majorant 16 3 (21/101) k := by
  have h := term_bound 16 3 19 (-20) 9 (-5) 21 (-((202:ℝ)^2)) k
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num [majorant] at h ⊢
  exact h

private def checked (F : ℕ → ℝ) (a b r : ℝ) : Prop :=
  Summable (fun k => |F k|) ∧ ∀ N : ℕ,
    |(∑' k, F k) - ∑ k ∈ Finset.range N, F k| ≤ tailBound a b r N

private theorem checked_of_bound {F : ℕ → ℝ} {a b r : ℝ}
    (r0 : 0≤r) (r1 : r<1) (bound : ∀ k, |F k|≤majorant a b r k) : checked F a b r := by
  have M : Summable (majorant a b r) := by
    simpa only [Nat.add_zero] using (majorant_shift a b r 0 r0 r1).summable
  have S : Summable F := M.of_norm_bounded (fun k => by simpa only [Real.norm_eq_abs] using bound k)
  refine ⟨M.of_norm_bounded (fun k => by simpa only [Real.norm_eq_abs,abs_abs] using bound k),?_⟩
  intro N
  have eq := S.sum_add_tsum_nat_add N
  have tail : (∑' k,F k) - ∑ k ∈ Finset.range N,F k = ∑' k,F (k+N) := by linarith only [eq]
  rw [tail]
  simpa only [Real.norm_eq_abs] using (tsum_of_norm_bounded (f:=fun k => F (k+N))
    (majorant_shift a b r N r0 r1) (fun k => by simpa only [Real.norm_eq_abs] using bound (k+N)))

private noncomputable def F₁ := term 24 5 1 (-12) 8 (-3) ((76:ℝ)^2)
private noncomputable def F₂ := term 585 136 8 (-9) 7 (-9) (-((85:ℝ)^2))
private noncomputable def F₃ := term 16 3 19 (-20) 9 (-5) (-((202:ℝ)^2))

private noncomputable def v₁ : ℝ := Real.sqrt (38*(120+73*Real.sqrt 3))/(6*Real.pi)
private noncomputable def v₂ : ℝ := 85*Real.sqrt 255/(6*Real.pi)
private noncomputable def v₃ : ℝ := 43*Real.sqrt 101/(75*Real.pi)

/-- Absolute convergence and finite truncation radii for the actual three series. -/
def H1 : Prop :=
  checked F₁ 24 5 (7/19) ∧ checked F₂ 585 136 (8/17) ∧ checked F₃ 16 3 (21/101)

theorem H1_holds : H1 :=
  ⟨checked_of_bound (by norm_num) (by norm_num) bounds_one,
   checked_of_bound (by norm_num) (by norm_num) bounds_two,
   checked_of_bound (by norm_num) (by norm_num) bounds_three⟩

private def encloses (F : ℕ → ℝ) (v a b r : ℝ) (N : ℕ) : Prop :=
  |v-∑ k ∈ Finset.range N,F k| ≤ tailBound a b r N

/-- It suffices to enclose the proposed values at arbitrarily large finite
cutoffs. Every enclosure has an explicit geometric error radius. -/
def H2 : Prop := ∀ L : ℕ, ∃ N≥L,
  encloses F₁ v₁ 24 5 (7/19) N ∧ encloses F₂ v₂ 585 136 (8/17) N ∧
    encloses F₃ v₃ 16 3 (21/101) N

private theorem exact_of_enclosures {F : ℕ → ℝ} {v a b r : ℝ}
    (r0 : 0≤r) (r1 : r<1) (known : checked F a b r)
    (test : ∀ L : ℕ, ∃ N≥L, encloses F v a b r N) : HasSum F v := by
  have S : Summable F := known.1.of_norm_bounded (fun k => by rw [Real.norm_eq_abs])
  suffices id : (∑' k,F k)=v by exact id ▸ S.hasSum
  by_contra ne
  have pos : 0 < |(∑' k,F k)-v| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have small := (radius_vanishes a b r r0 r1).eventually_lt_const (half_pos pos)
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp small
  obtain ⟨N,big,inside⟩ := test L
  have actual := known.2 N
  have tri := abs_add_le ((∑' k,F k) - ∑ k ∈ Finset.range N,F k)
    (∑ k ∈ Finset.range N,F k - v)
  have joined : ((∑' k,F k) - ∑ k ∈ Finset.range N,F k) +
      (∑ k ∈ Finset.range N,F k-v) = (∑' k,F k)-v := by ring
  rw [joined,abs_sub_comm (∑ k ∈ Finset.range N,F k) v] at tri
  change |v-∑ k ∈ Finset.range N,F k| ≤ tailBound a b r N at inside
  linarith [hL N big]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_29973.main := by
  rintro ⟨first,second,third⟩ closed
  refine ⟨exact_of_enclosures (by norm_num) (by norm_num) first ?_,
    exact_of_enclosures (by norm_num) (by norm_num) second ?_,
    exact_of_enclosures (by norm_num) (by norm_num) third ?_⟩
  · intro L
    obtain ⟨N,h,one,_,_⟩ := closed L
    exact ⟨N,h,one⟩
  · intro L
    obtain ⟨N,h,_,two,_⟩ := closed L
    exact ⟨N,h,two⟩
  · intro L
    obtain ⟨N,h,_,_,three⟩ := closed L
    exact ⟨N,h,three⟩

/-- Conversely each claimed value satisfies every enclosure if the identities hold. -/
theorem enclosures_necessary (truth : type_of% @OMA.S_arxiv_2603_29973.main) : H2 := by
  intro L
  obtain ⟨f,s,t⟩ := truth
  obtain ⟨h₁,h₂,h₃⟩ := H1_holds
  refine ⟨L,le_rfl,?_,?_,?_⟩
  · simpa only [encloses,F₁,v₁,f.tsum_eq] using h₁.2 L
  · simpa only [encloses,F₂,v₂,s.tsum_eq] using h₂.2 L
  · simpa only [encloses,F₃,v₃,t.tsum_eq] using h₃.2 L

private def coeffPair (b c : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,b)
  | n+1 =>
    let t := coeffPair b c n
    (t.2,((2*n+3:ℤ)*b*t.2-(n+1:ℤ)*(b^2-4*c)*t.1)/(n+2:ℤ))

private theorem coeffPair_eq (n : ℕ) (b c : ℤ) :
    coeffPair b c n = (trinomial n b c,trinomial (n+1) b c) := by
  induction n with
  | zero =>
    apply Prod.ext
    · simp [coeffPair,trinomial]
    · change b=trinomial 1 b c
      simp [trinomial,coeff_add,coeff_X_pow]
      rw [←C_eq_intCast c,coeff_C_succ]
  | succ n ih =>
    rw [coeffPair,ih]
    apply Prod.ext
    · rfl
    · change ((2*n+3:ℤ)*b*trinomial (n+1) b c-(n+1:ℤ)*(b^2-4*c)*trinomial n b c)/(n+2:ℤ)=_
      rw [←recurrence]
      exact Int.mul_ediv_cancel_left _ (by omega)

private def central : ℕ → ℕ
  | 0 => 1
  | n+1 => (2*(2*n+1)*central n)/(n+1)

private theorem central_eq (n : ℕ) : central n=Nat.centralBinom n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [central,ih,←Nat.succ_mul_centralBinom_succ,Nat.mul_div_cancel_left _ (by omega)]

private def qPartial (a b c d e f z : ℤ) : ℕ → ℚ
  | 0 => 0
  | k+1 => qPartial a b c d e f z k + (((a*k+b)*(central k:ℤ)*(coeffPair c d k).1*
      (coeffPair e f (2*k)).1:ℤ):ℚ)/(z:ℚ)^k

private theorem qPartial_cast (a b c d e f z : ℤ) (N : ℕ) :
    (qPartial a b c d e f z N:ℝ)=∑ k ∈ Finset.range N,term a b c d e f (z:ℝ) k := by
  induction N with
  | zero => simp [qPartial]
  | succ k ih =>
    rw [qPartial,Finset.sum_range_succ,Rat.cast_add,ih]
    unfold term
    push_cast
    simp only [coeffPair_eq,central_eq,Nat.centralBinom_eq_two_mul_choose]

private def qRadius (a b r : ℚ) (N : ℕ) : ℚ :=
  r^N*((a*N+b)/(1-r)+a*r/(1-r)^2)

private theorem enclosed_rat (a b c d e f z : ℤ) (r lo hi : ℚ) (v : ℝ) (N : ℕ)
    (value : (lo:ℝ)≤v ∧ v≤(hi:ℝ))
    (arith : qPartial a b c d e f z N-qRadius a b r N≤lo ∧
      hi≤qPartial a b c d e f z N+qRadius a b r N) :
    encloses (term a b c d e f z) v a b r N := by
  have lo' := (Rat.cast_le (K:=ℝ)).mpr arith.1
  have hi' := (Rat.cast_le (K:=ℝ)).mpr arith.2
  simp only [qRadius] at lo' hi'
  push_cast at lo' hi'
  rw [qPartial_cast] at lo' hi'
  unfold encloses tailBound
  apply abs_le.mpr
  constructor <;> linarith only [lo',hi',value.1,value.2]

private theorem value_one (piL : (3.14159265358979323846:ℝ)≤Real.pi)
    (piU : Real.pi≤3.14159265358979323847) :
    (5.1338836130561:ℝ)≤v₁ ∧ v₁≤5.1338836130562 := by
  have sL : (1.73205080756887729352:ℝ)≤Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have sU : Real.sqrt 3≤(1.73205080756887729353:ℝ) := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have low : (5.1338836130561:ℝ)*(6*3.14159265358979323847) ≤ Real.sqrt (38*(120+73*Real.sqrt 3)) :=
    Real.le_sqrt_of_sq_le (by linarith only [sL])
  have high : Real.sqrt (38*(120+73*Real.sqrt 3)) ≤ (5.1338836130562:ℝ)*(6*3.14159265358979323846) :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [sU])
  unfold v₁
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [low,piU]
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [high,piL]

private theorem value_two (piL : (3.14159265358979323846:ℝ)≤Real.pi)
    (piU : Real.pi≤3.14159265358979323847) :
    (72.0091845440:ℝ)≤v₂ ∧ v₂≤72.0091845441 := by
  have low : (72.0091845440:ℝ)*(6*3.14159265358979323847)/85 ≤ Real.sqrt 255 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have high : Real.sqrt 255 ≤ (72.0091845441:ℝ)*(6*3.14159265358979323846)/85 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold v₂
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [low,piU]
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [high,piL]

private theorem value_three (piL : (3.14159265358979323846:ℝ)≤Real.pi)
    (piU : Real.pi≤3.14159265358979323847) :
    (1.8340788653356060803:ℝ)≤v₃ ∧ v₃≤1.8340788653356060804 := by
  have low : (1.8340788653356060803:ℝ)*(75*3.14159265358979323847)/43 ≤ Real.sqrt 101 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have high : Real.sqrt 101 ≤ (1.8340788653356060804:ℝ)*(75*3.14159265358979323846)/43 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold v₃
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    linarith only [low,piU]
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [high,piL]

/-- A finite checkpoint obtained entirely with rational arithmetic. The
hypotheses on pi are the standard bounds Real.pi_gt_d20 and Real.pi_lt_d20. -/
theorem checkpoint_32 (piL : (3.14159265358979323846:ℝ)≤Real.pi)
    (piU : Real.pi≤3.14159265358979323847) :
    encloses F₁ v₁ 24 5 (7/19) 32 ∧ encloses F₂ v₂ 585 136 (8/17) 32 ∧
    encloses F₃ v₃ 16 3 (21/101) 32 := by
  have one := enclosed_rat 24 5 1 (-12) 8 (-3) 5776 (7/19)
    5.1338836130561 5.1338836130562 v₁ 32 (by exact_mod_cast value_one piL piU) (by decide +kernel)
  have two := enclosed_rat 585 136 8 (-9) 7 (-9) (-7225) (8/17)
    72.0091845440 72.0091845441 v₂ 32 (by exact_mod_cast value_two piL piU) (by decide +kernel)
  have three := enclosed_rat 16 3 19 (-20) 9 (-5) (-40804) (21/101)
    1.8340788653356060803 1.8340788653356060804 v₃ 32 (by exact_mod_cast value_three piL piU) (by decide +kernel)
  norm_num [F₁,F₂,F₃] at one two three ⊢
  exact ⟨one,two,three⟩

private theorem interval_of_partial (a b c d e f z : ℤ) (r lo hi : ℚ) (N : ℕ)
    (known : checked (term a b c d e f z) a b r)
    (arith : lo≤qPartial a b c d e f z N-qRadius a b r N ∧
      qPartial a b c d e f z N+qRadius a b r N≤hi) :
    (lo:ℝ)≤(∑' k,term a b c d e f z k) ∧ (∑' k,term a b c d e f z k)≤(hi:ℝ) := by
  have low := (Rat.cast_le (K:=ℝ)).mpr arith.1
  have high := (Rat.cast_le (K:=ℝ)).mpr arith.2
  simp only [qRadius] at low high
  push_cast at low high
  rw [qPartial_cast] at low high
  have close := abs_le.mp (known.2 N)
  unfold tailBound at close
  constructor <;> linarith only [low,high,close.1,close.2]

/-- Absolute intervals for the actual infinite sums, using 32 terms.
These bounds are independent of the proposed values involving pi. -/
theorem numerical_sum_bounds :
    ((5.133883613039:ℝ)≤(∑' k,F₁ k) ∧ (∑' k,F₁ k)≤5.133883613073) ∧
    ((72.009183318:ℝ)≤(∑' k,F₂ k) ∧ (∑' k,F₂ k)≤72.009185770) ∧
    ((1.83407886533560608025:ℝ)≤(∑' k,F₃ k) ∧ (∑' k,F₃ k)≤1.83407886533560608046) := by
  have one := interval_of_partial 24 5 1 (-12) 8 (-3) 5776 (7/19)
    5.133883613039 5.133883613073 32 (by convert H1_holds.1 using 1 <;> norm_num [F₁]) (by decide +kernel)
  have two := interval_of_partial 585 136 8 (-9) 7 (-9) (-7225) (8/17)
    72.009183318 72.009185770 32 (by convert H1_holds.2.1 using 1 <;> norm_num [F₂]) (by decide +kernel)
  have three := interval_of_partial 16 3 19 (-20) 9 (-5) (-40804) (21/101)
    1.83407886533560608025 1.83407886533560608046 32
    (by convert H1_holds.2.2 using 1 <;> norm_num [F₃]) (by decide +kernel)
  norm_num [F₁,F₂,F₃] at one two three ⊢
  exact ⟨one,two,three⟩

end OMA.R_arxiv_2603_29973_R2
