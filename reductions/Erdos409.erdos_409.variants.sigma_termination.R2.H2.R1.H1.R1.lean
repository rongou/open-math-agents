import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1
-- Credit: @SeokhunEom

/-!
Square visits and finite chains of primes.

Call an index good at D if we can split off one coprime prime from a
nonsquare, or one coprime prime squared from a square, leaving c in [2,D].
Let B count the other indices before time N. The main unconditional
estimate, square_visits, applies to every strict positive orbit. It gives

  # squares before time N ≤ K + (K+1)(B+M(1+floor(log₂(N+1)))),

where K = 2^D and M = 1+20D² 2^K. On a good interval with more than K
squares, two of the first K+1 squares have identical parity vectors of
cofactor counts. The square root of the product of c σ(c) between them
is integral. Expand the square root of the last term backwards along the
orbit. Each square step introduces one radical. A positive remainder
stays small. An elementary conjugation bound on separation from an
integer then forces the interval length to be at least a constant times
the logarithm of the starting value. To count the disjoint intervals
we use the fact that every good step at least doubles the D-th power.

To connect this with the finite question, amplify i+1+floor(log₂ x(i))
by raising it to any fixed power R. If the finite chain hypothesis holds,
every sufficiently late block of good nonsquares increases the amplified
quantity by at most a factor of two. The same is true of each isolated
interruption by the harmonic bound for σ. Thus the count of interruptions
exceeds every fixed multiple of log N, giving the contradiction.

Neither the cofactor frequency hypothesis nor the finite prime-chain
hypothesis is established here.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

open Classical in
/-- In a normal orbit returning to squares, some fixed cutoff leaves only
logarithmically many exceptions along an unbounded sequence of times. -/
def H1 : Prop :=
  ∀ x : ℕ → ℕ, StrictMono x → (∀ i, 1 < x i) →
    (∀ i, x (i+1)+1=σ 1 (x i)) →
    (∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2) →
    (∀ m : ℕ, ∃ i ≥ m, IsSquare (x i)) →
    ∃ D A : ℕ, ∀ m : ℕ, ∃ N ≥ m, #{i∈range N | ¬∃ c p : ℕ, 1<c ∧ c≤D ∧ p.Prime ∧ c.Coprime p ∧
      ((¬IsSquare (x i) ∧ x i=c*p) ∨ (IsSquare (x i) ∧ x i=c*p^2))} ≤ A*(Nat.log 2 (N+1)+1)

/-- With bounded square cofactors, any sufficiently long affine chain of
primes in the indicated residue class has superexponential initial height. -/
def H2 : Prop :=
  ∀ D E : ℕ, ∃ L₀ : ℕ, ∀ L≥L₀, ∀ c p : ℕ → ℕ,
      (∀ i<L, 1<c i ∧ c i≤D ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧ (c i).Coprime (p i)) →
      (∀ i, i+1<L → c (i+1)*p (i+1)+1=σ 1 (c i)*(p i+1)) →
      2^(E*L) ≤ c 0*p 0

open Real

set_option maxHeartbeats 4000000 in
theorem radical_gap :
    ∃ rank : ℕ → ℝ → Prop, rank 0 0 ∧
      (∀ {k : ℕ} {u : ℝ}, rank k u → ∀ b : ℕ, rank k (b*u)) ∧
      (∀ {k : ℕ} {u : ℝ}, rank k u → ∀ n : ℕ, rank (k+1) (u+√(n:ℝ))) ∧
      ∀ {k H n : ℕ} {u e : ℝ} {m : ℤ}, rank k u → 0<e → 2≤H →
        (m:ℝ)=u+e → u+e≤(H:ℝ)^4 → e*√(n:ℝ)≤(H:ℝ)^4 → n ≤ H^(10*2^k) := by
  -- A weighted representation of real numbers using nested square roots, stable under ring operations.
  let stable (P : ℝ → ℝ → Prop) : Prop :=
    (∀ x H, P x H → |x|≤H) ∧
    (∀ a : ℤ, P a |(a:ℝ)|) ∧
    (∀ x y H G, P x H → P y G → P (x+y) (H+G)) ∧
    (∀ x y H G, P x H → P y G → P (x-y) (H+G)) ∧
    (∀ x y H G, P x H → P y G → P (x*y) (H*G))

  let lift (d : ℕ) (P : ℝ → ℝ → Prop) (x H : ℝ) : Prop :=
    ∃ u v B C : ℝ, P u B ∧ P v C ∧ x=u+√(d:ℝ)*v ∧ H=B+√(d:ℝ)*C

  have stable_zero {P : ℝ → ℝ → Prop} (s : stable P) : P 0 0 := by simpa using s.2.1 0

  have stable_nat {P : ℝ → ℝ → Prop} (s : stable P) (n : ℕ) : P n n := by simpa using s.2.1 n

  have extend {P : ℝ → ℝ → Prop} (s : stable P) (d : ℕ) {x H : ℝ} (t : P x H) :
      lift d P x H := ⟨x,0,H,0,t,stable_zero s,by simp⟩

  have root {P : ℝ → ℝ → Prop} (s : stable P) (d : ℕ) :
      lift d P (√(d:ℝ)) (√(d:ℝ)) := ⟨0,1,0,1,stable_zero s,by simpa using stable_nat s 1,by simp⟩

  have lift_bound {d : ℝ} (dp : 0≤d) {u v H G : ℝ} (a : |u|≤H) (b : |v|≤G) :
      |u+d*v|≤H+d*G ∧ |u-d*v|≤H+d*G := by
    have t : |d*v|≤d*G := by rw [abs_mul,abs_of_nonneg dp]; gcongr
    exact ⟨(abs_add_le _ _).trans (add_le_add a t),(abs_sub _ _).trans (add_le_add a t)⟩

  have lift_stable {P : ℝ → ℝ → Prop} (s : stable P) (d : ℕ) : stable (lift d P) := by
    obtain ⟨b,j,a,h,m⟩ := s
    refine ⟨?_,fun z => extend ⟨b,j,a,h,m⟩ d (j z),?_,?_,?_⟩
    · rintro _ _ ⟨u,v,B,C,p,q,rfl,rfl⟩
      exact (lift_bound (sqrt_nonneg _) (b _ _ p) (b _ _ q)).1
    · rintro _ _ _ _ ⟨u,v,B,C,p,q,rfl,rfl⟩ ⟨x,y,X,Y,r,t,rfl,rfl⟩
      exact ⟨_,_,_,_,a _ _ _ _ p r,a _ _ _ _ q t,by ring,by ring⟩
    · rintro _ _ _ _ ⟨u,v,B,C,p,q,rfl,rfl⟩ ⟨x,y,X,Y,r,t,rfl,rfl⟩
      exact ⟨_,_,_,_,h _ _ _ _ p r,h _ _ _ _ q t,by ring,by ring⟩
    rintro _ _ _ _ ⟨u,v,B,C,p,q,rfl,rfl⟩ ⟨x,y,X,Y,r,t,rfl,rfl⟩
    have e : P d d := by simpa using j d
    refine ⟨_,_,_,_,a _ _ _ _ (m _ _ _ _ p r) (m _ _ _ _ e (m _ _ _ _ q t)),
      a _ _ _ _ (m _ _ _ _ p t) (m _ _ _ _ q r),?_,?_⟩
    · linear_combination v*y * Real.sq_sqrt (Nat.cast_nonneg d)
    · linear_combination C*Y * Real.sq_sqrt (Nat.cast_nonneg d)

  -- A nonzero difference from an integer has an effective gap even in the presence of dependent radicals.
  let separated (k : ℕ) (P : ℝ → ℝ → Prop) : Prop :=
    ∀ x H R : ℝ, P x H → x≠0 → H≤R → 1≤R → R ≤ |x| * R^(2^k:ℕ)

  have zero_stage : ∃ P, stable P ∧ separated 0 P := by
    let P := fun x H : ℝ => (∃ n : ℤ, x=n) ∧ |x|≤H
    have s : stable P := by
      refine ⟨fun _ _ t => t.2,fun n => ⟨⟨n,rfl⟩,le_rfl⟩,?_,?_,?_⟩
      · rintro _ _ _ _ ⟨⟨i,rfl⟩,a⟩ ⟨⟨j,rfl⟩,b⟩
        exact ⟨⟨i+j,by simp⟩,(abs_add_le _ _).trans (add_le_add a b)⟩
      · rintro _ _ _ _ ⟨⟨i,rfl⟩,a⟩ ⟨⟨j,rfl⟩,b⟩
        exact ⟨⟨i-j,by simp⟩,(abs_sub _ _).trans (add_le_add a b)⟩
      rintro _ _ _ _ ⟨⟨i,rfl⟩,a⟩ ⟨⟨j,rfl⟩,b⟩
      exact ⟨⟨i*j,by simp⟩,by rw [abs_mul]; exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)⟩
    refine ⟨P,s,?_⟩
    rintro _ H R ⟨⟨n,rfl⟩,_⟩ hn _ rl
    have t : (1:ℝ) ≤ |(n:ℝ)| := by
      have u : n≠0 := by exact_mod_cast hn
      exact_mod_cast (show (1:ℤ)≤|n| by have := abs_pos.mpr u; omega)
    rw [pow_zero,pow_one]
    exact le_mul_of_one_le_left (by linarith) t

  have lift_separated {k : ℕ} {P : ℝ → ℝ → Prop} (s : stable P) (h : separated k P)
      (d : ℕ) : separated (k+1) (lift d P) := by
    rintro _ _ R ⟨u,v,B,C,p,q,rfl,rfl⟩ ne l r
    have bp : 0≤B := (abs_nonneg _).trans (s.1 _ _ p)
    have cp : 0≤C := (abs_nonneg _).trans (s.1 _ _ q)
    have rp : 0<R := zero_lt_one.trans_le r
    have co := (lift_bound (sqrt_nonneg (d:ℝ)) (s.1 _ _ p) (s.1 _ _ q)).2.trans l
    have norm : P ((u+√(d:ℝ)*v)*(u-√(d:ℝ)*v)) (B^2+d*C^2) := by
      have a := s.2.2.2.2 _ _ _ _ p p
      have b := s.2.2.2.2 _ _ _ _ (stable_nat s d) (s.2.2.2.2 _ _ _ _ q q)
      rw [show (u+√(d:ℝ)*v)*(u-√(d:ℝ)*v) = u*u - d*(v*v) by
        linear_combination -v^2 * Real.sq_sqrt (Nat.cast_nonneg d),pow_two,pow_two]
      exact s.2.2.2.1 _ _ _ _ a b
    have ml : B^2+d*C^2 ≤ R^2 := by
      apply le_trans _ (pow_le_pow_left₀ (by positivity) l 2)
      have z : (√(d:ℝ)*C)^2 = d*C^2 := by rw [mul_pow,sq_sqrt (by positivity)]
      nlinarith only [z,mul_nonneg bp (by positivity : 0≤√(d:ℝ)*C)]
    have top : 1≤R^2 := one_le_pow₀ r
    by_cases eq : u-√(d:ℝ)*v=0
    · have z : u+√(d:ℝ)*v=2*u := by linarith
      have un : u≠0 := by intro t; rw [z,t,mul_zero] at ne; contradiction
      have w := h _ _ R p un ((le_add_of_nonneg_right (by positivity)).trans l) r
      rw [z,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply w.trans
      exact mul_le_mul (by linarith [abs_nonneg u])
        (pow_le_pow_right₀ r (Nat.pow_le_pow_right (by decide) k.le_succ))
        (by positivity) (by positivity)
    have w := h _ _ _ norm (mul_ne_zero ne eq) ml top
    rw [abs_mul,←pow_mul,mul_comm 2 (2^k),←pow_succ] at w
    apply le_of_mul_le_mul_right _ rp
    rw [←pow_two]
    apply w.trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left co (by positivity)

  -- An integer lying strictly above a controlled sum of square roots pays an explicit height cost.
  let rank (k : ℕ) (x : ℝ) := ∃ P, stable P ∧ separated k P ∧ P x x

  have rank_zero : rank 0 0 := by
    obtain ⟨P,s,h⟩ := zero_stage
    exact ⟨P,s,h,stable_zero s⟩

  have rank_nonneg {k : ℕ} {u : ℝ} (a : rank k u) : 0≤u := by
    obtain ⟨_,s,_,q⟩ := a
    exact (abs_nonneg _).trans (s.1 _ _ q)

  have rank_mul {k : ℕ} {u : ℝ} (a : rank k u) (b : ℕ) : rank k (b*u) := by
    obtain ⟨P,s,h,t⟩ := a
    exact ⟨P,s,h,s.2.2.2.2 _ _ _ _ (stable_nat s b) t⟩

  have rank_more {k : ℕ} {u : ℝ} (a : rank k u) (n : ℕ) :
      rank (k+1) (u+√(n:ℝ)) := by
    obtain ⟨P,s,h,t⟩ := a
    exact ⟨lift n P,lift_stable s n,lift_separated s h n,
      (lift_stable s n).2.2.1 _ _ _ _ (extend s n t) (root s n)⟩

  have gap {k : ℕ} {u e R x : ℝ} {m : ℤ} (a : rank k u) (ep : 0<e) (rp : 1≤R)
      (xp : 0≤x) (eq : (m:ℝ)=u+e) (b : 2*(u+e)≤R) (w : e*x ≤ R) :
      x ≤ R^(2^k:ℕ) := by
    have up := rank_nonneg a
    obtain ⟨P,s,h,t⟩ := a
    have f := s.2.2.2.1 _ _ _ _ (s.2.1 m) t
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ m),eq,add_sub_cancel_left] at f
    have z := h _ _ R f ep.ne' (by linarith) rp
    rw [abs_of_pos ep] at z
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le rp)
    calc
      x*R ≤ x*(e*R^(2^k:ℕ)) := mul_le_mul_of_nonneg_left z xp
      _ = R^(2^k:ℕ)*(e*x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left w (by positivity)

  have cost {k H n : ℕ} {u e : ℝ} {m : ℤ} (a : rank k u) (ep : 0<e) (hp : 2≤H)
      (eq : (m:ℝ)=u+e) (b : u+e≤(H:ℝ)^4) (w : e*√(n:ℝ)≤(H:ℝ)^4) :
      n ≤ H^(10*2^k) := by
    have h : (2:ℝ) ≤ H := by exact_mod_cast hp
    have he : (1:ℝ) ≤ H := by linarith
    have c : 2*(u+e) ≤ (H:ℝ)^5 := by
      rw [pow_succ (H:ℝ) 4,mul_comm ((H:ℝ)^4)]
      exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ)≤2)).trans (mul_le_mul_of_nonneg_right h (by positivity))
    have g := gap a ep (one_le_pow₀ he (n:=5)) (Real.sqrt_nonneg n) eq c
      (w.trans (pow_le_pow_right₀ he (by decide)))
    have l := pow_le_pow_left₀ (Real.sqrt_nonneg _) g 2
    rw [sq_sqrt (by positivity),←pow_mul,←pow_mul,show 5*(2^k*2)=10*2^k by ring] at l
    exact_mod_cast l
  exact ⟨rank,rank_zero,rank_mul,rank_more,cost⟩

-- A single exact divisor-sum step gives a positive error after square-root scaling.
lemma residual {c S x y u : ℝ} (cp : 0<c) (l : c≤S) (xp : 0<x) (m : x≤y) (un : 0≤u)
    (a : u^2 < 4*c^2*y) (b : 4*c^2*y ≤ u^2 + 4*c^2*S) :
    ∃ e : ℝ, 0<e ∧ 2*c*√y = u+e ∧ e*√x ≤ 2*S^2 := by
  have yp := xp.trans_le m
  have square : (2*c*√y)^2 = 4*c^2*y := by rw [mul_pow,mul_pow,sq_sqrt yp.le]; norm_num
  have e : 0<2*c*√y-u := by
    apply sub_pos.mpr
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (a.trans_eq square.symm)
  refine ⟨_,e,by ring,?_⟩
  have low : 2*c*√x ≤ 2*c*√y+u :=
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt m) (by positivity : 0≤2*c)).trans
      (le_add_of_nonneg_right un)
  have t := mul_le_mul_of_nonneg_left low e.le
  apply le_of_mul_le_mul_left _ (by positivity : 0<2*c)
  have r := mul_le_mul_of_nonneg_right l (show 0≤4*c*S by have := cp.trans_le l; positivity)
  nlinarith only [square,t,b,r]

lemma edge {c S x y p j : ℕ} (cp : 1<c) (l : c≤S) (xp : 0<x) (m : x≤y)
    (rule : (j=0 ∧ x=c*p ∧ y+1=S*(p+1)) ∨ (j=1 ∧ x=c*p^2 ∧ y+1=S*(p^2+p+1))) :
    ∃ e : ℝ, 0<e ∧ 2*c*√(y:ℝ)=2*√((S:ℝ)*c)*√(x:ℝ)+j*c*√(S:ℝ)+e ∧
      e*√(x:ℝ) ≤ 2*(S:ℝ)^2 := by
  let u := 2*√((S:ℝ)*c)*√(x:ℝ)+j*c*√(S:ℝ)
  have b : (2:ℝ)≤S := by exact_mod_cast cp.trans_le l
  have c0 : (0:ℝ)<c := by positivity
  have s : u^2 < 4*(c:ℝ)^2*y ∧ 4*(c:ℝ)^2*y ≤ u^2 + 4*(c:ℝ)^2*S := by
    rcases rule with ⟨rfl,h,f⟩|⟨rfl,h,f⟩
    · have eq : (y:ℝ)+1=S*((p:ℝ)+1) := by exact_mod_cast f
      have g : u^2=4*(S:ℝ)*c*(c*p) := by
        unfold u
        rw [Nat.cast_zero,zero_mul,zero_mul,add_zero,mul_pow,mul_pow,
          sq_sqrt (by positivity),sq_sqrt (by positivity),h,Nat.cast_mul]
        ring
      rw [g]
      constructor <;> nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (c:ℝ)),
        sq_pos_of_pos c0,congrArg (fun x : ℝ => x*c^2) eq]
    have eq : (y:ℝ)+1=S*((p:ℝ)^2+p+1) := by exact_mod_cast f
    have g : u^2=(c:ℝ)^2*S*(2*p+1:ℝ)^2 := by
      have k : u=(c:ℝ)*√(S:ℝ)*(2*p+1:ℝ) := by
        unfold u
        rw [h,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,sqrt_mul (by positivity),
          sqrt_mul (by positivity),sqrt_sq (by positivity)]
        linear_combination 2*√(S:ℝ)*p*Real.sq_sqrt (Nat.cast_nonneg c)
      rw [k,mul_pow,mul_pow,sq_sqrt (by positivity)]
    rw [g]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (c:ℝ)),
      sq_pos_of_pos c0,congrArg (fun x : ℝ => x*c^2) eq]
  exact residual c0 (by exact_mod_cast l) (by exact_mod_cast xp)
    (by exact_mod_cast m) (by positivity) s.1 s.2

lemma link {x y z e u v : ℝ} {A B S c j : ℕ}
    (a : 2*c*y=2*√((S:ℝ)*c)*x+j*c*√(S:ℝ)+e)
    (b : 2*B*z=2*√((A:ℝ)*B)*y+u+v) :
    2*((c*B:ℕ):ℝ)*z=2*√(((↑(S*A:ℕ)):ℝ)*↑(c*B:ℕ))*x+
      (c*u+√((A:ℝ)*B)*(j*c*√(S:ℝ))) + (c*v+√((A:ℝ)*B)*e) := by
  push_cast
  rw [show (S:ℝ)*A*(c*B)=S*c*(A*B:ℝ) by ring,sqrt_mul (by positivity)]
  linear_combination √((A:ℝ)*B)*a + c*b

lemma growth {c S A B : ℝ} (sl : 2≤S) (a : 1≤A) (d : 0≤c) (l : c≤S)
    (b : B≤A) {w v : ℝ} (h : w≤A^4) (g : v≤3*S^2) :
    c*w+√(A*B)*v ≤ (S*A)^4 := by
  have al : A≤A^4 := le_self_pow₀ a (by decide)
  have f : √(A*B) ≤ A := sqrt_le_iff.mpr ⟨by linarith,by rw [pow_two]; gcongr⟩
  have z : c+3*S^2 ≤ S^4 := by
    have e : 4≤S^2 := by nlinarith
    nlinarith only [l,sl,e,mul_le_mul_of_nonneg_right e (sq_nonneg S)]
  calc
    c*w+√(A*B)*v ≤ c*A^4 + A^4*(3*S^2) :=
      add_le_add (mul_le_mul_of_nonneg_left h d)
        (mul_le_mul_of_nonneg_left g (sqrt_nonneg _) |>.trans
          (mul_le_mul_of_nonneg_right (f.trans al) (by positivity)))
    _ = (c+3*S^2)*A^4 := by ring
    _ ≤ _ := by rw [mul_pow]; gcongr

lemma exact_surd {n : ℕ} (e : IsSquare n) : ∃ z : ℤ, (z:ℝ)=√(n:ℝ) := by
  obtain ⟨a,t⟩ := e
  exact ⟨a,by simp [t,←pow_two,Real.sqrt_sq]⟩

lemma divsum {c : ℕ} (cp : 1<c) : c≤σ 1 c := by
  rw [sigma_one_apply]
  exact single_le_sum (f:=id) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩)

lemma gain_large {x c j : ℕ → ℕ} {m n : ℕ} (lt : m<n)
    (data : ∀ i∈Ico m n, (1<(c i) ∧ ∃ p : ℕ, p.Prime ∧ (c i).Coprime p ∧
       (((j i)=0 ∧ (x i)=(c i)*p) ∨ ((j i)=1 ∧ (x i)=(c i)*p^2)))) : 1< ∏ i∈Ico m n, σ 1 (c i) := by
  have v (i : ℕ) (hi : i∈Ico m n) : 1<σ 1 (c i) :=
    (data i hi).1.trans_le (divsum (data i hi).1)
  exact (v m (mem_Ico.mpr ⟨le_rfl,lt⟩)).trans_le
    (single_le_prod' (f:=fun i => σ 1 (c i)) (fun i hi => (v i hi).le) (mem_Ico.mpr ⟨le_rfl,lt⟩))

set_option maxHeartbeats 4000000 in
theorem gap_segment {x c j : ℕ → ℕ} {m n : ℕ} (pos : ∀ i, 0<x i) (inc : StrictMono x)
    (eq : ∀ i, x (i+1)+1=σ 1 (x i)) (lt : m<n)
    (data : ∀ i∈Ico m n, (1<(c i) ∧ ∃ p : ℕ, p.Prime ∧ (c i).Coprime p ∧
       (((j i)=0 ∧ (x i)=(c i)*p) ∨ ((j i)=1 ∧ (x i)=(c i)*p^2)))) (a : IsSquare (x m)) (b : IsSquare (x n))
    (same : IsSquare (∏ i∈Ico m n, σ 1 (c i)*c i)) :
    x m ≤ (∏ i∈Ico m n, σ 1 (c i))^(10*2^(∑ i∈Ico m n, j i)) := by
  obtain ⟨rank,rank_zero,rank_mul,rank_more,cost⟩ := radical_gap
  have offset_rank {A B S c k : ℕ} {u : ℝ} (t : rank k u) {j : ℕ} (w : j≤1) :
      rank (k+j) (c*u+√((A:ℝ)*B)*(j*c*√(S:ℝ))) := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · simpa using rank_mul t c
    have a := rank_more (rank_mul t c) (A*B*(c^2*S))
    push_cast at a ⊢
    rw [sqrt_mul (by positivity),sqrt_mul (by positivity : (0:ℝ)≤(c:ℝ)^2),
      sqrt_sq (by positivity)] at a
    simpa using a

  -- An explicit square-root expansion for an arbitrarily long segment of mixed prime and prime-square steps.
  let Path (x z A B k : ℕ) : Prop := 0<B ∧ B≤A ∧ ∃ u v : ℝ, rank k u ∧ 0≤v ∧
    (1<A → 0<v) ∧ 2*B*√(z:ℝ)=2*√((A:ℝ)*B)*√(x:ℝ)+u+v ∧
    u+v≤(A:ℝ)^4 ∧ v*√(x:ℝ)≤(A:ℝ)^4

  have base_path (n : ℕ) : Path n n 1 1 0 := by
    refine ⟨by decide,by decide,0,0,rank_zero,le_rfl,?_,?_,?_,?_⟩ <;> simp

  have prepend {c S x y z p j A B k : ℕ} (cp : 1<c) (l : c≤S) (xp : 0<x) (m : x≤y)
      (rule : (j=0 ∧ x=c*p ∧ y+1=S*(p+1)) ∨ (j=1 ∧ x=c*p^2 ∧ y+1=S*(p^2+p+1)))
      (t : Path y z A B k) : Path x z (S*A) (c*B) (k+j) := by
    obtain ⟨bp,ba,u,v,r,vp,_,b,uv,vs⟩ := t
    obtain ⟨e,ep,a,g⟩ := edge cp l xp m rule
    have sj : j≤1 := by rcases rule with h|h <;> omega
    have ap := bp.trans_le ba
    have pos : 0 < c*v+√((A:ℝ)*B)*e := by positivity
    refine ⟨by positivity,Nat.mul_le_mul l ba,_,_,offset_rank r sj,pos.le,fun _ => pos,link a b,?_,?_⟩
    · have small : e≤2*(S:ℝ)^2 := by
        have h : 1≤√(x:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast xp)
        exact (le_mul_of_one_le_right ep.le h).trans g
      have cross : (j:ℝ)*c*√(S:ℝ)≤(S:ℝ)^2 := by
        have a1 : (j:ℝ)*c≤S := by exact_mod_cast (Nat.mul_le_mul_right c sj).trans (by omega : 1*c≤S)
        have s1 : (1:ℝ) ≤ S := by exact_mod_cast (show 1≤S by omega)
        rw [pow_two]
        exact mul_le_mul a1 (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ s1 (by decide)⟩) (by positivity) (by positivity)
      rw [Nat.cast_mul,show c*u+√((A:ℝ)*B)*(j*c*√(S:ℝ))+(c*v+√((A:ℝ)*B)*e)=
        c*(u+v)+√((A:ℝ)*B)*(j*c*√(S:ℝ)+e) by ring]
      exact growth (by exact_mod_cast cp.trans_le l) (by exact_mod_cast ap)
        (by positivity) (by exact_mod_cast l) (by exact_mod_cast ba) uv (by linarith only [cross,small])
    · have v' := (mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (by exact_mod_cast m : (x:ℝ) ≤ y)) vp).trans vs
      rw [Nat.cast_mul,add_mul,mul_assoc,mul_assoc]
      exact growth (by exact_mod_cast cp.trans_le l) (by exact_mod_cast ap)
        (by positivity) (by exact_mod_cast l) (by exact_mod_cast ba) v' (by nlinarith only [g,sq_nonneg (S:ℝ)])

  have terminal {x z A B k : ℕ} (h : Path x z A B k) (a : 1<A) (sq : IsSquare z)
      (res : IsSquare (A*B*x)) : x ≤ A^(10*2^k) := by
    obtain ⟨_,_,u,v,p,_,vp,t,b,w⟩ := h
    obtain ⟨i,e⟩ := exact_surd sq
    obtain ⟨j,f⟩ := exact_surd res
    apply cost (m:=2*B*i-2*j) p (vp a) a _ b w
    push_cast
    rw [e,f]
    push_cast
    rw [sqrt_mul (by positivity : (0:ℝ)≤A*B),t]
    ring

  have step {x y z c j A B k : ℕ} (xp : 0<x) (lt : x<y) (sigma : y+1=σ 1 x)
      (s : (1<c ∧ ∃ p : ℕ, p.Prime ∧ c.Coprime p ∧
       ((j=0 ∧ x=c*p) ∨ (j=1 ∧ x=c*p^2)))) (t : Path y z A B k) : Path x z (σ 1 c*A) (c*B) (k+j) := by
    obtain ⟨cp,p,pr,u,h⟩ := s
    apply prepend (p:=p) cp (divsum cp) xp lt.le _ t
    rcases h with h|h
    · refine Or.inl ⟨h.1,h.2,?_⟩
      have e : σ 1 p=p+1 := by
        simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
      rw [sigma,h.2,isMultiplicative_sigma.map_mul_of_coprime u,e]
    refine Or.inr ⟨h.1,h.2,?_⟩
    rw [sigma,h.2,isMultiplicative_sigma.map_mul_of_coprime (u.pow_right 2),
        sigma_one_apply_prime_pow pr]
    simp [sum_range_succ,add_comm,add_left_comm,add_assoc]

  have segment {x c j : ℕ → ℕ} {m n : ℕ} (pos : ∀ i, 0<x i) (inc : StrictMono x)
      (eq : ∀ i, x (i+1)+1=σ 1 (x i)) (le : m≤n)
      (data : ∀ i∈Ico m n, (1<(c i) ∧ ∃ p : ℕ, p.Prime ∧ (c i).Coprime p ∧
       (((j i)=0 ∧ (x i)=(c i)*p) ∨ ((j i)=1 ∧ (x i)=(c i)*p^2)))) :
      Path (x m) (x n) (∏ i∈Ico m n, σ 1 (c i)) (∏ i∈Ico m n, c i)
        (∑ i∈Ico m n,j i) := by
    induction le using Nat.decreasingInduction with
    | self => simpa using base_path (x n)
    | of_succ m lt ih =>
      rw [prod_eq_prod_Ico_succ_bot lt,prod_eq_prod_Ico_succ_bot lt c,
         sum_eq_sum_Ico_succ_bot lt,add_comm (j m)]
      apply step (pos m) (inc (Nat.lt_succ_self m)) (eq m) (data m (mem_Ico.mpr ⟨le_rfl,lt⟩))
      exact ih (fun i hi => data i (mem_Ico.mpr ⟨(mem_Ico.mp hi).1.trans' (Nat.le_succ _),
        (mem_Ico.mp hi).2⟩))
  rw [prod_mul_distrib] at same
  exact terminal (segment pos inc eq lt.le data) (gain_large lt data) b (same.mul a)

-- Parity of occurrences detects a square product on a subinterval.
lemma square_fibers {s t : Finset ℕ} {c : ℕ → ℕ} (m : ∀ i∈s, c i∈t)
    (e : ∀ a∈t, Even #{i∈s | c i=a}) (f : ℕ → ℕ) :
    IsSquare (∏ i∈s, f (c i)) := by
  rw [← prod_fiberwise_of_maps_to m]
  apply isSquare_prod
  intro a ha
  have u : (∏ i∈s with c i=a, f (c i)) = ∏ _i∈s with c _i=a, f a :=
    prod_congr rfl (fun i hi => congrArg f (mem_filter.mp hi).2)
  rw [u,prod_const]
  exact (e a ha).isSquare_pow _

lemma parity_Ico {c : ℕ → ℕ} {m n a : ℕ} (l : m≤n)
    (e : (∑ i∈Ico 0 m, if c i=a then 1 else 0)%2 =
         (∑ i∈Ico 0 n, if c i=a then 1 else 0)%2) :
    Even #{i∈Ico m n | c i=a} := by
  have h := sum_Ico_consecutive (fun i => if c i=a then 1 else 0) (Nat.zero_le m) l
  simp only [sum_boole,Nat.cast_id] at h e
  rw [Nat.even_iff]
  omega

lemma color_pair {s t : Finset ℕ} (c : ℕ → ℕ) (many : 2^t.card < s.card) :
    ∃ m∈s, ∃ n∈s, m<n ∧ ∀ a∈t, Even #{i∈Ico m n | c i=a} := by
  let col (m : ℕ) (a : t) : Fin 2 :=
    ⟨(∑ i∈Ico 0 m, if c i=a.val then 1 else 0)%2,Nat.mod_lt _ (by decide)⟩
  have sz : #(univ : Finset (↥t → Fin 2)) < s.card := by
    simpa [Fintype.card_fun] using many
  obtain ⟨m,hm,n,hn,ne,p⟩ := exists_ne_map_eq_of_card_lt_of_maps_to sz
    (f:=col) (fun i _ => mem_univ _)
  rcases ne.lt_or_gt with lt|lt
  · exact ⟨m,hm,n,hn,lt,fun a ha => parity_Ico lt.le
      (congrArg Fin.val (congrFun p ⟨a,ha⟩))⟩
  exact ⟨n,hn,m,hm,lt,fun a ha => parity_Ico lt.le
    (congrArg Fin.val (congrFun p.symm ⟨a,ha⟩))⟩

-- A pair with the same color among the first K+1 marked sites has at most K marks in between.
lemma reach {a b K : ℕ} {j : ℕ → ℕ} (l : a≤b) (sm : ∀ i∈Ico a b, j i≤1)
    (g : K< ∑ i∈Ico a b, j i) :
    ∃ r∈Ico a b, (∑ i∈Ico a r, j i)=K ∧ j r=1 := by
  induction b, l using Nat.le_induction with
  | base => simp at g
  | succ b l ih =>
    by_cases h : K< ∑ i∈Ico a b, j i
    · obtain ⟨r,hr,v⟩ := ih (fun i hi => sm i (Ico_subset_Ico le_rfl b.le_succ hi)) h
      exact ⟨r,Ico_subset_Ico le_rfl b.le_succ hr,v⟩
    have hb := mem_Ico.mpr ⟨l,b.lt_succ_self⟩
    have x := sm b hb
    rw [sum_Ico_succ_top l] at g
    exact ⟨b,hb,by omega,by omega⟩

lemma mark_count {s : Finset ℕ} {j : ℕ → ℕ} (sm : ∀ i∈s, j i≤1) :
    #{i∈s | j i=1} = ∑ i∈s, j i := by
  rw [card_filter]
  apply sum_congr rfl
  intro i hi
  have := sm i hi
  split <;> omega

lemma pick_pair {a b : ℕ} {t : Finset ℕ} {j c : ℕ → ℕ}
    (l : a≤b) (sm : ∀ i∈Ico a b, j i≤1) (ct : ∀ i∈Ico a b, c i∈t)
    (g : 2^t.card< ∑ i∈Ico a b, j i) (f : ℕ → ℕ) :
    ∃ m∈Ico a b, ∃ n∈Ico a b, m<n ∧ j m=1 ∧ j n=1 ∧
      (∑ i∈Ico m n, j i)≤2^t.card ∧ IsSquare (∏ i∈Ico m n, f (c i)) := by
  obtain ⟨r,hr,u,v⟩ := reach l sm g
  obtain ⟨ar,rb⟩ := mem_Ico.mp hr
  have sub := Ico_subset_Ico (le_refl a) (show r+1≤b from rb)
  have many : 2^t.card < #{i∈Ico a (r+1) | j i=1} := by
    rw [mark_count (fun i hi => sm i (sub hi)),sum_Ico_succ_top ar,u,v]
    omega
  obtain ⟨m,hm,n,hn,lt,q⟩ := color_pair c many
  obtain ⟨mi,jm⟩ := mem_filter.mp hm
  obtain ⟨ni,jn⟩ := mem_filter.mp hn
  have w := Ico_subset_Ico (mem_Ico.mp mi).1 (Nat.le_of_lt_succ (mem_Ico.mp ni).2)
  refine ⟨m,sub mi,n,sub ni,lt,jm,jn,(sum_le_sum_of_subset w).trans u.le,?_⟩
  exact square_fibers (fun i hi => ct i (sub (Ico_subset_Ico (le_refl a) r.le_succ (w hi)))) q f

-- A length-free alternative for an arbitrary alphabet of cofactors, with variable height.
lemma slot_index {x c j : ℕ} (s : (1<c ∧ ∃ p : ℕ, p.Prime ∧ c.Coprime p ∧
       ((j=0 ∧ x=c*p) ∨ (j=1 ∧ x=c*p^2)))) : j≤1 := by
  obtain ⟨_,_,_,_,e⟩ := s
  rcases e with e|e <;> omega

theorem window {x c j : ℕ → ℕ} {a b : ℕ} {t : Finset ℕ}
    (pos : ∀ i, 0<x i) (inc : StrictMono x) (eq : ∀ i, x (i+1)+1=σ 1 (x i)) (l : a≤b)
    (data : ∀ i∈Ico a b, (1<(c i) ∧ ∃ p : ℕ, p.Prime ∧ (c i).Coprime p ∧
       (((j i)=0 ∧ (x i)=(c i)*p) ∨ ((j i)=1 ∧ (x i)=(c i)*p^2))))
    (sq : ∀ i∈Ico a b, j i=1 → IsSquare (x i))
    (ct : ∀ i∈Ico a b, c i∈t)
    (many : 2^t.card< ∑ i∈Ico a b, j i) :
    x a ≤ (∏ i∈Ico a b, σ 1 (c i))^(10*2^(2^t.card)) := by
  obtain ⟨m,hm,n,hn,lt,jm,jn,sz,h⟩ := pick_pair l (fun i hi => slot_index (data i hi)) ct
    many (fun d => σ 1 d*d)
  have sub := Ico_subset_Ico (mem_Ico.mp hm).1 (mem_Ico.mp hn).2.le
  have ok := fun i hi => data i (sub hi)
  have r := gap_segment pos inc eq lt ok (sq m hm jm) (sq n hn jn) h
  apply ((inc.monotone (mem_Ico.mp hm).1).trans r).trans
  refine (Nat.pow_le_pow_right (Nat.zero_lt_one.trans (gain_large lt ok))
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by decide) sz))).trans ?_
  apply Nat.pow_le_pow_left _ _
  exact prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
    (fun i hi _ => (data i hi).1.le.trans (divsum (data i hi).1))

lemma divsum_top {c : ℕ} (cp : 1<c) : σ 1 c ≤ c^2 := by
  rw [ArithmeticFunction.sigma_one_apply,pow_two]
  have h : c.divisors ⊆ Icc 1 c := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
  exact (sum_le_card_nsmul _ _ _ (fun i hi => (mem_Icc.mp (h hi)).2)).trans
    (by simpa [Nat.card_Icc] using Nat.mul_le_mul_right c (card_le_card h))

theorem window_cap {x c j : ℕ → ℕ} {a b D : ℕ}
    (pos : ∀ i, 0<x i) (inc : StrictMono x) (eq : ∀ i, x (i+1)+1=σ 1 (x i)) (l : a≤b)
    (data : ∀ i∈Ico a b, (1<(c i) ∧ ∃ p : ℕ, p.Prime ∧ (c i).Coprime p ∧
       (((j i)=0 ∧ (x i)=(c i)*p) ∨ ((j i)=1 ∧ (x i)=(c i)*p^2))))
    (sq : ∀ i∈Ico a b, j i=1 → IsSquare (x i))
    (bound : ∀ i∈Ico a b, c i≤D)
    (small : D^((b-a)*(20*2^(2^D)))<x a) :
    (∑ i∈Ico a b, j i) ≤ 2^D := by
  by_contra! many
  have ct (i : ℕ) (hi : i∈Ico a b) := mem_Icc.mpr ⟨(data i hi).1.le,bound i hi⟩
  have ht : #(Icc 1 D)=D := by simp
  have lim := prod_le_pow_card (Ico a b) (fun i => σ 1 (c i)) (D^2)
    (fun i hi => (divsum_top (data i hi).1).trans (Nat.pow_le_pow_left (bound i hi) _))
  rw [Nat.card_Ico] at lim
  rw [← ht] at many
  have w := window pos inc eq l data sq ct many
  rw [ht] at w
  apply small.not_ge
  refine w.trans ((Nat.pow_le_pow_left lim _).trans ?_)
  rw [← pow_mul,← pow_mul,show 2*((b-a)*(10*2^(2^D)))=(b-a)*(20*2^(2^D)) by ring]

-- Each controlled divisor step doubles the D-th power, even if the remaining cofactor changes.
lemma doubling {D a b : ℕ} (dp : 0<D) (l : a≤b) (h : D*a+a≤D*b) : a^D*2≤b^D := by
  have u (n : ℕ) : (D+n)*a^n≤D*b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc]
      apply le_trans _ (Nat.mul_le_mul_right b ih)
      rw [mul_right_comm _ (a^n),mul_right_comm _ (a^n) b]
      exact Nat.mul_le_mul_right (a^n) (by nlinarith only [h,Nat.mul_le_mul_left n l])
  exact Nat.le_of_mul_le_mul_left (by
    rw [show D*(a^D*2)=(D+D)*a^D by ring]
    exact u D) dp

lemma extra {x y c q D : ℕ} (cp : 1<c) (qp : 1<q) (sm : c≤D) (e : x=c*q)
    (eq : y+1=σ 1 x) : D*x+x≤D*y := by
  have l : q<x := by rw [e]; exact lt_mul_of_one_lt_left (by omega) cp
  have p : 0<x := by omega
  have h : ({1,q,x} : Finset ℕ) ⊆ x.divisors := by
    intro i hi
    rw [Nat.mem_divisors]
    refine ⟨?_,p.ne'⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact one_dvd _
    · rw [e]; exact dvd_mul_left _ _
    exact dvd_refl _
  rw [ArithmeticFunction.sigma_one_apply] at eq
  have r := sum_le_sum_of_subset (f:=id) h
  rw [sum_insert (by simp; omega : (1:ℕ) ∉ ({q,x} : Finset ℕ)),sum_pair l.ne] at r
  simp only [id_eq] at r
  have w : x+q≤y := by omega
  exact (Nat.add_le_add_left (show x≤D*q by rw [e]; exact Nat.mul_le_mul_right q sm) _).trans
    (by rw [← mul_add]; exact Nat.mul_le_mul_left D w)

lemma slot_double {x y c j D : ℕ} (s : (1<c ∧ ∃ p : ℕ, p.Prime ∧ c.Coprime p ∧
       ((j=0 ∧ x=c*p) ∨ (j=1 ∧ x=c*p^2)))) (sm : c≤D)
    (l : x≤y) (eq : y+1=σ 1 x) : x^D*2≤y^D := by
  obtain ⟨cp,p,pr,_,q⟩ := s
  apply doubling (by omega) l
  rcases q with h|h
  · exact extra cp pr.one_lt sm h.2 eq
  exact extra cp (one_lt_pow₀ pr.one_lt (by decide : (2:ℕ)≠0)) sm h.2 eq

-- Counting marks from a nondecreasing integer potential on every sufficiently marked subinterval.
lemma count_potential {a b K : ℕ} {j U : ℕ → ℕ} (sm : ∀ i, j i≤1) (mon : Monotone U)
    (pay : ∀ m n, m<n → K< ∑ i∈Ico m n, j i → U m < U n)
    (ab : a≤b) : (∑ i∈Ico a b, j i) + (K+1)*U a ≤ K+(K+1)*U b := by
  suffices h : ∀ d m, m≤b → b ≤ m+d → (∑ i∈Ico m b, j i) + (K+1)*U m ≤ K+(K+1)*U b from
    h b a ab (by omega)
  intro d
  induction d with
  | zero =>
    intro m l h
    have e : m=b := by omega
    simp [e]
  | succ d ih =>
    intro m l h
    by_cases w : K<∑ i∈Ico m b, j i
    · obtain ⟨r,hr,v,z⟩ := reach l (fun i _ => sm i) w
      obtain ⟨mr,rb⟩ := mem_Ico.mp hr
      have u : (∑ i∈Ico m (r+1), j i)=K+1 := by rw [sum_Ico_succ_top mr,v,z]
      have e := pay m (r+1) (by omega) (by omega)
      have s := ih (r+1) rb (by omega)
      have t := Nat.mul_le_mul_left (K+1) e
      rw [Nat.mul_succ] at t
      rw [← sum_Ico_consecutive j (show m≤r+1 by omega) (show r+1≤b from rb),u]
      omega
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (mon l))

lemma plus_bad {K : ℕ} {j U bad : ℕ → ℕ} (sm : ∀ i, j i≤1) (mon : Monotone U)
    (pay : ∀ m n, m<n → (∀ i∈Ico m n, bad i=0) →
      K< ∑ i∈Ico m n, j i → U m < U n) (N : ℕ) :
    (∑ i∈range N, j i) ≤ K+(K+1)*((∑ i∈range N, bad i)+U N) := by
  let F (a : ℕ) := (∑ i∈range a, bad i)+U a
  have mono : Monotone F := fun _ _ le =>
    Nat.add_le_add (sum_le_sum_of_subset (range_mono le)) (mon le)
  have g (m n : ℕ) (lt : m<n) (w : K< ∑ i∈Ico m n, j i) : F m < F n := by
    unfold F
    by_cases h : ∀ i∈Ico m n, bad i=0
    · exact Nat.add_lt_add_of_le_of_lt (sum_le_sum_of_subset (range_mono lt.le)) (pay m n lt h w)
    push Not at h
    obtain ⟨i,hi,z⟩ := h
    have q := (show 0<bad i by omega).trans_le (single_le_sum (f:=bad) (fun _ _ => Nat.zero_le _) hi)
    have f := sum_Ico_consecutive bad (Nat.zero_le m) lt.le
    simp only [Nat.Ico_zero_eq_range] at f
    exact Nat.add_lt_add_of_lt_of_le (by omega) (mon lt.le)
  have r := count_potential sm mono g (Nat.zero_le N)
  rw [Nat.Ico_zero_eq_range] at r
  exact (Nat.le_add_right _ _).trans r

-- An integer scale recording simultaneous passage of time and multiplicative growth.
lemma growth_scale {x : ℕ → ℕ} {a b D : ℕ} (ab : a≤b) (pos : ∀ i, 0<x i)
    (ex : ∀ i∈Ico a b, x i ^ D * 2 ≤ x (i+1) ^ D) :
    min a (Nat.log 2 (x a ^ D)) + (b-a) ≤ min b (Nat.log 2 (x b ^ D)) := by
  induction b, ab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have u := ih (fun i hi => ex i (Ico_subset_Ico le_rfl b.le_succ hi))
    have v := Nat.log_mono_right (b:=2) (ex b (mem_Ico.mpr ⟨h,b.lt_succ_self⟩))
    rw [Nat.log_mul_base (by decide) (pow_ne_zero D (pos b).ne')] at v
    omega

lemma pay_scale {x : ℕ → ℕ} {a b D E : ℕ} (ab : a<b) (pos : ∀ i, 0<x i)
    (ex : ∀ i∈Ico a b, x i ^ D * 2 ≤ x (i+1) ^ D)
    (height : x a≤D^((b-a)*E)) :
    let M := D*E*D+1
    let t := fun i => min i (Nat.log 2 (x i ^ D))+1
    Nat.log 2 (t a^M) < Nat.log 2 (t b^M) := by
  intro M t
  have g := growth_scale ab.le pos ex
  have top := Nat.log_mono_right (b:=2) (Nat.pow_le_pow_left
    (height.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) D)
  rw [← pow_mul,← pow_mul,Nat.log_pow (by decide),show D*((b-a)*E*D)=D*E*D*(b-a) by ring] at top
  have gain : t a+(b-a)≤t b := by unfold t; omega
  have p : t a≤M*(b-a) := by unfold M t; rw [add_mul,one_mul]; omega
  have u := doubling (show 0<M by unfold M; omega) (show t a≤t b by omega)
    ((Nat.add_le_add_left p (M*t a)).trans (by rw [←mul_add]; exact Nat.mul_le_mul_left _ gain))
  have r := Nat.log_mono_right (b:=2) u
  rw [Nat.log_mul_base (by decide) (by unfold t; positivity)] at r
  exact r

-- Each packet of square occurrences either includes an exception or advances the logarithmic scale.
lemma bound_marks {x c j bad : ℕ → ℕ} {D : ℕ}
    (pos : ∀ i, 0<x i) (inc : StrictMono x) (eq : ∀ i, x (i+1)+1=σ 1 (x i))
    (sm : ∀ i, j i≤1)
    (data : ∀ i, bad i=0 → (1<(c i) ∧ ∃ p : ℕ, p.Prime ∧ (c i).Coprime p ∧
       (((j i)=0 ∧ (x i)=(c i)*p) ∨ ((j i)=1 ∧ (x i)=(c i)*p^2))) ∧ c i≤D)
    (sq : ∀ i, j i=1 → IsSquare (x i)) (N : ℕ) :
    let K := 2^D
    let M := D*(20*2^K)*D+1
    (∑ i∈range N, j i) ≤ K+(K+1)*((∑ i∈range N, bad i)+ M*(Nat.log 2 (N+1)+1)) := by
  intro K M
  let t := fun i => min i (Nat.log 2 (x i ^ D))+1
  let U (i : ℕ) := Nat.log 2 (t i ^ M)
  have mon : Monotone U := by
    intro i h l
    exact Nat.log_mono_right (Nat.pow_le_pow_left
      (Nat.add_le_add_right (min_le_min l (Nat.log_mono_right (Nat.pow_le_pow_left
        (inc.monotone l) _))) _) _)
  have pay (a b : ℕ) (lt : a<b) (ok : ∀ i∈Ico a b, bad i=0)
      (many : K<∑ i∈Ico a b, j i) : U a < U b := by
    have p := fun i hi => data i (ok i hi)
    apply pay_scale (E:=20*2^K) lt pos
    · exact fun i hi => slot_double (p i hi).1 (p i hi).2 (inc.monotone i.le_succ) (eq i)
    by_contra! h
    exact many.not_ge (window_cap pos inc eq lt.le (fun i hi => (p i hi).1)
      (fun i _ => sq i) (fun i hi => (p i hi).2) h)
  have q : U N≤M*(Nat.log 2 (N+1)+1) := by
    have h := Nat.log_mono_right (b:=2) (Nat.pow_le_pow_left
      ((show t N≤N+1 by unfold t; omega).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) (N+1)).le) M)
    rw [← pow_mul,Nat.log_pow (by decide),mul_comm] at h
    exact h
  exact (plus_bad sm mon pay N).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left q _)) _)

-- In any strict orbit the number of squares up to time N is O_D(log N) plus a multiple of the number of large cofactors.
open Classical in
theorem square_visits {x : ℕ → ℕ} (pos : ∀ i, 0<x i) (inc : StrictMono x)
    (eq : ∀ i, x (i+1)+1=σ 1 (x i)) (D N : ℕ) :
    let K := 2^D
    let M := D*(20*2^K)*D+1
    let B := #{i∈range N | ¬∃ c p : ℕ, 1<c ∧ c≤D ∧ p.Prime ∧ c.Coprime p ∧
      ((¬IsSquare (x i) ∧ x i=c*p) ∨ (IsSquare (x i) ∧ x i=c*p^2))};
    #{i∈range N | IsSquare (x i)} ≤ K+(K+1)*(B+ M*(Nat.log 2 (N+1)+1)) := by
  classical
  intro K M B
  let j (i : ℕ) := if IsSquare (x i) then 1 else 0
  let G (i : ℕ) := ∃ c p : ℕ, 1<c ∧ c≤D ∧ p.Prime ∧ c.Coprime p ∧
      ((¬IsSquare (x i) ∧ x i=c*p) ∨ (IsSquare (x i) ∧ x i=c*p^2))
  let bad (i : ℕ) := if ¬G i then 1 else 0
  have h (i : ℕ) : ∃ c, c≤D ∧ (bad i=0 → (1<c ∧ ∃ p : ℕ, p.Prime ∧ c.Coprime p ∧
       (((j i)=0 ∧ (x i)=c*p) ∨ ((j i)=1 ∧ (x i)=c*p^2)))) := by
    by_cases g : G i
    · obtain ⟨c,p,cp,sm,pr,co,w⟩ := g
      refine ⟨c,sm,fun _ => ⟨cp,p,pr,co,?_⟩⟩
      rcases w with w|w
      · exact Or.inl ⟨if_neg w.1,w.2⟩
      exact Or.inr ⟨if_pos w.1,w.2⟩
    exact ⟨0,by simp [bad,g]⟩
  choose c hc using h
  have q := bound_marks pos inc eq (j:=j) (fun i => by unfold j; split <;> decide)
    (fun i z => ⟨(hc i).2 z,(hc i).1⟩) (fun i hi => by simpa [j] using hi) N
  have f : (∑ i∈range N, bad i)=B := by unfold bad B G; rw [card_filter]
  rw [f] at q
  rw [card_filter]
  exact q

-- An elementary upper bound for every one-step logarithmic height increment.
lemma div_blocks (n k : ℕ) : (∑ d∈Ico 1 (2^k), n/d) ≤ n*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have p := Nat.two_pow_pos k
    have l := Nat.pow_le_pow_right (by decide : 0<2) k.le_succ
    rw [← sum_Ico_consecutive (fun d => n/d) (show 1≤2^k from p) l,mul_add,mul_one]
    apply Nat.add_le_add ih
    apply (sum_le_card_nsmul _ _ (n/2^k) (fun d hd => Nat.div_le_div_left (mem_Ico.mp hd).1 p)).trans
    rw [Nat.card_Ico,pow_succ,nsmul_eq_mul,show 2^k*2-2^k=2^k by omega]
    exact Nat.mul_div_le _ _

lemma small_sigma {n : ℕ} (p : 0<n) : σ 1 n ≤ n*(Nat.log 2 n+1) := by
  have h : n.divisors ⊆ Ico 1 (2^(Nat.log 2 n+1)) := by
    intro d hd
    exact mem_Ico.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd p
      (Nat.mem_divisors.mp hd).1).trans_lt (Nat.lt_pow_succ_log_self (by decide) n)⟩
  rw [ArithmeticFunction.sigma_one_apply,← Nat.sum_div_divisors n (fun d => d)]
  exact (sum_le_sum_of_subset h).trans (div_blocks _ _)

lemma log_ratio {x y k : ℕ} (yp : 0<y) (h : y≤x*k) :
    Nat.log 2 y ≤ Nat.log 2 x+Nat.log 2 k+1 := by
  have z := Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) x)
    (Nat.lt_pow_succ_log_self (by decide : 1<2) k)
  rw [←pow_add,show (Nat.log 2 x).succ+(Nat.log 2 k).succ=Nat.log 2 x+Nat.log 2 k+1+1 by omega] at z
  exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide : 1<2) yp.ne').mpr (h.trans_lt z))

lemma log_step {x y : ℕ} (xp : 0<x) (yp : 0<y) (h : y+1=σ 1 x) :
    Nat.log 2 y ≤ Nat.log 2 x + Nat.log 2 (Nat.log 2 x+1)+1 :=
  log_ratio yp ((Nat.le_succ _).trans (h.le.trans (small_sigma xp)))

-- Bound the change of an amplified logarithmic scale by one at all sufficiently late sites.
lemma gentle {a b R : ℕ} (rp : 0<R) (ap : 0<a) (l : a≤b)
    (h : 2*R*b ≤ 2*R*a + a) :
    Nat.log 2 (b^R) ≤ Nat.log 2 (a^R)+1 := by
  have amp (n : ℕ) : 2*R*b^n≤2*R*a^n+n*b^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have v := Nat.mul_le_mul_right (b^n) h
      have u := Nat.mul_le_mul_right a ih
      have q := Nat.mul_le_mul_left ((n+1)*b^n) l
      rw [pow_succ,pow_succ]
      linarith only [v,u,q]
  have e : b^R≤a^R*2 := by
    apply Nat.le_of_mul_le_mul_left _ rp
    linarith only [amp R]
  have u := Nat.log_mono_right (b:=2) e
  rw [Nat.log_mul_base (by decide) (by positivity)] at u
  exact u

lemma exp_square {r : ℕ} (h : 4≤r) : r*r≤2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ n le ih =>
    rw [pow_succ]
    nlinarith only [le,ih]

lemma log_gentle {A q i : ℕ} (p : 0<q) (large : A*(2*A+6) ≤ i) :
    A*(Nat.log 2 q+2) ≤ i+q := by
  by_cases h : Nat.log 2 q≤2*A+4
  · exact ((Nat.mul_le_mul_left A (by omega : Nat.log 2 q+2≤2*A+6)).trans large).trans
      (Nat.le_add_right _ _)
  have le : 4≤Nat.log 2 q := by omega
  have r := (exp_square le).trans (Nat.pow_log_le_self 2 p.ne')
  have e : 2*A≤Nat.log 2 q := by omega
  nlinarith only [r,Nat.mul_le_mul_right (Nat.log 2 q) e,Nat.mul_le_mul_left A le,
    Nat.zero_le i,Nat.zero_le A]

lemma near_step {x : ℕ → ℕ} (pos : ∀ i, 0<x i) (inc : StrictMono x)
    (eq : ∀ i, x (i+1)+1=σ 1 (x i)) {R i : ℕ} (rp : 0<R)
    (large : (2*R)*(2*(2*R)+6) ≤ i) :
    let t := fun n => n+(Nat.log 2 (x n)+1)
    Nat.log 2 (t (i+1)^R) ≤ Nat.log 2 (t i^R)+1 := by
  intro t
  have u := log_step (pos i) (pos _) (eq i)
  have g := log_gentle (q:=Nat.log 2 (x i)+1) (by omega) large
  have l : t i ≤ t (i+1) := Nat.add_le_add i.le_succ
    (Nat.add_le_add_right (Nat.log_mono_right (inc.monotone i.le_succ)) _)
  apply gentle rp (by unfold t; omega) l
  have e : t (i+1) ≤ t i + (Nat.log 2 (Nat.log 2 (x i)+1)+2) := by unfold t; omega
  exact (Nat.mul_le_mul_left (2*R) e).trans (by rw [mul_add]; exact Nat.add_le_add_left g _)

-- The scale advances by at most two per interruption of the simple prime chain.
lemma sum_runs {U e : ℕ → ℕ} {m N : ℕ} (le : m≤N)
    (step : ∀ i ≥ m, U (i+1) ≤ U i + 1)
    (run : ∀ a ≥ m, ∀ b≥a, (∀ i∈Ico a b, e i=0) → U b ≤ U a + 1) :
    U N ≤ U m + 2*(∑ i∈range N, e i)+1 := by
  have z : ∃ a∈Icc m N, U a≤ U m+2*(∑ i∈range N, e i) ∧ ∀ i∈Ico a N, e i=0 := by
    induction N, le using Nat.le_induction with
    | base => exact ⟨m,mem_Icc.mpr ⟨le_rfl,le_rfl⟩,Nat.le_add_right _ _,by simp⟩
    | succ n l ih =>
      obtain ⟨a,ha,u,v⟩ := ih
      obtain ⟨ma,an⟩ := mem_Icc.mp ha
      rw [sum_range_succ]
      by_cases q : e n=0
      · refine ⟨a,mem_Icc.mpr ⟨ma,an.trans n.le_succ⟩,by omega,?_⟩
        intro i hi
        obtain ⟨ai,ib⟩ := mem_Ico.mp hi
        by_cases w : i=n
        · exact w.symm ▸ q
        exact v i (mem_Ico.mpr ⟨ai,by omega⟩)
      have h := run a ma n an v
      have f := step n l
      exact ⟨n+1,mem_Icc.mpr ⟨l.trans n.le_succ,le_rfl⟩,by omega,by simp⟩
  obtain ⟨a,ha,u,v⟩ := z
  have h := run a (mem_Icc.mp ha).1 N (mem_Icc.mp ha).2 v
  omega

lemma exp_height {x : ℕ → ℕ} {R m N : ℕ} {e : ℕ → ℕ} (le : m≤N)
    (pos : ∀ i, 0<x i) (inc : StrictMono x) (eq : ∀ i, x (i+1)+1=σ 1 (x i))
    (rp : 0<R) (large : (2*R)*(2*(2*R)+6) ≤ m)
    (run : ∀ a ≥ m, ∀ b≥a, (∀ i∈Ico a b, e i=0) →
      2*R*(b+(Nat.log 2 (x b)+1)) ≤ 2*R*(a+(Nat.log 2 (x a)+1))+(a+(Nat.log 2 (x a)+1))) :
    R*Nat.log 2 (N+1) ≤ Nat.log 2 ((m+(Nat.log 2 (x m)+1))^R)+2*(∑ i∈range N, e i)+1 := by
  let t := fun i => i+(Nat.log 2 (x i)+1)
  let U := fun i => Nat.log 2 (t i^R)
  have f (a b : ℕ) (h : a≤b) : t a≤t b :=
    Nat.add_le_add h (Nat.add_le_add_right (Nat.log_mono_right (inc.monotone h)) _)
  have r := sum_runs (U:=U) (e:=e) le
    (fun i hi => near_step pos inc eq rp (large.trans hi))
    (fun a ha b hb h => gentle rp (by unfold t; omega) (f a b hb) (run a ha b hb h))
  apply le_trans _ r
  have z := Nat.log_mono_right (b:=2) (Nat.pow_le_pow_left
    ((Nat.pow_log_le_self 2 (by omega : N+1≠0)).trans (show N+1≤t N by unfold t; omega)) R)
  rw [← pow_mul,Nat.log_pow (by decide),mul_comm] at z
  exact z

-- A coprime linear slot at a nonsquare of the normal form removes exactly the distinguished prime.
lemma simple_shape {x c p : ℕ}
    (norm : IsSquare x ∨ ∃ q e u : ℕ, q.Prime ∧ q % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ q.Coprime u ∧ x = q^e * u^2)
    (pp : p.Prime) (co : c.Coprime p) (ns : ¬IsSquare x) (eq : x=c*p) :
    IsSquare c ∧ p%12=1 := by
  have e : ¬p^2∣x := by
    intro h
    rw [eq,pow_two] at h
    exact pp.ne_one (co.symm.eq_one_of_dvd (Nat.dvd_of_mul_dvd_mul_right pp.pos h))
  obtain ⟨q,f,u,qp,res,exp,_,fac⟩ := norm.resolve_left ns
  have d : p∣x := by rw [eq]; exact dvd_mul_left _ _
  rw [fac] at d e
  have a : p=q := by
    rcases pp.dvd_mul.mp d with w|w
    · exact ((Nat.dvd_prime qp).mp (pp.dvd_of_dvd_pow w)).resolve_left pp.ne_one
    exact (e ((pow_dvd_pow_of_dvd (pp.dvd_of_dvd_pow w) 2).trans (dvd_mul_left _ _))).elim
  subst q
  have u1 : f=1 := by
    by_contra ne
    exact e ((pow_dvd_pow p (by omega : 2≤f)).trans (dvd_mul_right _ _))
  rw [eq,u1,pow_one,mul_comm p] at fac
  exact ⟨⟨u,(Nat.mul_right_cancel pp.pos fac).trans (pow_two _)⟩,res⟩

lemma linear_edge {x y c p : ℕ} (eq : y+1=σ 1 x) (pp : p.Prime)
    (co : c.Coprime p) (t : x=c*p) : y+1=σ 1 c*(p+1) := by
  have e : σ 1 p=p+1 := by
    simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pp
  rw [eq,t,isMultiplicative_sigma.map_mul_of_coprime co,e]

lemma linear_growth {x y c p D : ℕ} (eq : y+1=σ 1 x) (pp : p.Prime)
    (co : c.Coprime p) (t : x=c*p) (cp : 1<c) (bound : c≤D) (yp : 0<y) :
    Nat.log 2 y ≤ Nat.log 2 x + (2*D+1) := by
  have h : y≤x*(2*D) := by
    have e := linear_edge eq pp co t
    refine ((Nat.le_succ _).trans e.le).trans ?_
    have u := Nat.mul_le_mul (divsum_top cp) (show p+1≤2*p by have := pp.pos; omega)
    exact u.trans (by rw [t]; nlinarith only [Nat.mul_le_mul_left (2*c*p) bound])
  have v := log_ratio yp h
  have := Nat.log_le_self 2 (2*D)
  omega

-- Extract a finite affine prime chain and transfer its initial height to the orbit.
lemma lower_chain {x : ℕ → ℕ} {a b D E L₀ : ℕ}
    (eq : ∀ i, x (i+1)+1=σ 1 (x i))
    (norm : ∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2)
    (pure : ∀ i∈Ico a b, ∃ c p : ℕ, 1<c ∧ c≤D ∧ p.Prime ∧ c.Coprime p ∧
      ¬IsSquare (x i) ∧ x i=c*p)
    (high : ∀ L≥L₀, ∀ c p : ℕ → ℕ,
      (∀ i<L, 1<c i ∧ c i≤D ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧ (c i).Coprime (p i)) →
      (∀ i, i+1<L → c (i+1)*p (i+1)+1=σ 1 (c i)*(p i+1)) →
      2^(E*L) ≤ c 0*p 0)
    (ab : a<b) (len : L₀≤b-a) : E*(b-a)≤Nat.log 2 (x a) := by
  choose! c p cp sm pr co ns val using pure
  have h (i : ℕ) (hi : i<b-a) : a+i∈Ico a b := mem_Ico.mpr ⟨by omega,by omega⟩
  have u : 2^(E*(b-a)) ≤ c (a+0)*p (a+0) := by
    apply high (b-a) len (fun i => c (a+i)) (fun i => p (a+i))
    · intro i hi
      have w := h i hi
      have g := simple_shape (norm _) (pr _ w) (co _ w) (ns _ w) (val _ w)
      exact ⟨cp _ w,sm _ w,g.1,pr _ w,g.2,co _ w⟩
    intro i hi
    have w := h i (by omega)
    rw [← val _ (h _ hi),← add_assoc]
    exact linear_edge (eq _) (pr _ w) (co _ w) (val _ w)
  rw [add_zero,← val _ (mem_Ico.mpr ⟨le_rfl,ab⟩)] at u
  exact Nat.le_log_of_pow_le (by decide) u

lemma linear_block {x : ℕ → ℕ} {a b D : ℕ}
    (pos : ∀ i, 0<x i) (eq : ∀ i, x (i+1)+1=σ 1 (x i)) (ab : a≤b)
    (pure : ∀ i∈Ico a b, ∃ c p : ℕ, 1<c ∧ c≤D ∧ p.Prime ∧ c.Coprime p ∧
      ¬IsSquare (x i) ∧ x i=c*p) :
    b+(Nat.log 2 (x b)+1) ≤ a+(Nat.log 2 (x a)+1)+(2*D+2)*(b-a) := by
  induction b, ab using Nat.le_induction with
  | base => simp
  | succ b l ih =>
    have h := ih (fun i hi => pure i (Ico_subset_Ico le_rfl b.le_succ hi))
    obtain ⟨c,p,cp,sm,pr,co,_,u⟩ := pure b (mem_Ico.mpr ⟨l,b.lt_succ_self⟩)
    have q := linear_growth (eq _) pr co u cp sm (pos _)
    rw [show b+1-a=b-a+1 by omega,mul_add,mul_one]
    omega

-- If low-height prime chains have bounded length, interruptions must outnumber every multiple of log time.
lemma rare_incompatible {x e : ℕ → ℕ} {D : ℕ} (pos : ∀ i, 0<x i)
    (inc : StrictMono x) (eq : ∀ i, x (i+1)+1=σ 1 (x i))
    (norm : ∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2)
    (free : ∀ i, e i=0 → ∃ c p : ℕ, 1<c ∧ c≤D ∧ p.Prime ∧ c.Coprime p ∧
      ¬IsSquare (x i) ∧ x i=c*p)
    (finite : ∀ D E : ℕ, ∃ L₀ : ℕ, ∀ L≥L₀, ∀ c p : ℕ → ℕ,
      (∀ i<L, 1<c i ∧ c i≤D ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧ (c i).Coprime (p i)) →
      (∀ i, i+1<L → c (i+1)*p (i+1)+1=σ 1 (c i)*(p i+1)) →
      2^(E*L) ≤ c 0*p 0)
    (R : ℕ) (rp : 0<R) :
    ∃ m : ℕ, ∀ N ≥ m, R*Nat.log 2 (N+1) ≤
      Nat.log 2 ((m+(Nat.log 2 (x m)+1))^R)+2*(∑ i∈range N, e i)+1 := by
  let E := 2*R*(2*D+2)
  obtain ⟨L₀,high⟩ := finite D E
  let m := (2*R)*(2*(2*R)+6)+E*L₀
  refine ⟨m,fun N hm => exp_height hm pos inc eq rp (by unfold m; omega) ?_⟩
  intro a ma b ab good
  have pure := fun i hi => free i (good i hi)
  have d : E*(b-a) ≤ a+(Nat.log 2 (x a)+1) := by
    rcases ab.eq_or_lt with rfl|lt
    · simp
    by_cases t : L₀≤b-a
    · have q := lower_chain eq norm pure high lt t
      omega
    have w := Nat.mul_le_mul_left E (le_of_not_ge t)
    unfold m at ma
    omega
  have h := Nat.mul_le_mul_left (2*R) (linear_block pos eq ab pure)
  rw [mul_add (2*R) (a+_),← mul_assoc (2*R) (2*D+2)] at h
  exact h.trans (Nat.add_le_add_left d _)

theorem many_interruptions {x e : ℕ → ℕ} {D : ℕ} (pos : ∀ i, 0<x i)
    (inc : StrictMono x) (eq : ∀ i, x (i+1)+1=σ 1 (x i))
    (norm : ∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2)
    (free : ∀ i, e i=0 → ∃ c p : ℕ, 1<c ∧ c≤D ∧ p.Prime ∧ c.Coprime p ∧
      ¬IsSquare (x i) ∧ x i=c*p)
    (finite : ∀ D E : ℕ, ∃ L₀ : ℕ, ∀ L≥L₀, ∀ c p : ℕ → ℕ,
      (∀ i<L, 1<c i ∧ c i≤D ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧ (c i).Coprime (p i)) →
      (∀ i, i+1<L → c (i+1)*p (i+1)+1=σ 1 (c i)*(p i+1)) →
      2^(E*L) ≤ c 0*p 0)
    (C : ℕ) : ∃ m : ℕ, ∀ N ≥ m, C*(Nat.log 2 (N+1)+1) < ∑ i∈range N, e i := by
  let R := 2*C+1
  obtain ⟨m,p⟩ := rare_incompatible pos inc eq norm free finite R (Nat.succ_pos _)
  let B := Nat.log 2 ((m+(Nat.log 2 (x m)+1))^R)
  refine ⟨m+2^(B+2*C+2),?_⟩
  intro N le
  have u := p N ((Nat.le_add_right m _).trans le)
  have w := Nat.le_log_of_pow_le (by decide : 1<2) (((Nat.le_add_left (2^(B+2*C+2)) m).trans le).trans N.le_succ)
  change R*Nat.log 2 (N+1) ≤ B+2*(∑ i∈range N, e i)+1 at u
  unfold R at u
  linarith only [u,w]

-- Quantitative incompatibility of the two conditions through the frequency of square visits.
lemma budget_total {A K M L B S : ℕ} (lp : 1≤L) (bad : B≤A*L)
    (visit : S≤K+(K+1)*(B+M*L)) :
    B+S ≤ (A+K+(K+1)*(A+M))*L := by
  have u := Nat.mul_le_mul_left (K+1) (Nat.add_le_add_right bad (M*L))
  have v := Nat.mul_le_mul_left K lp
  linarith only [bad,visit,u,v]

open Classical in
theorem frequency_exclusion {x : ℕ → ℕ} {D A : ℕ} (pos : ∀ i, 0<x i)
    (inc : StrictMono x) (eq : ∀ i, x (i+1)+1=σ 1 (x i))
    (norm : ∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2)
    (rare : ∀ m : ℕ, ∃ N ≥ m, #{i∈range N | ¬∃ c p : ℕ, 1<c ∧ c≤D ∧ p.Prime ∧ c.Coprime p ∧
      ((¬IsSquare (x i) ∧ x i=c*p) ∨ (IsSquare (x i) ∧ x i=c*p^2))} ≤ A*(Nat.log 2 (N+1)+1))
    (finite : ∀ D E : ℕ, ∃ L₀ : ℕ, ∀ L≥L₀, ∀ c p : ℕ → ℕ,
      (∀ i<L, 1<c i ∧ c i≤D ∧ IsSquare (c i) ∧ (p i).Prime ∧ p i % 12 = 1 ∧ (c i).Coprime (p i)) →
      (∀ i, i+1<L → c (i+1)*p (i+1)+1=σ 1 (c i)*(p i+1)) →
      2^(E*L) ≤ c 0*p 0) : False := by
  classical
  let G (i : ℕ) := ∃ c p : ℕ, 1<c ∧ c≤D ∧ p.Prime ∧ c.Coprime p ∧
      ((¬IsSquare (x i) ∧ x i=c*p) ∨ (IsSquare (x i) ∧ x i=c*p^2))
  let bad (i : ℕ) := if ¬G i then 1 else 0
  let j (i : ℕ) := if IsSquare (x i) then 1 else 0
  let e (i : ℕ) := bad i+j i
  have free : ∀ i, e i=0 → ∃ c p : ℕ, 1<c ∧ c≤D ∧ p.Prime ∧ c.Coprime p ∧
      ¬IsSquare (x i) ∧ x i=c*p := by
    intro i hi
    have g : G i := by
      by_contra h
      have n : bad i=1 := if_pos h
      unfold e at hi
      omega
    have ns : ¬IsSquare (x i) := by
      intro h
      have n : j i=1 := if_pos h
      unfold e at hi
      omega
    obtain ⟨c,p,u,v,w,t,q⟩ := g
    exact ⟨c,p,u,v,w,t,q.resolve_right (fun z => ns z.1)⟩
  let K := 2^D
  let M := D*(20*2^K)*D+1
  obtain ⟨m,u⟩ := many_interruptions pos inc eq norm free finite (A+K+(K+1)*(A+M))
  obtain ⟨N,hm,r⟩ := rare m
  have s := square_visits pos inc eq D N
  have t := u N hm
  have v : (∑ i∈range N, e i)=#{i∈range N | ¬∃ c p : ℕ, 1<c ∧ c≤D ∧ p.Prime ∧ c.Coprime p ∧
      ((¬IsSquare (x i) ∧ x i=c*p) ∨ (IsSquare (x i) ∧ x i=c*p^2))} + #{i∈range N | IsSquare (x i)} := by
    unfold e bad j G
    rw [sum_add_distrib,card_filter,card_filter]
  rw [v] at t
  exact t.not_ge (budget_total (Nat.succ_pos _) r s)

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1.H1 := by
  intro rare finite x inc large eq norm
  by_cases visits : ∀ m : ℕ, ∃ i ≥ m, IsSquare (x i)
  · obtain ⟨D,A,h⟩ := rare x inc large eq norm visits
    exact (frequency_exclusion (fun i => Nat.zero_lt_of_lt (large i)) inc eq norm h finite).elim
  push Not at visits
  obtain ⟨m,h⟩ := visits
  exact ⟨m,fun i hi _ _ _ _ _ => h (i+1) (by omega)⟩

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1
