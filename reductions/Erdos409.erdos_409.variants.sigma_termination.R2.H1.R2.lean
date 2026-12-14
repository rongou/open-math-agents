import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H1.R2 of step Erdos409.erdos_409.variants.sigma_termination.R2.H1
-- Credit: @SeokhunEom

/-!
Wide complementary factors on a strictly increasing trajectory.

For x>1 put d=x.minFac and g=x/d-d, with natural subtraction. Mark x
when 10^24 g^10 > x^3. Write B for the number of marks up to time N,
excluding the term at N. The unconditional frequency lemma proves

  N ≤ 2 (B+1) 2400002 ⌊x(N)^(1/5)⌋

for N ≥ 2·10^44 on every strictly increasing trajectory. Hence a
square-root bound on B forces x(N) to grow at least as fast as N^(5/2).
A subsequence with smaller normalized height then rules out such a path.

To see the local estimate, a large unmarked composite must be a product
of two primes, and two consecutive such products force the class 23 mod 24.
Take k=⌊√x(0)⌋ in that class and 10^18 U^10 ≤ k < 10^18 (U+1)^10.
In a run without marks, the products have centers k+i+e(i) and half-gaps
h(i). The residual w(i)=x(i)-(k+i)^2 is nondecreasing and its increment
2e(i)-1 is at most U^2.

For offsets a=e(i), b=e(i+1) between 3 and 100 U^2 put s=⌊√min(a,b)⌋.
In addition to a,b, record the quotient c of 200 U^2 i + w(i) - w(0)
by 10^9 U^5 s. Equal records force equal half-gaps at both positions
by the spacing of squares. The two identities for the centers now give
(i-j)(a-b)=0. Since the centers are multiples of 12, a and b differ.
On a block of length 2400000 U^4 we have cs ≤ U, which allows all triples
to be encoded in fewer than 100000 U^4 slots. Sampling once per 12 terms
gives a contradiction. See pair_count, packing, no_close_window and wide_split.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The ratio of the iterate to N^(5/2) has lower limit zero. -/
def H1 : Prop := ∀ n : ℕ, n%3=2 ∨ n%4=3 →
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  ∀ T : ℕ, ∃ N ≥ T, T*(x N)^2 < N^5

/-- At most O(√N) indices below N have a gap larger than 10^(-12/5)
times x^(3/10) between the least prime factor and its complementary divisor.
Natural subtraction makes the gap zero for a prime. -/
def H2 : Prop := ∀ n : ℕ, n%3=2 ∨ n%4=3 →
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  ∃ C : ℕ, ∀ N : ℕ, ((range N).filter fun i =>
    (x i)^3 < 10^24*((x i)/(x i).minFac-(x i).minFac)^10).card^2 ≤ C*N

lemma small_code {U a c : ℕ} (hu : 0<U) (hp : 0<a) (ha : a≤100*U^2)
    (hc : c*a.sqrt≤U) :
    a.sqrt<11*U ∧ a-a.sqrt^2+(2*a.sqrt+1)*c<26*U := by
  have lo := Nat.sqrt_le' a
  have hi := Nat.lt_succ_sqrt' a
  have m : a.sqrt≤10*U := by
    by_contra! bad
    nlinarith only [lo,ha,Nat.pow_le_pow_left (show 10*U+1≤a.sqrt from bad) 2,Nat.zero_le U]
  have cp : 1≤a.sqrt := Nat.le_sqrt'.mpr (by simpa)
  have cb : c≤U := (by simpa using Nat.mul_le_mul_left c cp : c≤c*a.sqrt).trans hc
  have r : a-a.sqrt^2<2*a.sqrt+1 := by
    rw [Nat.succ_eq_add_one] at hi
    nlinarith only [Nat.sub_add_cancel lo,hi]
  constructor
  · omega
  · nlinarith only [cb,hc,r,m,hu]

lemma small_decode {a a' c c' : ℕ} (sq : a.sqrt=a'.sqrt)
    (v : a-a.sqrt^2+(2*a.sqrt+1)*c=a'-a'.sqrt^2+(2*a'.sqrt+1)*c') :
    a=a' ∧ c=c' := by
  have b (x : ℕ) : x-x.sqrt^2<2*x.sqrt+1 := by
    have hi := Nat.lt_succ_sqrt' x
    rw [Nat.succ_eq_add_one] at hi
    nlinarith only [Nat.sub_add_cancel (Nat.sqrt_le' x),hi]
  have l := Nat.sqrt_le' a
  have l' := Nat.sqrt_le' a'
  have r := b a
  have r' := b a'
  rw [←sq] at l' r' v
  have eq : c=c' := by
    rcases lt_trichotomy c c' with h|h|h
    · have t := Nat.mul_le_mul_left (2*a.sqrt+1) (show c+1≤c' from h)
      rw [mul_add,mul_one] at t
      omega
    · exact h
    · have t := Nat.mul_le_mul_left (2*a.sqrt+1) (show c'+1≤c from h)
      rw [mul_add,mul_one] at t
      omega
  rw [eq] at v
  exact ⟨by omega,eq⟩

lemma table_capacity {G : Finset ℕ} {U : ℕ} (hu : 0<U)
    (a b c : ℕ → ℕ)
    (bounds : ∀ i ∈ G, 0<a i ∧ a i≤100*U^2 ∧ 0<b i ∧ b i≤100*U^2 ∧
      c i*(min (a i) (b i)).sqrt≤U)
    (uniq : ∀ i ∈ G, ∀ j ∈ G, a i=a j → b i=b j → c i=c j → i=j) :
    G.card ≤ 100000*U^4 := by
  let m := fun i => min (a i) (b i)
  let k := fun i => max (a i) (b i)
  let o := fun i => if a i≤b i then (0:ℕ) else 1
  let f := fun i => (o i,k i,(m i).sqrt,m i-(m i).sqrt^2+(2*(m i).sqrt+1)*c i)
  have inj : Set.InjOn f (↑G) := by
    intro i hi j hj eq
    simp only [f,Prod.mk.injEq] at eq
    obtain ⟨om,km,sq,v⟩ := eq
    obtain ⟨mm,cc⟩ := small_decode sq v
    apply uniq _ hi _ hj _ _ cc <;> dsimp [o,m,k] at om mm km <;> split_ifs at om <;> omega
  have sub : G.image f ⊆ range 2 ×ˢ (range (101*U^2) ×ˢ (range (11*U) ×ˢ range (26*U))) := by
    rintro _ hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨ap,ab,bp,bb,ct⟩ := bounds i hi
    have s := small_code hu (show 0 < m i by dsimp [m]; omega)
      (show m i≤100*U^2 by dsimp [m]; omega) ct
    simp only [f,mem_product,mem_range]
    refine ⟨?_,?_,s⟩
    · dsimp [o]; split <;> omega
    · dsimp [k]; have : 0<U^2 := by positivity
      omega
  have z := card_le_card sub
  rw [card_image_of_injOn inj] at z
  simp only [card_product,card_range] at z
  nlinarith only [z,Nat.zero_le (U^4)]

lemma height_from_offset {i k e h w T s : ℕ}
    (big : T^2≤k) (up : w≤3*k)
    (sq : h^2+w=2*(k+i)*e+e^2)
    (lo : 3≤e) (sb : s^2≤e) :
    T*s≤h := by
  have kp := Nat.mul_le_mul_left k lo
  have z := Nat.mul_le_mul big sb
  have t : (T*s)^2 ≤ h^2 := by
    nlinarith only [z,kp,up,sq,Nat.zero_le (i*e),Nat.zero_le (e^2)]
  simpa using Nat.sqrt_le_sqrt t

lemma same_gap {h v i j k e w y D H : ℕ}
    (lo : D≤h) (p : i≤j) (a : w≤y) (eb : 2*e≤H)
    (x : h^2+w=2*(k+i)*e+e^2) (u : v^2+y=2*(k+j)*e+e^2)
    (near : H*j+y<H*i+w+D) :
    h=v := by
  have dt : 2*e*j+H*i≤2*e*i+H*j := by
    have t := Nat.mul_le_mul_right (j-i) eb
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at t
    have t₁ := Nat.mul_le_mul_left (2*e) p
    have t₂ := Nat.mul_le_mul_left H p
    omega
  have low := Nat.mul_le_mul_left (2*e) p
  have z := Nat.mul_le_mul_left H p
  rcases lt_trichotomy h v with less|eq|gt
  · have q := Nat.pow_le_pow_left (show h+1≤v from less) 2
    nlinarith only [dt,a,x,u,q,near,lo,Nat.zero_le h]
  · exact eq
  · have q := Nat.mul_le_mul_right h (show v+1≤h from gt)
    have q' := Nat.mul_le_mul_left v gt.le
    nlinarith only [q,q',x,u,low,z,near,lo]

lemma clock_close {i j B D H w y : ℕ} (pp : 0<D) (b : B≤H*i+w)
    (c : (H*i+w-B)/D=(H*j+y-B)/D) :
    H*j+y < H*i+w+D := by
  have v := Nat.div_mul_le_self (H*i+w-B) D
  have l := Nat.mod_lt (H*j+y-B) pp
  have m := Nat.mod_add_div (H*j+y-B) D
  rw [c,mul_comm] at v
  omega

lemma pair_order {i j k H T s : ℕ} {e w h : ℕ → ℕ}
    (p : i≤j)
    (we : w i≤w j)
    (big : T^2≤k) (w₀ : w i≤3*k) (w₁ : w (i+1)≤3*k)
    (near : H*j+w j<H*i+w i+T*s)
    (a : e i=e j) (b : e (i+1)=e (j+1))
    (lo : 3≤e i) (lo' : 3≤e (i+1)) (c : 2*e i≤H) (c' : 2*e (i+1)≤H)
    (t : s^2≤e i) (t' : s^2≤e (i+1)) (ne : e i≠e (i+1))
    (x : (h i)^2+w i=2*(k+i)*e i+(e i)^2)
    (x' : (h (i+1))^2+w (i+1)=2*(k+(i+1))*e (i+1)+(e (i+1))^2)
    (y : (h j)^2+w j=2*(k+j)*e j+(e j)^2)
    (y' : (h (j+1))^2+w (j+1)=2*(k+(j+1))*e (j+1)+(e (j+1))^2)
    (r : w (i+1)+1=w i+2*e i) (q : w (j+1)+1=w j+2*e j) :
    i=j := by
  rw [←a] at y q
  rw [←b] at y'
  have near' : H*(j+1)+w (j+1)<H*(i+1)+w (i+1)+T*s := by
    rw [mul_add,mul_add]; omega
  have f := same_gap (height_from_offset big w₀ x lo t) p we c x y near
  have g := same_gap (height_from_offset big w₁ x' lo' t') (Nat.succ_le_succ p)
    (by omega) c' x' y' near'
  rw [←f] at y
  rw [←g] at y'
  by_contra bad
  apply mul_ne_zero (sub_ne_zero.mpr (show (i:ℤ)≠↑j by exact_mod_cast bad))
    (sub_ne_zero.mpr (show (e i:ℤ)≠↑(e (i+1)) by exact_mod_cast ne))
  zify at x x' y y' r q
  linarith only [x,x',y,y',r,q]

set_option maxHeartbeats 800000 in
lemma pair_count {e h w f : ℕ → ℕ} {k U N : ℕ} {G : Finset ℕ}
    (hu : 0<U) (sn : N=2400000*U^4) (big : 10^18*U^10≤k)
    (start : w 0≤2*k) (mono : Monotone w) (budget : w N≤w 0+U^2*N)
    (sq : ∀ i<N, (h i)^2+w i=2*(k+i)*e i+(e i)^2)
    (rec : ∀ i<N, w (i+1)+1=w i+2*e i)
    (inj : Function.Injective f)
    (ok : ∀ j ∈ G, f j+1<N ∧ 3≤e (f j) ∧ 3≤e (f j+1) ∧
      e (f j)≤100*U^2 ∧ e (f j+1)≤100*U^2 ∧ e (f j)≠e (f j+1)) :
    G.card ≤100000*U^4 := by
  let H := 200*U^2
  let T := 10^9*U^5
  let s := fun i => (min (e i) (e (i+1))).sqrt
  let c := fun i => (H*i+w i-w 0)/(T*s i)
  have tp : 0<T := by dsimp [T]; positivity
  have tk : T^2≤k := by dsimp [T]; nlinarith only [big]
  have top : w N≤3*k := by
    rw [sn] at budget ⊢
    nlinarith only [budget,start,big,Nat.pow_le_pow_right hu (by decide : 6≤10),
      Nat.zero_le (U^6)]
  have size (i : ℕ) (hi : i<N) : c i*s i≤U := by
    have bd : H*i+w i≤w 0+T*U := by
      have time := Nat.mul_le_mul_left H hi.le
      have val : H*N + U^2*N ≤ T*U := by
        rw [sn]; dsimp [H,T]
        nlinarith only [Nat.zero_le (U^6)]
      have := mono hi.le
      omega
    apply le_of_mul_le_mul_left _ tp
    rw [show T*(c i*s i)=c i*(T*s i) by ring]
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  have one (i : ℕ) (it : i+1<N) (al : 3≤e i) (bl : 3≤e (i+1))
      (au : e i≤100*U^2) (bu : e (i+1)≤100*U^2) (ne : e i≠e (i+1))
      (j : ℕ) (jt : j+1<N) (ij : i≤j)
      (a : e i=e j) (b : e (i+1)=e (j+1)) (eq : c i=c j) : i=j := by
    have st : s i=s j := by dsimp [s]; rw [a,b]
    have sp : 1 ≤ s i := Nat.le_sqrt'.mpr (by simp; omega)
    have sr : (s i)^2 ≤ min (e i) (e (i+1)) := Nat.sqrt_le' _
    rw [le_min_iff] at sr
    dsimp [c] at eq
    rw [←st] at eq
    have near := clock_close (by positivity : 0<T*s i)
      (show w 0≤H*i+w i from (mono (Nat.zero_le i)).trans (by omega)) eq
    have ii : i<N := by omega
    have jj : j<N := by omega
    exact pair_order ij (mono ij) tk ((mono ii.le).trans top) ((mono it.le).trans top)
      near a b al bl (by dsimp [H]; omega) (by dsimp [H]; omega) sr.1 sr.2 ne
      (sq i ii) (sq _ it) (sq j jj) (sq _ jt) (rec i ii) (rec j jj)
  apply table_capacity hu (fun j => e (f j)) (fun j => e (f j+1)) (fun j => c (f j))
  · intro j hj
    obtain ⟨v,a,b,t,u,_⟩ := ok j hj
    exact ⟨by omega,t,by omega,u,size _ (by omega)⟩
  · intro i hi j hj eq eq' eqc
    obtain ⟨v,a,b,t,u,r⟩ := ok i hi
    obtain ⟨v',a',b',t',u',r'⟩ := ok j hj
    apply inj
    rcases le_total (f i) (f j) with ij|ji
    · exact one _ v a b t u r _ v' ij eq eq' eqc
    · exact (one _ v' a' b' t' u' r' _ v ji eq.symm eq'.symm eqc.symm).symm

set_option maxHeartbeats 600000 in
lemma packing {e h w : ℕ → ℕ} {k U N : ℕ} (hu : 0<U) (sn : N=2400000*U^4)
    (big : 10^18*U^10≤k)
    (start : w 0≤2*k) (mono : Monotone w) (budget : w N≤w 0+U^2*N)
    (sq : ∀ i<N, (h i)^2+w i=2*(k+i)*e i+(e i)^2)
    (rec : ∀ i<N, w (i+1)+1=w i+2*e i)
    (res : ∀ i<N, 12 ∣ k+i+e i) : False := by
  classical
  let H := 100*U^2
  let M := 200000*U^4
  have SN : N=12*M := by rw [sn]; dsimp [M]; ring
  let s := (18-k%12)%12
  have sl : s<12 := Nat.mod_lt _ (by decide)
  have base : (k+s)%12=6 := by dsimp [s]; omega
  -- The last sampled successor may be in the next block when s=11;
  -- use the offset 6 or 0 so there is always room for the second term.
  let s' := if s=11 then 0 else s
  let pick := fun j : ℕ => s'+12*j
  have off : s'≤10 := by dsimp [s']; split <;> omega
  have mods (j) : (k+pick j)%12=6 ∨ (k+pick j)%12=7 := by
    dsimp [pick,s']; split <;> omega
  have valid {j} (hj : j<M) : pick j+1<N := by dsimp [pick]; omega
  have flags {j} (hj : j<M) : 3≤e (pick j) ∧ 3≤e (pick j+1) ∧ e (pick j)≠e (pick j+1) := by
    have v := valid hj
    have u := res (pick j) (by omega)
    have t := res (pick j+1) v
    have mo := mods j
    omega
  let good := (range M).filter fun j => e (pick j)≤H ∧ e (pick j+1)≤H
  have gmem {j} (hj : j ∈ good) : j<M ∧ e (pick j)≤H ∧ e (pick j+1)≤H := by
    simpa [good] using hj
  have count : good.card ≤100000*U^4 := by
    apply pair_count (f:=pick) hu sn big start mono budget sq rec
    · intro i j eq
      dsimp [pick] at eq
      omega
    · intro j hj
      obtain ⟨jm,a,b⟩ := gmem hj
      obtain ⟨x,y,z⟩ := flags jm
      exact ⟨valid jm,x,y,a,b,z⟩
  have spent (j) (hj : j≤M) :
      (j-((range j).filter (· ∈ good)).card)*H+w 0 ≤ w (12*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have jm : j<M := by omega
      have v := valid jm
      have ix : 12*j ≤ pick j := by dsimp [pick]; omega
      have en : pick j+2 ≤ 12*(j+1) := by dsimp [pick]; omega
      have a := rec (pick j) (by omega)
      have b := rec (pick j+1) v
      have old := ih jm.le
      have bound := card_le_card (filter_subset (· ∈ good) (range j))
      rw [card_range] at bound
      by_cases ok : j ∈ good
      · rw [range_add_one,filter_insert,if_pos ok,card_insert_of_notMem (by simp)]
        have he : j+1-(((range j).filter (· ∈ good)).card+1)=j-((range j).filter (· ∈ good)).card := by omega
        rw [he]; exact old.trans (mono (by omega))
      · rw [range_add_one,filter_insert,if_neg ok]
        have bad : H < e (pick j) ∨ H < e (pick j+1) := by
          by_contra! both; exact ok (by simp [good,jm,both])
        have jump : H+w (12*j) ≤ w (12*(j+1)) := by
          have l := mono ix
          have u := mono en
          change w (pick j+2)+1=w (pick j+1)+2*e (pick j+1) at b
          omega
        have calc' : (j+1-((range j).filter (· ∈ good)).card)=(j-((range j).filter (· ∈ good)).card)+1 := by omega
        rw [calc',Nat.add_mul,one_mul]
        omega
  have paid := spent M le_rfl
  have eq : ((range M).filter (· ∈ good))=good := by
    ext i; simp [good]
  rw [eq,←SN] at paid
  have unc : 100000*U^4≤M-good.card := by dsimp [M]; omega
  have charge := Nat.mul_le_mul_right H unc
  rw [sn] at budget paid
  dsimp [H] at charge paid
  nlinarith only [charge,paid,budget,show 0<U^6 by positivity]

lemma prime_sigma {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [sum_range_succ,Nat.add_comm] using sigma_one_apply_prime_pow (i:=1) hp
lemma prime_unit {p : ℕ} (hp : p.Prime) (gt : 3 < p) : (p:ZMod 24)^2=1 := by
  have h2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have h3 : p.Coprime 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  have h : p.Coprime 24 := (h2.pow_right 3).mul_right h3
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p 24).mpr h
  rw [←hu]
  exact (by decide : ∀ v : (ZMod 24)ˣ, (v:ZMod 24)^2=1) u

lemma pair_step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    ((σ 1 (p*q) - 1 : ℕ) : ZMod 24) = ((p:ZMod 24)+1)*(q+1)-1 := by
  rw [Nat.cast_sub (sigma_pos 1 _ (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)),
    isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_primes hp hq).mpr hne),
    prime_sigma hp, prime_sigma hq]
  push_cast
  rfl

lemma table₁ : ∀ a b : ZMod 24, a^2=1 → b^2=1 →
    let c := (a+1)*(b+1)-1
    c^2=1 → c=11 ∨ c=23 := by decide
lemma table₂ : ∀ a b : ZMod 24, a^2=1 → b^2=1 → a*b=11 ∨ a*b=23 →
    a≠b ∧ (a+1)*(b+1)-1=23 := by decide
lemma square_table : ∀ a : ZMod 24, a^2=1 → (a+a^2)^2 ≠ 1 := by decide

/-- Two consecutive semiprimes with no factor 2 or 3 force the second iterate
to be 23 modulo 24. This includes repeated prime factors in the inputs. -/
theorem two_semiprimes {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (gp : 3 < p) (gq : 3<q) (gr : 3<r) (gs : 3 < s) (edge : (σ 1 (p*q) - 1)=r*s) :
    (σ 1 (r*s) - 1) % 24 = 23 := by
  have hu := prime_unit hp gp
  have hv := prime_unit hq gq
  have hw := prime_unit hr gr
  have hz := prime_unit hs gs
  have hunit : ((r:ZMod 24)*s)^2 = 1 := by rw [mul_pow,hw,hz,mul_one]
  have hne : p≠q := by
    rintro rfl
    have hh : (σ 1 (p*p) - 1)=p+p^2 := by
      rw [←sq, sigma_one_apply_prime_pow hp]
      simp [sum_range_succ, Nat.add_comm]; omega
    rw [hh] at edge
    have eq := congrArg (fun n : ℕ => (n : ZMod 24)) edge
    push_cast at eq
    exact square_table _ hu (eq ▸ hunit)
  have he := pair_step hp hq hne
  rw [edge,Nat.cast_mul] at he
  have ha := table₁ _ _ hu hv (he ▸ hunit)
  rw [←he] at ha
  obtain ⟨hne2, out⟩ := table₂ _ _ hw hz ha
  have h := (pair_step hr hs (fun h => hne2 (congrArg (fun z : ℕ => (z : ZMod 24)) h))).trans out
  exact (ZMod.natCast_eq_natCast_iff _ 23 24).mp h

lemma close_factors {x : ℕ} (big : 100≤x) (np : ¬x.Prime)
    (small : 10^24*(x/x.minFac-x.minFac)^10 ≤ x^3) :
    x.minFac.Prime ∧ (x/x.minFac).Prime ∧ 3<x.minFac ∧ 3<x/x.minFac ∧
    x.minFac≤x/x.minFac ∧ x=x.minFac*(x/x.minFac) := by
  let p := x.minFac
  let q := x/p
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have e : x=p*q := (Nat.mul_div_cancel' (Nat.minFac_dvd x)).symm
  have le : p≤q := Nat.minFac_le_div (by omega) np
  have pq : 1<q := pp.one_lt.trans_le le
  have bal : q<2*p := by
    by_contra! far
    have sqm : x≤q^2 := e.le.trans (by rw [sq]; exact Nat.mul_le_mul_right q le)
    have h : q≤2*(q-p) := by omega
    have z := Nat.pow_le_pow_left h 10
    rw [mul_pow] at z
    change 10^24*(q-p)^10 ≤ x^3 at small
    have y : x^3≤q^10 := (Nat.pow_le_pow_left sqm 3).trans (by
      rw [←pow_mul]; exact Nat.pow_le_pow_right (by omega) (by decide))
    nlinarith only [y,z,small,show 0<x^3 by positivity]
  have gp : 3 < p := by
    by_contra! h
    have k := Nat.mul_le_mul h (show q≤6 by omega)
    omega
  refine ⟨pp,?_,gp,gp.trans_le le,le,e⟩
  by_contra bad
  have d : q.minFac∣x := (Nat.minFac_dvd q).trans (e ▸ dvd_mul_left _ _)
  have l : p≤q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime pq.ne').two_le d
  have r := (Nat.pow_le_pow_left l 2).trans (Nat.minFac_sq_le_self pq.le bad)
  nlinarith only [gp,r,bal]

lemma center_data {x : ℕ} (big : 100≤x) (np : ¬x.Prime) (res : x%24=23)
    (small : 10^24*(x/x.minFac-x.minFac)^10 ≤ x^3) :
    ∃ t h : ℕ, 0<h ∧ x+h^2=t^2 ∧ σ 1 x-1=x+2*t ∧ 12∣t ∧
      2*h=x/x.minFac-x.minFac := by
  let p := x.minFac
  let q := x/p
  obtain ⟨pp,pq,ap,aq,pqle,e⟩ := close_factors big np small
  change x=p*q at e
  change p≤q at pqle
  have ne : p≠q := by
    intro eq
    apply OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.nonsquare (n:=x) (Or.inr (by omega)) p
    rw [←eq] at e
    exact e.symm
  have val : σ 1 x-1=x+(p+q) := by
    have a : σ 1 (p*q)=σ 1 p*σ 1 q := isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_primes pp pq).mpr ne)
    rw [e,a,prime_sigma pp,prime_sigma pq]
    show (p+1)*(q+1)-1=p*q+(p+q)
    rw [show (p+1)*(q+1)=p*q+(p+q)+1 by ring,Nat.add_sub_cancel]
  have hd : 24∣σ 1 x := by
    apply OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.paired_sigma (by omega)
    · rw [←ZMod.natCast_mod x 24,res]; rfl
    · decide
  obtain ⟨a,ha⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := pq.odd_of_ne_two (by omega)
  change p=2*a+1 at ha
  change q=2*b+1 at hb
  have ab : a≤b := by omega
  refine ⟨a+b+1,b-a,by omega,?_,by omega,by omega,?_⟩
  · rw [e,ha,hb]
    nlinarith only [Nat.sub_add_cancel ab,congrArg (fun r : ℕ => r^2) (Nat.sub_add_cancel ab),
      congrArg (fun r : ℕ => r*a) (Nat.sub_add_cancel ab)]
  · change 2*(b-a)=q-p
    omega

lemma gap_scaled {U z x g : ℕ} (zl : 3≤z) (zu : z≤10^22*U^10)
    (up : x≤z^2+3*z) (close : 10^24*g^10≤x^3) :
    g^2≤U^2*z := by
  have bound : x≤2*z^2 := by nlinarith
  have v := Nat.pow_le_pow_left bound 3
  have q := Nat.mul_le_mul_right (z^5) zu
  by_contra! bad
  have r := Nat.pow_lt_pow_left bad (by decide : 5≠0)
  nlinarith only [close,v,q,r,Nat.zero_le (U^10*z^5)]

lemma single {x z U w : ℕ} (hu : 2≤U) (zl : 10≤z) (zu : z≤10^22*U^10)
    (orig : z^2+w=x) (up : w≤3*z)
    (np : ¬x.Prime) (res : x%24=23)
    (small : 10^24*(x/x.minFac-x.minFac)^10 ≤ x^3) :
    ∃ e h : ℕ, 1≤e ∧ 2*e≤U^2 ∧ h^2+w=2*z*e+e^2 ∧ σ 1 x-1=x+2*(z+e) ∧
      12∣z+e := by
  have big : 100≤x := (Nat.pow_le_pow_left zl 2).trans (by omega)
  obtain ⟨t,h,hp,v,s,l,r⟩ := center_data big np res small
  have a : z<t := by
    by_contra! g
    have b := Nat.pow_le_pow_left g 2
    have := show 0<h^2 by positivity
    omega
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le a.le
  refine ⟨e,h,by omega,?_,by nlinarith only [v,orig],s,l⟩
  have g := gap_scaled (show 3≤z by omega) zu (show x≤z^2+3*z by omega) small
  rw [←r] at g
  have l₀ : 4≤U^2 := Nat.pow_le_pow_left hu 2
  apply le_of_mul_le_mul_left _ (show 0<z by omega)
  nlinarith only [g,orig,v,up,Nat.mul_le_mul_left z l₀,Nat.zero_le (e^2)]

set_option maxHeartbeats 800000 in
lemma no_close_window {x : ℕ → ℕ} {U N : ℕ}
    (hu : 2≤U) (sn : N=2400000*U^4)
    (low : 10^18*U^10≤(x 0).sqrt) (high : (x 0).sqrt≤10^18*2^10*U^10)
    (st : ∀ i, x (i+1)=σ 1 (x i)-1) (np : ∀ i, ¬(x i).Prime)
    (res : ∀ i<N, x i%24=23)
    (close : ∀ i<N, 10^24*(x i/(x i).minFac-(x i).minFac)^10 ≤ (x i)^3) :
    False := by
  let k := (x 0).sqrt
  change 10^18*U^10≤k at low
  change k≤10^18*2^10*U^10 at high
  have up : 0<U := by omega
  have p : 0<U^10 := by positivity
  have rate := Nat.pow_le_pow_right up (show 4≤10 by decide)
  have base : k^2≤x 0 := Nat.sqrt_le' _
  have orig : x 0-k^2≤2*k := by
    have d : x 0<(k+1)^2 := Nat.lt_succ_sqrt' _
    nlinarith only [base,d,Nat.sub_add_cancel base]
  have time : U^2*N≤k := by
    rw [sn]
    nlinarith only [low,p,Nat.pow_le_pow_right up (show 6≤10 by decide)]
  let w := fun i => x (min i N)-(k+min i N)^2
  have wi (i : ℕ) (v : i≤N) : w i=x i-(k+i)^2 := by dsimp [w]; rw [min_eq_left v]
  have b0 : w 0=x 0-k^2 := by rw [wi _ (Nat.zero_le _),add_zero]
  have row (i : ℕ) (v : i<N) (a : (k+i)^2+w i=x i) (b : w i≤w 0+U^2*i) :
      ∃ e h : ℕ, 1≤e ∧ 2*e≤U^2 ∧ h^2+w i=2*(k+i)*e+e^2 ∧
        x (i+1)=x i+2*(k+i+e) ∧ 12∣k+i+e := by
    have lim : k+i≤10^22*U^10 := by omega
    have cost := Nat.mul_le_mul_left (U^2) v.le
    rw [st]
    exact single hu (by omega) lim a (by omega) (np i) (res i v) (close i v)
  have shell (i : ℕ) (v : i≤N) : (k+i)^2+w i=x i ∧ w i≤w 0+U^2*i := by
    induction i with
    | zero => rw [add_zero,b0,mul_zero,add_zero]; exact ⟨Nat.add_sub_of_le base,le_rfl⟩
    | succ i ih =>
      have iv : i<N := v
      obtain ⟨a,b⟩ := ih iv.le
      obtain ⟨e,h,ep,eb,_,edge,_⟩ := row i iv a b
      have l : (k+(i+1))^2≤x (i+1) := by nlinarith only [edge,a,ep,Nat.zero_le (w i)]
      rw [wi _ v]
      have eq := Nat.add_sub_of_le l
      exact ⟨eq,by nlinarith only [edge,a,eb,eq,b]⟩
  have each : ∀ i<N, ∃ e h : ℕ, h^2+w i=2*(k+i)*e+e^2 ∧
      w (i+1)+1=w i+2*e ∧ 12∣k+i+e ∧ w i≤w (i+1) := by
    intro i iv
    obtain ⟨a,b⟩ := shell i iv.le
    obtain ⟨e,h,ep,_,q,g,r⟩ := row i iv a b
    have a' := (shell _ iv).1
    exact ⟨e,h,q,by nlinarith only [g,a,a'],r,by nlinarith only [g,a,a',ep]⟩
  choose! e h facts using each
  have mono : Monotone w := by
    apply monotone_nat_of_le_succ
    intro i
    by_cases v : i<N
    · exact (facts i v).2.2.2
    · dsimp [w]
      rw [min_eq_right (by omega : N ≤ i),min_eq_right (by omega : N ≤ i+1)]
  exact packing up sn low (b0.le.trans orig) mono (shell N le_rfl).2
    (fun i v => (facts i v).1) (h:=h) (e:=e)
    (fun i v => (facts i v).2.1) (fun i v => (facts i v).2.2.1)

lemma local_scale {k : ℕ} (large : 10^18*2^10≤k) :
    ∃ U : ℕ, 2≤U ∧ 10^18*U^10≤k ∧ k≤10^18*2^10*U^10 := by
  let U := Nat.nthRoot 10 (k/10^18)
  have hf (t : ℕ) : t≤U ↔ 10^18*t^10≤k := by
    dsimp [U]
    rw [Nat.le_nthRoot_iff (by decide : 10≠0),Nat.le_div_iff_mul_le (by decide),mul_comm]
  have pos : 2≤U := (hf 2).mpr large
  have up : k < 10^18*(U+1)^10 := lt_of_not_ge (fun h => Nat.not_succ_le_self _ ((hf _).mpr h))
  refine ⟨U,pos,(hf _).mp le_rfl,up.le.trans ?_⟩
  rw [mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

lemma wide_split {x : ℕ → ℕ} (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (big : ∀ i, 100≤x i)
    (large : 10^18*2^10 ≤ (x 2).sqrt) :
    ∃ i < 2400002*Nat.nthRoot 5 (x 2), (x i)^3 < 10^24*((x i)/(x i).minFac-(x i).minFac)^10 := by
  obtain ⟨U,hu,lo,up⟩ := local_scale large
  let N := 2400000*U^4
  have tor : U^4≤Nat.nthRoot 5 (x 2) := by
    apply (Nat.le_nthRoot_iff (by decide : 5≠0)).mpr
    rw [show (U^4)^5=(U^10)^2 by ring]
    exact (Nat.pow_le_pow_left (show U^10≤(x 2).sqrt by omega) 2).trans (Nat.sqrt_le' _)
  have offset : N+2 ≤ 2400002*Nat.nthRoot 5 (x 2) := by
    have b : 0<U^4 := by positivity
    dsimp [N]
    omega
  by_contra! close
  let p := fun j => (x j).minFac
  let q := fun j => x j / p j
  have pairs (j) (hj : j<N+2) : (p j).Prime ∧ (q j).Prime ∧
      3 < p j ∧ 3<q j ∧ p j≤q j ∧ x j=p j*q j :=
    close_factors (big j) (np j) (close j (hj.trans_le offset))
  have res (j) (hj : j<N) : x (j+2)%24=23 := by
    obtain ⟨a,b,c,d,_,e⟩ := pairs j (by omega)
    obtain ⟨f,g,h,l,_,m⟩ := pairs (j+1) (by omega)
    have step : σ 1 (p j*q j)-1=p (j+1)*q (j+1) := by rw [←e,←st,m]
    rw [st (j+1),m]
    exact two_semiprimes a b f g c d h l step
  apply no_close_window (x:=fun i => x (i+2)) (N:=N) hu rfl lo up _ (fun i => np _) res
  · intro i hi
    exact close _ (by omega)
  · intro i
    exact st (i+2)

lemma count_windows {P : ℕ → Prop} [DecidablePred P] {K W N : ℕ}
    (wk : 0<W) (k : 2*K≤N)
    (hit : ∀ b, K≤b → b+W≤N → ∃ i<W, P (b+i)) :
    N ≤ 2*(((range N).filter P).card+1)*W := by
  let L := (N-K)/W
  have put := Nat.div_mul_le_self (N-K) W
  change L*W≤N-K at put
  have start (j) (hj : j<L) : K+j*W+W≤N := by
    have t := Nat.mul_le_mul_right W (show j+1≤L from hj)
    rw [add_mul,one_mul] at t
    omega
  have choose (j) (hj : j<L) : ∃ i<W, P (K+j*W+i) :=
    hit _ (by omega) (start j hj)
  choose! a ha using choose
  let f := fun j => K+j*W+a j
  have inc : StrictMonoOn f (↑(range L)) := by
    intro i hi j _ hij
    have q := (ha i (mem_range.mp hi)).1
    have t := Nat.mul_le_mul_right W (show i+1≤j from hij)
    rw [add_mul,one_mul] at t
    dsimp [f]
    omega
  have sub : (range L).image f ⊆ (range N).filter P := by
    rintro _ hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have u := mem_range.mp hj
    obtain ⟨v,y⟩ := ha j u
    have t := start j u
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [f]; omega),y⟩
  have c := card_le_card sub
  rw [card_image_of_injOn inc.injOn,card_range] at c
  have b := Nat.mul_le_mul_right W c
  have ee := Nat.div_add_mod (N-K) W
  rw [mul_comm] at ee
  have md := Nat.mod_lt (N-K) wk
  change L*W+(N-K)%W=N-K at ee
  rw [mul_assoc,add_mul,one_mul]
  omega

theorem frequency {x : ℕ → ℕ} (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x) {N : ℕ} (en : 2*10^44 ≤ N) :
    N ≤ 2*(((range N).filter fun i => (x i)^3 < 10^24*((x i)/(x i).minFac-(x i).minFac)^10).card+1)*
      (2400002*Nat.nthRoot 5 (x N)) := by
  let R := Nat.nthRoot 5 (x N)
  have non : 1≤R := (Nat.le_nthRoot_iff (by decide : 5≠0)).mpr
    (by have h : N≤x N := mono.id_le N; norm_num; omega)
  have wp : 2≤2400002*R := by omega
  apply count_windows (by change 0<2400002*R; omega) en
  intro b lower endb
  change b+2400002*R≤N at endb
  have big : ∀ i, 100≤x (b+i) := fun i => le_trans (by omega : 100≤b+i) (mono.id_le _)
  have large : 10^18*2^10≤(x (b+2)).sqrt :=
    Nat.le_sqrt'.mpr (le_trans (by omega : (10^18*2^10)^2≤b+2) (mono.id_le _))
  obtain ⟨i,v,y⟩ := wide_split (x:=fun i => x (b+i)) (fun j => st (b+j))
    (fun j => np _) big large
  have rt : Nat.nthRoot 5 (x (b+2))≤R := (Nat.le_nthRoot_iff (by decide : 5≠0)).mpr
    (((Nat.le_nthRoot_iff (by decide : 5≠0)).mp le_rfl).trans (mono.monotone (by omega)))
  exact ⟨i,v.trans_le (Nat.mul_le_mul_left _ rt),y⟩

lemma root_to_height {B N V C : ℕ} (np : 0<N) (bd : B^2≤C*N)
    (near : N≤2*(B+1)*(2400002*Nat.nthRoot 5 V)) :
    N^5 ≤ (8*(C+1)*2400002^2)^5*V^2 := by
  let R := Nat.nthRoot 5 V
  have plus : (B+1)^2 ≤ 2*(C+1)*N := by
    nlinarith only [bd,np,sq_nonneg ((B:ℤ)-1)]
  have lin : N ≤ 8*(C+1)*2400002^2*R^2 := by
    apply le_of_mul_le_mul_right _ np
    have t := Nat.pow_le_pow_left near 2
    change N^2 ≤ (2*(B+1)*(2400002*R))^2 at t
    nlinarith only [t,Nat.mul_le_mul_right (R^2) plus]
  have l : R^5≤V := (Nat.le_nthRoot_iff (by decide : 5≠0)).mp le_rfl
  apply (Nat.pow_le_pow_left lin 5).trans
  rw [mul_pow,show (R^2)^5=(R^5)^2 by ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 2)

lemma orbit_growth {x : ℕ → ℕ} (st : ∀ i, x (i+1)=σ 1 (x i)-1)
    (np : ∀ i, ¬(x i).Prime) (mono : StrictMono x)
    {C : ℕ} (bd : ∀ N : ℕ, ((range N).filter fun i =>
      (x i)^3 < 10^24*((x i)/(x i).minFac-(x i).minFac)^10).card^2≤C*N)
    {N : ℕ} (en : 2*10^44≤N) :
    N^5≤(8*(C+1)*2400002^2)^5*(x N)^2 :=
  root_to_height (by omega) (bd N) (frequency st np mono en)

theorem prime_below {n i : ℕ} (hp : ((fun m : ℕ => σ 1 m - 1)^[i] n).Prime) :
    ∃ j : ℕ, (fun m : ℕ => σ 1 m - 1)^[j] n < j^2 := by
  let f := fun m : ℕ => σ 1 m - 1
  let p := f^[i] n
  have fp : f p = p := by
    change σ 1 p-1=p
    rw [prime_sigma (show p.Prime from hp),Nat.add_sub_cancel]
  refine ⟨p+1+i,?_⟩
  change f^[p+1+i] n < (p+1+i)^2
  rw [Function.iterate_add_apply,Function.iterate_fixed fp]
  exact lt_of_lt_of_le (by omega : p < p+1+i) (Nat.le_self_pow (by decide) _)

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.H1 := by
  intro h1 h2 n hn
  let x := fun i : ℕ => (fun m : ℕ => σ 1 m - 1)^[i] n
  by_cases hit : ∃ i, (x i).Prime
  · obtain ⟨i,hi⟩ := hit
    exact prime_below (n:=n) (i:=i) hi
  push Not at hit
  have st (i) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have res (i) : x i%3=2 ∨ x i%4=3 := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      rw [st]
      have d := OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.sigma_trap ih
      have p := ArithmeticFunction.sigma_pos 1 _ (show x i≠0 by omega)
      omega
  have mon : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [st]
    by_contra! le
    have h := Nat.sqrt_le_sqrt le
    have g := OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2.sqrt_growth (res i) (hit i)
    omega
  obtain ⟨C,bd⟩ := h2 n hn
  obtain ⟨N,hn',low⟩ := h1 n hn (2*10^44+(8*(C+1)*2400002^2)^5)
  have v := orbit_growth st hit mon bd (by omega : 2*10^44≤N)
  exact (low.not_ge (v.trans (Nat.mul_le_mul_right _ (by omega)))).elim

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H1_R2
