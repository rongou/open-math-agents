import OMAReductions.R_Green62_green_62_R1
import Mathlib.NumberTheory.Chebyshev

/-! The three-term square-removal decomposition and constants are from desk note #982494 by @chenran818. Here the square contribution is proved negligible for every fixed allowance using Chebyshev, leaving only two nonsquare correlations. -/
namespace OMA.R_Green62_green_62_R1_H2_R1
open Filter Finset

private def rough (p : ℕ) := (Finset.range p).filter fun a => 2 ≤ a ∧ p < a.minFac ^ 3

/-- All primes above the square root, apart from the endpoint itself, survive. -/
theorem primes_bound (p : ℕ) : p.primeCounting ≤ (rough p).card+p.sqrt+2 := by
  let small := Finset.range (p.sqrt+1)
  have incl : p.primesLE ⊆ insert p (rough p ∪ small) := by
    intro q hq
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hq
    by_cases same : q=p
    · simp [same]
    apply Finset.mem_insert_of_mem
    by_cases h : q≤p.sqrt
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega),prime.two_le,?_⟩
      rw [prime.minFac_eq]
      have r := Nat.sqrt_lt'.mp (show p.sqrt<q by omega)
      exact r.trans_le (Nat.pow_le_pow_right prime.pos (by decide : 2≤3))
  have a := Finset.card_le_card incl
  rw [Nat.primesLE_card_eq_primeCounting] at a
  have b := Finset.card_insert_le p (rough p ∪ small)
  have c := Finset.card_union_le (rough p) small
  have d : small.card=p.sqrt+1 := Finset.card_range _
  omega

/-- A binary version of the elementary Chebyshev lower bound. -/
theorem count_bits (p b : ℕ) (hp : 2≤p) (hb : p+1≤2^b) :
    p ≤ (p.primeCounting+1)*b := by
  have logpos : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  have base : 0<Real.log 2 := Real.log_pos (by norm_num)
  have u : Real.log ((p:ℝ)+1) ≤ (b:ℝ)*Real.log 2 := by
    have H := Real.log_le_log (by positivity : 0<(p:ℝ)+1) (show (p:ℝ)+1≤(2:ℝ)^b by exact_mod_cast hb)
    simpa only [Real.log_pow] using H
  have lp : Real.log (p:ℝ) ≤ (b:ℝ)*Real.log 2 :=
    (Real.log_le_log (by positivity) (le_add_of_nonneg_right (by norm_num : (0:ℝ)≤1))).trans u
  have c := (div_le_iff₀ logpos).mp (Chebyshev.pi_ge p)
  have r := mul_le_mul_of_nonneg_left lp (show (0:ℝ)≤(p.primeCounting:ℝ) by positivity)
  have out : (p:ℝ)*Real.log 2 ≤ (((p.primeCounting:ℝ)+1)*b)*Real.log 2 := by
    nlinarith only [c,r,u]
  exact_mod_cast le_of_mul_le_mul_right out base

/-- An explicit eighth-root parameter. -/
private theorem bracket (p : ℕ) :
    let t := p.sqrt.sqrt.sqrt
    t^8≤p ∧ p<(t+1)^8 ∧ p.sqrt<(t+1)^4 := by
  intro t
  have a : t^2≤p.sqrt.sqrt := Nat.sqrt_le' _
  have b := Nat.sqrt_le' p.sqrt
  have c := Nat.sqrt_le' p
  have d : p.sqrt.sqrt<(t+1)^2 := Nat.lt_succ_sqrt' _
  have e := Nat.sqrt_lt'.mp d
  have f := Nat.sqrt_lt'.mp e
  constructor
  · calc
      t^8 = ((t^2)^2)^2 := by ring
      _ ≤ (p.sqrt.sqrt^2)^2 := by gcongr
      _ ≤ p.sqrt^2 := by gcongr
      _ ≤ p := c
  · constructor
    · convert f using 1; ring
    · convert e using 1; ring

/-- Every fixed square-coordinate allowance follows from the actual rough-set
density. The result holds for all sufficiently large integers, including primes. -/
theorem square_budget (C : ℕ) : ∀ᶠ p : ℕ in atTop,
    C*(p-1)*(p.sqrt+1) ≤ (rough p).card^2 := by
  apply Filter.eventually_atTop.mpr
  let B := 2048*(C+1)
  refine ⟨B^8,?_⟩
  intro p hp
  let t := p.sqrt.sqrt.sqrt
  obtain ⟨lo,hi,hs⟩ := bracket p
  change t^8≤p at lo
  change p<(t+1)^8 at hi
  change p.sqrt<(t+1)^4 at hs
  have ht : B≤t := by
    by_contra! h
    have := Nat.pow_le_pow_left (show t+1≤B by omega) 8
    omega
  have big : 2048*(C+1)≤t := ht
  have tpos : 0<t := by omega
  have dbl : t+1≤2*t := by omega
  have h8 : p ≤ 256*t^8 := by
    calc p ≤ (t+1)^8 := hi.le
         _ ≤ (2*t)^8 := by gcongr
         _ = _ := by ring
  have h4 : p.sqrt+1 ≤ 16*t^4 := by
    calc p.sqrt+1 ≤ (t+1)^4 := hs
         _ ≤ (2*t)^4 := by gcongr
         _ = _ := by ring
  have exp : t+1≤2^t := Nat.lt_two_pow_self
  have bound : p+1≤2^(8*t) := by
    calc p+1 ≤ (t+1)^8 := hi
         _ ≤ (2^t)^8 := by gcongr
         _ = _ := by rw [←pow_mul,Nat.mul_comm t 8]
  have two : 2≤p := by
    have := Nat.le_self_pow (by decide : (8:ℕ)≠0) t
    omega
  have pc := count_bits p (8*t) two bound
  have count := primes_bound p
  have canceled : t^7≤8*(p.primeCounting+1) := by
    apply Nat.le_of_mul_le_mul_right _ tpos
    calc t^7*t = t^8 := by ring
         _ ≤ p := lo
         _ ≤ (p.primeCounting+1)*(8*t) := pc
         _ = _ := by ring
  have four : 0<t^4 := pow_pos tpos 4
  have t3 : 512≤t^3 := by
    have := Nat.le_self_pow (by decide : (3:ℕ)≠0) t
    omega
  have slack : 512*t^4 ≤ t^7 := by
    calc 512*t^4 ≤ t^3*t^4 := by gcongr
         _ = _ := by ring
  have mass : t^7≤16*(rough p).card := by omega
  have factor : 1048576*C≤t^2 := by
    have ca : 1024*C≤t := by omega
    have cb : 1024≤t := by omega
    calc 1048576*C = (1024*C)*1024 := by ring
         _ ≤ t*t := Nat.mul_le_mul ca cb
         _ = _ := by ring
  have sq := Nat.pow_le_pow_left mass 2
  have final : 256*(C*(p-1)*(p.sqrt+1)) ≤ 256*(rough p).card^2 := by
    calc 256*(C*(p-1)*(p.sqrt+1)) ≤ 256*(C*(256*t^8)*(16*t^4)) := by
           gcongr
           omega
         _ = (1048576*C)*t^12 := by ring
         _ ≤ t^2*t^12 := by gcongr
         _ = (t^7)^2 := by ring
         _ ≤ (16*(rough p).card)^2 := sq
         _ = _ := by ring
  omega

/-- Product fibers after the cube-root sieve, oriented with the semiprime first. -/
private def correction (p x : ℕ) :=
  (((rough p) ×ˢ (rough p)).filter fun t => (x : ZMod p) = (t.1 : ZMod p) * t.2).filter
    fun t => (t.1 / t.1.minFac).Prime

private theorem data_of_mem {p x a b : ℕ} (h : (a,b) ∈ correction p x) :
    (2≤a ∧ a<p) ∧ (2≤b ∧ b<p) ∧ (x : ZMod p)=(a : ZMod p)*b := by
  obtain ⟨⟨ha,hb⟩,eq⟩ : (a∈rough p ∧ b∈rough p) ∧ (x : ZMod p)=(a : ZMod p)*b := by
    simpa using (Finset.mem_filter.mp h).1
  exact ⟨⟨(Finset.mem_filter.mp ha).2.1,Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩,
    ⟨(Finset.mem_filter.mp hb).2.1,Finset.mem_range.mp (Finset.mem_filter.mp hb).1⟩,eq⟩

private theorem cast_inj_lt {p a b : ℕ} (ha : a<p) (hb : b<p) (eq : (a : ZMod p)=(b : ZMod p)) :
    a=b := by
  simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val eq

private theorem coord_det {p a b c : ℕ} (hp : p.Prime) (ha : 2≤a ∧ a<p)
    (hb : b<p) (hc : c<p) (eq : (a : ZMod p)*b=a*c) : b=c := by
  letI : Fact p.Prime := ⟨hp⟩
  have hh : (a : ZMod p) ≠ 0 := by
    intro h
    have := cast_inj_lt ha.2 hp.pos (show (a : ZMod p)=(0:ℕ) by simpa using h)
    omega
  exact cast_inj_lt hb hc (mul_left_cancel₀ hh eq)

private def side (left : Bool) (t : ℕ×ℕ) := if left then t.1 else t.2

private theorem sqcard (p x : ℕ) (hp : p.Prime) (left : Bool) :
    ((correction p x).filter fun t => (side left t).sqrt^2=side left t).card ≤ p.sqrt+1 := by
  rw [←Finset.card_range (p.sqrt+1)]
  apply Finset.card_le_card_of_injOn (fun t => (side left t).sqrt)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb,_⟩ := data_of_mem (Finset.mem_filter.mp h).1
    apply Finset.mem_range.mpr
    have z : side left (a,b) ≤ p := by cases left <;> simp [side] <;> omega
    exact Nat.lt_succ_of_le (Nat.sqrt_le_sqrt z)
  · rintro ⟨a,b⟩ ht ⟨c,d⟩ hu eq
    obtain ⟨ha,hb,hx⟩ := data_of_mem (Finset.mem_filter.mp ht).1
    obtain ⟨hc,hd,hy⟩ := data_of_mem (Finset.mem_filter.mp hu).1
    have h := (Finset.mem_filter.mp ht).2
    have j := (Finset.mem_filter.mp hu).2
    have equal : side left (a,b)=side left (c,d) := by
      calc _ = (side left (a,b)).sqrt^2 := h.symm
           _ = (side left (c,d)).sqrt^2 := congrArg (·^2) eq
           _ = _ := j
    cases left
    · change b=d at equal
      subst d
      have := coord_det hp hb ha.2 hc.2 (by simpa only [mul_comm (a:ZMod p),mul_comm (c:ZMod p)] using hx.symm.trans hy)
      subst c; rfl
    · change a=c at equal
      subst c
      have := coord_det hp ha hb.2 hd.2 (hx.symm.trans hy)
      subst d; rfl

/-- The portion with a square in at least one coordinate. -/
private def squares (p x : ℕ) := (correction p x).filter fun t => t.1.sqrt^2=t.1 ∨ t.2.sqrt^2=t.2

/-- The normalized error from all prime squares tends to zero, uniformly in the
product residue. The square-removal argument was proposed in desk note #982494. -/
theorem square_fibres_negligible (C : ℕ) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : ℕ,
    C*(p-1)*(squares p x).card ≤ (rough p).card^2 := by
  filter_upwards [square_budget (2*C)] with p budget
  intro hp x
  let f := fun b : Bool => (correction p x).filter fun t => (side b t).sqrt^2=side b t
  have cover : squares p x ⊆ f true ∪ f false := by
    intro t h
    simpa [f,side,squares,and_or_left] using h
  have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have l : (f true).card≤p.sqrt+1 := sqcard p x hp true
  have r : (f false).card≤p.sqrt+1 := sqcard p x hp false
  calc C*(p-1)*(squares p x).card ≤ C*(p-1)*(2*(p.sqrt+1)) :=
         Nat.mul_le_mul_left _ (by omega)
       _ = (2*C)*(p-1)*(p.sqrt+1) := by ring
       _ ≤ _ := budget

/-- The two genuine nonsquare correlations have respectively three and four
prime factors, counted with their original order. -/
private def regular (p x : ℕ) (primeSecond : Bool) := (correction p x).filter fun t =>
  t.1.sqrt^2≠t.1 ∧ t.2.sqrt^2≠t.2 ∧ decide t.2.Prime = primeSecond

def H1 : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : ℕ, 1≤x ∧ x<p →
  let R := (Finset.range p).filter fun a => 2≤a ∧ p<a.minFac^3
  let pairs := (R ×ˢ R).filter fun t => (x : ZMod p)=(t.1 : ZMod p)*t.2
  let semi := pairs.filter fun t => (t.1/t.1.minFac).Prime
  let S := semi.filter fun t => t.1.sqrt^2≠t.1 ∧ t.2.sqrt^2≠t.2 ∧ decide t.2.Prime = true
  100*((p-1)*S.card) ≤ 26*R.card^2

def H2 : Prop := ∀ᶠ p : ℕ in atTop, p.Prime → ∀ x : ℕ, 1≤x ∧ x<p →
  let R := (Finset.range p).filter fun a => 2≤a ∧ p<a.minFac^3
  let pairs := (R ×ˢ R).filter fun t => (x : ZMod p)=(t.1 : ZMod p)*t.2
  let semi := pairs.filter fun t => (t.1/t.1.minFac).Prime
  let S := semi.filter fun t => t.1.sqrt^2≠t.1 ∧ t.2.sqrt^2≠t.2 ∧ decide t.2.Prime = false
  100*((p-1)*S.card) ≤ 18*R.card^2

theorem main : H1 → H2 → OMA.R_Green62_green_62_R1.H2 := by
  intro triples quadruples
  filter_upwards [triples,quadruples,square_fibres_negligible 100] with p H K S
  intro hp x hx
  have t : 100*((p-1)*(regular p x true).card) ≤ 26*(rough p).card^2 := H hp x hx
  have q : 100*((p-1)*(regular p x false).card) ≤ 18*(rough p).card^2 := K hp x hx
  have s := S hp x
  have cover : correction p x ⊆ (regular p x true ∪ regular p x false) ∪ squares p x := by
    intro v hv
    by_cases h : v.1.sqrt^2=v.1 ∨ v.2.sqrt^2=v.2
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv,h⟩)
    · apply Finset.mem_union_left
      simp only [regular,Finset.mem_union,Finset.mem_filter]
      by_cases prime : v.2.Prime <;> simp_all
  have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have b := Finset.card_union_le (regular p x true) (regular p x false)
  have c : (correction p x).card ≤ (regular p x true).card+(regular p x false).card+(squares p x).card := by omega
  have mult := Nat.mul_le_mul_left (100*(p-1)) c
  change 20*((p-1)*(correction p x).card) ≤ 9*(rough p).card^2
  nlinarith only [t,q,s,mult]

end OMA.R_Green62_green_62_R1_H2_R1
