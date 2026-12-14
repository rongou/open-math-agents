import OMAStatements.S_oeis_a302993

-- This proof was authored by AI (gpt-6.2-astra in Codex CLI).
-- Air-crypto's Left to Solve note 711755 supplied the finite-model strategy
-- and an independent numerical enclosure. C. R. Wall proved density existence.
-- The proof below derives existence and verifies both numerical bounds in Lean.

namespace UnitaryPacked

def mass : Nat := 2^60
def cap (upper : Bool) (scale : Nat) : Nat :=
  if upper then 199*scale/100+1 else 2*scale

def atScore (row scale j : Nat) : Nat := (row >>> (64*(j-scale))) % (2^64)

def scoreStep (upper : Bool) (bound p : Nat) (read : Nat → Nat) (j : Nat) : Nat → Nat → Nat
  | 0, _ => read (min bound (j + if upper then 1 else 0))
  | fuel+1, t =>
    if bound < t then read (min bound (j + if upper then 1 else 0))
    else
      let x := if t=1 then j else min bound (j + (j + if upper then t-1 else 0)/t)
      ((p-1)*read x + scoreStep upper bound p read j fuel (p*t))/p

/-- Pack adjacent entries in a balanced binary tree, with the lowest index first. -/
def gather (f : Nat → Nat) (stop : Nat) : Nat → Nat → Nat
  | 0, start => if start ≤ stop then f start else 0
  | h+1, start =>
    if stop < start then 0 else
    gather f stop h start + (gather f stop h (start+2^h) <<< (64*2^h))

def terminal (upper : Bool) (s : Nat) : Nat :=
  let b := cap upper s
  gather (fun j => if (if upper then j<b else j=b) then mass else 0) b ((b-s).log2+1) s

def advance (upper : Bool) (s p row : Nat) : Nat :=
  let b := cap upper s
  gather (fun j => scoreStep upper b p (atScore row s) j (b.log2+1) 1) b ((b-s).log2+1) s

end UnitaryPacked

namespace UnitaryPacked

private def basePow (k : ℕ) : ℕ := 2^(64*k)

private theorem base_add (a b : ℕ) : basePow (a+b) = basePow a * basePow b := by
  simp [basePow,Nat.mul_add,pow_add]

private theorem gather_lt (f : ℕ → ℕ) (stop : ℕ) (hf : ∀ j, j ≤ stop → f j < 2^64)
    (h start : ℕ) : gather f stop h start < basePow (2^h) := by
  induction h generalizing start with
  | zero =>
    simp only [gather,pow_zero,basePow,Nat.mul_one]
    split
    · exact hf _ (by assumption)
    · positivity
  | succ h ih =>
    have hh : 2^(h+1) = 2^h + 2^h := by simp [pow_succ,Nat.mul_two]
    rw [hh,base_add,gather]
    split
    · unfold basePow; positivity
    · rw [Nat.shiftLeft_eq]
      change _ + _ * basePow (2^h) < _
      have hl := ih start
      have hr := ih (start+2^h)
      have hm := Nat.mul_le_mul_right (basePow (2^h)) (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at hm
      omega

theorem gather_read (f : ℕ → ℕ) (stop : ℕ) (hf : ∀ j, j ≤ stop → f j < 2^64)
    (h start j : ℕ) (ha : start ≤ j) (hb : j < start+2^h) (hj : j ≤ stop) :
    atScore (gather f stop h start) start j = f j := by
  induction h generalizing start with
  | zero =>
    have he : start=j := by simp only [pow_zero] at hb; omega
    subst start
    simp [atScore,gather,hj]
    exact hf j hj
  | succ h ih =>
    have hn : ¬stop < start := by omega
    rw [gather,if_neg hn, Nat.shiftLeft_eq]
    let a := gather f stop h start
    let b := gather f stop h (start+2^h)
    let D := basePow (2^h)
    have hD : 0<D := by dsimp [D,basePow]; positivity
    have haD : a<D := gather_lt f stop hf h start
    have hsplit : 2^(h+1) = 2^h+2^h := by simp [pow_succ,Nat.mul_two]
    rw [hsplit] at hb
    change atScore (a+b*D) start j = _
    by_cases hlo : j < start + 2^h
    · have hdiv : basePow (j-start) * 2^64 ∣ D := by
        change basePow (j-start)*basePow 1 ∣ basePow (2^h)
        rw [← base_add]
        apply Nat.pow_dvd_pow
        omega
      have hm : (a+b*D)%D=a := by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt haD]
      have hread : atScore (a+b*D) start j = atScore a start j := by
        simp only [atScore,Nat.shiftRight_eq_div_pow,← Nat.mod_mul_right_div_self]
        change (a+b*D)%(basePow (j-start)*2^64)/_ = a%_/_
        rw [← Nat.mod_mod_of_dvd (a+b*D) hdiv,hm]
        rfl
      exact hread.trans (ih start ha hlo)
    · have hdiff : j-start = 2^h + (j-(start+2^h)) := by omega
      have hm : (a+b*D)/D=b := by rw [Nat.add_mul_div_right _ _ hD,Nat.div_eq_of_lt haD,zero_add]
      have hread : atScore (a+b*D) start j = atScore b (start+2^h) j := by
        simp only [atScore,Nat.shiftRight_eq_div_pow]
        change (a+b*D)/basePow (j-start)%_ = b/basePow _%_
        rw [hdiff,base_add,← Nat.div_div_eq_div_mul,hm]
      exact hread.trans (ih (start+2^h) (by omega) (by omega))

theorem scoreStep_lt (up : Bool) (b p : ℕ) (hp : 0<p) (read : ℕ → ℕ)
    (h : ∀ j, read j < 2^64) (j fuel t : ℕ) :
    scoreStep up b p read j fuel t < 2^64 := by
  induction fuel generalizing t with
  | zero => exact h _
  | succ fuel ih =>
    rw [scoreStep]
    split
    · exact h _
    · apply (Nat.div_lt_iff_lt_mul hp).2
      have hq := h (if t=1 then j else min b (j+(j+if up then t-1 else 0)/t))
      have hr := ih (p*t)
      have hm := Nat.mul_le_mul_left (p-1) (Nat.le_of_lt hq)
      have he : (p-1)*(2^64)+2^64 = 2^64*p := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        rw [Nat.succ_sub_one,Nat.mul_succ,Nat.mul_comm k]
      omega

private theorem grid_width {s b j : ℕ} (h : j ≤ b) (hs : s ≤ j) :
    j < s+2^((b-s).log2+1) := by
  have hw := Nat.lt_pow_succ_log_self (by decide : 1<2) (b-s)
  rw [← Nat.log2_eq_log_two] at hw
  omega

theorem terminal_read (up : Bool) {s j : ℕ} (hs : s ≤ j) (hb : j ≤ cap up s) :
    atScore (terminal up s) s j =
      (if (if up then j<cap up s else j=cap up s) then mass else 0) := by
  apply gather_read
  · intro i _; split_ifs <;> decide
  · exact hs
  · exact grid_width hb hs
  · exact hb

theorem advance_read (up : Bool) {s j p row : ℕ} (hp : 0<p) (hs : s ≤ j) (hb : j ≤ cap up s) :
    atScore (advance up s p row) s j =
      scoreStep up (cap up s) p (atScore row s) j ((cap up s).log2+1) 1 := by
  apply gather_read
  · intro i _
    exact scoreStep_lt up _ _ hp _ (fun k => Nat.mod_lt _ (by decide : 0 < 2^64)) _ _ _
  · exact hs
  · exact grid_width hb hs
  · exact hb

end UnitaryPacked

namespace UnitaryGrid

/-- Probability units for the lower estimates, including the estimate of upper-test failure. -/
def massScale : Nat := 2^60

def cap (upper : Bool) (scale : Nat) : Nat :=
  if upper then 199*scale/100+1 else 2*scale

def advance (upper : Bool) (bound score power : Nat) : Nat :=
  if power = 1 then score else
    min bound (score + (if upper then (score + power - 1)/power else score/power))

/-- Condition on having reached this exponent. Beyond the cutoff the score increment
is between zero and one grid unit, including rounding. -/
def conditional (upper : Bool) (bound p score : Nat) (row : Array Nat) :
    Nat → Nat → Nat
  | 0, _ => row[min bound (score + if upper then 1 else 0)]!
  | fuel+1, power =>
    if bound < power then row[min bound (score + if upper then 1 else 0)]!
    else ((p-1)*row[advance upper bound score power]! +
      conditional upper bound p score row fuel (p*power))/p

def step (upper : Bool) (bound p : Nat) (row : Array Nat) : Array Nat :=
  Array.ofFn fun j : Fin (bound+1) =>
    conditional upper bound p j.val row (bound.log2+1) 1

def terminal (upper : Bool) (bound : Nat) : Array Nat :=
  Array.ofFn fun j : Fin (bound+1) =>
    if (if upper then j.val < bound else j.val = bound) then massScale else 0

def gridBound (upper : Bool) (scale cutoff : Nat) : Nat :=
  let b := cap upper scale
  let primes := ((List.range (cutoff+1)).filter Nat.Prime)
  (primes.foldr (step upper b) (terminal upper b))[scale]!

end UnitaryGrid

namespace UnitaryGrid

theorem conditional_round_down {p m x y : ℕ} (hp : 0 < p) {a b : ℝ}
    (hx : (x : ℝ) ≤ m*a) (hy : (y : ℝ) ≤ m*b) :
    (((((p-1)*x+y)/p : ℕ) : ℝ)) ≤ m*((1-1/(p:ℝ))*a+(1/(p:ℝ))*b) := by
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  have ht : (((((p-1)*x+y)/p : ℕ) : ℝ)) * p ≤ ((p-1 : ℕ):ℝ)*x+y := by
    exact_mod_cast Nat.div_mul_le_self ((p-1)*x+y) p
  rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at ht
  have hmul := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr (by exact_mod_cast hp : (1:ℝ) ≤ p))
  have hdiv := (le_div_iff₀ pp).2 ht
  calc
    _ ≤ (((p:ℝ)-1)*x+y)/p := hdiv
    _ ≤ (((p:ℝ)-1)*(m*a)+m*b)/p := div_le_div_of_nonneg_right (add_le_add hmul hy) pp.le
    _ = _ := by field_simp <;> ring

end UnitaryGrid

namespace UnitaryGrid

/-- Backward induction for the geometric valuation law. The continuation function gives
the true scaled probability at the current prime power, conditional on reaching it. -/
theorem conditional_sound (upper : Bool) (bound p score : ℕ) (row : Array ℕ)
    (hp : 0 < p) (V : ℕ → ℝ) (W : ℕ → ℝ)
    (hsplit : ∀ t, V t = (1-1/(p:ℝ))*W t+(1/(p:ℝ))*V (p*t))
    (hrow : ∀ t, t ≤ bound → (row[advance upper bound score t]! : ℝ) ≤ massScale * W t)
    (htail : ∀ t, bound < t →
      (row[min bound (score + if upper then 1 else 0)]! : ℝ) ≤ massScale * V t)
    (fuel power : ℕ) (hreach : bound < p^fuel*power) :
    (conditional upper bound p score row fuel power : ℝ) ≤ massScale * V power := by
  induction fuel generalizing power with
  | zero =>
    exact htail power (by simpa using hreach)
  | succ fuel ih =>
    rw [conditional]
    split
    · exact htail power (by assumption)
    · have hnext : bound < p^fuel*(p*power) := by
        simpa [pow_succ,Nat.mul_assoc] using hreach
      exact (conditional_round_down hp (hrow power (by omega))
        (ih (p*power) hnext)).trans_eq (by rw [← hsplit])

end UnitaryGrid

namespace UnitaryGrid

noncomputable def factor (t : ℕ) : ℝ := if t=1 then 1 else 1+1/(t:ℝ)

theorem lower_advance (b j t : ℕ) (ht : 0<t) :
    (advance false b j t : ℝ) ≤ j*factor t := by
  by_cases h : t=1
  · simp [advance,factor,h]
  have hd : ((j/t:ℕ):ℝ)*(t:ℝ) ≤ j := by exact_mod_cast Nat.div_mul_le_self j t
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have hdiv := (le_div_iff₀ ht').2 hd
  simp only [advance,factor,if_neg h,Bool.false_eq_true,if_false]
  apply le_trans (Nat.cast_le.mpr (min_le_right b _))
  push_cast
  linarith [show (j:ℝ)*(1+1/(t:ℝ))=j+j/t by ring]

theorem upper_advance (b j t : ℕ) (ht : 0<t) (hcap : advance true b j t < b) :
    j*factor t ≤ (advance true b j t : ℝ) := by
  by_cases h : t=1
  · simp [advance,factor,h]
  let q := (j+t-1)/t
  have hd : j+t-1 < (q+1)*t := (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self q)
  have hu : j ≤ q*t := by
    rw [Nat.add_mul,one_mul] at hd
    omega
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have hdiv : (j:ℝ)/t ≤ q := (div_le_iff₀ ht').2 (by exact_mod_cast hu)
  change (if t=1 then j else min b (j+q)) < b at hcap
  rw [if_neg h] at hcap
  have hj : j+q ≤ b := by omega
  change j*factor t ≤ ((if t=1 then j else min b (j+q) : ℕ):ℝ)
  rw [if_neg h,min_eq_right hj]
  simp only [factor,if_neg h,Nat.cast_add]
  linarith [show (j:ℝ)*(1+1/(t:ℝ))=j+j/t by ring]

end UnitaryGrid

namespace UnitaryGrid

def replay (upper : Bool) (bound : ℕ) : List ℕ → ℕ → ℕ
  | [], j => j
  | t::ts, j => replay upper bound ts (advance upper bound j t)

theorem factor_nonneg (t : ℕ) : 0 ≤ factor t := by
  unfold factor
  split <;> positivity

theorem lower_replay (b j : ℕ) (ts : List ℕ) (ht : ∀ t ∈ ts, 0<t) :
    (replay false b ts j : ℝ) ≤ j*(ts.map factor).prod := by
  induction ts generalizing j with
  | nil => simp [replay]
  | cons t ts ih =>
    have h := lower_advance b j t (ht t (by simp))
    have hprod : 0 ≤ (ts.map factor).prod := List.prod_nonneg (by simpa using fun t (_ : t ∈ ts) => factor_nonneg t)
    exact (ih _ (fun t' hm => ht t' (by simp [hm]))).trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right h hprod)

theorem replay_saturated (upper : Bool) (b : ℕ) (ts : List ℕ) :
    replay upper b ts b = b := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h : advance upper b b t = b := by unfold advance; split <;> simp
    simpa [replay,h] using ih

theorem upper_replay (b j : ℕ) (ts : List ℕ) (ht : ∀ t ∈ ts, 0<t) (hj : j≤b)
    (hend : replay true b ts j < b) :
    j*(ts.map factor).prod ≤ (replay true b ts j : ℝ) := by
  induction ts generalizing j with
  | nil => simp [replay]
  | cons t ts ih =>
    have ha : advance true b j t ≤ b := by unfold advance; split <;> simp [hj]
    have hn : advance true b j t < b := by
      apply lt_of_le_of_ne ha
      intro he
      simpa [replay,he,replay_saturated] using hend
    have h := upper_advance b j t (ht t (by simp)) hn
    have hprod : 0 ≤ (ts.map factor).prod := List.prod_nonneg (by simpa using fun t (_ : t ∈ ts) => factor_nonneg t)
    exact (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right h hprod :
      j*((t::ts).map factor).prod ≤ (advance true b j t:ℝ)*(ts.map factor).prod) |>.trans
      (ih _ (fun t' hm => ht t' (by simp [hm])) ha hend)

end UnitaryGrid

namespace InfinitaryDensity

open Filter Topology

/-- Positive integers through N with the specified valuations and a further multiple condition. -/
def valuationSet (N m : ℕ) (s : Finset ℕ) (e : ℕ → ℕ) : Finset ℕ := by
  classical exact (Finset.Ioc 0 N).filter (fun n => m ∣ n ∧ ∀ p ∈ s, n.factorization p = e p)

private theorem density_multiples {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun N : ℕ => ((N / m : ℕ) : ℝ) / N) atTop (𝓝 (1 / (m : ℝ))) := by
  have hpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have htop : Tendsto (fun N : ℕ => (N : ℝ) / m) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hpos
  have hfloor := (tendsto_nat_floor_div_atTop (R := ℝ)).comp htop
  convert (hfloor.div_const (m : ℝ)) using 1
  ext N
  simp only [Function.comp_apply, Nat.floor_div_natCast, Nat.floor_natCast]
  by_cases hN : (N : ℝ) = 0 <;> field_simp

private theorem valuationSet_insert {N m p : ℕ} {s : Finset ℕ} (e : ℕ → ℕ)
    (hp : p.Prime) (hc : m.Coprime p) :
    valuationSet N m (insert p s) e =
    valuationSet N (m * p ^ e p) s e \ valuationSet N (m * p ^ (e p + 1)) s e := by
  classical
  ext k
  simp only [valuationSet, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc,
    Finset.forall_mem_insert]
  by_cases hk : 0 < k
  · have aux (a : ℕ) : m * p ^ a ∣ k ↔ m ∣ k ∧ a ≤ k.factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hk.ne']
      exact ⟨fun h => ⟨(dvd_mul_right m _).trans h, (dvd_mul_left _ m).trans h⟩,
        fun h => (hc.pow_right a).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [aux, aux]
    by_cases ht : k ≤ N <;> by_cases hM : m ∣ k <;>
      by_cases hS : ∀ q ∈ s, k.factorization q = e q <;> simp [hk, ht, hM, hS]
    grind
  · simp [hk]

private theorem valuationSet_monotone_power {N m p : ℕ} {s : Finset ℕ} (e : ℕ → ℕ) :
    valuationSet N (m * p ^ (e p + 1)) s e ⊆ valuationSet N (m * p ^ e p) s e := by
  classical
  intro k h
  simp only [valuationSet,Finset.mem_filter] at h ⊢
  exact ⟨h.1, ((by simp [pow_succ, ← mul_assoc] : m * p ^ e p ∣ m * p ^ (e p + 1))).trans h.2.1,
    h.2.2⟩

/-- Joint limiting frequencies for exact prime exponents, with an independent multiple condition. -/
theorem valuationSet_density {s : Finset ℕ} (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime)
    {m : ℕ} (hm : m ≠ 0) (hc : ∀ p ∈ s, m.Coprime p) :
    Tendsto (fun N : ℕ => ((valuationSet N m s e).card : ℝ) / N) atTop
      (𝓝 ((1 / (m : ℝ)) * ∏ p ∈ s, (1 - 1/(p : ℝ)) / (p : ℝ) ^ e p)) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simpa [valuationSet, Nat.Ioc_filter_dvd_card_eq_div] using density_multiples hm
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have hc₀ := hc p (Finset.mem_insert_self ..)
    have hD (a : ℕ) := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      (m := m*p^a) (mul_ne_zero hm (pow_ne_zero _ hp.ne_zero))
      (fun q hq => (hc q (Finset.mem_insert_of_mem hq)).mul_left
        (((Nat.coprime_primes hp (hs q (Finset.mem_insert_of_mem hq))).mpr
          (by intro h; subst q; exact hps hq)).pow_left a))
    convert (hD (e p)).sub (hD (e p + 1)) using 1
    · ext N
      rw [valuationSet_insert e hp hc₀, Finset.card_sdiff_of_subset (valuationSet_monotone_power e),
        Nat.cast_sub (Finset.card_le_card (valuationSet_monotone_power e)), sub_div]
    · congr 1
      rw [Finset.prod_insert hps]
      push_cast
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [pow_succ]
      field_simp

theorem joint_valuation_density (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      ∀ p ∈ s, n.factorization p = e p)).card : ℝ) / N) atTop
      (𝓝 (∏ p ∈ s, (1 - 1/(p : ℝ)) / (p : ℝ)^e p)) := by
  classical
  simpa [valuationSet] using valuationSet_density e hs (m := 1) (by decide) (by simp)


/-- A predicate on finitely many exponents bounded at each coordinate is a finite union
of atoms of the joint geometric law. Its density is the sum of their masses. -/
theorem finite_valuation_patterns_density (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (T : Finset (s → ℕ)) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      (fun p : s => n.factorization p.val) ∈ T)).card : ℝ) / N) atTop
      (𝓝 (∑ a ∈ T, ∏ p : s, (1 - 1/(p.val : ℝ)) / (p.val : ℝ) ^ a p)) := by
  classical
  let val (n : ℕ) := fun p : s => n.factorization p.val
  let freq (N : ℕ) (a : s → ℕ) := (((Finset.Ioc 0 N).filter (fun n => val n = a)).card : ℝ) / N
  have atom (a : s → ℕ) : Tendsto (fun N => freq N a) atTop
      (𝓝 (∏ p : s, (1 - 1/(p.val : ℝ)) / (p.val : ℝ)^a p)) := by
    let ae (p : ℕ) := if h : p ∈ s then a ⟨p,h⟩ else 0
    have hv (n : ℕ) : (∀ p ∈ s, n.factorization p = ae p) ↔ val n = a := by
      constructor
      · intro h; funext p; simpa [val,ae,p.prop] using h p p.prop
      · intro h p hp
        simpa [val,ae,hp] using congrFun h ⟨p,hp⟩
    have h := joint_valuation_density s ae hs
    simp_rw [hv] at h
    convert h using 2
    conv_rhs => rw [← Finset.prod_coe_sort]
    apply Finset.prod_congr rfl
    intro p hp
    simp [ae,p.prop]
  have h := tendsto_finsetSum T (fun a _ => atom a)
  refine h.congr' (Filter.Eventually.of_forall (fun N => ?_))
  let E := (Finset.Ioc 0 N).filter (fun n => val n ∈ T)
  have hmaps : (E : Set ℕ).MapsTo val T := fun n hn => (Finset.mem_filter.mp hn).2
  have hfib (a) (ha : a ∈ T) : E.filter (fun n => val n = a) =
      (Finset.Ioc 0 N).filter (fun n => val n = a) := by
    ext n
    simp only [E,Finset.mem_filter]
    constructor
    · tauto
    · rintro ⟨hn, hv⟩; exact ⟨⟨hn, hv ▸ ha⟩,hv⟩
  change (∑ a ∈ T, freq N a) = (E.card : ℝ) / N
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl (fun a ha => by simp [freq,hfib a ha])


/-- A uniform truncation bound for unrestricted prime exponents. -/
theorem valuation_tail_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (K N : ℕ) :
    ((((Finset.Ioc 0 N).filter (fun n => ∃ p ∈ s, K ≤ n.factorization p)).card : ℝ) / N) ≤
      ∑ p ∈ s, 1 / (p : ℝ)^K := by
  classical
  let P (p : ℕ) := (Finset.Ioc 0 N).filter (fun n => p^K ∣ n)
  have he : (Finset.Ioc 0 N).filter (fun n => ∃ p ∈ s, K ≤ n.factorization p) = s.biUnion P := by
    ext n
    simp only [P, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ioc]
    constructor
    · rintro ⟨hn,p,hp,hv⟩
      exact ⟨p,hp,hn,((hs p hp).pow_dvd_iff_le_factorization hn.1.ne').mpr hv⟩
    · rintro ⟨p,hp,hn,hv⟩
      exact ⟨hn,p,hp,((hs p hp).pow_dvd_iff_le_factorization hn.1.ne').mp hv⟩
  rw [he]
  calc
    _ ≤ ((∑ p ∈ s, (P p).card : ℕ) : ℝ) / N := by gcongr; exact Finset.card_biUnion_le
    _ = ∑ p ∈ s, ((N / p^K : ℕ) : ℝ) / N := by
      simp [P, Nat.Ioc_filter_dvd_card_eq_div, Finset.sum_div]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hN : N = 0
      · simp [hN]
      · have ha : ((N / p^K : ℕ) : ℝ) ≤ (N : ℝ) / (p^K : ℕ) := Nat.cast_div_le
        push_cast at ha
        have hN' : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
        calc
          _ ≤ ((N : ℝ)/p^K)/N := div_le_div_of_nonneg_right ha hN'.le
          _ = 1/(p : ℝ)^K := by field_simp

end InfinitaryDensity

namespace InfinitaryDensity

open Filter Topology

/-- A rectangle of exponent restrictions, with an auxiliary divisibility constraint. -/
noncomputable def exponentEvent (N m : ℕ) (s : Finset ℕ) (A : ℕ → Set ℕ) : Finset ℕ := by
  classical exact (Finset.Ioc 0 N).filter (fun n => m ∣ n ∧ ∀ p ∈ s, n.factorization p ∈ A p)

noncomputable def localMass (p : ℕ) (A : Set ℕ) : ℝ := by
  classical exact ∑' a : ℕ, if a ∈ A then (1-(p:ℝ)⁻¹) * ((p:ℝ)⁻¹)^a else 0

open Classical in
private theorem eventFiber {N m p a : ℕ} {s : Finset ℕ} (A : ℕ → Set ℕ)
    (hp : p.Prime) (hc : m.Coprime p) :
    (exponentEvent N m (insert p s) A).filter (fun n => n.factorization p = a) =
      if a ∈ A p then exponentEvent N (m*p^a) s A \ exponentEvent N (m*p^(a+1)) s A
      else ∅ := by
  classical
  ext k
  by_cases ha : a ∈ A p
  · simp only [if_pos ha, exponentEvent, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ioc,
      Finset.forall_mem_insert]
    by_cases hk : 0 < k
    · have aux (b : ℕ) : m * p ^ b ∣ k ↔ m ∣ k ∧ b ≤ k.factorization p := by
        rw [← hp.pow_dvd_iff_le_factorization hk.ne']
        exact ⟨fun h => ⟨(dvd_mul_right m _).trans h, (dvd_mul_left _ m).trans h⟩,
          fun h => (hc.pow_right b).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      rw [aux, aux]
      grind
    · simp [hk]
  · simp only [if_neg ha, Finset.notMem_empty, iff_false, exponentEvent, Finset.mem_filter,
      Finset.forall_mem_insert]
    grind

private theorem eventFiberSubset (N m p a : ℕ) (s : Finset ℕ) (A : ℕ → Set ℕ) :
    exponentEvent N (m*p^(a+1)) s A ⊆ exponentEvent N (m*p^a) s A := by
  classical
  intro k h
  simp only [exponentEvent, Finset.mem_filter] at h ⊢
  exact ⟨h.1, ((by simp [pow_succ, ← mul_assoc] : m*p^a ∣ m*p^(a+1))).trans h.2.1, h.2.2⟩

private theorem fiber_total (s : Finset ℕ) (p N : ℕ) :
    (∑' a : ℕ, (((s.filter (fun n => n.factorization p = a)).card : ℝ) / N)) = (s.card : ℝ) / N := by
  classical
  let T := s.image (fun n => n.factorization p)
  rw [tsum_eq_sum (s := T) (fun a ha => ?_)]
  · rw [← Finset.sum_div]
    congr 1
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (s := s) (t := T)
      (f := fun n => n.factorization p) (fun n hn => Finset.mem_image_of_mem _ hn)).symm
  · have h0 : s.filter (fun n => n.factorization p = a) = ∅ := by
      apply Finset.filter_false_of_mem
      intro n hn he
      exact ha (he ▸ Finset.mem_image_of_mem _ hn)
    simp [h0]

/-- Arbitrary, possibly infinite, restrictions on finitely many prime exponents are independent. -/
theorem exponentEvent_density (s : Finset ℕ) (A : ℕ → Set ℕ) (hs : ∀ p ∈ s, p.Prime)
    {m : ℕ} (hm : m ≠ 0) (hc : ∀ p ∈ s, m.Coprime p) :
    Tendsto (fun N : ℕ => ((exponentEvent N m s A).card : ℝ) / N) atTop
      (𝓝 ((m:ℝ)⁻¹ * ∏ p ∈ s, localMass p (A p))) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    simpa [exponentEvent, valuationSet, one_div] using
      (valuationSet_density (s := ∅) (fun _ => 0) (by simp) hm (by simp))
  | @insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self ..)
    have hc₀ := hc p (Finset.mem_insert_self ..)
    have hD (a : ℕ) := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
      (m := m*p^a) (mul_ne_zero hm (pow_ne_zero _ hp.ne_zero))
      (fun q hq => (hc q (Finset.mem_insert_of_mem hq)).mul_left
        (((Nat.coprime_primes hp (hs q (Finset.mem_insert_of_mem hq))).mpr
          (by intro h; subst q; exact hps hq)).pow_left a))
    let U := (m:ℝ)⁻¹ * ∏ q ∈ s, localMass q (A q)
    let F (N a : ℕ) := (((exponentEvent N m (insert p s) A).filter
      (fun n => n.factorization p = a)).card : ℝ) / N
    let G (a : ℕ) := if a ∈ A p then (1-(p:ℝ)⁻¹) * ((p:ℝ)⁻¹)^a else 0
    have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    have hsumm : Summable (fun a : ℕ => ((p:ℝ)⁻¹)^a) :=
      summable_geometric_of_lt_one (by positivity) (by simpa using inv_lt_one_of_one_lt₀ hp')
    have hlim (a : ℕ) : Tendsto (fun N => F N a) atTop (𝓝 (U*G a)) := by
      by_cases ha : a ∈ A p
      · convert (hD a).sub (hD (a+1)) using 1
        · ext N
          dsimp only [F]
          rw [eventFiber A hp hc₀, if_pos ha, Finset.card_sdiff_of_subset (eventFiberSubset ..),
            Nat.cast_sub (Finset.card_le_card (eventFiberSubset ..)), sub_div]
        · congr 1
          simp [U,G,ha,pow_succ]
          ring
      · simp [F,G,ha,eventFiber A hp hc₀]
    have hbound (N a : ℕ) : ‖F N a‖ ≤ ((p:ℝ)⁻¹)^a := by
      have hsub : (exponentEvent N m (insert p s) A).filter (fun n => n.factorization p = a) ⊆
          (Finset.Ioc 0 N).filter (fun n => p^a ∣ n) := by
        intro n hn
        simp only [exponentEvent,Finset.mem_filter] at hn ⊢
        exact ⟨hn.1.1,(hp.pow_dvd_iff_le_factorization (Finset.mem_Ioc.mp hn.1.1).1.ne').mpr hn.2.ge⟩
      have hcnt := Finset.card_le_card hsub
      rw [Nat.Ioc_filter_dvd_card_eq_div] at hcnt
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F N a by dsimp [F]; positivity)]
      by_cases hN : N = 0
      · simp [F,hN]
      · have hN' : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
        have hd : ((N / p^a : ℕ) : ℝ) ≤ (N : ℝ) / (p^a : ℕ) := Nat.cast_div_le
        push_cast at hd
        calc
          F N a ≤ (((N / p^a : ℕ) : ℝ) / N) := by dsimp [F]; gcongr
          _ ≤ ((N:ℝ)/(p:ℝ)^a)/N := div_le_div_of_nonneg_right hd hN'.le
          _ = _ := by rw [inv_pow]; field_simp
    have ht := tendsto_tsum_of_dominated_convergence hsumm hlim
      (Filter.Eventually.of_forall hbound)
    convert ht using 1
    · ext N
      exact (fiber_total (exponentEvent N m (insert p s) A) p N).symm
    · congr 1
      rw [tsum_mul_left, Finset.prod_insert hps]
      dsimp [U,G,localMass]
      ring


/-- A little-endian list of binary digit restrictions. A missing bit constraint accepts either value. -/
def exponentMatches : List (Option Bool) → ℕ → Prop
  | [], _ => True
  | o :: w, n => (o = none ∨ o = some (decide (n % 2 = 1))) ∧ exponentMatches w (n / 2)

/-- The probability of each accepted outcome of a bit with odds x. -/
noncomputable def acceptedWeight (o : Option Bool) (b : Bool) (x : ℝ) : ℝ :=
  if o = none ∨ o = some b then (if b then x else 1)/(1+x) else 0

noncomputable def wordProbability : List (Option Bool) → ℝ → ℝ
  | [], _ => 1
  | o :: w, x => (acceptedWeight o false x + acceptedWeight o true x) * wordProbability w (x^2)

open Classical in
theorem word_hasSum (w : List (Option Bool)) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) :
    HasSum (fun n : ℕ => if exponentMatches w n then (1-x)*x^n else 0) (wordProbability w x) := by
  induction w generalizing x with
  | nil =>
    have h := (hasSum_geometric_of_lt_one hx0 hx).mul_left (1-x)
    simpa [exponentMatches,wordProbability,ne_of_gt (sub_pos.mpr hx)] using h
  | cons o w ih =>
    have hx2 : x^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hx) (by linarith : 0 < 1+x)]
    have h := ih (sq_nonneg x) hx2
    let f (n : ℕ) := if exponentMatches (o :: w) n then (1-x)*x^n else 0
    have hEven : HasSum (fun k => f (2*k))
        (acceptedWeight o false x * wordProbability w (x^2)) := by
      have heq : (fun k : ℕ => f (2*k)) = fun k : ℕ => acceptedWeight o false x *
          (if exponentMatches w k then (1-x^2)*(x^2)^k else 0) := by
        funext k
        have hh : 2*k/2 = k := by omega
        have hmod : 2*k%2 = 0 := by omega
        by_cases ho : o = none ∨ o = some false <;> by_cases hw : exponentMatches w k <;>
          simp [f,exponentMatches,acceptedWeight,hmod,hh,ho,hw,pow_mul]
        have hxpos : 0 < 1+x := by linarith
        field_simp
        ring
      rw [heq]
      exact h.mul_left _
    have hOdd : HasSum (fun k => f (2*k+1))
        (acceptedWeight o true x * wordProbability w (x^2)) := by
      have heq : (fun k : ℕ => f (2*k+1)) = fun k : ℕ => acceptedWeight o true x *
          (if exponentMatches w k then (1-x^2)*(x^2)^k else 0) := by
        funext k
        have hh : (2*k+1)/2 = k := by omega
        have hmod : (2*k+1)%2 = 1 := by omega
        by_cases ho : o = none ∨ o = some true <;> by_cases hw : exponentMatches w k <;>
          simp [f,exponentMatches,acceptedWeight,hmod,hh,ho,hw,pow_add,pow_mul]
        have hxpos : 0 < 1+x := by linarith
        field_simp
        ring
      rw [heq]
      exact h.mul_left _
    simpa [f,wordProbability,add_mul] using hEven.even_add_odd hOdd

theorem finite_exponent_bits_density (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (words : ℕ → List (Option Bool)) :
    Tendsto (fun N : ℕ => ((exponentEvent N 1 s (fun p => {a | exponentMatches (words p) a})).card : ℝ) / N)
      atTop (𝓝 (∏ p ∈ s, wordProbability (words p) (p:ℝ)⁻¹)) := by
  classical
  have h := exponentEvent_density s (fun p => {a | exponentMatches (words p) a}) hs
    (m := 1) (by decide) (by simp)
  simp only [Nat.cast_one, inv_one, one_mul] at h
  convert h using 2
  apply Finset.prod_congr rfl
  intro p hp
  have hlt : 1 < (p:ℝ) := by exact_mod_cast (hs p hp).one_lt
  exact (word_hasSum (words p) (x := (p:ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ hlt)).tsum_eq.symm


theorem exponentMatches_iff_testBit (w : List (Option Bool)) (n : ℕ) :
    exponentMatches w n ↔ ∀ j b, w[j]? = some (some b) → n.testBit j = b := by
  induction w generalizing n with
  | nil => simp [exponentMatches]
  | cons o w ih =>
    rw [exponentMatches, ih]
    constructor
    · rintro ⟨ho,hw⟩ j b h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst o
        simpa [Nat.testBit_zero, eq_comm] using ho
      | succ j =>
        exact (Nat.testBit_succ n j).trans (hw j b (by simpa using h))
    · intro h
      constructor
      · cases o with
        | none => simp
        | some b =>
          have hh := h 0 b (by simp)
          simpa [Nat.testBit_zero,eq_comm] using hh
      · intro j b hj
        exact (Nat.testBit_succ n j).symm.trans (h (j+1) b (by simpa using hj))

@[simp] theorem wordProbability_unconstrained (w : List (Option Bool)) {x : ℝ} (hx : 0 ≤ x) :
    wordProbability (none :: w) x = wordProbability w (x^2) := by
  have hn : 1+x ≠ 0 := by linarith
  simp [wordProbability,acceptedWeight]
  field_simp

@[simp] theorem wordProbability_false (w : List (Option Bool)) (x : ℝ) :
    wordProbability (some false :: w) x = (1/(1+x)) * wordProbability w (x^2) := by
  simp [wordProbability,acceptedWeight]

@[simp] theorem wordProbability_true (w : List (Option Bool)) (x : ℝ) :
    wordProbability (some true :: w) x = (x/(1+x)) * wordProbability w (x^2) := by
  simp [wordProbability,acceptedWeight]

open Classical in
/-- A disjoint finite union of binary configurations has the sum of the product probabilities.
In particular, on any fixed finite list of bits, a Boolean event is the disjoint union of
its accepted complete configurations. -/
theorem finite_binary_events_density {ι : Type*} (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (T : Finset ι) (words : ι → ℕ → List (Option Bool))
    (exclusive : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → ∀ n : ℕ,
      (∀ p ∈ s, exponentMatches (words i p) (n.factorization p)) →
      ¬ (∀ p ∈ s, exponentMatches (words j p) (n.factorization p))) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      ∃ i ∈ T, ∀ p ∈ s, exponentMatches (words i p) (n.factorization p))).card : ℝ) / N) atTop
      (𝓝 (∑ i ∈ T, ∏ p ∈ s, wordProbability (words i p) (p:ℝ)⁻¹)) := by
  classical
  let E (N : ℕ) (i : ι) := exponentEvent N 1 s (fun p => {a | exponentMatches (words i p) a})
  have hd (N : ℕ) : (T : Set ι).PairwiseDisjoint (E N) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro n hni hnj
    have hi' := (Finset.mem_filter.mp hni).2.2
    have hj' := (Finset.mem_filter.mp hnj).2.2
    exact exclusive i hi j hj hij n hi' hj'
  have he (N : ℕ) : (Finset.Ioc 0 N).filter (fun n =>
      ∃ i ∈ T, ∀ p ∈ s, exponentMatches (words i p) (n.factorization p)) = T.biUnion (E N) := by
    ext n
    simp only [E,exponentEvent,Finset.mem_biUnion,Finset.mem_filter,one_dvd,true_and,Set.mem_ofPred_eq]
    aesop
  have h := tendsto_finsetSum T (fun i _ => finite_exponent_bits_density s hs (words i))
  refine h.congr' (Filter.Eventually.of_forall (fun N => ?_))
  refine Eq.trans ?_ (congrArg (fun b : Finset ℕ => (b.card : ℝ) / N) (he N).symm)
  rw [Finset.card_biUnion (hd N), Nat.cast_sum, Finset.sum_div]


/-- The coordinate-wise factorization. Bit position j has odds x^(2^j). -/
theorem wordProbability_eq_prod (w : List (Option Bool)) (x : ℝ) :
    wordProbability w x = ∏ j ∈ Finset.range w.length,
      (acceptedWeight (w.getD j none) false (x ^ (2 ^ j)) +
       acceptedWeight (w.getD j none) true (x ^ (2 ^ j))) := by
  induction w generalizing x with
  | nil => simp [wordProbability]
  | cons o w ih =>
    rw [wordProbability, ih, List.length_cons, Finset.prod_range_succ']
    have hh (j : ℕ) : (x^2)^(2^j) = x^(2^(j+1)) := by
      rw [← pow_mul, Nat.pow_succ, mul_comm 2]
    simp [hh,mul_comm]

end InfinitaryDensity

namespace UnitaryDensity
open InfinitaryDensity

open Classical in
private theorem local_summable (p : ℕ) (hp : p.Prime) (A : Set ℕ) :
    Summable (fun e : ℕ => if e ∈ A then (1-(p:ℝ)⁻¹)*((p:ℝ)⁻¹)^e else 0) := by
  have h1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hr : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
  have h := (hasSum_geometric_of_lt_one (by positivity) hr).summable
  apply Summable.of_norm_bounded (h.mul_left (1-(p:ℝ)⁻¹))
  intro e
  split
  · rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (by positivity))]
  · simpa using mul_nonneg (sub_nonneg.mpr hr.le) (pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) e)

open Classical in
theorem local_succ (p : ℕ) (hp : p.Prime) (A : Set ℕ) :
    localMass p A = (if 0 ∈ A then 1-(p:ℝ)⁻¹ else 0) +
      (p:ℝ)⁻¹*localMass p {e | e+1 ∈ A} := by
  classical
  unfold localMass
  rw [(local_summable p hp A).tsum_eq_zero_add,← tsum_mul_left]
  congr 1
  · split <;> simp_all
  · apply tsum_congr
    intro e
    by_cases h : e+1 ∈ A <;> simp [h,pow_succ] <;> ring

theorem local_total (p : ℕ) (hp : p.Prime) : localMass p Set.univ = 1 := by
  classical
  have h1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hr : (p:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ h1
  simp only [localMass,Set.mem_univ,if_true,tsum_mul_left,
    (hasSum_geometric_of_lt_one (by positivity) hr).tsum_eq]
  exact mul_inv_cancel₀ (by linarith)

noncomputable def classMean {ι : Type*} [Fintype ι] (p : ℕ) (label : ℕ → ι) (F : ι → ℝ) : ℝ :=
  ∑ i, localMass p {e | label e = i} * F i

theorem classMean_const {ι : Type*} [Fintype ι] (p : ℕ) (hp : p.Prime) (v : ι) (F : ι → ℝ) :
    classMean p (fun _ => v) F = F v := by
  classical
  unfold classMean
  rw [Finset.sum_eq_single v]
  · simp [local_total _ hp]
  · intro i _ hi
    simp [Ne.symm hi,localMass]
  · simp

theorem classMean_step {ι : Type*} [Fintype ι] (p : ℕ) (hp : p.Prime) (L : ℕ → ι) (F : ι → ℝ) :
    classMean p L F = (1-1/(p:ℝ))*F (L 0) +
      (1/(p:ℝ))*classMean p (fun e => L (e+1)) F := by
  classical
  unfold classMean
  conv_lhs => arg 2; intro i; rw [local_succ p hp]
  simp only [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum,Set.mem_setOf_eq,one_div]
  congr 1
  rw [Finset.sum_eq_single (L 0)]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

end UnitaryDensity

namespace UnitaryDensity
open Filter Topology InfinitaryDensity

def runLabels {ι S : Type*} (label : ℕ → ℕ → ι) (next : ℕ → ι → S → S) (n : ℕ) :
    List ℕ → S → S
  | [], x => x
  | p::ps,x => runLabels label next n ps (next p (label p (n.factorization p)) x)

noncomputable def modelLabels {ι S : Type*} [Fintype ι] (label : ℕ → ℕ → ι)
    (next : ℕ → ι → S → S) (finish : S → Bool) : List ℕ → S → ℝ
  | [],x => if finish x then 1 else 0
  | p::ps,x => ∑ i : ι, localMass p {v | label p v = i} *
      modelLabels label next finish ps (next p i x)

open Classical in
theorem runLabels_density {ι S : Type*} [Fintype ι] [DecidableEq ι] (label : ℕ → ℕ → ι)
    (next : ℕ → ι → S → S) (finish : S → Bool) (ps : List ℕ)
    (hd : ps.Nodup) (hp : ∀ p ∈ ps, Nat.Prime p)
    (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (hdis : ∀ p ∈ ps, p ∉ s)
    (A : ℕ → Set ℕ) (x : S) :
    Tendsto (fun N => (((exponentEvent N 1 s A).filter (fun n =>
      finish (runLabels label next n ps x))).card:ℝ)/N) atTop
      (𝓝 ((∏ p ∈ s, localMass p (A p))*modelLabels label next finish ps x)) := by
  classical
  induction ps generalizing s A x with
  | nil =>
    cases he : finish x with
    | false => simpa [runLabels,modelLabels,he] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
    | true =>
      simpa [runLabels,modelLabels,he] using
        (exponentEvent_density s A hs (m:=1) (by decide) (by simp))
  | cons p ps ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hd
    have hps := hdis p (by simp)
    have hprime := hp p (by simp)
    let C (i : ι) (q : ℕ) : Set ℕ := if q=p then {v | label p v=i} else A q
    let child (N : ℕ) (i : ι) := (exponentEvent N 1 (insert p s) (C i)).filter
      (fun n => finish (runLabels label next n ps (next p i x)))
    have hchild (i : ι) := ih hnd (fun q h => hp q (by simp [h])) (insert p s)
      (by intro q h; rcases Finset.mem_insert.mp h with rfl|h; exact hprime; exact hs q h)
      (by intro q h hq; rcases Finset.mem_insert.mp hq with rfl|h'; exact hnot h; exact hdis q (by simp [h]) h')
      (C i) (next p i x)
    have hw (i : ι) : (∏ q ∈ insert p s, localMass q (C i q)) =
        localMass p {v | label p v=i} * ∏ q ∈ s, localMass q (A q) := by
      rw [Finset.prod_insert hps]
      simp only [C,if_pos rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      simp [show q≠p by rintro rfl; exact hps hq]
    have hsum := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hchild i)
    simp_rw [hw] at hsum
    have hlim : (∑ i : ι, (localMass p {v | label p v=i} * ∏ q ∈ s, localMass q (A q)) *
        modelLabels label next finish ps (next p i x)) =
        (∏ q ∈ s, localMass q (A q))*modelLabels label next finish (p::ps) x := by
      rw [modelLabels,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros; ring
    rw [hlim] at hsum
    apply hsum.congr
    intro N
    let E := (exponentEvent N 1 s A).filter (fun n => finish (runLabels label next n (p::ps) x))
    let f (n : ℕ) := label p (n.factorization p)
    have hfib (i : ι) : E.filter (fun n => f n=i) = child N i := by
      ext n
      simp only [E,f,child,exponentEvent,Finset.mem_filter,one_dvd,true_and,runLabels,
        Finset.forall_mem_insert]
      constructor
      · rintro ⟨⟨⟨hi,ha⟩,hb⟩,he⟩
        exact ⟨⟨hi,by simp [C,he],fun q hq => by simpa [C,show q≠p by rintro rfl; exact hps hq] using ha q hq⟩,he ▸ hb⟩
      · rintro ⟨⟨hi,hp',ha⟩,hb⟩
        have he : label p (n.factorization p)=i := by simpa [C] using hp'
        exact ⟨⟨⟨hi,fun q hq => by simpa [C,show q≠p by rintro rfl; exact hps hq] using ha q hq⟩,he ▸ hb⟩,he⟩
    change (∑ i : ι, ((child N i).card:ℝ)/N) = (E.card:ℝ)/N
    rw [Finset.card_eq_sum_card_fiberwise (f:=f) (t:=Finset.univ) (fun _ _ => Finset.mem_univ _),Nat.cast_sum,Finset.sum_div]
    simp_rw [hfib]

end UnitaryDensity

namespace UnitaryDensity
open UnitaryGrid

def powerTag (b t : ℕ) : Fin (b+2) := ⟨min (b+1) t,by omega⟩

private theorem tail_advance (up : Bool) {b t j : ℕ} (hb : 1≤b)
    (hj : 0<j) (hjb : j≤b) (ht : b<t) :
    UnitaryGrid.advance up b j t = min b (j + if up then 1 else 0) := by
  have hn : t ≠ 1 := by omega
  have he : j+t-1=t+(j-1) := by omega
  cases up
  · simp [UnitaryGrid.advance,hn,Nat.div_eq_of_lt (by omega : j<t)]
  · simp [UnitaryGrid.advance,hn,he,Nat.add_div_left _ (by omega : 0<t),
      Nat.div_eq_of_lt (by omega : j-1<t)]
    <;> omega

theorem advance_tag (up : Bool) {b j t : ℕ} (hb : 1≤b) (hj : 0<j) (hjb : j≤b) :
    UnitaryGrid.advance up b j (powerTag b t).val = UnitaryGrid.advance up b j t := by
  by_cases h : t ≤ b+1
  · simp [powerTag,min_eq_right h]
  · have he : (powerTag b t).val = b+1 := min_eq_left (by omega)
    rw [he,tail_advance up hb hj hjb (by omega : b<b+1),tail_advance up hb hj hjb (by omega : b<t)]

theorem stays (up : Bool) {b j t : ℕ} (hj : j≤b) :
    j ≤ UnitaryGrid.advance up b j t ∧ UnitaryGrid.advance up b j t ≤ b := by
  unfold UnitaryGrid.advance
  split <;> simp [hj]

theorem packed_step_sound (up : Bool) {b s p j : ℕ} (hp : p.Prime) (hs : 0<s)
    (hj : s ≤ j) (hb : j ≤ b) (row : ℕ → ℕ) (F : ℕ → ℝ)
    (hrow : ∀ k, s≤k → k≤b → (row k:ℝ) ≤ UnitaryPacked.mass * F k)
    (fuel t : ℕ) (ht : 0<t) (hreach : b < p^fuel*t) :
    ((UnitaryPacked.scoreStep up b p row j fuel t):ℝ) ≤ UnitaryPacked.mass *
      classMean p (fun e => powerTag b (t*p^e))
        (fun v => F (UnitaryGrid.advance up b j v.val)) := by
  let finish (v : Fin (b+2)) := F (UnitaryGrid.advance up b j v.val)
  have overflow (t : ℕ) (h : b<t) : classMean p (fun e => powerTag b (t*p^e)) finish =
      F (min b (j+if up then 1 else 0)) := by
    have H : (fun e => powerTag b (t*p^e)) = fun _ : ℕ => powerTag b (b+1) := by
      funext e; apply Fin.ext
      have htp := Nat.le_mul_of_pos_right t (pow_pos hp.pos e)
      simp [powerTag,min_eq_left (by omega : b+1 ≤ t*p^e)]
    rw [H,classMean_const p hp]
    simp only [finish,powerTag,min_self]
    rw [tail_advance up (by omega) (by omega) hb (by omega : b<b+1)]
  have hov (t : ℕ) (h : b<t) : (row (min b (j+if up then 1 else 0)):ℝ) ≤
      UnitaryPacked.mass * classMean p (fun e => powerTag b (t*p^e)) finish := by
    rw [overflow _ h]
    apply hrow
    · exact le_min (by omega) (by omega)
    · exact min_le_left _ _
  change _ ≤ UnitaryPacked.mass * classMean p _ finish
  induction fuel generalizing t with
  | zero => exact hov _ (by simpa using hreach)
  | succ fuel ih =>
    rw [UnitaryPacked.scoreStep]
    split
    · exact hov _ (by assumption)
    · let k := UnitaryGrid.advance up b j t
      have hk := stays (t:=t) up hb
      have hA := hrow k (hj.trans hk.1) hk.2
      have hB := ih (p*t) (Nat.mul_pos hp.pos ht) (by simpa [pow_succ,Nat.mul_assoc] using hreach)
      have H := conditional_round_down hp.pos hA hB
      rw [classMean_step p hp]
      simp only [pow_zero,mul_one]
      have he : (fun e : ℕ => powerTag b (t*p^(e+1))) = fun e => powerTag b ((p*t)*p^e) := by
        funext e; rw [pow_succ]; congr 1; ring
      rw [he]
      have htag : (powerTag b t).val = t := min_eq_right (by omega)
      have hadd : j+(t-1) = j+t-1 := by omega
      cases up <;> simpa [finish,k,htag,UnitaryGrid.advance,hadd] using H

end UnitaryDensity

namespace UnitaryDensity

def primeList (B : ℕ) : List ℕ := (List.range (B+1)).filter Nat.Prime

def finalTest (up : Bool) (b j : ℕ) : Bool :=
  if up then decide (j < b) else decide (j = b)

noncomputable def rowModel (up : Bool) (s : ℕ) (ps : List ℕ) (j : ℕ) : ℝ := by
  classical
  exact modelLabels (fun p e => powerTag (UnitaryPacked.cap up s) (p^e))
    (fun _ tag k => UnitaryGrid.advance up (UnitaryPacked.cap up s) k tag.val)
    (finalTest up (UnitaryPacked.cap up s)) ps j

def gridRows (up : Bool) (s : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldr (UnitaryPacked.advance up s) (UnitaryPacked.terminal up s)

theorem rows_sound (up : Bool) (s : ℕ) (hs : 0<s) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (j : ℕ) (hj : s ≤ j) (hb : j ≤ UnitaryPacked.cap up s) :
    (UnitaryPacked.atScore (gridRows up s ps) s j : ℝ) ≤ UnitaryPacked.mass * rowModel up s ps j := by
  induction ps generalizing j with
  | nil =>
    change (UnitaryPacked.atScore (UnitaryPacked.terminal up s) s j : ℝ) ≤ _
    rw [UnitaryPacked.terminal_read up hj hb]
    cases up <;> simp [rowModel, modelLabels,finalTest] <;> split <;> simp_all
  | cons p ps ih =>
    let b := UnitaryPacked.cap up s
    let row := UnitaryPacked.atScore (gridRows up s ps) s
    have hpr := hp p (by simp)
    have hreach : b < p^(b.log2+1)*1 := by
      have H := Nat.lt_pow_succ_log_self (by decide : 1<2) b
      rw [← Nat.log2_eq_log_two] at H
      simpa using H.trans_le (Nat.pow_le_pow_left hpr.two_le (b.log2+1))
    change (UnitaryPacked.atScore (UnitaryPacked.advance up s p (gridRows up s ps)) s j:ℝ) ≤ _
    rw [UnitaryPacked.advance_read up hpr.pos hj hb]
    have H := packed_step_sound up hpr hs hj hb row (rowModel up s ps)
      (fun k hk hk' => ih (fun q hq => hp q (by simp [hq])) k hk hk') (b.log2+1) 1 (by decide) hreach
    simpa [rowModel,modelLabels,b,classMean] using H

end UnitaryDensity

namespace UnitaryDensity

open OMA.S_oeis_a302993

private theorem unitary_mul_split {a b c m : ℕ}
    (hc : c ≠ 0) (hm : m ≠ 0) (hcm : c.Coprime m) (ha : a ∣ c) (hb : b ∣ m) :
    (a*b).Coprime (c*m/(a*b)) ↔ a.Coprime (c/a) ∧ b.Coprime (m/b) := by
  have ha0 : a ≠ 0 := fun h => hc (by simpa [h] using ha)
  have hb0 : b ≠ 0 := fun h => hm (by simpa [h] using hb)
  have he : c*m = (a*b)*((c/a)*(m/b)) := by
    calc
      c*m = (a*(c/a))*(b*(m/b)) := by rw [Nat.mul_div_cancel' ha,Nat.mul_div_cancel' hb]
      _ = _ := by ring
  have hd : c*m/(a*b) = (c/a)*(m/b) := by
    conv_lhs => rw [he]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0))
  have h₁ := Nat.Coprime.of_dvd ha (Nat.div_dvd_of_dvd hb) hcm
  have h₂ := Nat.Coprime.of_dvd hb (Nat.div_dvd_of_dvd ha) hcm.symm
  rw [hd,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  tauto

private def unitaryTerm (c d : ℕ) : ℕ := if d.Coprime (c/d) then d else 0

private theorem usigma_sum (c : ℕ) : usigma c = ∑ d∈c.divisors, unitaryTerm c d := by
  simp [usigma, Finset.sum_filter,unitaryTerm]

theorem usigma_mul {c m : ℕ} (hcm : c.Coprime m) :
    usigma (c*m) = usigma c * usigma m := by
  by_cases hc : c=0
  · simp [hc,usigma]
  by_cases hm : m=0
  · simp [hm,usigma]
  rw [usigma_sum,hcm.divisors_mul,Finset.sum_map]
  change (∑ x ∈ (c.divisors ×ˢ m.divisors).attach, unitaryTerm (c*m) (x.val.1*x.val.2)) = _
  rw [Finset.sum_attach _ (fun x : ℕ×ℕ => unitaryTerm (c*m) (x.1*x.2)),Finset.sum_product,
      usigma_sum,usigma_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have h := unitary_mul_split hc hm hcm (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp hb).1
  change unitaryTerm (c*m) (a*b) = unitaryTerm c a * unitaryTerm m b
  unfold unitaryTerm
  split_ifs <;> simp_all

theorem usigma_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    usigma (p^e) = 1+p^e := by
  rw [usigma_sum,Nat.sum_divisors_prime_pow hp,Finset.sum_range_succ]
  have hlast : unitaryTerm (p^e) (p^e) = p^e := by
    simp [unitaryTerm,Nat.pow_pos hp.pos]
  rw [hlast]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [unitaryTerm]
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    have hc : ¬ (p^j).Coprime (p^(e-j)) := by
      rw [Nat.coprime_pow_left_iff (by omega),Nat.coprime_pow_right_iff (by omega)]
      simp [hp.ne_one]
    simp [unitaryTerm,Nat.pow_div (by omega : j ≤ e) hp.pos,hc]
  · simp [he]

theorem usigma_eq_prod {n : ℕ} (hn : n ≠ 0) :
    usigma n = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization usigma (fun _ _ h => usigma_mul h) (by decide) hn]
  apply Finset.prod_congr n.support_factorization
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  exact usigma_prime_pow h (h.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))

/-- Multiplication by a coprime squarefree integer multiplies the unitary
divisor sum in the registered A302993 statement by its ordinary divisor sum. -/
theorem usigma_mul_squarefree {c m : ℕ} (hcm : c.Coprime m) (hm : Squarefree m) :
    usigma (c*m) = usigma c * ArithmeticFunction.sigma 1 m := by
  by_cases hc : c=0
  · simp [hc,usigma]
  rw [usigma_sum,hcm.divisors_mul,Finset.sum_map]
  change (∑ x ∈ (c.divisors ×ˢ m.divisors).attach, unitaryTerm (c*m) (x.val.1*x.val.2)) = _
  rw [Finset.sum_attach _ (fun x : ℕ×ℕ => unitaryTerm (c*m) (x.1*x.2)),Finset.sum_product,
      usigma_sum,ArithmeticFunction.sigma_one_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hbd := (Nat.mem_divisors.mp hb).1
  have hunit : b.Coprime (m/b) := Nat.coprime_of_squarefree_mul (by simpa [Nat.mul_div_cancel' hbd] using hm)
  have h := unitary_mul_split hc hm.ne_zero hcm (Nat.mem_divisors.mp ha).1 hbd
  unfold unitaryTerm
  by_cases hu : a.Coprime (c/a)
  · rw [if_pos (h.mpr ⟨hu,hunit⟩),if_pos hu]
  · rw [if_neg (fun hh => hu (h.mp hh).1),if_neg hu,zero_mul]

theorem sigma_squarefree {m : ℕ} (hm : Squarefree m) :
    ArithmeticFunction.sigma 1 m = ∏ p∈m.primeFactors, (p+1) := by
  rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors hm.ne_zero]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hm (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
  simp [Finset.sum_range_succ,add_comm]

/-- The normalized multiplier in the density argument is a product indexed by primes. -/
theorem usigma_ratio_mul_squarefree {c m : ℕ} (hcm : c.Coprime m) (hm : Squarefree m) :
    (usigma (c*m) : ℝ)/(c*m) =
      ((usigma c:ℝ)/c) * ∏ p∈m.primeFactors, (1+1/(p:ℝ)) := by
  rw [usigma_mul_squarefree hcm hm,sigma_squarefree hm]
  push_cast
  rw [show (usigma c:ℝ)*(∏ p∈m.primeFactors, ((p:ℝ)+1))/(c*m) =
      ((usigma c:ℝ)/c)*((∏ p∈m.primeFactors, ((p:ℝ)+1))/m) by ring]
  congr 1
  have hp : (m:ℝ)=∏ p∈m.primeFactors, (p:ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.prod_primeFactors_of_squarefree hm).symm
  conv_lhs => rw [hp]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp

end UnitaryDensity

namespace InfinitaryDensity

/-- The same predicate as the registered A307820 statement. -/
def infDiv (d k : ℕ) : Prop :=
  d ∣ k ∧ ∀ p : ℕ, (d.factorization p &&& k.factorization p) = d.factorization p

/-- The sum in the registered A307820 statement. -/
noncomputable def sigmaInf (k : ℕ) : ℕ := by
  classical exact ∑ d ∈ k.divisors.filter (fun d => infDiv d k), d

def bitSet (n : ℕ) : Finset ℕ := n.bitIndices.toFinset

def bitValue (s : Finset ℕ) : ℕ := ∑ j ∈ s, 2 ^ j

@[simp] theorem bitValue_bitSet (n : ℕ) : bitValue (bitSet n) = n := by
  simp [bitValue, bitSet, List.sum_toFinset _ Nat.bitIndices_nodup]

@[simp] theorem bitSet_bitValue (s : Finset ℕ) : bitSet (bitValue s) = s := by
  have hs : bitValue s = (s.sort.map (fun i => 2 ^ i)).sum := by
    simpa [bitValue] using List.sum_toFinset (fun i : ℕ => 2 ^ i) (s.sort_nodup (· ≤ ·))
  rw [hs, bitSet, Nat.bitIndices_sum_map_two_pow s.sortedLT_sort]
  simp

theorem and_eq_iff_bitSet_subset (a b : ℕ) : a &&& b = a ↔ bitSet a ⊆ bitSet b := by
  constructor
  · intro h i hi
    have hab := congrArg (fun n : ℕ => n.testBit i) h
    simp only [Nat.testBit_and] at hab
    simp only [bitSet, List.mem_toFinset, Nat.mem_bitIndices] at hi ⊢
    simp [hi] at hab
    exact hab
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : a.testBit i = true
    · have hb := h (x := i) (by simpa [bitSet] using hi)
      simpa [bitSet, hi] using hb
    · simp [Bool.eq_false_iff.mpr hi]

theorem infDiv_prime_pow {p i e : ℕ} (hp : p.Prime) (hi : i ≤ e) :
    infDiv (p ^ i) (p ^ e) ↔ i &&& e = i := by
  constructor
  · rintro ⟨_, h⟩
    simpa [hp.factorization_pow] using h p
  · intro h
    refine ⟨pow_dvd_pow p hi, fun q => ?_⟩
    by_cases he : q = p
    · subst q
      simpa [hp.factorization_pow] using h
    · simp [hp.factorization_pow, Ne.symm he]

theorem sigmaInf_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigmaInf (p ^ e) = ∏ j ∈ bitSet e, (1 + p ^ (2 ^ j)) := by
  classical
  rw [sigmaInf, Finset.sum_filter, Nat.sum_divisors_prime_pow hp, Finset.prod_one_add]
  calc
    _ = ∑ i ∈ (Finset.range (e+1)).filter (fun i => i &&& e = i), p ^ i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      rw [infDiv_prime_pow hp (by simpa using hi)]
      split_ifs <;> rfl
    _ = _ := by
      apply Finset.sum_bij (fun i _ => bitSet i)
      · intro i hi
        exact Finset.mem_powerset.mpr ((and_eq_iff_bitSet_subset i e).mp (Finset.mem_filter.mp hi).2)
      · intro a ha b hb h
        simpa using congrArg bitValue h
      · intro s hs
        have h : bitValue s &&& e = bitValue s :=
          (and_eq_iff_bitSet_subset _ _).mpr (by simpa using Finset.mem_powerset.mp hs)
        exact ⟨bitValue s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
          have := Nat.and_le_right (n := bitValue s) (m := e); omega), h⟩, by simp⟩
      · intro i hi
        rw [Finset.prod_pow_eq_pow_sum]
        exact congrArg (fun j => p ^ j) (bitValue_bitSet i).symm


/-- On relatively prime factors the registered divisor predicate separates. -/
theorem infDiv_mul_iff {a b m n : ℕ} (hmn : m.Coprime n) (hm : m ≠ 0) (hn : n ≠ 0)
    (ha : a ∣ m) (hb : b ∣ n) :
    infDiv (a*b) (m*n) ↔ infDiv a m ∧ infDiv b n := by
  have ha0 : a ≠ 0 := fun he => hm (by simpa [he] using ha)
  have hb0 : b ≠ 0 := fun he => hn (by simpa [he] using hb)
  have atFactor (q : ℕ) :
      ((a*b).factorization q &&& (m*n).factorization q = (a*b).factorization q) ↔
      (a.factorization q &&& m.factorization q = a.factorization q) ∧
      (b.factorization q &&& n.factorization q = b.factorization q) := by
    rw [Nat.factorization_mul ha0 hb0, Nat.factorization_mul hm hn]
    simp only [Finsupp.add_apply]
    by_cases hq : q.Prime
    · have disj : ¬ q ∣ m ∨ ¬ q ∣ n := by
        by_contra! h
        have hg := Nat.dvd_gcd h.1 h.2
        rw [hmn.gcd_eq_one, Nat.dvd_one] at hg
        exact hq.ne_one hg
      rcases disj with h | h
      · have h' : ¬ q ∣ a := fun hh => h (hh.trans ha)
        simp [Nat.factorization_eq_zero_of_not_dvd h, Nat.factorization_eq_zero_of_not_dvd h']
      · have h' : ¬ q ∣ b := fun hh => h (hh.trans hb)
        simp [Nat.factorization_eq_zero_of_not_dvd h, Nat.factorization_eq_zero_of_not_dvd h']
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  simp only [infDiv, Nat.mul_dvd_mul ha hb, ha, hb, true_and]
  exact ⟨fun h => ⟨fun q => ((atFactor q).mp (h q)).1, fun q => ((atFactor q).mp (h q)).2⟩,
         fun h q => (atFactor q).mpr ⟨h.1 q, h.2 q⟩⟩

noncomputable def infDivWeight (m d : ℕ) : ℕ := by
  classical exact if infDiv d m then d else 0

theorem sigmaInf_eq_sum (m : ℕ) : sigmaInf m = ∑ d ∈ m.divisors, infDivWeight m d := by
  classical simp only [sigmaInf, Finset.sum_filter, infDivWeight]

theorem sigmaInf_mul {m n : ℕ} (h : m.Coprime n) :
    sigmaInf (m*n) = sigmaInf m * sigmaInf n := by
  classical
  by_cases hm : m = 0
  · simp [hm, sigmaInf]
  by_cases hn : n = 0
  · simp [hn, sigmaInf]
  rw [sigmaInf_eq_sum, h.divisors_mul, Finset.sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    infDivWeight (m*n) (x.val.1*x.val.2)) = _
  rw [Finset.sum_attach _ (fun x : ℕ × ℕ => infDivWeight (m*n) (x.1*x.2)), Finset.sum_product, sigmaInf_eq_sum, sigmaInf_eq_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hab := infDiv_mul_iff h hm hn (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp hb).1
  by_cases h₁ : infDiv a m <;> by_cases h₂ : infDiv b n <;>
    simp [infDivWeight, hab, h₁, h₂]


theorem sigmaInf_eq_prod {n : ℕ} (hn : n ≠ 0) :
    sigmaInf n = ∏ p ∈ n.primeFactors, ∏ j ∈ bitSet (n.factorization p), (1 + p ^ (2 ^ j)) := by
  rw [Nat.multiplicative_factorization sigmaInf (fun _ _ h => sigmaInf_mul h)
      (by simpa [bitSet] using sigmaInf_prime_pow Nat.prime_two 0) hn]
  exact Finset.prod_congr n.support_factorization (fun p hp =>
    sigmaInf_prime_pow (Nat.prime_of_mem_primeFactors hp) _)

theorem nat_eq_prod_bits {n : ℕ} (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, ∏ j ∈ bitSet (n.factorization p), p ^ (2 ^ j) := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (fun i => p ^ i) (bitValue_bitSet _).symm

theorem sigmaInf_ratio_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (sigmaInf n : ℝ) / n = ∏ p ∈ n.primeFactors, ∏ j ∈ bitSet (n.factorization p),
        (1 + 1 / (p : ℝ) ^ (2 ^ j)) := by
  rw [sigmaInf_eq_prod hn]
  conv_lhs => enter [2]; rw [nat_eq_prod_bits hn]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have h : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp
  ring

theorem log_sigmaInf_ratio {n : ℕ} (hn : n ≠ 0) :
    Real.log ((sigmaInf n : ℝ) / n) =
      ∑ p ∈ n.primeFactors, ∑ j ∈ bitSet (n.factorization p),
        Real.log (1 + 1 / (p : ℝ) ^ (2 ^ j)) := by
  rw [sigmaInf_ratio_eq_prod hn, Real.log_prod (fun p hp => ?_)]
  · apply Finset.sum_congr rfl
    intro p hp
    exact Real.log_prod (fun j hj => by positivity)
  · exact Finset.prod_ne_zero_iff.mpr (fun j hj => by positivity)

end InfinitaryDensity

namespace InfinitaryDensity

private theorem exp_chord {x : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x - 1 ≤ (Real.exp 1 - 1) * x := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr h1) hx (show 1-x+x=1 by ring)
  simp [smul_eq_mul] at h
  linarith

/-- Product of exponential moments for independent Bernoulli contributions of size at most one. -/
theorem bernoulliMoment {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1)
    (hm : (∑ i ∈ s, p i * x i) ≤ 1) :
    (∏ i ∈ s, (1 + p i * (Real.exp (x i) - 1))) ≤ Real.exp (Real.exp 1 - 1) := by
  let c := Real.exp 1 - 1
  have hc : 0 ≤ c := by dsimp [c]; linarith [Real.exp_one_gt_two]
  calc
    _ ≤ ∏ i ∈ s, Real.exp (c * (p i * x i)) := by
      apply Finset.prod_le_prod
      · intro i hi
        have := Real.one_le_exp (hx i hi).1
        exact add_nonneg zero_le_one (mul_nonneg (hp i hi) (sub_nonneg.mpr this))
      · intro i hi
        have a := mul_le_mul_of_nonneg_left (exp_chord (hx i hi).1 (hx i hi).2) (hp i hi)
        calc
          _ ≤ c * (p i * x i) + 1 := by dsimp [c]; linarith
          _ ≤ _ := Real.add_one_le_exp _
    _ = Real.exp (c * ∑ i ∈ s, p i * x i) := by rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (by simpa [c] using mul_le_mul_of_nonneg_left hm hc)

/-- The exponential Markov bound used for the omitted factors is below two parts per million. -/
theorem tailException : Real.exp (Real.exp 1 - 16) < 1 / 500000 := by
  have ha : (2.7 : ℝ)^13 ≤ (Real.exp 1)^13 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hb : (1.25 : ℝ) ≤ Real.exp (1/4) := by linarith [Real.add_one_le_exp (1/4)]
  have h : (500000 : ℝ) < Real.exp (16 - Real.exp 1) := by
    calc
      _ < (2.7 : ℝ)^13 * 1.25 := by norm_num
      _ ≤ Real.exp 1 ^ 13 * Real.exp (1/4) := mul_le_mul ha hb (by norm_num) (by positivity)
      _ = Real.exp (13 + 1/4) := by rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9])
  rw [show Real.exp 1 - 16 = -(16 - Real.exp 1) by ring, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h

private theorem reciprocal_sum (B n : ℕ) (hB : 0 < B) :
    (∑ r ∈ Finset.Ico B (B+n), (1 : ℝ) / ((r : ℝ) * (r+1))) =
      1 / (B : ℝ) - 1 / (B+n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    push_cast
    have h : (0 : ℝ) < B + n := by positivity
    field_simp
    ring

/-- Uniform exponential moment bound for every finite selection of omitted prime-power bits. -/
theorem tailProduct (B n : ℕ) (hB : 0 < B) (s : Finset ℕ) (hs : s ⊆ Finset.Ico B (B+n)) :
    (∏ r ∈ s, (1 + (1 / ((r : ℝ)+1)) * (Real.exp (B * Real.log (1 + 1 / (r : ℝ))) - 1))) ≤
        Real.exp (Real.exp 1 - 1) := by
  have bounds {r : ℕ} (hr : r ∈ s) :
      0 ≤ (B : ℝ) * Real.log (1 + 1 / (r : ℝ)) ∧
      (B : ℝ) * Real.log (1 + 1 / (r : ℝ)) ≤ B / (r : ℝ) := by
    have hr0 : 0 < r := lt_of_lt_of_le hB (Finset.mem_Ico.mp (hs hr)).1
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1+1/(r : ℝ) by positivity)
    constructor
    · exact mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa using hlog) (by positivity)
  apply bernoulliMoment
  · intros; positivity
  · intro r hr
    refine ⟨(bounds hr).1, (bounds hr).2.trans ?_⟩
    have hr0 := lt_of_lt_of_le hB (Finset.mem_Ico.mp (hs hr)).1
    apply (div_le_one (by exact_mod_cast hr0)).mpr
    exact_mod_cast (Finset.mem_Ico.mp (hs hr)).1
  · calc
      _ ≤ ∑ r ∈ s, ((B : ℝ) * (1 / ((r : ℝ)*(r+1)))) := by
        apply Finset.sum_le_sum
        intro r hr
        have h := mul_le_mul_of_nonneg_left (bounds hr).2 (show 0 ≤ 1 / ((r : ℝ)+1) by positivity)
        convert h using 1
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ ∑ r ∈ Finset.Ico B (B+n), ((B : ℝ) * (1 / ((r : ℝ)*(r+1)))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
      _ ≤ 1 := by
        rw [← Finset.mul_sum, reciprocal_sum B n hB, mul_sub]
        have h0 : (B : ℝ) ≠ 0 := by positivity
        simp [h0]
        positivity

/-- Empirical total beyond B over integers 1 through N. A retained bit of weight r
requires r to divide the sampled integer. The bound is uniform in the upper cutoff. -/
theorem empiricalTail (B M N : ℕ) (hB : 0 < B) (active : ℕ → ℕ → Prop)
    [DecidableRel active] (hd : ∀ k r, active k r → r ∣ k) :
    (∑ k ∈ Finset.Ioc 0 N, ∑ j ∈ Finset.Ico B (B+M),
      if active k (j+1) then Real.log (1 + 1 / ((j : ℝ)+1)) else 0) ≤ N / (B : ℝ) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.Ico B (B+M), (N : ℝ) * (1 / ((j : ℝ)*(j+1))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj0 : (0 : ℝ) < j := by exact_mod_cast lt_of_lt_of_le hB (Finset.mem_Ico.mp hj).1
      let x := (j : ℝ)+1
      have hx : 0 < x := by dsimp [x]; positivity
      have hw : Real.log (1+1/x) ≤ 1/x := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1+1/x by positivity)
        linarith
      have hc : ((N / (j+1) : ℕ) : ℝ) * x ≤ N := by
        dsimp [x]
        exact_mod_cast Nat.div_mul_le_self N (j+1)
      calc
        _ ≤ ∑ k ∈ Finset.Ioc 0 N, (if (j+1) ∣ k then 1/x else 0) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases ha : active k (j+1)
          · simpa [ha, hd k (j+1) ha] using hw
          · simp only [if_neg ha]
            split <;> positivity
        _ = ((N / (j+1) : ℕ) : ℝ) * (1/x) := by
          rw [← Finset.sum_filter]
          simp [Nat.Ioc_filter_dvd_card_eq_div]
        _ ≤ _ := by
          have hcast : 0 ≤ ((N / (j+1) : ℕ) : ℝ) := by positivity
          dsimp [x] at *
          field_simp
          nlinarith
    _ ≤ _ := by
      rw [← Finset.mul_sum, reciprocal_sum B M hB, mul_sub, mul_one_div]
      have hpos : 0 ≤ (N : ℝ) * (1 / (B+M : ℕ)) := by positivity
      linarith

/-- Outlier count for the empirical truncation, in the form used to pass from
finite prime-power observations to a limiting abundance frequency. -/
theorem empiricalTailCount (B M N : ℕ) (hB : 0 < B) (active : ℕ → ℕ → Prop)
    [DecidableRel active] (hd : ∀ k r, active k r → r ∣ k) (η : ℝ) (hη : 0 < η) :
    let T := fun k : ℕ => ∑ j ∈ Finset.Ico B (B+M),
      if active k (j+1) then Real.log (1 + 1 / ((j : ℝ)+1)) else 0
    (((Finset.Ioc 0 N).filter (fun k => η ≤ T k)).card : ℝ) / N ≤ 1 / ((B : ℝ) * η) := by
  classical
  intro T
  let I := Finset.Ioc 0 N
  let A := I.filter (fun k => η ≤ T k)
  have hT (k : ℕ) : 0 ≤ T k := by
    dsimp [T]
    apply Finset.sum_nonneg
    intro j hj
    split
    · exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    · exact le_rfl
  have hsum : (A.card : ℝ)*η ≤ (N : ℝ)/B := calc
    _ = ∑ _k ∈ A, η := by simp
    _ ≤ ∑ k ∈ A, T k := Finset.sum_le_sum (fun k hk => (Finset.mem_filter.mp hk).2)
    _ ≤ ∑ k ∈ I, T k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hT k)
    _ ≤ _ := empiricalTail B M N hB active hd
  change (A.card : ℝ) / N ≤ _
  by_cases hz : N = 0
  · rw [hz]
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    field_simp at hsum ⊢
    linarith

end InfinitaryDensity

namespace InfinitaryDensity

open Filter Topology

def bitPrimes (B : ℕ) := (Finset.range (B+1)).filter Nat.Prime

def bitPower (c : ℕ × ℕ) : ℕ := c.1 ^ (2 ^ c.2)

def bitCoordinates (B : ℕ) : Finset (ℕ × ℕ) :=
  (bitPrimes B ×ˢ Finset.range B).filter (fun c => bitPower c ≤ B)

theorem mem_bitCoordinates {B p j : ℕ} :
    (p,j) ∈ bitCoordinates B ↔ p ∈ bitPrimes B ∧ j < B ∧ bitPower (p,j) ≤ B := by
  simp [bitCoordinates,and_assoc]

def retainedBits (B n : ℕ) :=
  (bitCoordinates B).filter fun c => (n.factorization c.1).testBit c.2

noncomputable def logWeight (c : ℕ × ℕ) : ℝ := Real.log (1 + 1 / (bitPower c : ℝ))

noncomputable def truncatedLog (B n : ℕ) : ℝ := ∑ c ∈ retainedBits B n, logWeight c

def bitWord (B : ℕ) (t : Finset (ℕ × ℕ)) (p : ℕ) : List (Option Bool) :=
  List.ofFn fun j : Fin B =>
    if (p,j.val) ∈ bitCoordinates B then some (decide ((p,j.val) ∈ t)) else none

theorem matches_bitWord (B p v : ℕ) (t : Finset (ℕ × ℕ)) :
    exponentMatches (bitWord B t p) v ↔
      ∀ j, (p,j) ∈ bitCoordinates B → v.testBit j = decide ((p,j) ∈ t) := by
  rw [exponentMatches_iff_testBit]
  constructor
  · intro h j hj
    apply h j
    have hj' := (mem_bitCoordinates.mp hj).2.1
    simp [bitWord,hj',hj]
  · intro h j b hb
    by_cases hj : j < B
    · by_cases hc : (p,j) ∈ bitCoordinates B
      · exact (h j hc).trans (by simpa [bitWord,hj,hc] using hb)
      · simp [bitWord,hj,hc] at hb
    · simp [bitWord,hj] at hb

theorem bitWord_configuration {B n : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ⊆ bitCoordinates B) :
    (∀ p ∈ bitPrimes B, exponentMatches (bitWord B t p) (n.factorization p)) ↔
      t = retainedBits B n := by
  constructor
  · intro h
    ext c
    rcases c with ⟨p,j⟩
    by_cases hc : (p,j) ∈ bitCoordinates B
    · have hv := (matches_bitWord ..).mp (h p (mem_bitCoordinates.mp hc).1) j hc
      simp [retainedBits,hc,hv]
    · simpa [retainedBits,hc] using mt (@ht (p,j)) hc
  · rintro rfl p hp
    apply (matches_bitWord ..).mpr
    intro j hj
    simp [retainedBits,hj]

noncomputable def coordinateMass (B : ℕ) (t : Finset (ℕ × ℕ)) : ℝ :=
  ∏ c ∈ bitCoordinates B, if c ∈ t then 1 / ((bitPower c : ℝ) + 1)
                              else (bitPower c : ℝ) / ((bitPower c : ℝ) + 1)

private theorem word_local {B p j : ℕ} (t : Finset (ℕ × ℕ)) (hp : p.Prime) (hj : j<B) :
    let w := bitWord B t p
    let x := (p:ℝ)⁻¹ ^ (2 ^ j)
    acceptedWeight (w.getD j none) false x + acceptedWeight (w.getD j none) true x =
      if (p,j) ∈ bitCoordinates B then
        (if (p,j) ∈ t then 1/((bitPower (p,j):ℝ)+1)
                       else (bitPower (p,j):ℝ)/((bitPower (p,j):ℝ)+1)) else 1 := by
  dsimp only
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hpow : 0 < (p:ℝ)^(2^j) := by positivity
  by_cases hc : (p,j) ∈ bitCoordinates B <;> by_cases ht : (p,j) ∈ t <;>
    simp [List.getD,bitWord,hj,hc,ht,acceptedWeight,bitPower] <;>
    field_simp

theorem coordinateMass_eq (B : ℕ) (t : Finset (ℕ × ℕ)) :
    (∏ p ∈ bitPrimes B, wordProbability (bitWord B t p) (p:ℝ)⁻¹) = coordinateMass B t := by
  unfold coordinateMass bitCoordinates
  rw [Finset.prod_filter, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro p hp
  rw [wordProbability_eq_prod]
  simp only [bitWord,List.length_ofFn]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h := word_local t (Finset.mem_filter.mp hp).2 hj'
  simpa [bitWord,mem_bitCoordinates,hp,hj'] using h

open Classical in
/-- The frequency of every event determined by the prime powers up to B converges to its
explicit product-Bernoulli mass. Apply this to a strict or non-strict log threshold. -/
theorem retainedBits_density (B : ℕ) (P : Finset (ℕ × ℕ) → Prop) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n => P (retainedBits B n))).card : ℝ)/N)
      atTop (𝓝 (∑ t ∈ (bitCoordinates B).powerset.filter P, coordinateMass B t)) := by
  classical
  let T := (bitCoordinates B).powerset.filter P
  have sub {t} (ht : t ∈ T) : t ⊆ bitCoordinates B := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
  have h := finite_binary_events_density (bitPrimes B) (fun p hp => (Finset.mem_filter.mp hp).2)
    T (bitWord B) (by
      intro t ht u hu htu n h1 h2
      exact htu (((bitWord_configuration (sub ht)).mp h1).trans ((bitWord_configuration (sub hu)).mp h2).symm))
  simp_rw [coordinateMass_eq] at h
  refine h.congr' (Filter.Eventually.of_forall fun N => ?_)
  apply congrArg (fun s : Finset ℕ => (s.card : ℝ)/N)
  ext n
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨t,ht,hw⟩
    rw [← (bitWord_configuration (sub ht)).mp hw]
    exact (Finset.mem_filter.mp ht).2
  · intro hP
    have hsub := Finset.filter_subset (fun c : ℕ × ℕ => (n.factorization c.1).testBit c.2 = true) (bitCoordinates B)
    exact ⟨retainedBits B n, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hP⟩,
      (bitWord_configuration hsub).mpr rfl⟩

open Classical in
theorem truncatedLog_threshold_density (B : ℕ) (x : ℝ) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n => x < truncatedLog B n)).card : ℝ)/N)
      atTop (𝓝 (∑ t ∈ (bitCoordinates B).powerset.filter (fun t => x < ∑ c ∈ t, logWeight c), coordinateMass B t)) :=
  retainedBits_density B (fun t => x < ∑ c ∈ t, logWeight c)

end InfinitaryDensity

namespace InfinitaryDensity

def ratio (s : Finset ℕ) : ℚ := ∏ p ∈ s, ((p + 1 : ℕ) : ℚ) / p

private lemma cross {s t : Finset ℕ} (hs : ∀ q ∈ s, 0 < q) (ht : ∀ q ∈ t, 0 < q)
    (h : ratio s = ratio t) :
    (∏ q ∈ s, (q+1)) * (∏ q ∈ t, q) = (∏ q ∈ t, (q+1)) * (∏ q ∈ s, q) := by
  unfold ratio at h
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib] at h
  have pos (u : Finset ℕ) (hu : ∀ q ∈ u, 0 < q) : (∏ q ∈ u, (q : ℚ)) ≠ 0 :=
    (Finset.prod_pos (fun q hq => by exact_mod_cast hu q hq)).ne'
  have he := (div_eq_div_iff (pos s hs) (pos t ht)).mp h
  apply Nat.cast_injective (R := ℚ)
  push_cast
  simpa only [Nat.cast_add, Nat.cast_one] using he

private lemma exclusive {p : ℕ} {s t : Finset ℕ} (hps : p ∈ s) (hpt : p ∉ t)
    (hs : ∀ q ∈ s, q.Prime ∧ Odd q ∧ q ≤ p) (ht : ∀ q ∈ t, q.Prime ∧ Odd q ∧ q ≤ p) :
    ratio s ≠ ratio t := by
  intro h
  obtain ⟨hp, ho, _⟩ := hs p hps
  have he := cross (fun q hq => (hs q hq).1.pos) (fun q hq => (ht q hq).1.pos) h
  have hd : p ∣ (∏ q ∈ s, (q+1)) * (∏ q ∈ t, q) := by
    rw [he]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hps) _
  rcases hp.dvd_mul.mp hd with ha | hb
  · obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp ha
    obtain ⟨_, hqo, hle⟩ := hs q hq
    by_cases hh : q = p
    · subst q
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp hdq)
    · have hlt : q+1 < p := by obtain ⟨_, ha⟩ := hqo; obtain ⟨_, hb⟩ := ho; omega
      exact (Nat.not_dvd_of_pos_of_lt (by omega) hlt) hdq
  · obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hb
    have heq := ((Nat.prime_dvd_prime_iff_eq hp (ht q hq).1).mp hdq)
    exact hpt (heq ▸ hq)

private lemma split_ratio (s t : Finset ℕ) :
    ratio (s \ t) * ratio (s ∩ t) = ratio s := by
  unfold ratio
  rw [← Finset.prod_union (Finset.disjoint_sdiff_inter s t), Finset.sdiff_union_inter]

theorem distinctProducts {s t : Finset ℕ}
    (hs : ∀ q ∈ s, q.Prime ∧ Odd q) (ht : ∀ q ∈ t, q.Prime ∧ Odd q)
    (he : ratio s = ratio t) : s = t := by
  classical
  by_contra hne
  let u := (s \ t) ∪ (t \ s)
  have hu : u.Nonempty := by
    by_contra h
    apply hne
    ext q
    constructor
    · intro hqs
      by_contra hqt
      exact h ⟨q, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqs,hqt⟩)⟩
    · intro hqt
      by_contra hqs
      exact h ⟨q, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hqt,hqs⟩)⟩
  let p := u.max' hu
  have hpu : p ∈ u := Finset.max'_mem _ _
  have bound {q : ℕ} (hq : q ∈ u) : q ≤ p := Finset.le_max' _ _ hq
  have left' (q) (hq : q ∈ s \ t) := And.intro (hs q (Finset.mem_sdiff.mp hq).1).1
    (And.intro (hs q (Finset.mem_sdiff.mp hq).1).2 (bound (Finset.mem_union_left _ hq)))
  have right' (q) (hq : q ∈ t \ s) := And.intro (ht q (Finset.mem_sdiff.mp hq).1).1
    (And.intro (ht q (Finset.mem_sdiff.mp hq).1).2 (bound (Finset.mem_union_right _ hq)))
  have hpos : 0 < ratio (s ∩ t) := by
    apply Finset.prod_pos
    intro q hq
    have h0 := (hs q (Finset.mem_inter.mp hq).1).1.pos
    positivity
  have he' := (split_ratio s t).trans (he.trans (split_ratio t s).symm)
  rw [Finset.inter_comm t s] at he'
  have heq := mul_right_cancel₀ hpos.ne' he'
  rcases Finset.mem_union.mp hpu with ha | hb
  · exact exclusive ha (fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp h).1) left' right' heq
  · exact exclusive hb (fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_sdiff.mp h).1) right' left' heq.symm

/-- Probability of one configuration of the independent first exponent bits. -/
noncomputable def configMass (s chosen : Finset ℕ) : ℝ :=
  ∏ p ∈ s, if p ∈ chosen then 1 / ((p : ℝ)+1) else p / ((p : ℝ)+1)

/-- At every rational ratio, the entire finite-block probability is bounded by
the probability that all first bits are absent. -/
theorem atomMass (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime ∧ Odd p) (v : ℚ) :
    (∑ t ∈ s.powerset.filter (fun t => ratio t = v), configMass s t) ≤
    ∏ p ∈ s, ((p : ℝ) / (p+1)) := by
  classical
  let f := s.powerset.filter (fun t => ratio t = v)
  change (∑ t ∈ f, configMass s t) ≤ _
  by_cases h : f.Nonempty
  · obtain ⟨a, ha⟩ := h
    have mem {b : Finset ℕ} (hb : b ∈ f) : b ⊆ s ∧ ratio b = v := by
      simpa [f] using hb
    have eq : f = {a} := by
      ext b
      constructor
      · intro hb
        have hab := distinctProducts (s := b) (t := a)
          (fun p hq => hp p ((mem hb).1 hq)) (fun p hq => hp p ((mem ha).1 hq))
          ((mem hb).2.trans (mem ha).2.symm)
        simpa using hab
      · intro hb
        exact (Finset.mem_singleton.mp hb) ▸ ha
    rw [eq, Finset.sum_singleton]
    apply Finset.prod_le_prod
    · intro p hps
      split <;> positivity
    · intro p hps
      split
      · exact div_le_div_of_nonneg_right (by exact_mod_cast (hp p hps).1.one_le) (by positivity)
      · rfl
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    positivity

private lemma finite_gap (f : Finset ℝ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ a ∈ f, ∀ b ∈ f, a ≠ b → δ ≤ |a-b| := by
  classical
  let g := ((f ×ˢ f).image (fun z => |z.1-z.2|)).filter (0 < ·)
  let h := insert 1 g
  have hn : h.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨h.min' hn, ?_, ?_⟩
  · have hm := h.min'_mem hn
    rcases Finset.mem_insert.mp hm with he | hg
    · rw [he]; norm_num
    · exact (Finset.mem_filter.mp hg).2
  · intro a ha b hb hab
    apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩,
      abs_pos.mpr (sub_ne_zero.mpr hab)⟩

/-- A single window size controls all translated thresholds for a finite odd-prime block. -/
theorem smallWindows (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime ∧ Odd p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ,
      (∑ t ∈ s.powerset.filter (fun t => Real.log (ratio t : ℝ) ∈ Set.Ico x (x+δ)),
        configMass s t) ≤ ∏ p ∈ s, ((p : ℝ)/(p+1)) := by
  classical
  let val := fun t : Finset ℕ => Real.log (ratio t : ℝ)
  let f := s.powerset.image val
  obtain ⟨δ, hδ, gap⟩ := finite_gap f
  refine ⟨δ, hδ, ?_⟩
  intro x
  let w := s.powerset.filter (fun t => val t ∈ Set.Ico x (x+δ))
  change (∑ t ∈ w, configMass s t) ≤ _
  by_cases hw : w.Nonempty
  · obtain ⟨a,ha⟩ := hw
    have sub (t) (ht : t ∈ w) : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
    have pos (t) (ht : t ∈ w) : 0 < (ratio t : ℝ) := by
      have h : 0 < ratio t := Finset.prod_pos (fun p hpt => by
        have := (hp p (sub t ht hpt)).1.pos
        positivity)
      exact_mod_cast h
    have inside (b) (hb : b ∈ w) : val b ∈ f :=
      Finset.mem_image.mpr ⟨b, (Finset.mem_filter.mp hb).1, rfl⟩
    apply le_trans _ (atomMass s hp (ratio a))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro b hb
      have he : val a = val b := by
        by_contra h
        have bound := gap _ (inside a ha) _ (inside b hb) h
        obtain ⟨ha₁,ha₂⟩ := (Finset.mem_filter.mp ha).2
        obtain ⟨hb₁,hb₂⟩ := (Finset.mem_filter.mp hb).2
        rcases le_total (val a) (val b) with hz | hz
        · rw [abs_of_nonpos (sub_nonpos.mpr hz)] at bound; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hz)] at bound; linarith
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ?_⟩
      have hrat := (Real.log_injOn_pos (pos a ha) (pos b hb) he).symm
      exact_mod_cast hrat
    · intro b _ _
      apply Finset.prod_nonneg
      intro p _
      split <;> positivity
  · rw [Finset.not_nonempty_iff_eq_empty.mp hw, Finset.sum_empty]
    positivity

end InfinitaryDensity

namespace InfinitaryDensity

open Filter Topology

def primePowerBits (B : ℕ) : Finset ℕ := (bitCoordinates B).image bitPower

noncomputable def powerLog (t : Finset ℕ) : ℝ :=
  ∑ r ∈ t, Real.log (1 + 1/(r:ℝ))

theorem bitPower_inj_prime {a b : ℕ × ℕ} (ha : a.1.Prime) (hb : b.1.Prime)
    (he : bitPower a = bitPower b) : a = b := by
  have h := ha.pow_inj' hb (by positivity : (2:ℕ)^a.2 ≠ 0) (by positivity : (2:ℕ)^b.2 ≠ 0) he
  exact Prod.ext h.1 (Nat.pow_right_injective (by decide : 2 ≤ 2) h.2)

theorem bitCoordinates_injOn (B : ℕ) : Set.InjOn bitPower (bitCoordinates B : Set (ℕ × ℕ)) := by
  intro a ha b hb he
  exact bitPower_inj_prime (Finset.mem_filter.mp (mem_bitCoordinates.mp ha).1).2
    (Finset.mem_filter.mp (mem_bitCoordinates.mp hb).1).2 he

theorem mem_bitCoordinates_prime {p j B : ℕ} :
    (p,j) ∈ bitCoordinates B ↔ Nat.Prime p ∧ p ^ (2 ^ j) ≤ B := by
  rw [mem_bitCoordinates]
  constructor
  · intro h
    exact ⟨(Finset.mem_filter.mp h.1).2,h.2.2⟩
  · rintro ⟨hp,hB⟩
    have h1 := (le_self_pow hp.one_le (by positivity : (2:ℕ)^j ≠ 0)).trans hB
    have h2 : j < p^(2^j) := calc
      j < 2^j := Nat.lt_two_pow_self
      _ < 2^(2^j) := Nat.lt_two_pow_self
      _ ≤ p^(2^j) := Nat.pow_le_pow_left hp.two_le _
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩,by omega,hB⟩

theorem mem_primePowerBits {r B : ℕ} :
    r ∈ primePowerBits B ↔ r ≤ B ∧ ∃ p j : ℕ, Nat.Prime p ∧ r = p^(2^j) := by
  constructor
  · rintro hr
    obtain ⟨⟨p,j⟩,hc,rfl⟩ := Finset.mem_image.mp hr
    have h := mem_bitCoordinates_prime.mp hc
    exact ⟨h.2,p,j,h.1,rfl⟩
  · rintro ⟨h,p,j,hp,rfl⟩
    exact Finset.mem_image.mpr ⟨(p,j),mem_bitCoordinates_prime.mpr ⟨hp,h⟩,rfl⟩

theorem coordinateMass_image {B : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ⊆ bitCoordinates B) :
    coordinateMass B t = configMass (primePowerBits B) (t.image bitPower) := by
  unfold coordinateMass configMass primePowerBits
  rw [Finset.prod_image (bitCoordinates_injOn B)]
  apply Finset.prod_congr rfl
  intro c hc
  have h : bitPower c ∈ t.image bitPower ↔ c ∈ t := by
    constructor
    · intro h
      obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
      exact (bitCoordinates_injOn B (ht ha) hc he) ▸ ha
    · exact fun hh => Finset.mem_image.mpr ⟨c,hh,rfl⟩
  simp [h]

theorem powerLog_image {B : ℕ} {t : Finset (ℕ × ℕ)} (ht : t ⊆ bitCoordinates B) :
    powerLog (t.image bitPower) = ∑ c ∈ t, logWeight c := by
  unfold powerLog logWeight
  rw [Finset.sum_image (fun _ hu _ hv => bitCoordinates_injOn B (ht hu) (ht hv))]

open Classical in
theorem primePower_event_density (B : ℕ) (P : Finset ℕ → Prop) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n => P ((retainedBits B n).image bitPower))).card : ℝ)/N)
      atTop (𝓝 (∑ t ∈ (primePowerBits B).powerset.filter P, configMass (primePowerBits B) t)) := by
  classical
  have h := retainedBits_density B (fun t => P (t.image bitPower))
  convert h using 2
  symm
  apply Finset.sum_bij (fun t _ => t.image bitPower)
  · intro t ht
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp h₁)),h₂⟩
  · intro a ha b hb he
    have ha' := Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
    apply Finset.Subset.antisymm
    · exact (Finset.image_subset_image_iff_of_injOn (bitCoordinates_injOn B) ha' hb').mp he.le
    · exact (Finset.image_subset_image_iff_of_injOn (bitCoordinates_injOn B) hb' ha').mp he.ge
  · intro u hu
    let t := (bitCoordinates B).filter (fun c => bitPower c ∈ u)
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
    have he : t.image bitPower = u := by
      ext r
      constructor
      · intro hr
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hr
        exact (Finset.mem_filter.mp hc).2
      · intro hr
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp (hsub hr)
        exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨hc,hr⟩,rfl⟩
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),he ▸ (Finset.mem_filter.mp hu).2⟩,he⟩
  · intro t ht
    exact coordinateMass_image (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1)

open Classical in
theorem truncatedLog_power_threshold_density (B : ℕ) (x : ℝ) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n => x < truncatedLog B n)).card : ℝ)/N)
      atTop (𝓝 (∑ t ∈ (primePowerBits B).powerset.filter (fun t => x < powerLog t),
        configMass (primePowerBits B) t)) := by
  have h := primePower_event_density B (fun t => x < powerLog t)
  have he (n : ℕ) : powerLog ((retainedBits B n).image bitPower) = truncatedLog B n :=
    powerLog_image (Finset.filter_subset _ _ : retainedBits B n ⊆ bitCoordinates B)
  simpa only [he] using h

end InfinitaryDensity

namespace NonunitaryDensity
open InfinitaryDensity

noncomputable def fullPrimeLog (n : ℕ) : ℝ := powerLog n.primeFactors

noncomputable def finitePrimeLog (B n : ℕ) : ℝ := powerLog (n.primeFactors.filter (· ≤ B))

theorem fullPrimeLog_sub (B n : ℕ) :
    fullPrimeLog n - finitePrimeLog B n = powerLog (n.primeFactors.filter (B < ·)) := by
  unfold fullPrimeLog finitePrimeLog powerLog
  have h := Finset.sum_filter_add_sum_filter_not n.primeFactors (fun r => r ≤ B)
    (fun r : ℕ => Real.log (1 + 1/(r:ℝ)))
  simp only [not_le] at h
  linarith

theorem finitePrimeLog_le (B n : ℕ) : finitePrimeLog B n ≤ fullPrimeLog n := by
  apply sub_nonneg.mp
  rw [fullPrimeLog_sub]
  apply Finset.sum_nonneg
  intro r _
  exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))

private theorem omitted_prime_interval {B N n : ℕ} (hn : 0<n) (hN : n≤N) :
    powerLog (n.primeFactors.filter (B < ·)) =
      ∑ j ∈ Finset.Ico B (B+N), if j+1 ∈ n.primeFactors then
        Real.log (1+1/((j:ℝ)+1)) else 0 := by
  unfold powerLog
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun r _ => r-1)
  · intro r hr
    obtain ⟨hr,hB⟩ := Finset.mem_filter.mp hr
    have hsize := (Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)).trans hN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),by simpa [show r-1+1=r by omega] using hr⟩
  · intro a ha b hb he
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    omega
  · intro j hj
    obtain ⟨hJ,ha⟩ := Finset.mem_filter.mp hj
    exact ⟨j+1,Finset.mem_filter.mpr ⟨ha,by have := (Finset.mem_Ico.mp hJ).1; omega⟩,by omega⟩
  · intro r hr
    have hB := (Finset.mem_filter.mp hr).2
    have he : ((r-1:ℕ):ℝ)+1 = r := by exact_mod_cast (show r-1+1=r by omega)
    rw [he]

open Classical in
/-- The frequency of omitted log weight at least η is uniformly at most 1/(Bη). -/
theorem primeLog_tail_frequency (B N : ℕ) (hB : 0<B) (η : ℝ) (hη : 0<η) :
    (((Finset.Ioc 0 N).filter (fun n => η ≤ fullPrimeLog n - finitePrimeLog B n)).card:ℝ)/N
      ≤ 1/((B:ℝ)*η) := by
  classical
  have h := empiricalTailCount B N N hB (fun n r => r ∈ n.primeFactors)
    (fun _ _ hr => Nat.dvd_of_mem_primeFactors hr) η hη
  convert h using 3
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro n hn
  have hI := Finset.mem_Ioc.mp hn
  rw [fullPrimeLog_sub,omitted_prime_interval hI.1 hI.2]

open Classical in
/-- The same estimate holds after restricting to squarefree integers or any
other subset of the sample, with the frequency still measured relative to N. -/
theorem restricted_primeLog_tail (B N : ℕ) (hB : 0<B) (η : ℝ) (hη : 0<η)
    (R : Finset ℕ) (hR : R ⊆ Finset.Ioc 0 N) :
    ((R.filter (fun n => η ≤ fullPrimeLog n - finitePrimeLog B n)).card:ℝ)/N ≤ 1/((B:ℝ)*η) := by
  apply le_trans _ (primeLog_tail_frequency B N hB η hη)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hR)

end NonunitaryDensity

namespace UnitaryDensity
open OMA.S_oeis_a302993 NonunitaryDensity InfinitaryDensity

noncomputable def localWeight (n p : ℕ) : ℝ :=
  Real.log (1 + 1 / ((p ^ n.factorization p : ℕ) : ℝ))

noncomputable def finiteScore (B n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (· ≤ B), localWeight n p

theorem unitaryLog_eq {n : ℕ} (hn : n ≠ 0) :
    Real.log ((usigma n : ℝ)/n) = ∑ p ∈ n.primeFactors, localWeight n p := by
  have hN : (n:ℝ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ):ℝ) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  rw [usigma_eq_prod hn,Nat.cast_prod,hN,← Finset.prod_div_distrib]
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p hp
    have hpos := (Nat.prime_of_mem_primeFactors hp).pos
    unfold localWeight
    congr 1
    push_cast
    field_simp
    <;> ring
  · intro p hp
    have hpos := (Nat.prime_of_mem_primeFactors hp).pos
    positivity

theorem omitted_log_le (B : ℕ) {n : ℕ} (hn : n ≠ 0) :
    Real.log ((usigma n:ℝ)/n) - finiteScore B n ≤ fullPrimeLog n - finitePrimeLog B n := by
  rw [unitaryLog_eq hn, fullPrimeLog_sub]
  unfold finiteScore powerLog
  have h := Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≤ B) (localWeight n)
  simp only [not_le] at h
  have hcmp : ∑ p ∈ n.primeFactors.filter (B < ·), localWeight n p ≤
      ∑ p ∈ n.primeFactors.filter (B < ·), Real.log (1+1/(p:ℝ)) := by
    apply Finset.sum_le_sum
    intro p hp
    have hm := (Finset.mem_filter.mp hp).1
    have hpr := Nat.prime_of_mem_primeFactors hm
    have he := hpr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hm)
    have hd : p ≤ p^n.factorization p := by
      simpa using Nat.pow_le_pow_right hpr.pos (show 1 ≤ n.factorization p by omega)
    unfold localWeight
    apply Real.log_le_log (by positivity)
    exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast hpr.pos : (0:ℝ)<p) (by exact_mod_cast hd : (p:ℝ) ≤ ((p^n.factorization p:ℕ):ℝ))) _
  linarith
theorem upper_proxy_or_tail (B : ℕ) {n : ℕ} (hn : 0 < n) (ha : 2*n < usigma n) :
    Real.log (199/100:ℝ) < finiteScore B n ∨
      1/200 ≤ fullPrimeLog n - finitePrimeLog B n := by
  by_cases h : Real.log (199/100:ℝ) < finiteScore B n
  · exact Or.inl h
  right
  have hr : (2:ℝ) < (usigma n:ℝ)/n := (lt_div_iff₀ (by exact_mod_cast hn)).2
    (by exact_mod_cast ha)
  have hl := Real.log_lt_log (by norm_num : (0:ℝ)<2) hr
  have hgap := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2/(199/100) by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num)] at hgap
  norm_num at hgap
  have ht := omitted_log_le B hn.ne'
  linarith

open Classical in
theorem upper_bad_frequency (N : ℕ) :
    (((Finset.Ioc 0 N).filter (fun n => 2*n < usigma n ∧
        finiteScore 40000 n ≤ Real.log (199/100:ℝ))).card:ℝ)/N ≤ 1/200 := by
  have h := primeLog_tail_frequency 40000 N (by decide) (1/200) (by norm_num)
  norm_num at h
  apply le_trans _ h
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hI,ha,hscore⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hI,(upper_proxy_or_tail 40000 (Finset.mem_Ioc.mp hI).1 ha).resolve_left
    (not_lt.mpr hscore)⟩

end UnitaryDensity

namespace UnitaryDensity
open OMA.S_oeis_a302993

theorem lower_proxy_of_extra_prime (B : ℕ) {n p : ℕ} (hn : 0<n)
    (hp : p ∈ n.primeFactors) (hpB : B<p)
    (hproxy : Real.log 2 ≤ finiteScore B n) : 2*n < usigma n := by
  have hrest : 0 < ∑ q ∈ n.primeFactors.filter (B < ·), localWeight n q := by
    apply Finset.sum_pos'
    · intro q hq
      unfold localWeight
      apply Real.log_nonneg
      exact le_add_of_nonneg_right (by positivity)
    · refine ⟨p,Finset.mem_filter.mpr ⟨hp,hpB⟩,?_⟩
      have hpos := (Nat.prime_of_mem_primeFactors hp).pos
      apply Real.log_pos
      change 1 < 1 + 1 / ((p ^ n.factorization p : ℕ) : ℝ)
      exact lt_add_of_pos_right _ (by positivity)
  have h := Finset.sum_filter_add_sum_filter_not n.primeFactors (fun q => q ≤ B) (localWeight n)
  simp only [not_le] at h
  have hlog : Real.log 2 < Real.log ((usigma n:ℝ)/n) := by
    rw [unitaryLog_eq hn.ne']
    unfold finiteScore at hproxy
    linarith
  have hpos : 0 < usigma n := by
    rw [usigma_eq_prod hn.ne']
    exact Finset.prod_pos (fun _ _ => by positivity)
  have hgt := (Real.log_lt_log_iff (by norm_num) (by positivity)).mp hlog
  exact_mod_cast (lt_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mp hgt

end UnitaryDensity

namespace UnitaryDensity
open Filter Topology InfinitaryDensity UnitaryGrid

def endScore (up : Bool) (s B n : ℕ) : ℕ :=
  let b := UnitaryPacked.cap up s
  runLabels (fun p e => powerTag b (p^e)) (fun _ tag j => advance up b j tag.val)
    n (primeList B) s

theorem endScore_replay (up : Bool) (s B n : ℕ) (hs : 0<s) (hsb : s ≤ UnitaryPacked.cap up s) :
    endScore up s B n = replay up (UnitaryPacked.cap up s)
      ((primeList B).map (fun p => p^n.factorization p)) s := by
  let b := UnitaryPacked.cap up s
  have aux (ps : List ℕ) (j : ℕ) (hj : 0<j) (hb : j≤b) :
      runLabels (fun p e => powerTag b (p^e)) (fun _ tag k => advance up b k tag.val) n ps j =
      replay up b (ps.map (fun p => p^n.factorization p)) j := by
    induction ps generalizing j with
    | nil => rfl
    | cons p ps ih =>
      simp only [runLabels,List.map_cons,replay,advance_tag up (by omega : 1≤b) hj hb]
      have h := stays (t:=p^n.factorization p) up hb
      exact ih _ (hj.trans_le h.1) h.2
  exact aux _ s hs hsb

theorem listPrimes (B : ℕ) : (primeList B).Nodup ∧ ∀ p, p ∈ primeList B ↔ p.Prime ∧ p ≤ B := by
  refine ⟨List.Nodup.filter _ List.nodup_range,?_⟩
  intro p
  simp [primeList,and_comm]

theorem finite_product_log (B n : ℕ) (hn : 0<n) :
    Real.log ((((primeList B).map (fun p => p^n.factorization p)).map factor).prod) =
      finiteScore B n := by
  let ps := primeList B
  let s := n.primeFactors.filter (· ≤ B)
  let g (p : ℕ) := factor (p^n.factorization p)
  have hmem := (listPrimes B).2
  have hsub : s ⊆ ps.toFinset := by
    intro p hp
    obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hp
    exact List.mem_toFinset.mpr ((hmem p).2 ⟨Nat.prime_of_mem_primeFactors hm,hb⟩)
  have hprod : ((ps.map (fun p => p^n.factorization p)).map factor).prod =
      ∏ p ∈ ps.toFinset, g p := by
    rw [List.map_map,List.prod_toFinset _ (listPrimes B).1]
    rfl
  rw [hprod,Real.log_prod]
  · unfold finiteScore
    change (∑ p ∈ ps.toFinset, Real.log (g p)) = ∑ p ∈ s, localWeight n p
    calc
      _ = ∑ p ∈ s, Real.log (g p) := (Finset.sum_subset hsub (by
        intro p hp hnot
        have hm := (hmem p).1 (List.mem_toFinset.mp hp)
        have hnd : ¬ p ∣ n := by
          intro h
          exact hnot (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hm.1,h,hn.ne'⟩,hm.2⟩)
        simp [g,factor,Nat.factorization_eq_zero_of_not_dvd hnd])).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        have hm := (Finset.mem_filter.mp hp).1
        have hpr := Nat.prime_of_mem_primeFactors hm
        have he := hpr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hm)
        have hpow : p^n.factorization p ≠ 1 := (one_lt_pow₀ hpr.one_lt (by omega)).ne'
        simp only [g,factor,localWeight,if_neg hpow]
  · intro p hp
    unfold g factor
    split <;> positivity

theorem pass_density (up : Bool) (s B : ℕ) :
    Tendsto (fun N => (((Finset.Ioc 0 N).filter (fun n =>
      finalTest up (UnitaryPacked.cap up s) (endScore up s B n))).card:ℝ)/N) atTop
      (𝓝 (rowModel up s (primeList B) s)) := by
  let b := UnitaryPacked.cap up s
  have h := runLabels_density (fun p e => powerTag b (p^e))
    (fun _ tag k => advance up b k tag.val) (finalTest up b) (primeList B)
    (listPrimes B).1 (fun p hm => ((listPrimes B).2 p |>.mp hm).1)
    ∅ (by simp) (by simp) (fun _ => Set.univ) s
  convert h using 1
  · funext N
    apply congrArg (fun t : Finset ℕ => (t.card:ℝ)/N)
    ext n
    rw [Finset.mem_filter,Finset.mem_filter]
    simp [exponentEvent,Finset.mem_filter,endScore,b]
  · simp [rowModel,b]

end UnitaryDensity

namespace UnitaryDensity
open UnitaryGrid

private theorem list_power_pos (B n : ℕ) : ∀ t ∈ (primeList B).map (fun p => p^n.factorization p), 0<t := by
  intro t ht
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
  exact pow_pos (((listPrimes B).2 p).mp hp).1.pos _

theorem lower_pass_log {n : ℕ} (hn : 0<n)
    (h : finalTest false (UnitaryPacked.cap false 2520) (endScore false 2520 350 n)) :
    Real.log 2 ≤ finiteScore 350 n := by
  have hb : endScore false 2520 350 n = 5040 := by simpa [finalTest,UnitaryPacked.cap] using h
  rw [endScore_replay false 2520 350 n (by decide) (by decide)] at hb
  let ts := (primeList 350).map (fun p => p^n.factorization p)
  have H := lower_replay 5040 2520 ts (list_power_pos 350 n)
  change replay false 5040 ts 2520 = 5040 at hb
  rw [hb] at H
  rw [← finite_product_log 350 n hn]
  apply Real.log_le_log (by norm_num)
  change (2:ℝ) ≤ (ts.map factor).prod
  change (5040:ℝ) ≤ 2520*(ts.map factor).prod at H
  linarith only [H]

private theorem replay_cast_le {k : ℕ} (h : k < 399) : (k : ℝ) ≤ 398 := by
  exact_mod_cast (by omega : k ≤ 398)

private theorem prod_factor_pos (ts : List ℕ) : 0 < (ts.map factor).prod := by
  apply List.prod_pos
  intro x hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  unfold factor
  split <;> positivity

private theorem upper_score_ratio {x y : ℝ} (h : 200*x ≤ y) (hy : y ≤ 398) :
    x ≤ 199/100 := by linarith

theorem upper_pass_log {n : ℕ} (hn : 0<n)
    (h : finalTest true (UnitaryPacked.cap true 200) (endScore true 200 1600 n)) :
    finiteScore 1600 n ≤ Real.log (199/100:ℝ) := by
  have hb : endScore true 200 1600 n < 399 := by simpa [finalTest,UnitaryPacked.cap] using h
  rw [endScore_replay true 200 1600 n (by decide) (by decide)] at hb
  let ts := (primeList 1600).map (fun p => p^n.factorization p)
  change replay true 399 ts 200 < 399 at hb
  have H := upper_replay 399 200 ts (list_power_pos 1600 n) (by decide) hb
  have hc : (replay true 399 ts 200 : ℝ) ≤ 398 := replay_cast_le hb
  rw [← finite_product_log 1600 n hn]
  change Real.log (ts.map factor).prod ≤ _
  exact Real.log_le_log (prod_factor_pos ts) (upper_score_ratio H hc)

end UnitaryDensity

namespace UnitaryDensity
open InfinitaryDensity

private theorem maskProduct (s : Finset ℕ) (n : ℕ) (w : ℕ → ℝ) :
    (∏ p ∈ s, if p ∣ n then w p else 0) =
      if ∀ p ∈ s, p ∣ n then ∏ p ∈ s, w p else 0 := by
  classical
  by_cases h : ∀ p ∈ s, p ∣ n
  · rw [if_pos h]
    exact Finset.prod_congr rfl (fun p hp => if_pos (h p hp))
  · rw [if_neg h]
    push Not at h
    obtain ⟨p,hp,hnd⟩ := h
    exact Finset.prod_eq_zero hp (if_neg hnd)

theorem average_product_le (N : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (w : ℕ → ℝ) (hw : ∀ p ∈ s, 0 ≤ w p) :
    (∑ n ∈ Finset.Ioc 0 N, ∏ p ∈ s, (1 + if p ∣ n then w p else 0)) ≤
      N*∏ p ∈ s, (1+w p/p) := by
  classical
  simp_rw [Finset.prod_one_add]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  have hts := Finset.mem_powerset.mp ht
  let d := ∏ p ∈ t, p
  have hd : 0 < d := Finset.prod_pos fun p hp => (hs p (hts hp)).pos
  have equiv (n : ℕ) : (∀ p ∈ t, p ∣ n) ↔ d ∣ n := by
    constructor
    · intro h
      apply Finset.prod_dvd_of_isRelPrime _ h
      intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs _ (hts hp)) (hs _ (hts hq))).mpr hpq)
    · intro h p hp
      exact dvd_trans (Finset.dvd_prod_of_mem id hp) h
  simp_rw [maskProduct, equiv]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]
  rw [Finset.prod_div_distrib,← Nat.cast_prod]
  have H : ((N/d : ℕ):ℝ)*(d:ℝ) ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hW : 0 ≤ ∏ p ∈ t, w p := Finset.prod_nonneg fun p hp => hw p (hts hp)
  change ((N/d : ℕ):ℝ)*(∏ p ∈ t, w p) ≤ N*((∏ p ∈ t,w p)/(d:ℝ))
  calc
    _ ≤ ((N:ℝ)/d)*(∏ p ∈ t,w p) := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by exact_mod_cast hd)).2 H) hW
    _ = _ := by ring

private theorem telescope (B N : ℕ) (hB : 0<B) :
    (∑ p ∈ Finset.Ioc B (B+N), (1:ℝ)/(((p:ℝ)-1)*p)) = 1/(B:ℝ)-1/(B+N:ℕ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (by omega),ih]
    push_cast
    have hpos : (0:ℝ) < (B:ℝ)+N := by positivity
    simp only [add_sub_cancel_right]
    field_simp [hpos.ne']
    <;> ring

theorem large_prime_mgf (B N : ℕ) (hB : 0<B) (s : Finset ℕ)
    (hs : s ⊆ Finset.Ioc B (B+N)) :
    (∏ p ∈ s, (1 + (1/(p:ℝ))*(Real.exp (B*Real.log (1+1/(p:ℝ)))-1))) ≤
      Real.exp (Real.exp 1-1) := by
  let x (p : ℕ) := (B:ℝ)*Real.log (1+1/(p:ℝ))
  have bounds (p : ℕ) (hp : p ∈ s) : 0 ≤ x p ∧ x p ≤ B/(p:ℝ) := by
    have hpp : 0<p := by have := (Finset.mem_Ioc.mp (hs hp)).1; omega
    constructor
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    · have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/(p:ℝ) by positivity)
      rw [div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
      linarith
  apply bernoulliMoment
  · intros; positivity
  · intro p hp
    have hbp := (Finset.mem_Ioc.mp (hs hp)).1
    exact ⟨(bounds p hp).1,(bounds p hp).2.trans ((div_le_one (by exact_mod_cast (by omega : 0<p) : (0:ℝ)<p)).mpr
      (by exact_mod_cast hbp.le))⟩
  · calc
      _ ≤ ∑ p ∈ s, (B:ℝ)*(1/(((p:ℝ)-1)*p)) := by
        apply Finset.sum_le_sum
        intro p hp
        have hbp := (Finset.mem_Ioc.mp (hs hp)).1
        have hpr : (1:ℝ)<p := by exact_mod_cast (by omega : 1<p)
        have h := mul_le_mul_of_nonneg_left (bounds p hp).2 (by positivity : 0 ≤ 1/(p:ℝ))
        apply h.trans
        rw [show (1:ℝ)/p*(B/p) = B*(1/((p:ℝ)*p)) by ring]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ ≤ ∑ p ∈ Finset.Ioc B (B+N), (B:ℝ)*(1/(((p:ℝ)-1)*p)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hs
        intro p hp _
        have hbp := (Finset.mem_Ioc.mp hp).1
        have hh : (1:ℝ)<p := by exact_mod_cast (by omega : 1<p)
        positivity
      _ ≤ 1 := by
        rw [← Finset.mul_sum,telescope B N hB,mul_sub,mul_one_div_cancel (by positivity : (B:ℝ)≠0)]
        have : (0:ℝ) ≤ B*(1/((B+N:ℕ):ℝ)) := by positivity
        linarith

open NonunitaryDensity

private theorem prime_tail_repr (B N n : ℕ) (hn : 0<n) (hnN : n≤N) :
    fullPrimeLog n - finitePrimeLog B n =
      ∑ p ∈ (Finset.Ioc B (B+N)).filter Nat.Prime,
        if p ∣ n then Real.log (1+1/(p:ℝ)) else 0 := by
  rw [fullPrimeLog_sub,← Finset.sum_filter]
  unfold powerLog
  congr 1
  ext p
  simp only [Finset.mem_filter,Finset.mem_Ioc,Nat.mem_primeFactors,hn.ne',ne_eq,
    not_false_eq_true,and_true]
  constructor
  · rintro ⟨⟨hp,hd⟩,hb⟩
    have := Nat.le_of_dvd hn hd
    exact ⟨⟨⟨hb,by omega⟩,hp⟩,hd⟩
  · tauto

open Classical in
theorem tail_frequency_1600 (N : ℕ) :
    (((Finset.Ioc 0 N).filter (fun n => (1:ℝ)/200 ≤ fullPrimeLog n - finitePrimeLog 1600 n)).card:ℝ)/N ≤ 1/200 := by
  classical
  let s := (Finset.Ioc 1600 (1600+N)).filter Nat.Prime
  let w (p : ℕ) := Real.exp (1600*Real.log (1+1/(p:ℝ)))-1
  have hw (p : ℕ) : 0 ≤ w p := sub_nonneg.mpr (Real.one_le_exp
    (mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))))
  let E := (Finset.Ioc 0 N).filter (fun n => (1:ℝ)/200 ≤ fullPrimeLog n - finitePrimeLog 1600 n)
  let F (n : ℕ) := ∏ p ∈ s, (1+if p ∣ n then w p else 0)
  have hF (n : ℕ) : 0 ≤ F n := Finset.prod_nonneg (fun p _ =>
    add_nonneg zero_le_one (by split <;> simp [hw]))
  have hexp (n : ℕ) (h : n ∈ E) : Real.exp 8 ≤ F n := by
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp h
    rw [prime_tail_repr 1600 N n (Finset.mem_Ioc.mp hi).1 (Finset.mem_Ioc.mp hi).2] at ht
    have hx : (8:ℝ) ≤ 1600*(∑ p ∈ s, if p ∣ n then Real.log (1+1/(p:ℝ)) else 0) := by
      change (1:ℝ)/200 ≤ ∑ p ∈ s, _ at ht
      linarith
    apply (Real.exp_le_exp.mpr hx).trans_eq
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases hd : p ∣ n <;> simp [hd,w]
  have hbound := average_product_le N s (fun p hp => (Finset.mem_filter.mp hp).2) w (fun p _ => hw p)
  have hm := large_prime_mgf 1600 N (by decide) s (Finset.filter_subset _ _)
  have htotal : (E.card:ℝ)*Real.exp 8 ≤ N*Real.exp (Real.exp 1-1) := calc
    _ = ∑ _n ∈ E, Real.exp 8 := by simp
    _ ≤ ∑ n ∈ E, F n := Finset.sum_le_sum hexp
    _ ≤ ∑ n ∈ Finset.Ioc 0 N, F n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => hF n)
    _ ≤ _ := hbound.trans (mul_le_mul_of_nonneg_left (by simpa [w,div_eq_mul_inv,mul_comm] using hm) (Nat.cast_nonneg N))
  have hratio : Real.exp (Real.exp 1-1) ≤ Real.exp 8 / 200 := by
    have h1 : (200:ℝ) ≤ Real.exp 6 := by
      calc
        _ ≤ (2.7:ℝ)^6 := by norm_num
        _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<200)).mpr
    calc
      _ ≤ Real.exp (Real.exp 1-1)*Real.exp 6 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Real.exp_one_lt_d9])
  change (E.card:ℝ)/N ≤ _
  by_cases hz : N=0
  · simp [hz]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz : (0:ℝ)<N)).mpr
  apply (le_of_mul_le_mul_right _ (Real.exp_pos (8:ℝ)))
  calc
    _ ≤ _ := htotal
    _ ≤ _ := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg N)
    _ = _ := by ring

end UnitaryDensity

namespace InfinitaryDensity

/-- Removing 2 still leaves finite sets of odd primes with arbitrarily large reciprocal sum. -/
theorem oddPrimeBlocks (M : ℝ) : ∃ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ Odd p) ∧ M < ∑ p ∈ s, (1 : ℝ) / p := by
  classical
  have hlarge : ∃ t : Finset Nat.Primes, M + 1 < ∑ p ∈ t, (1 : ℝ) / p := by
    by_contra! h
    exact Nat.Primes.not_summable_one_div (summable_of_sum_le (fun _ => by positivity) h)
  obtain ⟨t, ht⟩ := hlarge
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let u := t.map e
  have hu (p : ℕ) (hp : p ∈ u) : p.Prime := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hp
    exact a.property
  have hsum : M + 1 < ∑ p ∈ u, (1 : ℝ)/p := by
    dsimp only [u]
    rw [Finset.sum_map]
    exact ht
  refine ⟨u.erase 2, ?_, ?_⟩
  · intro p hp
    obtain ⟨h2, h⟩ := Finset.mem_erase.mp hp
    exact ⟨hu p h, (hu p h).odd_of_ne_two h2⟩
  · by_cases h2 : 2 ∈ u
    · have h := Finset.sum_erase_add u (fun p : ℕ => (1 : ℝ)/p) h2
      simp only [Nat.cast_ofNat] at h
      linarith
    · rw [Finset.erase_eq_of_notMem h2]
      linarith

private lemma linear_bound (s : Finset ℕ) :
    (1 : ℝ) + (∑ p ∈ s, 1 / (p : ℝ)) ≤ ∏ p ∈ s, (1 + 1 / (p : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have h := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 + 1 / (p : ℝ) by positivity)
    have hg : 0 ≤ (1 / (p : ℝ)) * ∑ q ∈ s, (1 : ℝ) / q := by positivity
    linarith

/-- The largest atom of a finite independent odd-prime block can be made arbitrarily small. -/
theorem smallPrimeBlock {ε : ℝ} (hε : 0 < ε) : ∃ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ Odd p) ∧ (∏ p ∈ s, ((p : ℝ) / (p+1))) < ε := by
  obtain ⟨s, hs, hbig⟩ := oddPrimeBlocks (1/ε)
  refine ⟨s, hs, ?_⟩
  have heq : (∏ p ∈ s, ((p : ℝ) / (p+1))) =
      1 / (∏ p ∈ s, (1 + 1 / (p : ℝ))) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpos : (0 : ℝ) < p := by exact_mod_cast (hs p hp).1.pos
    field_simp
  rw [heq]
  have hlow := linear_bound s
  exact (one_div_lt (by positivity) hε).mpr (by linarith)

end InfinitaryDensity

namespace NonunitaryDensity
open InfinitaryDensity

/-- The largest atom still vanishes if arbitrary finitely many primes are forbidden. -/
theorem smallPrimeBlock_avoiding (f : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ, Disjoint s f ∧ (∀ p ∈ s, p.Prime ∧ Odd p) ∧
      (∏ p ∈ s, ((p:ℝ)/(p+1))) < ε := by
  obtain ⟨b,hb,hsmall⟩ := smallPrimeBlock (show 0 < ε * (1/2:ℝ)^f.card by positivity)
  refine ⟨b \ f,Finset.sdiff_disjoint,fun p hp => hb p (Finset.mem_sdiff.mp hp).1,?_⟩
  let g := fun p : ℕ => (p:ℝ)/(p+1)
  have hhalf : (1/2:ℝ)^f.card ≤ ∏ p ∈ b ∩ f, g p := calc
    _ ≤ (1/2:ℝ)^(b ∩ f).card := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Finset.card_le_card Finset.inter_subset_right)
    _ = ∏ _p ∈ b ∩ f, (1/2:ℝ) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod (by intros; norm_num)
      intro p hp
      have h : 1 ≤ (p:ℝ) := by exact_mod_cast (hb p (Finset.mem_inter.mp hp).1).1.one_le
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hident : (∏ p ∈ b \ f, g p)*(∏ p ∈ b ∩ f, g p) = ∏ p ∈ b, g p := by
    rw [← Finset.prod_union]
    · congr 1
      ext p; simp; tauto
    · exact Finset.disjoint_left.mpr (fun p hp hp' => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mp hp').2)
  have hnon : 0 ≤ ∏ p ∈ b \ f, g p := Finset.prod_nonneg (by intros; dsimp [g]; positivity)
  have h := (mul_le_mul_of_nonneg_left hhalf hnon).trans_lt (hident.trans_lt hsmall)
  exact (mul_lt_mul_iff_left₀ (by positivity : 0 < (1/2:ℝ)^f.card)).mp h

end NonunitaryDensity

namespace UnitaryDensity
open Filter Topology InfinitaryDensity NonunitaryDensity

open Classical in
theorem small_smooth_frequency (B : ℕ) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      ∀ p ∈ n.primeFactors, p ≤ B)).card:ℝ)/N) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨s,hdis,hpr,hmass⟩ := smallPrimeBlock_avoiding (Finset.range (B+1)) hε
  let A := fun _ : ℕ => ({0} : Set ℕ)
  have h := exponentEvent_density s A (fun p hp => (hpr p hp).1) (m := 1) (by decide) (by simp)
  have hsmall : ((1:ℕ):ℝ)⁻¹ * ∏ p ∈ s, localMass p (A p) < ε := by
    simp only [Nat.cast_one,inv_one,one_mul]
    apply lt_of_le_of_lt _ hmass
    apply Finset.prod_le_prod
    · intro p hp
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast (hpr p hp).1.pos
      simpa [localMass,A] using (sub_nonneg.mpr (inv_le_one_of_one_le₀ h1))
    · intro p hp
      have hp' := (hpr p hp).1.pos
      have hpos : (0:ℝ)<p := by exact_mod_cast hp'
      simp [localMass,A]
      field_simp
      <;> nlinarith
  filter_upwards [h.eventually_lt_const hsmall] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply lt_of_le_of_lt _ hN
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hn
  simp only [exponentEvent,Finset.mem_filter]
  refine ⟨hi,one_dvd _,fun p hp => ?_⟩
  have hpB : B < p := by
    by_contra! hh
    exact Finset.disjoint_left.mp hdis hp (Finset.mem_range.mpr (by omega))
  have hnd : ¬ p ∣ n := by
    intro hd
    have hm := Nat.mem_primeFactors.mpr ⟨(hpr p hp).1,hd,(Finset.mem_Ioc.mp hi).1.ne'⟩
    exact (not_le.mpr hpB) (hn p hm)
  exact Nat.factorization_eq_zero_of_not_dvd hnd

end UnitaryDensity

namespace NonunitaryDensity
open InfinitaryDensity Filter Topology

/-- Exponents permitted by a finite squarefree sieve, a coprimality condition,
and a pattern of selected primes. -/
def windowLevels (forbidden observed selected : Finset ℕ) (p : ℕ) : Set ℕ :=
  {a | a ≤ 1 ∧ (p ∈ forbidden → a = 0) ∧
    (p ∈ observed → (a = 1 ↔ p ∈ selected))}

noncomputable def sieveFactor (forbidden : Finset ℕ) (p : ℕ) : ℝ :=
  if p ∈ forbidden then 1 - (p:ℝ)⁻¹ else 1 - ((p:ℝ)⁻¹)^2

private theorem window_mass (f s t : Finset ℕ) {p : ℕ} (hp : p.Prime)
    (hd : Disjoint f s) :
    localMass p (windowLevels f s t p) = sieveFactor f p *
      (if p ∈ s then if p ∈ t then 1/((p:ℝ)+1) else p/((p:ℝ)+1) else 1) := by
  classical
  have h0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p:ℝ)+1 ≠ 0 := by positivity
  unfold localMass
  rw [tsum_eq_sum (s := ({0,1} : Finset ℕ)) (fun a ha => ?_)]
  · by_cases hf : p ∈ f
    · have hs := Finset.disjoint_left.mp hd hf
      simp [windowLevels,sieveFactor,hf,hs]
    · by_cases hs : p ∈ s <;> by_cases ht : p ∈ t <;>
        simp [windowLevels,sieveFactor,hf,hs,ht] <;> field_simp <;> ring
  · have ha' : ¬ a ≤ 1 := by simp at ha; omega
    simp [windowLevels,ha']

/-- Every finite squarefree sieve has the same conditional distribution on its
observed allowable primes, independent of the other primes in the sieve. -/
theorem squarefree_window_density (v f s t : Finset ℕ) (hs : s ⊆ v)
    (hp : ∀ p ∈ v, p.Prime) (hd : Disjoint f s) :
    Tendsto (fun N : ℕ => ((exponentEvent N 1 v (windowLevels f s t)).card : ℝ) / N)
      atTop (𝓝 ((∏ p ∈ v, sieveFactor f p) * configMass s t)) := by
  have H := exponentEvent_density v (windowLevels f s t) hp (m := 1)
    (by decide) (by simp)
  simp only [Nat.cast_one,inv_one,one_mul] at H
  convert H using 2
  simp_rw [Finset.prod_congr rfl (fun p h => window_mass f s t (hp p h) hd),
    Finset.prod_mul_distrib]
  rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hs]
  rfl

end NonunitaryDensity

namespace NonunitaryDensity
open Filter Topology InfinitaryDensity

def sievePrimes (B : ℕ) : Finset ℕ := (Finset.range (B+1)).filter Nat.Prime

theorem sieveFactors_unit (f : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ sieveFactor f p ∧ sieveFactor f p ≤ 1 := by
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have hi : 0 ≤ (p:ℝ)⁻¹ := by positivity
  have hi' : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
  unfold sieveFactor
  split <;> constructor <;> nlinarith [mul_self_le_mul_self hi hi']

noncomputable def sieveMass (f : Finset ℕ) (B : ℕ) : ℝ :=
  ∏ p ∈ sievePrimes B, sieveFactor f p

noncomputable def squarefreeMass (f : Finset ℕ) : ℝ := ⨅ B, sieveMass f B

theorem sieveMass_tendsto (f : Finset ℕ) :
    Tendsto (sieveMass f) atTop (𝓝 (squarefreeMass f)) := by
  apply tendsto_atTop_ciInf
  · intro b c h
    apply Finset.prod_le_prod_of_subset_of_le_one
    · intro p hp
      simp only [sievePrimes, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega,hp.2⟩
    · intro p hp
      exact (sieveFactors_unit f (Finset.mem_filter.mp hp).2).1
    · intro p hp _
      exact (sieveFactors_unit f (Finset.mem_filter.mp hp).2).2
  · refine ⟨0,?_⟩
    rintro _ ⟨B,rfl⟩
    exact Finset.prod_nonneg (fun p hp => (sieveFactors_unit f (Finset.mem_filter.mp hp).2).1)

/-- Removing all the large-square exclusions changes frequencies by at most 1/B.
Together with the finite sieve limits this suffices for convergence. -/
theorem sieve_limit_of_error (u : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (d : ℝ)
    (hw : Tendsto w atTop (𝓝 d))
    (hv : ∀ᶠ B in atTop, Tendsto (v B) atTop (𝓝 (w B)) ∧
      ∀ N, |u N - v B N| ≤ 1/(B:ℝ)) : Tendsto u atTop (𝓝 d) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (1/(ε/3))
  obtain ⟨B,hB,hd,hK'⟩ := (hv.and ((Metric.tendsto_nhds.mp hw (ε/3) he).and
    (eventually_ge_atTop K))).exists
  have hb : 1/(ε/3) < (B:ℝ) := hK.trans_le (by exact_mod_cast hK')
  have h₀ : 0 < (B:ℝ) := (by positivity : 0 < 1/(ε/3)).trans hb
  have herr : 1/(B:ℝ) < ε/3 := (div_lt_iff₀ h₀).mpr
    (by linarith [(div_lt_iff₀ he).mp hb])
  filter_upwards [Metric.tendsto_nhds.mp hB.1 (ε/3) he] with N hN
  calc
    dist (u N) d ≤ dist (u N) (v B N) + (dist (v B N) (w B) + dist (w B) d) := by
      grw [dist_triangle (u N) (v B N) d, dist_triangle (v B N) (w B) d]
    _ < ε := by rw [Real.dist_eq (u N)]; linarith [hB.2 N]

end NonunitaryDensity

namespace NonunitaryDensity

theorem squarefree_iff_no_prime_square (n : ℕ) :
    Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p^2 ∣ n := by
  simpa [pow_two] using (Nat.squarefree_iff_prime_squarefree (n := n))

/-- The finite squarefree sieve tests all primes up to the cutoff. -/
def squarefreeUpTo (B n : ℕ) : Prop :=
  ∀ p : ℕ, p ≤ B → p.Prime → ¬p^2 ∣ n

def hasLargePrimeSquare (B n : ℕ) : Prop :=
  ∃ p : ℕ, B < p ∧ p.Prime ∧ p^2 ∣ n

theorem squarefree_iff_sieve_and_tail (B n : ℕ) :
    Squarefree n ↔ squarefreeUpTo B n ∧ ¬ hasLargePrimeSquare B n := by
  rw [squarefree_iff_no_prime_square]
  constructor
  · intro h
    exact ⟨fun p _ => h p,fun ⟨p,_,hp,hd⟩ => h p hp hd⟩
  · rintro ⟨hf,ht⟩ p hp hd
    by_cases h : p≤B
    · exact hf p h hp hd
    · exact ht ⟨p,by omega,hp,hd⟩

private theorem reciprocal_bound (B M : ℕ) (hB : 0 < B) :
    (∑ k ∈ Finset.Ico B (B+M), (1:ℝ)/((k:ℝ)*(k+1))) ≤ 1/(B:ℝ) := by
  have h (m : ℕ) : (∑ k ∈ Finset.Ico B (B+m), (1:ℝ)/((k:ℝ)*(k+1))) =
      1/(B:ℝ) - 1/((B+m:ℕ):ℝ) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega),ih]
      push_cast
      have hpos : (0:ℝ)<B+m := by positivity
      field_simp
      ring
  rw [h]
  exact sub_le_self _ (by positivity)

open Classical in
/-- Uniform count for every restriction R on the positive integers through N.
Each omitted prime square removes at most N/p² sampled integers. -/
theorem large_prime_square_card (B N : ℕ) (hB : 0<B) (R : Finset ℕ)
    (hR : R ⊆ Finset.Ioc 0 N) :
    ((R.filter (hasLargePrimeSquare B)).card : ℝ) ≤ (N:ℝ)/B := by
  let K := Finset.Ico B (B+N)
  let S := fun k : ℕ => (Finset.Ioc 0 N).filter fun n => (k+1)^2 ∣ n
  have hsub : R.filter (hasLargePrimeSquare B) ⊆ K.biUnion S := by
    intro n hn
    obtain ⟨hr,p,hl,hp,hd⟩ := Finset.mem_filter.mp hn
    have hin := hR hr
    have hint := Finset.mem_Ioc.mp hin
    have hbnd := (Nat.le_of_dvd hint.1 hd).trans hint.2
    have hple : p ≤ p^2 := le_self_pow hp.one_le (by decide)
    refine Finset.mem_biUnion.mpr ⟨p-1,Finset.mem_Ico.mpr (by omega),?_⟩
    exact Finset.mem_filter.mpr ⟨hin,by simpa [show p-1+1=p by omega] using hd⟩
  calc
    _ ≤ ((∑ k∈K,(S k).card : ℕ):ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ k∈K, (N:ℝ)*(1/((k:ℝ)*(k+1))) := by
      rw [Nat.cast_sum]
      apply Finset.sum_le_sum
      intro k hk
      have hk0 : 0<k := hB.trans_le (Finset.mem_Ico.mp hk).1
      have hkR : (0:ℝ)<k := by exact_mod_cast hk0
      have hdiv : ((N/(k+1)^2:ℕ):ℝ) * ((k:ℝ)+1)^2 ≤ N := by
        exact_mod_cast Nat.div_mul_le_self N ((k+1)^2)
      have hnon : (0:ℝ)≤(N/(k+1)^2:ℕ) := by positivity
      change (((Finset.Ioc 0 N).filter (fun n => (k+1)^2 ∣ n)).card:ℝ) ≤ _
      rw [Nat.Ioc_filter_dvd_card_eq_div, mul_one_div]
      apply (le_div_iff₀ (by positivity)).mpr
      exact (mul_le_mul_of_nonneg_left (by nlinarith : (k:ℝ)*(k+1) ≤ (k+1)^2) hnon).trans hdiv
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (reciprocal_bound B N hB) (by positivity)

open Classical in
/-- The count discarded on replacing the finite sieve by squarefreeness obeys
the same bound even after imposing an arbitrary further restriction. -/
theorem squarefree_sieve_discrepancy (B N : ℕ) (hB : 0<B) (R : Finset ℕ)
    (hR : R ⊆ Finset.Ioc 0 N) :
    let T := R.filter (squarefreeUpTo B)
    let A := R.filter Squarefree
    A ⊆ T ∧ ((T.card:ℝ) - A.card) ≤ (N:ℝ)/B := by
  intro T A
  have hsub : A ⊆ T := by
    intro n hn
    obtain ⟨hr,hf⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hr,((squarefree_iff_sieve_and_tail B n).mp hf).1⟩
  refine ⟨hsub,?_⟩
  have hs : T \ A ⊆ R.filter (hasLargePrimeSquare B) := by
    intro n hn
    obtain ⟨ht,ha⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hr,hf⟩ := Finset.mem_filter.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨hr,?_⟩
    by_contra neg
    exact ha (Finset.mem_filter.mpr ⟨hr,(squarefree_iff_sieve_and_tail B n).mpr ⟨hf,neg⟩⟩)
  have hc : ((T \ A).card:ℝ) ≤ (N:ℝ)/B :=
    (show ((T \ A).card:ℝ) ≤ (R.filter (hasLargePrimeSquare B)).card by exact_mod_cast Finset.card_le_card hs).trans
      (large_prime_square_card B N hB R hR)
  simpa only [Finset.card_sdiff_of_subset hsub,Nat.cast_sub (Finset.card_le_card hsub)] using hc

end NonunitaryDensity

namespace NonunitaryDensity
open Filter Topology InfinitaryDensity

open Classical in
theorem squarefree_pattern_density_of_sieve (R : ℕ → Finset ℕ) (f s t : Finset ℕ)
    (hR : ∀ N, R N ⊆ Finset.Ioc 0 N) (hd : Disjoint f s)
    (hbridge : ∀ᶠ B in atTop, s ⊆ sievePrimes B ∧ ∀ N,
      (R N).filter (squarefreeUpTo B) = exponentEvent N 1 (sievePrimes B) (windowLevels f s t)) :
    Tendsto (fun N : ℕ => (((R N).filter Squarefree).card:ℝ)/N) atTop
      (𝓝 (squarefreeMass f * configMass s t)) := by
  apply sieve_limit_of_error _ (fun B N => (((R N).filter (squarefreeUpTo B)).card:ℝ)/N)
    (fun B => sieveMass f B * configMass s t)
  · exact (sieveMass_tendsto f).mul_const _
  filter_upwards [hbridge, eventually_ge_atTop 1] with B hb hB
  constructor
  · simp_rw [hb.2]
    exact squarefree_window_density _ _ _ _ hb.1 (fun p hp => (Finset.mem_filter.mp hp).2) hd
  · intro N
    obtain ⟨hsub,herr⟩ := squarefree_sieve_discrepancy B N hB (R N) (hR N)
    have hle : (((R N).filter Squarefree).card:ℝ) ≤ ((R N).filter (squarefreeUpTo B)).card :=
      by exact_mod_cast Finset.card_le_card hsub
    rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hle (by positivity))),
      neg_sub, ← sub_div]
    cases N with
    | zero => simp
    | succ N =>
      apply (div_le_iff₀ (by positivity)).mpr
      exact herr.trans_eq (by ring)

end NonunitaryDensity

namespace NonunitaryDensity
open InfinitaryDensity

/-- Integers in the counting interval avoiding the forbidden prime factors and
having exactly the prescribed pattern of divisibility at the observed primes. -/
def restrictedNumbers (N : ℕ) (f s t : Finset ℕ) : Finset ℕ :=
  (Finset.Ioc 0 N).filter fun n => (∀ p ∈ f, ¬p∣n) ∧ (∀ p ∈ s, (p∣n ↔ p∈t))

theorem restrictedNumbers_subset (N : ℕ) (f s t : Finset ℕ) :
    restrictedNumbers N f s t ⊆ Finset.Ioc 0 N := Finset.filter_subset .. 

private theorem sieve_level_iff {n p : ℕ} (hn : n≠0) (hp : p.Prime)
    (f s t : Finset ℕ) :
    n.factorization p ∈ windowLevels f s t p ↔
      (¬p^2∣n) ∧ (p∈f → ¬p∣n) ∧ (p∈s → (p∣n ↔ p∈t)) := by
  have hv (j : ℕ) := hp.pow_dvd_iff_le_factorization (k := j) hn
  have h1 : p∣n ↔ 1 ≤ n.factorization p := by simpa using hv 1
  change (n.factorization p ≤ 1 ∧ _ ∧ _) ↔ _
  rw [hv 2,h1]
  constructor
  · rintro ⟨ha,hf,hs⟩
    refine ⟨by omega,fun h => by have := hf h; omega,fun h => ?_⟩
    rw [← hs h]
    omega
  · rintro ⟨ha,hf,hs⟩
    refine ⟨by omega,fun h => by have := hf h; omega,fun h => ?_⟩
    rw [← hs h]
    omega

open Classical in
/-- The actual finite divisibility sieve agrees exactly with the valuation window
on 1 through N. This remains valid for overlapping restriction sets. -/
theorem finite_sieve_eq_exponentEvent (B N : ℕ) (f s t : Finset ℕ)
    (hf : f ⊆ (Finset.range (B+1)).filter Nat.Prime)
    (hs : s ⊆ (Finset.range (B+1)).filter Nat.Prime) :
    (restrictedNumbers N f s t).filter (squarefreeUpTo B) =
      exponentEvent N 1 ((Finset.range (B+1)).filter Nat.Prime) (windowLevels f s t) := by
  classical
  let v := (Finset.range (B+1)).filter Nat.Prime
  have H {p : ℕ} : p ∈ v ↔ p ≤ B ∧ p.Prime := by simp [v]
  ext n
  simp only [restrictedNumbers,exponentEvent,Finset.mem_filter,one_dvd,true_and]
  constructor
  · rintro ⟨⟨hI,nhf,nhs⟩,hB⟩
    have hn := (Finset.mem_Ioc.mp hI).1.ne'
    refine ⟨hI,?_⟩
    intro p hp
    have hv := H.mp (Finset.mem_filter.mpr hp)
    exact (sieve_level_iff hn hv.2 f s t).mpr
      ⟨hB p hv.1 hv.2,nhf p,nhs p⟩
  · rintro ⟨hI,hW⟩
    have hn := (Finset.mem_Ioc.mp hI).1.ne'
    have each {p : ℕ} (hp : p∈v) :=
      (sieve_level_iff hn (H.mp hp).2 f s t).mp (hW p (Finset.mem_filter.mp hp))
    exact ⟨⟨hI,fun p hp => (each (hf hp)).2.1 hp,fun p hp => (each (hs hp)).2.2 hp⟩,
      fun p hp hprime => (each (H.mpr ⟨hp,hprime⟩)).1⟩

open Classical in
/-- Normalized error versus the same event with genuine squarefreeness, uniform
in the divisibility pattern and the sample size. -/
theorem squarefree_window_error (B N : ℕ) (hB : 0<B) (f s t : Finset ℕ)
    (hf : f ⊆ (Finset.range (B+1)).filter Nat.Prime)
    (hs : s ⊆ (Finset.range (B+1)).filter Nat.Prime) :
    |(((restrictedNumbers N f s t).filter Squarefree).card:ℝ)/N -
      ((exponentEvent N 1 ((Finset.range (B+1)).filter Nat.Prime) (windowLevels f s t)).card:ℝ)/N|
      ≤ 1/(B:ℝ) := by
  classical
  rw [← finite_sieve_eq_exponentEvent B N f s t hf hs]
  obtain ⟨hsub,hd⟩ := squarefree_sieve_discrepancy B N hB (restrictedNumbers N f s t)
    (restrictedNumbers_subset N f s t)
  by_cases hn : N=0
  · simp [hn]
  have hn' : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← sub_div,abs_div,abs_of_pos hn',abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast Finset.card_le_card hsub)),
    neg_sub,div_le_iff₀ hn']
  exact hd.trans_eq (by ring)

end NonunitaryDensity

namespace NonunitaryDensity
open Filter Topology InfinitaryDensity

open Classical in
theorem squarefree_pattern_density (f s t : Finset ℕ)
    (hf : ∀ p ∈ f, p.Prime) (hs : ∀ p ∈ s, p.Prime) (hd : Disjoint f s) :
    Tendsto (fun N : ℕ => (((restrictedNumbers N f s t).filter Squarefree).card:ℝ)/N)
      atTop (𝓝 (squarefreeMass f * configMass s t)) := by
  refine squarefree_pattern_density_of_sieve _ f s t (fun N => restrictedNumbers_subset N f s t) hd ?_
  filter_upwards [eventually_ge_atTop ((f ∪ s).sup id)] with B hB
  have sub (a : Finset ℕ) (ha : a ⊆ f ∪ s) (h : ∀ p ∈ a, p.Prime) : a ⊆ sievePrimes B := by
    intro p hp
    have hbound : p ≤ (f ∪ s).sup id := Finset.le_sup (f := id) (ha hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h p hp⟩
  have h₁ := sub f Finset.subset_union_left hf
  have h₂ := sub s Finset.subset_union_right hs
  exact ⟨h₂,fun N => finite_sieve_eq_exponentEvent B N f s t h₁ h₂⟩

end NonunitaryDensity

namespace InfinitaryDensity

/-- A finite Bernoulli expectation, with the mass already used by the bit-count theorem. -/
noncomputable def blockMean (s : Finset ℕ) (g : ℕ → ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, configMass s t * f (∑ p ∈ t, g p)

theorem blockMean_insert (s : Finset ℕ) {p : ℕ} (hp : p ∉ s) (g : ℕ → ℝ) (f : ℝ → ℝ) :
    blockMean (insert p s) g f =
      (p : ℝ)/(p+1) * blockMean s g f +
      1/((p : ℝ)+1) * blockMean s g (fun v => f (g p + v)) := by
  classical
  simp only [blockMean, Finset.sum_powerset_insert hp, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t ht
    have hpt : p ∉ t := fun h => hp (Finset.mem_powerset.mp ht h)
    simp [configMass, Finset.prod_insert hp, hpt, mul_assoc]
  · apply Finset.sum_congr rfl
    intro t ht
    have hpt : p ∉ t := fun h => hp (Finset.mem_powerset.mp ht h)
    rw [Finset.sum_insert hpt]
    have hm : configMass (insert p s) (insert p t) = 1/((p : ℝ)+1) * configMass s t := by
      unfold configMass
      rw [Finset.prod_insert hp, if_pos (Finset.mem_insert_self _ _)]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      have hn : q ≠ p := fun he => hp (he ▸ hq)
      simp [hn]
    rw [hm, mul_assoc]

private theorem extend_window (b u : Finset ℕ) (g : ℕ → ℝ) (δ c : ℝ)
    (base : ∀ x, blockMean b g (fun v => if v ∈ Set.Ico x (x+δ) then 1 else 0) ≤ c) :
    ∀ x, blockMean (b ∪ u) g (fun v => if v ∈ Set.Ico x (x+δ) then 1 else 0) ≤ c := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using base
  | @insert p u hp ih =>
    intro x
    by_cases hpb : p ∈ b ∪ u
    · simpa [Finset.union_insert, Finset.insert_eq_of_mem hpb] using ih x
    · rw [Finset.union_insert, blockMean_insert _ hpb]
      have hshift : (fun v : ℝ => if g p + v ∈ Set.Ico x (x+δ) then (1:ℝ) else 0) =
          (fun v => if v ∈ Set.Ico (x-g p) (x-g p+δ) then 1 else 0) := by
        funext v
        have eq : g p + v ∈ Set.Ico x (x+δ) ↔ v ∈ Set.Ico (x-g p) (x-g p+δ) := by
          simp only [Set.mem_Ico]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
        simp_rw [eq]
      rw [hshift]
      have h₁ := mul_le_mul_of_nonneg_left (ih x) (show 0 ≤ (p : ℝ)/(p+1) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (ih (x-g p)) (show 0 ≤ 1/((p : ℝ)+1) by positivity)
      have hsum : (p : ℝ)/(p+1)*c + 1/((p : ℝ)+1)*c = c := by field_simp
      linarith

private lemma log_ratio_eq {s : Finset ℕ} (hp : ∀ p ∈ s, 0 < p) :
    Real.log (ratio s : ℝ) = powerLog s := by
  unfold ratio powerLog
  push_cast
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p h
    congr 1
    have pos : (0 : ℝ) < p := by exact_mod_cast hp p h
    field_simp
  · intro p h
    have pos : (0 : ℝ) < p := by exact_mod_cast hp p h
    positivity

noncomputable def modelTail (B : ℕ) (t : ℝ) : ℝ :=
  blockMean (primePowerBits B) (fun p => Real.log (1+1/(p:ℝ))) (fun v => if t < v then 1 else 0)

theorem modelTail_eq (B : ℕ) (x : ℝ) :
    modelTail B x = ∑ t ∈ (primePowerBits B).powerset.filter (fun t => x < powerLog t),
        configMass (primePowerBits B) t := by
  classical
  rw [Finset.sum_filter]
  unfold modelTail blockMean powerLog
  apply Finset.sum_congr rfl
  intro t _
  simp only [mul_ite, mul_one, mul_zero]

theorem modelTail_windows (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in Filter.atTop, modelTail B (t-η) ≤ modelTail B t + ε := by
  classical
  obtain ⟨b,hb,hm⟩ := smallPrimeBlock hε
  obtain ⟨δ,hδ,hw⟩ := smallWindows b hb
  let g := fun p : ℕ => Real.log (1 + 1/(p:ℝ))
  have hbnd (x : ℝ) :
      blockMean b g (fun v => if v ∈ Set.Ico x (x+δ) then 1 else 0) ≤ ε := by
    apply le_trans _ (le_trans (hw x) hm.le)
    rw [Finset.sum_filter]
    unfold blockMean
    apply Finset.sum_le_sum
    intro u hu
    have hlog := log_ratio_eq (s := u) (fun p h => (hb p (Finset.mem_powerset.mp hu h)).1.pos)
    rw [hlog]
    change configMass b u * (if powerLog u ∈ Set.Ico x (x+δ) then 1 else 0) ≤
      (if powerLog u ∈ Set.Ico x (x+δ) then configMass b u else 0)
    simp only [mul_ite, mul_one, mul_zero, le_refl]
  refine ⟨δ/2,by positivity, Filter.eventually_atTop.mpr ⟨b.sup id, ?_⟩⟩
  intro B hB
  let s := primePowerBits B
  have hs : b ⊆ s := by
    intro p hp
    exact mem_primePowerBits.mpr ⟨(Finset.le_sup (f := id) hp).trans hB,
      p,0,(hb p hp).1,by simp⟩
  have ext := extend_window b s g δ ε hbnd (t-δ/2)
  rw [Finset.union_eq_right.mpr hs] at ext
  refine le_trans ?_ (show modelTail B t +
    blockMean s g (fun v => if v ∈ Set.Ico (t-δ/2) (t-δ/2+δ) then 1 else 0) ≤
    modelTail B t + ε by linarith only [ext])
  dsimp only [modelTail, blockMean, s, g]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  change configMass s u * (if t-δ/2 < powerLog u then 1 else 0) ≤
    configMass s u * (if t < powerLog u then 1 else 0) +
    configMass s u * (if powerLog u ∈ Set.Ico (t-δ/2) (t-δ/2+δ) then 1 else 0)
  rw [← mul_add]
  have hmass : 0 ≤ configMass s u := by
    apply Finset.prod_nonneg; intro p _; split <;> positivity
  apply mul_le_mul_of_nonneg_left _ hmass
  simp only [Set.mem_Ico]
  split_ifs <;> grind

end InfinitaryDensity

namespace NonunitaryDensity
open InfinitaryDensity

private theorem extend_window (b u : Finset ℕ) (g : ℕ → ℝ) (δ c : ℝ)
    (base : ∀ x, blockMean b g (fun v => if v ∈ Set.Ico x (x+δ) then 1 else 0) ≤ c) :
    ∀ x, blockMean (b ∪ u) g (fun v => if v ∈ Set.Ico x (x+δ) then 1 else 0) ≤ c := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using base
  | @insert p u hp ih =>
    intro x
    by_cases hpb : p ∈ b ∪ u
    · simpa [Finset.union_insert, Finset.insert_eq_of_mem hpb] using ih x
    · rw [Finset.union_insert, blockMean_insert _ hpb]
      have hshift : (fun v : ℝ => if g p + v ∈ Set.Ico x (x+δ) then (1:ℝ) else 0) =
          (fun v => if v ∈ Set.Ico (x-g p) (x-g p+δ) then 1 else 0) := by
        funext v
        have eq : g p + v ∈ Set.Ico x (x+δ) ↔ v ∈ Set.Ico (x-g p) (x-g p+δ) := by
          simp only [Set.mem_Ico]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
        simp_rw [eq]
      rw [hshift]
      have h₁ := mul_le_mul_of_nonneg_left (ih x) (show 0 ≤ (p : ℝ)/(p+1) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (ih (x-g p)) (show 0 ≤ 1/((p : ℝ)+1) by positivity)
      have hsum : (p : ℝ)/(p+1)*c + 1/((p : ℝ)+1)*c = c := by field_simp
      linarith

private lemma log_ratio_eq {s : Finset ℕ} (hp : ∀ p ∈ s, 0 < p) :
    Real.log (ratio s : ℝ) = powerLog s := by
  unfold ratio powerLog
  push_cast
  rw [Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p h
    congr 1
    have pos : (0 : ℝ) < p := by exact_mod_cast hp p h
    field_simp
  · intro p h
    have pos : (0 : ℝ) < p := by exact_mod_cast hp p h
    positivity

noncomputable def primeModel (f : Finset ℕ) (B : ℕ) (t : ℝ) : ℝ :=
  blockMean (sievePrimes B \ f) (fun p => Real.log (1+1/(p:ℝ))) (fun v => if t < v then 1 else 0)

theorem primeModel_windows (f : Finset ℕ) (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in Filter.atTop, primeModel f B (t-η) ≤ primeModel f B t + ε := by
  classical
  obtain ⟨b,hdis,hb,hm⟩ := smallPrimeBlock_avoiding f hε
  obtain ⟨δ,hδ,hw⟩ := smallWindows b hb
  let g := fun p : ℕ => Real.log (1 + 1/(p:ℝ))
  have hbnd (x : ℝ) :
      blockMean b g (fun v => if v ∈ Set.Ico x (x+δ) then 1 else 0) ≤ ε := by
    apply le_trans _ (le_trans (hw x) hm.le)
    rw [Finset.sum_filter]
    unfold blockMean
    apply Finset.sum_le_sum
    intro u hu
    have hlog := log_ratio_eq (s := u) (fun p h => (hb p (Finset.mem_powerset.mp hu h)).1.pos)
    rw [hlog]
    change configMass b u * (if powerLog u ∈ Set.Ico x (x+δ) then 1 else 0) ≤
      (if powerLog u ∈ Set.Ico x (x+δ) then configMass b u else 0)
    simp only [mul_ite, mul_one, mul_zero, le_refl]
  refine ⟨δ/2,by positivity, Filter.eventually_atTop.mpr ⟨b.sup id, ?_⟩⟩
  intro B hB
  let s := sievePrimes B \ f
  have hs : b ⊆ s := by
    intro p hp
    have hle : p ≤ B := (Finset.le_sup (f := id) hp).trans hB
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), (hb p hp).1⟩, Finset.disjoint_left.mp hdis hp⟩
  have ext := extend_window b s g δ ε hbnd (t-δ/2)
  rw [Finset.union_eq_right.mpr hs] at ext
  refine le_trans ?_ (show primeModel f B t +
    blockMean s g (fun v => if v ∈ Set.Ico (t-δ/2) (t-δ/2+δ) then 1 else 0) ≤
    primeModel f B t + ε by linarith only [ext])
  dsimp only [primeModel, blockMean, s, g]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u hu
  change configMass s u * (if t-δ/2 < powerLog u then 1 else 0) ≤
    configMass s u * (if t < powerLog u then 1 else 0) +
    configMass s u * (if powerLog u ∈ Set.Ico (t-δ/2) (t-δ/2+δ) then 1 else 0)
  rw [← mul_add]
  have hmass : 0 ≤ configMass s u := by
    apply Finset.prod_nonneg; intro p _; split <;> positivity
  apply mul_le_mul_of_nonneg_left _ hmass
  simp only [Set.mem_Ico]
  split_ifs <;> grind

end NonunitaryDensity

namespace NonunitaryDensity
open InfinitaryDensity Filter Topology

def admissible (f : Finset ℕ) (n : ℕ) : Prop := Squarefree n ∧ ∀ p ∈ f, ¬p∣n

def observedSet (s : Finset ℕ) (n : ℕ) : Finset ℕ := s.filter (· ∣ n)

open Classical in
theorem pattern_threshold_density (f s : Finset ℕ) (a : ℝ)
    (hf : ∀ p ∈ f, p.Prime) (hs : ∀ p ∈ s, p.Prime) (hd : Disjoint f s) :
    Tendsto (fun N : ℕ => (((Finset.Ioc 0 N).filter (fun n =>
      admissible f n ∧ a < powerLog (observedSet s n))).card:ℝ)/N) atTop
      (𝓝 (squarefreeMass f * blockMean s (fun p => Real.log (1+1/(p:ℝ)))
        (fun x => if a < x then 1 else 0))) := by
  let A := s.powerset.filter (fun t => a < powerLog t)
  let C (N : ℕ) := (Finset.Ioc 0 N).filter (fun n => admissible f n ∧ a < powerLog (observedSet s n))
  have hcard (N) : (C N).card = ∑ t ∈ A, ((restrictedNumbers N f s t).filter Squarefree).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := C N) (t := A) (f := observedSet s) (fun n hn =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), (Finset.mem_filter.mp hn).2.2⟩)]
    apply Finset.sum_congr rfl
    intro t ht
    obtain ⟨hts,hat⟩ := Finset.mem_filter.mp ht
    have ht' := Finset.mem_powerset.mp hts
    congr 1
    ext n
    simp only [C,restrictedNumbers,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hN,⟨hsq,hf'⟩,hlog⟩,he⟩
      refine ⟨⟨hN,hf',fun p hp => ?_⟩,hsq⟩
      rw [←he]
      simp [observedSet,hp]
    · rintro ⟨⟨hN,hf',hcond⟩,hsq⟩
      have he : observedSet s n = t := by
        ext p
        simp only [observedSet, Finset.mem_filter]
        exact ⟨fun h => (hcond p h.1).mp h.2, fun h => ⟨ht' h,(hcond p (ht' h)).mpr h⟩⟩
      exact ⟨⟨hN,⟨hsq,hf'⟩,he ▸ hat⟩,he⟩
  have H := tendsto_finsetSum A (fun t _ => squarefree_pattern_density f s t hf hs hd)
  have hc (N : ℕ) : ((C N).card:ℝ)/N =
      ∑ t ∈ A, (((restrictedNumbers N f s t).filter Squarefree).card:ℝ)/N := by
    rw [hcard,Nat.cast_sum,Finset.sum_div]
  change Tendsto (fun N : ℕ => ((C N).card:ℝ)/N) _ _
  simp_rw [hc]
  convert H using 2
  rw [← Finset.mul_sum]
  congr 1
  unfold blockMean A
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  change configMass s t * (if a < powerLog t then 1 else 0) = _
  split <;> simp_all

end NonunitaryDensity

namespace InfinitaryDensity
open Filter Topology

noncomputable def proportion (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical exact (((Finset.Ioc 0 N).filter P).card : ℝ) / N

private lemma lower_frequency {x y : ℕ → ℝ} (h : ∀ n, y n ≤ x n) (t : ℝ) (N : ℕ) :
    proportion (fun n => t < y n) N ≤ proportion (fun n => t < x n) N := by
  classical
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : ((Finset.Ioc 0 N).filter fun n => t < y n) ⊆
      ((Finset.Ioc 0 N).filter fun n => t < x n) := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,
      (Finset.mem_filter.mp hn).2.trans_le (h n)⟩
  exact_mod_cast Finset.card_le_card hsub

private lemma upper_frequency (x y : ℕ → ℝ) (t η : ℝ) (N : ℕ) :
    proportion (fun n => t < x n) N ≤ proportion (fun n => t-η < y n) N +
      proportion (fun n => η ≤ x n-y n) N := by
  classical
  let I := Finset.Ioc 0 N
  let a := I.filter (fun n => t < x n)
  let b := I.filter (fun n => t-η < y n)
  let c := I.filter (fun n => η ≤ x n-y n)
  have sub : a ⊆ b ∪ c := by
    intro n hn
    obtain ⟨hin, hxn⟩ := Finset.mem_filter.mp hn
    by_cases h : t-η < y n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hin,by linarith⟩)
  change (a.card : ℝ) / N ≤ (b.card : ℝ) / N + (c.card : ℝ) / N
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_le_card sub).trans (Finset.card_union_le b c)

/-- Existence of the strict-threshold density from exact finite laws, uniform control
of omitted weights and small concentration windows of the finite laws. -/
theorem density_from_truncations (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (D : ℕ → ℝ → ℝ) (t : ℝ)
    (hy : ∀ B n, y B n ≤ x n)
    (hD : ∀ B z, Tendsto (proportion (fun n => z < y B n)) atTop (𝓝 (D B z)))
    (htail : ∀ B, 0 < B → ∀ η : ℝ, 0 < η → ∀ N,
      proportion (fun n => η ≤ x n-y B n) N ≤ 1 / ((B : ℝ)*η))
    (hwindow : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ B : ℕ in atTop, D B (t-η) ≤ D B t + ε) :
    ∃ d : ℝ, Tendsto (proportion (fun n => t < x n)) atTop (𝓝 d) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let a := ε/5
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨η,hη,hw⟩ := hwindow a ha
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.mp hw
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(a*η))
  let B := max B₀ m
  have hbig : 1/(a*η) < (B : ℝ) := hm.trans_le (by exact_mod_cast le_max_right B₀ m)
  have hB' : (0 : ℝ) < B := lt_trans (by positivity) hbig
  have hB : 0 < B := by exact_mod_cast hB'
  have herr : 1 / ((B : ℝ)*η) ≤ a := by
    apply (div_le_iff₀ (mul_pos hB' hη)).mpr
    have := (div_lt_iff₀ (mul_pos ha hη)).mp hbig
    nlinarith only [this]
  have hclose := hB₀ B (le_max_left _ _)
  obtain ⟨Nl,hNl⟩ := Metric.tendsto_atTop.mp (hD B t) a ha
  obtain ⟨Nu,hNu⟩ := Metric.tendsto_atTop.mp (hD B (t-η)) a ha
  have bracket (N) (hN : max Nl Nu ≤ N) :
      D B t - a < proportion (fun n => t < x n) N ∧
      proportion (fun n => t < x n) N < D B t + 3*a := by
    have hl := hNl N ((le_max_left _ _).trans hN)
    have hu := hNu N ((le_max_right _ _).trans hN)
    rw [Real.dist_eq, abs_lt] at hl hu
    have l := lower_frequency (hy B) t N
    have u := upper_frequency x (y B) t η N
    have hbad := (htail B hB η hη N).trans herr
    constructor <;> linarith
  refine ⟨max Nl Nu, ?_⟩
  intro i hi j hj
  have h₁ := bracket i hi
  have h₂ := bracket j hj
  rw [Real.dist_eq, abs_lt]
  dsimp [a] at h₁ h₂
  constructor <;> linarith

/-- The same windows identify the density as the limit of the finite threshold masses.
Consequently a uniform numerical enclosure for those masses bounds the registered limit. -/
theorem finite_laws_approach_density (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) (D : ℕ → ℝ → ℝ) (t d : ℝ)
    (hd : Tendsto (proportion (fun n => t < x n)) atTop (𝓝 d))
    (hy : ∀ B n, y B n ≤ x n)
    (hD : ∀ B z, Tendsto (proportion (fun n => z < y B n)) atTop (𝓝 (D B z)))
    (htail : ∀ B, 0 < B → ∀ η : ℝ, 0 < η → ∀ N,
      proportion (fun n => η ≤ x n-y B n) N ≤ 1 / ((B : ℝ)*η))
    (hwindow : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ B : ℕ in atTop, D B (t-η) ≤ D B t + ε) :
    Tendsto (fun B => D B t) atTop (𝓝 d) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η,hη,hw⟩ := hwindow (ε/3) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (1/((ε/3)*η))
  filter_upwards [hw, eventually_ge_atTop k] with B hw hB
  have hbig : 1/((ε/3)*η) < (B : ℝ) := hk.trans_le (by exact_mod_cast hB)
  have hpos : (0 : ℝ) < B := lt_trans (by positivity) hbig
  have hsmall : 1/((B : ℝ)*η) ≤ ε/3 := by
    apply (div_le_iff₀ (mul_pos hpos hη)).mpr
    have := (div_lt_iff₀ (show 0 < ε/3*η by positivity)).mp hbig
    nlinarith only [this]
  have lower : D B t ≤ d := le_of_tendsto_of_tendsto' (hD B t) hd (lower_frequency (hy B) t)
  have upper : d ≤ D B (t-η) + 1/((B : ℝ)*η) := by
    apply le_of_tendsto_of_tendsto' hd ((hD B (t-η)).add_const _)
    intro N
    apply (upper_frequency x (y B) t η N).trans
    exact add_le_add_right (htail B (by exact_mod_cast hpos) η hη N) _
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr lower)]
  linarith

end InfinitaryDensity

namespace NonunitaryDensity
open Filter Topology InfinitaryDensity

theorem truncated_prime_density (f : Finset ℕ) (hf : ∀ p ∈ f, p.Prime) (B : ℕ) (z : ℝ) :
    Tendsto (proportion (fun n => admissible f n ∧ z < finitePrimeLog B n)) atTop
      (𝓝 (squarefreeMass f * primeModel f B z)) := by
  classical
  let s := sievePrimes B \ f
  have h := pattern_threshold_density f s z hf
    (fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2) (Finset.sdiff_disjoint.symm)
  convert h using 1
  funext N
  unfold proportion
  congr 2
  apply congrArg Finset.card
  ext n
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro hn
  apply and_congr_right
  intro ha
  have hn' : n ≠ 0 := (Finset.mem_Ioc.mp hn).1.ne'
  have he : n.primeFactors.filter (· ≤ B) = observedSet s n := by
    ext p
    simp only [observedSet,s,sievePrimes,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_range,
      Nat.mem_primeFactors_of_ne_zero hn']
    constructor
    · rintro ⟨⟨hp,hdiv⟩,hb⟩
      exact ⟨⟨⟨by omega,hp⟩,fun hpf => ha.2 p hpf hdiv⟩,hdiv⟩
    · rintro ⟨⟨⟨hb,hp⟩,-⟩,hdiv⟩
      exact ⟨⟨hp,hdiv⟩,by omega⟩
  simp [finitePrimeLog,he]
  rfl

theorem squarefreeMass_unit (f : Finset ℕ) : 0 ≤ squarefreeMass f ∧ squarefreeMass f ≤ 1 := by
  constructor
  · apply ge_of_tendsto (sieveMass_tendsto f)
    exact Eventually.of_forall (fun _ => Finset.prod_nonneg
      (fun _ h => (sieveFactors_unit f (Finset.mem_filter.mp h).2).1))
  · apply le_of_tendsto (sieveMass_tendsto f)
    exact Eventually.of_forall (fun _ => Finset.prod_le_one
      (fun _ h => (sieveFactors_unit f (Finset.mem_filter.mp h).2).1)
      (fun _ h => (sieveFactors_unit f (Finset.mem_filter.mp h).2).2))

theorem primeModel_anti (f : Finset ℕ) (B : ℕ) {u v : ℝ} (huv : u ≤ v) :
    primeModel f B v ≤ primeModel f B u := by
  apply Finset.sum_le_sum
  intro b _
  apply mul_le_mul_of_nonneg_left
  · dsimp only
    split_ifs <;> grind
  · apply Finset.prod_nonneg
    intro p hp
    split <;> positivity

end NonunitaryDensity

namespace NonunitaryDensity
open Filter Topology InfinitaryDensity

/-- For every fixed squarefull component, the logarithmic product on the
remaining squarefree integers has a natural density at every threshold.
The finite Bernoulli models approach the very same density. -/
theorem full_prime_density (f : Finset ℕ) (hf : ∀ p ∈ f, p.Prime) (t : ℝ) :
    ∃ d : ℝ, Tendsto (proportion (fun n => admissible f n ∧ t < fullPrimeLog n)) atTop (𝓝 d) ∧
      Tendsto (fun B => squarefreeMass f * primeModel f B t) atTop (𝓝 d) := by
  classical
  let e := min 0 t - 1
  have het : e < t := by dsimp [e]; linarith [min_le_right (0:ℝ) t]
  have he0 : e < 0 := by dsimp [e]; linarith [min_le_left (0:ℝ) t]
  let x := fun n => if admissible f n then fullPrimeLog n else e
  let y := fun B n => if admissible f n then finitePrimeLog B n else e
  let D := fun B z => if z < e then 1 else squarefreeMass f * primeModel f B z
  have hxy B n : y B n ≤ x n := by
    dsimp [x,y]; split <;> simp [finitePrimeLog_le]
  have hD (B z) : Tendsto (proportion (fun n => z < y B n)) atTop (𝓝 (D B z)) := by
    dsimp [D]; split
    next hz =>
      have hyall n : z < y B n := by
        dsimp [y]; split
        · have h : 0 ≤ finitePrimeLog B n := by
            unfold finitePrimeLog powerLog
            exact Finset.sum_nonneg (fun p _ => Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
          linarith
        · exact hz
      apply (tendsto_const_nhds (x := (1:ℝ))).congr'
      filter_upwards [eventually_ge_atTop 1] with N hN
      simp [proportion,hyall,Nat.ne_of_gt hN]
    next hz =>
      convert truncated_prime_density f hf B z using 1
      congr 1
      funext n
      dsimp [y]; split <;> grind
  have herr (B) (hB : 0 < B) (η : ℝ) (hη : 0 < η) (N) :
      proportion (fun n => η ≤ x n - y B n) N ≤ 1/((B:ℝ)*η) := by
    apply le_trans _ (primeLog_tail_frequency B N hB η hη)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn,hh⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hn,?_⟩
    dsimp [x,y] at hh; split at hh <;> grind
  have hw (ε : ℝ) (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧
      ∀ᶠ B : ℕ in atTop, D B (t-η) ≤ D B t + ε := by
    obtain ⟨η,hη,hw⟩ := primeModel_windows f t ε hε
    let δ := min η ((t-e)/2)
    have hδ : 0 < δ := lt_min hη (by linarith)
    have h₁ : δ ≤ η := min_le_left .. 
    have h₂ : δ ≤ (t-e)/2 := min_le_right ..
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hw] with B hB
    simp only [D,if_neg (by linarith : ¬t-δ < e),if_neg het.not_gt]
    have h := (primeModel_anti f B (show t-η ≤ t-δ by linarith)).trans hB
    have hm := squarefreeMass_unit f
    nlinarith [mul_le_mul_of_nonneg_left h hm.1, mul_le_mul_of_nonneg_right hm.2 hε.le]
  obtain ⟨d,hd⟩ := density_from_truncations x y D t hxy hD herr hw
  have hm := finite_laws_approach_density x y D t d hd hxy hD herr hw
  refine ⟨d,?_,by simpa only [D,if_neg het.not_gt] using hm⟩
  convert hd using 1
  congr 1
  funext n
  dsimp [x]; split <;> grind

end NonunitaryDensity

namespace NonunitaryDensity

/-- Product of the full prime powers whose primes meet a specified condition. -/
private def selectedPart (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  (n.factorization.filter P).prod (· ^ ·)

private theorem selected_le (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    n.factorization.filter P ≤ n.factorization := by
  intro p
  rw [Finsupp.filter_apply]
  split <;> omega

private theorem selected_exponent (n p : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (selectedPart n P).factorization p = if P p then n.factorization p else 0 := by
  rw [selectedPart, Nat.factorization_prod_pow_eq_self_of_le_factorization (selected_le n P),
    Finsupp.filter_apply]

private theorem selected_dvd (n : ℕ) (P : ℕ → Prop) [DecidablePred P] : selectedPart n P ∣ n :=
  Nat.prod_pow_dvd_of_le_factorization (selected_le n P)

/-- The full powers at the primes dividing n at least twice. -/
def squarefullCore (n : ℕ) : ℕ := selectedPart n (fun p => 2 ≤ n.factorization p)

/-- The product of the primes dividing n exactly once. -/
def squarefreePart (n : ℕ) : ℕ := selectedPart n (fun p => n.factorization p = 1)

theorem core_exponent (n p : ℕ) :
    (squarefullCore n).factorization p = if 2 ≤ n.factorization p then n.factorization p else 0 :=
  selected_exponent n p _

theorem squarefreePart_exponent (n p : ℕ) :
    (squarefreePart n).factorization p = if n.factorization p = 1 then n.factorization p else 0 :=
  selected_exponent n p _

/-- A squarefull core with a coprime squarefree multiplier. -/
def CoreDecomposition (n c m : ℕ) : Prop :=
  n = c*m ∧ (∀ p : ℕ, p.Prime → p ∣ c → p^2 ∣ c) ∧ Squarefree m ∧ c.Coprime m

theorem canonical_core_decomposition {n : ℕ} (hn : 0 < n) :
    CoreDecomposition n (squarefullCore n) (squarefreePart n) := by
  have hc : squarefullCore n ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' (selected_dvd n _)
  have hm : squarefreePart n ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' (selected_dvd n _)
  refine ⟨?_,?_,?_,?_⟩
  · apply Nat.eq_of_factorization_eq hn.ne' (mul_ne_zero hc hm)
    intro p
    rw [Nat.factorization_mul hc hm, Finsupp.add_apply, core_exponent, squarefreePart_exponent]
    split <;> split <;> omega
  · intro p hp hd
    have hpos := hp.factorization_pos_of_dvd hc hd
    apply (hp.pow_dvd_iff_le_factorization hc).mpr
    rw [core_exponent] at hpos ⊢
    split at hpos <;> simp_all
  · apply (Nat.squarefree_iff_factorization_le_one hm).mpr
    intro p
    rw [squarefreePart_exponent]
    split <;> omega
  · apply Nat.coprime_of_dvd
    intro p hp hd hd'
    have a := hp.factorization_pos_of_dvd hc hd
    have b := hp.factorization_pos_of_dvd hm hd'
    rw [core_exponent] at a
    rw [squarefreePart_exponent] at b
    split at a <;> split at b <;> omega

theorem core_decomposition_eq {n c m : ℕ} (hn : 0 < n) (h : CoreDecomposition n c m) :
    c = squarefullCore n ∧ m = squarefreePart n := by
  obtain ⟨hncm,hc,hfree,hcop⟩ := h
  have hcn : c ≠ 0 := by rintro rfl; simp [hncm] at hn
  have hmn : m ≠ 0 := hfree.ne_zero
  have hcore : squarefullCore n ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' (selected_dvd n _)
  have hcEq : c = squarefullCore n := by
    apply Nat.eq_of_factorization_eq hcn hcore
    intro p
    rw [core_exponent]
    have hadd : n.factorization p = c.factorization p + m.factorization p := by
      rw [hncm, Nat.factorization_mul hcn hmn, Finsupp.add_apply]
    have hmle := (Nat.squarefree_iff_factorization_le_one hmn).mp hfree p
    by_cases hpc : c.factorization p = 0
    · have : n.factorization p < 2 := by omega
      simp [not_le.mpr this,hpc]
    · have hmem : p ∈ c.primeFactors := by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hpc
      obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp hmem
      have he := (hp.pow_dvd_iff_le_factorization hcn).mp (hc p hp hpd)
      have hm0 : m.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hpm
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd hpm)
      rw [if_pos (show 2 ≤ n.factorization p by omega), hadd, hm0, add_zero]
  obtain ⟨hprod,_⟩ := canonical_core_decomposition hn
  exact ⟨hcEq, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hcn)
    (by rw [← hncm, hcEq, ← hprod])⟩

/-- Each positive integer occurs in exactly one squarefull-core stratum. -/
theorem existsUnique_core_decomposition {n : ℕ} (hn : 0 < n) :
    ∃! z : ℕ × ℕ, CoreDecomposition n z.1 z.2 := by
  refine ⟨(squarefullCore n,squarefreePart n),canonical_core_decomposition hn,?_⟩
  intro z hz
  exact Prod.ext (core_decomposition_eq hn hz).1 (core_decomposition_eq hn hz).2

/-- Membership in a stratum can equally be tested by an existential multiplier. -/
theorem core_fiber_iff {n c : ℕ} (hn : 0 < n) :
    squarefullCore n = c ↔ ∃ m, CoreDecomposition n c m := by
  constructor
  · rintro rfl
    exact ⟨_,canonical_core_decomposition hn⟩
  · rintro ⟨m,hm⟩
    exact (core_decomposition_eq hn hm).1.symm

/-- Uniform counting bound for dominated summation over squarefull cores. -/
theorem core_fiber_card_le {N c : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.Ioc 0 N) :
    (s.filter (fun n => squarefullCore n = c)).card ≤ N/c := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hns,hcn⟩ := Finset.mem_filter.mp hn
  apply Finset.mem_filter.mpr
  exact ⟨hs hns,hcn ▸ (selected_dvd n (fun p => 2 ≤ n.factorization p))⟩


end NonunitaryDensity

namespace UnitaryDensity
open NonunitaryDensity
open OMA.S_oeis_a302993 InfinitaryDensity Filter Topology

theorem coprime_iff_avoids_core {c : ℕ} (hc : 0<c) (m : ℕ) :
    c.Coprime m ↔ ∀ p∈c.primeFactors, ¬p∣m := by
  constructor
  · intro h p hp hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,Nat.prime_of_mem_primeFactors hp,
      Nat.dvd_of_mem_primeFactors hp,hd⟩) h
  · intro h
    by_contra hn
    obtain ⟨p,hp,hd,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hc.ne'⟩) hm

/-- In a nonzero core stratum the multiplier meets a strict logarithmic threshold. -/
theorem core_abundance_iff_log {c m : ℕ} (hc : 0<c) (hu : 0<usigma c)
    (hm : Squarefree m) (hcm : c.Coprime m) :
    2*c*m < usigma (c*m) ↔ Real.log (2*(c:ℝ)/usigma c) < fullPrimeLog m := by
  let G := ∏ p∈m.primeFactors, (1+1/(p:ℝ))
  have hG : 0<G := Finset.prod_pos (fun p _ => by positivity)
  have he : Real.log G = fullPrimeLog m :=
    Real.log_prod (fun p hp => by positivity : ∀ p∈m.primeFactors, (1+1/(p:ℝ))≠0)
  have hc' : (0:ℝ)<c := by exact_mod_cast hc
  have hu' : (0:ℝ)<usigma c := by exact_mod_cast hu
  have hm' : (0:ℝ)< m := by exact_mod_cast Nat.pos_of_ne_zero hm.ne_zero
  rw [← he, Real.log_lt_log_iff (by positivity) hG,div_lt_iff₀ hu']
  have H := usigma_ratio_mul_squarefree hcm hm
  change (usigma (c*m):ℝ)/(c*m) = (usigma c:ℝ)/c*G at H
  have hE : (usigma (c*m):ℝ) = (usigma c:ℝ)*m*G := by
    calc
      _ = ((usigma c:ℝ)/c*G)*(c*m) := (div_eq_iff (mul_ne_zero hc'.ne' hm'.ne')).mp H
      _ = _ := by field_simp
  rw [show (2*c*m < usigma (c*m)) ↔ (2*(c:ℝ)*m < (usigma (c*m):ℝ)) by exact_mod_cast Iff.rfl,hE]
  rw [show (usigma c:ℝ)*m*G = (G*usigma c)*m by ring, mul_lt_mul_iff_left₀ hm']

theorem core_not_abundant_of_zero {c m : ℕ} (hu : usigma c=0) (hm : Squarefree m)
    (hcm : c.Coprime m) : ¬ 2*c*m < usigma (c*m) := by
  simp [usigma_mul_squarefree hcm hm,hu]

open Classical in
/-- Dilation by a positive integer is a bijection between the two finite samples. -/
theorem dilation_card (c N : ℕ) (hc : 0<c) (P : ℕ → Prop) :
    ((Finset.Ioc 0 N).filter (fun n => ∃ m, n = c*m ∧ P m)).card =
      ((Finset.Ioc 0 (N/c)).filter P).card := by
  classical
  symm
  apply Finset.card_bij (fun m _ => c*m)
  · intro m hm
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hm
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.mul_pos hc h₁,
      by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hc).mp h₂⟩,m,rfl,hp⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hc h
  · intro n hn
    obtain ⟨hi,m,rfl,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_Ioc.mp hi
    have hm : 0< m := Nat.pos_of_mul_pos_left hp₁
    exact ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm,(Nat.le_div_iff_mul_le hc).mpr
      (by simpa [Nat.mul_comm] using hp₂)⟩,hp⟩,rfl⟩

theorem dilation_density {c : ℕ} (hc : 0<c) (P : ℕ → Prop) {δ : ℝ}
    (h : Tendsto (proportion P) atTop (𝓝 δ)) :
    Tendsto (proportion (fun n => ∃ m, n=c*m ∧ P m)) atTop (𝓝 (δ/c)) := by
  classical
  have ht := h.comp (Nat.tendsto_div_const_atTop hc.ne')
  have hfloor : Tendsto (fun N : ℕ => ((N/c:ℕ):ℝ)/N) atTop (𝓝 (1/(c:ℝ))) := by
    have hc' : 0<(c:ℝ) := by exact_mod_cast hc
    have htop : Tendsto (fun N : ℕ => (N:ℝ)/c) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const hc'
    have H := (tendsto_nat_floor_div_atTop (R := ℝ)).comp htop
    convert H.div_const (c:ℝ) using 1
    ext N
    simp only [Function.comp_apply,Nat.floor_div_natCast,Nat.floor_natCast]
    by_cases hz : (N:ℝ)=0 <;> field_simp
  have H := (ht.mul hfloor)
  rw [mul_one_div] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop c] with N hN
  have hn : 0 < N/c := (Nat.le_div_iff_mul_le hc).mpr (by simpa using hN)
  simp only [Function.comp_apply,proportion,dilation_card c N hc P]
  field_simp

/-- The floor-scaled law for the actual core fiber of the registered abundance predicate. -/
theorem fixed_core_density {c : ℕ} (hc : 0<c)
    (hcfull : ∀ p : ℕ, p.Prime → p∣c → p^2∣c) {δ : ℝ}
    (h : Tendsto (proportion (fun m => Squarefree m ∧ c.Coprime m ∧ 2*c*m < usigma (c*m)))
      atTop (𝓝 δ)) :
    Tendsto (proportion (fun n => squarefullCore n=c ∧ 2*n < usigma n)) atTop (𝓝 (δ/c)) := by
  have H := dilation_density hc _ h
  apply H.congr'
  filter_upwards with N
  unfold proportion
  apply congrArg (fun t : Finset ℕ => (t.card:ℝ)/N)
  ext n
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro hn
  have hn' := (Finset.mem_Ioc.mp hn).1
  constructor
  · rintro ⟨m,rfl,hm,hcm,hA⟩
    exact ⟨(core_fiber_iff hn').mpr ⟨m,rfl,hcfull,hm,hcm⟩,by simpa [Nat.mul_assoc] using hA⟩
  · rintro ⟨hf,hA⟩
    obtain ⟨m,he,_,hm,hcm⟩ := (core_fiber_iff hn').mp hf
    exact ⟨m,he,hm,hcm,by simpa [he,Nat.mul_assoc] using hA⟩

end UnitaryDensity

namespace NonunitaryDensity

/-- Every positive squarefull integer is a square times a cube with squarefree base. -/
theorem squarefull_representation {n : ℕ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Squarefree v ∧ n = u^2*v^3 := by
  obtain ⟨a,b,ha,hb,hab,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hd : a ∣ b := by
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hb.ne']
    intro p hp
    obtain ⟨pp,pa,-⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨pp,?_,hb.ne'⟩
    obtain ⟨t,ht⟩ := pa
    have he : n = p * (b^2*t) := by rw [← hab,ht]; ring
    have hd₂ := h p pp (he ▸ dvd_mul_right p (b^2*t))
    rw [he, pow_two, Nat.mul_dvd_mul_iff_left pp.pos] at hd₂
    rcases pp.dvd_mul.mp hd₂ with H | H
    · exact pp.dvd_of_dvd_pow H
    · have hbad : p*p ∣ a := ht ▸ Nat.mul_dvd_mul_left p H
      exact (pp.ne_one (Nat.isUnit_iff.mp (hs p hbad))).elim
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,a,?_,ha,hs,?_⟩
  · by_contra! hz
    have : u = 0 := by omega
    simp [hu,this] at hb
  · rw [← hab,hu]
    ring

/-- Reciprocal masses of the squarefull components form a convergent series. -/
theorem squarefull_reciprocal_summable :
    Summable (fun n : {n : ℕ // 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n} =>
      ((n.val : ℝ))⁻¹) := by
  classical
  let C := {n : ℕ // 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n}
  have rep (n : C) : ∃ z : ℕ × ℕ, n.val = z.1^2*z.2^3 := by
    obtain ⟨u,v,-,-,-,h⟩ := squarefull_representation n.property.1 n.property.2
    exact ⟨(u,v),h⟩
  choose f hf using rep
  have hinj : Function.Injective f := fun a b h => Subtype.ext ((hf a).trans (h ▸ (hf b).symm))
  have s₂ := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
  have s₃ := Real.summable_nat_pow_inv.mpr (by decide : 1 < 3)
  have H := (summable_mul_of_summable_norm s₂.norm s₃.norm).comp_injective hinj
  apply H.congr
  intro n
  change (((f n).1:ℝ)^2)⁻¹ * (((f n).2:ℝ)^3)⁻¹ = ((n.val:ℝ))⁻¹
  rw [hf n]
  push_cast
  ring

end NonunitaryDensity

namespace UnitaryDensity
open NonunitaryDensity

open Filter Topology
open OMA.S_oeis_a302993

abbrev SquarefullIndex := {c : ℕ // 0 < c ∧ ∀ p : ℕ, p.Prime → p ∣ c → p^2 ∣ c}

private def coreIndex (n : ℕ) : SquarefullIndex :=
  if h : 0 < n then
    let hd := canonical_core_decomposition h
    ⟨squarefullCore n,Nat.pos_of_dvd_of_pos ⟨squarefreePart n,hd.1⟩ h, hd.2.1⟩
  else
    ⟨1,by decide,fun p hp hpd => (hp.not_dvd_one hpd).elim⟩

private theorem coreIndex_eq {n : ℕ} (hn : 0 < n) (c : SquarefullIndex) :
    coreIndex n = c ↔ squarefullCore n = c.val := by
  rw [Subtype.ext_iff]
  simp [coreIndex,hn]

private theorem count_core_sum {N : ℕ} (s : Finset ℕ) (hs : s ⊆ Finset.Ioc 0 N) :
    (∑' c : SquarefullIndex, (((s.filter (fun n => squarefullCore n = c.val)).card : ℝ)/N)) =
      (s.card : ℝ)/N := by
  classical
  have eqf (c : SquarefullIndex) :
      s.filter (fun n => squarefullCore n = c.val) = s.filter (fun n => coreIndex n = c) := by
    apply Finset.filter_congr
    intro n hn
    exact (coreIndex_eq (Finset.mem_Ioc.mp (hs hn)).1 c).symm
  simp_rw [eqf]
  rw [tsum_eq_sum (s := s.image coreIndex)]
  · rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_eq_sum_card_image coreIndex s]
  · intro c hc
    have hempty : s.filter (fun n => coreIndex n = c) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro n hn he
      exact hc (he ▸ Finset.mem_image_of_mem coreIndex hn)
    simp [hempty]

/-- Fixed-core densities can be summed, because the counts are dominated
uniformly by the summable reciprocals of the positive squarefull numbers. -/
theorem density_sum_of_core_fibers (s : ℕ → Finset ℕ) (hs : ∀ N, s N ⊆ Finset.Ioc 0 N)
    (d : SquarefullIndex → ℝ)
    (hf : ∀ c : SquarefullIndex, Tendsto
      (fun N : ℕ => (((s N).filter (fun n => squarefullCore n = c.val)).card : ℝ)/N) atTop (𝓝 (d c))) :
    Tendsto (fun N : ℕ => ((s N).card : ℝ)/N) atTop (𝓝 (∑' c, d c)) := by
  have H := tendsto_tsum_of_dominated_convergence squarefull_reciprocal_summable hf (by
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro c
    have hc : 0 < (c.val : ℝ) := Nat.cast_pos.mpr c.property.1
    have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb := core_fiber_card_le (hs N) (c := c.val)
    have hmul : (s N |>.filter (fun n => squarefullCore n=c.val)).card * c.val ≤ N :=
      (Nat.mul_le_mul_right c.val hb).trans (Nat.div_mul_le_self N c.val)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← one_div, div_le_div_iff₀ hN' hc, one_mul]
    exact_mod_cast hmul)
  apply H.congr'
  exact Filter.Eventually.of_forall (fun N => count_core_sum (s N) (hs N))

/-- The inclusive positive sample used in each natural-density calculation. -/
def abundantThrough (N : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 N).filter (fun n => 2*n < usigma n)

private def abundantBelow (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => 2*n < usigma n)

private theorem endpoint_count (N : ℕ) :
    (abundantBelow N).card ≤ (abundantThrough N).card ∧
    (abundantThrough N).card ≤ (abundantBelow N).card+1 := by
  have hi : abundantThrough N = abundantBelow (N+1) := by
    ext n
    by_cases h : n = 0
    · subst n
      unfold abundantThrough abundantBelow
      rw [Finset.mem_filter, Finset.mem_filter]
      simp [usigma]
    · simp only [abundantThrough,abundantBelow,Finset.mem_filter,Finset.mem_Ioc,Finset.mem_range]
      omega
  rw [hi]
  simp only [abundantBelow,Finset.range_add_one, Finset.filter_insert]
  split <;> simp

/-- The density obtained from inclusive positive core counts gives the limit
of the registered sequence counting entries strictly below each power of ten. -/
theorem registered_limit_of_core_fibers (d : SquarefullIndex → ℝ)
    (hf : ∀ c : SquarefullIndex, Tendsto
      (fun N : ℕ => (((abundantThrough N).filter (fun n => squarefullCore n = c.val)).card : ℝ)/N)
      atTop (𝓝 (d c))) :
    Tendsto (fun n : ℕ => (a n : ℝ)/(10:ℝ)^n) atTop (𝓝 (∑' c, d c)) := by
  have hall := density_sum_of_core_fibers abundantThrough (fun _ => Finset.filter_subset _ _) d hf
  have herr : Tendsto (fun N : ℕ => ((abundantThrough N).card : ℝ)/N -
      ((abundantBelow N).card : ℝ)/N) atTop (𝓝 0) := by
    apply squeeze_zero _ _ tendsto_one_div_atTop_nhds_zero_nat
    · intro N
      rw [← sub_div]
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (endpoint_count N).1)) (Nat.cast_nonneg N)
    · intro N
      rw [← sub_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
      have H : ((abundantThrough N).card : ℝ) ≤ ((abundantBelow N).card : ℝ)+1 :=
        by exact_mod_cast (endpoint_count N).2
      linarith
  have hbelow : Tendsto (fun N : ℕ => ((abundantBelow N).card : ℝ)/N) atTop (𝓝 (∑' c, d c)) := by
    simpa only [sub_sub_cancel, sub_zero] using hall.sub herr
  simpa [Function.comp_def,abundantBelow,a] using
    hbelow.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (10:ℕ)))


end UnitaryDensity

namespace UnitaryDensity
open NonunitaryDensity

open Filter Topology InfinitaryDensity OMA.S_oeis_a302993

/-- The finite admissible-multiplier probability at a fixed squarefull core. -/
noncomputable def coreMultiplierModel (c : SquarefullIndex) (B : ℕ) : ℝ :=
  if usigma c.val = 0 then 0 else squarefreeMass c.val.primeFactors *
    primeModel c.val.primeFactors B (Real.log (2*(c.val:ℝ)/usigma c.val))

/-- The core contribution is its limiting multiplier mass divided by the core. -/
noncomputable def coreContribution (c : SquarefullIndex) : ℝ :=
  limUnder atTop (coreMultiplierModel c) / c.val

private theorem multiplier_limits (c : SquarefullIndex) :
    ∃ d : ℝ, Tendsto (coreMultiplierModel c) atTop (𝓝 d) ∧
      Tendsto (proportion (fun m => Squarefree m ∧ c.val.Coprime m ∧ 2*c.val*m < usigma (c.val*m)))
        atTop (𝓝 d) := by
  by_cases hzero : usigma c.val=0
  · have he : coreMultiplierModel c = fun _ => 0 := funext (fun B => by simp [coreMultiplierModel,hzero])
    refine ⟨0,he ▸ tendsto_const_nhds,?_⟩
    have hfalse (m : ℕ) : ¬ (Squarefree m ∧ c.val.Coprime m ∧ 2*c.val*m < usigma (c.val*m)) := by
      rintro ⟨hm,hc,h⟩
      exact core_not_abundant_of_zero hzero hm hc h
    apply (tendsto_const_nhds (x := (0:ℝ))).congr
    intro N
    simp [proportion,hfalse]
  · let t := Real.log (2*(c.val:ℝ)/usigma c.val)
    obtain ⟨d,hEmp,hModel⟩ := full_prime_density c.val.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) t
    refine ⟨d,hModel.congr (fun B => by simp [coreMultiplierModel,hzero,t]),?_⟩
    have he : (fun m => admissible c.val.primeFactors m ∧ t < fullPrimeLog m) =
        (fun m => Squarefree m ∧ c.val.Coprime m ∧ 2*c.val*m < usigma (c.val*m)) := by
      funext m
      apply propext
      constructor
      · rintro ⟨⟨hm,havoid⟩,ht⟩
        have hc := (coprime_iff_avoids_core c.property.1 m).mpr havoid
        exact ⟨hm,hc,(core_abundance_iff_log c.property.1 (Nat.pos_of_ne_zero hzero) hm hc).mpr ht⟩
      · rintro ⟨hm,hc,ht⟩
        exact ⟨⟨hm,(coprime_iff_avoids_core c.property.1 m).mp hc⟩,
          (core_abundance_iff_log c.property.1 (Nat.pos_of_ne_zero hzero) hm hc).mp ht⟩
    rw [← he]
    exact hEmp

theorem core_model_tendsto (c : SquarefullIndex) :
    Tendsto (fun B => coreMultiplierModel c B/c.val) atTop (𝓝 (coreContribution c)) := by
  obtain ⟨d,hm,_⟩ := multiplier_limits c
  simpa [coreContribution,hm.limUnder_eq] using hm.div_const (c.val:ℝ)

theorem core_contribution_density (c : SquarefullIndex) :
    Tendsto (fun N : ℕ =>
      (((abundantThrough N).filter (fun n => squarefullCore n = c.val)).card:ℝ)/N)
      atTop (𝓝 (coreContribution c)) := by
  obtain ⟨d,hmodel,hcount⟩ := multiplier_limits c
  rw [coreContribution,hmodel.limUnder_eq]
  have H := fixed_core_density c.property.1 c.property.2 hcount
  apply H.congr'
  filter_upwards with N
  unfold proportion abundantThrough
  apply congrArg (fun s : Finset ℕ => (s.card:ℝ)/N)
  ext n
  simp only [Finset.mem_filter]
  tauto

/-- The fixed-core series converges absolutely, dominated by the reciprocal-squarefull series. -/
theorem coreContribution_summable : Summable coreContribution := by
  apply Summable.of_norm_bounded squarefull_reciprocal_summable
  intro c
  obtain ⟨d,hm,hcount⟩ := multiplier_limits c
  have hd₀ : 0 ≤ d := ge_of_tendsto hcount <| Filter.Eventually.of_forall fun N => by
    unfold proportion
    positivity
  have hd₁ : d ≤ 1 := le_of_tendsto hcount <| Filter.Eventually.of_forall fun N => by
    unfold proportion
    by_cases hz : N=0
    · simp [hz]
    · apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hz)).mpr
      apply Nat.cast_le.mpr
      apply le_trans _ (show (Finset.Ioc 0 N).card ≤ N by simp)
      exact @Finset.card_filter_le ℕ (Finset.Ioc 0 N) _ (fun k => Classical.propDecidable _)
  have hc : (0:ℝ)<c.val := by exact_mod_cast c.property.1
  rw [coreContribution,hm.limUnder_eq,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hd₀ hc.le),← one_div]
  exact div_le_div_of_nonneg_right hd₁ hc.le

/-- The exact density is the convergent sum of the limiting finite-model contributions. -/
noncomputable def unitaryAbundantDensity : ℝ := ∑' c : SquarefullIndex, coreContribution c

theorem natural_abundant_density :
    Tendsto (fun N : ℕ => ((abundantThrough N).card:ℝ)/N)
      atTop (𝓝 unitaryAbundantDensity) :=
  density_sum_of_core_fibers abundantThrough (fun _ => Finset.filter_subset _ _) coreContribution core_contribution_density

/-- The sequence of the original A307823 statement converges to the same explicit sum. -/
theorem registered_abundant_density :
    Tendsto (fun n : ℕ => (a n:ℝ)/(10:ℝ)^n) atTop (𝓝 unitaryAbundantDensity) :=
  registered_limit_of_core_fibers coreContribution core_contribution_density

end UnitaryDensity

namespace UnitaryDensity
open Filter Topology NonunitaryDensity InfinitaryDensity UnitaryGrid OMA.S_oeis_a302993

private def passes (up : Bool) (s B N : ℕ) :=
  (Finset.Ioc 0 N).filter (fun n => finalTest up (UnitaryPacked.cap up s) (endScore up s B n))

open Classical in
private theorem lower_sample (N : ℕ) :
    ((passes false 2520 350 N).card:ℝ)/N ≤ ((abundantThrough N).card:ℝ)/N +
      (((Finset.Ioc 0 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ 350)).card:ℝ)/N := by
  classical
  let S := (Finset.Ioc 0 N).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ 350)
  have sub : passes false 2520 350 N ⊆ abundantThrough N ∪ S := by
    intro n hn
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hn
    by_cases hs : ∀ p ∈ n.primeFactors, p ≤ 350
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hs⟩)
    · push Not at hs
      obtain ⟨p,hp,hpB⟩ := hs
      have hpos := (Finset.mem_Ioc.mp hi).1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hi,lower_proxy_of_extra_prime 350 hpos hp hpB (lower_pass_log hpos ht)⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast h

private theorem upper_sample (N : ℕ) (hN : 0<N) :
    ((abundantThrough N).card:ℝ)/N + ((passes true 200 1600 N).card:ℝ)/N ≤ 1 + 1/200 := by
  classical
  let U := passes true 200 1600 N
  let A := abundantThrough N
  let T := (Finset.Ioc 0 N).filter (fun n => (1:ℝ)/200 ≤ fullPrimeLog n - finitePrimeLog 1600 n)
  have sub : A ∩ U ⊆ T := by
    intro n hn
    obtain ⟨ha,hu⟩ := Finset.mem_inter.mp hn
    obtain ⟨hi,hab⟩ := Finset.mem_filter.mp ha
    have hpos := (Finset.mem_Ioc.mp hi).1
    have ht := upper_pass_log hpos (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨hi,(upper_proxy_or_tail 1600 hpos hab).resolve_left ht.not_gt⟩
  have hu : A ∪ U ⊆ Finset.Ioc 0 N :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard : (A ∪ U).card ≤ N := by simpa using Finset.card_le_card hu
  have htotal := Finset.card_union_add_card_inter A U
  have hsmall := Finset.card_le_card sub
  have h : A.card + U.card ≤ N + T.card := by omega
  have hreal : (A.card:ℝ) + U.card ≤ N + T.card := by exact_mod_cast h
  have hrat := div_le_div_of_nonneg_right hreal (Nat.cast_nonneg N)
  rw [add_div,add_div,div_self (Nat.cast_ne_zero.mpr hN.ne')] at hrat
  apply hrat.trans
  apply add_le_add le_rfl
  dsimp only [T]
  convert tail_frequency_1600 N using 1

theorem solve_with_tables
    (hl : UnitaryPacked.atScore (gridRows false 2520 (primeList 350)) 2520 2520 = 80708756561894931)
    (hu : UnitaryPacked.atScore (gridRows true 200 (primeList 1600)) 200 200 = 1071306953153767190) :
    type_of% @OMA.S_oeis_a302993.main := by
  have low := le_of_tendsto_of_tendsto' (pass_density false 2520 350)
    (natural_abundant_density.add (small_smooth_frequency 350)) lower_sample
  have high := le_of_tendsto (natural_abundant_density.add (pass_density true 200 1600))
    (by filter_upwards [eventually_ge_atTop 1] with N hN using upper_sample N hN)
  have lp := rows_sound false 2520 (by decide) (primeList 350)
    (fun p hp => (((listPrimes 350).2 p).mp hp).1) 2520 le_rfl (by decide)
  have up := rows_sound true 200 (by decide) (primeList 1600)
    (fun p hp => (((listPrimes 1600).2 p).mp hp).1) 200 le_rfl (by decide)
  rw [hl] at lp
  rw [hu] at up
  change (80708756561894931:ℝ) ≤ 1152921504606846976 * rowModel false 2520 (primeList 350) 2520 at lp
  change (1071306953153767190:ℝ) ≤ 1152921504606846976 * rowModel true 200 (primeList 1600) 200 at up
  refine ⟨unitaryAbundantDensity,?_,?_,registered_abundant_density⟩
  · linarith only [lp,low]
  · linarith only [up,high]

end UnitaryDensity

namespace UnitaryPacked
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row0 : {v : Nat // v = terminal false 2520} := by
  have h : terminal false 2520 = terminal false 2520 := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row1 : {v : Nat // v = advance false 2520 349 row0.val} := by
  have h : advance false 2520 349 row0.val = advance false 2520 349 row0.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row2 : {v : Nat // v = advance false 2520 347 row1.val} := by
  have h : advance false 2520 347 row1.val = advance false 2520 347 row1.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row3 : {v : Nat // v = advance false 2520 337 row2.val} := by
  have h : advance false 2520 337 row2.val = advance false 2520 337 row2.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row4 : {v : Nat // v = advance false 2520 331 row3.val} := by
  have h : advance false 2520 331 row3.val = advance false 2520 331 row3.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row5 : {v : Nat // v = advance false 2520 317 row4.val} := by
  have h : advance false 2520 317 row4.val = advance false 2520 317 row4.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row6 : {v : Nat // v = advance false 2520 313 row5.val} := by
  have h : advance false 2520 313 row5.val = advance false 2520 313 row5.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row7 : {v : Nat // v = advance false 2520 311 row6.val} := by
  have h : advance false 2520 311 row6.val = advance false 2520 311 row6.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row8 : {v : Nat // v = advance false 2520 307 row7.val} := by
  have h : advance false 2520 307 row7.val = advance false 2520 307 row7.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row9 : {v : Nat // v = advance false 2520 293 row8.val} := by
  have h : advance false 2520 293 row8.val = advance false 2520 293 row8.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row10 : {v : Nat // v = advance false 2520 283 row9.val} := by
  have h : advance false 2520 283 row9.val = advance false 2520 283 row9.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row11 : {v : Nat // v = advance false 2520 281 row10.val} := by
  have h : advance false 2520 281 row10.val = advance false 2520 281 row10.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row12 : {v : Nat // v = advance false 2520 277 row11.val} := by
  have h : advance false 2520 277 row11.val = advance false 2520 277 row11.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row13 : {v : Nat // v = advance false 2520 271 row12.val} := by
  have h : advance false 2520 271 row12.val = advance false 2520 271 row12.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row14 : {v : Nat // v = advance false 2520 269 row13.val} := by
  have h : advance false 2520 269 row13.val = advance false 2520 269 row13.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row15 : {v : Nat // v = advance false 2520 263 row14.val} := by
  have h : advance false 2520 263 row14.val = advance false 2520 263 row14.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row16 : {v : Nat // v = advance false 2520 257 row15.val} := by
  have h : advance false 2520 257 row15.val = advance false 2520 257 row15.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row17 : {v : Nat // v = advance false 2520 251 row16.val} := by
  have h : advance false 2520 251 row16.val = advance false 2520 251 row16.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row18 : {v : Nat // v = advance false 2520 241 row17.val} := by
  have h : advance false 2520 241 row17.val = advance false 2520 241 row17.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row19 : {v : Nat // v = advance false 2520 239 row18.val} := by
  have h : advance false 2520 239 row18.val = advance false 2520 239 row18.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row20 : {v : Nat // v = advance false 2520 233 row19.val} := by
  have h : advance false 2520 233 row19.val = advance false 2520 233 row19.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row21 : {v : Nat // v = advance false 2520 229 row20.val} := by
  have h : advance false 2520 229 row20.val = advance false 2520 229 row20.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row22 : {v : Nat // v = advance false 2520 227 row21.val} := by
  have h : advance false 2520 227 row21.val = advance false 2520 227 row21.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row23 : {v : Nat // v = advance false 2520 223 row22.val} := by
  have h : advance false 2520 223 row22.val = advance false 2520 223 row22.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row24 : {v : Nat // v = advance false 2520 211 row23.val} := by
  have h : advance false 2520 211 row23.val = advance false 2520 211 row23.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row25 : {v : Nat // v = advance false 2520 199 row24.val} := by
  have h : advance false 2520 199 row24.val = advance false 2520 199 row24.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row26 : {v : Nat // v = advance false 2520 197 row25.val} := by
  have h : advance false 2520 197 row25.val = advance false 2520 197 row25.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row27 : {v : Nat // v = advance false 2520 193 row26.val} := by
  have h : advance false 2520 193 row26.val = advance false 2520 193 row26.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row28 : {v : Nat // v = advance false 2520 191 row27.val} := by
  have h : advance false 2520 191 row27.val = advance false 2520 191 row27.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row29 : {v : Nat // v = advance false 2520 181 row28.val} := by
  have h : advance false 2520 181 row28.val = advance false 2520 181 row28.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row30 : {v : Nat // v = advance false 2520 179 row29.val} := by
  have h : advance false 2520 179 row29.val = advance false 2520 179 row29.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row31 : {v : Nat // v = advance false 2520 173 row30.val} := by
  have h : advance false 2520 173 row30.val = advance false 2520 173 row30.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row32 : {v : Nat // v = advance false 2520 167 row31.val} := by
  have h : advance false 2520 167 row31.val = advance false 2520 167 row31.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row33 : {v : Nat // v = advance false 2520 163 row32.val} := by
  have h : advance false 2520 163 row32.val = advance false 2520 163 row32.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row34 : {v : Nat // v = advance false 2520 157 row33.val} := by
  have h : advance false 2520 157 row33.val = advance false 2520 157 row33.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row35 : {v : Nat // v = advance false 2520 151 row34.val} := by
  have h : advance false 2520 151 row34.val = advance false 2520 151 row34.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row36 : {v : Nat // v = advance false 2520 149 row35.val} := by
  have h : advance false 2520 149 row35.val = advance false 2520 149 row35.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row37 : {v : Nat // v = advance false 2520 139 row36.val} := by
  have h : advance false 2520 139 row36.val = advance false 2520 139 row36.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row38 : {v : Nat // v = advance false 2520 137 row37.val} := by
  have h : advance false 2520 137 row37.val = advance false 2520 137 row37.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row39 : {v : Nat // v = advance false 2520 131 row38.val} := by
  have h : advance false 2520 131 row38.val = advance false 2520 131 row38.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row40 : {v : Nat // v = advance false 2520 127 row39.val} := by
  have h : advance false 2520 127 row39.val = advance false 2520 127 row39.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row41 : {v : Nat // v = advance false 2520 113 row40.val} := by
  have h : advance false 2520 113 row40.val = advance false 2520 113 row40.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row42 : {v : Nat // v = advance false 2520 109 row41.val} := by
  have h : advance false 2520 109 row41.val = advance false 2520 109 row41.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row43 : {v : Nat // v = advance false 2520 107 row42.val} := by
  have h : advance false 2520 107 row42.val = advance false 2520 107 row42.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row44 : {v : Nat // v = advance false 2520 103 row43.val} := by
  have h : advance false 2520 103 row43.val = advance false 2520 103 row43.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row45 : {v : Nat // v = advance false 2520 101 row44.val} := by
  have h : advance false 2520 101 row44.val = advance false 2520 101 row44.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row46 : {v : Nat // v = advance false 2520 97 row45.val} := by
  have h : advance false 2520 97 row45.val = advance false 2520 97 row45.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row47 : {v : Nat // v = advance false 2520 89 row46.val} := by
  have h : advance false 2520 89 row46.val = advance false 2520 89 row46.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row48 : {v : Nat // v = advance false 2520 83 row47.val} := by
  have h : advance false 2520 83 row47.val = advance false 2520 83 row47.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row49 : {v : Nat // v = advance false 2520 79 row48.val} := by
  have h : advance false 2520 79 row48.val = advance false 2520 79 row48.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row50 : {v : Nat // v = advance false 2520 73 row49.val} := by
  have h : advance false 2520 73 row49.val = advance false 2520 73 row49.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row51 : {v : Nat // v = advance false 2520 71 row50.val} := by
  have h : advance false 2520 71 row50.val = advance false 2520 71 row50.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row52 : {v : Nat // v = advance false 2520 67 row51.val} := by
  have h : advance false 2520 67 row51.val = advance false 2520 67 row51.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row53 : {v : Nat // v = advance false 2520 61 row52.val} := by
  have h : advance false 2520 61 row52.val = advance false 2520 61 row52.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row54 : {v : Nat // v = advance false 2520 59 row53.val} := by
  have h : advance false 2520 59 row53.val = advance false 2520 59 row53.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row55 : {v : Nat // v = advance false 2520 53 row54.val} := by
  have h : advance false 2520 53 row54.val = advance false 2520 53 row54.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row56 : {v : Nat // v = advance false 2520 47 row55.val} := by
  have h : advance false 2520 47 row55.val = advance false 2520 47 row55.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row57 : {v : Nat // v = advance false 2520 43 row56.val} := by
  have h : advance false 2520 43 row56.val = advance false 2520 43 row56.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row58 : {v : Nat // v = advance false 2520 41 row57.val} := by
  have h : advance false 2520 41 row57.val = advance false 2520 41 row57.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row59 : {v : Nat // v = advance false 2520 37 row58.val} := by
  have h : advance false 2520 37 row58.val = advance false 2520 37 row58.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row60 : {v : Nat // v = advance false 2520 31 row59.val} := by
  have h : advance false 2520 31 row59.val = advance false 2520 31 row59.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row61 : {v : Nat // v = advance false 2520 29 row60.val} := by
  have h : advance false 2520 29 row60.val = advance false 2520 29 row60.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row62 : {v : Nat // v = advance false 2520 23 row61.val} := by
  have h : advance false 2520 23 row61.val = advance false 2520 23 row61.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row63 : {v : Nat // v = advance false 2520 19 row62.val} := by
  have h : advance false 2520 19 row62.val = advance false 2520 19 row62.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row64 : {v : Nat // v = advance false 2520 17 row63.val} := by
  have h : advance false 2520 17 row63.val = advance false 2520 17 row63.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row65 : {v : Nat // v = advance false 2520 13 row64.val} := by
  have h : advance false 2520 13 row64.val = advance false 2520 13 row64.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row66 : {v : Nat // v = advance false 2520 11 row65.val} := by
  have h : advance false 2520 11 row65.val = advance false 2520 11 row65.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row67 : {v : Nat // v = advance false 2520 7 row66.val} := by
  have h : advance false 2520 7 row66.val = advance false 2520 7 row66.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row68 : {v : Nat // v = advance false 2520 5 row67.val} := by
  have h : advance false 2520 5 row67.val = advance false 2520 5 row67.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row69 : {v : Nat // v = advance false 2520 3 row68.val} := by
  have h : advance false 2520 3 row68.val = advance false 2520 3 row68.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def row70 : {v : Nat // v = advance false 2520 2 row69.val} := by
  have h : advance false 2520 2 row69.val = advance false 2520 2 row69.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
theorem lower_result : atScore row70.val 2520 2520 = 80708756561894931 := by decide +kernel
end UnitaryPacked

namespace UnitaryPacked
open UnitaryDensity
private theorem loStep (u : Bool) (s p : Nat) (ps : List Nat) (v w : Nat)
    (hs : gridRows u s ps = v) (hw : w = advance u s p v) :
    gridRows u s (p::ps) = w :=
  (congrArg (advance u s p) hs).trans hw.symm
private def lo0 : List Nat := []
private theorem loFold0 : gridRows false 2520 lo0 = row0.val := row0.property.symm
private def lo1 := 349 :: lo0
private theorem loFold1 : gridRows false 2520 lo1 = row1.val :=
  loStep false 2520 349 lo0 row0.val row1.val loFold0 row1.property
private def lo2 := 347 :: lo1
private theorem loFold2 : gridRows false 2520 lo2 = row2.val :=
  loStep false 2520 347 lo1 row1.val row2.val loFold1 row2.property
private def lo3 := 337 :: lo2
private theorem loFold3 : gridRows false 2520 lo3 = row3.val :=
  loStep false 2520 337 lo2 row2.val row3.val loFold2 row3.property
private def lo4 := 331 :: lo3
private theorem loFold4 : gridRows false 2520 lo4 = row4.val :=
  loStep false 2520 331 lo3 row3.val row4.val loFold3 row4.property
private def lo5 := 317 :: lo4
private theorem loFold5 : gridRows false 2520 lo5 = row5.val :=
  loStep false 2520 317 lo4 row4.val row5.val loFold4 row5.property
private def lo6 := 313 :: lo5
private theorem loFold6 : gridRows false 2520 lo6 = row6.val :=
  loStep false 2520 313 lo5 row5.val row6.val loFold5 row6.property
private def lo7 := 311 :: lo6
private theorem loFold7 : gridRows false 2520 lo7 = row7.val :=
  loStep false 2520 311 lo6 row6.val row7.val loFold6 row7.property
private def lo8 := 307 :: lo7
private theorem loFold8 : gridRows false 2520 lo8 = row8.val :=
  loStep false 2520 307 lo7 row7.val row8.val loFold7 row8.property
private def lo9 := 293 :: lo8
private theorem loFold9 : gridRows false 2520 lo9 = row9.val :=
  loStep false 2520 293 lo8 row8.val row9.val loFold8 row9.property
private def lo10 := 283 :: lo9
private theorem loFold10 : gridRows false 2520 lo10 = row10.val :=
  loStep false 2520 283 lo9 row9.val row10.val loFold9 row10.property
private def lo11 := 281 :: lo10
private theorem loFold11 : gridRows false 2520 lo11 = row11.val :=
  loStep false 2520 281 lo10 row10.val row11.val loFold10 row11.property
private def lo12 := 277 :: lo11
private theorem loFold12 : gridRows false 2520 lo12 = row12.val :=
  loStep false 2520 277 lo11 row11.val row12.val loFold11 row12.property
private def lo13 := 271 :: lo12
private theorem loFold13 : gridRows false 2520 lo13 = row13.val :=
  loStep false 2520 271 lo12 row12.val row13.val loFold12 row13.property
private def lo14 := 269 :: lo13
private theorem loFold14 : gridRows false 2520 lo14 = row14.val :=
  loStep false 2520 269 lo13 row13.val row14.val loFold13 row14.property
private def lo15 := 263 :: lo14
private theorem loFold15 : gridRows false 2520 lo15 = row15.val :=
  loStep false 2520 263 lo14 row14.val row15.val loFold14 row15.property
private def lo16 := 257 :: lo15
private theorem loFold16 : gridRows false 2520 lo16 = row16.val :=
  loStep false 2520 257 lo15 row15.val row16.val loFold15 row16.property
private def lo17 := 251 :: lo16
private theorem loFold17 : gridRows false 2520 lo17 = row17.val :=
  loStep false 2520 251 lo16 row16.val row17.val loFold16 row17.property
private def lo18 := 241 :: lo17
private theorem loFold18 : gridRows false 2520 lo18 = row18.val :=
  loStep false 2520 241 lo17 row17.val row18.val loFold17 row18.property
private def lo19 := 239 :: lo18
private theorem loFold19 : gridRows false 2520 lo19 = row19.val :=
  loStep false 2520 239 lo18 row18.val row19.val loFold18 row19.property
private def lo20 := 233 :: lo19
private theorem loFold20 : gridRows false 2520 lo20 = row20.val :=
  loStep false 2520 233 lo19 row19.val row20.val loFold19 row20.property
private def lo21 := 229 :: lo20
private theorem loFold21 : gridRows false 2520 lo21 = row21.val :=
  loStep false 2520 229 lo20 row20.val row21.val loFold20 row21.property
private def lo22 := 227 :: lo21
private theorem loFold22 : gridRows false 2520 lo22 = row22.val :=
  loStep false 2520 227 lo21 row21.val row22.val loFold21 row22.property
private def lo23 := 223 :: lo22
private theorem loFold23 : gridRows false 2520 lo23 = row23.val :=
  loStep false 2520 223 lo22 row22.val row23.val loFold22 row23.property
private def lo24 := 211 :: lo23
private theorem loFold24 : gridRows false 2520 lo24 = row24.val :=
  loStep false 2520 211 lo23 row23.val row24.val loFold23 row24.property
private def lo25 := 199 :: lo24
private theorem loFold25 : gridRows false 2520 lo25 = row25.val :=
  loStep false 2520 199 lo24 row24.val row25.val loFold24 row25.property
private def lo26 := 197 :: lo25
private theorem loFold26 : gridRows false 2520 lo26 = row26.val :=
  loStep false 2520 197 lo25 row25.val row26.val loFold25 row26.property
private def lo27 := 193 :: lo26
private theorem loFold27 : gridRows false 2520 lo27 = row27.val :=
  loStep false 2520 193 lo26 row26.val row27.val loFold26 row27.property
private def lo28 := 191 :: lo27
private theorem loFold28 : gridRows false 2520 lo28 = row28.val :=
  loStep false 2520 191 lo27 row27.val row28.val loFold27 row28.property
private def lo29 := 181 :: lo28
private theorem loFold29 : gridRows false 2520 lo29 = row29.val :=
  loStep false 2520 181 lo28 row28.val row29.val loFold28 row29.property
private def lo30 := 179 :: lo29
private theorem loFold30 : gridRows false 2520 lo30 = row30.val :=
  loStep false 2520 179 lo29 row29.val row30.val loFold29 row30.property
private def lo31 := 173 :: lo30
private theorem loFold31 : gridRows false 2520 lo31 = row31.val :=
  loStep false 2520 173 lo30 row30.val row31.val loFold30 row31.property
private def lo32 := 167 :: lo31
private theorem loFold32 : gridRows false 2520 lo32 = row32.val :=
  loStep false 2520 167 lo31 row31.val row32.val loFold31 row32.property
private def lo33 := 163 :: lo32
private theorem loFold33 : gridRows false 2520 lo33 = row33.val :=
  loStep false 2520 163 lo32 row32.val row33.val loFold32 row33.property
private def lo34 := 157 :: lo33
private theorem loFold34 : gridRows false 2520 lo34 = row34.val :=
  loStep false 2520 157 lo33 row33.val row34.val loFold33 row34.property
private def lo35 := 151 :: lo34
private theorem loFold35 : gridRows false 2520 lo35 = row35.val :=
  loStep false 2520 151 lo34 row34.val row35.val loFold34 row35.property
private def lo36 := 149 :: lo35
private theorem loFold36 : gridRows false 2520 lo36 = row36.val :=
  loStep false 2520 149 lo35 row35.val row36.val loFold35 row36.property
private def lo37 := 139 :: lo36
private theorem loFold37 : gridRows false 2520 lo37 = row37.val :=
  loStep false 2520 139 lo36 row36.val row37.val loFold36 row37.property
private def lo38 := 137 :: lo37
private theorem loFold38 : gridRows false 2520 lo38 = row38.val :=
  loStep false 2520 137 lo37 row37.val row38.val loFold37 row38.property
private def lo39 := 131 :: lo38
private theorem loFold39 : gridRows false 2520 lo39 = row39.val :=
  loStep false 2520 131 lo38 row38.val row39.val loFold38 row39.property
private def lo40 := 127 :: lo39
private theorem loFold40 : gridRows false 2520 lo40 = row40.val :=
  loStep false 2520 127 lo39 row39.val row40.val loFold39 row40.property
private def lo41 := 113 :: lo40
private theorem loFold41 : gridRows false 2520 lo41 = row41.val :=
  loStep false 2520 113 lo40 row40.val row41.val loFold40 row41.property
private def lo42 := 109 :: lo41
private theorem loFold42 : gridRows false 2520 lo42 = row42.val :=
  loStep false 2520 109 lo41 row41.val row42.val loFold41 row42.property
private def lo43 := 107 :: lo42
private theorem loFold43 : gridRows false 2520 lo43 = row43.val :=
  loStep false 2520 107 lo42 row42.val row43.val loFold42 row43.property
private def lo44 := 103 :: lo43
private theorem loFold44 : gridRows false 2520 lo44 = row44.val :=
  loStep false 2520 103 lo43 row43.val row44.val loFold43 row44.property
private def lo45 := 101 :: lo44
private theorem loFold45 : gridRows false 2520 lo45 = row45.val :=
  loStep false 2520 101 lo44 row44.val row45.val loFold44 row45.property
private def lo46 := 97 :: lo45
private theorem loFold46 : gridRows false 2520 lo46 = row46.val :=
  loStep false 2520 97 lo45 row45.val row46.val loFold45 row46.property
private def lo47 := 89 :: lo46
private theorem loFold47 : gridRows false 2520 lo47 = row47.val :=
  loStep false 2520 89 lo46 row46.val row47.val loFold46 row47.property
private def lo48 := 83 :: lo47
private theorem loFold48 : gridRows false 2520 lo48 = row48.val :=
  loStep false 2520 83 lo47 row47.val row48.val loFold47 row48.property
private def lo49 := 79 :: lo48
private theorem loFold49 : gridRows false 2520 lo49 = row49.val :=
  loStep false 2520 79 lo48 row48.val row49.val loFold48 row49.property
private def lo50 := 73 :: lo49
private theorem loFold50 : gridRows false 2520 lo50 = row50.val :=
  loStep false 2520 73 lo49 row49.val row50.val loFold49 row50.property
private def lo51 := 71 :: lo50
private theorem loFold51 : gridRows false 2520 lo51 = row51.val :=
  loStep false 2520 71 lo50 row50.val row51.val loFold50 row51.property
private def lo52 := 67 :: lo51
private theorem loFold52 : gridRows false 2520 lo52 = row52.val :=
  loStep false 2520 67 lo51 row51.val row52.val loFold51 row52.property
private def lo53 := 61 :: lo52
private theorem loFold53 : gridRows false 2520 lo53 = row53.val :=
  loStep false 2520 61 lo52 row52.val row53.val loFold52 row53.property
private def lo54 := 59 :: lo53
private theorem loFold54 : gridRows false 2520 lo54 = row54.val :=
  loStep false 2520 59 lo53 row53.val row54.val loFold53 row54.property
private def lo55 := 53 :: lo54
private theorem loFold55 : gridRows false 2520 lo55 = row55.val :=
  loStep false 2520 53 lo54 row54.val row55.val loFold54 row55.property
private def lo56 := 47 :: lo55
private theorem loFold56 : gridRows false 2520 lo56 = row56.val :=
  loStep false 2520 47 lo55 row55.val row56.val loFold55 row56.property
private def lo57 := 43 :: lo56
private theorem loFold57 : gridRows false 2520 lo57 = row57.val :=
  loStep false 2520 43 lo56 row56.val row57.val loFold56 row57.property
private def lo58 := 41 :: lo57
private theorem loFold58 : gridRows false 2520 lo58 = row58.val :=
  loStep false 2520 41 lo57 row57.val row58.val loFold57 row58.property
private def lo59 := 37 :: lo58
private theorem loFold59 : gridRows false 2520 lo59 = row59.val :=
  loStep false 2520 37 lo58 row58.val row59.val loFold58 row59.property
private def lo60 := 31 :: lo59
private theorem loFold60 : gridRows false 2520 lo60 = row60.val :=
  loStep false 2520 31 lo59 row59.val row60.val loFold59 row60.property
private def lo61 := 29 :: lo60
private theorem loFold61 : gridRows false 2520 lo61 = row61.val :=
  loStep false 2520 29 lo60 row60.val row61.val loFold60 row61.property
private def lo62 := 23 :: lo61
private theorem loFold62 : gridRows false 2520 lo62 = row62.val :=
  loStep false 2520 23 lo61 row61.val row62.val loFold61 row62.property
private def lo63 := 19 :: lo62
private theorem loFold63 : gridRows false 2520 lo63 = row63.val :=
  loStep false 2520 19 lo62 row62.val row63.val loFold62 row63.property
private def lo64 := 17 :: lo63
private theorem loFold64 : gridRows false 2520 lo64 = row64.val :=
  loStep false 2520 17 lo63 row63.val row64.val loFold63 row64.property
private def lo65 := 13 :: lo64
private theorem loFold65 : gridRows false 2520 lo65 = row65.val :=
  loStep false 2520 13 lo64 row64.val row65.val loFold64 row65.property
private def lo66 := 11 :: lo65
private theorem loFold66 : gridRows false 2520 lo66 = row66.val :=
  loStep false 2520 11 lo65 row65.val row66.val loFold65 row66.property
private def lo67 := 7 :: lo66
private theorem loFold67 : gridRows false 2520 lo67 = row67.val :=
  loStep false 2520 7 lo66 row66.val row67.val loFold66 row67.property
private def lo68 := 5 :: lo67
private theorem loFold68 : gridRows false 2520 lo68 = row68.val :=
  loStep false 2520 5 lo67 row67.val row68.val loFold67 row68.property
private def lo69 := 3 :: lo68
private theorem loFold69 : gridRows false 2520 lo69 = row69.val :=
  loStep false 2520 3 lo68 row68.val row69.val loFold68 row69.property
private def lo70 := 2 :: lo69
private theorem loFold70 : gridRows false 2520 lo70 = row70.val :=
  loStep false 2520 2 lo69 row69.val row70.val loFold69 row70.property
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem loPrimes : primeList 350 = lo70 := by
  let ps := List.range (350+1)
  refine (List.filter_congr (l := ps) (q := fun p => decide (2 ≤ p ∧ p.minFac = p))
    (fun _ _ => decide_eq_decide.mpr Nat.prime_def_minFac)).trans ?_
  decide +kernel
theorem loCertificate : atScore (gridRows false 2520 (primeList 350)) 2520 2520 = 80708756561894931 :=
  (congrArg (fun r => atScore r 2520 2520) ((congrArg (gridRows false 2520) loPrimes).trans loFold70)).trans lower_result
end UnitaryPacked

namespace UnitaryPacked
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow0 : {v : Nat // v = terminal true 200} := by
  have h : terminal true 200 = terminal true 200 := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow1 : {v : Nat // v = advance true 200 1597 upperRow0.val} := by
  have h : advance true 200 1597 upperRow0.val = advance true 200 1597 upperRow0.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow2 : {v : Nat // v = advance true 200 1583 upperRow1.val} := by
  have h : advance true 200 1583 upperRow1.val = advance true 200 1583 upperRow1.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow3 : {v : Nat // v = advance true 200 1579 upperRow2.val} := by
  have h : advance true 200 1579 upperRow2.val = advance true 200 1579 upperRow2.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow4 : {v : Nat // v = advance true 200 1571 upperRow3.val} := by
  have h : advance true 200 1571 upperRow3.val = advance true 200 1571 upperRow3.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow5 : {v : Nat // v = advance true 200 1567 upperRow4.val} := by
  have h : advance true 200 1567 upperRow4.val = advance true 200 1567 upperRow4.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow6 : {v : Nat // v = advance true 200 1559 upperRow5.val} := by
  have h : advance true 200 1559 upperRow5.val = advance true 200 1559 upperRow5.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow7 : {v : Nat // v = advance true 200 1553 upperRow6.val} := by
  have h : advance true 200 1553 upperRow6.val = advance true 200 1553 upperRow6.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow8 : {v : Nat // v = advance true 200 1549 upperRow7.val} := by
  have h : advance true 200 1549 upperRow7.val = advance true 200 1549 upperRow7.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow9 : {v : Nat // v = advance true 200 1543 upperRow8.val} := by
  have h : advance true 200 1543 upperRow8.val = advance true 200 1543 upperRow8.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow10 : {v : Nat // v = advance true 200 1531 upperRow9.val} := by
  have h : advance true 200 1531 upperRow9.val = advance true 200 1531 upperRow9.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow11 : {v : Nat // v = advance true 200 1523 upperRow10.val} := by
  have h : advance true 200 1523 upperRow10.val = advance true 200 1523 upperRow10.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow12 : {v : Nat // v = advance true 200 1511 upperRow11.val} := by
  have h : advance true 200 1511 upperRow11.val = advance true 200 1511 upperRow11.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow13 : {v : Nat // v = advance true 200 1499 upperRow12.val} := by
  have h : advance true 200 1499 upperRow12.val = advance true 200 1499 upperRow12.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow14 : {v : Nat // v = advance true 200 1493 upperRow13.val} := by
  have h : advance true 200 1493 upperRow13.val = advance true 200 1493 upperRow13.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow15 : {v : Nat // v = advance true 200 1489 upperRow14.val} := by
  have h : advance true 200 1489 upperRow14.val = advance true 200 1489 upperRow14.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow16 : {v : Nat // v = advance true 200 1487 upperRow15.val} := by
  have h : advance true 200 1487 upperRow15.val = advance true 200 1487 upperRow15.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow17 : {v : Nat // v = advance true 200 1483 upperRow16.val} := by
  have h : advance true 200 1483 upperRow16.val = advance true 200 1483 upperRow16.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow18 : {v : Nat // v = advance true 200 1481 upperRow17.val} := by
  have h : advance true 200 1481 upperRow17.val = advance true 200 1481 upperRow17.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow19 : {v : Nat // v = advance true 200 1471 upperRow18.val} := by
  have h : advance true 200 1471 upperRow18.val = advance true 200 1471 upperRow18.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow20 : {v : Nat // v = advance true 200 1459 upperRow19.val} := by
  have h : advance true 200 1459 upperRow19.val = advance true 200 1459 upperRow19.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow21 : {v : Nat // v = advance true 200 1453 upperRow20.val} := by
  have h : advance true 200 1453 upperRow20.val = advance true 200 1453 upperRow20.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow22 : {v : Nat // v = advance true 200 1451 upperRow21.val} := by
  have h : advance true 200 1451 upperRow21.val = advance true 200 1451 upperRow21.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow23 : {v : Nat // v = advance true 200 1447 upperRow22.val} := by
  have h : advance true 200 1447 upperRow22.val = advance true 200 1447 upperRow22.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow24 : {v : Nat // v = advance true 200 1439 upperRow23.val} := by
  have h : advance true 200 1439 upperRow23.val = advance true 200 1439 upperRow23.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow25 : {v : Nat // v = advance true 200 1433 upperRow24.val} := by
  have h : advance true 200 1433 upperRow24.val = advance true 200 1433 upperRow24.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow26 : {v : Nat // v = advance true 200 1429 upperRow25.val} := by
  have h : advance true 200 1429 upperRow25.val = advance true 200 1429 upperRow25.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow27 : {v : Nat // v = advance true 200 1427 upperRow26.val} := by
  have h : advance true 200 1427 upperRow26.val = advance true 200 1427 upperRow26.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow28 : {v : Nat // v = advance true 200 1423 upperRow27.val} := by
  have h : advance true 200 1423 upperRow27.val = advance true 200 1423 upperRow27.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow29 : {v : Nat // v = advance true 200 1409 upperRow28.val} := by
  have h : advance true 200 1409 upperRow28.val = advance true 200 1409 upperRow28.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow30 : {v : Nat // v = advance true 200 1399 upperRow29.val} := by
  have h : advance true 200 1399 upperRow29.val = advance true 200 1399 upperRow29.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow31 : {v : Nat // v = advance true 200 1381 upperRow30.val} := by
  have h : advance true 200 1381 upperRow30.val = advance true 200 1381 upperRow30.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow32 : {v : Nat // v = advance true 200 1373 upperRow31.val} := by
  have h : advance true 200 1373 upperRow31.val = advance true 200 1373 upperRow31.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow33 : {v : Nat // v = advance true 200 1367 upperRow32.val} := by
  have h : advance true 200 1367 upperRow32.val = advance true 200 1367 upperRow32.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow34 : {v : Nat // v = advance true 200 1361 upperRow33.val} := by
  have h : advance true 200 1361 upperRow33.val = advance true 200 1361 upperRow33.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow35 : {v : Nat // v = advance true 200 1327 upperRow34.val} := by
  have h : advance true 200 1327 upperRow34.val = advance true 200 1327 upperRow34.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow36 : {v : Nat // v = advance true 200 1321 upperRow35.val} := by
  have h : advance true 200 1321 upperRow35.val = advance true 200 1321 upperRow35.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow37 : {v : Nat // v = advance true 200 1319 upperRow36.val} := by
  have h : advance true 200 1319 upperRow36.val = advance true 200 1319 upperRow36.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow38 : {v : Nat // v = advance true 200 1307 upperRow37.val} := by
  have h : advance true 200 1307 upperRow37.val = advance true 200 1307 upperRow37.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow39 : {v : Nat // v = advance true 200 1303 upperRow38.val} := by
  have h : advance true 200 1303 upperRow38.val = advance true 200 1303 upperRow38.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow40 : {v : Nat // v = advance true 200 1301 upperRow39.val} := by
  have h : advance true 200 1301 upperRow39.val = advance true 200 1301 upperRow39.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow41 : {v : Nat // v = advance true 200 1297 upperRow40.val} := by
  have h : advance true 200 1297 upperRow40.val = advance true 200 1297 upperRow40.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow42 : {v : Nat // v = advance true 200 1291 upperRow41.val} := by
  have h : advance true 200 1291 upperRow41.val = advance true 200 1291 upperRow41.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow43 : {v : Nat // v = advance true 200 1289 upperRow42.val} := by
  have h : advance true 200 1289 upperRow42.val = advance true 200 1289 upperRow42.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow44 : {v : Nat // v = advance true 200 1283 upperRow43.val} := by
  have h : advance true 200 1283 upperRow43.val = advance true 200 1283 upperRow43.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow45 : {v : Nat // v = advance true 200 1279 upperRow44.val} := by
  have h : advance true 200 1279 upperRow44.val = advance true 200 1279 upperRow44.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow46 : {v : Nat // v = advance true 200 1277 upperRow45.val} := by
  have h : advance true 200 1277 upperRow45.val = advance true 200 1277 upperRow45.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow47 : {v : Nat // v = advance true 200 1259 upperRow46.val} := by
  have h : advance true 200 1259 upperRow46.val = advance true 200 1259 upperRow46.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow48 : {v : Nat // v = advance true 200 1249 upperRow47.val} := by
  have h : advance true 200 1249 upperRow47.val = advance true 200 1249 upperRow47.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow49 : {v : Nat // v = advance true 200 1237 upperRow48.val} := by
  have h : advance true 200 1237 upperRow48.val = advance true 200 1237 upperRow48.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow50 : {v : Nat // v = advance true 200 1231 upperRow49.val} := by
  have h : advance true 200 1231 upperRow49.val = advance true 200 1231 upperRow49.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow51 : {v : Nat // v = advance true 200 1229 upperRow50.val} := by
  have h : advance true 200 1229 upperRow50.val = advance true 200 1229 upperRow50.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow52 : {v : Nat // v = advance true 200 1223 upperRow51.val} := by
  have h : advance true 200 1223 upperRow51.val = advance true 200 1223 upperRow51.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow53 : {v : Nat // v = advance true 200 1217 upperRow52.val} := by
  have h : advance true 200 1217 upperRow52.val = advance true 200 1217 upperRow52.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow54 : {v : Nat // v = advance true 200 1213 upperRow53.val} := by
  have h : advance true 200 1213 upperRow53.val = advance true 200 1213 upperRow53.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow55 : {v : Nat // v = advance true 200 1201 upperRow54.val} := by
  have h : advance true 200 1201 upperRow54.val = advance true 200 1201 upperRow54.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow56 : {v : Nat // v = advance true 200 1193 upperRow55.val} := by
  have h : advance true 200 1193 upperRow55.val = advance true 200 1193 upperRow55.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow57 : {v : Nat // v = advance true 200 1187 upperRow56.val} := by
  have h : advance true 200 1187 upperRow56.val = advance true 200 1187 upperRow56.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow58 : {v : Nat // v = advance true 200 1181 upperRow57.val} := by
  have h : advance true 200 1181 upperRow57.val = advance true 200 1181 upperRow57.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow59 : {v : Nat // v = advance true 200 1171 upperRow58.val} := by
  have h : advance true 200 1171 upperRow58.val = advance true 200 1171 upperRow58.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow60 : {v : Nat // v = advance true 200 1163 upperRow59.val} := by
  have h : advance true 200 1163 upperRow59.val = advance true 200 1163 upperRow59.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow61 : {v : Nat // v = advance true 200 1153 upperRow60.val} := by
  have h : advance true 200 1153 upperRow60.val = advance true 200 1153 upperRow60.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow62 : {v : Nat // v = advance true 200 1151 upperRow61.val} := by
  have h : advance true 200 1151 upperRow61.val = advance true 200 1151 upperRow61.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow63 : {v : Nat // v = advance true 200 1129 upperRow62.val} := by
  have h : advance true 200 1129 upperRow62.val = advance true 200 1129 upperRow62.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow64 : {v : Nat // v = advance true 200 1123 upperRow63.val} := by
  have h : advance true 200 1123 upperRow63.val = advance true 200 1123 upperRow63.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow65 : {v : Nat // v = advance true 200 1117 upperRow64.val} := by
  have h : advance true 200 1117 upperRow64.val = advance true 200 1117 upperRow64.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow66 : {v : Nat // v = advance true 200 1109 upperRow65.val} := by
  have h : advance true 200 1109 upperRow65.val = advance true 200 1109 upperRow65.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow67 : {v : Nat // v = advance true 200 1103 upperRow66.val} := by
  have h : advance true 200 1103 upperRow66.val = advance true 200 1103 upperRow66.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow68 : {v : Nat // v = advance true 200 1097 upperRow67.val} := by
  have h : advance true 200 1097 upperRow67.val = advance true 200 1097 upperRow67.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow69 : {v : Nat // v = advance true 200 1093 upperRow68.val} := by
  have h : advance true 200 1093 upperRow68.val = advance true 200 1093 upperRow68.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow70 : {v : Nat // v = advance true 200 1091 upperRow69.val} := by
  have h : advance true 200 1091 upperRow69.val = advance true 200 1091 upperRow69.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow71 : {v : Nat // v = advance true 200 1087 upperRow70.val} := by
  have h : advance true 200 1087 upperRow70.val = advance true 200 1087 upperRow70.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow72 : {v : Nat // v = advance true 200 1069 upperRow71.val} := by
  have h : advance true 200 1069 upperRow71.val = advance true 200 1069 upperRow71.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow73 : {v : Nat // v = advance true 200 1063 upperRow72.val} := by
  have h : advance true 200 1063 upperRow72.val = advance true 200 1063 upperRow72.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow74 : {v : Nat // v = advance true 200 1061 upperRow73.val} := by
  have h : advance true 200 1061 upperRow73.val = advance true 200 1061 upperRow73.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow75 : {v : Nat // v = advance true 200 1051 upperRow74.val} := by
  have h : advance true 200 1051 upperRow74.val = advance true 200 1051 upperRow74.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow76 : {v : Nat // v = advance true 200 1049 upperRow75.val} := by
  have h : advance true 200 1049 upperRow75.val = advance true 200 1049 upperRow75.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow77 : {v : Nat // v = advance true 200 1039 upperRow76.val} := by
  have h : advance true 200 1039 upperRow76.val = advance true 200 1039 upperRow76.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow78 : {v : Nat // v = advance true 200 1033 upperRow77.val} := by
  have h : advance true 200 1033 upperRow77.val = advance true 200 1033 upperRow77.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow79 : {v : Nat // v = advance true 200 1031 upperRow78.val} := by
  have h : advance true 200 1031 upperRow78.val = advance true 200 1031 upperRow78.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow80 : {v : Nat // v = advance true 200 1021 upperRow79.val} := by
  have h : advance true 200 1021 upperRow79.val = advance true 200 1021 upperRow79.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow81 : {v : Nat // v = advance true 200 1019 upperRow80.val} := by
  have h : advance true 200 1019 upperRow80.val = advance true 200 1019 upperRow80.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow82 : {v : Nat // v = advance true 200 1013 upperRow81.val} := by
  have h : advance true 200 1013 upperRow81.val = advance true 200 1013 upperRow81.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow83 : {v : Nat // v = advance true 200 1009 upperRow82.val} := by
  have h : advance true 200 1009 upperRow82.val = advance true 200 1009 upperRow82.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow84 : {v : Nat // v = advance true 200 997 upperRow83.val} := by
  have h : advance true 200 997 upperRow83.val = advance true 200 997 upperRow83.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow85 : {v : Nat // v = advance true 200 991 upperRow84.val} := by
  have h : advance true 200 991 upperRow84.val = advance true 200 991 upperRow84.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow86 : {v : Nat // v = advance true 200 983 upperRow85.val} := by
  have h : advance true 200 983 upperRow85.val = advance true 200 983 upperRow85.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow87 : {v : Nat // v = advance true 200 977 upperRow86.val} := by
  have h : advance true 200 977 upperRow86.val = advance true 200 977 upperRow86.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow88 : {v : Nat // v = advance true 200 971 upperRow87.val} := by
  have h : advance true 200 971 upperRow87.val = advance true 200 971 upperRow87.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow89 : {v : Nat // v = advance true 200 967 upperRow88.val} := by
  have h : advance true 200 967 upperRow88.val = advance true 200 967 upperRow88.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow90 : {v : Nat // v = advance true 200 953 upperRow89.val} := by
  have h : advance true 200 953 upperRow89.val = advance true 200 953 upperRow89.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow91 : {v : Nat // v = advance true 200 947 upperRow90.val} := by
  have h : advance true 200 947 upperRow90.val = advance true 200 947 upperRow90.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow92 : {v : Nat // v = advance true 200 941 upperRow91.val} := by
  have h : advance true 200 941 upperRow91.val = advance true 200 941 upperRow91.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow93 : {v : Nat // v = advance true 200 937 upperRow92.val} := by
  have h : advance true 200 937 upperRow92.val = advance true 200 937 upperRow92.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow94 : {v : Nat // v = advance true 200 929 upperRow93.val} := by
  have h : advance true 200 929 upperRow93.val = advance true 200 929 upperRow93.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow95 : {v : Nat // v = advance true 200 919 upperRow94.val} := by
  have h : advance true 200 919 upperRow94.val = advance true 200 919 upperRow94.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow96 : {v : Nat // v = advance true 200 911 upperRow95.val} := by
  have h : advance true 200 911 upperRow95.val = advance true 200 911 upperRow95.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow97 : {v : Nat // v = advance true 200 907 upperRow96.val} := by
  have h : advance true 200 907 upperRow96.val = advance true 200 907 upperRow96.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow98 : {v : Nat // v = advance true 200 887 upperRow97.val} := by
  have h : advance true 200 887 upperRow97.val = advance true 200 887 upperRow97.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow99 : {v : Nat // v = advance true 200 883 upperRow98.val} := by
  have h : advance true 200 883 upperRow98.val = advance true 200 883 upperRow98.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow100 : {v : Nat // v = advance true 200 881 upperRow99.val} := by
  have h : advance true 200 881 upperRow99.val = advance true 200 881 upperRow99.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow101 : {v : Nat // v = advance true 200 877 upperRow100.val} := by
  have h : advance true 200 877 upperRow100.val = advance true 200 877 upperRow100.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow102 : {v : Nat // v = advance true 200 863 upperRow101.val} := by
  have h : advance true 200 863 upperRow101.val = advance true 200 863 upperRow101.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow103 : {v : Nat // v = advance true 200 859 upperRow102.val} := by
  have h : advance true 200 859 upperRow102.val = advance true 200 859 upperRow102.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow104 : {v : Nat // v = advance true 200 857 upperRow103.val} := by
  have h : advance true 200 857 upperRow103.val = advance true 200 857 upperRow103.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow105 : {v : Nat // v = advance true 200 853 upperRow104.val} := by
  have h : advance true 200 853 upperRow104.val = advance true 200 853 upperRow104.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow106 : {v : Nat // v = advance true 200 839 upperRow105.val} := by
  have h : advance true 200 839 upperRow105.val = advance true 200 839 upperRow105.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow107 : {v : Nat // v = advance true 200 829 upperRow106.val} := by
  have h : advance true 200 829 upperRow106.val = advance true 200 829 upperRow106.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow108 : {v : Nat // v = advance true 200 827 upperRow107.val} := by
  have h : advance true 200 827 upperRow107.val = advance true 200 827 upperRow107.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow109 : {v : Nat // v = advance true 200 823 upperRow108.val} := by
  have h : advance true 200 823 upperRow108.val = advance true 200 823 upperRow108.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow110 : {v : Nat // v = advance true 200 821 upperRow109.val} := by
  have h : advance true 200 821 upperRow109.val = advance true 200 821 upperRow109.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow111 : {v : Nat // v = advance true 200 811 upperRow110.val} := by
  have h : advance true 200 811 upperRow110.val = advance true 200 811 upperRow110.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow112 : {v : Nat // v = advance true 200 809 upperRow111.val} := by
  have h : advance true 200 809 upperRow111.val = advance true 200 809 upperRow111.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow113 : {v : Nat // v = advance true 200 797 upperRow112.val} := by
  have h : advance true 200 797 upperRow112.val = advance true 200 797 upperRow112.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow114 : {v : Nat // v = advance true 200 787 upperRow113.val} := by
  have h : advance true 200 787 upperRow113.val = advance true 200 787 upperRow113.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow115 : {v : Nat // v = advance true 200 773 upperRow114.val} := by
  have h : advance true 200 773 upperRow114.val = advance true 200 773 upperRow114.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow116 : {v : Nat // v = advance true 200 769 upperRow115.val} := by
  have h : advance true 200 769 upperRow115.val = advance true 200 769 upperRow115.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow117 : {v : Nat // v = advance true 200 761 upperRow116.val} := by
  have h : advance true 200 761 upperRow116.val = advance true 200 761 upperRow116.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow118 : {v : Nat // v = advance true 200 757 upperRow117.val} := by
  have h : advance true 200 757 upperRow117.val = advance true 200 757 upperRow117.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow119 : {v : Nat // v = advance true 200 751 upperRow118.val} := by
  have h : advance true 200 751 upperRow118.val = advance true 200 751 upperRow118.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow120 : {v : Nat // v = advance true 200 743 upperRow119.val} := by
  have h : advance true 200 743 upperRow119.val = advance true 200 743 upperRow119.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow121 : {v : Nat // v = advance true 200 739 upperRow120.val} := by
  have h : advance true 200 739 upperRow120.val = advance true 200 739 upperRow120.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow122 : {v : Nat // v = advance true 200 733 upperRow121.val} := by
  have h : advance true 200 733 upperRow121.val = advance true 200 733 upperRow121.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow123 : {v : Nat // v = advance true 200 727 upperRow122.val} := by
  have h : advance true 200 727 upperRow122.val = advance true 200 727 upperRow122.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow124 : {v : Nat // v = advance true 200 719 upperRow123.val} := by
  have h : advance true 200 719 upperRow123.val = advance true 200 719 upperRow123.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow125 : {v : Nat // v = advance true 200 709 upperRow124.val} := by
  have h : advance true 200 709 upperRow124.val = advance true 200 709 upperRow124.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow126 : {v : Nat // v = advance true 200 701 upperRow125.val} := by
  have h : advance true 200 701 upperRow125.val = advance true 200 701 upperRow125.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow127 : {v : Nat // v = advance true 200 691 upperRow126.val} := by
  have h : advance true 200 691 upperRow126.val = advance true 200 691 upperRow126.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow128 : {v : Nat // v = advance true 200 683 upperRow127.val} := by
  have h : advance true 200 683 upperRow127.val = advance true 200 683 upperRow127.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow129 : {v : Nat // v = advance true 200 677 upperRow128.val} := by
  have h : advance true 200 677 upperRow128.val = advance true 200 677 upperRow128.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow130 : {v : Nat // v = advance true 200 673 upperRow129.val} := by
  have h : advance true 200 673 upperRow129.val = advance true 200 673 upperRow129.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow131 : {v : Nat // v = advance true 200 661 upperRow130.val} := by
  have h : advance true 200 661 upperRow130.val = advance true 200 661 upperRow130.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow132 : {v : Nat // v = advance true 200 659 upperRow131.val} := by
  have h : advance true 200 659 upperRow131.val = advance true 200 659 upperRow131.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow133 : {v : Nat // v = advance true 200 653 upperRow132.val} := by
  have h : advance true 200 653 upperRow132.val = advance true 200 653 upperRow132.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow134 : {v : Nat // v = advance true 200 647 upperRow133.val} := by
  have h : advance true 200 647 upperRow133.val = advance true 200 647 upperRow133.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow135 : {v : Nat // v = advance true 200 643 upperRow134.val} := by
  have h : advance true 200 643 upperRow134.val = advance true 200 643 upperRow134.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow136 : {v : Nat // v = advance true 200 641 upperRow135.val} := by
  have h : advance true 200 641 upperRow135.val = advance true 200 641 upperRow135.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow137 : {v : Nat // v = advance true 200 631 upperRow136.val} := by
  have h : advance true 200 631 upperRow136.val = advance true 200 631 upperRow136.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow138 : {v : Nat // v = advance true 200 619 upperRow137.val} := by
  have h : advance true 200 619 upperRow137.val = advance true 200 619 upperRow137.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow139 : {v : Nat // v = advance true 200 617 upperRow138.val} := by
  have h : advance true 200 617 upperRow138.val = advance true 200 617 upperRow138.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow140 : {v : Nat // v = advance true 200 613 upperRow139.val} := by
  have h : advance true 200 613 upperRow139.val = advance true 200 613 upperRow139.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow141 : {v : Nat // v = advance true 200 607 upperRow140.val} := by
  have h : advance true 200 607 upperRow140.val = advance true 200 607 upperRow140.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow142 : {v : Nat // v = advance true 200 601 upperRow141.val} := by
  have h : advance true 200 601 upperRow141.val = advance true 200 601 upperRow141.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow143 : {v : Nat // v = advance true 200 599 upperRow142.val} := by
  have h : advance true 200 599 upperRow142.val = advance true 200 599 upperRow142.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow144 : {v : Nat // v = advance true 200 593 upperRow143.val} := by
  have h : advance true 200 593 upperRow143.val = advance true 200 593 upperRow143.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow145 : {v : Nat // v = advance true 200 587 upperRow144.val} := by
  have h : advance true 200 587 upperRow144.val = advance true 200 587 upperRow144.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow146 : {v : Nat // v = advance true 200 577 upperRow145.val} := by
  have h : advance true 200 577 upperRow145.val = advance true 200 577 upperRow145.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow147 : {v : Nat // v = advance true 200 571 upperRow146.val} := by
  have h : advance true 200 571 upperRow146.val = advance true 200 571 upperRow146.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow148 : {v : Nat // v = advance true 200 569 upperRow147.val} := by
  have h : advance true 200 569 upperRow147.val = advance true 200 569 upperRow147.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow149 : {v : Nat // v = advance true 200 563 upperRow148.val} := by
  have h : advance true 200 563 upperRow148.val = advance true 200 563 upperRow148.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow150 : {v : Nat // v = advance true 200 557 upperRow149.val} := by
  have h : advance true 200 557 upperRow149.val = advance true 200 557 upperRow149.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow151 : {v : Nat // v = advance true 200 547 upperRow150.val} := by
  have h : advance true 200 547 upperRow150.val = advance true 200 547 upperRow150.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow152 : {v : Nat // v = advance true 200 541 upperRow151.val} := by
  have h : advance true 200 541 upperRow151.val = advance true 200 541 upperRow151.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow153 : {v : Nat // v = advance true 200 523 upperRow152.val} := by
  have h : advance true 200 523 upperRow152.val = advance true 200 523 upperRow152.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow154 : {v : Nat // v = advance true 200 521 upperRow153.val} := by
  have h : advance true 200 521 upperRow153.val = advance true 200 521 upperRow153.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow155 : {v : Nat // v = advance true 200 509 upperRow154.val} := by
  have h : advance true 200 509 upperRow154.val = advance true 200 509 upperRow154.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow156 : {v : Nat // v = advance true 200 503 upperRow155.val} := by
  have h : advance true 200 503 upperRow155.val = advance true 200 503 upperRow155.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow157 : {v : Nat // v = advance true 200 499 upperRow156.val} := by
  have h : advance true 200 499 upperRow156.val = advance true 200 499 upperRow156.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow158 : {v : Nat // v = advance true 200 491 upperRow157.val} := by
  have h : advance true 200 491 upperRow157.val = advance true 200 491 upperRow157.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow159 : {v : Nat // v = advance true 200 487 upperRow158.val} := by
  have h : advance true 200 487 upperRow158.val = advance true 200 487 upperRow158.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow160 : {v : Nat // v = advance true 200 479 upperRow159.val} := by
  have h : advance true 200 479 upperRow159.val = advance true 200 479 upperRow159.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow161 : {v : Nat // v = advance true 200 467 upperRow160.val} := by
  have h : advance true 200 467 upperRow160.val = advance true 200 467 upperRow160.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow162 : {v : Nat // v = advance true 200 463 upperRow161.val} := by
  have h : advance true 200 463 upperRow161.val = advance true 200 463 upperRow161.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow163 : {v : Nat // v = advance true 200 461 upperRow162.val} := by
  have h : advance true 200 461 upperRow162.val = advance true 200 461 upperRow162.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow164 : {v : Nat // v = advance true 200 457 upperRow163.val} := by
  have h : advance true 200 457 upperRow163.val = advance true 200 457 upperRow163.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow165 : {v : Nat // v = advance true 200 449 upperRow164.val} := by
  have h : advance true 200 449 upperRow164.val = advance true 200 449 upperRow164.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow166 : {v : Nat // v = advance true 200 443 upperRow165.val} := by
  have h : advance true 200 443 upperRow165.val = advance true 200 443 upperRow165.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow167 : {v : Nat // v = advance true 200 439 upperRow166.val} := by
  have h : advance true 200 439 upperRow166.val = advance true 200 439 upperRow166.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow168 : {v : Nat // v = advance true 200 433 upperRow167.val} := by
  have h : advance true 200 433 upperRow167.val = advance true 200 433 upperRow167.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow169 : {v : Nat // v = advance true 200 431 upperRow168.val} := by
  have h : advance true 200 431 upperRow168.val = advance true 200 431 upperRow168.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow170 : {v : Nat // v = advance true 200 421 upperRow169.val} := by
  have h : advance true 200 421 upperRow169.val = advance true 200 421 upperRow169.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow171 : {v : Nat // v = advance true 200 419 upperRow170.val} := by
  have h : advance true 200 419 upperRow170.val = advance true 200 419 upperRow170.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow172 : {v : Nat // v = advance true 200 409 upperRow171.val} := by
  have h : advance true 200 409 upperRow171.val = advance true 200 409 upperRow171.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow173 : {v : Nat // v = advance true 200 401 upperRow172.val} := by
  have h : advance true 200 401 upperRow172.val = advance true 200 401 upperRow172.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow174 : {v : Nat // v = advance true 200 397 upperRow173.val} := by
  have h : advance true 200 397 upperRow173.val = advance true 200 397 upperRow173.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow175 : {v : Nat // v = advance true 200 389 upperRow174.val} := by
  have h : advance true 200 389 upperRow174.val = advance true 200 389 upperRow174.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow176 : {v : Nat // v = advance true 200 383 upperRow175.val} := by
  have h : advance true 200 383 upperRow175.val = advance true 200 383 upperRow175.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow177 : {v : Nat // v = advance true 200 379 upperRow176.val} := by
  have h : advance true 200 379 upperRow176.val = advance true 200 379 upperRow176.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow178 : {v : Nat // v = advance true 200 373 upperRow177.val} := by
  have h : advance true 200 373 upperRow177.val = advance true 200 373 upperRow177.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow179 : {v : Nat // v = advance true 200 367 upperRow178.val} := by
  have h : advance true 200 367 upperRow178.val = advance true 200 367 upperRow178.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow180 : {v : Nat // v = advance true 200 359 upperRow179.val} := by
  have h : advance true 200 359 upperRow179.val = advance true 200 359 upperRow179.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow181 : {v : Nat // v = advance true 200 353 upperRow180.val} := by
  have h : advance true 200 353 upperRow180.val = advance true 200 353 upperRow180.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow182 : {v : Nat // v = advance true 200 349 upperRow181.val} := by
  have h : advance true 200 349 upperRow181.val = advance true 200 349 upperRow181.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow183 : {v : Nat // v = advance true 200 347 upperRow182.val} := by
  have h : advance true 200 347 upperRow182.val = advance true 200 347 upperRow182.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow184 : {v : Nat // v = advance true 200 337 upperRow183.val} := by
  have h : advance true 200 337 upperRow183.val = advance true 200 337 upperRow183.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow185 : {v : Nat // v = advance true 200 331 upperRow184.val} := by
  have h : advance true 200 331 upperRow184.val = advance true 200 331 upperRow184.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow186 : {v : Nat // v = advance true 200 317 upperRow185.val} := by
  have h : advance true 200 317 upperRow185.val = advance true 200 317 upperRow185.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow187 : {v : Nat // v = advance true 200 313 upperRow186.val} := by
  have h : advance true 200 313 upperRow186.val = advance true 200 313 upperRow186.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow188 : {v : Nat // v = advance true 200 311 upperRow187.val} := by
  have h : advance true 200 311 upperRow187.val = advance true 200 311 upperRow187.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow189 : {v : Nat // v = advance true 200 307 upperRow188.val} := by
  have h : advance true 200 307 upperRow188.val = advance true 200 307 upperRow188.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow190 : {v : Nat // v = advance true 200 293 upperRow189.val} := by
  have h : advance true 200 293 upperRow189.val = advance true 200 293 upperRow189.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow191 : {v : Nat // v = advance true 200 283 upperRow190.val} := by
  have h : advance true 200 283 upperRow190.val = advance true 200 283 upperRow190.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow192 : {v : Nat // v = advance true 200 281 upperRow191.val} := by
  have h : advance true 200 281 upperRow191.val = advance true 200 281 upperRow191.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow193 : {v : Nat // v = advance true 200 277 upperRow192.val} := by
  have h : advance true 200 277 upperRow192.val = advance true 200 277 upperRow192.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow194 : {v : Nat // v = advance true 200 271 upperRow193.val} := by
  have h : advance true 200 271 upperRow193.val = advance true 200 271 upperRow193.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow195 : {v : Nat // v = advance true 200 269 upperRow194.val} := by
  have h : advance true 200 269 upperRow194.val = advance true 200 269 upperRow194.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow196 : {v : Nat // v = advance true 200 263 upperRow195.val} := by
  have h : advance true 200 263 upperRow195.val = advance true 200 263 upperRow195.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow197 : {v : Nat // v = advance true 200 257 upperRow196.val} := by
  have h : advance true 200 257 upperRow196.val = advance true 200 257 upperRow196.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow198 : {v : Nat // v = advance true 200 251 upperRow197.val} := by
  have h : advance true 200 251 upperRow197.val = advance true 200 251 upperRow197.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow199 : {v : Nat // v = advance true 200 241 upperRow198.val} := by
  have h : advance true 200 241 upperRow198.val = advance true 200 241 upperRow198.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow200 : {v : Nat // v = advance true 200 239 upperRow199.val} := by
  have h : advance true 200 239 upperRow199.val = advance true 200 239 upperRow199.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow201 : {v : Nat // v = advance true 200 233 upperRow200.val} := by
  have h : advance true 200 233 upperRow200.val = advance true 200 233 upperRow200.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow202 : {v : Nat // v = advance true 200 229 upperRow201.val} := by
  have h : advance true 200 229 upperRow201.val = advance true 200 229 upperRow201.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow203 : {v : Nat // v = advance true 200 227 upperRow202.val} := by
  have h : advance true 200 227 upperRow202.val = advance true 200 227 upperRow202.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow204 : {v : Nat // v = advance true 200 223 upperRow203.val} := by
  have h : advance true 200 223 upperRow203.val = advance true 200 223 upperRow203.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow205 : {v : Nat // v = advance true 200 211 upperRow204.val} := by
  have h : advance true 200 211 upperRow204.val = advance true 200 211 upperRow204.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow206 : {v : Nat // v = advance true 200 199 upperRow205.val} := by
  have h : advance true 200 199 upperRow205.val = advance true 200 199 upperRow205.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow207 : {v : Nat // v = advance true 200 197 upperRow206.val} := by
  have h : advance true 200 197 upperRow206.val = advance true 200 197 upperRow206.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow208 : {v : Nat // v = advance true 200 193 upperRow207.val} := by
  have h : advance true 200 193 upperRow207.val = advance true 200 193 upperRow207.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow209 : {v : Nat // v = advance true 200 191 upperRow208.val} := by
  have h : advance true 200 191 upperRow208.val = advance true 200 191 upperRow208.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow210 : {v : Nat // v = advance true 200 181 upperRow209.val} := by
  have h : advance true 200 181 upperRow209.val = advance true 200 181 upperRow209.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow211 : {v : Nat // v = advance true 200 179 upperRow210.val} := by
  have h : advance true 200 179 upperRow210.val = advance true 200 179 upperRow210.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow212 : {v : Nat // v = advance true 200 173 upperRow211.val} := by
  have h : advance true 200 173 upperRow211.val = advance true 200 173 upperRow211.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow213 : {v : Nat // v = advance true 200 167 upperRow212.val} := by
  have h : advance true 200 167 upperRow212.val = advance true 200 167 upperRow212.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow214 : {v : Nat // v = advance true 200 163 upperRow213.val} := by
  have h : advance true 200 163 upperRow213.val = advance true 200 163 upperRow213.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow215 : {v : Nat // v = advance true 200 157 upperRow214.val} := by
  have h : advance true 200 157 upperRow214.val = advance true 200 157 upperRow214.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow216 : {v : Nat // v = advance true 200 151 upperRow215.val} := by
  have h : advance true 200 151 upperRow215.val = advance true 200 151 upperRow215.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow217 : {v : Nat // v = advance true 200 149 upperRow216.val} := by
  have h : advance true 200 149 upperRow216.val = advance true 200 149 upperRow216.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow218 : {v : Nat // v = advance true 200 139 upperRow217.val} := by
  have h : advance true 200 139 upperRow217.val = advance true 200 139 upperRow217.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow219 : {v : Nat // v = advance true 200 137 upperRow218.val} := by
  have h : advance true 200 137 upperRow218.val = advance true 200 137 upperRow218.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow220 : {v : Nat // v = advance true 200 131 upperRow219.val} := by
  have h : advance true 200 131 upperRow219.val = advance true 200 131 upperRow219.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow221 : {v : Nat // v = advance true 200 127 upperRow220.val} := by
  have h : advance true 200 127 upperRow220.val = advance true 200 127 upperRow220.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow222 : {v : Nat // v = advance true 200 113 upperRow221.val} := by
  have h : advance true 200 113 upperRow221.val = advance true 200 113 upperRow221.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow223 : {v : Nat // v = advance true 200 109 upperRow222.val} := by
  have h : advance true 200 109 upperRow222.val = advance true 200 109 upperRow222.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow224 : {v : Nat // v = advance true 200 107 upperRow223.val} := by
  have h : advance true 200 107 upperRow223.val = advance true 200 107 upperRow223.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow225 : {v : Nat // v = advance true 200 103 upperRow224.val} := by
  have h : advance true 200 103 upperRow224.val = advance true 200 103 upperRow224.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow226 : {v : Nat // v = advance true 200 101 upperRow225.val} := by
  have h : advance true 200 101 upperRow225.val = advance true 200 101 upperRow225.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow227 : {v : Nat // v = advance true 200 97 upperRow226.val} := by
  have h : advance true 200 97 upperRow226.val = advance true 200 97 upperRow226.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow228 : {v : Nat // v = advance true 200 89 upperRow227.val} := by
  have h : advance true 200 89 upperRow227.val = advance true 200 89 upperRow227.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow229 : {v : Nat // v = advance true 200 83 upperRow228.val} := by
  have h : advance true 200 83 upperRow228.val = advance true 200 83 upperRow228.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow230 : {v : Nat // v = advance true 200 79 upperRow229.val} := by
  have h : advance true 200 79 upperRow229.val = advance true 200 79 upperRow229.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow231 : {v : Nat // v = advance true 200 73 upperRow230.val} := by
  have h : advance true 200 73 upperRow230.val = advance true 200 73 upperRow230.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow232 : {v : Nat // v = advance true 200 71 upperRow231.val} := by
  have h : advance true 200 71 upperRow231.val = advance true 200 71 upperRow231.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow233 : {v : Nat // v = advance true 200 67 upperRow232.val} := by
  have h : advance true 200 67 upperRow232.val = advance true 200 67 upperRow232.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow234 : {v : Nat // v = advance true 200 61 upperRow233.val} := by
  have h : advance true 200 61 upperRow233.val = advance true 200 61 upperRow233.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow235 : {v : Nat // v = advance true 200 59 upperRow234.val} := by
  have h : advance true 200 59 upperRow234.val = advance true 200 59 upperRow234.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow236 : {v : Nat // v = advance true 200 53 upperRow235.val} := by
  have h : advance true 200 53 upperRow235.val = advance true 200 53 upperRow235.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow237 : {v : Nat // v = advance true 200 47 upperRow236.val} := by
  have h : advance true 200 47 upperRow236.val = advance true 200 47 upperRow236.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow238 : {v : Nat // v = advance true 200 43 upperRow237.val} := by
  have h : advance true 200 43 upperRow237.val = advance true 200 43 upperRow237.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow239 : {v : Nat // v = advance true 200 41 upperRow238.val} := by
  have h : advance true 200 41 upperRow238.val = advance true 200 41 upperRow238.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow240 : {v : Nat // v = advance true 200 37 upperRow239.val} := by
  have h : advance true 200 37 upperRow239.val = advance true 200 37 upperRow239.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow241 : {v : Nat // v = advance true 200 31 upperRow240.val} := by
  have h : advance true 200 31 upperRow240.val = advance true 200 31 upperRow240.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow242 : {v : Nat // v = advance true 200 29 upperRow241.val} := by
  have h : advance true 200 29 upperRow241.val = advance true 200 29 upperRow241.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow243 : {v : Nat // v = advance true 200 23 upperRow242.val} := by
  have h : advance true 200 23 upperRow242.val = advance true 200 23 upperRow242.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow244 : {v : Nat // v = advance true 200 19 upperRow243.val} := by
  have h : advance true 200 19 upperRow243.val = advance true 200 19 upperRow243.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow245 : {v : Nat // v = advance true 200 17 upperRow244.val} := by
  have h : advance true 200 17 upperRow244.val = advance true 200 17 upperRow244.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow246 : {v : Nat // v = advance true 200 13 upperRow245.val} := by
  have h : advance true 200 13 upperRow245.val = advance true 200 13 upperRow245.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow247 : {v : Nat // v = advance true 200 11 upperRow246.val} := by
  have h : advance true 200 11 upperRow246.val = advance true 200 11 upperRow246.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow248 : {v : Nat // v = advance true 200 7 upperRow247.val} := by
  have h : advance true 200 7 upperRow247.val = advance true 200 7 upperRow247.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow249 : {v : Nat // v = advance true 200 5 upperRow248.val} := by
  have h : advance true 200 5 upperRow248.val = advance true 200 5 upperRow248.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow250 : {v : Nat // v = advance true 200 3 upperRow249.val} := by
  have h : advance true 200 3 upperRow249.val = advance true 200 3 upperRow249.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def upperRow251 : {v : Nat // v = advance true 200 2 upperRow250.val} := by
  have h : advance true 200 2 upperRow250.val = advance true 200 2 upperRow250.val := rfl
  conv at h => lhs; whnf
  exact ⟨_,h⟩
theorem upper_result : atScore upperRow251.val 200 200 = 1071306953153767190 := by decide +kernel
end UnitaryPacked

namespace UnitaryPacked
open UnitaryDensity
private theorem hiStep (u : Bool) (s p : Nat) (ps : List Nat) (v w : Nat)
    (hs : gridRows u s ps = v) (hw : w = advance u s p v) :
    gridRows u s (p::ps) = w :=
  (congrArg (advance u s p) hs).trans hw.symm
private def hi0 : List Nat := []
private theorem hiFold0 : gridRows true 200 hi0 = upperRow0.val := upperRow0.property.symm
private def hi1 := 1597 :: hi0
private theorem hiFold1 : gridRows true 200 hi1 = upperRow1.val :=
  hiStep true 200 1597 hi0 upperRow0.val upperRow1.val hiFold0 upperRow1.property
private def hi2 := 1583 :: hi1
private theorem hiFold2 : gridRows true 200 hi2 = upperRow2.val :=
  hiStep true 200 1583 hi1 upperRow1.val upperRow2.val hiFold1 upperRow2.property
private def hi3 := 1579 :: hi2
private theorem hiFold3 : gridRows true 200 hi3 = upperRow3.val :=
  hiStep true 200 1579 hi2 upperRow2.val upperRow3.val hiFold2 upperRow3.property
private def hi4 := 1571 :: hi3
private theorem hiFold4 : gridRows true 200 hi4 = upperRow4.val :=
  hiStep true 200 1571 hi3 upperRow3.val upperRow4.val hiFold3 upperRow4.property
private def hi5 := 1567 :: hi4
private theorem hiFold5 : gridRows true 200 hi5 = upperRow5.val :=
  hiStep true 200 1567 hi4 upperRow4.val upperRow5.val hiFold4 upperRow5.property
private def hi6 := 1559 :: hi5
private theorem hiFold6 : gridRows true 200 hi6 = upperRow6.val :=
  hiStep true 200 1559 hi5 upperRow5.val upperRow6.val hiFold5 upperRow6.property
private def hi7 := 1553 :: hi6
private theorem hiFold7 : gridRows true 200 hi7 = upperRow7.val :=
  hiStep true 200 1553 hi6 upperRow6.val upperRow7.val hiFold6 upperRow7.property
private def hi8 := 1549 :: hi7
private theorem hiFold8 : gridRows true 200 hi8 = upperRow8.val :=
  hiStep true 200 1549 hi7 upperRow7.val upperRow8.val hiFold7 upperRow8.property
private def hi9 := 1543 :: hi8
private theorem hiFold9 : gridRows true 200 hi9 = upperRow9.val :=
  hiStep true 200 1543 hi8 upperRow8.val upperRow9.val hiFold8 upperRow9.property
private def hi10 := 1531 :: hi9
private theorem hiFold10 : gridRows true 200 hi10 = upperRow10.val :=
  hiStep true 200 1531 hi9 upperRow9.val upperRow10.val hiFold9 upperRow10.property
private def hi11 := 1523 :: hi10
private theorem hiFold11 : gridRows true 200 hi11 = upperRow11.val :=
  hiStep true 200 1523 hi10 upperRow10.val upperRow11.val hiFold10 upperRow11.property
private def hi12 := 1511 :: hi11
private theorem hiFold12 : gridRows true 200 hi12 = upperRow12.val :=
  hiStep true 200 1511 hi11 upperRow11.val upperRow12.val hiFold11 upperRow12.property
private def hi13 := 1499 :: hi12
private theorem hiFold13 : gridRows true 200 hi13 = upperRow13.val :=
  hiStep true 200 1499 hi12 upperRow12.val upperRow13.val hiFold12 upperRow13.property
private def hi14 := 1493 :: hi13
private theorem hiFold14 : gridRows true 200 hi14 = upperRow14.val :=
  hiStep true 200 1493 hi13 upperRow13.val upperRow14.val hiFold13 upperRow14.property
private def hi15 := 1489 :: hi14
private theorem hiFold15 : gridRows true 200 hi15 = upperRow15.val :=
  hiStep true 200 1489 hi14 upperRow14.val upperRow15.val hiFold14 upperRow15.property
private def hi16 := 1487 :: hi15
private theorem hiFold16 : gridRows true 200 hi16 = upperRow16.val :=
  hiStep true 200 1487 hi15 upperRow15.val upperRow16.val hiFold15 upperRow16.property
private def hi17 := 1483 :: hi16
private theorem hiFold17 : gridRows true 200 hi17 = upperRow17.val :=
  hiStep true 200 1483 hi16 upperRow16.val upperRow17.val hiFold16 upperRow17.property
private def hi18 := 1481 :: hi17
private theorem hiFold18 : gridRows true 200 hi18 = upperRow18.val :=
  hiStep true 200 1481 hi17 upperRow17.val upperRow18.val hiFold17 upperRow18.property
private def hi19 := 1471 :: hi18
private theorem hiFold19 : gridRows true 200 hi19 = upperRow19.val :=
  hiStep true 200 1471 hi18 upperRow18.val upperRow19.val hiFold18 upperRow19.property
private def hi20 := 1459 :: hi19
private theorem hiFold20 : gridRows true 200 hi20 = upperRow20.val :=
  hiStep true 200 1459 hi19 upperRow19.val upperRow20.val hiFold19 upperRow20.property
private def hi21 := 1453 :: hi20
private theorem hiFold21 : gridRows true 200 hi21 = upperRow21.val :=
  hiStep true 200 1453 hi20 upperRow20.val upperRow21.val hiFold20 upperRow21.property
private def hi22 := 1451 :: hi21
private theorem hiFold22 : gridRows true 200 hi22 = upperRow22.val :=
  hiStep true 200 1451 hi21 upperRow21.val upperRow22.val hiFold21 upperRow22.property
private def hi23 := 1447 :: hi22
private theorem hiFold23 : gridRows true 200 hi23 = upperRow23.val :=
  hiStep true 200 1447 hi22 upperRow22.val upperRow23.val hiFold22 upperRow23.property
private def hi24 := 1439 :: hi23
private theorem hiFold24 : gridRows true 200 hi24 = upperRow24.val :=
  hiStep true 200 1439 hi23 upperRow23.val upperRow24.val hiFold23 upperRow24.property
private def hi25 := 1433 :: hi24
private theorem hiFold25 : gridRows true 200 hi25 = upperRow25.val :=
  hiStep true 200 1433 hi24 upperRow24.val upperRow25.val hiFold24 upperRow25.property
private def hi26 := 1429 :: hi25
private theorem hiFold26 : gridRows true 200 hi26 = upperRow26.val :=
  hiStep true 200 1429 hi25 upperRow25.val upperRow26.val hiFold25 upperRow26.property
private def hi27 := 1427 :: hi26
private theorem hiFold27 : gridRows true 200 hi27 = upperRow27.val :=
  hiStep true 200 1427 hi26 upperRow26.val upperRow27.val hiFold26 upperRow27.property
private def hi28 := 1423 :: hi27
private theorem hiFold28 : gridRows true 200 hi28 = upperRow28.val :=
  hiStep true 200 1423 hi27 upperRow27.val upperRow28.val hiFold27 upperRow28.property
private def hi29 := 1409 :: hi28
private theorem hiFold29 : gridRows true 200 hi29 = upperRow29.val :=
  hiStep true 200 1409 hi28 upperRow28.val upperRow29.val hiFold28 upperRow29.property
private def hi30 := 1399 :: hi29
private theorem hiFold30 : gridRows true 200 hi30 = upperRow30.val :=
  hiStep true 200 1399 hi29 upperRow29.val upperRow30.val hiFold29 upperRow30.property
private def hi31 := 1381 :: hi30
private theorem hiFold31 : gridRows true 200 hi31 = upperRow31.val :=
  hiStep true 200 1381 hi30 upperRow30.val upperRow31.val hiFold30 upperRow31.property
private def hi32 := 1373 :: hi31
private theorem hiFold32 : gridRows true 200 hi32 = upperRow32.val :=
  hiStep true 200 1373 hi31 upperRow31.val upperRow32.val hiFold31 upperRow32.property
private def hi33 := 1367 :: hi32
private theorem hiFold33 : gridRows true 200 hi33 = upperRow33.val :=
  hiStep true 200 1367 hi32 upperRow32.val upperRow33.val hiFold32 upperRow33.property
private def hi34 := 1361 :: hi33
private theorem hiFold34 : gridRows true 200 hi34 = upperRow34.val :=
  hiStep true 200 1361 hi33 upperRow33.val upperRow34.val hiFold33 upperRow34.property
private def hi35 := 1327 :: hi34
private theorem hiFold35 : gridRows true 200 hi35 = upperRow35.val :=
  hiStep true 200 1327 hi34 upperRow34.val upperRow35.val hiFold34 upperRow35.property
private def hi36 := 1321 :: hi35
private theorem hiFold36 : gridRows true 200 hi36 = upperRow36.val :=
  hiStep true 200 1321 hi35 upperRow35.val upperRow36.val hiFold35 upperRow36.property
private def hi37 := 1319 :: hi36
private theorem hiFold37 : gridRows true 200 hi37 = upperRow37.val :=
  hiStep true 200 1319 hi36 upperRow36.val upperRow37.val hiFold36 upperRow37.property
private def hi38 := 1307 :: hi37
private theorem hiFold38 : gridRows true 200 hi38 = upperRow38.val :=
  hiStep true 200 1307 hi37 upperRow37.val upperRow38.val hiFold37 upperRow38.property
private def hi39 := 1303 :: hi38
private theorem hiFold39 : gridRows true 200 hi39 = upperRow39.val :=
  hiStep true 200 1303 hi38 upperRow38.val upperRow39.val hiFold38 upperRow39.property
private def hi40 := 1301 :: hi39
private theorem hiFold40 : gridRows true 200 hi40 = upperRow40.val :=
  hiStep true 200 1301 hi39 upperRow39.val upperRow40.val hiFold39 upperRow40.property
private def hi41 := 1297 :: hi40
private theorem hiFold41 : gridRows true 200 hi41 = upperRow41.val :=
  hiStep true 200 1297 hi40 upperRow40.val upperRow41.val hiFold40 upperRow41.property
private def hi42 := 1291 :: hi41
private theorem hiFold42 : gridRows true 200 hi42 = upperRow42.val :=
  hiStep true 200 1291 hi41 upperRow41.val upperRow42.val hiFold41 upperRow42.property
private def hi43 := 1289 :: hi42
private theorem hiFold43 : gridRows true 200 hi43 = upperRow43.val :=
  hiStep true 200 1289 hi42 upperRow42.val upperRow43.val hiFold42 upperRow43.property
private def hi44 := 1283 :: hi43
private theorem hiFold44 : gridRows true 200 hi44 = upperRow44.val :=
  hiStep true 200 1283 hi43 upperRow43.val upperRow44.val hiFold43 upperRow44.property
private def hi45 := 1279 :: hi44
private theorem hiFold45 : gridRows true 200 hi45 = upperRow45.val :=
  hiStep true 200 1279 hi44 upperRow44.val upperRow45.val hiFold44 upperRow45.property
private def hi46 := 1277 :: hi45
private theorem hiFold46 : gridRows true 200 hi46 = upperRow46.val :=
  hiStep true 200 1277 hi45 upperRow45.val upperRow46.val hiFold45 upperRow46.property
private def hi47 := 1259 :: hi46
private theorem hiFold47 : gridRows true 200 hi47 = upperRow47.val :=
  hiStep true 200 1259 hi46 upperRow46.val upperRow47.val hiFold46 upperRow47.property
private def hi48 := 1249 :: hi47
private theorem hiFold48 : gridRows true 200 hi48 = upperRow48.val :=
  hiStep true 200 1249 hi47 upperRow47.val upperRow48.val hiFold47 upperRow48.property
private def hi49 := 1237 :: hi48
private theorem hiFold49 : gridRows true 200 hi49 = upperRow49.val :=
  hiStep true 200 1237 hi48 upperRow48.val upperRow49.val hiFold48 upperRow49.property
private def hi50 := 1231 :: hi49
private theorem hiFold50 : gridRows true 200 hi50 = upperRow50.val :=
  hiStep true 200 1231 hi49 upperRow49.val upperRow50.val hiFold49 upperRow50.property
private def hi51 := 1229 :: hi50
private theorem hiFold51 : gridRows true 200 hi51 = upperRow51.val :=
  hiStep true 200 1229 hi50 upperRow50.val upperRow51.val hiFold50 upperRow51.property
private def hi52 := 1223 :: hi51
private theorem hiFold52 : gridRows true 200 hi52 = upperRow52.val :=
  hiStep true 200 1223 hi51 upperRow51.val upperRow52.val hiFold51 upperRow52.property
private def hi53 := 1217 :: hi52
private theorem hiFold53 : gridRows true 200 hi53 = upperRow53.val :=
  hiStep true 200 1217 hi52 upperRow52.val upperRow53.val hiFold52 upperRow53.property
private def hi54 := 1213 :: hi53
private theorem hiFold54 : gridRows true 200 hi54 = upperRow54.val :=
  hiStep true 200 1213 hi53 upperRow53.val upperRow54.val hiFold53 upperRow54.property
private def hi55 := 1201 :: hi54
private theorem hiFold55 : gridRows true 200 hi55 = upperRow55.val :=
  hiStep true 200 1201 hi54 upperRow54.val upperRow55.val hiFold54 upperRow55.property
private def hi56 := 1193 :: hi55
private theorem hiFold56 : gridRows true 200 hi56 = upperRow56.val :=
  hiStep true 200 1193 hi55 upperRow55.val upperRow56.val hiFold55 upperRow56.property
private def hi57 := 1187 :: hi56
private theorem hiFold57 : gridRows true 200 hi57 = upperRow57.val :=
  hiStep true 200 1187 hi56 upperRow56.val upperRow57.val hiFold56 upperRow57.property
private def hi58 := 1181 :: hi57
private theorem hiFold58 : gridRows true 200 hi58 = upperRow58.val :=
  hiStep true 200 1181 hi57 upperRow57.val upperRow58.val hiFold57 upperRow58.property
private def hi59 := 1171 :: hi58
private theorem hiFold59 : gridRows true 200 hi59 = upperRow59.val :=
  hiStep true 200 1171 hi58 upperRow58.val upperRow59.val hiFold58 upperRow59.property
private def hi60 := 1163 :: hi59
private theorem hiFold60 : gridRows true 200 hi60 = upperRow60.val :=
  hiStep true 200 1163 hi59 upperRow59.val upperRow60.val hiFold59 upperRow60.property
private def hi61 := 1153 :: hi60
private theorem hiFold61 : gridRows true 200 hi61 = upperRow61.val :=
  hiStep true 200 1153 hi60 upperRow60.val upperRow61.val hiFold60 upperRow61.property
private def hi62 := 1151 :: hi61
private theorem hiFold62 : gridRows true 200 hi62 = upperRow62.val :=
  hiStep true 200 1151 hi61 upperRow61.val upperRow62.val hiFold61 upperRow62.property
private def hi63 := 1129 :: hi62
private theorem hiFold63 : gridRows true 200 hi63 = upperRow63.val :=
  hiStep true 200 1129 hi62 upperRow62.val upperRow63.val hiFold62 upperRow63.property
private def hi64 := 1123 :: hi63
private theorem hiFold64 : gridRows true 200 hi64 = upperRow64.val :=
  hiStep true 200 1123 hi63 upperRow63.val upperRow64.val hiFold63 upperRow64.property
private def hi65 := 1117 :: hi64
private theorem hiFold65 : gridRows true 200 hi65 = upperRow65.val :=
  hiStep true 200 1117 hi64 upperRow64.val upperRow65.val hiFold64 upperRow65.property
private def hi66 := 1109 :: hi65
private theorem hiFold66 : gridRows true 200 hi66 = upperRow66.val :=
  hiStep true 200 1109 hi65 upperRow65.val upperRow66.val hiFold65 upperRow66.property
private def hi67 := 1103 :: hi66
private theorem hiFold67 : gridRows true 200 hi67 = upperRow67.val :=
  hiStep true 200 1103 hi66 upperRow66.val upperRow67.val hiFold66 upperRow67.property
private def hi68 := 1097 :: hi67
private theorem hiFold68 : gridRows true 200 hi68 = upperRow68.val :=
  hiStep true 200 1097 hi67 upperRow67.val upperRow68.val hiFold67 upperRow68.property
private def hi69 := 1093 :: hi68
private theorem hiFold69 : gridRows true 200 hi69 = upperRow69.val :=
  hiStep true 200 1093 hi68 upperRow68.val upperRow69.val hiFold68 upperRow69.property
private def hi70 := 1091 :: hi69
private theorem hiFold70 : gridRows true 200 hi70 = upperRow70.val :=
  hiStep true 200 1091 hi69 upperRow69.val upperRow70.val hiFold69 upperRow70.property
private def hi71 := 1087 :: hi70
private theorem hiFold71 : gridRows true 200 hi71 = upperRow71.val :=
  hiStep true 200 1087 hi70 upperRow70.val upperRow71.val hiFold70 upperRow71.property
private def hi72 := 1069 :: hi71
private theorem hiFold72 : gridRows true 200 hi72 = upperRow72.val :=
  hiStep true 200 1069 hi71 upperRow71.val upperRow72.val hiFold71 upperRow72.property
private def hi73 := 1063 :: hi72
private theorem hiFold73 : gridRows true 200 hi73 = upperRow73.val :=
  hiStep true 200 1063 hi72 upperRow72.val upperRow73.val hiFold72 upperRow73.property
private def hi74 := 1061 :: hi73
private theorem hiFold74 : gridRows true 200 hi74 = upperRow74.val :=
  hiStep true 200 1061 hi73 upperRow73.val upperRow74.val hiFold73 upperRow74.property
private def hi75 := 1051 :: hi74
private theorem hiFold75 : gridRows true 200 hi75 = upperRow75.val :=
  hiStep true 200 1051 hi74 upperRow74.val upperRow75.val hiFold74 upperRow75.property
private def hi76 := 1049 :: hi75
private theorem hiFold76 : gridRows true 200 hi76 = upperRow76.val :=
  hiStep true 200 1049 hi75 upperRow75.val upperRow76.val hiFold75 upperRow76.property
private def hi77 := 1039 :: hi76
private theorem hiFold77 : gridRows true 200 hi77 = upperRow77.val :=
  hiStep true 200 1039 hi76 upperRow76.val upperRow77.val hiFold76 upperRow77.property
private def hi78 := 1033 :: hi77
private theorem hiFold78 : gridRows true 200 hi78 = upperRow78.val :=
  hiStep true 200 1033 hi77 upperRow77.val upperRow78.val hiFold77 upperRow78.property
private def hi79 := 1031 :: hi78
private theorem hiFold79 : gridRows true 200 hi79 = upperRow79.val :=
  hiStep true 200 1031 hi78 upperRow78.val upperRow79.val hiFold78 upperRow79.property
private def hi80 := 1021 :: hi79
private theorem hiFold80 : gridRows true 200 hi80 = upperRow80.val :=
  hiStep true 200 1021 hi79 upperRow79.val upperRow80.val hiFold79 upperRow80.property
private def hi81 := 1019 :: hi80
private theorem hiFold81 : gridRows true 200 hi81 = upperRow81.val :=
  hiStep true 200 1019 hi80 upperRow80.val upperRow81.val hiFold80 upperRow81.property
private def hi82 := 1013 :: hi81
private theorem hiFold82 : gridRows true 200 hi82 = upperRow82.val :=
  hiStep true 200 1013 hi81 upperRow81.val upperRow82.val hiFold81 upperRow82.property
private def hi83 := 1009 :: hi82
private theorem hiFold83 : gridRows true 200 hi83 = upperRow83.val :=
  hiStep true 200 1009 hi82 upperRow82.val upperRow83.val hiFold82 upperRow83.property
private def hi84 := 997 :: hi83
private theorem hiFold84 : gridRows true 200 hi84 = upperRow84.val :=
  hiStep true 200 997 hi83 upperRow83.val upperRow84.val hiFold83 upperRow84.property
private def hi85 := 991 :: hi84
private theorem hiFold85 : gridRows true 200 hi85 = upperRow85.val :=
  hiStep true 200 991 hi84 upperRow84.val upperRow85.val hiFold84 upperRow85.property
private def hi86 := 983 :: hi85
private theorem hiFold86 : gridRows true 200 hi86 = upperRow86.val :=
  hiStep true 200 983 hi85 upperRow85.val upperRow86.val hiFold85 upperRow86.property
private def hi87 := 977 :: hi86
private theorem hiFold87 : gridRows true 200 hi87 = upperRow87.val :=
  hiStep true 200 977 hi86 upperRow86.val upperRow87.val hiFold86 upperRow87.property
private def hi88 := 971 :: hi87
private theorem hiFold88 : gridRows true 200 hi88 = upperRow88.val :=
  hiStep true 200 971 hi87 upperRow87.val upperRow88.val hiFold87 upperRow88.property
private def hi89 := 967 :: hi88
private theorem hiFold89 : gridRows true 200 hi89 = upperRow89.val :=
  hiStep true 200 967 hi88 upperRow88.val upperRow89.val hiFold88 upperRow89.property
private def hi90 := 953 :: hi89
private theorem hiFold90 : gridRows true 200 hi90 = upperRow90.val :=
  hiStep true 200 953 hi89 upperRow89.val upperRow90.val hiFold89 upperRow90.property
private def hi91 := 947 :: hi90
private theorem hiFold91 : gridRows true 200 hi91 = upperRow91.val :=
  hiStep true 200 947 hi90 upperRow90.val upperRow91.val hiFold90 upperRow91.property
private def hi92 := 941 :: hi91
private theorem hiFold92 : gridRows true 200 hi92 = upperRow92.val :=
  hiStep true 200 941 hi91 upperRow91.val upperRow92.val hiFold91 upperRow92.property
private def hi93 := 937 :: hi92
private theorem hiFold93 : gridRows true 200 hi93 = upperRow93.val :=
  hiStep true 200 937 hi92 upperRow92.val upperRow93.val hiFold92 upperRow93.property
private def hi94 := 929 :: hi93
private theorem hiFold94 : gridRows true 200 hi94 = upperRow94.val :=
  hiStep true 200 929 hi93 upperRow93.val upperRow94.val hiFold93 upperRow94.property
private def hi95 := 919 :: hi94
private theorem hiFold95 : gridRows true 200 hi95 = upperRow95.val :=
  hiStep true 200 919 hi94 upperRow94.val upperRow95.val hiFold94 upperRow95.property
private def hi96 := 911 :: hi95
private theorem hiFold96 : gridRows true 200 hi96 = upperRow96.val :=
  hiStep true 200 911 hi95 upperRow95.val upperRow96.val hiFold95 upperRow96.property
private def hi97 := 907 :: hi96
private theorem hiFold97 : gridRows true 200 hi97 = upperRow97.val :=
  hiStep true 200 907 hi96 upperRow96.val upperRow97.val hiFold96 upperRow97.property
private def hi98 := 887 :: hi97
private theorem hiFold98 : gridRows true 200 hi98 = upperRow98.val :=
  hiStep true 200 887 hi97 upperRow97.val upperRow98.val hiFold97 upperRow98.property
private def hi99 := 883 :: hi98
private theorem hiFold99 : gridRows true 200 hi99 = upperRow99.val :=
  hiStep true 200 883 hi98 upperRow98.val upperRow99.val hiFold98 upperRow99.property
private def hi100 := 881 :: hi99
private theorem hiFold100 : gridRows true 200 hi100 = upperRow100.val :=
  hiStep true 200 881 hi99 upperRow99.val upperRow100.val hiFold99 upperRow100.property
private def hi101 := 877 :: hi100
private theorem hiFold101 : gridRows true 200 hi101 = upperRow101.val :=
  hiStep true 200 877 hi100 upperRow100.val upperRow101.val hiFold100 upperRow101.property
private def hi102 := 863 :: hi101
private theorem hiFold102 : gridRows true 200 hi102 = upperRow102.val :=
  hiStep true 200 863 hi101 upperRow101.val upperRow102.val hiFold101 upperRow102.property
private def hi103 := 859 :: hi102
private theorem hiFold103 : gridRows true 200 hi103 = upperRow103.val :=
  hiStep true 200 859 hi102 upperRow102.val upperRow103.val hiFold102 upperRow103.property
private def hi104 := 857 :: hi103
private theorem hiFold104 : gridRows true 200 hi104 = upperRow104.val :=
  hiStep true 200 857 hi103 upperRow103.val upperRow104.val hiFold103 upperRow104.property
private def hi105 := 853 :: hi104
private theorem hiFold105 : gridRows true 200 hi105 = upperRow105.val :=
  hiStep true 200 853 hi104 upperRow104.val upperRow105.val hiFold104 upperRow105.property
private def hi106 := 839 :: hi105
private theorem hiFold106 : gridRows true 200 hi106 = upperRow106.val :=
  hiStep true 200 839 hi105 upperRow105.val upperRow106.val hiFold105 upperRow106.property
private def hi107 := 829 :: hi106
private theorem hiFold107 : gridRows true 200 hi107 = upperRow107.val :=
  hiStep true 200 829 hi106 upperRow106.val upperRow107.val hiFold106 upperRow107.property
private def hi108 := 827 :: hi107
private theorem hiFold108 : gridRows true 200 hi108 = upperRow108.val :=
  hiStep true 200 827 hi107 upperRow107.val upperRow108.val hiFold107 upperRow108.property
private def hi109 := 823 :: hi108
private theorem hiFold109 : gridRows true 200 hi109 = upperRow109.val :=
  hiStep true 200 823 hi108 upperRow108.val upperRow109.val hiFold108 upperRow109.property
private def hi110 := 821 :: hi109
private theorem hiFold110 : gridRows true 200 hi110 = upperRow110.val :=
  hiStep true 200 821 hi109 upperRow109.val upperRow110.val hiFold109 upperRow110.property
private def hi111 := 811 :: hi110
private theorem hiFold111 : gridRows true 200 hi111 = upperRow111.val :=
  hiStep true 200 811 hi110 upperRow110.val upperRow111.val hiFold110 upperRow111.property
private def hi112 := 809 :: hi111
private theorem hiFold112 : gridRows true 200 hi112 = upperRow112.val :=
  hiStep true 200 809 hi111 upperRow111.val upperRow112.val hiFold111 upperRow112.property
private def hi113 := 797 :: hi112
private theorem hiFold113 : gridRows true 200 hi113 = upperRow113.val :=
  hiStep true 200 797 hi112 upperRow112.val upperRow113.val hiFold112 upperRow113.property
private def hi114 := 787 :: hi113
private theorem hiFold114 : gridRows true 200 hi114 = upperRow114.val :=
  hiStep true 200 787 hi113 upperRow113.val upperRow114.val hiFold113 upperRow114.property
private def hi115 := 773 :: hi114
private theorem hiFold115 : gridRows true 200 hi115 = upperRow115.val :=
  hiStep true 200 773 hi114 upperRow114.val upperRow115.val hiFold114 upperRow115.property
private def hi116 := 769 :: hi115
private theorem hiFold116 : gridRows true 200 hi116 = upperRow116.val :=
  hiStep true 200 769 hi115 upperRow115.val upperRow116.val hiFold115 upperRow116.property
private def hi117 := 761 :: hi116
private theorem hiFold117 : gridRows true 200 hi117 = upperRow117.val :=
  hiStep true 200 761 hi116 upperRow116.val upperRow117.val hiFold116 upperRow117.property
private def hi118 := 757 :: hi117
private theorem hiFold118 : gridRows true 200 hi118 = upperRow118.val :=
  hiStep true 200 757 hi117 upperRow117.val upperRow118.val hiFold117 upperRow118.property
private def hi119 := 751 :: hi118
private theorem hiFold119 : gridRows true 200 hi119 = upperRow119.val :=
  hiStep true 200 751 hi118 upperRow118.val upperRow119.val hiFold118 upperRow119.property
private def hi120 := 743 :: hi119
private theorem hiFold120 : gridRows true 200 hi120 = upperRow120.val :=
  hiStep true 200 743 hi119 upperRow119.val upperRow120.val hiFold119 upperRow120.property
private def hi121 := 739 :: hi120
private theorem hiFold121 : gridRows true 200 hi121 = upperRow121.val :=
  hiStep true 200 739 hi120 upperRow120.val upperRow121.val hiFold120 upperRow121.property
private def hi122 := 733 :: hi121
private theorem hiFold122 : gridRows true 200 hi122 = upperRow122.val :=
  hiStep true 200 733 hi121 upperRow121.val upperRow122.val hiFold121 upperRow122.property
private def hi123 := 727 :: hi122
private theorem hiFold123 : gridRows true 200 hi123 = upperRow123.val :=
  hiStep true 200 727 hi122 upperRow122.val upperRow123.val hiFold122 upperRow123.property
private def hi124 := 719 :: hi123
private theorem hiFold124 : gridRows true 200 hi124 = upperRow124.val :=
  hiStep true 200 719 hi123 upperRow123.val upperRow124.val hiFold123 upperRow124.property
private def hi125 := 709 :: hi124
private theorem hiFold125 : gridRows true 200 hi125 = upperRow125.val :=
  hiStep true 200 709 hi124 upperRow124.val upperRow125.val hiFold124 upperRow125.property
private def hi126 := 701 :: hi125
private theorem hiFold126 : gridRows true 200 hi126 = upperRow126.val :=
  hiStep true 200 701 hi125 upperRow125.val upperRow126.val hiFold125 upperRow126.property
private def hi127 := 691 :: hi126
private theorem hiFold127 : gridRows true 200 hi127 = upperRow127.val :=
  hiStep true 200 691 hi126 upperRow126.val upperRow127.val hiFold126 upperRow127.property
private def hi128 := 683 :: hi127
private theorem hiFold128 : gridRows true 200 hi128 = upperRow128.val :=
  hiStep true 200 683 hi127 upperRow127.val upperRow128.val hiFold127 upperRow128.property
private def hi129 := 677 :: hi128
private theorem hiFold129 : gridRows true 200 hi129 = upperRow129.val :=
  hiStep true 200 677 hi128 upperRow128.val upperRow129.val hiFold128 upperRow129.property
private def hi130 := 673 :: hi129
private theorem hiFold130 : gridRows true 200 hi130 = upperRow130.val :=
  hiStep true 200 673 hi129 upperRow129.val upperRow130.val hiFold129 upperRow130.property
private def hi131 := 661 :: hi130
private theorem hiFold131 : gridRows true 200 hi131 = upperRow131.val :=
  hiStep true 200 661 hi130 upperRow130.val upperRow131.val hiFold130 upperRow131.property
private def hi132 := 659 :: hi131
private theorem hiFold132 : gridRows true 200 hi132 = upperRow132.val :=
  hiStep true 200 659 hi131 upperRow131.val upperRow132.val hiFold131 upperRow132.property
private def hi133 := 653 :: hi132
private theorem hiFold133 : gridRows true 200 hi133 = upperRow133.val :=
  hiStep true 200 653 hi132 upperRow132.val upperRow133.val hiFold132 upperRow133.property
private def hi134 := 647 :: hi133
private theorem hiFold134 : gridRows true 200 hi134 = upperRow134.val :=
  hiStep true 200 647 hi133 upperRow133.val upperRow134.val hiFold133 upperRow134.property
private def hi135 := 643 :: hi134
private theorem hiFold135 : gridRows true 200 hi135 = upperRow135.val :=
  hiStep true 200 643 hi134 upperRow134.val upperRow135.val hiFold134 upperRow135.property
private def hi136 := 641 :: hi135
private theorem hiFold136 : gridRows true 200 hi136 = upperRow136.val :=
  hiStep true 200 641 hi135 upperRow135.val upperRow136.val hiFold135 upperRow136.property
private def hi137 := 631 :: hi136
private theorem hiFold137 : gridRows true 200 hi137 = upperRow137.val :=
  hiStep true 200 631 hi136 upperRow136.val upperRow137.val hiFold136 upperRow137.property
private def hi138 := 619 :: hi137
private theorem hiFold138 : gridRows true 200 hi138 = upperRow138.val :=
  hiStep true 200 619 hi137 upperRow137.val upperRow138.val hiFold137 upperRow138.property
private def hi139 := 617 :: hi138
private theorem hiFold139 : gridRows true 200 hi139 = upperRow139.val :=
  hiStep true 200 617 hi138 upperRow138.val upperRow139.val hiFold138 upperRow139.property
private def hi140 := 613 :: hi139
private theorem hiFold140 : gridRows true 200 hi140 = upperRow140.val :=
  hiStep true 200 613 hi139 upperRow139.val upperRow140.val hiFold139 upperRow140.property
private def hi141 := 607 :: hi140
private theorem hiFold141 : gridRows true 200 hi141 = upperRow141.val :=
  hiStep true 200 607 hi140 upperRow140.val upperRow141.val hiFold140 upperRow141.property
private def hi142 := 601 :: hi141
private theorem hiFold142 : gridRows true 200 hi142 = upperRow142.val :=
  hiStep true 200 601 hi141 upperRow141.val upperRow142.val hiFold141 upperRow142.property
private def hi143 := 599 :: hi142
private theorem hiFold143 : gridRows true 200 hi143 = upperRow143.val :=
  hiStep true 200 599 hi142 upperRow142.val upperRow143.val hiFold142 upperRow143.property
private def hi144 := 593 :: hi143
private theorem hiFold144 : gridRows true 200 hi144 = upperRow144.val :=
  hiStep true 200 593 hi143 upperRow143.val upperRow144.val hiFold143 upperRow144.property
private def hi145 := 587 :: hi144
private theorem hiFold145 : gridRows true 200 hi145 = upperRow145.val :=
  hiStep true 200 587 hi144 upperRow144.val upperRow145.val hiFold144 upperRow145.property
private def hi146 := 577 :: hi145
private theorem hiFold146 : gridRows true 200 hi146 = upperRow146.val :=
  hiStep true 200 577 hi145 upperRow145.val upperRow146.val hiFold145 upperRow146.property
private def hi147 := 571 :: hi146
private theorem hiFold147 : gridRows true 200 hi147 = upperRow147.val :=
  hiStep true 200 571 hi146 upperRow146.val upperRow147.val hiFold146 upperRow147.property
private def hi148 := 569 :: hi147
private theorem hiFold148 : gridRows true 200 hi148 = upperRow148.val :=
  hiStep true 200 569 hi147 upperRow147.val upperRow148.val hiFold147 upperRow148.property
private def hi149 := 563 :: hi148
private theorem hiFold149 : gridRows true 200 hi149 = upperRow149.val :=
  hiStep true 200 563 hi148 upperRow148.val upperRow149.val hiFold148 upperRow149.property
private def hi150 := 557 :: hi149
private theorem hiFold150 : gridRows true 200 hi150 = upperRow150.val :=
  hiStep true 200 557 hi149 upperRow149.val upperRow150.val hiFold149 upperRow150.property
private def hi151 := 547 :: hi150
private theorem hiFold151 : gridRows true 200 hi151 = upperRow151.val :=
  hiStep true 200 547 hi150 upperRow150.val upperRow151.val hiFold150 upperRow151.property
private def hi152 := 541 :: hi151
private theorem hiFold152 : gridRows true 200 hi152 = upperRow152.val :=
  hiStep true 200 541 hi151 upperRow151.val upperRow152.val hiFold151 upperRow152.property
private def hi153 := 523 :: hi152
private theorem hiFold153 : gridRows true 200 hi153 = upperRow153.val :=
  hiStep true 200 523 hi152 upperRow152.val upperRow153.val hiFold152 upperRow153.property
private def hi154 := 521 :: hi153
private theorem hiFold154 : gridRows true 200 hi154 = upperRow154.val :=
  hiStep true 200 521 hi153 upperRow153.val upperRow154.val hiFold153 upperRow154.property
private def hi155 := 509 :: hi154
private theorem hiFold155 : gridRows true 200 hi155 = upperRow155.val :=
  hiStep true 200 509 hi154 upperRow154.val upperRow155.val hiFold154 upperRow155.property
private def hi156 := 503 :: hi155
private theorem hiFold156 : gridRows true 200 hi156 = upperRow156.val :=
  hiStep true 200 503 hi155 upperRow155.val upperRow156.val hiFold155 upperRow156.property
private def hi157 := 499 :: hi156
private theorem hiFold157 : gridRows true 200 hi157 = upperRow157.val :=
  hiStep true 200 499 hi156 upperRow156.val upperRow157.val hiFold156 upperRow157.property
private def hi158 := 491 :: hi157
private theorem hiFold158 : gridRows true 200 hi158 = upperRow158.val :=
  hiStep true 200 491 hi157 upperRow157.val upperRow158.val hiFold157 upperRow158.property
private def hi159 := 487 :: hi158
private theorem hiFold159 : gridRows true 200 hi159 = upperRow159.val :=
  hiStep true 200 487 hi158 upperRow158.val upperRow159.val hiFold158 upperRow159.property
private def hi160 := 479 :: hi159
private theorem hiFold160 : gridRows true 200 hi160 = upperRow160.val :=
  hiStep true 200 479 hi159 upperRow159.val upperRow160.val hiFold159 upperRow160.property
private def hi161 := 467 :: hi160
private theorem hiFold161 : gridRows true 200 hi161 = upperRow161.val :=
  hiStep true 200 467 hi160 upperRow160.val upperRow161.val hiFold160 upperRow161.property
private def hi162 := 463 :: hi161
private theorem hiFold162 : gridRows true 200 hi162 = upperRow162.val :=
  hiStep true 200 463 hi161 upperRow161.val upperRow162.val hiFold161 upperRow162.property
private def hi163 := 461 :: hi162
private theorem hiFold163 : gridRows true 200 hi163 = upperRow163.val :=
  hiStep true 200 461 hi162 upperRow162.val upperRow163.val hiFold162 upperRow163.property
private def hi164 := 457 :: hi163
private theorem hiFold164 : gridRows true 200 hi164 = upperRow164.val :=
  hiStep true 200 457 hi163 upperRow163.val upperRow164.val hiFold163 upperRow164.property
private def hi165 := 449 :: hi164
private theorem hiFold165 : gridRows true 200 hi165 = upperRow165.val :=
  hiStep true 200 449 hi164 upperRow164.val upperRow165.val hiFold164 upperRow165.property
private def hi166 := 443 :: hi165
private theorem hiFold166 : gridRows true 200 hi166 = upperRow166.val :=
  hiStep true 200 443 hi165 upperRow165.val upperRow166.val hiFold165 upperRow166.property
private def hi167 := 439 :: hi166
private theorem hiFold167 : gridRows true 200 hi167 = upperRow167.val :=
  hiStep true 200 439 hi166 upperRow166.val upperRow167.val hiFold166 upperRow167.property
private def hi168 := 433 :: hi167
private theorem hiFold168 : gridRows true 200 hi168 = upperRow168.val :=
  hiStep true 200 433 hi167 upperRow167.val upperRow168.val hiFold167 upperRow168.property
private def hi169 := 431 :: hi168
private theorem hiFold169 : gridRows true 200 hi169 = upperRow169.val :=
  hiStep true 200 431 hi168 upperRow168.val upperRow169.val hiFold168 upperRow169.property
private def hi170 := 421 :: hi169
private theorem hiFold170 : gridRows true 200 hi170 = upperRow170.val :=
  hiStep true 200 421 hi169 upperRow169.val upperRow170.val hiFold169 upperRow170.property
private def hi171 := 419 :: hi170
private theorem hiFold171 : gridRows true 200 hi171 = upperRow171.val :=
  hiStep true 200 419 hi170 upperRow170.val upperRow171.val hiFold170 upperRow171.property
private def hi172 := 409 :: hi171
private theorem hiFold172 : gridRows true 200 hi172 = upperRow172.val :=
  hiStep true 200 409 hi171 upperRow171.val upperRow172.val hiFold171 upperRow172.property
private def hi173 := 401 :: hi172
private theorem hiFold173 : gridRows true 200 hi173 = upperRow173.val :=
  hiStep true 200 401 hi172 upperRow172.val upperRow173.val hiFold172 upperRow173.property
private def hi174 := 397 :: hi173
private theorem hiFold174 : gridRows true 200 hi174 = upperRow174.val :=
  hiStep true 200 397 hi173 upperRow173.val upperRow174.val hiFold173 upperRow174.property
private def hi175 := 389 :: hi174
private theorem hiFold175 : gridRows true 200 hi175 = upperRow175.val :=
  hiStep true 200 389 hi174 upperRow174.val upperRow175.val hiFold174 upperRow175.property
private def hi176 := 383 :: hi175
private theorem hiFold176 : gridRows true 200 hi176 = upperRow176.val :=
  hiStep true 200 383 hi175 upperRow175.val upperRow176.val hiFold175 upperRow176.property
private def hi177 := 379 :: hi176
private theorem hiFold177 : gridRows true 200 hi177 = upperRow177.val :=
  hiStep true 200 379 hi176 upperRow176.val upperRow177.val hiFold176 upperRow177.property
private def hi178 := 373 :: hi177
private theorem hiFold178 : gridRows true 200 hi178 = upperRow178.val :=
  hiStep true 200 373 hi177 upperRow177.val upperRow178.val hiFold177 upperRow178.property
private def hi179 := 367 :: hi178
private theorem hiFold179 : gridRows true 200 hi179 = upperRow179.val :=
  hiStep true 200 367 hi178 upperRow178.val upperRow179.val hiFold178 upperRow179.property
private def hi180 := 359 :: hi179
private theorem hiFold180 : gridRows true 200 hi180 = upperRow180.val :=
  hiStep true 200 359 hi179 upperRow179.val upperRow180.val hiFold179 upperRow180.property
private def hi181 := 353 :: hi180
private theorem hiFold181 : gridRows true 200 hi181 = upperRow181.val :=
  hiStep true 200 353 hi180 upperRow180.val upperRow181.val hiFold180 upperRow181.property
private def hi182 := 349 :: hi181
private theorem hiFold182 : gridRows true 200 hi182 = upperRow182.val :=
  hiStep true 200 349 hi181 upperRow181.val upperRow182.val hiFold181 upperRow182.property
private def hi183 := 347 :: hi182
private theorem hiFold183 : gridRows true 200 hi183 = upperRow183.val :=
  hiStep true 200 347 hi182 upperRow182.val upperRow183.val hiFold182 upperRow183.property
private def hi184 := 337 :: hi183
private theorem hiFold184 : gridRows true 200 hi184 = upperRow184.val :=
  hiStep true 200 337 hi183 upperRow183.val upperRow184.val hiFold183 upperRow184.property
private def hi185 := 331 :: hi184
private theorem hiFold185 : gridRows true 200 hi185 = upperRow185.val :=
  hiStep true 200 331 hi184 upperRow184.val upperRow185.val hiFold184 upperRow185.property
private def hi186 := 317 :: hi185
private theorem hiFold186 : gridRows true 200 hi186 = upperRow186.val :=
  hiStep true 200 317 hi185 upperRow185.val upperRow186.val hiFold185 upperRow186.property
private def hi187 := 313 :: hi186
private theorem hiFold187 : gridRows true 200 hi187 = upperRow187.val :=
  hiStep true 200 313 hi186 upperRow186.val upperRow187.val hiFold186 upperRow187.property
private def hi188 := 311 :: hi187
private theorem hiFold188 : gridRows true 200 hi188 = upperRow188.val :=
  hiStep true 200 311 hi187 upperRow187.val upperRow188.val hiFold187 upperRow188.property
private def hi189 := 307 :: hi188
private theorem hiFold189 : gridRows true 200 hi189 = upperRow189.val :=
  hiStep true 200 307 hi188 upperRow188.val upperRow189.val hiFold188 upperRow189.property
private def hi190 := 293 :: hi189
private theorem hiFold190 : gridRows true 200 hi190 = upperRow190.val :=
  hiStep true 200 293 hi189 upperRow189.val upperRow190.val hiFold189 upperRow190.property
private def hi191 := 283 :: hi190
private theorem hiFold191 : gridRows true 200 hi191 = upperRow191.val :=
  hiStep true 200 283 hi190 upperRow190.val upperRow191.val hiFold190 upperRow191.property
private def hi192 := 281 :: hi191
private theorem hiFold192 : gridRows true 200 hi192 = upperRow192.val :=
  hiStep true 200 281 hi191 upperRow191.val upperRow192.val hiFold191 upperRow192.property
private def hi193 := 277 :: hi192
private theorem hiFold193 : gridRows true 200 hi193 = upperRow193.val :=
  hiStep true 200 277 hi192 upperRow192.val upperRow193.val hiFold192 upperRow193.property
private def hi194 := 271 :: hi193
private theorem hiFold194 : gridRows true 200 hi194 = upperRow194.val :=
  hiStep true 200 271 hi193 upperRow193.val upperRow194.val hiFold193 upperRow194.property
private def hi195 := 269 :: hi194
private theorem hiFold195 : gridRows true 200 hi195 = upperRow195.val :=
  hiStep true 200 269 hi194 upperRow194.val upperRow195.val hiFold194 upperRow195.property
private def hi196 := 263 :: hi195
private theorem hiFold196 : gridRows true 200 hi196 = upperRow196.val :=
  hiStep true 200 263 hi195 upperRow195.val upperRow196.val hiFold195 upperRow196.property
private def hi197 := 257 :: hi196
private theorem hiFold197 : gridRows true 200 hi197 = upperRow197.val :=
  hiStep true 200 257 hi196 upperRow196.val upperRow197.val hiFold196 upperRow197.property
private def hi198 := 251 :: hi197
private theorem hiFold198 : gridRows true 200 hi198 = upperRow198.val :=
  hiStep true 200 251 hi197 upperRow197.val upperRow198.val hiFold197 upperRow198.property
private def hi199 := 241 :: hi198
private theorem hiFold199 : gridRows true 200 hi199 = upperRow199.val :=
  hiStep true 200 241 hi198 upperRow198.val upperRow199.val hiFold198 upperRow199.property
private def hi200 := 239 :: hi199
private theorem hiFold200 : gridRows true 200 hi200 = upperRow200.val :=
  hiStep true 200 239 hi199 upperRow199.val upperRow200.val hiFold199 upperRow200.property
private def hi201 := 233 :: hi200
private theorem hiFold201 : gridRows true 200 hi201 = upperRow201.val :=
  hiStep true 200 233 hi200 upperRow200.val upperRow201.val hiFold200 upperRow201.property
private def hi202 := 229 :: hi201
private theorem hiFold202 : gridRows true 200 hi202 = upperRow202.val :=
  hiStep true 200 229 hi201 upperRow201.val upperRow202.val hiFold201 upperRow202.property
private def hi203 := 227 :: hi202
private theorem hiFold203 : gridRows true 200 hi203 = upperRow203.val :=
  hiStep true 200 227 hi202 upperRow202.val upperRow203.val hiFold202 upperRow203.property
private def hi204 := 223 :: hi203
private theorem hiFold204 : gridRows true 200 hi204 = upperRow204.val :=
  hiStep true 200 223 hi203 upperRow203.val upperRow204.val hiFold203 upperRow204.property
private def hi205 := 211 :: hi204
private theorem hiFold205 : gridRows true 200 hi205 = upperRow205.val :=
  hiStep true 200 211 hi204 upperRow204.val upperRow205.val hiFold204 upperRow205.property
private def hi206 := 199 :: hi205
private theorem hiFold206 : gridRows true 200 hi206 = upperRow206.val :=
  hiStep true 200 199 hi205 upperRow205.val upperRow206.val hiFold205 upperRow206.property
private def hi207 := 197 :: hi206
private theorem hiFold207 : gridRows true 200 hi207 = upperRow207.val :=
  hiStep true 200 197 hi206 upperRow206.val upperRow207.val hiFold206 upperRow207.property
private def hi208 := 193 :: hi207
private theorem hiFold208 : gridRows true 200 hi208 = upperRow208.val :=
  hiStep true 200 193 hi207 upperRow207.val upperRow208.val hiFold207 upperRow208.property
private def hi209 := 191 :: hi208
private theorem hiFold209 : gridRows true 200 hi209 = upperRow209.val :=
  hiStep true 200 191 hi208 upperRow208.val upperRow209.val hiFold208 upperRow209.property
private def hi210 := 181 :: hi209
private theorem hiFold210 : gridRows true 200 hi210 = upperRow210.val :=
  hiStep true 200 181 hi209 upperRow209.val upperRow210.val hiFold209 upperRow210.property
private def hi211 := 179 :: hi210
private theorem hiFold211 : gridRows true 200 hi211 = upperRow211.val :=
  hiStep true 200 179 hi210 upperRow210.val upperRow211.val hiFold210 upperRow211.property
private def hi212 := 173 :: hi211
private theorem hiFold212 : gridRows true 200 hi212 = upperRow212.val :=
  hiStep true 200 173 hi211 upperRow211.val upperRow212.val hiFold211 upperRow212.property
private def hi213 := 167 :: hi212
private theorem hiFold213 : gridRows true 200 hi213 = upperRow213.val :=
  hiStep true 200 167 hi212 upperRow212.val upperRow213.val hiFold212 upperRow213.property
private def hi214 := 163 :: hi213
private theorem hiFold214 : gridRows true 200 hi214 = upperRow214.val :=
  hiStep true 200 163 hi213 upperRow213.val upperRow214.val hiFold213 upperRow214.property
private def hi215 := 157 :: hi214
private theorem hiFold215 : gridRows true 200 hi215 = upperRow215.val :=
  hiStep true 200 157 hi214 upperRow214.val upperRow215.val hiFold214 upperRow215.property
private def hi216 := 151 :: hi215
private theorem hiFold216 : gridRows true 200 hi216 = upperRow216.val :=
  hiStep true 200 151 hi215 upperRow215.val upperRow216.val hiFold215 upperRow216.property
private def hi217 := 149 :: hi216
private theorem hiFold217 : gridRows true 200 hi217 = upperRow217.val :=
  hiStep true 200 149 hi216 upperRow216.val upperRow217.val hiFold216 upperRow217.property
private def hi218 := 139 :: hi217
private theorem hiFold218 : gridRows true 200 hi218 = upperRow218.val :=
  hiStep true 200 139 hi217 upperRow217.val upperRow218.val hiFold217 upperRow218.property
private def hi219 := 137 :: hi218
private theorem hiFold219 : gridRows true 200 hi219 = upperRow219.val :=
  hiStep true 200 137 hi218 upperRow218.val upperRow219.val hiFold218 upperRow219.property
private def hi220 := 131 :: hi219
private theorem hiFold220 : gridRows true 200 hi220 = upperRow220.val :=
  hiStep true 200 131 hi219 upperRow219.val upperRow220.val hiFold219 upperRow220.property
private def hi221 := 127 :: hi220
private theorem hiFold221 : gridRows true 200 hi221 = upperRow221.val :=
  hiStep true 200 127 hi220 upperRow220.val upperRow221.val hiFold220 upperRow221.property
private def hi222 := 113 :: hi221
private theorem hiFold222 : gridRows true 200 hi222 = upperRow222.val :=
  hiStep true 200 113 hi221 upperRow221.val upperRow222.val hiFold221 upperRow222.property
private def hi223 := 109 :: hi222
private theorem hiFold223 : gridRows true 200 hi223 = upperRow223.val :=
  hiStep true 200 109 hi222 upperRow222.val upperRow223.val hiFold222 upperRow223.property
private def hi224 := 107 :: hi223
private theorem hiFold224 : gridRows true 200 hi224 = upperRow224.val :=
  hiStep true 200 107 hi223 upperRow223.val upperRow224.val hiFold223 upperRow224.property
private def hi225 := 103 :: hi224
private theorem hiFold225 : gridRows true 200 hi225 = upperRow225.val :=
  hiStep true 200 103 hi224 upperRow224.val upperRow225.val hiFold224 upperRow225.property
private def hi226 := 101 :: hi225
private theorem hiFold226 : gridRows true 200 hi226 = upperRow226.val :=
  hiStep true 200 101 hi225 upperRow225.val upperRow226.val hiFold225 upperRow226.property
private def hi227 := 97 :: hi226
private theorem hiFold227 : gridRows true 200 hi227 = upperRow227.val :=
  hiStep true 200 97 hi226 upperRow226.val upperRow227.val hiFold226 upperRow227.property
private def hi228 := 89 :: hi227
private theorem hiFold228 : gridRows true 200 hi228 = upperRow228.val :=
  hiStep true 200 89 hi227 upperRow227.val upperRow228.val hiFold227 upperRow228.property
private def hi229 := 83 :: hi228
private theorem hiFold229 : gridRows true 200 hi229 = upperRow229.val :=
  hiStep true 200 83 hi228 upperRow228.val upperRow229.val hiFold228 upperRow229.property
private def hi230 := 79 :: hi229
private theorem hiFold230 : gridRows true 200 hi230 = upperRow230.val :=
  hiStep true 200 79 hi229 upperRow229.val upperRow230.val hiFold229 upperRow230.property
private def hi231 := 73 :: hi230
private theorem hiFold231 : gridRows true 200 hi231 = upperRow231.val :=
  hiStep true 200 73 hi230 upperRow230.val upperRow231.val hiFold230 upperRow231.property
private def hi232 := 71 :: hi231
private theorem hiFold232 : gridRows true 200 hi232 = upperRow232.val :=
  hiStep true 200 71 hi231 upperRow231.val upperRow232.val hiFold231 upperRow232.property
private def hi233 := 67 :: hi232
private theorem hiFold233 : gridRows true 200 hi233 = upperRow233.val :=
  hiStep true 200 67 hi232 upperRow232.val upperRow233.val hiFold232 upperRow233.property
private def hi234 := 61 :: hi233
private theorem hiFold234 : gridRows true 200 hi234 = upperRow234.val :=
  hiStep true 200 61 hi233 upperRow233.val upperRow234.val hiFold233 upperRow234.property
private def hi235 := 59 :: hi234
private theorem hiFold235 : gridRows true 200 hi235 = upperRow235.val :=
  hiStep true 200 59 hi234 upperRow234.val upperRow235.val hiFold234 upperRow235.property
private def hi236 := 53 :: hi235
private theorem hiFold236 : gridRows true 200 hi236 = upperRow236.val :=
  hiStep true 200 53 hi235 upperRow235.val upperRow236.val hiFold235 upperRow236.property
private def hi237 := 47 :: hi236
private theorem hiFold237 : gridRows true 200 hi237 = upperRow237.val :=
  hiStep true 200 47 hi236 upperRow236.val upperRow237.val hiFold236 upperRow237.property
private def hi238 := 43 :: hi237
private theorem hiFold238 : gridRows true 200 hi238 = upperRow238.val :=
  hiStep true 200 43 hi237 upperRow237.val upperRow238.val hiFold237 upperRow238.property
private def hi239 := 41 :: hi238
private theorem hiFold239 : gridRows true 200 hi239 = upperRow239.val :=
  hiStep true 200 41 hi238 upperRow238.val upperRow239.val hiFold238 upperRow239.property
private def hi240 := 37 :: hi239
private theorem hiFold240 : gridRows true 200 hi240 = upperRow240.val :=
  hiStep true 200 37 hi239 upperRow239.val upperRow240.val hiFold239 upperRow240.property
private def hi241 := 31 :: hi240
private theorem hiFold241 : gridRows true 200 hi241 = upperRow241.val :=
  hiStep true 200 31 hi240 upperRow240.val upperRow241.val hiFold240 upperRow241.property
private def hi242 := 29 :: hi241
private theorem hiFold242 : gridRows true 200 hi242 = upperRow242.val :=
  hiStep true 200 29 hi241 upperRow241.val upperRow242.val hiFold241 upperRow242.property
private def hi243 := 23 :: hi242
private theorem hiFold243 : gridRows true 200 hi243 = upperRow243.val :=
  hiStep true 200 23 hi242 upperRow242.val upperRow243.val hiFold242 upperRow243.property
private def hi244 := 19 :: hi243
private theorem hiFold244 : gridRows true 200 hi244 = upperRow244.val :=
  hiStep true 200 19 hi243 upperRow243.val upperRow244.val hiFold243 upperRow244.property
private def hi245 := 17 :: hi244
private theorem hiFold245 : gridRows true 200 hi245 = upperRow245.val :=
  hiStep true 200 17 hi244 upperRow244.val upperRow245.val hiFold244 upperRow245.property
private def hi246 := 13 :: hi245
private theorem hiFold246 : gridRows true 200 hi246 = upperRow246.val :=
  hiStep true 200 13 hi245 upperRow245.val upperRow246.val hiFold245 upperRow246.property
private def hi247 := 11 :: hi246
private theorem hiFold247 : gridRows true 200 hi247 = upperRow247.val :=
  hiStep true 200 11 hi246 upperRow246.val upperRow247.val hiFold246 upperRow247.property
private def hi248 := 7 :: hi247
private theorem hiFold248 : gridRows true 200 hi248 = upperRow248.val :=
  hiStep true 200 7 hi247 upperRow247.val upperRow248.val hiFold247 upperRow248.property
private def hi249 := 5 :: hi248
private theorem hiFold249 : gridRows true 200 hi249 = upperRow249.val :=
  hiStep true 200 5 hi248 upperRow248.val upperRow249.val hiFold248 upperRow249.property
private def hi250 := 3 :: hi249
private theorem hiFold250 : gridRows true 200 hi250 = upperRow250.val :=
  hiStep true 200 3 hi249 upperRow249.val upperRow250.val hiFold249 upperRow250.property
private def hi251 := 2 :: hi250
private theorem hiFold251 : gridRows true 200 hi251 = upperRow251.val :=
  hiStep true 200 2 hi250 upperRow250.val upperRow251.val hiFold250 upperRow251.property
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem hiPrimes : primeList 1600 = hi251 := by
  let ps := List.range (1600+1)
  refine (List.filter_congr (l := ps) (q := fun p => decide (2 ≤ p ∧ p.minFac = p))
    (fun _ _ => decide_eq_decide.mpr Nat.prime_def_minFac)).trans ?_
  decide +kernel
theorem hiCertificate : atScore (gridRows true 200 (primeList 1600)) 200 200 = 1071306953153767190 :=
  (congrArg (fun r => atScore r 200 200) ((congrArg (gridRows true 200) hiPrimes).trans hiFold251)).trans upper_result
end UnitaryPacked

theorem OMA.solution : type_of% @OMA.S_oeis_a302993.main :=
  UnitaryDensity.solve_with_tables UnitaryPacked.loCertificate UnitaryPacked.hiCertificate
