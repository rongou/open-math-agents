import OMAReductions.R_oeis_a273003_R1_H2_R1

/-!
# OEIS A273003 — finite sieve for the low digits of descending Fibonacci numbers

Credit: @vincentkoc

This Lean proof formalizes the suffix sieve proposed by @olegalekseevichzu-web
in OMA reduction #113857 for the statement contributed by @eltociear.
The OEIS sequence is due to Alonso del Arte. The four parameter triples
and cutoffs are those of the reduction.

We enumerate admissible low decimal digits by lifting the index modulo
15 · 10^j. At the midpoint the square of the current decimal modulus
is divisible by the final modulus. The remaining jumps therefore act
linearly, and a checked modular inverse tests each possible upper suffix.
Each root's finite search is partitioned into consecutive address intervals, so
individual kernel checks can release their working memory.

AI assistance: OpenAI Codex.
-/
namespace FibSuffix
open OMA.S_oeis_a273003

abbrev Pair := ℕ × ℕ

/-- Coordinates of a power of X modulo X²-X-1, in the basis X,1. -/
def value : ℕ → Pair
  | 0 => (0,1)
  | n+1 => let (a,b) := value n; (a+b,a)

def prod (x y : Pair) : Pair :=
  (x.1*y.1+x.1*y.2+x.2*y.1, x.1*y.1+x.2*y.2)

def cut (m : ℕ) (x : Pair) : Pair := (x.1%m,x.2%m)
def mul (m : ℕ) (x y : Pair) : Pair := cut m (prod x y)

theorem first (n : ℕ) : (value n).1 = Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h0 h1 =>
    change (value (n+1)).1 + (value n).1 = _
    rw [h0,h1,Nat.fib_add_two,Nat.add_comm]

theorem value_add (n t : ℕ) : value (n+t) = prod (value n) (value t) := by
  induction t with
  | zero => simp [value, prod]
  | succ t ih =>
    rw [Nat.add_succ]
    change ((value (n+t)).1 + (value (n+t)).2, (value (n+t)).1) = _
    rw [ih]
    ext <;> simp [prod,value] <;> ring

theorem mul_cut (m : ℕ) (x y : Pair) : mul m (cut m x) (cut m y) = cut m (prod x y) := by
  ext <;> simp only [mul, cut, prod] <;> simp [Nat.add_mod, Nat.mul_mod]

def atIndex (m n : ℕ) := cut m (value n)

theorem shift (m n t : ℕ) :
    mul m (atIndex m n) (atIndex m t) = atIndex m (n+t) := by
  rw [atIndex,atIndex,mul_cut,atIndex,value_add]

/-- Least-significant-first decimal prefixes, retaining zeros within the specified width. -/
def low (k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | w+1, lo, x =>
    decide (lo ≤ x%10 ∧ x%10 < k) && low k w (x%10) (x/10)

theorem low_of_count (k w lo x : ℕ) (hs : (Nat.digits 10 x).Pairwise (· ≤ ·))
    (hl : ∀ d ∈ Nat.digits 10 x, lo ≤ d)
    (hc : w ≤ (Nat.digits 10 x).countP (fun d => d < k)) : low k w lo x = true := by
  induction w generalizing x lo with
  | zero => rfl
  | succ w ih =>
    have hx : x ≠ 0 := by rintro rfl; simp at hc
    rw [Nat.digits_eq_cons_digits_div (by decide) hx] at hs hl hc
    obtain ⟨tail,order⟩ := List.pairwise_cons.mp hs
    have hd : x%10 < k := by
      by_contra! high
      have z : (Nat.digits 10 (x / 10)).countP (fun d => decide (d < k)) = 0 := by
        rw [List.countP_eq_zero]
        intro d hd
        simp only [decide_eq_true_eq, not_lt]
        exact high.trans (tail d hd)
      simp [Nat.not_lt.mpr high, z] at hc
    simp only [List.countP_cons, decide_eq_true hd, ↓reduceIte] at hc
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hl _ (.head _),hd⟩,
      ih _ _ order tail (by omega)⟩

theorem prefix_of_counterexample {n k w : ℕ} (hd : IsDescendingDigits (Nat.fib n))
    (hc : w ≤ (Nat.digits 10 (Nat.fib n)).countP (fun d => d < k)) :
    low k w 0 (Nat.fib n) = true :=
  low_of_count _ _ _ _ (List.pairwise_reverse.mp hd) (fun _ _ => Nat.zero_le _) hc

def fast (m : ℕ) : ℕ → Pair :=
  Nat.binaryRec (cut m (0,1)) fun b _ v =>
    let s := mul m v v
    if b then mul m s (cut m (1,0)) else s

theorem fast_eq (m n : ℕ) : fast m n = atIndex m n := by
  refine Nat.binaryRec' ?_ ?_ n
  · rfl
  · intro b i h ih
    unfold fast
    rw [Nat.binaryRec_eq b i (Or.inr h)]
    change (if b then mul m (mul m (fast m i) (fast m i)) (atIndex m 1)
      else mul m (fast m i) (fast m i)) = _
    rw [ih,shift]
    cases b <;> simp [Nat.bit, two_mul, shift]

theorem period {s m : ℕ} (h : atIndex m s = atIndex m 0) (r t : ℕ) :
    atIndex m (r+s*t) = atIndex m r := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← shift, h, shift, Nat.add_zero, ih]

def digit (x j : ℕ) := x / 10^j % 10

theorem digit_succ (x j : ℕ) : digit x (j+1) = digit (x/10) j := by
  simp only [digit, Nat.pow_succ', Nat.div_div_eq_div_mul]

theorem low_at {k w x lo : ℕ} (h : low k w lo x = true) (i : ℕ) (hi : i < w) :
    digit x i < k ∧ (if i=0 then lo else digit x (i-1)) ≤ digit x i := by
  induction w generalizing x lo i with
  | zero => omega
  | succ w ih =>
    change (decide (lo ≤ x%10 ∧ x%10 < k) && _) = true at h
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨left,right⟩ := of_decide_eq_true head
    cases i with
    | zero => simpa [digit] using And.intro right left
    | succ i =>
      have ht := ih tail i (by omega)
      cases i with
      | zero => simpa [digit_succ,digit] using ht
      | succ i =>
        simpa only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one,
          digit_succ] using ht

theorem digit_congr {x y j : ℕ} (h : x ≡ y [MOD 10^(j+1)]) :
    digit x j = digit y j := by
  unfold digit
  rw [← Nat.mod_mul_right_div_self x, ← Nat.mod_mul_right_div_self y]
  exact congrArg (· / 10^j) (by simpa [Nat.ModEq,pow_succ] using h : x % (10^j*10) = y % (10^j*10))

theorem low_congr {k w x y lo : ℕ} (h : x ≡ y [MOD 10^w]) :
    low k w lo x = low k w lo y := by
  induction w generalizing lo x y with
  | zero => rfl
  | succ w ih =>
    have h0 : x%10 = y%10 := h.of_dvd (by simp [pow_succ])
    have hq : x/10 ≡ y/10 [MOD 10^w] := by
      rw [Nat.ModEq, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
      exact congrArg (· / 10) (by simpa [Nat.ModEq,Nat.pow_succ'] using h : x % (10*10^w) = y % (10*10^w))
    simp only [low, h0, ih hq]

end FibSuffix

open FibSuffix OMA.S_oeis_a273003

namespace FibRunner

/-- A stride from three decimal places onward. -/
def periodStep (j : ℕ) := 15*10^j

def advanceDigit (Q a b t : ℕ) := (a/Q + ((9*a+8*b)%10)*t)%10

theorem lifted {Q a b c d t : ℕ} (hQ : 0 < Q)
    (hc : c ≡ Q*(8*t) [MOD Q*10]) (hd : d ≡ 1+Q*t [MOD Q*10]) :
    (a*c+a*d+b*c)/Q%10 = advanceDigit Q a b t := by
  have h := ((hc.mul_left a).add (hd.mul_left a)).add (hc.mul_left b)
  have e : a*(Q*(8*t))+a*(1+Q*t)+b*(Q*(8*t))=a+Q*((9*a+8*b)*t) := by ring
  rw [e] at h
  calc
    _ = (a+Q*((9*a+8*b)*t))/Q%10 := by
      rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (a+_)]
      exact congrArg (· / Q) h
    _ = _ := by
      rw [Nat.add_mul_div_left _ _ hQ]
      simp [advanceDigit, Nat.add_mod, Nat.mul_mod]

def key (tab base : ℕ) : ℕ := (tab >>> (40*base))%1099511627776

/-- Iterate the packed list of eligible multipliers. The zero nibble ends the list. -/
def visit (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true) (fun _ rest code =>
    if code=0 then true else f ((code%16)-1) && rest (code/16)) fuel

def decoded : ℕ → ℕ → List ℕ
  | 0,_ => []
  | f+1,c => if c=0 then [] else ((c%16)-1)::decoded f (c/16)

theorem visit_congr {f : ℕ → Bool} {l code : ℕ} (h : visit f l code = true) :
    ∀ t ∈ decoded l code, f t = true := by
  induction l generalizing code with
  | zero => simp [decoded]
  | succ l ih =>
    by_cases hc : code=0
    · simp [hc,decoded]
    · simp only [visit,hc,if_false,Bool.and_eq_true_iff] at h
      simpa [decoded,hc] using And.intro h.1 (ih h.2)

-- Each level gets the ten precomputed modular Fibonacci jumps. Fetch a jump by lookup.
structure Stage where
  power : ℕ
  stride : ℕ
  jumps : List Pair
  deriving DecidableEq

def stage (M j : ℕ) : Stage := ⟨10^(j+1),periodStep j,
  (List.range 10).map fun t => fast M (periodStep j*t)⟩

def levels (M : ℕ) : ℕ → ℕ → List Stage
  | _,0 => []
  | j,n+1 => stage M j :: levels M (j+1) n

def validAt (j : ℕ) : Bool :=
  let Q := 10^(j+1)
  (List.range 10).all fun t =>
    fast (Q*10) (periodStep j*t) == cut (Q*10) (Q*(8*t),1+Q*t)

theorem jump_residue {j t : ℕ} (v : validAt j = true) (ht : t < 10) :
    atIndex (10^(j+1)*10) (periodStep j*t) =
      cut (10^(j+1)*10) (10^(j+1)*(8*t),1+10^(j+1)*t) := by
  have h := List.all_eq_true.mp v t (List.mem_range.mpr ht)
  simpa only [beq_iff_eq,fast_eq] using h

theorem cut_cut {m M : ℕ} (dvd : m ∣ M) (p : Pair) :
    cut m (cut M p) = cut m p := by
  ext <;> simp [cut,Nat.mod_mod_of_dvd _ dvd]

theorem smaller {m M n : ℕ} (dvd : m ∣ M) :
    cut m (atIndex M n) = atIndex m n := cut_cut dvd _

theorem goodPeriod {j : ℕ} (v : validAt j = true) :
    atIndex (10^(j+1)) (periodStep j) = atIndex (10^(j+1)) 0 := by
  let Q := 10^(j+1)
  have h := congrArg (cut Q) (jump_residue v (by decide : 1<10))
  change cut Q (atIndex (Q*10) (periodStep j*1)) = cut Q (cut (Q*10) (Q*(8*1),1+Q*1)) at h
  rw [smaller (dvd_mul_right Q 10),cut_cut (dvd_mul_right Q 10)] at h
  simpa [Q,cut,atIndex,value,Nat.mul_mod_right] using h

theorem same {m M r n j t : ℕ} (hm : m ∣ M) (hp : m ∣ 10^(j+1))
    (ok : validAt j = true) (hn : n = r+periodStep j*t) :
    cut m (atIndex M r) = atIndex m n := by
  rw [smaller hm]
  have h := congrArg (cut m) (period (goodPeriod ok) r t)
  simpa only [smaller hp,← hn] using h.symm

theorem nextDigit {j t r : ℕ} (ok : validAt j = true) (ht : t<10) :
    digit (Nat.fib (r+periodStep j*t)) (j+1) =
    advanceDigit (10^(j+1)) (value r).1 (value r).2 t := by
  let N := periodStep j*t
  have h := jump_residue ok ht
  obtain ⟨hc,hd⟩ := Prod.mk.inj (show (((value N).1%_,(value N).2%_) : Pair) = _ from h)
  rw [← first,value_add]
  change ((value r).1*(value N).1 + (value r).1*(value N).2 + (value r).2*(value N).1) /
    10^(j+1)%10 = _
  exact lifted (by positivity) hc hd

def covered (k c : ℕ) (book : List ℕ) : Bool :=
  (List.range k).all fun lo => (List.range 10).all fun base => (List.range 10).all fun t =>
    let d := (base+c*t)%10
    decide (lo ≤ d ∧ d < k → t ∈ decoded 10 (key (book[lo]?.getD 0) base))

theorem covered_mem {k c lo base t : ℕ} {book : List ℕ} (ok : covered k c book = true)
    (hl : lo < k) (hb : base<10) (ht : t<10) (h : lo ≤ (base+c*t)%10 ∧ (base+c*t)%10<k) :
    t ∈ decoded 10 (key (book[lo]?.getD 0) base) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ok lo (List.mem_range.mpr hl)) base (List.mem_range.mpr hb))
      t (List.mem_range.mpr ht)) h


/-- The slope only uses the Fibonacci pair modulo ten. -/
def slope (x : Pair) := (9*x.1+8*x.2)%10

theorem slope_congr {x y : Pair} (h : cut 10 x = cut 10 y) : slope x = slope y := by
  have hp := congrArg Prod.fst h
  have hq := congrArg Prod.snd h
  change x.1 ≡ y.1 [MOD 10] at hp
  change x.2 ≡ y.2 [MOD 10] at hq
  exact (hp.mul_left 9).add (hq.mul_left 8)

theorem jump_lookup {M j t : ℕ} (ht : t < 10) :
    (((stage M j).jumps[t]?).getD (0,0)) = atIndex M (periodStep j*t) := by
  simp [stage, ht, fast_eq]

theorem low_take {k w l x lo : ℕ} (h : low k w lo x=true) (hle : l ≤ w) :
    low k l lo x=true := by
  induction l generalizing w x lo with
  | zero => rfl
  | succ l ih =>
    cases w with
    | zero => omega
    | succ w =>
      obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨hl, ih hr (by omega)⟩

def candidates (k w : ℕ) : List (ℕ × Pair) :=
  ((List.range 1500).map fun r => (r,fast (10^w) r)).filter fun z => low k 3 0 z.2.1

def booksOk (k : ℕ) (books : List (List ℕ)) : Bool :=
  (List.range 10).all fun c => covered k c (books[c]?.getD [])

end FibRunner

open FibSuffix FibRunner
namespace FibAffine

theorem drop_square {M Q u v : ℕ} (h : M ∣ Q^2) (c : ℕ) (e : u=v+Q^2*c) :
    u%M=v%M := by
  rw [e, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h c)]
  simp

/-- Once Q² contains the working modulus, all powers of a Fibonacci jump
are linear in the number of jumps. -/
theorem linear_jump {M Q p A V : ℕ} (hq : M ∣ Q^2)
    (seed : atIndex M p = cut M (Q*A,1+Q*V)) (t : ℕ) :
    atIndex M (p*t)=cut M (Q*(t*A),1+Q*(t*V)) := by
  induction t with
  | zero => simp [atIndex,value,cut]
  | succ t ih =>
    rw [Nat.mul_succ,← shift,ih,seed,mul_cut]
    apply Prod.ext
    · apply drop_square hq (t*A*A+2*t*A*V)
      simp only [prod]
      ring
    · apply drop_square hq (t*A*A+t*V*V)
      simp only [prod]
      ring

theorem high_value {M Q H p r z A V : ℕ} (hm : M = Q*H) (pos : 0<Q)
    (hq : M ∣ Q^2) (seed : atIndex M p = cut M (Q*A,1+Q*V)) :
    let x := atIndex M r
    Nat.fib (r+p*z)/Q%H=(x.1/Q+((x.1+x.2)*A+x.1*V)*z)%H := by
  intro x
  have he := congrArg Prod.fst (shift M r (p*z)).symm
  rw [linear_jump hq seed] at he
  change Nat.fib (r+p*z)/Q%H=_
  have hp : Nat.fib (r+p*z)%M=(x.1+Q*(((x.1+x.2)*A+x.1*V)*z))%M := by
    change (value (r+p*z)).1 % M = _ at he
    rw [first] at he
    rw [he]
    change (x.1*((Q*(z*A))%M)+x.1*((1+Q*(z*V))%M)+x.2*((Q*(z*A))%M))%M=_
    calc
      _ = (x.1*(Q*(z*A))+x.1*(1+Q*(z*V))+x.2*(Q*(z*A)))%M := by
        simp [Nat.add_mod,Nat.mul_mod]
      _ = _ := by congr 1; ring
  rw [← Nat.mod_mul_right_div_self,← hm,hp,hm,Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ pos]

def ones (l : ℕ) := (10^l-1)/9

theorem ones_succ (l : ℕ) : ones (l+1)=1+10*ones l := by
  have h : ∀ i : ℕ, 10^i = 1+9*ones i := by
    intro i
    induction i with
    | zero => decide
    | succ i ih =>
      unfold ones
      rw [pow_succ]
      have pos := pow_pos (by decide : 0<10) i
      have eqv : 10^i*10=10+90*ones i := by omega
      rw [eqv];omega
  have h0 := h l
  have h1 := h (l+1)
  rw [pow_succ] at h1
  omega

theorem uniform {k lo : ℕ} (hk : k=lo+1) (l x : ℕ) (h : low k l lo x=true) :
    x%10^l=lo*ones l := by
  induction l generalizing x with
  | zero => simp [ones,Nat.mod_one]
  | succ l ih =>
    obtain ⟨hc,tail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨lb,ub⟩ := of_decide_eq_true hc
    have eq : x%10=lo := by omega
    change low k l (x%10) (x/10)=true at tail
    rw [eq] at tail
    have hi := ih _ tail
    have eq2 : x%10^(l+1)/10=x/10%10^l := by
      rw [Nat.pow_succ',Nat.mod_mul_right_div_self]
    have eq3 : x%10^(l+1)%10=lo := by rw [Nat.pow_succ',Nat.mod_mul_right_mod,eq]
    have joinDigits := Nat.mod_add_div (x%10^(l+1)) 10
    rw [eq2,eq3,hi] at joinDigits
    rw [← joinDigits,ones_succ]; ring

/-- Visit the weakly increasing digit strings, closing constant suffixes in one step. -/
def words (k : ℕ) (test : ℕ → Bool) (len : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ v => test v) (fun l rest lo power v =>
    if k=lo+1 then test (v+power*(lo*ones (l+1))) else
      (List.range (k-lo)).all fun t =>
        rest (lo+t) (power*10) (v+power*(lo+t))) len

theorem words_complete {k val x lo len power : ℕ} {test : ℕ → Bool}
    (h : low k len lo x=true) (hw : words k test len lo power val=true) :
    test (val+power*(x%10^len)) = true := by
  induction len generalizing lo x power val with
  | zero =>
    simp only [pow_zero,Nat.mod_one,Nat.mul_zero,Nat.add_zero]
    exact hw
  | succ l ih =>
    by_cases hk : k=lo+1
    · rw [uniform hk _ _ h]
      simpa [words,hk] using hw
    · obtain ⟨hc,tail⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨lb,ub⟩ := of_decide_eq_true hc
      let d := x%10
      have eq : lo+(d-lo)=d := by omega
      change (if k=lo+1 then _ else _) = true at hw
      rw [if_neg hk] at hw
      have child := List.all_eq_true.mp hw (d-lo) (List.mem_range.mpr (by omega))
      change words k test l (lo+(d-lo)) (power*10) (val+power*(lo+(d-lo)))=true at child
      rw [eq] at child
      have done := ih tail child
      have ev : x%10^(l+1) = d+10*((x/10)%10^l) := by
        have e := Nat.mod_add_div (x%10^(l+1)) 10
        rw [Nat.pow_succ',Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at e
        simpa [d,Nat.pow_succ'] using e.symm
      rw [ev,show val+power*(d+10*(x/10%10^l))=val+power*d+power*10*(x/10%10^l) by ring]
      exact done

theorem low_tail (k j l lo x : ℕ) (h : low k (j+1+l) lo x=true) :
    low k l (digit x j) (x/10^(j+1))=true := by
  induction j generalizing lo x with
  | zero =>
    rw [show 0+1+l=l+1 by omega] at h
    simpa [digit] using (Bool.and_eq_true_iff.mp h).2
  | succ j ih =>
    have e : j+1+1+l=(j+1+l)+1 := by omega
    rw [e] at h
    have ht := ih _ _ (Bool.and_eq_true_iff.mp h).2
    simpa only [digit_succ,Nat.pow_succ',Nat.div_div_eq_div_mul] using ht


def inverseGuess (m d : ℕ) : ℕ :=
  Nat.rec ((d%10)^3%10) (fun _ e => e*(m+2 - ((d*e)%m))%m) 8

def factorGuess (d : ℕ) :=
  if d%2=1 then 1 else if d%4=2 then 2 else if d%8=4 then 4 else 8

def rejects (B r p H base D g E W : ℕ) : Bool :=
  let y := (E*(W+H-base))%H
  let t := y/g
  decide (y%g≠0 ∨ B ≤ r+p*t ∨ r+p*t<500 ∨ (base+D*t)%H≠W)

theorem rejects_false {B r p H base D g E W z : ℕ}
    (gpos : 0<g) (hbase : base<H) (bounded : g*B ≤ H*p)
    (unit : D*E ≡ g [MOD H]) (small : r+p*z<B) (large : 500≤r+p*z)
    (target : (base+D*z)%H=W) : rejects B r p H base D g E W=false := by
  have gz : g*z<H := by
    have h₁ : p*z<B := by omega
    have h₂ := (Nat.mul_lt_mul_of_pos_left h₁ gpos).trans_le bounded
    by_contra! bad
    have h₃ := Nat.mul_le_mul_right p bad
    rw [show g*(p*z)=g*z*p by ring] at h₂
    omega
  have hh : W ≡ base+D*z [MOD H] := by
    rw [← target]; exact Nat.mod_modEq _ _
  have delta : W+H-base ≡ D*z [MOD H] := by
    apply Nat.ModEq.add_left_cancel' base
    rw [Nat.add_sub_of_le (by omega : base ≤ W+H)]
    exact (show W+H ≡ W [MOD H] by simp [Nat.ModEq]).trans hh
  have eq : (E*(W+H-base))%H=g*z := by
    calc
      _ = (E*(D*z))%H := delta.mul_left E
      _ = ((D*E)*z)%H := by congr 1; ring
      _ = (g*z)%H := unit.mul_right z
      _ = g*z := Nat.mod_eq_of_lt gz
  simp [rejects,eq,Nat.mul_div_cancel_left _ gpos,target,small,Nat.not_lt.mpr large]

def terminal (k l B p Q H A V r a b lo : ℕ) : Bool :=
  let D := ((a+b)*A+a*V)%H
  let g := factorGuess D
  let E := inverseGuess H (D/g)
  if g=0 ∨ H*p<g*B ∨ (D*E)%H ≠ g%H then false else
    words k (rejects B r p H (a/Q) D g E) l lo 1 0

theorem terminal_sound {k l j w r z p B A V n : ℕ}
    (width : w=j+1+l) (enough : l≤j+1) (hn : 500≤n) (hb : n<B)
    (eq : n=r+p*z) (lowN : low k w 0 (Nat.fib n)=true)
    (jump : atIndex (10^w) p=cut (10^w) (10^(j+1)*A,1+10^(j+1)*V)) :
    let x := atIndex (10^w) r
    terminal k l B p (10^(j+1)) (10^l) A V r x.1 x.2 (digit (Nat.fib n) j) = false := by
  intro x
  let M:=10^w
  let Q:=10^(j+1)
  let H:=10^l
  let D:=((x.1+x.2)*A+x.1*V)%H
  let g:=factorGuess D
  let E:=inverseGuess H (D/g)
  have hm : M=Q*H := by simp [M,Q,H,width,pow_add]
  have pos : 0<Q := by dsimp [Q];positivity
  have posM : 0<M := by dsimp [M];positivity
  have sq : M∣Q^2 := by
    rw [hm,pow_two]
    exact Nat.mul_dvd_mul_left Q (Nat.pow_dvd_pow 10 enough)
  have base : x.1/Q<H := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    change (value r).1 % M < H*Q
    rw [Nat.mul_comm,← hm]
    exact Nat.mod_lt _ posM
  let W := Nat.fib n/Q%H
  have hW : (x.1/Q+D*z)%H=W := by
    have actual := high_value (r := r) (z := z) hm pos sq jump
    change Nat.fib (r+p*z)/Q%H= (x.1/Q+((x.1+x.2)*A+x.1*V)*z)%H at actual
    change (x.1/Q+(((x.1+x.2)*A+x.1*V)%H)*z)%H=Nat.fib n/Q%H
    rw [eq,actual]
    simp [Nat.add_mod,Nat.mul_mod]
  change (if g=0 ∨ H*p<g*B ∨ (D*E)%H ≠ g%H then false else _) = false
  split
  · rfl
  · rename_i ok
    push Not at ok
    apply Bool.eq_false_iff.mpr
    intro pass
    have tail := low_tail k j l 0 (Nat.fib n) (width ▸ lowN)
    have legal := words_complete tail pass
    change rejects B r p H (x.1/Q) D g E (0+1*((Nat.fib n/Q)%H))=true at legal
    simp only [Nat.one_mul,Nat.zero_add] at legal
    have bad := rejects_false (Nat.pos_of_ne_zero ok.1) base ok.2.1 ok.2.2
      (eq ▸ hb) (eq ▸ hn) hW
    exact Bool.noConfusion (bad.symm.trans legal)



/-- The jump for Fibonacci's period has the same first decimal correction at
all depths from three digits on. The inductive step raises a unit to the tenth power. -/
theorem phase_seed (j : ℕ) (hj : 2≤j) :
    let Q:=10^(j+1)
    atIndex (Q*10) (periodStep j) = cut (Q*10) (Q*8,1+Q) := by
  induction j, hj using Nat.le_induction with
  | base =>
    dsimp only
    rw [← fast_eq];decide +kernel
  | succ j hj ih =>
    let Q:=10^(j+1)
    let p:=periodStep j
    have pos : 1<Q := by
      dsimp [Q];rw [pow_succ];have hp : 0<10^j := pow_pos (by decide) _;omega
    have f1 := congrArg Prod.fst ih
    have f2 := congrArg Prod.snd ih
    change (value p).1%(Q*10)=(Q*8)%(Q*10) at f1
    change (value p).2%(Q*10)=(1+Q)%(Q*10) at f2
    rw [Nat.mod_eq_of_lt (show Q*8<Q*10 by omega)] at f1
    rw [Nat.mod_eq_of_lt (show 1+Q<Q*10 by omega)] at f2
    let u:=(value p).1/(Q*10)
    let v:=(value p).2/(Q*10)
    have ex : value p=(Q*(8+10*u),1+Q*(1+10*v)) := by
      apply Prod.ext
      · have hh:=Nat.mod_add_div (value p).1 (Q*10)
        rw [f1] at hh
        change _=Q*(8+10*u)
        calc
          _ = Q*8+Q*10*u := hh.symm
          _ = _ := by ring
      · have hh:=Nat.mod_add_div (value p).2 (Q*10)
        rw [f2] at hh
        change _=1+Q*(1+10*v)
        calc
          _ = 1+Q+Q*10*v := hh.symm
          _ = _ := by ring
    let m:=Q*100
    have hd : m ∣ Q^2 := by
      rw [pow_two]
      exact Nat.mul_dvd_mul_left Q (Nat.pow_dvd_pow 10 (by omega : 2≤j+1))
    have st : atIndex m p=cut m (Q*(8+10*u),1+Q*(1+10*v)) := congrArg (cut m) ex
    have h:=linear_jump hd st 10
    have eM : 10^(j+1+1)*10=m := by dsimp [m,Q];rw [pow_succ];ring
    have ep : periodStep (j+1)=p*10 := by simp [p,periodStep,pow_succ];ring
    dsimp only
    rw [eM,ep,h]
    change cut m (Q*(10*(8+10*u)),1+Q*(10*(1+10*v))) =
      cut m (10^(j+1+1)*8,1+10^(j+1+1))
    rw [show 10^(j+1+1)=Q*10 from pow_succ _ _]
    apply Prod.ext
    · change (Q*(10*(8+10*u)))%m=_
      rw [show Q*(10*(8+10*u))=Q*10*8+m*u by dsimp [m];ring]
      simp [cut]
    · change (1+Q*(10*(1+10*v)))%m=_
      rw [show 1+Q*(10*(1+10*v))=(1+Q*10)+m*v by dsimp [m];ring]
      simp [cut]

theorem phase_valid (j : ℕ) (hj : 2≤j) : validAt j=true := by
  apply List.all_eq_true.mpr
  intro t _
  rw [beq_iff_eq,fast_eq]
  apply linear_jump (Q:=10^(j+1)) (p:=periodStep j) (A:=8) (V:=1) ?_ ?_ t |>.trans ?_
  · rw [pow_two]
    exact Nat.mul_dvd_mul_left _ (by simp [pow_succ])
  · simpa only [Nat.mul_one] using phase_seed j hj
  · congr 1
    apply Prod.ext <;> dsimp <;> ring

end FibAffine

open FibSuffix FibRunner FibAffine OMA.S_oeis_a273003
namespace FibHost
def walkL (k w B M : ℕ) (book : List ℕ) (c : ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Bool) (ss : List Stage) :
    ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec leaf (fun s _ rest r a b lo =>
    if B ≤ s.stride then decide (r < 500) || !(low k w 0 a) else
    let base := (a/s.power)%10
    let code := key (book[lo]?.getD 0) base
    visit (fun t =>
      let r' := r+s.stride*t
      if B ≤ r' then true else
      let d := (base+c*t)%10
      if t=0 then rest r a b d else
        let y := (s.jumps[t]?).getD (0,0)
        let u := a*y.1
        rest r' ((u+a*y.2+b*y.1)%M) ((u+b*y.2)%M) d
    ) 10 code) ss


theorem walkL_sound {k w B n : ℕ} (hn : 500 ≤ n) (hb : n < B)
    (good : low k w 0 (Nat.fib n) = true) (book : List ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Bool)
    (safe : covered k (slope (value n)) book = true) :
    ∀ fuel j r z : ℕ, j+fuel+1 ≤ w →
      (∀ h, j ≤ h → h ≤ j+fuel → validAt h = true) →
      n=r+periodStep j*z →
      (∀ r' z', n=r'+periodStep (j+fuel)*z' →
        leaf r' (atIndex (10^w) r').1 (atIndex (10^w) r').2 (digit (Nat.fib n) (j+fuel))=false) →
      walkL k w B (10^w) book (slope (value n)) leaf (levels (10^w) j fuel) r
        (atIndex (10^w) r).1 (atIndex (10^w) r).2 (digit (Nat.fib n) j) = false := by
  intro fuel
  induction fuel with
  | zero =>
    intro j r z _ _ eq final
    exact final r z eq
  | succ fuel ih =>
    intro j r z width ok eq final
    let M := 10^w
    let x := atIndex M r
    let Q := 10^(j+1)
    let p := periodStep j
    let t := z%10
    let lo := digit (Nat.fib n) j
    let c := slope (value n)
    have ht : t<10 := Nat.mod_lt _ (by decide)
    have cur := ok j (by omega) (by omega)
    have nxt := ok (j+1) (by omega) (by omega)
    have tenQ : 10 ∣ Q := by simp [Q,pow_succ]
    have qM : Q*10 ∣ M := by
      change 10^(j+1)*10 ∣ 10^w
      rw [← pow_succ]
      exact Nat.pow_dvd_pow _ (by omega)
    have qn : n=r+p*t+periodStep (j+1)*(z/10) := by
      calc
        n = r+p*(t+10*(z/10)) := by dsimp [p,t]; rw [Nat.mod_add_div,eq]
        _ = _ := by simp only [p,periodStep,pow_succ]; ring
    have exactDigit : digit (Nat.fib n) (j+1) = (x.1/Q%10+c*t)%10 := by
      have child :=
        congrArg Prod.fst (period (goodPeriod nxt) (r+p*t) (z/10))
      rw [← qn] at child
      have hc : Nat.fib n ≡ Nat.fib (r+p*t) [MOD 10^(j+1+1)] := by
        simpa only [atIndex,cut,first,Nat.ModEq] using child
      rw [digit_congr hc,nextDigit cur ht]
      have sr := same (m := 10) (dvd_trans tenQ (dvd_trans (dvd_mul_right Q 10) qM))
        tenQ cur eq
      have srx : slope x = c := slope_congr sr
      have sxr : slope x = slope (value r) :=
        slope_congr (smaller (dvd_trans tenQ (dvd_trans (dvd_mul_right Q 10) qM)))
      have dbase : x.1/Q%10 = (value r).1/Q%10 := by
        apply digit_congr (j:=j+1)
        change ((value r).1 % M) % 10^(j+1+1) = (value r).1 % 10^(j+1+1)
        exact Nat.mod_mod_of_dvd _ (by rw [pow_succ]; exact qM)
      change ((value r).1/Q+slope (value r)*t)%10=_
      rw [dbase,← srx, sxr]
      simp [Nat.add_mod]
    have loK : lo < k := (low_at good j (by omega)).1
    obtain ⟨newK,ordered⟩ := low_at good (j+1) (by omega)
    simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one] at ordered
    have included := covered_mem safe loK (Nat.mod_lt (x.1/Q) (by decide : 0 < 10)) ht
      (show lo ≤ (x.1/Q%10+c*t)%10 ∧ (x.1/Q%10+c*t)%10<k by
        rw [← exactDigit]; exact ⟨ordered,newK⟩)
    simp only [levels,walkL,stage]
    change (if B ≤ p then _ else _) = false
    split
    · rename_i stop
      have hz : z = 0 := by
        by_contra h
        have := Nat.mul_le_mul_left p (by omega : 1 ≤ z)
        change n = r+p*z at eq
        omega
      subst z
      simp only [Nat.mul_zero,Nat.add_zero] at eq
      subst r
      have hh : low k w 0 (atIndex (10^w) n).1 = true := by
        rw [low_congr (x := (atIndex (10^w) n).1) (y := Nat.fib n) ?_,good]
        change ((value n).1 % 10^w) % 10^w = _
        simp [first]
      simp [Nat.not_lt.mpr hn, hh]
    · apply Bool.eq_false_iff.mpr
      intro yes
      have hit := visit_congr yes t included
      have small : ¬ B ≤ r+p*t := by omega
      change (if B ≤ r+p*t then true else _) = true at hit
      rw [if_neg small] at hit
      have no := ih (j+1) (r+p*t) (z/10) (by omega) (fun h l u => ok h (by omega) (by omega)) qn (by
          simpa only [show j+1+fuel=j+(fuel+1) by omega] using final)
      by_cases hz : t=0
      · simp only [hz,Nat.mul_zero,Nat.add_zero,if_true] at hit no exactDigit
        change walkL k w B M book c leaf _ r x.1 x.2 (x.1/Q%10%10) = true at hit
        rw [← exactDigit] at hit
        exact Bool.noConfusion (no.symm.trans hit)
      · have step := shift M r (p*t)
        have ll : (((List.range 10).map fun i => fast M (p*i))[t]?).getD (0,0) =
            atIndex M (p*t) := jump_lookup ht
        simp only [hz, if_false] at hit
        change walkL k w B M book c leaf _ (r+p*t)
          (mul M x ((((List.range 10).map fun i => fast M (p*i))[t]?).getD (0,0))).1
          (mul M x ((((List.range 10).map fun i => fast M (p*i))[t]?).getD (0,0))).2
          ((x.1/Q%10+c*t)%10) = true at hit
        rw [ll, show mul M x (atIndex M (p*t))=atIndex M (r+p*t) from step, ← exactDigit] at hit
        exact Bool.noConfusion (no.symm.trans hit)



def casesPassL (k w B : ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Bool) (st : List Stage) (books : List (List ℕ))
    (roots : List (ℕ × Pair)) : Bool := roots.all fun (r,x) =>
  let c := slope x
  walkL k w B (10^w) (books[c]?.getD []) c leaf st r x.1 x.2 (x.1/100%10)


theorem finish_linear {k w cap B l A V : ℕ} (split : w=2+cap+1+l) (enough : l≤2+cap+1)
    (jump : atIndex (10^w) (periodStep (2+cap)) =
      cut (10^w) (10^(2+cap+1)*A,1+10^(2+cap+1)*V))
    (books : List (List ℕ)) (bookOk : booksOk k books = true)
    (tests : casesPassL k w B (terminal k l B (periodStep (2+cap))
        (10^(2+cap+1)) (10^l) A V) (levels (10^w) 2 cap) books (candidates k w) = true)
    {n : ℕ} (hn : 500 ≤ n) (hb : n < B) (hd : IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => d < k) < w := by
  have width : 2+cap+1 ≤ w := by omega
  have cert : ∀ j, 2≤j → j≤2+cap → validAt j=true := fun j h _ => phase_valid j h
  by_contra! hc
  have good := prefix_of_counterexample hd hc
  let r := n%1500
  let x := atIndex (10^w) r
  have eq : n = r+periodStep 2*(n/1500) := (Nat.mod_add_div n 1500).symm
  have small := same (Nat.pow_dvd_pow 10 (by omega : 3≤w)) (dvd_refl _) (cert 2 (by omega) (by omega)) eq
  have digits : x.1 ≡ Nat.fib n [MOD 10^3] := by
    simpa only [atIndex,cut,first,Nat.ModEq,x] using congrArg Prod.fst small
  have high : low k 3 0 x.1 = true := (low_congr digits).trans (low_take good (by omega))
  have mem : (r,x) ∈ candidates k w := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨r,List.mem_range.mpr (Nat.mod_lt n (by decide)),?_⟩,high⟩
    simp [x,fast_eq]
  have yes := List.all_eq_true.mp tests (r,x) mem
  have sl : slope x = slope (value n) :=
    slope_congr (same (dvd_trans (by decide : 10 ∣ 1000) (Nat.pow_dvd_pow 10 (by omega : 3≤w)))
      (by decide : 10 ∣ 10^(2+1)) (cert 2 (by omega) (by omega)) eq)
  have dg : x.1/100%10 = digit (Nat.fib n) 2 := digit_congr (j:=2) digits
  have sb := List.all_eq_true.mp bookOk (slope (value n))
    (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 10)))
  have no := walkL_sound hn hb good _ _ sb cap 2 r (n/1500) width cert eq (fun _ _ e =>
    terminal_sound split enough hn hb e good jump)
  change walkL k w B _ _ (slope x) _ _ r x.1 x.2 (x.1/100%10) = true at yes
  rw [sl,dg] at yes
  exact Bool.noConfusion (no.symm.trans yes)


theorem passesCons {k w B : ℕ} {leaf : ℕ → ℕ → ℕ → ℕ → Bool} {st : List Stage}
    {books : List (List ℕ)} {root : ℕ × Pair} {rs : List (ℕ × Pair)}
    (one : casesPassL k w B leaf st books [root] = true)
    (rest : casesPassL k w B leaf st books rs = true) :
    casesPassL k w B leaf st books (root::rs)=true := by
  simp only [casesPassL, List.all_cons, List.all_nil, Bool.and_true] at one rest ⊢
  exact Bool.and_eq_true_iff.mpr ⟨one,rest⟩

end FibHost

open FibSuffix FibRunner
namespace FibChain

def powers (M : ℕ) (x : Pair) (i : ℕ) : Pair :=
  Nat.rec (cut M (0,1)) (fun _ y => mul M y x) i

theorem powers_ok (M p t : ℕ) :
    powers M (atIndex M p) t = atIndex M (p*t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change mul M (powers M (atIndex M p) t) (atIndex M p) = _
    rw [ih,shift,Nat.mul_succ]

def chain (M : ℕ) (st : List Stage) : ℕ → Pair → Bool :=
  List.rec (fun _ _ => true) (fun s _ rest j x =>
    decide (s.power=10^(j+1) ∧ s.stride=periodStep j ∧
      s.jumps=(List.range 10).map (powers M x)) &&
    rest (j+1) (powers M x 10)) st

theorem chain_ok {M : ℕ} (ss : List Stage) (j : ℕ)
    (ok : chain M ss j (atIndex M (periodStep j)) = true) :
    levels M j ss.length = ss := by
  induction ss generalizing j with
  | nil => rfl
  | cons s ss ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    obtain ⟨ha,hb,hc⟩ := of_decide_eq_true parts.1
    have eqp : periodStep (j+1) = periodStep j*10 := by simp [periodStep,pow_succ]; ring
    have next := parts.2
    change chain M ss (j+1) (powers M (atIndex M (periodStep j)) 10) = true at next
    rw [powers_ok,← eqp] at next
    simp only [List.length_cons,levels,ih (j+1) next,List.cons.injEq,and_true]
    cases s with
    | mk power stride jumps =>
      dsimp at ha hb hc
      subst power; subst stride; subst jumps
      simp [stage, fast_eq, powers_ok]

end FibChain

open FibSuffix FibRunner FibAffine FibHost
namespace FibSlices

inductive Search where
  | tip (accept : Bool)
  | fork (keys : List ℕ) (child : ℕ → Search)

/-- Evaluate every branch. -/
noncomputable def full : Search → Bool :=
  Search.rec (fun b => b) (fun keys _ rec => keys.all rec)

theorem full_tip (b : Bool) : full (.tip b)=b := rfl
theorem full_fork (keys : List ℕ) (child : ℕ → Search) :
    full (.fork keys child)=(keys.all fun i => full (child i)) := rfl

/-- Check only failures with addresses in [L,U). A digit is attached to
each branch. Fully contained cells are checked directly. -/
noncomputable def part (L U : ℕ) : ℕ → Search → ℕ → Bool
  | 0,t,s => if L ≤ s ∧ s < U then full t else true
  | d+1,t,s =>
    if s+10^(d+1) ≤ L ∨ U ≤ s then true else
    if L ≤ s ∧ s+10^(d+1) ≤ U then full t else
    match t with
    | .tip b => if L ≤ s ∧ s < U then b else true
    | .fork keys child => keys.all fun i => part L U d (child i) (s+10^d*(i%10))

theorem bad_address (d : ℕ) (t : Search) (s : ℕ) (ht : full t=false) :
    ∃ x, s ≤ x ∧ x < s+10^d ∧ ∀ L U, L ≤ x → x < U → part L U d t s=false := by
  induction d generalizing t s with
  | zero =>
    exact ⟨s,by omega,by simp,fun L U l u => by simp [part,l,u,ht]⟩
  | succ d ih =>
    have pos : 0 < 10^d := pow_pos (by decide) _
    have up : 0 < 10^(d+1) := pow_pos (by decide) _
    cases t with
    | tip b =>
      refine ⟨s,by omega,by omega,?_⟩
      intro L U l u
      change b=false at ht
      simp only [part,show ¬(s+10^(d+1) ≤ L ∨ U ≤ s) by omega,if_false,l,u,and_self,if_true,full,ht,ite_self]
    | fork keys child =>
      change (keys.all fun i => full (child i))=false at ht
      obtain ⟨i,mem,neg⟩ := List.all_eq_false.mp ht
      have fail : full (child i)=false := Bool.eq_false_iff.mpr neg
      obtain ⟨x,l,u,no⟩ := ih (child i) (s+10^d*(i%10)) fail
      have digit : i%10 < 10 := Nat.mod_lt _ (by decide)
      have upper := Nat.mul_le_mul_left (10^d) (show i%10+1 ≤ 10 by omega)
      rw [Nat.mul_add,Nat.mul_one] at upper
      have ub : x < s+10^(d+1) := by rw [pow_succ]; omega
      refine ⟨x,by omega,ub,?_⟩
      intro L U left right
      simp only [part,show ¬(s+10^(d+1) ≤ L ∨ U ≤ s) by omega,if_false]
      split
      · exact ht
      · apply Bool.eq_false_iff.mpr
        intro yes
        exact Bool.noConfusion ((no L U left right).symm.trans (List.all_eq_true.mp yes i mem))

def holds (d : ℕ) (t : Search) (L U : ℕ) := ∀ x, L ≤ x → x < U →
  ∃ l u, l ≤ x ∧ x < u ∧ part l u d t 0=true

theorem single {d t l u} (h : part l u d t 0=true) : holds d t l u :=
  fun _ hl hu => ⟨l,u,hl,hu,h⟩

theorem union {d t a b c} (f : holds d t a b) (g : holds d t b c) : holds d t a c := by
  intro x l u
  by_cases h : x < b
  · exact f x l h
  · exact g x (by omega) u

theorem checked {d t} (h : holds d t 0 (10^d)) : full t=true := by
  cases bad : full t with
  | true => rfl
  | false =>
    obtain ⟨x,l,u,no⟩ := bad_address d t 0 bad
    obtain ⟨L,U,ll,uu,yes⟩ := h x l (by omega)
    exact Bool.noConfusion ((no L U ll uu).symm.trans yes)

theorem visit_list (f : ℕ → Bool) (l c : ℕ) : (decoded l c).all f=visit f l c := by
  induction l generalizing c with
  | zero => rfl
  | succ l ih =>
    by_cases hc : c=0 <;> simp [decoded,visit,hc,ih]

def wordTree (k : ℕ) (test : ℕ → Bool) (len : ℕ) : ℕ → ℕ → ℕ → Search :=
  Nat.rec (fun _ _ v => .tip (test v)) (fun l rest lo p v =>
    if k=lo+1 then .tip (test (v+p*(lo*ones (l+1)))) else
      .fork (List.range (k-lo)) fun t => rest (lo+t) (p*10) (v+p*(lo+t))) len

theorem word_full (k : ℕ) (test : ℕ → Bool) (l lo p v : ℕ) :
    full (wordTree k test l lo p v)=words k test l lo p v := by
  induction l generalizing lo p v with
  | zero => rfl
  | succ l ih =>
    by_cases h : k=lo+1
    · simp only [words,wordTree,h,if_true,full_tip]
    · simp only [words,wordTree,h,if_false,full_fork]
      apply List.all_congr rfl
      intro i
      apply ih

def termTree (k l B p Q H A V r a b lo : ℕ) : Search :=
  let D:=((a+b)*A+a*V)%H
  let g:=factorGuess D
  let E:=inverseGuess H (D/g)
  if g=0 ∨ H*p < g*B ∨ (D*E)%H ≠ g%H then .tip false else
    wordTree k (rejects B r p H (a/Q) D g E) l lo 1 0

theorem term_full (k l B p Q H A V r a b lo : ℕ) :
    full (termTree k l B p Q H A V r a b lo) = terminal k l B p Q H A V r a b lo := by
  dsimp only [termTree,terminal]
  split
  · rfl
  · apply word_full

def walkTree (k w B M : ℕ) (book : List ℕ) (c : ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Search)
    (ss : List Stage) : ℕ → ℕ → ℕ → ℕ → Search :=
  List.rec leaf (fun s _ rest r a b lo =>
    if B ≤ s.stride then .tip (decide (r < 500) || !(low k w 0 a)) else
    let base:=(a/s.power)%10
    let code:=key (book[lo]?.getD 0) base
    .fork (decoded 10 code) fun t =>
      let r':=r+s.stride*t
      if B ≤ r' then .tip true else
      let d:=(base+c*t)%10
      if t=0 then rest r a b d else
        let y:=(s.jumps[t]?).getD (0,0)
        let u:=a*y.1
        rest r' ((u+a*y.2+b*y.1)%M) ((u+b*y.2)%M) d) ss

theorem walk_full (k w B M : ℕ) (book : List ℕ) (c : ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Search)
    (ss : List Stage) (r a b lo : ℕ) :
    full (walkTree k w B M book c leaf ss r a b lo) =
      walkL k w B M book c (fun r a b lo => full (leaf r a b lo)) ss r a b lo := by
  induction ss generalizing r a b lo with
  | nil => rfl
  | cons s ss ih =>
    simp only [walkTree,walkL]
    split
    · rfl
    · rw [full_fork,← visit_list]
      apply List.all_congr rfl
      intro t
      split <;> try rfl
      split <;> apply ih

def taskTree (k w B : ℕ) (leaf : ℕ → ℕ → ℕ → ℕ → Search) (ss : List Stage)
    (books : List (List ℕ)) (root : ℕ × Pair) : Search :=
  let (r,x):=root
  let c:=slope x
  walkTree k w B (10^w) (books[c]?.getD []) c leaf ss r x.1 x.2 (x.1/100%10)

theorem task_ok {k w B l p Q H A V : ℕ} {st : List Stage} {books : List (List ℕ)} {root : ℕ×Pair}
    (h : full (taskTree k w B (termTree k l B p Q H A V) st books root)=true) :
    casesPassL k w B (terminal k l B p Q H A V) st books [root]=true := by
  rcases root with ⟨r,x⟩
  simpa only [taskTree,walk_full,term_full,casesPassL,List.all_cons,List.all_nil,Bool.and_true] using h


/-- The endpoint and proof for the portion of a rooted search already checked. -/
structure Prefix (d : ℕ) (t : Search) where
  stop : ℕ
  valid : holds d t 0 stop

def emptyPrefix {d : ℕ} {t : Search} : Prefix d t :=
  ⟨0, fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩

def addInterval {d : ℕ} {t : Search} (prev : Prefix d t) (stop : ℕ)
    (ok : part prev.stop stop d t 0=true) : Prefix d t :=
  ⟨stop, union prev.valid (single ok)⟩


end FibSlices


open FibSuffix FibRunner FibAffine FibHost FibChain FibSlices
namespace LowTwo
private def books : List (List ℕ) := [[800577542767754105668385,800577542767025984634880],[117427129138834772525880893999174264962790998214700983891086408004641144922583039675553743470699902799458598945,7045627748330043631812135144042052308198162841174459091615442366110013991270409579382631266156508922331004930],[267733854436460490501496026273002335397296395452329141463119118786086568592655775596971557991289471905550041185,267733854436216987979401042523609302691336101025296085972158271470747955302331757911971766684533118966463201280],[312356163509094970246246717629396481642343096236559097112539817905801276144875549888639261929070538475748458625,11742712913873438113519262288131505222453472512603092965883904535163000977620082799490598257308747469969948680],[347584302250843443808959644481270057198648761155050877364942095259026044141504987987874168336741538796654297185,347584302250527317727643349789075593784715102057353863523137154416611011580232631616482304840407273809672929280],[1218647425990703377020754538550162745435640938273858303056117932424645743047985,1218647425989595023643487785187413187921690468192020663985216126722353324359680],[307659078343651967155227917940564115966549092633834088553993213905890883053379577544451498718351786054766297185,307659078343372152853522278719770367831511115618387719880320238159259609768287348555647256038666548913928929280],[272430939602121364270178857866352496769265910162095658226246610916751446162137687754991310818433861748848066625,16439798079438192465585579106355986096479768510574755030629442095586114170546995287921258390222141247167922180],[387509526158034920462691536148831837767901458336555824455816190378830358602228789935354109063803852945870553185,387509526157682482601764585985236658924890116650445497431299121105122666046188222260157794194540703757138657280],[396903696489102485542782461450222451607740650458294742045282168006530206531466135419712640346738989461388918945,21136883244981586947292706250445439010735078182003388904897904264639101156896668508029225381374379794806865930]]
private def root0 : ℕ × Pair := (0,0,1)
private def root1 : ℕ × Pair := (322,8801063578447437644962364569698707634360652047981718378070013667111,5439356428629292972296177350244602806380313370817060034433662955746)
private def root2 : ℕ × Pair := (750,2461757021582324272166248155313036893697139996697461509576233211000055607912198979704988704446425834042795269603588522245550271050495783935904220352228801000,1521449511381584848252156602011488467821488310379786566556191516688856451447942006061924752830885523311222803138267352580566710331756138759882109079779505749)
private def starts : List (ℕ × Pair) := [root0,root1,root2]
private def L90 : List Stage := []
private def L89 : List Stage := ⟨10^90,15*10^89,(List.range 10).map (powers (10^182) (10^90*0x2ed604e7b62f61a79cf47852603425795893ea75cdbcf769c68fbcd3db0177f9155025f52ec52,1+10^90*0x1ae673a0d122185bb7350e20e4ca4d614390ece9c8adba7ab2ae8636127f44037557ed05689d7))⟩ :: L90
private def L88 : List Stage := ⟨10^89,15*10^88,(List.range 10).map (powers (10^182) (10^89*0xf33322e0f8a07f41d89a490f9283a90d647ff2d3042b0f8d9f6400d3db0177f9155025f52ec52,1+10^89*0x4ae2f797cf4a37c09b39419e7d15bbc63e28d88ea48a3b94191bff26127f44037557ed05689d7))⟩ :: L89
private def L87 : List Stage := ⟨10^88,15*10^87,(List.range 10).map (powers (10^182) (10^88*0xe5f90af6b035c054cec700dfe82f327ac352285323cb1b600f1e6a6d3db0177f9155025f52ec52,1+10^88*0x97a3b5e2cc2af8fd761372b998bed119318e30745d1c3e8f635a91e3e127f44037557ed05689d7))⟩ :: L88
private def L86 : List Stage := ⟨10^87,15*10^86,(List.range 10).map (powers (10^182) (10^87*0x47e6d877717a7fb17c6604356c403eb40bb348f8812ef2c881781692d3db0177f9155025f52ec52,1+10^87*0x3ca330fa1bc15df86984bd78349ff45e223ba696319041a778cc6d075a127f44037557ed05689d7))⟩ :: L87
private def L85 : List Stage := ⟨10^86,15*10^85,(List.range 10).map (powers (10^182) (10^86*0x406b584d287e6d23c93a5a9713be87f2cede9c9cfa4f484a78a348a9ad3db0177f9155025f52ec52,1+10^86*0x374932da031cfeb26b5756e06669fb9780842aa386001ca4a66eb089310127f44037557ed05689d7))⟩ :: L86
private def L84 : List Stage := ⟨10^85,15*10^84,(List.range 10).map (powers (10^182) (10^85*0x30f865991794fab0c1aaa1683ef7cb84d78877d3e552375b1bf309fafad3db0177f9155025f52ec52,1+10^85*0x1d3edbc14f66185dc38e57e344efb169fd6e4f96b2be4c9e4753bc60576f127f44037557ed05689d7))⟩ :: L85
private def L83 : List Stage := ⟨10^84,15*10^83,(List.range 10).map (powers (10^182) (10^84*0x23d516bdae7d837d4d2616fc4f487cec6f33e46498ce2432114ba196f5ad3db0177f9155025f52ec52,1+10^84*0x2d635f6a2d88ef8fd8ead86661c2dd9dffcff9696f449698b33f24c8ae978927f44037557ed05689d7))⟩ :: L84
private def L82 : List Stage := ⟨10^83,15*10^82,(List.range 10).map (powers (10^182) (10^83*0xb0485cfd06466194ad0de9b09233a25e2456e0441c8b95103d133c9621ad3db0177f9155025f52ec52,1+10^83*0x15f3e8194a157da859565c0f2e84e0fbe5957d22b7cd37bf26a2c31c576b46527f44037557ed05689d7))⟩ :: L83
private def L81 : List Stage := ⟨10^82,15*10^81,(List.range 10).map (powers (10^182) (10^82*0x1125ca98694fd06851ea389ad069c205b15e7064758cbecf195e77667d49ad3db0177f9155025f52ec52,1+10^82*0x1041b2e841c93cb237fcb43ba1118b8923cc71616c7bd977692419323b9ea7b27f44037557ed05689d7))⟩ :: L82
private def L80 : List Stage := ⟨10^81,15*10^80,(List.range 10).map (powers (10^182) (10^81*0x236f77bdfe134d535d11bd5f9e75b5907f9efe85900969815c671f950c59ad3db0177f9155025f52ec52,1+10^81*0x92eac50a6d4603c1168ae98ce850b51800d6abecb9fedf7aaa13aac39dabd64a27f44037557ed05689d7))⟩ :: L81
private def L79 : List Stage := ⟨10^80,15*10^79,(List.range 10).map (powers (10^182) (10^80*0x5da75937c7b2a56c6d96b3ae00231d0f0f3cb68ddd6fec1364f1bae21c159ad3db0177f9155025f52ec52,1+10^80*0x17eca1eb3f307900f4f6a3314c3b47acab1f32dc5f135a77e5a562848a01f3aaba7f44037557ed05689d7))⟩ :: L80
private def L78 : List Stage := ⟨10^79,15*10^78,(List.range 10).map (powers (10^182) (10^79*0x30b723639125571da8fe0a6822ee349e445b188673eb2ed3036b65db410ed9ad3db0177f9155025f52ec52,1+10^79*0x3d181cdbc12a1aca19a0b1253801bb8538e3b7b4793ffc298ad7ee7455703ac4b567f44037557ed05689d7))⟩ :: L79
private def L77 : List Stage := ⟨10^78,15*10^77,(List.range 10).map (powers (10^182) (10^78*0x30b723639125571da8fe0a6822ee349e445b188673eb2ed3036b65db410ed9ad3db0177f9155025f52ec52,1+10^78*0xffa5a1e89d692e87ca7d27d161fcc88db2e26b7752ba49eb45c75da8e073a3ec1cc7f44037557ed05689d7))⟩ :: L78
private def L76 : List Stage := ⟨10^77,15*10^76,(List.range 10).map (powers (10^182) (10^77*0x1683a6ffc3a9c75408c6bb9ca5a884ff8f0a2897ef49198d6dd77cb2b0e416d9ad3db0177f9155025f52ec52,1+10^77*0x1a862162c2f87a13643b84e9c255845a2b446b470251430f76d47826c5845e61a340b7f44037557ed05689d7))⟩ :: L77
private def L75 : List Stage := ⟨10^76,15*10^75,(List.range 10).map (powers (10^182) (10^76*0xd9d959c80c8150b9120af65c3ff96c6f49cceeb2c4926f4938971412fe369cd9ad3db0177f9155025f52ec52,1+10^76*0xe71bc21a0b46e8f4ca13f94f0733a695579de31e04f4012e979526656f64fe4168c44ff44037557ed05689d7))⟩ :: L76
private def L74 : List Stage := ⟨10^75,15*10^74,(List.range 10).map (powers (10^182) (10^75*0x87b32559ae4ecaeab6eb541d8472276cc9568abbf196fc89f2412fdd6036fd8d9ad3db0177f9155025f52ec52,1+10^75*0xa39e87038f64ea05e482d504d07671a095ac11f74ed7cadc436aac808f5e32b0afc84abf44037557ed05689d7))⟩ :: L75
private def L73 : List Stage := ⟨10^74,15*10^73,(List.range 10).map (powers (10^182) (10^74*0x3efbadeea181102925725113e07a479c4268535fce09e5fd9723d13a6b967660d9ad3db0177f9155025f52ec52,1+10^74*0x115f2bc3b83310e1f3ab36dbf3a6da772a115217338bac4d415e1928d55f5c8febf1b181f44037557ed05689d7))⟩ :: L74
private def L72 : List Stage := ⟨10^73,15*10^72,(List.range 10).map (powers (10^182) (10^73*0xabfca520aeb9571e197988b7f0e091e72e0e28c7ebead26787234db396bc8370d9ad3db0177f9155025f52ec52,1+10^73*0x19edc2c0c7f488cfdbd6e1bf24f5e55b50718cfc9ae3eda690e8402e153acbc16cf3d6930f44037557ed05689d7))⟩ :: L73
private def L71 : List Stage := ⟨10^72,15*10^71,(List.range 10).map (powers (10^182) (10^72*0x4ee064d1532ec1cafa1c1b52094df78d462887ed916b40e8ae71e2a6f46390610d9ad3db0177f9155025f52ec52,1+10^72*0xe1fb7dff278f7898cf66c8070cdba4c84b562bc5a1cfec09f395f4d94106a5a0de5f82ec2744037557ed05689d7))⟩ :: L72
private def L70 : List Stage := ⟨10^71,15*10^70,(List.range 10).map (powers (10^182) (10^71*0x84ab27fbbcb0df43bd9a36e963ccbe88a088de94dc1a491ab02684086dd6d054d0d9ad3db0177f9155025f52ec52,1+10^71*0x10d930e500f19601c0b90f44c17b281f2b76a24cc9ca2661117b94282045ca02cf69b714284344037557ed05689d7))⟩ :: L71
private def L69 : List Stage := ⟨10^70,15*10^69,(List.range 10).map (powers (10^182) (10^70*0x22e76ed974054b47096d6684243dc50bd4908a83390d0e49881a48241be63735b50d9ad3db0177f9155025f52ec52,1+10^70*0x51c83911a31aa37d7fe86b4c357405d671012c10565dd3982070145a42656cd660113fd5e17944037557ed05689d7))⟩ :: L70
private def L68 : List Stage := ⟨10^69,15*10^68,(List.range 10).map (powers (10^182) (10^69*0x34145815d0ad87afb20be430ac85af72e9080248ccbe371d570e684cf92ede8e1e50d9ad3db0177f9155025f52ec52,1+10^69*0x71769136e8148e3ee30fc8310a77f450e5d0890760b0ae53a6215fd2af48972644c2200b60d9844037557ed05689d7))⟩ :: L69
private def L67 : List Stage := ⟨10^68,15*10^67,(List.range 10).map (powers (10^182) (10^68*0x373b656098dc9840b4a55749242241901c2219812c5b2decf14387cd4ea818cf6d050d9ad3db0177f9155025f52ec52,1+10^68*0x66adc1b20b6c023848a1dfabb6f12c1f0a5d3861d6c5103c861dff424cbde6232efef07a661201c4037557ed05689d7))⟩ :: L68
private def L66 : List Stage := ⟨10^67,15*10^66,(List.range 10).map (powers (10^182) (10^67*0x373b656098dc9840b4a55749242241901c2219812c5b2decf14387cd4ea818cf6d050d9ad3db0177f9155025f52ec52,1+10^67*0x3d75f70179f491dbcd31e0f8bc2606594127f144ed2a9dc971d70b50d5f775d23cfa405202adf3f84037557ed05689d7))⟩ :: L67
private def L65 : List Stage := ⟨10^66,15*10^65,(List.range 10).map (powers (10^182) (10^66*0x856506041f1a28f25b15d403d1a2e49753ae20ffa1abed1294a2cbb2129f6ccd52a050d9ad3db0177f9155025f52ec52,1+10^66*0x8689098783d839bc126f0833a9f9fdaf313f086a0491864a0d5afaeb8ce42322bfa4e20ca5826f8e4037557ed05689d7))⟩ :: L66
private def L64 : List Stage := ⟨10^65,15*10^64,(List.range 10).map (powers (10^182) (10^65*0x175cd0079de8c6ef5661db1331f5a4bacbba2a0633c024282c4eb2ac0deb6cc71d763050d9ad3db0177f9155025f52ec52,1+10^65*0xbdf902f7232294dd4d99578cd93e327d252834a3fdff6af7305a0659e4c0b18f932878bd28297af1d4037557ed05689d7))⟩ :: L65
private def L63 : List Stage := ⟨10^64,15*10^63,(List.range 10).map (powers (10^182) (10^64*0xafa399679f2946c49be45363103b064ed3bab9538f35f05cd7d1c72e723b7076890df050d9ad3db0177f9155025f52ec52,1+10^64*0x26e523c61e5b5b9f9e063d210031f405335b0dff43875e657aad0eaa4b77004294220e36664be69bdec037557ed05689d7))⟩ :: L64
private def L62 : List Stage := ⟨10^63,15*10^62,(List.range 10).map (powers (10^182) (10^63*0x2ab3a38a7a3559b8b839739c29fccf63c43bc9700156943b71386b6366b462769efb27050d9ad3db0177f9155025f52ec52,1+10^63*0x7707252053ee373f26ae0630b68a396e17449282191b0a259e0ce25a805ce23b9c7d8487aa8466e80588037557ed05689d7))⟩ :: L63
private def L61 : List Stage := ⟨10^62,15*10^61,(List.range 10).map (powers (10^182) (10^62*0x343cefc5e80ba9e2f8240fb917a50d646c33eb3cd9306c6786e8320dfdbd52052ef5c2f050d9ad3db0177f9155025f52ec52,1+10^62*0x4c600aa33f51b2dab508338ee08ab197df54a12787086729458a87f9d3a9143cc77e521b1b1545e27d97e037557ed05689d7))⟩ :: L62
private def L60 : List Stage := ⟨10^61,15*10^60,(List.range 10).map (powers (10^182) (10^61*0x1c0ca9c2feb4e4c1e5d27d3b3bfcf10d5ebb5606ba2088586058d8ccc384db0f3572646f050d9ad3db0177f9155025f52ec52,1+10^61*0x2f568d892caab41c9f437ef7093bbec0c1e47245d669d3db7679b019f3b953ca0f3963eb02b202c3ae3b7d037557ed05689d7))⟩ :: L61
private def L59 : List Stage := ⟨10^60,15*10^59,(List.range 10).map (powers (10^182) (10^60*0xf4ea240cf87d557a61108c684ff3eaef7076221c4ff6b6150d9b466ccb8bcef9736cec9f050d9ad3db0177f9155025f52ec52,1+10^60*0x1eae6c16ce9f314ba50c390d8ed7298886b236082671bc10688969296860d239b519f493a57987a9aa21216837557ed05689d7))⟩ :: L60
private def L58 : List Stage := ⟨10^59,15*10^58,(List.range 10).map (powers (10^182) (10^59*0xe3f875da50276e1e79cd1756677479ce1818524318bb3559db649b1a4a5a6fa522645360b050d9ad3db0177f9155025f52ec52,1+10^59*0x1097d589dfca66a69f8b1fed1d180a3725ddaf5e1c5c80ae4f6f78ed7bb92a8922e58548c1e015ecfceda78c437557ed05689d7))⟩ :: L59
private def L57 : List Stage := ⟨10^58,15*10^57,(List.range 10).map (powers (10^182) (10^58*0x81e191967cdd56dfe4ac8665624abad671fc8395a74037f4f4ae35f5ddc725d1a2897d4cde050d9ad3db0177f9155025f52ec52,1+10^58*0xc0c7ba1e36ef21b958065598061bce7026b74de6d6a0d37b29f38b3f53bd205214384fa2eb5422786d2869b1a37557ed05689d7))⟩ :: L58
private def L56 : List Stage := ⟨10^57,15*10^56,(List.range 10).map (powers (10^182) (10^57*0x819de505c6376b8ef1a219fd214d2a1684c1e18b345d82e7a9ed3f8e9e6fe5d70456c71a0b0c50d9ad3db0177f9155025f52ec52,1+10^57*0x7a1ca826e2368038d2f53507454dea0da2de8f9d5a4403a046b65ad58cdb658611533868da3d956ecc52e49e8937557ed05689d7))⟩ :: L57
private def L55 : List Stage := ⟨10^56,15*10^55,(List.range 10).map (powers (10^182) (10^56*0x27c3c3a7c5e9b2b2bfeca8e777f1450fb1c4ba5279feab00307e355e1fe73f6dffb17222f460f50d9ad3db0177f9155025f52ec52,1+10^56*0x40f576e3f0929f753839e7fc4eda1d778e0c51eba9798d8311750c09bb4ad809e05719882fb58b75c534621387ab7557ed05689d7))⟩ :: L56
private def L54 : List Stage := ⟨10^55,15*10^54,(List.range 10).map (powers (10^182) (10^55*0x290fdf656fd77463e8c7fa6e2de81245deff166ea5347532ced2b53276ebc30af36bece83aafee10d9ad3db0177f9155025f52ec52,1+10^55*0x3462c45a20917aa0d38dae479864a760f996228da748f3380222427bb42a062346e5299ff614ac345a7a5e7414ac77557ed05689d7))⟩ :: L55
private def L53 : List Stage := ⟨10^54,15*10^53,(List.range 10).map (powers (10^182) (10^54*0xa99dc4e4273d9bb0c2f7102d200007392bff1136f93e73f4ddd53792912f002f4a02c12176905940d9ad3db0177f9155025f52ec52,1+10^54*0x227cda90d73feb88556e1df00893d747ec826c63f65ef2c367bd5f9e24d78c67c36c106b49715e3b273e4adaf9117d7557ed05689d7))⟩ :: L54
private def L52 : List Stage := ⟨10^53,15*10^52,(List.range 10).map (powers (10^182) (10^53*0x1e709fcf87a63113bedcbe765f8bd9e3152c4dddc8b9e527b201e976e2d4a10bdafc9fc0eba41f3ecd9ad3db0177f9155025f52ec52,1+10^53*0x13d73f0b160a723589cd66f075545e4e9061cb53cdece10ae95d7099bbaa98ab1b8fcd095a9a686e11dcd5b59bea55c7557ed05689d7))⟩ :: L53
private def L51 : List Stage := ⟨10^52,15*10^51,(List.range 10).map (powers (10^182) (10^52*0xdad7fe90b4f0e4777d44e057e54044bce10ba291a5fd60eecb6c7fdb35bcbb7b1b805e2a44de08d94fd9ad3db0177f9155025f52ec52,1+10^52*0x4fa00a606e831ad5afaf87cca0398fae25931e7ddc5732bd377878f9f8a995609d98532438e122ea8c1a876999f3425f557ed05689d7))⟩ :: L52
private def L50 : List Stage := ⟨10^51,15*10^50,(List.range 10).map (powers (10^182) (10^51*0x82cffe2d9364e65c7aeb2b5ee0cd8c40b3553dbcc7b1566d3b78c490fbeb784869fba4e99ff606ead8699ad3db0177f9155025f52ec52,1+10^51*0x187f9b2f8988307543db69cc5b29cb10ea72702abd17a4451fa989057fd9fbdcebfedce40b10b9965284d7f95335a8d3b557ed05689d7))⟩ :: L51
private def L49 : List Stage := ⟨10^50,15*10^49,(List.range 10).map (powers (10^182) (10^50*0x3f67460ee3d479f38ebb6b0f459bbf1ccae474f0034f5a75fd6447ae9e2e15a8c7e63faf51825618a7f7c9ad3db0177f9155025f52ec52,1+10^50*0x40e3042938752446609f849632b1a00c132862f3234ec1843db1058078e67b0fa2633d2d9adfb4eef20210feccc2b1ae51557ed05689d7))⟩ :: L50
private def L48 : List Stage := ⟨10^49,15*10^48,(List.range 10).map (powers (10^182) (10^49*0x5c2d76510ca3cba7e15d81b87f49872c9d797f2a4c7beb105c5a2d168d936c707eef4c3f908f128d8e4ff5ad3db0177f9155025f52ec52,1+10^49*0x237ae5379495c4f74df1c28c31575789dc3ac35058ff62866cca5d444a820d81e4a527ad106de451f263e375852510731a0557ed05689d7))⟩ :: L49
private def L47 : List Stage := ⟨10^48,15*10^47,(List.range 10).map (powers (10^182) (10^48*0x1b87db0ced857d346d29231840c6743ec785d6e1c2483890c22823d43e913a2f990f6f1210f03ccd13d84bb8ad3db0177f9155025f52ec52,1+10^48*0x1eda573ebccf6f0a0a5ec45e5cf07d205c25232cac2d80520032dee31c8bf7355e20ab8f73e0df414d11fdf57adfac0fbec1d57ed05689d7))⟩ :: L48
private def L46 : List Stage := ⟨10^47,15*10^46,(List.range 10).map (powers (10^182) (10^47*0x105ab821787354558f9405b826aa6b51d36864cc66f65cdd131c911f5db270fcd9244d728bd4e6484b3e865476d3db0177f9155025f52ec52,1+10^47*0x4357aaa16aa94992587ef53b00b4f7491841c7ac69e37749e0af0021e4889a13213cc64dd53b46ae6ebed0f144ba9b9099ab957ed05689d7))⟩ :: L47
private def L45 : List Stage := ⟨10^46,15*10^45,(List.range 10).map (powers (10^182) (10^46*0xd7fbd72303198b002456e663786a34d0c457f36b4c2413c1feb703f265f8b670b2d3201371737935edbe88e7e9d3db0177f9155025f52ec52,1+10^46*0x1fedf33b4221f5c429c76ee6d062c4289195e173f5d03302004febe08eb7de55e0b6fb951dbb71028a61d9f82ca83b383e2c2f57ed05689d7))⟩ :: L46
private def L44 : List Stage := ⟨10^45,15*10^44,(List.range 10).map (powers (10^182) (10^45*0x870dc05ff6b14cc1f19e4696152d2e0649c72dfc3f67323663f9a767b8262f67690a8434739d38a79bebab1e44493db0177f9155025f52ec52,1+10^45*0x2bede453e8c664cf347679070cc0ce9413d5a4c8c3f396e49fc6d8be8e569267c7361a08dd32d288d13f5f6e57aab1691c36dee57ed05689d7))⟩ :: L45
private def L43 : List Stage := ⟨10^44,15*10^43,(List.range 10).map (powers (10^182) (10^44*0x41b53ec98aa251ecdacfd32c417030dfe533c417e846ff633848dc433fef09d0a86d2f4f1ac23ff4aa43610e7626c3db0177f9155025f52ec52,1+10^44*0x4980d89e1d8b0715dc2fb17dfce220cec1a75a844a9626f6ad5d16797aa4fc91bcbaac82c7f22611923716727491cf94dea5ae7d7ed05689d7))⟩ :: L44
private def L42 : List Stage := ⟨10^43,15*10^42,(List.range 10).map (powers (10^182) (10^43*0x1e7f84529daf4c651805fcaad5829ddbea08371d65bdb894e3542323f65586ae0c8472c8718f61e2b18d410ccd3c52fdb0177f9155025f52ec52,1+10^43*0x2dc8e688b5a060676ff2fe603dde3e6719b834f165b626b7bb3f7c5e5c2cf434b7ce4bbdf3a3d3f0cbc75ae316cc0418ffa54a5cd97ed05689d7))⟩ :: L43
private def L41 : List Stage := ⟨10^42,15*10^41,(List.range 10).map (powers (10^182) (10^42*0xcefc40101e14a591912b5e6ad82150b872fec0c473d0b8c5a35351e6f7c4ede7660a7a1d0f9cf907bdbdaa1eae41102db0177f9155025f52ec52,1+10^42*0x11806d5bfe7f3ad3a460b006b787f469dd567e4bc034782b49ca967e86a236d4c22e3b27481095d12d96d55ae689d494523ec5ad4af7ed05689d7))⟩ :: L42
private def L40 : List Stage := ⟨10^41,15*10^40,(List.range 10).map (powers (10^182) (10^41*0x55439940e9c2857faa3b393e24d4bec4d09e20addfa724b33a234eb02563d5435e5f62c7936fd2ccc9895304a6124f359b0177f9155025f52ec52,1+10^41*0x10a26fa5868f53f8e92b42f1896eb7af861b9d4ee7a7a3020fcfdfc7e369c6e362da7e3c9163645433ad908a542f66e80f8df37613de7ed05689d7))⟩ :: L41
private def L39 : List Stage := ⟨10^40,15*10^39,(List.range 10).map (powers (10^182) (10^40*0x8477d09ba9922120990184827e6b15c06a3fb9c80613948c6fee3555aaf644b8eb9ceeff4f2df37458169c76c09392bfdcb0177f9155025f52ec52,1+10^40*0x94101a6365aeec80f9d2dc75ae01e20cd516bf7e4ef3dba3f7186c65a8688d84b3f14250ac8ac7dcd50c8c58f23fcf903e188dc59a2ffed05689d7))⟩ :: L40
private def L38 : List Stage := ⟨10^39,15*10^38,(List.range 10).map (powers (10^182) (10^39*0x46bf94c439c8af855d171fc2d2e29c19a809007bebd200679940d3055d944f963568bfe32a90cd8f20343124befd6a3351b70177f9155025f52ec52,1+10^39*0x7fa12746e93d233fec8d744b0cec545f4a56bee95b967d34b3b7e16a0d81c845cd3d192f6ba4c8074668463aa292270e3dd20039a5ad1bed05689d7))⟩ :: L39
private def L37 : List Stage := ⟨10^38,15*10^37,(List.range 10).map (powers (10^182) (10^38*0x3e8b9159af25ef7e03c34786f5fd15dd41a99067f4eb44e63c68b75e2390c51c37aa8baeaf8ba13d75e0e6b750a0f377da1ea0177f9155025f52ec52,1+10^38*0xae851cd28572b79de2a3c49622f986c9825a37cdfba189bfe96ecbae94cd0d38e6b9623a18680fc458c162cf4a0bad785fb5f28fc6e151ed05689d7))⟩ :: L38
private def L36 : List Stage := ⟨10^37,15*10^36,(List.range 10).map (powers (10^182) (10^37*0x1753044c2d255a53ebe4151f7fb496411413b28c5145cf234f932efe5e1f031e7830593542c178d015f95aec0a527d798b2cf4c177f9155025f52ec52,1+10^37*0x100a3ffdf746733224f56ac48e934bcd20272197b812c737b835fce62010fb5a3ec0e5df8b446c6f47ad51ccd52dbe30f32196b79863ccf0ed05689d7))⟩ :: L37
private def L35 : List Stage := ⟨10^36,15*10^35,(List.range 10).map (powers (10^182) (10^36*0x1657c309bafa951a8c5a093a22b1a80fdd3ff416381bf883bacb844517b8ce8efd27b2abbfee4758cea886bafe2dae4fa344562f177f9155025f52ec52,1+10^36*0x29b7ac415b7aa79a6cd482fd1cf4a0e17dc005e7efc987413c74790c0bc439d38f7896793ff8d454cc5c27cb9e91c4e111efb6a34c737e1a6d05689d7))⟩ :: L36
private def L34 : List Stage := ⟨10^35,15*10^34,(List.range 10).map (powers (10^182) (10^35*0x9d2dd7388453c8b262d711ea43910bd60e4a0e5eb1aa4564c0ec381455c08a63890724c4a9d4e17d1e9f36a3467949417a69a1c5d77f9155025f52ec52,1+10^35*0x12389fee80a2614e86b6c24f050b287e2e1f3b8d02258b68bf62b257f188e1231ff8986a9977669a28a65d0aafbb4b7c3ccab4c90744db76382d05689d7))⟩ :: L35
private def L33 : List Stage := ⟨10^34,15*10^33,(List.range 10).map (powers (10^182) (10^34*0x24c4268ca19f84ecbecc53fc3130c12a2f72aaa1dd18a00f890b57b82a5bc724f886734e25a0b8a8768c0945d116fcd5d7f1fc3cf077f9155025f52ec52,1+10^34*0x4bc0f65a5c15a5be74c617c285ca84d98142b081e5fd0c9282e90858dab65da709ef0cf38eadf2ab9b422b1d560c68b264639baa405db2a8a18d05689d7))⟩ :: L34
private def L32 : List Stage := ⟨10^33,15*10^32,(List.range 10).map (powers (10^182) (10^33*0x610ed9a60f38475f4bbf6266b4e89556ac63f1a5e9f8743522269ed786518ac37cd0f0416f72565ff61a1f996cd2aa965dc6d9e7fd337f9155025f52ec52,1+10^33*0xc5b9a41a7a0f52aee7e19dba4b1b635d51049b9ece10ef684d52cabb9b253036b063e9c905543f8a10101082faacdac840e8d9ba8f402e94127d05689d7))⟩ :: L33
private def L31 : List Stage := ⟨10^32,15*10^31,(List.range 10).map (powers (10^182) (10^32*0x134f124ad39625e5421acabd47e8305747c962e6fb9cf6f7e79ce9334d81134551a111462981e522a1f09509cf09ef2daefb316a5ca767f9155025f52ec52,1+10^32*0x37dadfe6a54d7bf8176d4bff046c6002c9d4855ae55123935ce7e6297866496d8e12e36be7f4bdd0b0500ff40cf28525c3ab05421deb953af86a9505689d7))⟩ :: L32
private def L30 : List Stage := ⟨10^31,15*10^30,(List.range 10).map (powers (10^182) (10^31*0x115e0ddf4c01d01b81195592ddb726968bbed15a058bc939a8b5fc5bc44f930ca5baa2d355389d9845bbb0777dcdb76da86c09ee4b87653f9155025f52ec52,1+10^31*0xc311fc0f6d4c9c8411e8811b5074009a027d2507e97ed8f79e786c9eacae471d8db1d10f3776baa0bdd660f7c39941eed7fb504cc4fe5d55cf403105689d7))⟩ :: L31
private def L29 : List Stage := ⟨10^30,15*10^29,(List.range 10).map (powers (10^182) (10^30*0xb263cc256141bb546a87c5b19cde4e8a68d2755776daf874771e88d08b33e753fc8b5fb099a1954b027b0835798729aad5ff33c25f1b346f9155025f52ec52,1+10^30*0x13eb0867c6fe99a72205aaf3f018bb2715c633481e33c3a0e039ff9bf4762f8ad9a9259d80763d5cb9351d3f22df067865f33bbdc4f0df507217ef2705689d7))⟩ :: L30
private def L28 : List Stage := ⟨10^29,15*10^28,(List.range 10).map (powers (10^182) (10^29*0x107518d0c84a02a0df2a8e12fbfeca8c26e99f8241e668ee6beb3a9c1c547b53ac025d799c270b55ef28005262579ea307397e1d233657901b9155025f52ec52,1+10^29*0xdab2e0422894741bbdba829d3b42a2f8e88222151c8f687c266b6d591935eaea321f30ea66b3d03e1f519f11bcbf1a0cb7fdfc95b07e3c6454ec00a605689d7))⟩ :: L29
private def L27 : List Stage := ⟨10^28,15*10^27,(List.range 10).map (powers (10^182) (10^28*0x553ba1134b242211747f641efc1ce587212c514d2ac2ef633e6ad94e84102f717f391617d8071577484e27df5457165ea289514d8d2403afbe9155025f52ec52,1+10^28*0xaf26ab49bf822f727c342c67e1299c76feee78870db8018a1e3bf3e6b710bbf554bd15e90e382fbccaadbcf92a56d8ff2c10355d3b6c4c83290679bff85689d7))⟩ :: L28
private def L26 : List Stage := ⟨10^27,15*10^26,(List.range 10).map (powers (10^182) (10^27*0x3abf69e59ec31a57ff7a855e598df46807d7e2e5104a6b10d134c1400db0bf63e8481d661a236898f1f6632b34edf2a903a938d7eaceb82d9055155025f52ec52,1+10^27*0x11c5817aad5001069f71b07e0b66c88b1057e5cadb1fa14237ecbf293fff3e91eaa1bb99c9de3b400a8cbe4d95fa27f29a027ee7b912ad336315f3f85545689d7))⟩ :: L27
private def L25 : List Stage := ⟨10^26,15*10^25,(List.range 10).map (powers (10^182) (10^26*0x3e9eb4b5cfd3d9396167c49a5268fba27aa161895a81707befac7d230308a10c95a9c3e1eb1ec494aa23cac51d2aa6ac63b6730968207010eb5a8155025f52ec52,1+10^26*0x2ddd70614ab0bd83c7189df5a4f2e9de087fc89db4a138d4816cd13e7fbcdfbaee52b567c6ae89681008e1ab6272ce213139bd669d8f299800fe59b9b2aa5689d7))⟩ :: L26
private def L24 : List Stage := ⟨10^25,15*10^24,(List.range 10).map (powers (10^182) (10^25*0x198fac126c5b9fc0bf38350549988304c03c230127f1b226804502ab8231f0d30cc5d12fb32a76e45ad552c1b55b110e3b62bd32261fb31644293ad55025f52ec52,1+10^25*0x25b3dc446b0946c0cd2525692450c439466e103b22330c39195deb7674ea042d410c2b9a39d84f84f8cbea2c9177c82ed7f69dc15614ee4d5b760ebf91d995689d7))⟩ :: L25
private def L23 : List Stage := ⟨10^24,15*10^23,(List.range 10).map (powers (10^182) (10^24*0x11321c7efccc42a8754baae9e71771ebcdedc4e2b456daecb10af68d986859f2ee825acd49ab9b6ea34d4de5316feda3bece71a5e772ab75e28891b055025f52ec52,1+10^24*0x408b993082876e3abf3d95ca08209f8d22a9d043a8e6fe432758314731f358d97b1911ce8f38abc0f9e694be77dfbe95f083fc98fdddb0421fe2ea1b2a84ad689d7))⟩ :: L24
private def L22 : List Stage := ⟨10^23,15*10^22,(List.range 10).map (powers (10^182) (10^23*0xb25653211d1d109c8a712af049d4370560205b2ff6b044089508c1dcc074a1a23cfdf8b11ef1d71b1b24b8ecff7aa1170a8bcd77d9ecb6a9c513824f15025f52ec52,1+10^23*0xc9f413c4f8dd4ce161ff91d62c10bf474eff439ffc084feb656c1d83f0d36ca6e38e5399d8154976c88d24fd231fb3da4172599a1352946e67c1797d8695c9689d7))⟩ :: L23
private def L21 : List Stage := ⟨10^22,15*10^21,(List.range 10).map (powers (10^182) (10^22*0x9e400619e5c96c8fee2c95bc77373a44a06804bad21037359a0a3184cb1244198e514c05e462d83796779f6aad733592e745af04c0b7c7690b04d37ea45025f52ec52,1+10^22*0x1b1b6c7b7b6c6ca07a2dc1ba276b71ab95a735f7845659c7014148013624636df49d90f5f69a4b01b098c4d2d23bc286107fba2938582fff4a1b4aceacdc977f689d7))⟩ :: L22
private def L20 : List Stage := ⟨10^21,15*10^20,(List.range 10).map (powers (10^182) (10^21*0x3a9bb76234e08a26ec75142a4032a267b21726a89c9bb90f37230ff958e172ff1f4b3c7bafe9b2ea649cd5261580a5e462ef8512b54fe1ad7609b1a2b0f1025f52ec52,1+10^21*0x43f2e2a6917195ce6785f4c92097f3b2a35341a4d2b9cc0e159b2770fbfe4b3594c69936dc989da73ee3d40d4921c7d524c1c88d8ccf8222b889d8cc5785ecade689d7))⟩ :: L21
private def L19 : List Stage := ⟨10^20,15*10^19,(List.range 10).map (powers (10^182) (10^20*0x21fb3b3c9a627906b1ebc095db6260efc9c75241bff341e7cc26357d83bfe740aeeec677df6db4c48b9d7ee264a23f0679b821ecde0cd0670eed763479954025f52ec52,1+10^20*0x1751758701c9529df47d4af6fb403609d61a062d986cf93d1ce7e9320409f5354d6b13074a4d649fabc44bbde632f9a106e807b58fa1a54d27685de19f822a3667e89d7))⟩ :: L20
private def L18 : List Stage := ⟨10^19,15*10^18,(List.range 10).map (powers (10^182) (10^19*0xa6aca9fbc88a9d6203e559e0cd5e8e9a4773d0ba9cb651517996bd2a72bc32d57393bbf38fa4f937a3afcb679dfa8ae90538182cbb4c4f263c35386560c4ac25f52ec52,1+10^19*0x10e1685119693c3c0dc8fc8b3bd186d0d0f98d3629d56b640cc339dccb291d1ce8249ed347478eca273f42b3cae8d1ba9d9ddafbfcd0a0f3e1e5f2b103e72248df5a89d7))⟩ :: L19
private def L17 : List Stage := ⟨10^18,15*10^17,(List.range 10).map (powers (10^182) (10^18*0xd80999e99fe01128a398bf795c1362f8d43e291d1497ee2e1305eb0804599b83d4feabc0a6872dff5e73e4d3fb68da9dea64473803f6c3e2800f20b753a1ebf25f52ec52,1+10^18*0xd2aa8b4ba081ce7e723f42eb9c6b491b0be445a1551ddefb0581837783398bf75b0b7d747b99fc662c6d3540423fd948d60e9ed363f8db7262be56e5130b91316b7089d7))⟩ :: L18
private def L16 : List Stage := ⟨10^17,15*10^16,(List.range 10).map (powers (10^182) (10^17*0x3c61f61ab4945322c6e6747319cd686a2185fd34ce77add1883dc851d86ff5f0b66bf021b1f37fb3fb0a644640b5553f3f12612a7539e29aefda3726cc6cef01e5f52ec52,1+10^17*0x7fc6d59e6b7ec91ec8564ff163ec59f43a72f96b0594bf20ce3d187b5ea70d223e3806e2181299e00e20faa62cfc403d3b2cd038113c223326629985e522cc8a8463f89d7))⟩ :: L17
private def L15 : List Stage := ⟨10^16,15*10^15,(List.range 10).map (powers (10^182) (10^16*0x8de8714954edb21036d27afad06f327c20b2322933a6e7249e22de7fc16f9a19c735e1ebabccf68049ccd1c2fd50715e7900f343acc3728794232782d519e14ee15f52ec52,1+10^16*0xd265f7b093f6371cd3fefe80ac91dd566ac7e2ba66f5f476f2fc073f3903d1b44681f442a431f884ce4bd54bd51e8a2a84c6a8b534e08f89db3cf0a89b5eb0bd4dc2109d7))⟩ :: L16
private def L14 : List Stage := ⟨10^15,15*10^14,(List.range 10).map (powers (10^182) (10^15*0x2a333af4fd20303474349ab801c2ddbb6f6b8e3cdb558131e9f889c1acd7aefe1360b30f9c13ec6aa116e10f6bd483093a987ea0be347f47f7d53e50a974d1c5f301f52ec52,1+10^15*0x261e842cdc04c2a39219881dfc1ade1825c07aac50055bb40ddf7046bedded58422f9573991401a3bea7c1014864c3b674590727f42e18a538f2ddad046944cfb2217eac9d7))⟩ :: L15
private def L13 : List Stage := ⟨10^14,15*10^13,(List.range 10).map (powers (10^182) (10^14*0x3ec8685de308aa576886daee57404a1c6877be71c63127c24eb8369d0a311acc28dd8aae333aacdf0ef665ec23fe66f233febc8ea69aa88602290f1a45fd3d029974f52ec52,1+10^14*0x3703143e9e49d3e13122d5fba4c73d706bdd6a4bb0e2ab59ff7181f1b157f257941156c73674c0778cd6104522da104e94ecd447a0552aae74dee2a2b834a6110093c2b229d7))⟩ :: L14
private def L12 : List Stage := ⟨10^13,15*10^12,(List.range 10).map (powers (10^182) (10^13*0x1326a2f1e8d9b4b001cb8d22d9e86537df3ddfaf16e3db8add7c1423b9e8f845e37a7ec17bf169d54c71da57c51c704a164b1f564b18ef0212dd8c81c3af23f7f3d88fb52ec52,1+10^13*0x1a17730ce797f98c27f8ee8b4dea50b13ae2a1d4cd8717ffd335ab4692e0c029e8ed6fa4b3c78d38975c6c87f4ae3998782ab53ce936ca78f660493c142b05cc3b441d9c619d7))⟩ :: L13
private def L11 : List Stage := ⟨10^12,15*10^11,(List.range 10).map (powers (10^182) (10^12*0xd65545d37b45a62eb0234e9baedb93a2b8fe2342292a8bda654501269ae825a25cff5d98ead72267b6bf8418128abe351df25fa46bc488ddb77767260124cb083056a1e52ec52,1+10^12*0xf23434d6bd28e7bedde6f4bc3e6d8926ef3f7d3ddea94d881953814b48510c8d2eaf0f803b91d2e9923b461dda35c250a2318acf7dc80e9dfe687a9f725d01c50426cc661b1d7))⟩ :: L12
private def L10 : List Stage := ⟨10^11,15*10^10,(List.range 10).map (powers (10^182) (10^11*0xf18c7cd8d4f2998afdb896221f61718059e2d5bfe47d207faa5e8e656283097bd60717572d844a5f7081cda83b852d3b5f20da8b8008f266a98e0db5b0f9b2f795ef92c512ec52,1+10^11*0x662e295e903e209a0755bb525ea890fdf4befbf44224c9d8ffef0b9e79e84a2e3b360d1f400ff69ed602fa2ff53242820ebe208f670d64aa33a8423917e6a5726b47eabf9e0dd7))⟩ :: L11
private def L9 : List Stage := ⟨10^10,15*10^9,(List.range 10).map (powers (10^182) (10^10*0x831c4661f7f3c6757eedecbfa169894be0591d497b853bbf78ecde1d6156b81a4d6fafaa8018f2ea39872a0213f86984b3f2082e3b9539a5a6b555d3cd7da0ba93a18beb242ec52,1+10^10*0x327a0fac8aaa83620142b0e12d66b9107a1950cbcca154dffe158e445d95bb28900bec7c0e4bae16e2dbd316f650c28045c81314130829a8dfc8ae140fcc4606f3996e4a248e3d7))⟩ :: L10
private def L8 : List Stage := ⟨10^9,15*10^8,(List.range 10).map (powers (10^182) (10^9*0x26ce9e0c73ad364e9f991a137eb48890f289d8d4f1e8fb7e00673b134e68eaf22352d9d1e56bc8dc6e4fd01079a646d0a14c474f6a2b3ca50347482ec53b77d298d28ed0416eec52,1+10^9*0x22cfbd461406bc643cc4f50d7416564924618744b8cd6611cf6436105dc34e7b6441baf096dbc9e6f87fb6f95c919107b2e949a409c79682990465b180d74ade4d4cfa62b03992d7))⟩ :: L9
private def L7 : List Stage := ⟨10^8,15*10^7,(List.range 10).map (powers (10^182) (10^8*0xaf9c2145388408cf5298f7c1785759677e148c8b37819f70fdc0c099307bf02741da82175d7d2e0e80c0710e367da29937a887a9929ec25a385ccd5b6da5849710be0ed6f0f1ec52,1+10^8*0x9addd387f41c86a88c71a257d8946382e6752635b784abb0e7ccae3bb9009a8d144922cf3f97ec424986ce2623f4b9cf9e0462be90260393038df90ba3568ff2cd306ed7307f2457))⟩ :: L8
private def L6 : List Stage := ⟨10^7,15*10^6,(List.range 10).map (powers (10^182) (10^7*0x14844b330a6eea6b2d451f96e6d82db2f5c50abf0adff3f7450e32e687fb40c9fba1df57f20877cb77fc0893fc535c3c48fc788fb38d5a3799a09d08bccb353734f7003e4348f0ac52,1+10^7*0x27e0822097b1a5dcf67d68799734f6363a50361c6952feda4204bdbaf6b49b018bcd251838aaaf6073cf72531fe17b87fdf8191c89a94abdf69f9925f7c4734a30a60e1963dfb94617))⟩ :: L7
private def L5 : List Stage := ⟨10^6,15*10^5,(List.range 10).map (powers (10^182) (10^6*0xf7dcadfdda5cce18396fc48825eeab4101cba5457f88dd9b793b3bd450d865be7084831ad05f9742264bed6efbefa5496f5edece6e804c941349f8bf5ecaf757a1cec9d36d2ae3dc52,1+10^6*0x447166fb414a368daf1ddfa8d059c055bc981ed7407c57206e592f3fb74b1e7987113be78a128e84ef8f024c783e7e4f5f293701c0495cb25d55c3bc27d05a6761f4485654a3f42177))⟩ :: L6
private def L4 : List Stage := ⟨10^5,15*10^4,(List.range 10).map (powers (10^182) (10^5*0xe58515a9572002e360a1fd49b6eb4f958fa98392d6bff3cc93f38d1998689802425fbcd1ee2563f40ad73c123bcf8fe3b216ca6a15a65073c2dddf9dc65c6f7fafa08038dd8f57c8852,1+10^5*0x905509b6752923f4d99f7a449e06150d3e6884461feeb2a76c1c560e61641e342e7a6cd2c7d48e304dab43731abf25229b50c0cbe8d73b8d28e1da7314fcd0221be193e5a8593186d67))⟩ :: L5
private def L3 : List Stage := ⟨10^4,15*10^3,(List.range 10).map (powers (10^182) (10^4*0x57c91d250841eb9394ca11df2a417cced1e5fa5e06cdf69b71a4db5c302d2f912b1d0c448f254b0f2a7db9ba99dcb56f8b722555f17fe494e0638436d5593d1f8ee1f93159952c2e2b52,1+10^4*0x5086827216a09b2ac4781cd2f859d6ca3e3b32a7834113ea6a2f228aedff63b80316486f1893d9e74922cd79a244c03b4dbc3e7e1da43227f4acc38e0eff93794a72785e9d0481b3107f))⟩ :: L4
private def L2 : List Stage := ⟨10^3,15*10^2,(List.range 10).map (powers (10^182) (10^3*0x37d21b5296fb248b8754cb0e4e0efc4751d9eae5604de4943b7bb46067ec5f1cd5954bf468e2f504a96cb587254717fdfd0f26da5cfafe8e5a0ce5eb1b88be2e10472cdc0358072ca3e12,1+10^3*0x55dd7266c6837cb36ced408ecee4c379c28b088c7ec62143ed7027bc583379927a6892d0558b12a8e094667e7707fce8a364731fee183022482b85f79c091ce6bf2104471e013a018b8bb))⟩ :: L3
private abbrev leaf := terminal 2 91 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 5406642137352246113628142915992741026161611245372657803133519827773930673437323956168354898 7296678931323876943185928542003629486919194377313671098433240086113034663281338021915822551
private abbrev tree := taskTree 2 182 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (termTree 2 91 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 5406642137352246113628142915992741026161611245372657803133519827773930673437323956168354898 7296678931323876943185928542003629486919194377313671098433240086113034663281338021915822551) L2 books
private abbrev H0 := Prefix 179 (tree root0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_0 : H0 := addInterval emptyPrefix (59179619407473602822*10^94) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_1 : H0 := addInterval a0_0 (591796194074736028277*10^108) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_2 : H0 := addInterval a0_1 (591796194079*10^128) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_3 : H0 := addInterval a0_2 (5917961*10^143) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_4 : H0 := addInterval a0_3 (5912*10^154) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_5 : H0 := addInterval a0_4 (591796194074736023*10^147) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_6 : H0 := addInterval a0_5 (59179619407473602827277960560565074140317396868498667001348166780431174473921*10^94) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_7 : H0 := addInterval a0_6 (59179619454817967383727043999003279894479491831844400411251501844445099087463165910727*10^91) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_8 : H0 := addInterval a0_7 (10^179) (by decide +kernel)
private theorem pass0 : casesPassL 2 182 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root0]=true := task_ok (checked a0_8.valid)
private abbrev H1 := Prefix 179 (tree root1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a1_0 : H1 := addInterval emptyPrefix (10^179) (by decide +kernel)
private theorem pass1 : casesPassL 2 182 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root1]=true := task_ok (checked a1_0.valid)
private abbrev H2 := Prefix 179 (tree root2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a2_0 : H2 := addInterval emptyPrefix (10^179) (by decide +kernel)
private theorem pass2 : casesPassL 2 182 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root2]=true := task_ok (checked a2_0.valid)
private theorem numerical : casesPassL 2 182 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books starts = true := (passesCons pass0 (passesCons pass1 (passesCons pass2 rfl)))
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem choices : booksOk 2 books = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem initial : candidates 2 182=starts := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem layers : chain 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 L2 2 (fast 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1500) = true := by decide +kernel
private theorem layerCheck : levels 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 2 88=L2 := by
  have ok := layers
  rw [fast_eq] at ok
  exact chain_ok L2 2 ok
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem seed : fast 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 = cut 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*5406642137352246113628142915992741026161611245372657803133519827773930673437323956168354898,1+10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000*7296678931323876943185928542003629486919194377313671098433240086113034663281338021915822551) := by decide +kernel
theorem bound {n : ℕ} (hn : 500 ≤ n) (hb : n < 10^170)
    (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => d < 2) < 182 := by
  apply finish_linear (cap:=88) (l:=91) (A:=5406642137352246113628142915992741026161611245372657803133519827773930673437323956168354898) (V:=7296678931323876943185928542003629486919194377313671098433240086113034663281338021915822551)
    (by decide) (by decide) ?_ books choices ?_ hn hb hd
  · rw [show 10^182=100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide, show periodStep (2+88)=15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel,
      show 10^(2+88+1)=10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide]
    exact (fast_eq _ _).symm.trans seed
  · simpa only [show 10^182=100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide, show 10^170=100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide,layerCheck,initial,leaf,
      show periodStep (2+88)=15000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide +kernel,
      show 10^(2+88+1)=10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide, show 10^91=10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide] using numerical
end LowTwo


namespace LowThree
private def books : List (List ℕ) := [[880244317209483573047153827932095265,880244317209483573047153099811061760,880244317208682995504386073826426880],[2522334733901974061290690773956339470665429827383156601936924381851452516515372224528621790191268729004358632225,157352353046026249179612752641364877664613089664202935219480315731535724715819733632690317242544818899931627570,9394170331106012846737538593582676584775932926439279757991554585339106920284332753321530061921270939938455555],[267733854510143499292623740475301072811796037708338472318338658469810913768251892317592124800984068715702154785,267733854436496802281106681744403050796337677939509921042915264241333117694405589041755300389784707049975709810,279814301705639220793748105001576914213835070756992770585162392073831129783533705251588083512508530],[5002395701313361240472305628908561520548086225734393959937638956878705402468809114828625929081385298338749876305,192580491787766178794182153209089143448185220951822227316058839390314973258018427037242033219903770321320149125,4697085165566890339102261040333582609781857777970727392421724307930612227579947100920662530864091086245068805],[347584302333237007732572829999575699972139671756314161408859587363726289610418177633079526432097787735997191745,347584302250770820249738333538468626550748196686851986219930091911681019783341492332528777590753108657975591060,243502522094983749393032766033094629498122696792937495070008203108860716046472750345834848302661780],[1339917015036070759511271164370406450017017431844867832931287180994716713204541315445519665,1339917015036070759511270056017029183263654682287353882461205343355645811398839023026831360,1339917015034852112085280460993385695478467269099432191993013322691660595272116669702471680],[307659078435413970218390215080254323853190458506047233824212501757620013868198540660117061723149862595190621745,307659078343724590714449228883365546614449657102032979699005217253235907411543073199694130769672972713594978435,352437860926950163595178782938541483645259818684979093976297643255724644046874731006423799666049155],[6284699951508491483153343677035257000780663124300753861517764924209576387991469382824345390259088609875169642305,392206611323578314944398560331470002722049703406090697165590041780458506288458246216185671908911878925539344500,23485425827744740240002580354153908709151383245207120604091622322818502920587130986479104858470662334262018055],[387509526250273248634864196236896128713859599710886315893819169406675876651559648816667805645300477184293512785,387509526157998608683080880677431122368860175849375044876020044923583809500478976490467607970641374321594859685,316126081316294692194463443970059198929547444720923818461143454290754230309813776100670564456202405],[6369247484487845386416886686004464040458007715429454440963036480149893312731340912049480482875239573359186414225,356978472581911008889050602808031838905918559008792790716888260279635626738229441462545843429403707631548235945,18788340662205617732367302800904814734157308096738568238521792045410008227882745334078237327413482480568631305]]
private def root0 : ℕ × Pair := (0,0,1)
private def root1 : ℕ × Pair := (79,14472334024676221,8944394323791464)
private def root2 : ℕ × Pair := (150,9969216677189303386214405760200,6161314747715278029583501626149)
private def root3 : ℕ × Pair := (322,8801063578447437644962364569698707634360652047981718378070013667111,5439356428629292972296177350244602806380313370817060034433662955746)
private def root4 : ℕ × Pair := (585,618193714031895056073532586929100700632223772064294846693785378138632320496195528151124350259251085346578405507826210,649861895889944281806870581945770817562873266522821303614932966358812510072427265769282187072202250806671411937176213)
private def root5 : ℕ × Pair := (600,572952242346432246767718285942590237357555606380008891875277701705731473925618404421867819924194229142447517901959200,96100309964978446045087420307025606859722438323487946038808981838031799984351367205238184363410615527949660089420401)
private def root6 : ℕ × Pair := (608,498482749043243757049257548495605814211061821713549190574430476593537913142404461653507749054226716930158470544441221,281301118819796980708220468785727873685059432185530027885348499714774352234554266527320615132416813854743457103608413)
private def root7 : ℕ × Pair := (750,139996697461509576233211000055607912198979704988704446425834042795269603588522245550271050495783935904220352228801000,488310379786566556191516688856451447942006061924752830885523311222803138267352580566710331756138759882109079779505749)
private def root8 : ℕ × Pair := (915,260960849559158401536613423078878547695333196930635547927006865247089657327556475114995900155941363699681600253262210,781284105942684707814466862116971667918414430629619423356698884656763643977817953320263068089323298385677440233004577)
private def root9 : ℕ × Pair := (1228,713239274336353302973927720337458998766573105678383032781355383698089322063685500150155841019143128468402124817520211,605201169155749394632928152441571754499554268761172463412467168307953823956624866100510184314086818503096343957473218)
private def root10 : ℕ × Pair := (1421,418039055605937395815257462473309743129972722828124734436295964881822527779042964086520742915044038192555801346275221,49437802017064654857937166476248474412293222165687729501380650680849371160440176171747621018763435479675266655055315)
private def starts : List (ℕ × Pair) := [root0,root1,root2,root3,root4,root5,root6,root7,root8,root9,root10]
private def L58 : List Stage := []
private def L57 : List Stage := ⟨10^58,15*10^57,(List.range 10).map (powers (10^117) (10^58*0x6892d1cf1f07ce94b506da648b2df1227a79155025f52ec52,1+10^58*0x8ae25fac8ccea83ba7b23be9efe7e7b62da37557ed05689d7))⟩ :: L58
private def L56 : List Stage := ⟨10^57,15*10^56,(List.range 10).map (powers (10^117) (10^57*0x760d621e0275fb4ccc9a65a167e78c9125ff9155025f52ec52,1+10^57*0x64ae6b4edcd4a5fc385829edcbf05a6a8e4937557ed05689d7))⟩ :: L57
private def L55 : List Stage := ⟨10^56,15*10^55,(List.range 10).map (powers (10^117) (10^56*0x1b4abb06a31aa3fd6d0492a25c11057b2d81f9155025f52ec52,1+10^56*0x5464577f4175148777d60b77494cf4a39dfab7557ed05689d7))⟩ :: L56
private def L54 : List Stage := ⟨10^55,15*10^54,(List.range 10).map (powers (10^117) (10^55*0x39b67f73ce7dda4c197601b5696d3c0c9f27bf9155025f52ec52,1+10^55*0x48e10c620b8d06f043de80afa382db6b57d2c77557ed05689d7))⟩ :: L55
private def L53 : List Stage := ⟨10^54,15*10^53,(List.range 10).map (powers (10^117) (10^54*0x269c8c515b977bac6b3ef37260e26f11dda43ff9155025f52ec52,1+10^54*0xbd2dc0e208f55dfe413f8d0dd7a8733998a797d7557ed05689d7))⟩ :: L54
private def L52 : List Stage := ⟨10^53,15*10^52,(List.range 10).map (powers (10^117) (10^53*0xe914ab9b5b672281a7fe5ee4284d950d2e9c47f9155025f52ec52,1+10^53*0x913775f3d233f50177b0114f36779c57f3f0855c7557ed05689d7))⟩ :: L53
private def L51 : List Stage := ⟨10^52,15*10^51,(List.range 10).map (powers (10^117) (10^52*0x26e04ea2f5b06702c217d35c7b723e103d08c57f9155025f52ec52,1+10^52*0xe4ee4340d0ea4dcd94800bd81fc169ccede1e5425f557ed05689d7))⟩ :: L52
private def L50 : List Stage := ⟨10^51,15*10^50,(List.range 10).map (powers (10^117) (10^51*0x8b2a7aea373907be1ad814c1c7ee7a95b8bef1f7f9155025f52ec52,1+10^51*0x8cdf3005190f29f3b45e75f992a33a29d6e201a8d3b557ed05689d7))⟩ :: L51
private def L49 : List Stage := ⟨10^50,15*10^49,(List.range 10).map (powers (10^117) (10^50*0x1bb062bcdd6ed7c6b49c32ca38f85e5ee67427e77f9155025f52ec52,1+10^50*0x94f866de44a9f2f36474386150076e0740962e9ae51557ed05689d7))⟩ :: L50
private def L48 : List Stage := ⟨10^49,15*10^48,(List.range 10).map (powers (10^117) (10^49*0x19782ffd96510699f2f4210a47275a48dc09897877f9155025f52ec52,1+10^49*0x111568a0b65b52900dcf06fe2e0616fa87ab4cba731a0557ed05689d7))⟩ :: L49
private def L47 : List Stage := ⟨10^48,15*10^47,(List.range 10).map (powers (10^117) (10^48*0x54d1188a0b824563c61e0bb46022ed402e1f3ae977f9155025f52ec52,1+10^48*0x465daecec66726d99785d50739828679595d52f4fbec1d57ed05689d7))⟩ :: L48
private def L46 : List Stage := ⟨10^47,15*10^46,(List.range 10).map (powers (10^117) (10^47*0x12e099c46eaae5e475c33760dc2ec0da89d4e6ae3977f9155025f52ec52,1+10^47*0xcdc51585cfe3bd40240c4cba504b8af2f9c207e81099ab957ed05689d7))⟩ :: L47
private def L45 : List Stage := ⟨10^46,15*10^45,(List.range 10).map (powers (10^117) (10^46*0x413e0f722a395ef222bbf6b5bfb34babc1f5d94e8177f9155025f52ec52,1+10^46*0xb491df89a8b3ef32949141a6fa11077e83a87214303e2c2f57ed05689d7))⟩ :: L46
private def L44 : List Stage := ⟨10^45,15*10^44,(List.range 10).map (powers (10^117) (10^45*0x5b031d9ce24eb8e8c67e262a8693b903055d24816f177f9155025f52ec52,1+10^45*0x69105f046087ba2d80f179f262656cfed7694ce45c1c36dee57ed05689d7))⟩ :: L45
private def L43 : List Stage := ⟨10^44,15*10^43,(List.range 10).map (powers (10^117) (10^44*0x20daf4cd9a0a667c8fc1a27e65b8e4e6c7392072012177f9155025f52ec52,1+10^44*0x2da3a5ba4241d3170f7c9fe0dcecafd1d6d96c3d89adea5ae7d7ed05689d7))⟩ :: L44
private def L42 : List Stage := ⟨10^43,15*10^42,(List.range 10).map (powers (10^117) (10^43*0x7b697ea4ec5caaeb459778303217c40768d97a530dc177f9155025f52ec52,1+10^43*0x27d429593411ae9e1d4fb0b94dd9132bcd91025425aba54a5cd97ed05689d7))⟩ :: L43
private def L41 : List Stage := ⟨10^42,15*10^41,(List.range 10).map (powers (10^117) (10^42*0x404fae10e2393573e5ff1d1222dcc7b4db91cfd1d8c0177f9155025f52ec52,1+10^42*0xf10daab6a139af3a77f94eb7da090aafa620b788aa83ec5ad4af7ed05689d7))⟩ :: L42
private def L40 : List Stage := ⟨10^41,15*10^40,(List.range 10).map (powers (10^117) (10^41*0xd8430df1b71463bab88d1ea9d92c276fc888efa493230177f9155025f52ec52,1+10^41*0x66481d1e95e658501eaa9e26737eeb362d27c0517dabdf37613de7ed05689d7))⟩ :: L41
private def L39 : List Stage := ⟨10^40,15*10^39,(List.range 10).map (powers (10^117) (10^40*0x65f3637b61d59d0fc91ba49a3f27685cda5f26c00f8670177f9155025f52ec52,1+10^40*0x931b2e4af79d26b9f2d0c45c06f0c4ef50835eab712a388dc59a2ffed05689d7))⟩ :: L40
private def L38 : List Stage := ⟨10^39,15*10^38,(List.range 10).map (powers (10^117) (10^39*0x2201f6088c1cb4f345cf9c208670ea5da2f901d9cef2bb0177f9155025f52ec52,1+10^39*0x24bdf93bc4cadf6984ccc32c468f07ad0d04078098a3be0039a5ad1bed05689d7))⟩ :: L39
private def L37 : List Stage := ⟨10^38,15*10^37,(List.range 10).map (powers (10^117) (10^38*0x373ce805e4088e75191fe7cb03b21548a82b31c4a4cc4520177f9155025f52ec52,1+10^38*0x4e82909c1adc36ce1f43ab2713a914cce1f05f084ee9225f28fc6e151ed05689d7))⟩ :: L38
private def L36 : List Stage := ⟨10^37,15*10^36,(List.range 10).map (powers (10^117) (10^37*0x32ad44a27e4b7fd14285a8316cc5e3bae4b9cd540762d6f4c177f9155025f52ec52,1+10^37*0x318abe3de2d552ec66b4fb4cbfcedcd5642ae6053cc73e56b79863ccf0ed05689d7))⟩ :: L37
private def L35 : List Stage := ⟨10^36,15*10^35,(List.range 10).map (powers (10^117) (10^36*0x14a26bb2bccd49653e1ada865c8ea06310bbf909dc2c9c242f177f9155025f52ec52,1+10^36*0x188f7d7ccd103957a67dec2e28f8bf095f70083888eeafe16a34c737e1a6d05689d7))⟩ :: L36
private def L34 : List Stage := ⟨10^35,15*10^34,(List.range 10).map (powers (10^117) (10^35*0x11f3f988a306ccb1df9b4c6da684c712cc999509b8a2c0fa1c5d77f9155025f52ec52,1+10^35*0x6511ad6312b5b81703b507ecd3456a779ee85f28c7789d4890744db76382d05689d7))⟩ :: L35
private def L33 : List Stage := ⟨10^34,15*10^33,(List.range 10).map (powers (10^117) (10^34*0x238e73dd6eea6db6a7929c3d421694169eee8a2725293e303cf077f9155025f52ec52,1+10^34*0x2ba20b3264034ec8bdee9e11082c627d267803548b01cedaa405db2a8a18d05689d7))⟩ :: L34
private def L32 : List Stage := ⟨10^33,15*10^32,(List.range 10).map (powers (10^117) (10^33*0x310a67594a21f73d66c1d5393a594e3e198dd4f61c2dd8fed7fd337f9155025f52ec52,1+10^33*0x4e64eec3d91f1f0ffa46bb2a0281b3577ec5d27539f5c9cf7ba8f402e94127d05689d7))⟩ :: L33
private def L31 : List Stage := ⟨10^32,15*10^31,(List.range 10).map (powers (10^117) (10^32*0x8f99129404ba0a7f6fe8bba8a3a6a563ca414d5ce13c1bb3c5ca767f9155025f52ec52,1+10^32*0x2419cfd3f3ecd783a31c9dd43fb5a0649d17b1679590ff02741deb953af86a9505689d7))⟩ :: L32
private def L30 : List Stage := ⟨10^31,15*10^30,(List.range 10).map (powers (10^117) (10^31*0x2e22cda5d53fa5418f060d4f66911cb601f7368444e389ae2c8b87653f9155025f52ec52,1+10^31*0x2e6b9c1f98e9bea2c707d37dc8ee987adbfe0d5c986da0025a8c4fe5d55cf403105689d7))⟩ :: L31
private def L29 : List Stage := ⟨10^30,15*10^29,(List.range 10).map (powers (10^117) (10^30*0x1fa51f00a19b3bee51e927a28b660a4576a828d43895ce0b274df1b346f9155025f52ec52,1+10^30*0xb276593ec10ca3ee153169f8d41b2aef72a7c1688904686765cf0df507217ef2705689d7))⟩ :: L30
private def L28 : List Stage := ⟨10^29,15*10^28,(List.range 10).map (powers (10^117) (10^29*0x90a1c805e28ae7c53567490a58e12db81e588807553623e61553657901b9155025f52ec52,1+10^29*0x255ab620efd70c5b9f9c033dd1aebea9e101811625852e14f0907e3c6454ec00a605689d7))⟩ :: L29
private def L27 : List Stage := ⟨10^28,15*10^27,(List.range 10).map (powers (10^117) (10^28*0x2f7ee06e683b818be96d9bed4c3ec7e6a424246a31616d4018992403afbe9155025f52ec52,1+10^28*0x260f00295bd3c1625efe6787a501d2f4a0910ab010faee7e50076c4c83290679bff85689d7))⟩ :: L28
private def L26 : List Stage := ⟨10^27,15*10^26,(List.range 10).map (powers (10^117) (10^27*0x473b9b391fc22f9078c02f3f7c3dcf99fe2695a6b97c066e39d4ceb82d9055155025f52ec52,1+10^27*0x24c99fd09447a7e4f49198b0918baeeca393785092aff83a5cd012ad336315f3f85545689d7))⟩ :: L27
private def L25 : List Stage := ⟨10^26,15*10^25,(List.range 10).map (powers (10^117) (10^26*0x1a386c3d2b39026dcc25983e79da2510f3ee71baa78d81aad523c87010eb5a8155025f52ec52,1+10^26*0x2a8764fc680bc69eb783efe9fd45672d9f66a55168fa534a2a3537299800fe59b9b2aa5689d7))⟩ :: L26
private def L24 : List Stage := ⟨10^25,15*10^24,(List.range 10).map (powers (10^117) (10^25*0xacb096936e85c6f2bbdea2e04eb44f4309048e920a3d9c3c472e3b31644293ad55025f52ec52,1+10^25*0x41bf5612b063c36cc9a22a7f19881fcea3ee6eb25a4f0ea4dfcd6ee4d5b760ebf91d995689d7))⟩ :: L25
private def L23 : List Stage := ⟨10^24,15*10^23,(List.range 10).map (powers (10^117) (10^24*0x119215820f3ab9abccc0fd576a97df4f1e3dd4c709602d686271758b75e28891b055025f52ec52,1+10^24*0xbb49b73f62e4df2490a63161a75714e80726a66e4227b2544f3d19b0421fe2ea1b2a84ad689d7))⟩ :: L24
private def L22 : List Stage := ⟨10^23,15*10^22,(List.range 10).map (powers (10^117) (10^23*0x130b4f099d80183e42a57f6e6acbd86b55a562390248db071b16b9bb6a9c513824f15025f52ec52,1+10^23*0xc028bd0546780deffe920c95f53c2640f4b01bb8e30affe80eafe0a946e67c1797d8695c9689d7))⟩ :: L23
private def L21 : List Stage := ⟨10^22,15*10^21,(List.range 10).map (powers (10^117) (10^22*0x31a6a677a5f093bcc1c5f78015c0336bf8b51352d812738de74ce26f690b04d37ea45025f52ec52,1+10^22*0x5f77c0918c46e200d4c87f62492f80f6a88204fa9282fc3f1d48947ff4a1b4aceacdc977f689d7))⟩ :: L22
private def L20 : List Stage := ⟨10^21,15*10^20,(List.range 10).map (powers (10^117) (10^21*0x3cfb03c9c9caad2a916e7cb184276310b97606a8e621bd5337c2d475ad7609b1a2b0f1025f52ec52,1+10^21*0x2371440a7e81a9e49952f9d7d9971d4a74f842b8a96e5db88792c72a22b889d8cc5785ecade689d7))⟩ :: L21
private def L19 : List Stage := ⟨10^20,15*10^19,(List.range 10).map (powers (10^117) (10^20*0x2ec9d231fbfbdd9bc79d09f0c672d01fbfbb0607bf8b041ce9c1a16b270eed763479954025f52ec52,1+10^20*0x1a41a512d17e2b6e8846359f0b0b87e9c4f73db8ea728787b246306b4d27685de19f822a3667e89d7))⟩ :: L20
private def L18 : List Stage := ⟨10^19,15*10^18,(List.range 10).map (powers (10^117) (10^19*0x1092d5919dc05f10826c7fc6f44e06498637a68d6ab1d5b6316a1905c663c35386560c4ac25f52ec52,1+10^19*0x151328cf7f6515c49b52161252e07c27e75d5ac9b98383c96ee058bf3be1e5f2b103e72248df5a89d7))⟩ :: L19
private def L17 : List Stage := ⟨10^18,15*10^17,(List.range 10).map (powers (10^117) (10^18*0x19ad8e12c4118781a5cc128570e02634bd83b05213622c691022a05ac2800f20b753a1ebf25f52ec52,1+10^18*0x93dbcbd8a125f062470edb4b8d0b547c52304eda673349565941abf6b262be56e5130b91316b7089d7))⟩ :: L18
private def L16 : List Stage := ⟨10^17,15*10^16,(List.range 10).map (powers (10^117) (10^17*0x118511118731dc8f2958af956deeeccf4345f76b0b6e17e0483086cf96eefda3726cc6cef01e5f52ec52,1+10^17*0x99b11bfa8f37ce791d7c1642dc520319a824c4e70305d3b4a4ffa8ae7f26629985e522cc8a8463f89d7))⟩ :: L17
private def L15 : List Stage := ⟨10^16,15*10^15,(List.range 10).map (powers (10^117) (10^16*0x76026a4b1da9fee2169cb32bb45a319e4a0a0d1b7c30e06ab3b551d841f4232782d519e14ee15f52ec52,1+10^16*0xa4aa2f728e58f8d6ecb63ce76ec2516e5f1be49bfa46e78f5d6c54e54f1db3cf0a89b5eb0bd4dc2109d7))⟩ :: L16
private def L14 : List Stage := ⟨10^15,15*10^14,(List.range 10).map (powers (10^117) (10^15*0x581f0bdc5fc1b2123b65e338a3946f0a036e634d9bad465572f046eaf3fbd53e50a974d1c5f301f52ec52,1+10^15*0x471544863b2d4aafe1671b200f26f7e96d842e31c799107aee28010ec870f2ddad046944cfb2217eac9d7))⟩ :: L15
private def L13 : List Stage := ⟨10^14,15*10^13,(List.range 10).map (powers (10^117) (10^14*0x1522d863cfad5684c8b54134f259007b8cefe7b52b3c021f4f16ea47b1e8a290f1a45fd3d029974f52ec52,1+10^14*0x6ab8032020094683de15de3ed3e388cd87043060d47b27fa84087361596dee2a2b834a6110093c2b229d7))⟩ :: L14
private def L12 : List Stage := ⟨10^13,15*10^12,(List.range 10).map (powers (10^117) (10^13*0xd270c19082e01373bc452d6ba568d242d6eb4282fb07155dbd3f39383c26d8c81c3af23f7f3d88fb52ec52,1+10^13*0xcde4e15e9a9ede52829548fc588c1269f144b5f5416e7363d259d22c12f60493c142b05cc3b441d9c619d7))⟩ :: L13
private def L11 : List Stage := ⟨10^12,15*10^11,(List.range 10).map (powers (10^117) (10^12*0x12944b6dec65ff4c3ef5a02a9f0324f492628f67951d4d9b9562a26cdd4895767260124cb083056a1e52ec52,1+10^12*0x14e704e21b9abb8edb4585c672c8343f4f0153776f1f0b49de08813114d1fc87a9f725d01c50426cc661b1d7))⟩ :: L12
private def L10 : List Stage := ⟨10^11,15*10^10,(List.range 10).map (powers (10^117) (10^11*0x75d42cb84fafafb1f75722e2194aec95284a4d613cfc888ef892976c8772e20db5b0f9b2f795ef92c512ec52,1+10^11*0x7c593a079613aab78680a366238e156ea0334842d2cd5414fe2c0150bef7bc423917e6a5726b47eabf9e0dd7))⟩ :: L11
private def L9 : List Stage := ⟨10^10,15*10^9,(List.range 10).map (powers (10^117) (10^10*0x13303fae45c2da29596f5e178d393b61e14cb82f8776bfd93fb47b0498e6e255d3cd7da0ba93a18beb242ec52,1+10^10*0x8c0d14ed2335bedf4a0c7ec3de19be8681db9c6abd93f7c83b98a43d3424302e140fcc4606f3996e4a248e3d7))⟩ :: L10
private def L8 : List Stage := ⟨10^9,15*10^8,(List.range 10).map (powers (10^117) (10^9*0x4a9dcfe1a9031dec4608ca1d2440650c6b65c898def883643a604c9be0d777882ec53b77d298d28ed0416eec52,1+10^9*0x2a12001ac37f998518668125b225a71cf72da20abe5bdf0fc9106c416f8ec8d5b180d74ade4d4cfa62b03992d7))⟩ :: L9
private def L7 : List Stage := ⟨10^8,15*10^7,(List.range 10).map (powers (10^117) (10^8*0x3382ce4aee36dde388dd94572f59110d51bca5831f50a88690ae1c65eefe39c4d5b6da5849710be0ed6f0f1ec52,1+10^8*0x22aab7e24863c1011bb763adc9ac6b1c824816a1d296e2de0d371e00eaf8399990ba3568ff2cd306ed7307f2457))⟩ :: L8
private def L6 : List Stage := ⟨10^7,15*10^6,(List.range 10).map (powers (10^117) (10^7*0x216fde1566cda5698a103413b6e7adc4f873228cfda87d64f51d0df07833bb6ac8bccb353734f7003e4348f0ac52,1+10^7*0x1d299c694bf521ae827a6f9462027b9b6fe9224326fec8dc80b7e6c7f115f375a5f7c4734a30a60e1963dfb94617))⟩ :: L7
private def L5 : List Stage := ⟨10^6,15*10^5,(List.range 10).map (powers (10^117) (10^6*0xa098da68eae897654c2440bba1cb03357df6dbdedc5cd8cc466e704b6f09f18b3f5ecaf757a1cec9d36d2ae3dc52,1+10^6*0xb3558cc30b6b9404f66b1fc422c98f24906ce0e18df600ca3054f04dc8322e5b3c27d05a6761f4485654a3f42177))⟩ :: L6
private def L4 : List Stage := ⟨10^5,15*10^4,(List.range 10).map (powers (10^117) (10^5*0x7a2c3ad6142f4984cdc2a0f6baafad2421dfff574d00003b91e4f645d1cb3e43edc65c6f7fafa08038dd8f57c8852,1+10^5*0x49b3367804444a3e459918bf18d128f7ebe28612d70e8d2d83115eca29b608f60314fcd0221be193e5a8593186d67))⟩ :: L5
private def L3 : List Stage := ⟨10^4,15*10^3,(List.range 10).map (powers (10^117) (10^4*0x4fa3ab60a1febcbc3473e4e15b42e0acae2339b8b56bf46b898a2a3ddd2ef0d61ed5593d1f8ee1f93159952c2e2b52,1+10^4*0x7e84f0b5270e4285c4c59a6fdb4bc0d5ea20fbf660408e755a8123579f9c1ef1c60eff93794a72785e9d0481b3107f))⟩ :: L4
private def L2 : List Stage := ⟨10^3,15*10^2,(List.range 10).map (powers (10^117) (10^3*0x42c8f9df75e88c787ec22f3f2725de95d3c49b877326e8bba70a4ccbae4aebc3aa5b88be2e10472cdc0358072ca3e12,1+10^3*0x51c6dea96898c442771405ccb803643929e73aaab71d40d089ce72af344f7efc725c091ce6bf2104471e013a018b8bb))⟩ :: L3
private abbrev leaf := terminal 3 58 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 150000000000000000000000000000000000000000000000000000000000 100000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000 1026161611245372657803133519827773930673437323956168354898 9486919194377313671098433240086113034663281338021915822551
private abbrev tree := taskTree 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (termTree 3 58 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 150000000000000000000000000000000000000000000000000000000000 100000000000000000000000000000000000000000000000000000000000 10000000000000000000000000000000000000000000000000000000000 1026161611245372657803133519827773930673437323956168354898 9486919194377313671098433240086113034663281338021915822551) L2 books
private abbrev H0 := Prefix 114 (tree root0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_0 : H0 := addInterval emptyPrefix (11*10^33) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_1 : H0 := addInterval a0_0 (1001*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_2 : H0 := addInterval a0_1 (500000000000000000000000000000000001*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_3 : H0 := addInterval a0_2 (5000000000000001000000000000000000000000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_4 : H0 := addInterval a0_3 (51*10^57) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_5 : H0 := addInterval a0_4 (5917910000000000000000000000000000000000000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_6 : H0 := addInterval a0_5 (591796681*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_7 : H0 := addInterval a0_6 (591796194079*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_8 : H0 := addInterval a0_7 (5917961999817*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_9 : H0 := addInterval a0_8 (591796194079653*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_10 : H0 := addInterval a0_9 (591796194074736023*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_11 : H0 := addInterval a0_10 (9349*10^73) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_12 : H0 := addInterval a0_11 (59179619407423871*10^62) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_13 : H0 := addInterval a0_12 (5917961940747360282727000000000000000000000000000000001*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_14 : H0 := addInterval a0_13 (59179619407965309917*10^61) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_15 : H0 := addInterval a0_14 (591796686761921*10^67) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_16 : H0 := addInterval a0_15 (591796686766*10^71) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_17 : H0 := addInterval a0_16 (59179668676192114*10^67) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_18 : H0 := addInterval a0_17 (59179619456643321334*10^65) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_19 : H0 := addInterval a0_18 (5917961940747360774*10^67) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_20 : H0 := addInterval a0_19 (59179619407473602827220627105*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_21 : H0 := addInterval a0_20 (59179619407473104524415691931*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_22 : H0 := addInterval a0_21 (59129888126970185439057847727*10^60) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_23 : H0 := addInterval a0_22 (59179619993*10^78) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_24 : H0 := addInterval a0_23 (59179619407473602827220627105489*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_25 : H0 := addInterval a0_24 (59179619402490673777967987387162*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_26 : H0 := addInterval a0_25 (59661*10^86) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_27 : H0 := addInterval a0_26 (591796194074736028272206271059278*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_28 : H0 := addInterval a0_27 (5917961442444555257468080092749*10^62) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_29 : H0 := addInterval a0_28 (59179619407965309912399*10^70) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_30 : H0 := addInterval a0_29 (591796194074736028272206271004526283*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_31 : H0 := addInterval a0_30 (93493389049472146545402543009603134*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_32 : H0 := addInterval a0_31 (591796194074736028272206271054848*10^62) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_33 : H0 := addInterval a0_32 (59174636478324359197403*10^73) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_34 : H0 := addInterval a0_33 (591796194074736028272255441768*10^66) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_35 : H0 := addInterval a0_34 (5917961442444*10^84) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_36 : H0 := addInterval a0_35 (591796194074736028277123243994004925339*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_37 : H0 := addInterval a0_36 (5917961442444555257468080092749737695341*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_38 : H0 := addInterval a0_37 (59179619407473602827712324399400492*10^63) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_39 : H0 := addInterval a0_38 (591796144244455*10^84) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_40 : H0 := addInterval a0_39 (5917961940747360282722554417*10^71) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_41 : H0 := addInterval a0_40 (591746364783243591974033591671551*10^67) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_42 : H0 := addInterval a0_41 (59179619407473602827220627105435658*10^65) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_43 : H0 := addInterval a0_42 (5419*10^97) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_44 : H0 := addInterval a0_43 (591796194074736028272206271054304908417157400000000000000000000000000000000000000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_45 : H0 := addInterval a0_44 (59179619998170896891066645477*10^72) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_46 : H0 := addInterval a0_45 (59179619407473602822247598055*10^73) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_47 : H0 := addInterval a0_46 (59179619407473602876499246602482791992736464*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_48 : H0 := addInterval a0_47 (591791112046686765633488993580505971072794*10^61) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_49 : H0 := addInterval a0_48 (5917961940747360282722062715287891254552048580000001*10^51) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_50 : H0 := addInterval a0_49 (596614166915483488*10^85) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_51 : H0 := addInterval a0_50 (591796194074736028272206*10^80) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_52 : H0 := addInterval a0_51 (5917961940747360287649924144624586*10^70) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_53 : H0 := addInterval a0_52 (59174636478324359197403823648*10^76) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_54 : H0 := addInterval a0_53 (59179619407473602827220101638095950691463702893000000001*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_55 : H0 := addInterval a0_54 (59179619456643321334793703465*10^76) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_56 : H0 := addInterval a0_55 (591796194074238715467744441723923478974099137121*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_57 : H0 := addInterval a0_56 (591796194074736028272779605605650741403173968689001*10^55) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_58 : H0 := addInterval a0_57 (59661416691*10^95) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_59 : H0 := addInterval a0_58 (59179619407473602822014133427973992632716194144*10^60) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_60 : H0 := addInterval a0_59 (591796194074736028220649537576461489*10^71) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_61 : H0 := addInterval a0_60 (93493389049472146540272097220254350322*10^69) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_62 : H0 := addInterval a0_61 (5917961940747360230175328242658380181355239337146*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_63 : H0 := addInterval a0_62 (5917961940747360230175377915*10^80) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_64 : H0 := addInterval a0_63 (93493389049472146022556965153825283395471071394129*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_65 : H0 := addInterval a0_64 (59179619407473659170187354703*10^80) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_66 : H0 := addInterval a0_65 (591796194074736591706856575136868404163626752*10^64) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_67 : H0 := addInterval a0_66 (59661416696*10^98) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_68 : H0 := addInterval a0_67 (5917961940747834611300338273531299356218*10^70) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_69 : H0 := addInterval a0_68 (5917961940747834616382366323883357043333*10^70) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_70 : H0 := addInterval a0_69 (59179668671*10^99) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_71 : H0 := addInterval a0_70 (591796194079420624594270133*10^84) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_72 : H0 := addInterval a0_71 (591796194079470454875763133355983129079260142539214440000001*10^51) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_73 : H0 := addInterval a0_72 (59179619407947537184761482384616304758903773646*10^64) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_74 : H0 := addInterval a0_73 (5917911125101256342597*10^90) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_75 : H0 := addInterval a0_74 (5917961945481796738372704399402024184043095178572636*10^60) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_76 : H0 := addInterval a0_75 (591796194548179673837270439995949665*10^76) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_77 : H0 := addInterval a0_76 (54*10^111) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_78 : H0 := addInterval a0_77 (591796142418054757514999153552072455591959259616667558*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_79 : H0 := addInterval a0_78 (5917961424180547575647205397325948111062812177*10^67) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_80 : H0 := addInterval a0_79 (591796142900846*10^98) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_81 : H0 := addInterval a0_80 (59179192484435761835126565329283839568008*10^73) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_82 : H0 := addInterval a0_81 (59179192982733363240468045501126673677237200514432837*10^61) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_83 : H0 := addInterval a0_82 (591791929827333632409508379096114889675322*10^72) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_84 : H0 := addInterval a0_83 (5966198434393202021537064694099497907999562104591446531*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_85 : H0 := addInterval a0_84 (10^114) (by decide +kernel)
private theorem pass0 : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root0]=true := task_ok (checked a0_85.valid)
private abbrev H1 := Prefix 114 (tree root1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a1_0 : H1 := addInterval emptyPrefix (10^114) (by decide +kernel)
private theorem pass1 : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root1]=true := task_ok (checked a1_0.valid)
private abbrev H2 := Prefix 114 (tree root2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a2_0 : H2 := addInterval emptyPrefix (10^114) (by decide +kernel)
private theorem pass2 : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root2]=true := task_ok (checked a2_0.valid)
private abbrev H3 := Prefix 114 (tree root3)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a3_0 : H3 := addInterval emptyPrefix (2585196787417269560841682011679538524*10^77) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a3_1 : H3 := addInterval a3_0 (10^114) (by decide +kernel)
private theorem pass3 : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root3]=true := task_ok (checked a3_1.valid)
private abbrev H4 := Prefix 114 (tree root4)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a4_0 : H4 := addInterval emptyPrefix (10^114) (by decide +kernel)
private theorem pass4 : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root4]=true := task_ok (checked a4_0.valid)
private abbrev H5 := Prefix 114 (tree root5)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_0 : H5 := addInterval emptyPrefix (10^114) (by decide +kernel)
private theorem pass5 : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root5]=true := task_ok (checked a5_0.valid)
private abbrev H6 := Prefix 114 (tree root6)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a6_0 : H6 := addInterval emptyPrefix (10^114) (by decide +kernel)
private theorem pass6 : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root6]=true := task_ok (checked a6_0.valid)
private abbrev H7 := Prefix 114 (tree root7)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a7_0 : H7 := addInterval emptyPrefix (5517731564694311630728266*10^89) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a7_1 : H7 := addInterval a7_0 (55177315646943116841167387946428446611163220659*10^67) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a7_2 : H7 := addInterval a7_1 (551773156469436610763979082201266828493893953*10^69) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a7_3 : H7 := addInterval a7_2 (10^114) (by decide +kernel)
private theorem pass7 : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root7]=true := task_ok (checked a7_3.valid)
private abbrev H8 := Prefix 114 (tree root8)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_0 : H8 := addInterval emptyPrefix (10^114) (by decide +kernel)
private theorem pass8 : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root8]=true := task_ok (checked a8_0.valid)
private abbrev H9 := Prefix 114 (tree root9)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a9_0 : H9 := addInterval emptyPrefix (10^114) (by decide +kernel)
private theorem pass9 : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root9]=true := task_ok (checked a9_0.valid)
private abbrev H10 := Prefix 114 (tree root10)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a10_0 : H10 := addInterval emptyPrefix (10^114) (by decide +kernel)
private theorem pass10 : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root10]=true := task_ok (checked a10_0.valid)
private theorem numerical : casesPassL 3 117 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books starts = true := (passesCons pass0 (passesCons pass1 (passesCons pass2 (passesCons pass3 (passesCons pass4 (passesCons pass5 (passesCons pass6 (passesCons pass7 (passesCons pass8 (passesCons pass9 (passesCons pass10 rfl)))))))))))
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem choices : booksOk 3 books = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem initial : candidates 3 117=starts := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem layers : chain 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 L2 2 (fast 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1500) = true := by decide +kernel
private theorem layerCheck : levels 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 2 56=L2 := by
  have ok := layers
  rw [fast_eq] at ok
  exact chain_ok L2 2 ok
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem seed : fast 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 150000000000000000000000000000000000000000000000000000000000 = cut 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (100000000000000000000000000000000000000000000000000000000000*1026161611245372657803133519827773930673437323956168354898,1+100000000000000000000000000000000000000000000000000000000000*9486919194377313671098433240086113034663281338021915822551) := by decide +kernel
theorem bound {n : ℕ} (hn : 500 ≤ n) (hb : n < 10^105)
    (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => d < 3) < 117 := by
  apply finish_linear (cap:=56) (l:=58) (A:=1026161611245372657803133519827773930673437323956168354898) (V:=9486919194377313671098433240086113034663281338021915822551)
    (by decide) (by decide) ?_ books choices ?_ hn hb hd
  · rw [show 10^117=1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide, show periodStep (2+56)=150000000000000000000000000000000000000000000000000000000000 by decide +kernel,
      show 10^(2+56+1)=100000000000000000000000000000000000000000000000000000000000 by decide]
    exact (fast_eq _ _).symm.trans seed
  · simpa only [show 10^117=1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide, show 10^105=1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide,layerCheck,initial,leaf,
      show periodStep (2+56)=150000000000000000000000000000000000000000000000000000000000 by decide +kernel,
      show 10^(2+56+1)=100000000000000000000000000000000000000000000000000000000000 by decide, show 10^58=10000000000000000000000000000000000000000000000000000000000 by decide] using numerical
end LowThree


namespace LowFour
private def books : List (List ℕ) := [[967838862055572973385408705753487481542573114145,967838862055572973385408705753487480814452080640,967838862055572973385407905175944713788467445760,967838862054692729068199222180440327714641018880],[50620486829162572585862101382589379798770197363323151940146887613362799093425656021117018245446062585514882515745,3163486858999813656965325915680929898171161060660452643857603017700994885763989412196999648068976817855870796850,197277576953217725833344611283555490366435181113704886547874223458430304475825727695058923093440962421617328195,11742712913881982061662942043123300861353703011704100424367666804568199836005975969423359386844108646489522180],[81283058789876294528568221876121396354286288324175316735811521636569189760402262330108657480963351735218569508385,81283058789802647831556704817390498332270829964406488184536098242340711964328416026832820656552152373552843063410,307659078343651967155227884915192948099118486901831092791513026512981148272908089912317747017134069560897437810,307659078343372152853522245694399199994116909987617257720756033742395985880834258782534213311882481477384929280],[91579069472765049941438789548613039426682748139969422263946527353414055483527553474141721680194336325974322349345,5603622602503496722604587398190619012581601590591511496316614364173774352303592078980704799000508851077041358930,342887217085300049327252495967822789887949177543678886705458650888772796290157950332958890330295619890517639250,21136883244977314973220856659605080071473843659043307396199272372994608849959100982472967192241261493174140930],[90940265890251079940341480361366538077107627992827483777287454703435235842046349370855207824342477273221132490305,90940265890168613752858645864905431003686236517758021602098525207983190572219272685554657075501132594143110889620,267733854436460490501496092323744671132157606916471722721841631972966277832227037712023013749271519289684263060,267733854436216987979401108574351638366124512286973600025048694477896269629118176995976540998925684441381601280],[1473254338287069228145354392155836451169293796655071132447418699884893386029156845882753319802786903345,1473254338287069228145354392155836450060940419388317769697861185934423304191517774980947617510368215040,1473254338287069228145353173508410460465916775900532582284673264243955112170853789764820895157043855360,1473254338285729311130318321396325180004923390205054115015573832051962098848162129169548778487341383680],[101201048434399289440350559544889135399546239822189611796150411260196859371926146285693135896878937625306125600305,101201048434307600060846618558692246622307499020785597542025203975692475265469490818232712965925460735424529956995,387509526158034920462691470098089502033040246872413243197093677191950649249673148178482045414331055416545378435,387509526157682482601764519934494323250101705388767983378408698097974351606417423534435170683324631616879329280],[100562244851884294165476000831814504902555394460785570285850366129713889589579309133494210393194741071032015169345,6282351408925683474132878964553912933617579726470959656215568010848003482331130947763654899591913375837930392180,382812440992346278862541798775152876728467350508463711239628600035778995417726920632959348566564850478201438375,7045627748334315605883984734882411247459397364134540600314074257754506284915697147089730726251567616276561930],[101804623878172713528586380243166590999163511982899572773537434750092436792832928566421787764282745110151779362385,101804623878080438888634596927607125992818512559038061502519635625609344725681847894095587566608086007289080709285,347584302250843443808959677506641225066079366887053873127422282651935778808992095978187312146468505145332203685,347584302250527317727643382814446761622109307688124325682701358833474635354701341747877498370367834580876001280],[101924399549884955831187628875422788837785702984882744802980729362224473919000323414986807333126033168500997007745,5728095359390005790742251544279873612952276482152158399042357844300350943110539885563357175961416237463149480600,317053248674719532235318744165841226204096467559290839388494352552741046944992747505554340755912415090644615320,16439798079429648517441899351364190457579538011473747572145679826180915298868822160139338531648720462961180680]]
private def root0 : ℕ × Pair := (0,0,1)
private def root1 : ℕ × Pair := (79,14472334024676221,8944394323791464)
private def root2 : ℕ × Pair := (113,184551825793033096366333,114059301025943970552219)
private def root3 : ℕ × Pair := (117,1264937032042997393488322,781774079430987230203437)
private def root4 : ℕ × Pair := (150,9969216677189303386214405760200,6161314747715278029583501626149)
private def root5 : ℕ × Pair := (322,8801063578447437644962364569698707634360652047981718378070013667111,5439356428629292972296177350244602806380313370817060034433662955746)
private def root6 : ℕ × Pair := (344,348548520675021628424024078524038024981674935849553053830206986267617333,215414832505658809004682396169711233230800418578767753330908886771798637)
private def root7 : ℕ × Pair := (479,14847061494575945648081290145228607189038829076215134884313127297923138542545712321,98133389068150256767486070420752187588072561774116509929361729683723821683646575039)
private def root8 : ℕ × Pair := (585,632223772064294846693785378138632320496195528151124350259251085346578405507826210,17562873266522821303614932966358812510072427265769282187072202250806671411937176213)
private def root9 : ℕ × Pair := (600,37357555606380008891875277701705731473925618404421867819924194229142447517901959200,6859722438323487946038808981838031799984351367205238184363410615527949660089420401)
private def root10 : ℕ × Pair := (608,14211061821713549190574430476593537913142404461653507749054226716930158470544441221,73685059432185530027885348499714774352234554266527320615132416813854743457103608413)
private def root11 : ℕ × Pair := (705,57068777324159443678590358026859129109599109446646966713225742014317926940054191330,52746766776753741738279860246291162932098104341810018762401600714179499797853539653)
private def root12 : ℕ × Pair := (750,12198979704988704446425834042795269603588522245550271050495783935904220352228801000,47942006061924752830885523311222803138267352580566710331756138759882109079779505749)
private def root13 : ℕ × Pair := (795,92563804744759239172503220823069261664877091466883515638367183321660143831291627330,67330305914891352398829018164037784860890097725341978213033877853138921866971476017)
private def root14 : ℕ × Pair := (842,15653078351800637872570251490507155509441011827371957348905671587089441714682258321,56003864547090946166976647263469574486682681338108571837837914871788356153090875441)
private def root15 : ℕ × Pair := (915,47695333196930635547927006865247089657327556475114995900155941363699681600253262210,67918414430629619423356698884656763643977817953320263068089323298385677440233004577)
private def root16 : ℕ × Pair := (990,96868586425109102723291106570618750075392710633321729992106743321640281356794177320,24878528146156587796158809302833414117781582774618471985790973615457322807493953589)
private def root17 : ℕ × Pair := (1021,4835891067739816451104054196448910313767363259999214876196527034160759045008061321,5536673333924098370444049847927807857283404965545801074911886450810677209450610640)
private def root18 : ℕ × Pair := (1222,57836431378302535456607039572026816018665428571946697730583021094317239872427815311,18361620648468177762111230118418685134926639258105385667929983612793035472906990146)
private def root19 : ℕ × Pair := (1228,98766573105678383032781355383698089322063685500150155841019143128468402124817520211,54499554268761172463412467168307953823956624866100510184314086818503096343957473218)
private def root20 : ℕ × Pair := (1260,60263296584740517991940493574852889712068198772212910603592977565118194745278274320,75521108007756900760226718781939679486100006853565220909996090221575992411145026841)
private def root21 : ℕ × Pair := (1288,73596527760213985981793310058100904047064574689229401780689742451889848113850664331,43543560563697058811853228599697582897466159330892538099842089291867603917521969058)
private def root22 : ℕ × Pair := (1383,95107506611815709383470310489969100524640948696238316303084546630923078803563484322,92601690078247690051204313145802687577097521030213417223970346369494458261922755241)
private def root23 : ℕ × Pair := (1387,53342603293821617070964491887253565354497306571831833187333772263098768803585687333,70525899991942508252819557761512676728117888149141783357194332631758152934535963448)
private def root24 : ℕ × Pair := (1421,43129972722828124734436295964881822527779042964086520742915044038192555801346275221,74412293222165687729501380650680849371160440176171747621018763435479675266655055315)
private def starts : List (ℕ × Pair) := [root0,root1,root2,root3,root4,root5,root6,root7,root8,root9,root10,root11,root12,root13,root14,root15,root16,root17,root18,root19,root20,root21,root22,root23,root24]
private def L41 : List Stage := []
private def L40 : List Stage := ⟨10^41,15*10^40,(List.range 10).map (powers (10^83) (10^41*0x78d1c133c5ab5fda0cfb343e5025f52ec52,1+10^41*0xa92dd716e36e172c671f32e6a7ed05689d7))⟩ :: L41
private def L39 : List Stage := ⟨10^40,15*10^39,(List.range 10).map (powers (10^83) (10^40*0x1e8294d81cfb16b35ef8faf7ad025f52ec52,1+10^40*0x2a6ddb68ff7bce088b1806ab0ffed05689d7))⟩ :: L40
private def L38 : List Stage := ⟨10^39,15*10^38,(List.range 10).map (powers (10^83) (10^39*0x3421217c2d2e84f8c5e9dc88c05025f52ec52,1+10^39*0x3b50bdeab484329a0b334348051bed05689d7))⟩ :: L39
private def L37 : List Stage := ⟨10^38,15*10^37,(List.range 10).map (powers (10^83) (10^38*0x10b5e6db1e70e0fa09cacdcbe335025f52ec52,1+10^38*0xfb85c995f2dc8357a7b60a261351ed05689d7))⟩ :: L38
private def L36 : List Stage := ⟨10^37,15*10^36,(List.range 10).map (powers (10^83) (10^37*0xf0eb163dc00f1168ded5ee039055025f52ec52,1+10^37*0xe3b2084f871f09490c68eacb30f0ed05689d7))⟩ :: L37
private def L35 : List Stage := ⟨10^36,15*10^35,(List.range 10).map (powers (10^83) (10^36*0x7f2949152cd0094df872eefc0f955025f52ec52,1+10^36*0x1092a3ea1e2834af05cf3ea0fafc61a6d05689d7))⟩ :: L36
private def L34 : List Stage := ⟨10^35,15*10^34,(List.range 10).map (powers (10^83) (10^35*0x2afae3f8bc0db82630d0ebf8740655025f52ec52,1+10^35*0x9d7a839fbca7d50a1aa766d897576382d05689d7))⟩ :: L35
private def L33 : List Stage := ⟨10^34,15*10^33,(List.range 10).map (powers (10^83) (10^34*0xda2470fdca514dfcc7419d23f34755025f52ec52,1+10^34*0x5a17ef1fcf3eb6366f907a28cb4c48a18d05689d7))⟩ :: L34
private def L32 : List Stage := ⟨10^33,15*10^32,(List.range 10).map (powers (10^83) (10^33*0x7b1c3f33058f5285ea7a888d6ebd155025f52ec52,1+10^33*0xcd67cfc9e386ee140d194d72f63994127d05689d7))⟩ :: L33
private def L31 : List Stage := ⟨10^32,15*10^31,(List.range 10).map (powers (10^83) (10^32*0x1a23b267709c75c574f3fc7c6c92c2955025f52ec52,1+10^32*0x86aab74afa0269d4016b270eb90a9f86a9505689d7))⟩ :: L32
private def L30 : List Stage := ⟨10^31,15*10^30,(List.range 10).map (powers (10^83) (10^31*0x44e757552c97f5da58ae7fbd8b2421155025f52ec52,1+10^31*0x2ecf85eadca9eef97869de38032a45cf403105689d7))⟩ :: L31
private def L29 : List Stage := ⟨10^30,15*10^29,(List.range 10).map (powers (10^83) (10^30*0xa4ac1ff0d3b89fabfb8654300b53647155025f52ec52,1+10^30*0x291e6f4f34e849dc4ec9777356ac9e017ef2705689d7))⟩ :: L30
private def L28 : List Stage := ⟨10^29,15*10^28,(List.range 10).map (powers (10^83) (10^29*0x1aff2e6beaa9c802e8ad408870a5ff31155025f52ec52,1+10^29*0x8c1f3679cdc04158b94ab0accd4f1f44ec00a605689d7))⟩ :: L29
private def L27 : List Stage := ⟨10^28,15*10^27,(List.range 10).map (powers (10^83) (10^28*0x4054897efd08051ec8210a4cead151609155025f52ec52,1+10^28*0x18212d4bd1cae65a9a49f9b10f078dd50679bff85689d7))⟩ :: L28
private def L26 : List Stage := ⟨10^27,15*10^26,(List.range 10).map (powers (10^83) (10^27*0x1adbf4d4c68d39211480d46dbdb847c5f5155025f52ec52,1+10^27*0x3febbbab7b7ba13822859614f0580757a5f3f85545689d7))⟩ :: L27
private def L25 : List Stage := ⟨10^26,15*10^25,(List.range 10).map (powers (10^83) (10^26*0x7c2f22890aa503899f1f67f0cb67a25548155025f52ec52,1+10^26*0x1b990ed6a651355fb1b36134633da7fcae59b9b2aa5689d7))⟩ :: L26
private def L24 : List Stage := ⟨10^25,15*10^24,(List.range 10).map (powers (10^83) (10^25*0x11c2b42433a3a57e62317ea773ae91f5b83ad55025f52ec52,1+10^25*0x36c889a226cfa8dcdc1466a177cb1529ccebf91d995689d7))⟩ :: L25
private def L23 : List Stage := ⟨10^24,15*10^23,(List.range 10).map (powers (10^83) (10^24*0x920495758852408a09adf3786d5016bae21b055025f52ec52,1+10^24*0x4e9bfe34c8c8c4bd2add17d1a714603b3bea1b2a84ad689d7))⟩ :: L24
private def L22 : List Stage := ⟨10^23,15*10^22,(List.range 10).map (powers (10^83) (10^23*0x6e45a3cf28baec71aace489b850fb915f4424f15025f52ec52,1+10^23*0x5798c6837febf2fd3c88b71894ee5967363797d8695c9689d7))⟩ :: L23
private def L21 : List Stage := ⟨10^22,15*10^21,(List.range 10).map (powers (10^83) (10^22*0x3defd24d45dc871d420987fcbfb3671e9aed7ea45025f52ec52,1+10^22*0x7c275e6479a00707f87e31d2e7be1b30330ceacdc977f689d7))⟩ :: L22
private def L20 : List Stage := ⟨10^21,15*10^20,(List.range 10).map (powers (10^83) (10^21*0x36bf5b5f74deec8443f5a6bd58f91d160208a2b0f1025f52ec52,1+10^21*0x26d791252027d2010dd8467fa131cd5c95ccc5785ecade689d7))⟩ :: L21
private def L19 : List Stage := ⟨10^20,15*10^19,(List.range 10).map (powers (10^83) (10^20*0x1cd8e924cc5d493ad9ae9fea8da5bcd628712479954025f52ec52,1+10^20*0x211770057695eb1bf2ff4856fbdeec1ee1ce419f822a3667e89d7))⟩ :: L20
private def L18 : List Stage := ⟨10^19,15*10^18,(List.range 10).map (powers (10^83) (10^19*0x574403f365a00166495494e5159da07d32f5560c4ac25f52ec52,1+10^19*0x1202e92a74ec379ae1012e27170082698a207403e72248df5a89d7))⟩ :: L19
private def L17 : List Stage := ⟨10^18,15*10^17,(List.range 10).map (powers (10^83) (10^18*0x33e48dbf50f752ea7c3b4b2fbe0c688ee0a5153a1ebf25f52ec52,1+10^18*0x3e563de24fc82416f7fe06b47a432f53faab11130b91316b7089d7))⟩ :: L18
private def L16 : List Stage := ⟨10^17,15*10^16,(List.range 10).map (powers (10^83) (10^17*0x5d42d668b64e93ab57747725ca524ebfb3c0bf0c6cef01e5f52ec52,1+10^17*0xe6cca86eb69efc618df4df6b14933d496b27e522cc8a8463f89d7))⟩ :: L17
private def L15 : List Stage := ⟨10^16,15*10^15,(List.range 10).map (powers (10^83) (10^16*0x2f328bde4cae51af8248e453b3b46d43edabdaed19e14ee15f52ec52,1+10^16*0x5b3c40d72d3a42da31e1f09f82097898d8d0f221b5eb0bd4dc2109d7))⟩ :: L16
private def L14 : List Stage := ⟨10^15,15*10^14,(List.range 10).map (powers (10^83) (10^15*0x9e0ac12e90e7d8a06ebbda0de869a28c14d30e774d1c5f301f52ec52,1+10^15*0xd25bddeeca3c26bfcf2bf2b55cb1be5d835de4a6944cfb2217eac9d7))⟩ :: L15
private def L13 : List Stage := ⟨10^14,15*10^13,(List.range 10).map (powers (10^83) (10^14*0xaf8bf65a75e6e69307d5a7e5b209ef624650d92ffd3d029974f52ec52,1+10^14*0x1435c4daaf46b8b5157ee0753a20fff9d5ee8003d4a6110093c2b229d7))⟩ :: L14
private def L12 : List Stage := ⟨10^13,15*10^12,(List.range 10).map (powers (10^83) (10^13*0xd7550b7c95362420cb457fd6e6dd2712de89c4f8323f7f3d88fb52ec52,1+10^13*0x15e6cd96343d38bda7033e3179d7769956d074036305cc3b441d9c619d7))⟩ :: L13
private def L11 : List Stage := ⟨10^12,15*10^11,(List.range 10).map (powers (10^83) (10^12*0x7e3e44d6aab3f8c7663e9786eb51fb06ad5f17160ccb083056a1e52ec52,1+10^12*0x57ec10e13d50ab677b5fd8709ded956770c49925ad01c50426cc661b1d7))⟩ :: L12
private def L10 : List Stage := ⟨10^11,15*10^10,(List.range 10).map (powers (10^83) (10^11*0x843c12bb4dd323ccbfda5cb62e127dedf4fdf23bafb2f795ef92c512ec52,1+10^11*0x610ba4e74fc9593948ae704a58562c008b57d82c26a5726b47eabf9e0dd7))⟩ :: L11
private def L9 : List Stage := ⟨10^10,15*10^9,(List.range 10).map (powers (10^83) (10^10*0x499cf5baa05464db733f4532b38070114c58ad2d8a80ba93a18beb242ec52,1+10^10*0x1e5ae01628757b3e25f8f1a05596822573f2873a020606f3996e4a248e3d7))⟩ :: L10
private def L8 : List Stage := ⟨10^9,15*10^8,(List.range 10).map (powers (10^83) (10^9*0x314599a42a2fd19a31524194900ebd50cccef33aefffd298d28ed0416eec52,1+10^9*0x1014984050e3b42fed342fe4ce20d558c0ba983a570ade4d4cfa62b03992d7))⟩ :: L9
private def L7 : List Stage := ⟨10^8,15*10^7,(List.range 10).map (powers (10^83) (10^8*0x1fc7c56d216884e9fa0efcc07569dafb1e1d43e89b02c9710be0ed6f0f1ec52,1+10^8*0x6bfa3438d2d392ee455f7b7cbe202044fb7428d9d4c7f2cd306ed7307f2457))⟩ :: L8
private def L6 : List Stage := ⟨10^7,15*10^6,(List.range 10).map (powers (10^83) (10^7*0x13cee39707e361738f5b5f2c025f2da6f39e8e6adc45e734f7003e4348f0ac52,1+10^7*0x98f3b6291d59d44c864bfd734d6da74aefb41716c153a30a60e1963dfb94617))⟩ :: L7
private def L5 : List Stage := ⟨10^6,15*10^5,(List.range 10).map (powers (10^83) (10^6*0x969f4cc57a25d759db58554daa1bca516604a5c48765f7a1cec9d36d2ae3dc52,1+10^6*0x5ba3000a50342e7812de5ae20a4bcda3c68964b897b50761f4485654a3f42177))⟩ :: L6
private def L4 : List Stage := ⟨10^5,15*10^4,(List.range 10).map (powers (10^83) (10^5*0x6b1dd7367be49246f773aa594a6f763f7a4c5d77584cd7afa08038dd8f57c8852,1+10^5*0x1c2c3c8878c0fcd4f818fd05ad68c3eb078e8efc9503e21be193e5a8593186d67))⟩ :: L5
private def L3 : List Stage := ⟨10^4,15*10^3,(List.range 10).map (powers (10^83) (10^4*0xe64291bc6c3de3bff7575ff8c80f4b35c93dbd88b63f00ee1f93159952c2e2b52,1+10^4*0x28f23900a74984db1db89b50190b5d7773f509406bd4774a72785e9d0481b3107f))⟩ :: L4
private def L2 : List Stage := ⟨10^3,15*10^2,(List.range 10).map (powers (10^83) (10^3*0x23420800020a4a074ae27e7b16819b8d8cc766713b1321d0472cdc0358072ca3e12,1+10^3*0x30f768fde079fa8527cbd5ced9c32fb6335afe226f36193f2104471e013a018b8bb))⟩ :: L3
private abbrev leaf := terminal 4 41 100000000000000000000000000000000000000000000000000000000000000000000000 1500000000000000000000000000000000000000000 1000000000000000000000000000000000000000000 100000000000000000000000000000000000000000 57803133519827773930673437323956168354898 71098433240086113034663281338021915822551
private abbrev tree := taskTree 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 (termTree 4 41 100000000000000000000000000000000000000000000000000000000000000000000000 1500000000000000000000000000000000000000000 1000000000000000000000000000000000000000000 100000000000000000000000000000000000000000 57803133519827773930673437323956168354898 71098433240086113034663281338021915822551) L2 books
private abbrev H0 := Prefix 80 (tree root0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_0 : H0 := addInterval emptyPrefix (1000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_1 : H0 := addInterval a0_0 (1000001000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_2 : H0 := addInterval a0_1 1000000100000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_3 : H0 := addInterval a0_2 (101001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_4 : H0 := addInterval a0_3 (1010000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_5 : H0 := addInterval a0_4 (10000001000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_6 : H0 := addInterval a0_5 100000000000000000001000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_7 : H0 := addInterval a0_6 (100000001*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_8 : H0 := addInterval a0_7 (101*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_9 : H0 := addInterval a0_8 (10000000000000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_10 : H0 := addInterval a0_9 (1000000000000000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_11 : H0 := addInterval a0_10 (10000000000000000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_12 : H0 := addInterval a0_11 (100000000000000000001000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_13 : H0 := addInterval a0_12 (10000000000000000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_14 : H0 := addInterval a0_13 (10000000000000000000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_15 : H0 := addInterval a0_14 (2*10^38) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_16 : H0 := addInterval a0_15 (10001*10^35) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_17 : H0 := addInterval a0_16 (100000000011*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_18 : H0 := addInterval a0_17 500000000000000000000000000000010000000101 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_19 : H0 := addInterval a0_18 (500000000000000000000000010000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_20 : H0 := addInterval a0_19 (50000000000000000000002*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_21 : H0 := addInterval a0_20 (5000000000000000000100001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_22 : H0 := addInterval a0_21 (50000000000000000100100000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_23 : H0 := addInterval a0_22 (500000000000000100001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_24 : H0 := addInterval a0_23 (500000000000010000000000000100000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_25 : H0 := addInterval a0_24 (5000000000001001*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_26 : H0 := addInterval a0_25 (50000000001000000000000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_27 : H0 := addInterval a0_26 (500000000100000000000010000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_28 : H0 := addInterval a0_27 (5000000010000000010000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_29 : H0 := addInterval a0_28 (5000000100000010000001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_30 : H0 := addInterval a0_29 500000100000100000000000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_31 : H0 := addInterval a0_30 (50000100000010000000000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_32 : H0 := addInterval a0_31 (500010000000010000000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_33 : H0 := addInterval a0_32 500100000000000100000000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_34 : H0 := addInterval a0_33 (50100000000000000001*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_35 : H0 := addInterval a0_34 510000000000000000000000000100000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_36 : H0 := addInterval a0_35 (511000000000000000000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_37 : H0 := addInterval a0_36 (54000000001001*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_38 : H0 := addInterval a0_37 (59000000000000001000000000000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_39 : H0 := addInterval a0_38 (591*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_40 : H0 := addInterval a0_39 (59100001*10^36) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_41 : H0 := addInterval a0_40 59600000000001000000000000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_42 : H0 := addInterval a0_41 (5912000000000000000000000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_43 : H0 := addInterval a0_42 (5912001000000000000000000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_44 : H0 := addInterval a0_43 (591700000001*10^33) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_45 : H0 := addInterval a0_44 5912900000000000000000000000000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_46 : H0 := addInterval a0_45 (59174000001*10^35) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_47 : H0 := addInterval a0_46 (59179000000000001*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_48 : H0 := addInterval a0_47 (54196100000000000000000000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_49 : H0 := addInterval a0_48 (591791000000000000001000001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_50 : H0 := addInterval a0_49 (59179600000000000000000000001000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_51 : H0 := addInterval a0_50 (596614*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_52 : H0 := addInterval a0_51 (5917916000000000001*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_53 : H0 := addInterval a0_52 (591796100000100000000000000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_54 : H0 := addInterval a0_53 (591796600000000000100000001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_55 : H0 := addInterval a0_54 (54191603*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_56 : H0 := addInterval a0_55 (59179614000000000000000000000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_57 : H0 := addInterval a0_56 (59179614100000000000001*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_58 : H0 := addInterval a0_57 (5917961900000100000000001*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_59 : H0 := addInterval a0_58 (541966809*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_60 : H0 := addInterval a0_59 (5917961940000000000000000000000000000101*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_61 : H0 := addInterval a0_60 (59179619401*10^39) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_62 : H0 := addInterval a0_61 (5917961990000000100000000001*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_63 : H0 := addInterval a0_62 (4366300954*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_64 : H0 := addInterval a0_63 (59179614420001*10^37) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_65 : H0 := addInterval a0_64 (59179619400000001*10^34) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_66 : H0 := addInterval a0_65 (59179619450000000000001*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_67 : H0 := addInterval a0_66 (5966141664*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_68 : H0 := addInterval a0_67 (5912988817*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_69 : H0 := addInterval a0_68 (591796194020000000000000000000001000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_70 : H0 := addInterval a0_69 5917961940700000000000000000000000000000000000011000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_71 : H0 := addInterval a0_70 (591796194070001*10^37) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_72 : H0 := addInterval a0_71 (93493389044*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_73 : H0 := addInterval a0_72 (591746364783000000000001*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_74 : H0 := addInterval a0_73 (59179619407400000000000000000000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_75 : H0 := addInterval a0_74 (591796194079*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_76 : H0 := addInterval a0_75 (59179619407900001*10^36) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_77 : H0 := addInterval a0_76 (596619083*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_78 : H0 := addInterval a0_77 (5912988812697000000000000000000000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_79 : H0 := addInterval a0_78 (5917961940686*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_80 : H0 := addInterval a0_79 (59179619407420000010000000001*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_81 : H0 := addInterval a0_80 (591796194074700000000001*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_82 : H0 := addInterval a0_81 (59179619998170000000000000000000000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_83 : H0 := addInterval a0_82 (54196182154311*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_84 : H0 := addInterval a0_83 (59179111204613*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_85 : H0 := addInterval a0_84 (59179619407473000000000000000000000000000010000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_86 : H0 := addInterval a0_85 (59179619407473001001*10^35) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_87 : H0 := addInterval a0_86 (5917961940747800000001000000000000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_88 : H0 := addInterval a0_87 (59179668676192*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_89 : H0 := addInterval a0_88 (5419663067*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_90 : H0 := addInterval a0_89 (591746856480438*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_91 : H0 := addInterval a0_90 (591796194074731*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_92 : H0 := addInterval a0_91 (59179619407473100001*10^36) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_93 : H0 := addInterval a0_92 (591796194074736000000000010000000000000000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_94 : H0 := addInterval a0_93 (591796194566487*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_95 : H0 := addInterval a0_94 (9349338904947210000000000000000000000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_96 : H0 := addInterval a0_95 (591298881269701300000000000000000000000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_97 : H0 := addInterval a0_96 (5917961442444550001*10^38) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_98 : H0 := addInterval a0_97 (5917961940747360000000000000000000000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_99 : H0 := addInterval a0_98 (5917961940747360100000000000000000000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_100 : H0 := addInterval a0_99 (591796194074736500000100000000000000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_101 : H0 := addInterval a0_100 591796199981708900000000000000000000000000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_102 : H0 := addInterval a0_101 (9349338904947701*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_103 : H0 := addInterval a0_102 (5912988812697018000000000000000000000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_104 : H0 := addInterval a0_103 (59179614424445059*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_105 : H0 := addInterval a0_104 5917961940747360200000000000000000000000000000001000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_106 : H0 := addInterval a0_105 (5917961940747360200011*10^36) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_107 : H0 := addInterval a0_106 (59179619407473607000000001000000000000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_108 : H0 := addInterval a0_107 (59179619456643321*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_109 : H0 := addInterval a0_108 (59661416691548348000001*10^35) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_110 : H0 := addInterval a0_109 (54196680457121072500000000000000000000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_111 : H0 := addInterval a0_110 (59174636478324359601*10^39) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_112 : H0 := addInterval a0_111 (591796194024906732*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_113 : H0 := addInterval a0_112 (5917961940747360230000000000000000000100000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_114 : H0 := addInterval a0_113 (59179619407473602800000000000000000000000000000002*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_115 : H0 := addInterval a0_114 (591796194074736028001*10^38) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_116 : H0 := addInterval a0_115 (591796194566433262*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_117 : H0 := addInterval a0_116 (59661416691548397*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_118 : H0 := addInterval a0_117 (54196680457121072010000000000000000001*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_119 : H0 := addInterval a0_118 (5917463647832435411*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_120 : H0 := addInterval a0_119 (5917961442449472229*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_121 : H0 := addInterval a0_120 (591796194074736023700000000000000000000000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_122 : H0 := addInterval a0_121 (5917961940747360282000001*10^35) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_123 : H0 := addInterval a0_122 (5917961940747360287000000000001*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_124 : H0 := addInterval a0_123 (5917961940747852974000000000000000001*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_125 : H0 := addInterval a0_124 (5917966862636282875*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_126 : H0 := addInterval a0_125 (93493389049472146540000000000000000000001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_127 : H0 := addInterval a0_126 (585190574114214*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_128 : H0 := addInterval a0_127 (59174636478816056382*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_129 : H0 := addInterval a0_128 (591796193414*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_130 : H0 := addInterval a0_129 (59179619407473602811*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_131 : H0 := addInterval a0_130 (59179619407473602822000001001*10^32) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_132 : H0 := addInterval a0_131 (5917961940747360282700000000001*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_133 : H0 := addInterval a0_132 (591796194074736564*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_134 : H0 := addInterval a0_133 (59179619998170896891000000000000000000000000000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_135 : H0 := addInterval a0_134 (59661908*10^53) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_136 : H0 := addInterval a0_135 (5419668045712107201*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_137 : H0 := addInterval a0_136 (5916311*10^55) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_138 : H0 := addInterval a0_137 (5917911612163067*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_139 : H0 := addInterval a0_138 (59179619407423871546*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_140 : H0 := addInterval a0_139 (59179619407473602827200000000000000000000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_141 : H0 := addInterval a0_140 (591796194074736028272010000000001*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_142 : H0 := addInterval a0_141 (5917961940747360282770000001000000000000001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_143 : H0 := addInterval a0_142 (59179619407478529798100001*10^36) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_144 : H0 := addInterval a0_143 (5917961999817089689150000000000000000001*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_145 : H0 := addInterval a0_144 (596614658612678453296*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_146 : H0 := addInterval a0_145 (54196680407395*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_147 : H0 := addInterval a0_146 (5912988812697018543954*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_148 : H0 := addInterval a0_147 (591791112046686765633400000000000000000001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_149 : H0 := addInterval a0_148 (5917961940249067377791*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_150 : H0 := addInterval a0_149 (591796194074736027612*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_151 : H0 := addInterval a0_150 (5917961940747360282722000000001*10^32) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_152 : H0 := addInterval a0_151 (5917961940747360282727000000000000000100000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_153 : H0 := addInterval a0_152 (59179619407473602876490000000000000000000001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_154 : H0 := addInterval a0_153 (5917961945166039*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_155 : H0 := addInterval a0_154 (5917966867619211920192000000000000000000000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_156 : H0 := addInterval a0_155 (934933890444990184951*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_157 : H0 := addInterval a0_156 5419668045712107201005700000000000000000000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_158 : H0 := addInterval a0_157 (5912988817*10^54) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_159 : H0 := addInterval a0_158 (5917911120466867656334301*10^39) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_160 : H0 := addInterval a0_159 (591796194024906737271*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_161 : H0 := addInterval a0_160 (591796194074736023299*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_162 : H0 := addInterval a0_161 (59179619407473602827220000000000000011*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_163 : H0 := addInterval a0_162 (59179619407473602827225000000000000000000001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_164 : H0 := addInterval a0_163 (591796194074736028272740000001*10^34) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_165 : H0 := addInterval a0_164 (591796194074785297981700000001*10^34) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_166 : H0 := addInterval a0_165 (59179619998170846071775*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_167 : H0 := addInterval a0_166 (59661416691548*10^50) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_168 : H0 := addInterval a0_167 (93493389098642855052975*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_169 : H0 := addInterval a0_168 (54688382*10^57) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_170 : H0 := addInterval a0_169 (591746364733413211481502*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_171 : H0 := addInterval a0_170 (5917911179531*10^52) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_172 : H0 := addInterval a0_171 (591796194024906737779674000000000000000000000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_173 : H0 := addInterval a0_172 (591796194074736023299172*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_174 : H0 := addInterval a0_173 (59179619407473602827220100000000000001*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_175 : H0 := addInterval a0_174 (5917961940747360282722060000000000000000000001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_176 : H0 := addInterval a0_175 (59179619407473602827225000000000000000000000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_177 : H0 := addInterval a0_176 (59179619407473651056119*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_178 : H0 := addInterval a0_177 (5917961945664332138391*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_179 : H0 := addInterval a0_178 (591796686761921192019229000000000000001*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_180 : H0 := addInterval a0_179 (934933392191916430290148*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_181 : H0 := addInterval a0_180 (541966804073907815174*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_182 : H0 := addInterval a0_181 (591298881269208*10^51) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_183 : H0 := addInterval a0_182 (59174636478329276169353*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_184 : H0 := addInterval a0_183 (5917961442444550274430036*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_185 : H0 := addInterval a0_184 (5917961940681309*10^50) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_186 : H0 := addInterval a0_185 (59179619407473602329917760000001*10^34) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_187 : H0 := addInterval a0_186 (5917961940747360282722062000000000000000100001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_188 : H0 := addInterval a0_187 (5917961940747360282722067000000000000000000000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_189 : H0 := addInterval a0_188 (5917961940747360282722067100000000000000000001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_190 : H0 := addInterval a0_189 (5917961940747365100793405*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_191 : H0 := addInterval a0_190 (591796194516603927*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_192 : H0 := addInterval a0_191 (5917966369316406994829268*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_193 : H0 := addInterval a0_192 (5966141669154834884559287000000000000000000000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_194 : H0 := addInterval a0_193 (93493871831*10^55) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_195 : H0 := addInterval a0_194 (541966809498181670847*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_196 : H0 := addInterval a0_195 (591631133*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_197 : H0 := addInterval a0_196 (59179111204668671580310845*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_198 : H0 := addInterval a0_197 (59179614424494722293197288*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_199 : H0 := addInterval a0_198 (59179619407423871546727006*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_200 : H0 := addInterval a0_199 (5917961940747360282224759300000000000000000000000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_201 : H0 := addInterval a0_200 (591796194074736028272206220000000000001000000000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_202 : H0 := addInterval a0_201 (5917961940747360282722062700000000000000000001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_203 : H0 := addInterval a0_202 5917961940747360282722067600000000000000000000000000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_204 : H0 := addInterval a0_203 (59179619407473607744783*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_205 : H0 := addInterval a0_204 (59179619407965309912394368000000000000000000000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_206 : H0 := addInterval a0_205 (59179619998170896891066147*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_207 : H0 := addInterval a0_206 (59661416193245533910339846*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_208 : H0 := addInterval a0_207 (93493389049472146545402045*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_209 : H0 := addInterval a0_208 (54196680457121072*10^51) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_210 : H0 := addInterval a0_209 (591298881269203551*10^50) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_211 : H0 := addInterval a0_210 59174636478324359197403359600000000000000000000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_212 : H0 := addInterval a0_211 (591791117953*10^56) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_213 : H0 := addInterval a0_212 (591796194024901754741620621*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_214 : H0 := addInterval a0_213 (591796194074720512652345744*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_215 : H0 := addInterval a0_214 (591796194074736028266699551*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_216 : H0 := addInterval a0_215 (5917961940747360282722062710000000000001*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_217 : H0 := addInterval a0_216 59179619407473602827220627600000000000000000000100000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_218 : H0 := addInterval a0_217 (591796194074736028272206763001*10^38) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_219 : H0 := addInterval a0_218 (591796194074736077442915773*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_220 : H0 := addInterval a0_219 (591796194079603269832450116*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_221 : H0 := addInterval a0_220 (591796199483405163094303*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_222 : H0 := addInterval a0_221 (59179668676192119201927371*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_223 : H0 := addInterval a0_222 (59661465861267845329105655*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_224 : H0 := addInterval a0_223 (9398508623454782*10^52) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_225 : H0 := addInterval a0_224 (5419668094981811*10^53) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_226 : H0 := addInterval a0_225 (59129888126970677136247*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_227 : H0 := addInterval a0_226 (5917468564809*10^56) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_228 : H0 := addInterval a0_227 (591796144244450547*10^51) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_229 : H0 := addInterval a0_228 (5917961940249067377796798733*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_230 : H0 := addInterval a0_229 (59179619407473104524415691930000000000001*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_231 : H0 := addInterval a0_230 (5917961940747360282722012934*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_232 : H0 := addInterval a0_231 (59179619407473602827220627100000000000001001*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_233 : H0 := addInterval a0_232 591796194074736028272206271500000000000000000001000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_234 : H0 := addInterval a0_233 (59179619407473602827220627690000000000000000000000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_235 : H0 := addInterval a0_234 591796194074736028764992466500000000000000000000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_236 : H0 := addInterval a0_235 (5917961940747852979817037401*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_237 : H0 := addInterval a0_236 (5917961945664332133479323997000000000000000000000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_238 : H0 := addInterval a0_237 (591796636931640694*10^51) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_239 : H0 := addInterval a0_238 (5966141669154834386256477312*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_240 : H0 := addInterval a0_239 (93493389049472146545402543*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_241 : H0 := addInterval a0_240 (541966804073907815179*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_242 : H0 := addInterval a0_241 (59129380913175150275175125767*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_243 : H0 := addInterval a0_242 (59174636428593*10^56) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_244 : H0 := addInterval a0_243 (59179111204668626733067302619*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_245 : H0 := addInterval a0_244 (591796144244455525746808051*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_246 : H0 := addInterval a0_245 (59179619402490673777967982176*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_247 : H0 := addInterval a0_246 (59179619407473104524415696675*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_248 : H0 := addInterval a0_247 (59179619407473602827164565735*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_249 : H0 := addInterval a0_248 (5917961940747360282722062293400000000000000100000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_250 : H0 := addInterval a0_249 5917961940747360282722062293900000000000000000000001000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_251 : H0 := addInterval a0_250 (59179619407473602827220622983*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_252 : H0 := addInterval a0_251 5917961940747360282771232903900000000000000000000000000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_253 : H0 := addInterval a0_252 (591796194074736510079390393180000000000000000001*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_254 : H0 := addInterval a0_253 5917961940796530991239436895700000000000000000000000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_255 : H0 := addInterval a0_254 (5917961999812007651156312*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_256 : H0 := addInterval a0_255 (591796686761921192019224591690000000000000000000000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_257 : H0 := addInterval a0_256 (5966141669154834889476254766*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_258 : H0 := addInterval a0_257 (9349338904947263824264*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_259 : H0 := addInterval a0_258 (541966804571210720100521112755000000000000000000000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_260 : H0 := addInterval a0_259 (59129888126472872624122162*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_261 : H0 := addInterval a0_260 (5917463647832430936717*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_262 : H0 := addInterval a0_261 (59179111204668676065045568*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_263 : H0 := addInterval a0_262 (5917961442444555257468038336*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_264 : H0 := addInterval a0_263 (591796194024906737779674618118*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_265 : H0 := addInterval a0_264 (5917961940747310452441512*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_266 : H0 := addInterval a0_265 (591796194074736028222470725882*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_267 : H0 := addInterval a0_266 (59179619407473602827220101638000000000000000000001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_268 : H0 := addInterval a0_267 59179619407473602827220101638500000000000000000000000000000000100001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_269 : H0 := addInterval a0_268 (59179619407473602827220101638500010000000000001*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_270 : H0 := addInterval a0_269 (5917961940747360282722502850000000000001*10^31) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_271 : H0 := addInterval a0_270 (591796194074736028769815172306*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_272 : H0 := addInterval a0_271 (59179619407478529793192*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_273 : H0 := addInterval a0_272 (591796194561450284297*10^50) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_274 : H0 := addInterval a0_273 (591796199981708968910611463*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_275 : H0 := addInterval a0_274 (591796686761921192501026473651*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_276 : H0 := addInterval a0_275 (59661416691597518*10^54) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_277 : H0 := addInterval a0_276 (93493389049477*10^57) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_278 : H0 := addInterval a0_277 (541966804571210720100057159239000000000000000000001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_279 : H0 := addInterval a0_278 (59129888121*10^61) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_280 : H0 := addInterval a0_279 (5917463642859302*10^56) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_281 : H0 := addInterval a0_280 (59179111204618846282892717899*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_282 : H0 := addInterval a0_281 (5917961442444057944658889065891*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_283 : H0 := addInterval a0_282 (5917961940249062394763483812789*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_284 : H0 := addInterval a0_283 (5917961940742387154677444417239001*10^38) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_285 : H0 := addInterval a0_284 (5917961940747360232996411570591*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_286 : H0 := addInterval a0_285 (59179619407473602827227632971*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_287 : H0 := addInterval a0_286 (5917961940747360282727796051073*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_288 : H0 := addInterval a0_287 (591796194074736028272779605605100000000001*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_289 : H0 := addInterval a0_288 (5917961940747360282727796056056000000000000000001*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_290 : H0 := addInterval a0_289 (59179619407473602827277965437*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_291 : H0 := addInterval a0_290 591796194074736077442498112188200000000000000000000000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_292 : H0 := addInterval a0_291 (5917961940747852979812811062888*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_293 : H0 := addInterval a0_292 (59179619456145023*10^55) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_294 : H0 := addInterval a0_293 (59179619998170896393701288*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_295 : H0 := addInterval a0_294 (5917966867619211920197979773327*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_296 : H0 := addInterval a0_295 (59661416691548348845540792352*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_297 : H0 := addInterval a0_296 (93493389049472146545459158441911*10^40) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_298 : H0 := addInterval a0_297 (5419668*10^66) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_299 : H0 := addInterval a0_298 (58519057*10^65) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_300 : H0 := addInterval a0_299 (591298881269701854830661116*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_301 : H0 := addInterval a0_300 (591746364783243591971641889639*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_302 : H0 := addInterval a0_301 (59179111204668676568082288049183*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_303 : H0 := addInterval a0_302 (59179614424445552579325195131553*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_304 : H0 := addInterval a0_303 (5917961940249067377270724195267*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_305 : H0 := addInterval a0_304 (59179619407472051260078806*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_306 : H0 := addInterval a0_305 (591796194074736023296780207*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_307 : H0 := addInterval a0_306 (59179619407473602822064908894162*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_308 : H0 := addInterval a0_307 (59179619407473602822064953708471000000000000000000100000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_309 : H0 := addInterval a0_308 5917961940747360282206495370847600000000000000000000000000000100000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_310 : H0 := addInterval a0_309 (5917961940747360282206495370847600100000000000000000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_311 : H0 := addInterval a0_310 (591796194074736028225561*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_312 : H0 := addInterval a0_311 (591796194074736028717263793*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_313 : H0 := addInterval a0_312 (59179619407473656919645311929444*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_314 : H0 := addInterval a0_313 (59179619407965309917039699726791*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_315 : H0 := addInterval a0_314 (5917961945664824820148821*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_316 : H0 := addInterval a0_315 (59179663698*10^62) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_317 : H0 := addInterval a0_316 (596614161932*10^61) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_318 : H0 := addInterval a0_317 (596663336634980952*10^55) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_319 : H0 := addInterval a0_318 (9349338909864285*10^57) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_320 : H0 := addInterval a0_319 (541966804571210725313037696891208*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_321 : H0 := addInterval a0_320 (5912983839569958248661463*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_322 : H0 := addInterval a0_321 (591298886186772700877483523677501*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_323 : H0 := addInterval a0_322 (59174636478373529380495519373*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_324 : H0 := addInterval a0_323 (59179111204668676539473958721*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_325 : H0 := addInterval a0_324 (591796144244455520585161105566313*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_326 : H0 := addInterval a0_325 (591796194024906732519923458294*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_327 : H0 := addInterval a0_326 (59179619407467006*10^57) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_328 : H0 := addInterval a0_327 (591796194074736023012559746936363*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_329 : H0 := addInterval a0_328 (59179619407473602301753282426583300000000000000000001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_330 : H0 := addInterval a0_329 59179619407473602301753287409512400000000000000000100000000000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_331 : H0 := addInterval a0_330 (5917961940747360230175328740951290000000000000000000000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_332 : H0 := addInterval a0_331 (59179619407473602301753287409512901*10^39) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_333 : H0 := addInterval a0_332 (591796194074736023017537791067079000000000001*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_334 : H0 := addInterval a0_333 (591796194074736023509239969060955*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_335 : H0 := addInterval a0_334 (59179619407473607228625138156977*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_336 : H0 := addInterval a0_335 (591796194074785292726049258199174*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_337 : H0 := addInterval a0_336 (591796194079653099874251195963*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_338 : H0 := addInterval a0_337 (59179619948340516872963903*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_339 : H0 := addInterval a0_338 (591796686263628282818391483871628*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_340 : H0 := addInterval a0_339 (596614161932455334989281104015299*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_341 : H0 := addInterval a0_340 (596619083986339*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_342 : H0 := addInterval a0_341 (9349338904947706309340761351401*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_343 : H0 := addInterval a0_342 (5419668045712102514506016804*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_344 : H0 := addInterval a0_343 (59014652308868380167306392377*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_345 : H0 := addInterval a0_344 (59129888126970138742567997*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_346 : H0 := addInterval a0_345 (5917463647832430753608190556960891*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_347 : H0 := addInterval a0_346 (5917911120466862490713523599381730000000000000000000000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_348 : H0 := addInterval a0_347 (59179614424445500918941103514504*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_349 : H0 := addInterval a0_348 (5917961940249062112133302301433554*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_350 : H0 := addInterval a0_349 (5917961940742382988401010317*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_351 : H0 := addInterval a0_350 (5917961940747315196777072235913647*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_352 : H0 := addInterval a0_351 (5917961940747365419705920545*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_353 : H0 := addInterval a0_352 (5917961940747365916408*10^53) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_354 : H0 := addInterval a0_353 (5917961940747365917068067458453754*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_355 : H0 := addInterval a0_354 (5917961940747365917068565253065879*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_356 : H0 := addInterval a0_355 (5917961940747365917068565751368639000000000000000000000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_357 : H0 := addInterval a0_356 (5917961940747365917068565751368684000001*10^35) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_358 : H0 := addInterval a0_357 (5917961940747365917068565751368689000000000001*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_359 : H0 := addInterval a0_358 (59179619407473659175*10^55) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_360 : H0 := addInterval a0_359 (5917961940747807883962147966*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_361 : H0 := addInterval a0_360 (5917961940796535636565049311243968*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_362 : H0 := addInterval a0_361 (5917961945664337867706921257099858*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_363 : H0 := addInterval a0_362 (5917961999817084429459*10^53) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_364 : H0 := addInterval a0_363 (5917966867619216664424553284448*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_365 : H0 := addInterval a0_364 (59661416691548395715429177771231141*10^40) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_366 : H0 := addInterval a0_365 (934933890494721932504464556064198*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_367 : H0 := addInterval a0_366 (9831135109912055912769415318144*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_368 : H0 := addInterval a0_367 (54196680457126285511840337028576344*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_369 : H0 := addInterval a0_368 (59129888121997*10^62) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_370 : H0 := addInterval a0_369 (5916311388651*10^63) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_371 : H0 := addInterval a0_370 (5917463647832909896233034367193496*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_372 : H0 := addInterval a0_371 (59179111204663411947998326870755374*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_373 : H0 := addInterval a0_372 (59179614424440396801715156874938*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_374 : H0 := addInterval a0_373 (59179619402495318014072257*10^50) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_375 : H0 := addInterval a0_374 (59179619407428516822500851650243*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_376 : H0 := addInterval a0_375 (59179619407473363135773311125343649*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_377 : H0 := addInterval a0_376 (591796194074783411857125858264724*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_378 : H0 := addInterval a0_377 (591796194074783461633253604288252*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_379 : H0 := addInterval a0_378 (59179619407478346163823663222337363*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_380 : H0 := addInterval a0_379 (5917961940747834616382366323883308300000000000000000001000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_381 : H0 := addInterval a0_380 (59179619407478346163823663238833088000000000000000000000000000000010001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_382 : H0 := addInterval a0_381 (59179619407478346163823663238833088001*10^38) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_383 : H0 := addInterval a0_382 (59179619407478346163823663720630278000000000000000000000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_384 : H0 := addInterval a0_383 (59179619407478346163872833947345479*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_385 : H0 := addInterval a0_384 (591796194074783466555208582036714*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_386 : H0 := addInterval a0_385 (59179619407478838850028638419783*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_387 : H0 := addInterval a0_386 (59179619407960143358897357304174326*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_388 : H0 := addInterval a0_387 (5917961945664806566035175877333*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_389 : H0 := addInterval a0_388 (59179619998175531238561091217268226*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_390 : H0 := addInterval a0_389 (59179668676197843632748494485501325*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_391 : H0 := addInterval a0_390 (596614166915431358381372681125330490000000001*10^31) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_392 : H0 := addInterval a0_391 (9349338904942708670913056835065*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_393 : H0 := addInterval a0_392 (934938718366629718788475556*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_394 : H0 := addInterval a0_393 (541966804576423231997642048641990205*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_395 : H0 := addInterval a0_394 (5912480619730573041284071109*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_396 : H0 := addInterval a0_395 (5912988812645409909*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_397 : H0 := addInterval a0_396 (591746364788977359730199736170780272*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_398 : H0 := addInterval a0_397 (591791112041421154376464356421747*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_399 : H0 := addInterval a0_398 (5917955344084843542*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_400 : H0 := addInterval a0_399 (5917961442496816*10^61) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_401 : H0 := addInterval a0_400 (591796194029640173382768537741316427*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_402 : H0 := addInterval a0_401 (59179619407449732672695532171092*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_403 : H0 := addInterval a0_402 (591796194079420673764989*10^53) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_404 : H0 := addInterval a0_403 (591796194079470454377410597044440246*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_405 : H0 := addInterval a0_404 (591796194079470454869167413494982363*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_406 : H0 := addInterval a0_405 (591796194079470454875713303024660838*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_407 : H0 := addInterval a0_406 (5917961940794704548757631333543335*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_408 : H0 := addInterval a0_407 (591796194079470454875763133355983124000000000000001*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_409 : H0 := addInterval a0_408 (591796194079470454875763133355983129000000000000000000000001000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_410 : H0 := addInterval a0_409 (591796194079470454875763133355983129101*10^38) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_411 : H0 := addInterval a0_410 (5917961940794704548757631825251*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_412 : H0 := addInterval a0_411 (591796194079470459742905792552484*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_413 : H0 := addInterval a0_412 (591796194079470946572958103354285*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_414 : H0 := addInterval a0_413 (5917961940799123217892401873846746*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_415 : H0 := addInterval a0_414 (5917961945612775448627841*10^52) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_416 : H0 := addInterval a0_415 (5917961999864423*10^61) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_417 : H0 := addInterval a0_416 (59179668626836*10^63) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_418 : H0 := addInterval a0_417 (59179668676666591652208*10^54) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_419 : H0 := addInterval a0_418 (596614166910270476017851014090216724*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_420 : H0 := addInterval a0_419 (934933890499491900770015470852558344*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_421 : H0 := addInterval a0_420 (98311351099644*10^63) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_422 : H0 := addInterval a0_421 (5419668040035608056517784020083969486*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_423 : H0 := addInterval a0_422 (591293809605611202549312629*10^51) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_424 : H0 := addInterval a0_423 (591298881733765246523*10^57) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_425 : H0 := addInterval a0_424 (591746364267629282749292306583*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_426 : H0 := addInterval a0_425 (59179111251012563420942*10^55) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_427 : H0 := addInterval a0_426 (591791161789*10^66) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_428 : H0 := addInterval a0_427 (5917961447188881334419646835169527403*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_429 : H0 := addInterval a0_428 (5917961940409668683333173249105280472*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_430 : H0 := addInterval a0_429 (59179619454319664573240151835*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_431 : H0 := addInterval a0_430 (591796194548129843556222730884*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_432 : H0 := addInterval a0_431 (591796194548174690809126399360976172*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_433 : H0 := addInterval a0_432 (59179619454817917553446592553*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_434 : H0 := addInterval a0_433 (5917961945481796733349845954*10^50) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_435 : H0 := addInterval a0_434 (5917961945481796738322973019469870858*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_436 : H0 := addInterval a0_435 (5917961945481796738372704349189936498*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_437 : H0 := addInterval a0_436 (591796194548179673837270439990032748601*10^39) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_438 : H0 := addInterval a0_437 (5917961945481796738372704399900327984000000002*10^32) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_439 : H0 := addInterval a0_438 (5917961945481796738372704399900327989000000000000001000000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_440 : H0 := addInterval a0_439 (5917961945481796738372704399900819686*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_441 : H0 := addInterval a0_440 (591796194548179673837270921797127294*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_442 : H0 := addInterval a0_441 (591796194548179673837762136687225*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_443 : H0 := addInterval a0_442 (5917961945481796787542423849514916488*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_444 : H0 := addInterval a0_443 (591796194548661470524563660586*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_445 : H0 := addInterval a0_444 (591796194597349884093079524581*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_446 : H0 := addInterval a0_445 (591796199465141678967359785617*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_447 : H0 := addInterval a0_446 (59179668624536427987378613753237026670000001*10^34) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_448 : H0 := addInterval a0_447 (59661416649318274711205691*10^52) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_449 : H0 := addInterval a0_448 (93443559706*10^67) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_450 : H0 := addInterval a0_449 (93493389096187588281761659311315005*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_451 : H0 := addInterval a0_450 (54196635830441372473852410057*10^50) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_452 : H0 := addInterval a0_451 (5419668566072755716075313656928*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_453 : H0 := addInterval a0_452 (59129883955022958276*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_454 : H0 := addInterval a0_453 (591298888725916*10^64) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_455 : H0 := addInterval a0_454 (59174631213286475645648890690193*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_456 : H0 := addInterval a0_455 (59179116938942625*10^62) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_457 : H0 := addInterval a0_456 (59179165118666390531235*10^56) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_458 : H0 := addInterval a0_457 (59179614241307172993677729228686732177*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_459 : H0 := addInterval a0_458 (591796142418004927288440061*10^52) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_460 : H0 := addInterval a0_459 (59179614241805425926196763451883977627*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_461 : H0 := addInterval a0_460 (59179614241805474106801583929328373305*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_462 : H0 := addInterval a0_461 (59179614241805475706642767693229713743*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_463 : H0 := addInterval a0_462 (591796142418054757558124814142*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_464 : H0 := addInterval a0_463 (59179614241805475756472003645660449782*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_465 : H0 := addInterval a0_464 (59179614241805475756472053973209651829*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_466 : H0 := addInterval a0_465 (59179614241805475756472053973259481110000000000000000001*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_467 : H0 := addInterval a0_466 (5917961424180547575647205397325948111500000000000000000000000000001001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_468 : H0 := addInterval a0_467 (5917961424180547575647205397325948111501*10^39) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_469 : H0 := addInterval a0_468 (591796142418054757564720539781266237*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_470 : H0 := addInterval a0_469 (591796142418054757564725456753146587*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_471 : H0 := addInterval a0_470 (5917961424180547575696474504837*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_472 : H0 := addInterval a0_471 (59179614241854640497169*10^56) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_473 : H0 := addInterval a0_472 (5917961424672244713344*10^57) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_474 : H0 := addInterval a0_473 (5917961429008414964666*10^57) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_475 : H0 := addInterval a0_474 (591796142959911619489973460327*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_476 : H0 := addInterval a0_475 (591796147335075309236209669430940959*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_477 : H0 := addInterval a0_476 (59179619168776847704288523030946386776*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_478 : H0 := addInterval a0_477 (591796634115291952392205484587031017570000000001*10^31) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_479 : H0 := addInterval a0_478 (59661411488436245521*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_480 : H0 := addInterval a0_479 (5966141197023343350467076*10^54) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_481 : H0 := addInterval a0_480 (934933848000226755651634210822767043220000000000000000000000000000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_482 : H0 := addInterval a0_481 (983113562390713065*10^61) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_483 : H0 := addInterval a0_482 (54196112755175390284436908182935866310300000000000000000000000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_484 : H0 := addInterval a0_483 (590141310072118032571838799148808437*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_485 : H0 := addInterval a0_484 (591293621330246138323385732448641556386*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_486 : H0 := addInterval a0_485 (5917411090771452481*10^61) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_487 : H0 := addInterval a0_486 (591741158*10^71) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_488 : H0 := addInterval a0_487 (591791421629731232422037718588532366*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_489 : H0 := addInterval a0_488 (591791924844352635375241*10^56) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_490 : H0 := addInterval a0_489 (591791924849274632437113759227452*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_491 : H0 := addInterval a0_490 (5917919293290350405906*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_492 : H0 := addInterval a0_491 (59179192982235065648953840943551643263300000000000000000000000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_493 : H0 := addInterval a0_492 (591791929827333134106098940816506216687*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_494 : H0 := addInterval a0_493 (591791929827333632404182157419751043869*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_495 : H0 := addInterval a0_494 (59179192982733363240468040523067673*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_496 : H0 := addInterval a0_495 (591791929827333632404680455011216906918*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_497 : H0 := addInterval a0_496 (591791929827333632404680455011266736761*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_498 : H0 := addInterval a0_497 (5917919298273336324046804550112667367720000010000001*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_499 : H0 := addInterval a0_498 (59179192982733363240468045501126673677700000000001*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_500 : H0 := addInterval a0_499 (591791929827333632404680455016133920009*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_501 : H0 := addInterval a0_500 (591791929827333632404680947703166033985*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_502 : H0 := addInterval a0_501 (59179192982733363240950837904638303053*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_503 : H0 := addInterval a0_502 (591791929827333632453855518*10^53) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_504 : H0 := addInterval a0_503 (5917919298273336373216054310682107397220000000000000000000001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_505 : H0 := addInterval a0_504 (591791929827333681673821215586613780351*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_506 : H0 := addInterval a0_505 (591791929827338559328666894851*10^50) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_507 : H0 := addInterval a0_506 (5917919298273877295*10^61) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_508 : H0 := addInterval a0_507 (5917919298278745040520456319357*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_509 : H0 := addInterval a0_508 (591791929876503877180185913129273*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_510 : H0 := addInterval a0_509 (591791978007573491927250993577729835537*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_511 : H0 := addInterval a0_510 (591796846841419011857450162570435679537*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_512 : H0 := addInterval a0_511 (59661486045345359803180641591161290488*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_513 : H0 := addInterval a0_512 (596619843439320793845119741*10^53) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_514 : H0 := addInterval a0_513 (934938561460844712623446073459*10^50) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_515 : H0 := addInterval a0_514 (93493856195*10^69) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_516 : H0 := addInterval a0_515 (10^80) (by decide +kernel)
private theorem pass0 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root0]=true := task_ok (checked a0_516.valid)
private abbrev H1 := Prefix 80 (tree root1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a1_0 : H1 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass1 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root1]=true := task_ok (checked a1_0.valid)
private abbrev H2 := Prefix 80 (tree root2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a2_0 : H2 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass2 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root2]=true := task_ok (checked a2_0.valid)
private abbrev H3 := Prefix 80 (tree root3)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a3_0 : H3 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass3 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root3]=true := task_ok (checked a3_0.valid)
private abbrev H4 := Prefix 80 (tree root4)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a4_0 : H4 := addInterval emptyPrefix (13459868297445025761203838010139350077*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a4_1 : H4 := addInterval a4_0 (10^80) (by decide +kernel)
private theorem pass4 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root4]=true := task_ok (checked a4_1.valid)
private abbrev H5 := Prefix 80 (tree root5)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_0 : H5 := addInterval emptyPrefix (258512110309159*10^65) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_1 : H5 := addInterval a5_0 (258519600047608204051690420402045529026*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_2 : H5 := addInterval a5_1 (258519671960324198666341749594559*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_3 : H5 := addInterval a5_2 (25851967874104881682925349058029768*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_4 : H5 := addInterval a5_3 (258519678741726956016*10^59) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_5 : H5 := addInterval a5_4 25851967874172695608416820116483426429400000000000000000000000000000000000000200 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_6 : H5 := addInterval a5_5 (25851967874172695608416820116483426429400001000000000001*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_7 : H5 := addInterval a5_6 (2585196787417269560841682011679538524240000000000001*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_8 : H5 := addInterval a5_7 (25851967874172695608416851302468835938*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_9 : H5 := addInterval a5_8 (258519678741726956087599758017725501825*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_10 : H5 := addInterval a5_9 (2585196787417269872701406900854882633*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_11 : H5 := addInterval a5_10 (2585196787417571520695777106730737024*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_12 : H5 := addInterval a5_11 (2585196787729129383740376883560852774260000000000000001*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_13 : H5 := addInterval a5_12 (2585199807327306421593648247636519*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_14 : H5 := addInterval a5_13 (2588216333791456390118136*10^55) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_15 : H5 := addInterval a5_14 (28975270670388357462817025873519*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_16 : H5 := addInterval a5_15 (5652835218762771710106712948023512*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_17 : H5 := addInterval a5_16 (10^80) (by decide +kernel)
private theorem pass5 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root5]=true := task_ok (checked a5_17.valid)
private abbrev H6 := Prefix 80 (tree root6)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a6_0 : H6 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass6 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root6]=true := task_ok (checked a6_0.valid)
private abbrev H7 := Prefix 80 (tree root7)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a7_0 : H7 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass7 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root7]=true := task_ok (checked a7_0.valid)
private abbrev H8 := Prefix 80 (tree root8)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_0 : H8 := addInterval emptyPrefix (93628799205405*10^66) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_1 : H8 := addInterval a8_0 (9362879920545213305119250662580707728*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_2 : H8 := addInterval a8_1 (936287992059729707831059001*10^53) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_3 : H8 := addInterval a8_2 (10^80) (by decide +kernel)
private theorem pass8 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root8]=true := task_ok (checked a8_3.valid)
private abbrev H9 := Prefix 80 (tree root9)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a9_0 : H9 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass9 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root9]=true := task_ok (checked a9_0.valid)
private abbrev H10 := Prefix 80 (tree root10)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a10_0 : H10 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass10 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root10]=true := task_ok (checked a10_0.valid)
private abbrev H11 := Prefix 80 (tree root11)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a11_0 : H11 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass11 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root11]=true := task_ok (checked a11_0.valid)
private abbrev H12 := Prefix 80 (tree root12)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_0 : H12 := addInterval emptyPrefix (1784620490469927814439628035881345*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_1 : H12 := addInterval a12_0 (50729075724428902017862*10^57) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_2 : H12 := addInterval a12_1 (50729510609619176331638805033*10^51) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_3 : H12 := addInterval a12_2 (5512392717422496291513468596041031*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_4 : H12 := addInterval a12_3 (5512392762044915*10^64) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_5 : H12 := addInterval a12_4 (5517296689820259161941796960007521*10^46) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_6 : H12 := addInterval a12_5 (5517731020810641210797637721987*10^49) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_7 : H12 := addInterval a12_6 (55177315102124958994915833866591*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_8 : H12 := addInterval a12_7 (551773151021788916961924315627552005588*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_9 : H12 := addInterval a12_8 (55177315641505368157360176561354*10^48) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_10 : H12 := addInterval a12_9 (55177315646409231181787651175968374*10^45) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_11 : H12 := addInterval a12_10 (5517731564694311140336525*10^55) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_12 : H12 := addInterval a12_11 (551773156469431168411139940317338792*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_13 : H12 := addInterval a12_12 (55177315646943116841167333514563032701*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_14 : H12 := addInterval a12_13 (55177315646943116841167387402643776241900000000000000000000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_15 : H12 := addInterval a12_14 (55177315646943116841167387946428446176700000000000000000000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_16 : H12 := addInterval a12_15 (551773156469431168411673879464284466111000001000000000000000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_17 : H12 := addInterval a12_16 (551773156469431168411673879464284466116000000000001000001*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_18 : H12 := addInterval a12_17 (551773156469431168411673879464284912336*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_19 : H12 := addInterval a12_18 (551773156469431168411673879910400252956*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_20 : H12 := addInterval a12_19 (5517731564694311684161301*10^55) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_21 : H12 := addInterval a12_20 (5517731564694311684661953035272128715*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_22 : H12 := addInterval a12_21 (551773156469431169545620994529904000286*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_23 : H12 := addInterval a12_22 (5517731564694361758881*10^58) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_24 : H12 := addInterval a12_23 (551773156469486136169866437108175*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_25 : H12 := addInterval a12_24 (5517731564699818359935004568410173497*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_26 : H12 := addInterval a12_25 (551773156572936760027009845857327440096*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_27 : H12 := addInterval a12_26 (55177315691565639809641218379903002944*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_28 : H12 := addInterval a12_27 (551773602684761731967724744675349083*10^44) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_29 : H12 := addInterval a12_28 (551778608177957800180028925489979*10^47) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_30 : H12 := addInterval a12_29 (551778608612837131750447303425449151325*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_31 : H12 := addInterval a12_30 (5562353040887291216483763165282088971*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_32 : H12 := addInterval a12_31 (55623585915*10^69) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_33 : H12 := addInterval a12_32 (10^80) (by decide +kernel)
private theorem pass12 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root12]=true := task_ok (checked a12_33.valid)
private abbrev H13 := Prefix 80 (tree root13)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a13_0 : H13 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass13 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root13]=true := task_ok (checked a13_0.valid)
private abbrev H14 := Prefix 80 (tree root14)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a14_0 : H14 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass14 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root14]=true := task_ok (checked a14_0.valid)
private abbrev H15 := Prefix 80 (tree root15)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a15_0 : H15 := addInterval emptyPrefix (6371200794547814968*10^60) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a15_1 : H15 := addInterval a15_0 (63712007945478669488074933741929747984*10^41) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a15_2 : H15 := addInterval a15_1 (637125761087835221173186310739723751*10^43) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a15_3 : H15 := addInterval a15_2 (10^80) (by decide +kernel)
private theorem pass15 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root15]=true := task_ok (checked a15_3.valid)
private abbrev H16 := Prefix 80 (tree root16)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_0 : H16 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass16 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root16]=true := task_ok (checked a16_0.valid)
private abbrev H17 := Prefix 80 (tree root17)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a17_0 : H17 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass17 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root17]=true := task_ok (checked a17_0.valid)
private abbrev H18 := Prefix 80 (tree root18)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a18_0 : H18 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass18 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root18]=true := task_ok (checked a18_0.valid)
private abbrev H19 := Prefix 80 (tree root19)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a19_0 : H19 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass19 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root19]=true := task_ok (checked a19_0.valid)
private abbrev H20 := Prefix 80 (tree root20)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a20_0 : H20 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass20 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root20]=true := task_ok (checked a20_0.valid)
private abbrev H21 := Prefix 80 (tree root21)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_0 : H21 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass21 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root21]=true := task_ok (checked a21_0.valid)
private abbrev H22 := Prefix 80 (tree root22)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a22_0 : H22 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass22 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root22]=true := task_ok (checked a22_0.valid)
private abbrev H23 := Prefix 80 (tree root23)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a23_0 : H23 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass23 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root23]=true := task_ok (checked a23_0.valid)
private abbrev H24 := Prefix 80 (tree root24)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a24_0 : H24 := addInterval emptyPrefix (10^80) (by decide +kernel)
private theorem pass24 : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books [root24]=true := task_ok (checked a24_0.valid)
private theorem numerical : casesPassL 4 83 100000000000000000000000000000000000000000000000000000000000000000000000 leaf L2 books starts = true := (passesCons pass0 (passesCons pass1 (passesCons pass2 (passesCons pass3 (passesCons pass4 (passesCons pass5 (passesCons pass6 (passesCons pass7 (passesCons pass8 (passesCons pass9 (passesCons pass10 (passesCons pass11 (passesCons pass12 (passesCons pass13 (passesCons pass14 (passesCons pass15 (passesCons pass16 (passesCons pass17 (passesCons pass18 (passesCons pass19 (passesCons pass20 (passesCons pass21 (passesCons pass22 (passesCons pass23 (passesCons pass24 rfl)))))))))))))))))))))))))
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem choices : booksOk 4 books = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem initial : candidates 4 83=starts := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem layers : chain 100000000000000000000000000000000000000000000000000000000000000000000000000000000000 L2 2 (fast 100000000000000000000000000000000000000000000000000000000000000000000000000000000000 1500) = true := by decide +kernel
private theorem layerCheck : levels 100000000000000000000000000000000000000000000000000000000000000000000000000000000000 2 39=L2 := by
  have ok := layers
  rw [fast_eq] at ok
  exact chain_ok L2 2 ok
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem seed : fast 100000000000000000000000000000000000000000000000000000000000000000000000000000000000 1500000000000000000000000000000000000000000 = cut 100000000000000000000000000000000000000000000000000000000000000000000000000000000000 (1000000000000000000000000000000000000000000*57803133519827773930673437323956168354898,1+1000000000000000000000000000000000000000000*71098433240086113034663281338021915822551) := by decide +kernel
theorem bound {n : ℕ} (hn : 500 ≤ n) (hb : n < 10^71)
    (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => d < 4) < 83 := by
  apply finish_linear (cap:=39) (l:=41) (A:=57803133519827773930673437323956168354898) (V:=71098433240086113034663281338021915822551)
    (by decide) (by decide) ?_ books choices ?_ hn hb hd
  · rw [show 10^83=100000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide, show periodStep (2+39)=1500000000000000000000000000000000000000000 by decide +kernel,
      show 10^(2+39+1)=1000000000000000000000000000000000000000000 by decide]
    exact (fast_eq _ _).symm.trans seed
  · simpa only [show 10^83=100000000000000000000000000000000000000000000000000000000000000000000000000000000000 by decide, show 10^71=100000000000000000000000000000000000000000000000000000000000000000000000 by decide,layerCheck,initial,leaf,
      show periodStep (2+39)=1500000000000000000000000000000000000000000 by decide +kernel,
      show 10^(2+39+1)=1000000000000000000000000000000000000000000 by decide, show 10^41=100000000000000000000000000000000000000000 by decide] using numerical
end LowFour


namespace LowFive
private def books : List (List ℕ) := [[1064150082643594561339343051470058437419713320177790521525025,1064150082643594561339343051470058437419713320177062400491520,1064150082643594561339343051470058436619135777410036415856640,1064150082643594561339342171225741227936140273023962589429760,1064150082642626722477287478496673028713959832696247948410880],[974105007058138067448355911589812377638247218246278364543131087543362712629332635991070052768396997969209102517025,60881269373310782085871189053632367263138474865845153431544115505105042771652216225800953839982705259587427128370,3804638984097653252639961057405520325676892293937748685778281244330078802220220563274177183355589355194839729475,237202800860409202487076469925746103068257272563206837876268094647783950803751407171292100532648888541680500820,14091255496657951276588345492663925137931473096968921090743764408780919455990717106526020277974820396518604805],[81283058811143480138314642569776348194376837248200486609163418398250297536241619166495925462366785842435573900065,81283058789885626655928160332271380211839897923380777087819123506449136998710964818484252994394725329800685193010,307659078426630791526683399796074827668186445876119996074538290621406182655456881563750084859707025808739567410,307659078343688278934838540386593663498159769389011872371309047740588524247909856043993467226239877430906978435,316126081316294692194463504042859401394614650553013998192538367075597261459253914357395953522049155],[1465983765594569630478521613130009268932796327179202254870088435526270033559062824274821640584078765397738489742625,90376615670384778977174235558266529732074100979410459228784002686253531512057423299929834776426227601541720741970,5641199283827880190237855505972567209856230389344863119984669298859531705640875518375518893948347012223854446930,352281387416286446899978576271587094344165187686061048440933557560007562811169110653879923464149330987113775250,14091255496649407328444665737672129499031242597867913632260002139375720597604823936593259148439459219999031305],[90940265913889792148433881734022375327080131232766465844394522125954093289196277279898980669060533024124961252385,90940265890259863119033187143625346406817476886770774870986279946714881138275678436071554718610654088682650244930,267733854527709856676037371043660074263397975929224991609596370704656843888632788228920656858793013829223618370,267733854436569425840328058737946817179099453871851393446649656547918678165392299499044124704365757298372509810,352437860926950163595178812974941584877793421600962070022408536274122503067583705440072856990908530],[1619860275618069246610498521251654782283985360909704758219595778802610308219085050695197705371931929100407747999025,1619860275618069246610498521251654782283985360908596404842329025439860750705134580613360066301030123398115329310720,1619860275618069246610498521251654781065337934919001381198841240252447562783444112421339402315813996675762004951040,1619860275618069246610497181334639746213225849638540387813145761785178463351252119408016710655218724559092302479360,1619860275616595992272211452023509427891829524458535464422940707670162889519200157309168548526049175780604961095680],[101201048457888651298904334963673830452622020599076107733192474644348082410136011314056615848620048816134991406385,101201048434398740491682327870997959871702479116927442537841645901774181251108272212919092005406545617593475049555,387509526249175351298400782403802751428020343014258239013535603273656634888454542864861084895415937585490470995,387509526157925985123859503683887355986098399917033572472285528389359075789759839078352912269847390133441003685,243502522094983749393032735996694528265589093876830291384724183342415543917741586522758516561674405],[1610242993741619765845443619324602829477291420915646574078513237162699234055617309500464114243788052478939387032625,100637398214534150454130846172541682433594588791790695933305376655563639570938969991144943719314718354970326902595,6244774727600755329805451520081521523368790776390760813690346082568047780324505557053814902909128441714316413555,232505715694929887616446999224161884067443818712593706897852703189856866368900993797824513901098480962960883875,14091255496662223250660175656815361819901998425309934364253329876357021241533072113970270336261243932929687555],[101804623901810295799536779454388839436338906318848208434983553920732716138016222800192611411896724910217175328065,101804623878163381401226441787016607141609902383694112421529825368094073673683226511106152089156650484076392786260,347584302333785956400804536916122373857469191543104792137612025136664726810370712988751834695032981932644280660,347584302250807132029349022035240509667038084399873093547626137196689229707242282533403569747973270000906535060,279814301705639220793748044928776711748767864924778363214594352540940785526071377605435420030533780],[1630804484053655946978304578502666444970752249526050125774597439363198535054856142242950912726313577657175523367025,91663617005736746331178541204379801373417425482360743311583495076412566950612997405996469173536349419341764143495,5086943234292166195067616402555283185446545248874862357121679208450808576234594670371054151217001788583796803975,277128024767528055581586885523650613502274376109788888060100444825846467344494112937230568555119363301635522695,14091255496653679302516495901823566181001767926208926905769567606951822383147178944037509206725882756410114055]]
private def root0 : ℕ × Pair := (0,0,1)
private def root1 : ℕ × Pair := (79,14472334024676221,8944394323791464)
private def root2 : ℕ × Pair := (113,184551825793033096366333,114059301025943970552219)
private def root3 : ℕ × Pair := (117,1264937032042997393488322,781774079430987230203437)
private def root4 : ℕ × Pair := (124,36726740705505779255899443,22698374052006863956975682)
private def root5 : ℕ × Pair := (150,9969216677189303386214405760200,6161314747715278029583501626149)
private def root6 : ℕ × Pair := (285,2448823780908130212788963731840407743629812913410,6841731898333719576864360661213863366454327287613)
private def root7 : ℕ × Pair := (287,1739379460149980002442288124894678853713953114433,9290555679241849789653324393054271110084140201023)
private def root8 : ℕ × Pair := (322,4962364569698707634360652047981718378070013667111,2296177350244602806380313370817060034433662955746)
private def root9 : ℕ × Pair := (328,2880158208040021697730983590298819190379481318411,1179803308812675106786783237939047196728424115618)
private def root10 : ℕ × Pair := (330,6940119724892718502248750418536685577487386752440,4059961516852696804517766828237866387107905434029)
private def root11 : ℕ × Pair := (344,4078524038024981674935849553053830206986267617333,2396169711233230800418578767753330908886771798637)
private def root12 : ℕ × Pair := (379,1672639105248126232175323349533708710427892956421,2908519933430818636409166351397897095281987215864)
private def root13 : ℕ × Pair := (420,9023407208374441801919604845563638678145849451440,8577397657624573049761120640548215334513341070281)
private def root14 : ℕ × Pair := (479,7189038829076215134884313127297923138542545712321,7588072561774116509929361729683723821683646575039)
private def root15 : ℕ × Pair := (537,7198414070984881727501992372613765176393353441442,8300776515962523401661021345087983971670690839477)
private def root16 : ℕ × Pair := (585,2320496195528151124350259251085346578405507826210,2510072427265769282187072202250806671411937176213)
private def root17 : ℕ × Pair := (600,1473925618404421867819924194229142447517901959200,1799984351367205238184363410615527949660089420401)
private def root18 : ℕ × Pair := (608,7913142404461653507749054226716930158470544441221,4352234554266527320615132416813854743457103608413)
private def root19 : ℕ × Pair := (659,6973574870375672987279950484314711352996717126441,6900035103434919224134398488960677011059078388679)
private def root20 : ℕ × Pair := (705,9109599109446646966713225742014317926940054191330,2932098104341810018762401600714179499797853539653)
private def root21 : ℕ × Pair := (750,9603588522245550271050495783935904220352228801000,3138267352580566710331756138759882109079779505749)
private def root22 : ℕ × Pair := (782,2845091598773454671712019141462308083298359576441,5360795469329933357425781763313439968842702709481)
private def root23 : ℕ × Pair := (795,1664877091466883515638367183321660143831291627330,4860890097725341978213033877853138921866971476017)
private def root24 : ℕ × Pair := (841,4486682681338108571837837914871788356153090875441,1022758330489263385511067756715301085561591382880)
private def root25 : ℕ × Pair := (842,5509441011827371957348905671587089441714682258321,4486682681338108571837837914871788356153090875441)
private def root26 : ℕ × Pair := (876,8442729902757341091825700790758348602488149084432,2595242473813640691701043259805745267891689561625)
private def root27 : ℕ × Pair := (915,9657327556475114995900155941363699681600253262210,3643977817953320263068089323298385677440233004577)
private def root28 : ℕ × Pair := (963,4275603514186261573277563557017756457031808637442,2202833991516361313407194047833564766337836766081)
private def root29 : ℕ × Pair := (990,75392710633321729992106743321640281356794177320,4117781582774618471985790973615457322807493953589)
private def root30 : ℕ × Pair := (1021,313767363259999214876196527034160759045008061321,7857283404965545801074911886450810677209450610640)
private def root31 : ℕ × Pair := (1050,9984978877398486541422811217041686547085400321400,9373657331212851990485445068045097568158383145549)
private def root32 : ℕ × Pair := (1106,9720773903071109401076293015845385111988923542433,989889762335435610105134025372655189000626651105)
private def root33 : ℕ × Pair := (1121,8236597355800701026432962116714770823449793555421,2860521273835959666174267231175924566479608350715)
private def root34 : ℕ × Pair := (1162,7870064144198712535404096843488949156082121349431,8951233784907640314179868106583934968628863665186)
private def root35 : ℕ × Pair := (1200,5626073248224067794253809132219056382939163918400,5009295781778073579513653790357382166526579640801)
private def root36 : ℕ × Pair := (1208,6481701856957850174416240092952942516989745682421,3268383375820380213007491051246152206567977616813)
private def root37 : ℕ × Pair := (1213,8195531734764702460367375999854301168757853543433,2213659412250391511103673618503169204652661262544)
private def root38 : ℕ × Pair := (1215,8604722881779796431838425618211771542168368349410,409191147015093971471049618357470373410514805977)
private def root39 : ℕ × Pair := (1222,6018665428571946697730583021094317239872427815311,5134926639258105385667929983612793035472906990146)
private def root40 : ℕ × Pair := (1228,9322063685500150155841019143128468402124817520211,3823956624866100510184314086818503096343957473218)
private def root41 : ℕ × Pair := (1260,9712068198772212910603592977565118194745278274320,9486100006853565220909996090221575992411145026841)
private def root42 : ℕ × Pair := (1288,4047064574689229401780689742451889848113850664331,2897466159330892538099842089291867603917521969058)
private def root43 : ℕ × Pair := (1374,6603855792406251543250216297313426926030540507432,1097428599010364806986505535129189474915406928693)
private def root44 : ℕ × Pair := (1383,524640948696238316303084546630923078803563484322,7577097521030213417223970346369494458261922755241)
private def root45 : ℕ × Pair := (1387,5354497306571831833187333772263098768803585687333,6728117888149141783357194332631758152934535963448)
private def root46 : ℕ × Pair := (1421,2527779042964086520742915044038192555801346275221,9371160440176171747621018763435479675266655055315)
private def starts : List (ℕ × Pair) := [root0,root1,root2,root3,root4,root5,root6,root7,root8,root9,root10,root11,root12,root13,root14,root15,root16,root17,root18,root19,root20,root21,root22,root23,root24,root25,root26,root27,root28,root29,root30,root31,root32,root33,root34,root35,root36,root37,root38,root39,root40,root41,root42,root43,root44,root45,root46]
private def L24 : List Stage := []
private def L23 : List Stage := ⟨10^24,15*10^23,(List.range 10).map (powers (10^49) (10^24*0x3405a3be7adb8e552ec52,1+10^24*0x49402b29b2a19c4d689d7))⟩ :: L24
private def L22 : List Stage := ⟨10^23,15*10^22,(List.range 10).map (powers (10^49) (10^23*0x3d276dd673b6b2eb52ec52,1+10^23*0xafd230a1dde4b649689d7))⟩ :: L23
private def L21 : List Stage := ⟨10^22,15*10^21,(List.range 10).map (powers (10^49) (10^22*0x2802e31dfec10772752ec52,1+10^22*0x298467f940888b18ff689d7))⟩ :: L22
private def L20 : List Stage := ⟨10^21,15*10^20,(List.range 10).map (powers (10^49) (10^21*0x191e71da3e9f92217f52ec52,1+10^21*0x14f1d0c2ba62ce440de689d7))⟩ :: L21
private def L19 : List Stage := ⟨10^20,15*10^19,(List.range 10).map (powers (10^49) (10^20*0x59be0e96bae996e39f52ec52,1+10^20*0x342ee9bdec886430267e89d7))⟩ :: L20
private def L18 : List Stage := ⟨10^19,15*10^18,(List.range 10).map (powers (10^49) (10^19*0xa72ae8c0a267a55389f52ec52,1+10^19*0x3454054bfb7d89327df5a89d7))⟩ :: L19
private def L17 : List Stage := ⟨10^18,15*10^17,(List.range 10).map (powers (10^49) (10^18*0x7c0b400f5ca096b274df52ec52,1+10^18*0x42f040bf7428c00efc6b7089d7))⟩ :: L18
private def L16 : List Stage := ⟨10^17,15*10^16,(List.range 10).map (powers (10^49) (10^17*0xfa42fe2f7f6127fd9b5f52ec52,1+10^17*0x3e02ba3c88d707e1062463f89d7))⟩ :: L17
private def L15 : List Stage := ⟨10^16,15*10^15,(List.range 10).map (powers (10^49) (10^16*0xfa42fe2f7f6127fd9b5f52ec52,1+10^16*0x242f9a81057582d81644dc2109d7))⟩ :: L16
private def L14 : List Stage := ⟨10^15,15*10^14,(List.range 10).map (powers (10^49) (10^15*0x1e9d327dba61833e28d381f52ec52,1+10^15*0xf953f3a2b08bacb7055617eac9d7))⟩ :: L15
private def L13 : List Stage := ⟨10^14,15*10^13,(List.range 10).map (powers (10^49) (10^14*0x554ecec9cf1c2c100d2ef4f52ec52,1+10^14*0xa9f9ec17595c8e052fffbc2b229d7))⟩ :: L14
private def L12 : List Stage := ⟨10^13,15*10^12,(List.range 10).map (powers (10^49) (10^13*0x92445764e46eb07ed41968fb52ec52,1+10^13*0x701f2c41aa54ba4d2ce8f1d9c619d7))⟩ :: L13
private def L11 : List Stage := ⟨10^12,15*10^11,(List.range 10).map (powers (10^49) (10^12*0x634d98528bb740edb527c8a1e52ec52,1+10^12*0x3585388f6b9a338bcb9f18cc661b1d7))⟩ :: L12
private def L10 : List Stage := ⟨10^11,15*10^10,(List.range 10).map (powers (10^49) (10^11*0x266e8d4d17bfa07f117a7052c512ec52,1+10^11*0xe74079cfd6bcf46a9350a2abf9e0dd7))⟩ :: L11
private def L9 : List Stage := ⟨10^10,15*10^9,(List.range 10).map (powers (10^49) (10^10*0x26ddfe10429379457fd3dbcbeb242ec52,1+10^10*0x19d31224d835b03c13f5701e4a248e3d7))⟩ :: L10
private def L8 : List Stage := ⟨10^9,15*10^8,(List.range 10).map (powers (10^49) (10^9*0xe349def691ce09feb1f1c0d0416eec52,1+10^9*0x18035ee37749412d20f4bb3862b03992d7))⟩ :: L9
private def L7 : List Stage := ⟨10^8,15*10^7,(List.range 10).map (powers (10^49) (10^8*0x3c905f68ea3a539d604d76ead6f0f1ec52,1+10^8*0xb71b5af4dab3491260ea1334d7307f2457))⟩ :: L8
private def L6 : List Stage := ⟨10^7,15*10^6,(List.range 10).map (powers (10^49) (10^7*0xa8530e95b5335908c02f5fc7e4348f0ac52,1+10^7*0x77d6bcdb58c2f0127394b3b2163dfb94617))⟩ :: L7
private def L5 : List Stage := ⟨10^6,15*10^5,(List.range 10).map (powers (10^49) (10^6*0x1841b336dd49a57b471dfface36d2ae3dc52,1+10^6*0x3323a9acb1a066348166394b6654a3f42177))⟩ :: L6
private def L4 : List Stage := ⟨10^5,15*10^4,(List.range 10).map (powers (10^49) (10^5*0x9927f2ad57776fbac1901a0f4dd8f57c8852,1+10^5*0x92a194ef2a42bd30c0f3391daa8593186d67))⟩ :: L5
private def L3 : List Stage := ⟨10^4,15*10^3,(List.range 10).map (powers (10^49) (10^4*0x14fcb6d2ff04bc760e32a5b33239952c2e2b52,1+10^4*0x2ad9b7228fba4d2ee109f65964bd0481b3107f))⟩ :: L4
private def L2 : List Stage := ⟨10^3,15*10^2,(List.range 10).map (powers (10^49) (10^3*0x4503ed6e978a9b8146bf41d769b58072ca3e12,1+10^3*0x657297c5dac8c4645edf4615e8a013a018b8bb))⟩ :: L3
private abbrev leaf := terminal 5 24 10000000000000000000000000000000000000 15000000000000000000000000 10000000000000000000000000 1000000000000000000000000 930673437323956168354898 34663281338021915822551
private abbrev tree := taskTree 5 49 10000000000000000000000000000000000000 (termTree 5 24 10000000000000000000000000000000000000 15000000000000000000000000 10000000000000000000000000 1000000000000000000000000 930673437323956168354898 34663281338021915822551) L2 books
private abbrev H0 := Prefix 46 (tree root0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_0 : H0 := addInterval emptyPrefix 1000010011 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_1 : H0 := addInterval a0_0 (1000102*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_2 : H0 := addInterval a0_1 (11101*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_3 : H0 := addInterval a0_2 (20001001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_4 : H0 := addInterval a0_3 200000000000002 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_5 : H0 := addInterval a0_4 (10100001001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_6 : H0 := addInterval a0_5 10000100000010100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_7 : H0 := addInterval a0_6 (21000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_8 : H0 := addInterval a0_7 (100100000002*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_9 : H0 := addInterval a0_8 1000000000002010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_10 : H0 := addInterval a0_9 (100100000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_11 : H0 := addInterval a0_10 10000000000000010020 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_12 : H0 := addInterval a0_11 (1000010101*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_13 : H0 := addInterval a0_12 11100000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_14 : H0 := addInterval a0_13 100000001000000011000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_15 : H0 := addInterval a0_14 (1001000000011*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_16 : H0 := addInterval a0_15 (20001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_17 : H0 := addInterval a0_16 1000000010100000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_18 : H0 := addInterval a0_17 1001000000000010000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_19 : H0 := addInterval a0_18 (200000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_20 : H0 := addInterval a0_19 (10000000001011*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_21 : H0 := addInterval a0_20 (100001001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_22 : H0 := addInterval a0_21 (1011*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_23 : H0 := addInterval a0_22 (1000000000000000011*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_24 : H0 := addInterval a0_23 (1000000010000000002*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_25 : H0 := addInterval a0_24 (100010000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_26 : H0 := addInterval a0_25 (102000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_27 : H0 := addInterval a0_26 (40000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_28 : H0 := addInterval a0_27 5000000000000000100000200 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_29 : H0 := addInterval a0_28 5000000000000011100010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_30 : H0 := addInterval a0_29 5000000000001000110000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_31 : H0 := addInterval a0_30 5000000000010100000101000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_32 : H0 := addInterval a0_31 (50000000001003*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_33 : H0 := addInterval a0_32 5000000001000100000002000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_34 : H0 := addInterval a0_33 (5000000010000000011*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_35 : H0 := addInterval a0_34 (500000001100001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_36 : H0 := addInterval a0_35 (5000000100001000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_37 : H0 := addInterval a0_36 5000000200000010000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_38 : H0 := addInterval a0_37 (500000100001000101*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_39 : H0 := addInterval a0_38 5000002000000000000010100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_40 : H0 := addInterval a0_39 5000010000002000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_41 : H0 := addInterval a0_40 (5000010101*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_42 : H0 := addInterval a0_41 5000100000000001000020000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_43 : H0 := addInterval a0_42 5000100010000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_44 : H0 := addInterval a0_43 5000110010000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_45 : H0 := addInterval a0_44 (50010000000001001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_46 : H0 := addInterval a0_45 (50010001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_47 : H0 := addInterval a0_46 (5001100000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_48 : H0 := addInterval a0_47 5010000000000010000000200 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_49 : H0 := addInterval a0_48 5010000010000001000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_50 : H0 := addInterval a0_49 (501002*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_51 : H0 := addInterval a0_50 (50200001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_52 : H0 := addInterval a0_51 (51000000000100001001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_53 : H0 := addInterval a0_52 5100001000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_54 : H0 := addInterval a0_53 (510100000000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_55 : H0 := addInterval a0_54 (52000001000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_56 : H0 := addInterval a0_55 (540000000000000000201*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_57 : H0 := addInterval a0_56 54000000001000100000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_58 : H0 := addInterval a0_57 54000010000000100000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_59 : H0 := addInterval a0_58 (540100000000000000101*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_60 : H0 := addInterval a0_59 (59000000000000000002*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_61 : H0 := addInterval a0_60 59000000001000000001001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_62 : H0 := addInterval a0_61 59000010000000000001010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_63 : H0 := addInterval a0_62 (590021*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_64 : H0 := addInterval a0_63 (93000000000000011*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_65 : H0 := addInterval a0_64 (541000000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_66 : H0 := addInterval a0_65 591000000000000000000002001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_67 : H0 := addInterval a0_66 (591000000000101*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_68 : H0 := addInterval a0_67 (5910000011*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_69 : H0 := addInterval a0_68 591001001000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_70 : H0 := addInterval a0_69 (595000000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_71 : H0 := addInterval a0_70 (5960000000001000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_72 : H0 := addInterval a0_71 (5960000010001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_73 : H0 := addInterval a0_72 (59600100000101*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_74 : H0 := addInterval a0_73 (59611000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_75 : H0 := addInterval a0_74 (983*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_76 : H0 := addInterval a0_75 5419000100000000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_77 : H0 := addInterval a0_76 5912000000000000110000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_78 : H0 := addInterval a0_77 5912000000100000000000100001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_79 : H0 := addInterval a0_78 (5912000100000011*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_80 : H0 := addInterval a0_79 5912100000000000000000000011 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_81 : H0 := addInterval a0_80 (59170000000000001000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_82 : H0 := addInterval a0_81 (59170000000110001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_83 : H0 := addInterval a0_82 5917000100000000010000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_84 : H0 := addInterval a0_83 5917011000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_85 : H0 := addInterval a0_84 5966000000000000000000000020 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_86 : H0 := addInterval a0_85 (9349000000000000000002*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_87 : H0 := addInterval a0_86 (541910000000001000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_88 : H0 := addInterval a0_87 (5901900000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_89 : H0 := addInterval a0_88 (59168*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_90 : H0 := addInterval a0_89 (591740000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_91 : H0 := addInterval a0_90 (591740000010000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_92 : H0 := addInterval a0_91 (5917400100000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_93 : H0 := addInterval a0_92 (59174101*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_94 : H0 := addInterval a0_93 (5917900000000001001001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_95 : H0 := addInterval a0_94 59179000001000000000001000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_96 : H0 := addInterval a0_95 59179001000000000001000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_97 : H0 := addInterval a0_96 (591791000010001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_98 : H0 := addInterval a0_97 (596660000001001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_99 : H0 := addInterval a0_98 93498000000001000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_100 : H0 := addInterval a0_99 541961000000000100000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_101 : H0 := addInterval a0_100 (590146*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_102 : H0 := addInterval a0_101 591298001000000000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_103 : H0 := addInterval a0_102 (59174600010000000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_104 : H0 := addInterval a0_103 591791000000000010000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_105 : H0 := addInterval a0_104 (59179100000011*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_106 : H0 := addInterval a0_105 (59179100020000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_107 : H0 := addInterval a0_106 (591791100000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_108 : H0 := addInterval a0_107 (591796000000000001001001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_109 : H0 := addInterval a0_108 (59179600000010001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_110 : H0 := addInterval a0_109 591796000101000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_111 : H0 := addInterval a0_110 (59179610000000000011*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_112 : H0 := addInterval a0_111 596619000000000000000100000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_113 : H0 := addInterval a0_112 934933001000000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_114 : H0 := addInterval a0_113 (4858002*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_115 : H0 := addInterval a0_114 (54196680000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_116 : H0 := addInterval a0_115 5912983000000000000100000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_117 : H0 := addInterval a0_116 (5917457*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_118 : H0 := addInterval a0_117 (59178060001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_119 : H0 := addInterval a0_118 (5917955*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_120 : H0 := addInterval a0_119 5917961000000000100000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_121 : H0 := addInterval a0_120 5917961000001000000100000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_122 : H0 := addInterval a0_121 5917961001000000010000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_123 : H0 := addInterval a0_122 (5917961101*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_124 : H0 := addInterval a0_123 (59179660000000000101*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_125 : H0 := addInterval a0_124 5917966000001000000000001010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_126 : H0 := addInterval a0_125 (5917966001000000000001001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_127 : H0 := addInterval a0_126 (5917966100002*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_128 : H0 := addInterval a0_127 (596614600000000100001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_129 : H0 := addInterval a0_128 (9349333001000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_130 : H0 := addInterval a0_129 (43613278*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_131 : H0 := addInterval a0_130 (54196680001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_132 : H0 := addInterval a0_131 (59113387*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_133 : H0 := addInterval a0_132 (59129888000000001001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_134 : H0 := addInterval a0_133 (591746360000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_135 : H0 := addInterval a0_134 59179111001000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_136 : H0 := addInterval a0_135 59179614000000000000000002010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_137 : H0 := addInterval a0_136 (5917961400000000100000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_138 : H0 := addInterval a0_137 59179614000010000000000010000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_139 : H0 := addInterval a0_138 (5917961401*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_140 : H0 := addInterval a0_139 59179619000000000000000000101000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_141 : H0 := addInterval a0_140 59179619000000000200000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_142 : H0 := addInterval a0_141 (5917961900000200000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_143 : H0 := addInterval a0_142 (591796190011*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_144 : H0 := addInterval a0_143 59179663000000000000000001000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_145 : H0 := addInterval a0_144 (59616508*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_146 : H0 := addInterval a0_145 59661460000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_147 : H0 := addInterval a0_146 (934933840101*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_148 : H0 := addInterval a0_147 (43165795*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_149 : H0 := addInterval a0_148 (5419668040000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_150 : H0 := addInterval a0_149 (585190574*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_151 : H0 := addInterval a0_150 (591298881000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_152 : H0 := addInterval a0_151 (5917463190000000000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_153 : H0 := addInterval a0_152 (5917468511*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_154 : H0 := addInterval a0_153 (5917911170001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_155 : H0 := addInterval a0_154 591796149000000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_156 : H0 := addInterval a0_155 (5917961940000000000000101001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_157 : H0 := addInterval a0_156 (59179619400000001000100001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_158 : H0 := addInterval a0_157 591796194000100000000000000011000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_159 : H0 := addInterval a0_158 (59179619401001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_160 : H0 := addInterval a0_159 (59179619900000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_161 : H0 := addInterval a0_160 591796199000000010000000100010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_162 : H0 := addInterval a0_161 (5917961990000110001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_163 : H0 := addInterval a0_162 (591796199010000010001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_164 : H0 := addInterval a0_163 591796681000000100000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_165 : H0 := addInterval a0_164 596614161000000000000000000000011 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_166 : H0 := addInterval a0_165 (596619038*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_167 : H0 := addInterval a0_166 (9349338900001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_168 : H0 := addInterval a0_167 (98311351*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_169 : H0 := addInterval a0_168 (5419667484*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_170 : H0 := addInterval a0_169 5419668099000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_171 : H0 := addInterval a0_170 (5912983331*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_172 : H0 := addInterval a0_171 (591298881700001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_173 : H0 := addInterval a0_172 (5917463642000010001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_174 : H0 := addInterval a0_173 5917911120000000000000000000000200 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_175 : H0 := addInterval a0_174 (59179116120000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_176 : H0 := addInterval a0_175 (59179614470000000000000101*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_177 : H0 := addInterval a0_176 5917961940000000000000010000001001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_178 : H0 := addInterval a0_177 (59179619400000000100000010001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_179 : H0 := addInterval a0_178 5917961940000020000000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_180 : H0 := addInterval a0_179 5917961940010000100000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_181 : H0 := addInterval a0_180 5917961945000000000000001001000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_182 : H0 := addInterval a0_181 5917961945000000010000000000001010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_183 : H0 := addInterval a0_182 (5917961945000010011*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_184 : H0 := addInterval a0_183 (591796194501000000010000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_185 : H0 := addInterval a0_184 (591796199400000010000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_186 : H0 := addInterval a0_185 5917966862000000000000100000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_187 : H0 := addInterval a0_186 (5966085503*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_188 : H0 := addInterval a0_187 (596614166900001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_189 : H0 := addInterval a0_188 (9349338406000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_190 : H0 := addInterval a0_189 (9349338958*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_191 : H0 := addInterval a0_190 (54141877048*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_192 : H0 := addInterval a0_191 (5419668045200000001001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_193 : H0 := addInterval a0_192 54688387542000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_194 : H0 := addInterval a0_193 (59129872615*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_195 : H0 := addInterval a0_194 (5912988812600100001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_196 : H0 := addInterval a0_195 (5917463647300000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_197 : H0 := addInterval a0_196 (59178063852*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_198 : H0 := addInterval a0_197 59179111209000100000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_199 : H0 := addInterval a0_198 (591796144240000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_200 : H0 := addInterval a0_199 (591796188460000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_201 : H0 := addInterval a0_200 (5917961940200000000001001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_202 : H0 := addInterval a0_201 (591796194020000010000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_203 : H0 := addInterval a0_202 59179619402001000000000000100010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_204 : H0 := addInterval a0_203 59179619402100001000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_205 : H0 := addInterval a0_204 59179619407000000000010000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_206 : H0 := addInterval a0_205 (591796194070000001100001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_207 : H0 := addInterval a0_206 (59179619407001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_208 : H0 := addInterval a0_207 (591796194071000000010001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_209 : H0 := addInterval a0_208 59179619456000001000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_210 : H0 := addInterval a0_209 (591796199980000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_211 : H0 := addInterval a0_210 (591796686710010000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_212 : H0 := addInterval a0_211 (59661416198*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_213 : H0 := addInterval a0_212 59661416696010000000000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_214 : H0 := addInterval a0_213 93493384066000000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_215 : H0 := addInterval a0_214 93493389093000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_216 : H0 := addInterval a0_215 (436630095464*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_217 : H0 := addInterval a0_216 (541966804028*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_218 : H0 := addInterval a0_217 (54196680457600010000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_219 : H0 := addInterval a0_218 (590146572258*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_220 : H0 := addInterval a0_219 (5912988812640000000000001000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_221 : H0 := addInterval a0_220 (591631133882*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_222 : H0 := addInterval a0_221 (591746364783000000011*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_223 : H0 := addInterval a0_222 591780688354000000000000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_224 : H0 := addInterval a0_223 (59179111204600011*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_225 : H0 := addInterval a0_224 (591796144243*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_226 : H0 := addInterval a0_225 (59179614473*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_227 : H0 := addInterval a0_226 (59179619402900000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_228 : H0 := addInterval a0_227 591796194074000000000000100000100100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_229 : H0 := addInterval a0_228 (591796194074000000012*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_230 : H0 := addInterval a0_229 591796194074000100000000010000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_231 : H0 := addInterval a0_230 (5917961940740110000000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_232 : H0 := addInterval a0_231 (591796194079000000000000011*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_233 : H0 := addInterval a0_232 (591796194079000000010002*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_234 : H0 := addInterval a0_233 591796194079000100000000000000100001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_235 : H0 := addInterval a0_234 591796194079010010000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_236 : H0 := addInterval a0_235 (5917961945610001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_237 : H0 := addInterval a0_236 (59179619998100000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_238 : H0 := addInterval a0_237 (591796681783*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_239 : H0 := addInterval a0_238 (5917966867660000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_240 : H0 := addInterval a0_239 596614166910000000000000010000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_241 : H0 := addInterval a0_240 596614658617000000000000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_242 : H0 := addInterval a0_241 (9349338848*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_243 : H0 := addInterval a0_242 (93493389049901000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_244 : H0 := addInterval a0_243 (983162789511*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_245 : H0 := addInterval a0_244 (5419618215436*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_246 : H0 := addInterval a0_245 (5419668045716*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_247 : H0 := addInterval a0_246 (5468838754229000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_248 : H0 := addInterval a0_247 (5912938096239*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_249 : H0 := addInterval a0_248 (59129888126920011*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_250 : H0 := addInterval a0_249 (5917308580738*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_251 : H0 := addInterval a0_250 (5917463647832001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_252 : H0 := addInterval a0_251 (5917806883543*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_253 : H0 := addInterval a0_252 (5917911120466000000010000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_254 : H0 := addInterval a0_253 (591795539325*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_255 : H0 := addInterval a0_254 5917961442449000001000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_256 : H0 := addInterval a0_255 5917961940244000000000001000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_257 : H0 := addInterval a0_256 (5917961940736*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_258 : H0 := addInterval a0_257 5917961940742000000000100000000000011 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_259 : H0 := addInterval a0_258 5917961940742000001000000100000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_260 : H0 := addInterval a0_259 5917961940742001000000010000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_261 : H0 := addInterval a0_260 (5917961940742101*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_262 : H0 := addInterval a0_261 (59179619407470000000000101*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_263 : H0 := addInterval a0_262 (5917961940747000001000000000002*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_264 : H0 := addInterval a0_263 (59179619407470010000000000011*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_265 : H0 := addInterval a0_264 (591796194074710001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_266 : H0 := addInterval a0_265 (5917961940796001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_267 : H0 := addInterval a0_266 5917961945669000000010000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_268 : H0 := addInterval a0_267 (59179619998120100000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_269 : H0 := addInterval a0_268 (5917966862685*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_270 : H0 := addInterval a0_269 5917966867619010000000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_271 : H0 := addInterval a0_270 (5966141669153*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_272 : H0 := addInterval a0_271 (596614166969*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_273 : H0 := addInterval a0_272 (934933392191400000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_274 : H0 := addInterval a0_273 (9349338904947000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_275 : H0 := addInterval a0_274 (9349879*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_276 : H0 := addInterval a0_275 (54146352863813*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_277 : H0 := addInterval a0_276 (54196680407395*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_278 : H0 := addInterval a0_277 (54196680457126000010001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_279 : H0 := addInterval a0_278 (58519052438397*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_280 : H0 := addInterval a0_279 (5912983331*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_281 : H0 := addInterval a0_280 (59129888126970000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_282 : H0 := addInterval a0_281 (59163113886513000000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_283 : H0 := addInterval a0_282 (59174636478324000000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_284 : H0 := addInterval a0_283 (59174636478865*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_285 : H0 := addInterval a0_284 (5917911120466300000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_286 : H0 := addInterval a0_285 (59179111297067*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_287 : H0 := addInterval a0_286 59179614424440000000000000000001000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_288 : H0 := addInterval a0_287 (59179614424937*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_289 : H0 := addInterval a0_288 59179619402490000000000100000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_290 : H0 := addInterval a0_289 (5917961940731800000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_291 : H0 := addInterval a0_290 (59179619407467*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_292 : H0 := addInterval a0_291 (591796194074730000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_293 : H0 := addInterval a0_292 (591796194074730000010000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_294 : H0 := addInterval a0_293 (5917961940747300100000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_295 : H0 := addInterval a0_294 (5917961940747310011*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_296 : H0 := addInterval a0_295 59179619407478000000000010010000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_297 : H0 := addInterval a0_296 (59179619407478000001000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_298 : H0 := addInterval a0_297 (59179619407478001000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_299 : H0 := addInterval a0_298 (5917961940747810000100000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_300 : H0 := addInterval a0_299 (59179619407965000000101*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_301 : H0 := addInterval a0_300 (59179619456648000000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_302 : H0 := addInterval a0_301 (59179619998170000000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_303 : H0 := addInterval a0_302 (59179663195851*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_304 : H0 := addInterval a0_303 (591796686761920000100000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_305 : H0 := addInterval a0_304 (59655800086*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_306 : H0 := addInterval a0_305 (59661416691543000010000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_307 : H0 := addInterval a0_306 (59661908348808*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_308 : H0 := addInterval a0_307 (93493373533*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_309 : H0 := addInterval a0_308 (9349338904947700000000000000101*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_310 : H0 := addInterval a0_309 (93498207011428*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_311 : H0 := addInterval a0_310 (436630095951264*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_312 : H0 := addInterval a0_311 (541961875*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_313 : H0 := addInterval a0_312 (54196680457121001*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_314 : H0 := addInterval a0_313 (541966853741924*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_315 : H0 := addInterval a0_314 (5901465230886880000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_316 : H0 := addInterval a0_315 (591298831439425000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_317 : H0 := addInterval a0_316 591298881269706000000000000000000000020 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_318 : H0 := addInterval a0_317 (591631182*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_319 : H0 := addInterval a0_318 591746364783243000000000000000000010100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_320 : H0 := addInterval a0_319 (59174636478373001*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_321 : H0 := addInterval a0_320 (591791112046133*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_322 : H0 := addInterval a0_321 (5917911120466860001000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_323 : H0 := addInterval a0_322 (59179553440374000000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_324 : H0 := addInterval a0_323 (5917961442444501001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_325 : H0 := addInterval a0_324 (591796149161427*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_326 : H0 := addInterval a0_325 (59179619402490110000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_327 : H0 := addInterval a0_326 591796194074233000000000000000100000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_328 : H0 := addInterval a0_327 (591796194074675000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_329 : H0 := addInterval a0_328 (5917961940747310000000000101*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_330 : H0 := addInterval a0_329 (59179619407473100000100000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_331 : H0 := addInterval a0_330 (591796194074731001000000000002*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_332 : H0 := addInterval a0_331 (59179619407473110001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_333 : H0 := addInterval a0_332 591796194074736000000000010000001000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_334 : H0 := addInterval a0_333 591796194074736000000200000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_335 : H0 := addInterval a0_334 591796194074736001000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_336 : H0 := addInterval a0_335 (591796194074736100000010000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_337 : H0 := addInterval a0_336 (59179619407478500001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_338 : H0 := addInterval a0_337 (5917961940796580000000000100001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_339 : H0 := addInterval a0_338 (5917961945664330100000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_340 : H0 := addInterval a0_339 (5917961999314*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_341 : H0 := addInterval a0_340 591796199981708000001000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_342 : H0 := addInterval a0_341 (5917966867111060000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_343 : H0 := addInterval a0_342 591796686761926000100000000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_344 : H0 := addInterval a0_343 (59661416193245001*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_345 : H0 := addInterval a0_344 596614166915488000000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_346 : H0 := addInterval a0_345 (596619083986388*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_347 : H0 := addInterval a0_346 (934933735338527*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_348 : H0 := addInterval a0_347 (9349338904947260000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_349 : H0 := addInterval a0_348 (934938718366173*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_350 : H0 := addInterval a0_349 (983605217096279*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_351 : H0 := addInterval a0_350 (541916083290717100000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_352 : H0 := addInterval a0_351 (5419668045214898000000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_353 : H0 := addInterval a0_352 (54196680457121071*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_354 : H0 := addInterval a0_353 (5468838754229*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_355 : H0 := addInterval a0_354 (59124806147001*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_356 : H0 := addInterval a0_355 (5912988756531909*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_357 : H0 := addInterval a0_356 (591298881269701800000000000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_358 : H0 := addInterval a0_357 (591631138865131*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_359 : H0 := addInterval a0_358 (5917463647334132*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_360 : H0 := addInterval a0_359 5917463647832435000100000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_361 : H0 := addInterval a0_360 (59178068830405*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_362 : H0 := addInterval a0_361 (591791112046686200000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_363 : H0 := addInterval a0_362 (5917911129706201*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_364 : H0 := addInterval a0_363 (5917960399085379*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_365 : H0 := addInterval a0_364 (5917961442444555000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_366 : H0 := addInterval a0_365 (5917961496*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_367 : H0 := addInterval a0_366 (591796194024906200010000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_368 : H0 := addInterval a0_367 (5917961940731859*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_369 : H0 := addInterval a0_368 (5917961940742387001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_370 : H0 := addInterval a0_369 (5917961940747315000000000001001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_371 : H0 := addInterval a0_370 5917961940747360000000000000200000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_372 : H0 := addInterval a0_371 (591796194074736000000010000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_373 : H0 := addInterval a0_372 (59179619407473600001000001000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_374 : H0 := addInterval a0_373 5917961940747360100000000000000000010100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_375 : H0 := addInterval a0_374 (591796194074736500000000000010001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_376 : H0 := addInterval a0_375 (59179619407473650000000200000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_377 : H0 := addInterval a0_376 5917961940747365000100000000100000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_378 : H0 := addInterval a0_377 (591796194074736502*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_379 : H0 := addInterval a0_378 5917961940747852001000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_380 : H0 := addInterval a0_379 (5917961940796530000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_381 : H0 := addInterval a0_380 (5917961945614502*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_382 : H0 := addInterval a0_381 (5917961945664337001000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_383 : H0 := addInterval a0_382 (59179619998169*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_384 : H0 := addInterval a0_383 (591796199981708910000000000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_385 : H0 := addInterval a0_384 (5917966867160287*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_386 : H0 := addInterval a0_385 (5917966867619216000100001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_387 : H0 := addInterval a0_386 (5966141161941521*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_388 : H0 := addInterval a0_387 (59661416691548340000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_389 : H0 := addInterval a0_388 (5966146088813*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_390 : H0 := addInterval a0_389 (93443559758*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_391 : H0 := addInterval a0_390 (934933890494223600000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_392 : H0 := addInterval a0_391 (9349338904947263*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_393 : H0 := addInterval a0_392 (934982070114238800000000000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_394 : H0 := addInterval a0_393 (436630090486*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_395 : H0 := addInterval a0_394 (541916083290717671*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_396 : H0 := addInterval a0_395 (54196680452148981*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_397 : H0 := addInterval a0_396 (5419668045712102500010000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_398 : H0 := addInterval a0_397 (5419668537419296500000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_399 : H0 := addInterval a0_398 (59014652308360187*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_400 : H0 := addInterval a0_399 (591298383453*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_401 : H0 := addInterval a0_400 (5912988812696*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_402 : H0 := addInterval a0_401 (59129888126970182000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_403 : H0 := addInterval a0_402 (59173085807338259*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_404 : H0 := addInterval a0_403 (5917463647821*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_405 : H0 := addInterval a0_404 (59174636478324351*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_406 : H0 := addInterval a0_405 (59178018015107014*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_407 : H0 := addInterval a0_406 (591791112046686240000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_408 : H0 := addInterval a0_407 (59179111209580613*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_409 : H0 := addInterval a0_408 (59179503610093551*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_410 : H0 := addInterval a0_409 (59179614424445500000000000000100001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_411 : H0 := addInterval a0_410 (59179614424499691*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_412 : H0 := addInterval a0_411 (59179619341417455000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_413 : H0 := addInterval a0_412 (59179619402490626000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_414 : H0 := addInterval a0_413 59179619407423321000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_415 : H0 := addInterval a0_414 (591796194074238291000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_416 : H0 := addInterval a0_415 (59179619407473156*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_417 : H0 := addInterval a0_416 (591796194074736041000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_418 : H0 := addInterval a0_417 59179619407473654000000000000010000010010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_419 : H0 := addInterval a0_418 (5917961940747365400000001000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_420 : H0 := addInterval a0_419 (5917961940747365400002000000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_421 : H0 := addInterval a0_420 (591796194074736540100001000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_422 : H0 := addInterval a0_421 (5917961940747365900000000000000101*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_423 : H0 := addInterval a0_422 59179619407473659000000010000000000010010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_424 : H0 := addInterval a0_423 (591796194074736590000101*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_425 : H0 := addInterval a0_424 (591796194074736590100000002*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_426 : H0 := addInterval a0_425 (591796194074785710000000000000010001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_427 : H0 := addInterval a0_426 (59179619407960373*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_428 : H0 := addInterval a0_427 (591796194079653560001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_429 : H0 := addInterval a0_428 (59179619456643373000001000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_430 : H0 := addInterval a0_429 (59179619490962956*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_431 : H0 := addInterval a0_430 (59179619998170844000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_432 : H0 := addInterval a0_431 (59179619998662546*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_433 : H0 := addInterval a0_432 (59179668676142331001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_434 : H0 := addInterval a0_433 (59179668676192166000010000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_435 : H0 := addInterval a0_434 (59661411116*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_436 : H0 := addInterval a0_435 59661416691548340000000000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_437 : H0 := addInterval a0_436 (59661416691548837*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_438 : H0 := addInterval a0_437 59666333663498043000000000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_439 : H0 := addInterval a0_438 (9349333970198878*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_440 : H0 := addInterval a0_439 93493389049472193000000010000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_441 : H0 := addInterval a0_440 (93493389049964885000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_442 : H0 := addInterval a0_441 (93498798708518801*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_443 : H0 := addInterval a0_442 (43663009546946226*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_444 : H0 := addInterval a0_443 (5419160832907692390001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_445 : H0 := addInterval a0_444 (5419668040739599450000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_446 : H0 := addInterval a0_445 (541966804571262850000100000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_447 : H0 := addInterval a0_446 (541966809493*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_448 : H0 := addInterval a0_447 (58519052433*10^31) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_449 : H0 := addInterval a0_448 (5912480619782656240000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_450 : H0 := addInterval a0_449 (591298831439969359*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_451 : H0 := addInterval a0_450 (591298881269758105*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_452 : H0 := addInterval a0_451 (591298881269758642000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_453 : H0 := addInterval a0_452 (59174138175514*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_454 : H0 := addInterval a0_453 (5917463647776847*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_455 : H0 := addInterval a0_454 (59174636478329093500000002*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_456 : H0 := addInterval a0_455 (59174685643065*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_457 : H0 := addInterval a0_456 (59179111204618*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_458 : H0 := addInterval a0_457 (59179111204663411910000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_459 : H0 := addInterval a0_458 (59179111795365*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_460 : H0 := addInterval a0_459 (591796039908584358*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_461 : H0 := addInterval a0_460 591796144244403968000000000000000000000101 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_462 : H0 := addInterval a0_461 (591796144293622857*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_463 : H0 := addInterval a0_462 (591796193463391*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_464 : H0 := addInterval a0_463 (5917961940249531850000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_465 : H0 := addInterval a0_464 591796194073133894000000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_466 : H0 := addInterval a0_465 591796194074285168000000000000000000110000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_467 : H0 := addInterval a0_466 (591796194074733631000000001000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_468 : H0 := addInterval a0_467 (5917961940747778550000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_469 : H0 := addInterval a0_468 (59179619407478341600001000000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_470 : H0 := addInterval a0_469 (59179619407478346100000000000111*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_471 : H0 := addInterval a0_470 (5917961940747834610000001001001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_472 : H0 := addInterval a0_471 (591796194074783461000110000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_473 : H0 := addInterval a0_472 (5917961940747834611000000000100001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_474 : H0 := addInterval a0_473 591796194074783466000000000001000010000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_475 : H0 := addInterval a0_474 591796194074783466000000100000100000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_476 : H0 := addInterval a0_475 591796194074783466000100100000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_477 : H0 := addInterval a0_476 (59179619407478346610000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_478 : H0 := addInterval a0_477 591796194074783958000000000000000100000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_479 : H0 := addInterval a0_478 591796194074788388000000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_480 : H0 := addInterval a0_479 (591796194079601433000000100001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_481 : H0 := addInterval a0_480 (591796194079650608*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_482 : H0 := addInterval a0_481 (5917961945664806510000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_483 : H0 := addInterval a0_482 (5917961949*10^32) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_484 : H0 := addInterval a0_483 (59179619998175033400001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_485 : H0 := addInterval a0_484 (5917961999817553171*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_486 : H0 := addInterval a0_485 (591796686263675123*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_487 : H0 := addInterval a0_486 (591796686761978431000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_488 : H0 := addInterval a0_487 (591796686766895408*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_489 : H0 := addInterval a0_488 (5966141619324037*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_490 : H0 := addInterval a0_489 (596614166915431353000001000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_491 : H0 := addInterval a0_490 (59661416691592305001*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_492 : H0 := addInterval a0_491 (596663336634938727*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_493 : H0 := addInterval a0_492 (934933392191968067*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_494 : H0 := addInterval a0_493 (934933890494773097000000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_495 : H0 := addInterval a0_494 (934933890494778075010000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_496 : H0 := addInterval a0_495 (934938718366629762*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_497 : H0 := addInterval a0_496 (9831135109912574611*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_498 : H0 := addInterval a0_497 (54146805*10^35) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_499 : H0 := addInterval a0_498 (5419618215483788488*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_500 : H0 := addInterval a0_499 (5419668045714402033*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_501 : H0 := addInterval a0_500 5419668045764232319000000100000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_502 : H0 := addInterval a0_501 (5419668094934941816*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_503 : H0 := addInterval a0_502 (58519007680661253*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_504 : H0 := addInterval a0_503 (59124806192322707*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_505 : H0 := addInterval a0_504 (59129872610834189*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_506 : H0 := addInterval a0_505 (591298881264540409100000000000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_507 : H0 := addInterval a0_506 (591298881264540990400000000000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_508 : H0 := addInterval a0_507 (5916311338*10^33) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_509 : H0 := addInterval a0_508 (5917463149586963589*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_510 : H0 := addInterval a0_509 (59174636478847905690000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_511 : H0 := addInterval a0_510 (59174636478897735921000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_512 : H0 := addInterval a0_511 (591746856485172429200000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_513 : H0 := addInterval a0_512 (59179111204142115430000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_514 : H0 := addInterval a0_513 (59179111204142607*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_515 : H0 := addInterval a0_514 (5917911129*10^33) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_516 : H0 := addInterval a0_515 (5917955344084843542001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_517 : H0 := addInterval a0_516 (5917961442491833551*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_518 : H0 := addInterval a0_517 (591796144249199851800000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_519 : H0 := addInterval a0_518 (59179614916118872*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_520 : H0 := addInterval a0_519 (5917961940291428107*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_521 : H0 := addInterval a0_520 (5917961940296401738000000010000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_522 : H0 := addInterval a0_521 5917961940744475954000000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_523 : H0 := addInterval a0_522 (5917961940744973267000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_524 : H0 := addInterval a0_523 (5917961940794201262000000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_525 : H0 := addInterval a0_524 (59179619407942062451*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_526 : H0 := addInterval a0_525 (59179619407947040400100000000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_527 : H0 := addInterval a0_526 (59179619407947045430000000000000000101*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_528 : H0 := addInterval a0_527 5917961940794704543000000001000001000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_529 : H0 := addInterval a0_528 (59179619407947045430000100000000010001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_530 : H0 := addInterval a0_529 (59179619407947045430100000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_531 : H0 := addInterval a0_530 5917961940794704548000000000000000001000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_532 : H0 := addInterval a0_531 5917961940794704548000000001000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_533 : H0 := addInterval a0_532 5917961940794704548000010000000000000001001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_534 : H0 := addInterval a0_533 (5917961940794704548002*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_535 : H0 := addInterval a0_534 (5917961940794704592000000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_536 : H0 := addInterval a0_535 5917961940794709460000000000000000000010001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_537 : H0 := addInterval a0_536 (5917961940794752162*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_538 : H0 := addInterval a0_537 (5917961940794753718010000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_539 : H0 := addInterval a0_538 (59179619407996215100001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_540 : H0 := addInterval a0_539 (5917961945114472683000000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_541 : H0 := addInterval a0_540 5917961945612775493000001000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_542 : H0 := addInterval a0_541 (59179619456619451181*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_543 : H0 := addInterval a0_542 (5917961999863862483*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_544 : H0 := addInterval a0_543 (591796199986442305501*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_545 : H0 := addInterval a0_544 (5917966369855546408*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_546 : H0 := addInterval a0_545 (59179668676611734*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_547 : H0 := addInterval a0_546 5917966867666654248000000000000000000001100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_548 : H0 := addInterval a0_547 (5961168531152453486*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_549 : H0 := addInterval a0_548 (5966141664129675661*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_550 : H0 := addInterval a0_549 (596614166910270471600000000000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_551 : H0 := addInterval a0_550 (5966141669151973489*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_552 : H0 := addInterval a0_551 (5966633366346943489*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_553 : H0 := addInterval a0_552 (9349333921468566986*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_554 : H0 := addInterval a0_553 (9349338904944680518*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_555 : H0 := addInterval a0_554 (93493389049949190070000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_556 : H0 := addInterval a0_555 (934933895312480827*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_557 : H0 := addInterval a0_556 (9393525694352619441*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_558 : H0 := addInterval a0_557 (436132782657*10^32) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_559 : H0 := addInterval a0_558 (54146850611508*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_560 : H0 := addInterval a0_559 (541966306296*10^32) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_561 : H0 := addInterval a0_560 (5419668040035608051*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_562 : H0 := addInterval a0_561 (54196680400356080565101*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_563 : H0 := addInterval a0_562 (54196680493740460652*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_564 : H0 := addInterval a0_563 (54688387594847382772*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_565 : H0 := addInterval a0_564 (59014652355782234188*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_566 : H0 := addInterval a0_565 (5912938588743307511*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_567 : H0 := addInterval a0_566 (591298881235467358*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_568 : H0 := addInterval a0_567 (59129888173376524160000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_569 : H0 := addInterval a0_568 (5912988817337657338*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_570 : H0 := addInterval a0_569 (591631138349582726*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_571 : H0 := addInterval a0_570 (591746358651014*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_572 : H0 := addInterval a0_571 (59174636426762923291000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_573 : H0 := addInterval a0_572 (59174636426762928279001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_574 : H0 := addInterval a0_573 (5917468*10^37) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_575 : H0 := addInterval a0_574 (59179111201281282979*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_576 : H0 := addInterval a0_575 (591791112510125634201*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_577 : H0 := addInterval a0_576 (59179111251061733149*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_578 : H0 := addInterval a0_577 (591791161789734193800000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_579 : H0 := addInterval a0_578 (59179603948107069461*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_580 : H0 := addInterval a0_579 (59179614471883*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_581 : H0 := addInterval a0_580 (591796144718888133490000000000010000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_582 : H0 := addInterval a0_581 (59179614963535287554*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_583 : H0 := addInterval a0_582 (59179619404046856557000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_584 : H0 := addInterval a0_583 (59179619404096686833000000100000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_585 : H0 := addInterval a0_584 (5917961940990415058*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_586 : H0 := addInterval a0_585 (5917961945431916627500000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_587 : H0 := addInterval a0_586 (591796194543196645780000000000010000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_588 : H0 := addInterval a0_587 (59179619454812436222*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_589 : H0 := addInterval a0_588 (59179619454812984355000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_590 : H0 := addInterval a0_589 (59179619454817469035*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_591 : H0 := addInterval a0_590 59179619454817469572000000000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_592 : H0 := addInterval a0_591 (591796194548179175532*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_593 : H0 := addInterval a0_592 (5917961945481796230100100001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_594 : H0 := addInterval a0_593 (591796194548179673330000000000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_595 : H0 := addInterval a0_594 59179619454817967383000000000000000000000210 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_596 : H0 := addInterval a0_595 59179619454817967383000000000100100000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_597 : H0 := addInterval a0_596 59179619454817967383000001010000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_598 : H0 := addInterval a0_597 (591796194548179673830010001001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_599 : H0 := addInterval a0_598 (59179619454817967387*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_600 : H0 := addInterval a0_599 59179619454817967388000000000100000001001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_601 : H0 := addInterval a0_600 59179619454817967388000001000010000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_602 : H0 := addInterval a0_601 (59179619454817967388001000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_603 : H0 := addInterval a0_602 (5917961945481796738811*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_604 : H0 := addInterval a0_603 (5917961945481796787500100000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_605 : H0 := addInterval a0_604 59179619454866147008000000000000001000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_606 : H0 := addInterval a0_605 (59179619459236636916*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_607 : H0 := addInterval a0_606 59179619459734939239000000000000010000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_608 : H0 := addInterval a0_607 (591796198*10^35) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_609 : H0 := addInterval a0_608 (59179619946514162974000000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_610 : H0 := addInterval a0_609 (59179619946514654178*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_611 : H0 := addInterval a0_610 (59179663646425344893*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_612 : H0 := addInterval a0_611 (59179668624536422959*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_613 : H0 := addInterval a0_612 (5917966862453642798700001001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_614 : H0 := addInterval a0_613 (59179668673755*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_615 : H0 := addInterval a0_614 (5966141504*10^34) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_616 : H0 := addInterval a0_615 (596614166493182686*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_617 : H0 := addInterval a0_616 59661416649318274716010000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_618 : H0 := addInterval a0_617 (59661416698587988197*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_619 : H0 := addInterval a0_618 (59666333616280202349*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_620 : H0 := addInterval a0_619 (93493339266896043873*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_621 : H0 := addInterval a0_620 (93493389091105555154*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_622 : H0 := addInterval a0_621 (93493389096187588275*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_623 : H0 := addInterval a0_622 (934933890961875887780000000000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_624 : H0 := addInterval a0_623 (93498207068033043*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_625 : H0 := addInterval a0_624 (98311351042619967844001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_626 : H0 := addInterval a0_625 (535360241533307*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_627 : H0 := addInterval a0_626 (54191608559070508866*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_628 : H0 := addInterval a0_627 (541966806378686434077*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_629 : H0 := addInterval a0_628 (54196685660229204*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_630 : H0 := addInterval a0_629 (54196685660727557110900000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_631 : H0 := addInterval a0_630 (5419668566072755716511*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_632 : H0 := addInterval a0_631 (54688382808358806052501*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_633 : H0 := addInterval a0_632 (590146570943367118063000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_634 : H0 := addInterval a0_633 (5912938565271758*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_635 : H0 := addInterval a0_634 (59129883457714*10^31) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_636 : H0 := addInterval a0_635 (591298839555202113046*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_637 : H0 := addInterval a0_636 (59129883955520261134900100000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_638 : H0 := addInterval a0_637 (591298839555793800288*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_639 : H0 := addInterval a0_638 (5917413390042467047*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_640 : H0 := addInterval a0_639 (591746312132864208323*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_641 : H0 := addInterval a0_640 591746312132864756456000000000000000000001001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_642 : H0 := addInterval a0_641 (591746312181044470276000000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_643 : H0 := addInterval a0_642 (5917463613512*10^32) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_644 : H0 := addInterval a0_643 (591791114576112*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_645 : H0 := addInterval a0_644 (591791169373910194*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_646 : H0 := addInterval a0_645 (59179116938942670063100000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_647 : H0 := addInterval a0_646 (5917911693894267597061*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_648 : H0 := addInterval a0_647 (59179165118666887*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_649 : H0 := addInterval a0_648 (5917961368024390670210000000000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_650 : H0 := addInterval a0_649 (591796142402597212683*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_651 : H0 := addInterval a0_650 (59179614241307172993100001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_652 : H0 := addInterval a0_651 (5917961424135634211*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_653 : H0 := addInterval a0_652 (59179614241800492728300000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_654 : H0 := addInterval a0_653 (5917961424180098442*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_655 : H0 := addInterval a0_654 (59179614241805425926100000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_656 : H0 := addInterval a0_655 (591796142418054702253*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_657 : H0 := addInterval a0_656 591796142418054707739000010000000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_658 : H0 := addInterval a0_657 591796142418054752581100000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_659 : H0 := addInterval a0_658 (591796142418054757061000010000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_660 : H0 := addInterval a0_659 (59179614241805475751400000100001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_661 : H0 := addInterval a0_660 (5917961424180547575640000000000000001001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_662 : H0 := addInterval a0_661 (59179614241805475756400000000101*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_663 : H0 := addInterval a0_662 (59179614241805475756400001000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_664 : H0 := addInterval a0_663 (59179614241805475756401000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_665 : H0 := addInterval a0_664 591796142418054757569000000000000000010010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_666 : H0 := addInterval a0_665 (591796142418054757569000000001000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_667 : H0 := addInterval a0_666 (591796142418054757569000010000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_668 : H0 := addInterval a0_667 591796142418054757569010000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_669 : H0 := addInterval a0_668 (591796142418059176238001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_670 : H0 := addInterval a0_669 (59179614241805967453600000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_671 : H0 := addInterval a0_670 591796142418546454702000000000000000001000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_672 : H0 := addInterval a0_671 (5917961424185464596240000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_673 : H0 := addInterval a0_672 (59179614246722442155400000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_674 : H0 := addInterval a0_673 591796142467224471389000100000000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_675 : H0 := addInterval a0_674 (5917961428447847487*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_676 : H0 := addInterval a0_675 591796142900841994764000000001000000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_677 : H0 := addInterval a0_676 (591796142900890174433*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_678 : H0 := addInterval a0_677 (591796147334465*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_679 : H0 := addInterval a0_678 (5917961473350261395170000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_680 : H0 := addInterval a0_679 (591796147335518826256*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_681 : H0 := addInterval a0_680 (591796191189465664412*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_682 : H0 := addInterval a0_681 (59179619168775291*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_683 : H0 := addInterval a0_682 (591796191687768477047000000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_684 : H0 := addInterval a0_683 (591796196505789029704*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_685 : H0 := addInterval a0_684 (59179663411529195178*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_686 : H0 := addInterval a0_685 (5917966341152919523971*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_687 : H0 := addInterval a0_686 (591796634607988000597*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_688 : H0 := addInterval a0_687 596116801032567161432000000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_689 : H0 := addInterval a0_688 (596614114834532677289*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_690 : H0 := addInterval a0_689 (596614114884362953510000000000101*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_691 : H0 := addInterval a0_690 596614114884367870581000000000000000000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_692 : H0 := addInterval a0_691 (5966141630640866787741*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_693 : H0 := addInterval a0_692 (596663383001874886151*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_694 : H0 := addInterval a0_693 (93448471595116691*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_695 : H0 := addInterval a0_694 (9349338480002212748*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_696 : H0 := addInterval a0_695 934933848000226755651000000010000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_697 : H0 := addInterval a0_696 (93493384800071845289800000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_698 : H0 := addInterval a0_697 (9349338972793322*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_699 : H0 := addInterval a0_698 (934982028763113051087*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_700 : H0 := addInterval a0_699 (9831135623956305*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_701 : H0 := addInterval a0_700 (5414130981001*10^33) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_702 : H0 := addInterval a0_701 (54191188849344719651*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_703 : H0 := addInterval a0_702 (5419611275019231521823*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_704 : H0 := addInterval a0_703 (5419611275517539023460000000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_705 : H0 := addInterval a0_704 (54196112755175390284481*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_706 : H0 := addInterval a0_705 (541961176721495937758*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_707 : H0 := addInterval a0_706 (5419660445757867316044*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_708 : H0 := addInterval a0_707 (58519578298318276*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_709 : H0 := addInterval a0_708 (5912433922724099868275*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_710 : H0 := addInterval a0_709 (59129361572405*10^32) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_711 : H0 := addInterval a0_710 (5912936213302461334063101*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_712 : H0 := addInterval a0_711 (591293621330246625108201*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_713 : H0 := addInterval a0_712 (5912936213893168*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_714 : H0 := addInterval a0_713 (5912936705009786374681*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_715 : H0 := addInterval a0_714 (5916368679835923092323*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_716 : H0 := addInterval a0_715 (591741109072162262276100001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_717 : H0 := addInterval a0_716 (5917411090771452481902000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_718 : H0 := addInterval a0_717 (5917411090771457309328*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_719 : H0 := addInterval a0_718 (5917411582473800209936*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_720 : H0 := addInterval a0_719 (5917460260912704133614*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_721 : H0 := addInterval a0_720 (5917903782189913846701*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_722 : H0 := addInterval a0_721 (5917914216292339248255*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_723 : H0 := addInterval a0_722 (5917914216297312324225000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_724 : H0 := addInterval a0_723 (59179142162973615934650000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_725 : H0 := addInterval a0_724 (59179147089892121*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_726 : H0 := addInterval a0_725 (5917919138139312305617*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_727 : H0 := addInterval a0_726 (5917919248443571101536*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_728 : H0 := addInterval a0_727 5917919248443576183517000000000001000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_729 : H0 := addInterval a0_728 (59179192484927463243760000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_730 : H0 := addInterval a0_729 (5917919293240525567767*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_731 : H0 := addInterval a0_730 (591791929329035040009800000000000002*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_732 : H0 := addInterval a0_731 (591791929329035974932*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_733 : H0 := addInterval a0_732 (59179192976137666*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_734 : H0 := addInterval a0_733 (591791929822350651407001*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_735 : H0 := addInterval a0_734 (59179192982235065648950000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_736 : H0 := addInterval a0_735 (5917919298272*10^33) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_737 : H0 := addInterval a0_736 (591791929827333134106000000001000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_738 : H0 := addInterval a0_737 (5917919298273331390727*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_739 : H0 := addInterval a0_738 5917919298273336324041000000000000000011000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_740 : H0 := addInterval a0_739 5917919298273336324041000000001000010000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_741 : H0 := addInterval a0_740 5917919298273336324041000010000000010000010000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_742 : H0 := addInterval a0_741 5917919298273336324041010000000000000001000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_743 : H0 := addInterval a0_742 5917919298273336324046000000000000000001010010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_744 : H0 := addInterval a0_743 (59179192982733363240460000000010000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_745 : H0 := addInterval a0_744 5917919298273336324046000010000000000000100001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_746 : H0 := addInterval a0_745 (5917919298273336324046002000000000000001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_747 : H0 := addInterval a0_746 5917919298273336324090000000000000010000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_748 : H0 := addInterval a0_747 (591791929827333632453300000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_749 : H0 := addInterval a0_748 (59179192982733363294501*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_750 : H0 := addInterval a0_749 (591791929827333632995801*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_751 : H0 := addInterval a0_750 (5917919298273336373216010000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_752 : H0 := addInterval a0_751 5917919298273336816733010000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_753 : H0 := addInterval a0_752 (5917919298273385095973000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_754 : H0 := addInterval a0_753 (59179192982733855932860000000010000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_755 : H0 := addInterval a0_754 5917919298273828026444000000000010000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_756 : H0 := addInterval a0_755 (5917919298273828075619*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_757 : H0 := addInterval a0_756 (59179192982782533480220000000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_758 : H0 := addInterval a0_757 (5917919298278253397296*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_759 : H0 := addInterval a0_758 5917919298760055746617000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_760 : H0 := addInterval a0_759 (591791929876503872263101*10^22) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_761 : H0 := addInterval a0_760 (5917919298765087996793*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_762 : H0 := addInterval a0_761 (5917919780070751933303*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_763 : H0 := addInterval a0_762 (591791978007573491927200000000001*10^13) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_764 : H0 := addInterval a0_763 (5917919780075739831214*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_765 : H0 := addInterval a0_764 (591796343*10^37) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_766 : H0 := addInterval a0_765 (5917968463431115193579000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_767 : H0 := addInterval a0_766 (5917968468414190118574000000000000100001*10^6) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_768 : H0 := addInterval a0_767 (591796846841419060037600001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_769 : H0 := addInterval a0_768 (591796846890688251114*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_770 : H0 := addInterval a0_769 (5961116458861473*10^30) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_771 : H0 := addInterval a0_770 (5966193451318727536956*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_772 : H0 := addInterval a0_771 (5966198434393202021532000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_773 : H0 := addInterval a0_772 (5966198434393202070707001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_774 : H0 := addInterval a0_773 (5966198434880911443*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_775 : H0 := addInterval a0_774 (5966198926095107000503*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_776 : H0 := addInterval a0_775 (9344303638104032306266*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_777 : H0 := addInterval a0_776 (9349379018418295189023*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_778 : H0 := addInterval a0_777 (934938561410074732174*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_779 : H0 := addInterval a0_778 (9349385614608945424321*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_780 : H0 := addInterval a0_779 9349385614608945424829100000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_781 : H0 := addInterval a0_780 (9349385619525461277956*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_782 : H0 := addInterval a0_781 (934987736523*10^34) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_783 : H0 := addInterval a0_782 (9831187592227634870425*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a0_784 : H0 := addInterval a0_783 (10^46) (by decide +kernel)
private theorem pass0 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root0]=true := task_ok (checked a0_784.valid)
private abbrev H1 := Prefix 46 (tree root1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a1_0 : H1 := addInterval emptyPrefix (641699905826658086577400000000000100001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a1_1 : H1 := addInterval a1_0 (6416999058266705092628*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a1_2 : H1 := addInterval a1_1 (64169991605321264*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a1_3 : H1 := addInterval a1_2 (65296540603*10^35) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a1_4 : H1 := addInterval a1_3 (10^46) (by decide +kernel)
private theorem pass1 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root1]=true := task_ok (checked a1_4.valid)
private abbrev H2 := Prefix 46 (tree root2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a2_0 : H2 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass2 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root2]=true := task_ok (checked a2_0.valid)
private abbrev H3 := Prefix 46 (tree root3)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a3_0 : H3 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass3 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root3]=true := task_ok (checked a3_0.valid)
private abbrev H4 := Prefix 46 (tree root4)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a4_0 : H4 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass4 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root4]=true := task_ok (checked a4_0.valid)
private abbrev H5 := Prefix 46 (tree root5)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_0 : H5 := addInterval emptyPrefix (1345447506*10^36) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_1 : H5 := addInterval a5_0 (134598638442525206*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_2 : H5 := addInterval a5_1 (134598682974406715786*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_3 : H5 := addInterval a5_2 1345986829744502576125000000000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_4 : H5 := addInterval a5_3 (1345986829744557098677*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_5 : H5 := addInterval a5_4 (1345986879818210327577*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_6 : H5 := addInterval a5_5 (1890117662710218489*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_7 : H5 := addInterval a5_6 (689661603309563796*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a5_8 : H5 := addInterval a5_7 (10^46) (by decide +kernel)
private theorem pass5 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root5]=true := task_ok (checked a5_8.valid)
private abbrev H6 := Prefix 46 (tree root6)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a6_0 : H6 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass6 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root6]=true := task_ok (checked a6_0.valid)
private abbrev H7 := Prefix 46 (tree root7)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a7_0 : H7 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass7 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root7]=true := task_ok (checked a7_0.valid)
private abbrev H8 := Prefix 46 (tree root8)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_0 : H8 := addInterval emptyPrefix (25173806939*10^35) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_1 : H8 := addInterval a8_0 (2517387474322848822315000000001001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_2 : H8 := addInterval a8_1 (2517387474634703846594*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_3 : H8 := addInterval a8_2 (254857867167919*10^31) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_4 : H8 := addInterval a8_3 (258512890568924680786*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_5 : H8 := addInterval a8_4 (2585128973493364033377*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_6 : H8 := addInterval a8_5 (258515917937*10^34) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_7 : H8 := addInterval a8_6 (258519600047608204051600000001000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_8 : H8 := addInterval a8_7 (2585196000788932853466*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_9 : H8 := addInterval a8_8 (25851967196032415892*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_10 : H8 := addInterval a8_9 2585196719603553815290000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_11 : H8 := addInterval a8_10 (2585196780636853048976*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_12 : H8 := addInterval a8_11 (258519678063997639791*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_13 : H8 := addInterval a8_12 (25851967874104881611*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_14 : H8 := addInterval a8_13 (2585196787413508756141*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_15 : H8 := addInterval a8_14 (258519678741726278965100000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_16 : H8 := addInterval a8_15 2585196787417269560841000000000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_17 : H8 := addInterval a8_16 2585196787417269560841000000000100100000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_18 : H8 := addInterval a8_17 2585196787417269560841000001010000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_19 : H8 := addInterval a8_18 (258519678741726956084100100011*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_20 : H8 := addInterval a8_19 (2585196787417269560844*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_21 : H8 := addInterval a8_20 (2585196787417269563282*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_22 : H8 := addInterval a8_21 (25851967874172695910470000010000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_23 : H8 := addInterval a8_22 2585196787417269872732000000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_24 : H8 := addInterval a8_23 (2585196787417293975321000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_25 : H8 := addInterval a8_24 (2585196787417574642*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_26 : H8 := addInterval a8_25 (2585196787448455542456*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_27 : H8 := addInterval a8_26 (2585196787729129383062*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_28 : H8 := addInterval a8_27 (258519678775041536504*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_29 : H8 := addInterval a8_28 (25851998070154466080840000001000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_30 : H8 := addInterval a8_29 (258519980704975128755*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_31 : H8 := addInterval a8_30 (258540964702679814176*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_32 : H8 := addInterval a8_31 (2585409647701710878351*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_33 : H8 := addInterval a8_32 2585430933782916510942000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_34 : H8 := addInterval a8_33 2588216333791456390118000000000000000001001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_35 : H8 := addInterval a8_34 (2588216333794575983441*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_36 : H8 := addInterval a8_35 (2588247529620564803765*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_37 : H8 := addInterval a8_36 (2890746123495632556435*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_38 : H8 := addInterval a8_37 (2897527067038835746213*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_39 : H8 := addInterval a8_38 (2897527067069036829371000000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_40 : H8 := addInterval a8_39 (289783996833039*10^31) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_41 : H8 := addInterval a8_40 (5652835218762093199449000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_42 : H8 := addInterval a8_41 (56528352187627717725*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_43 : H8 := addInterval a8_42 (565283836*10^37) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_44 : H8 := addInterval a8_43 (5964785167202514176578*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a8_45 : H8 := addInterval a8_44 (10^46) (by decide +kernel)
private theorem pass8 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root8]=true := task_ok (checked a8_45.valid)
private abbrev H9 := Prefix 46 (tree root9)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a9_0 : H9 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass9 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root9]=true := task_ok (checked a9_0.valid)
private abbrev H10 := Prefix 46 (tree root10)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a10_0 : H10 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass10 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root10]=true := task_ok (checked a10_0.valid)
private abbrev H11 := Prefix 46 (tree root11)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a11_0 : H11 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass11 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root11]=true := task_ok (checked a11_0.valid)
private abbrev H12 := Prefix 46 (tree root12)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a12_0 : H12 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass12 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root12]=true := task_ok (checked a12_0.valid)
private abbrev H13 := Prefix 46 (tree root13)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a13_0 : H13 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass13 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root13]=true := task_ok (checked a13_0.valid)
private abbrev H14 := Prefix 46 (tree root14)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a14_0 : H14 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass14 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root14]=true := task_ok (checked a14_0.valid)
private abbrev H15 := Prefix 46 (tree root15)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a15_0 : H15 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass15 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root15]=true := task_ok (checked a15_0.valid)
private abbrev H16 := Prefix 46 (tree root16)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_0 : H16 := addInterval emptyPrefix (41916524*10^38) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_1 : H16 := addInterval a16_0 (931580782445800917452700000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_2 : H16 := addInterval a16_1 (9362300872490869301968*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_3 : H16 := addInterval a16_2 (9362822015261649986267000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_4 : H16 := addInterval a16_3 (936287423891736225525*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_5 : H16 := addInterval a16_4 (9362879920028045701474*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_6 : H16 := addInterval a16_5 (9362879920545213300273*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_7 : H16 := addInterval a16_6 (93628799205452133051190001000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_8 : H16 := addInterval a16_7 (93628799205452133051661*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_9 : H16 := addInterval a16_8 (9362879920545218508836*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_10 : H16 := addInterval a16_9 (9362879920597297021499*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_11 : H16 := addInterval a16_10 (936287997205082429007*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_12 : H16 := addInterval a16_11 (93670879281255365859*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_13 : H16 := addInterval a16_12 (98873652778574175*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a16_14 : H16 := addInterval a16_13 (10^46) (by decide +kernel)
private theorem pass16 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root16]=true := task_ok (checked a16_14.valid)
private abbrev H17 := Prefix 46 (tree root17)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a17_0 : H17 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass17 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root17]=true := task_ok (checked a17_0.valid)
private abbrev H18 := Prefix 46 (tree root18)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a18_0 : H18 := addInterval emptyPrefix (7256829840583743866*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a18_1 : H18 := addInterval a18_0 (72597717731172339*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a18_2 : H18 := addInterval a18_1 (725977177938410092284100000000010000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a18_3 : H18 := addInterval a18_2 (7259778095946164456733*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a18_4 : H18 := addInterval a18_3 (10^46) (by decide +kernel)
private theorem pass18 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root18]=true := task_ok (checked a18_4.valid)
private abbrev H19 := Prefix 46 (tree root19)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a19_0 : H19 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass19 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root19]=true := task_ok (checked a19_0.valid)
private abbrev H20 := Prefix 46 (tree root20)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a20_0 : H20 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass20 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root20]=true := task_ok (checked a20_0.valid)
private abbrev H21 := Prefix 46 (tree root21)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_0 : H21 := addInterval emptyPrefix (173029743*10^36) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_1 : H21 := addInterval a21_0 (178462049041554934049*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_2 : H21 := addInterval a21_1 (17846204904699278144300000000001000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_3 : H21 := addInterval a21_2 (178462049046992786994*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_4 : H21 := addInterval a21_3 (178462094653035338061*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_5 : H21 := addInterval a21_4 (17846759039309763*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_6 : H21 := addInterval a21_5 (624682530504369181231*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_7 : H21 := addInterval a21_6 (50284735889067541078*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_8 : H21 := addInterval a21_7 (5072907572497313771618*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_9 : H21 := addInterval a21_8 (50729510609610306*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_10 : H21 := addInterval a21_9 5072951060961917633118000000000000000000010001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_11 : H21 := addInterval a21_10 (5072951060961962255683*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_12 : H21 := addInterval a21_11 (5072951516096626947901*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_13 : H21 := addInterval a21_12 (5077413218480659872858*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_14 : H21 := addInterval a21_13 (5512392272647622187372*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_15 : H21 := addInterval a21_14 (55123927174224962470890000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_16 : H21 := addInterval a21_15 (55123927174224962915670001000000000001*10^8) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_17 : H21 := addInterval a21_16 (5512392717477904376204*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_18 : H21 := addInterval a21_17 (5512397224296278118847*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_19 : H21 := addInterval a21_18 (55172089204909*10^32) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_20 : H21 := addInterval a21_19 (5517296145055484864249*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_21 : H21 := addInterval a21_20 (5517296689385320014521*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_22 : H21 := addInterval a21_21 (5517296689820259161941000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_23 : H21 := addInterval a21_22 (5517296689820259617071*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_24 : H21 := addInterval a21_23 (5517297714976279958421*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_25 : H21 := addInterval a21_24 (5517731020810641210792000001*10^18) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_26 : H21 := addInterval a21_25 (5517731020810641765813*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_27 : H21 := addInterval a21_26 (5517731020865619858985*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_28 : H21 := addInterval a21_27 (5517731510212941025722*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_29 : H21 := addInterval a21_28 (5517731510217834647190100000000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_30 : H21 := addInterval a21_29 (5517731510217889164275*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_31 : H21 := addInterval a21_30 (5517731515768096943498*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_32 : H21 := addInterval a21_31 (551773156415053681039700000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_33 : H21 := addInterval a21_32 (55177315641505368157360101*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_34 : H21 := addInterval a21_33 (5517731564606651155361*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_35 : H21 := addInterval a21_34 (5517731564640923118178*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_36 : H21 := addInterval a21_35 (5517731564640928669326*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_37 : H21 := addInterval a21_36 5517731564694311140331100000000000000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_38 : H21 := addInterval a21_37 (551773156469431163028300000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_39 : H21 := addInterval a21_38 5517731564694311630773000000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_40 : H21 := addInterval a21_39 5517731564694311684111000000000010000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_41 : H21 := addInterval a21_40 (551773156469431168411100000011*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_42 : H21 := addInterval a21_41 (55177315646943116841110002001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_43 : H21 := addInterval a21_42 (5517731564694311684111100000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_44 : H21 := addInterval a21_43 (551773156469431168411600000000000101*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_45 : H21 := addInterval a21_44 5517731564694311684116000000100010000000000001 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_46 : H21 := addInterval a21_45 (5517731564694311684116000101000000001*10^9) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_47 : H21 := addInterval a21_46 (5517731564694311684116100000000001*10^12) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_48 : H21 := addInterval a21_47 (551773156469431168416600000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_49 : H21 := addInterval a21_48 (5517731564694311684662*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_50 : H21 := addInterval a21_49 (551773156469431168966200000001000000001*10^7) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_51 : H21 := addInterval a21_50 (5517731564694312714719*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_52 : H21 := addInterval a21_51 (551773156469431614636800000001*10^16) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_53 : H21 := addInterval a21_52 (55177315646943617588860000001*10^17) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_54 : H21 := addInterval a21_53 (551773156469436610763900002*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_55 : H21 := addInterval a21_54 (5517731564694861361649*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_56 : H21 := addInterval a21_55 5517731564694866700446000001000000000000001000 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_57 : H21 := addInterval a21_56 (5517731564699328952203*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_58 : H21 := addInterval a21_57 (55177315646998628374121000000000000000001*10^5) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_59 : H21 := addInterval a21_58 (5517731564699867398669001*10^21) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_60 : H21 := addInterval a21_59 (5517731569151125143715*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_61 : H21 := addInterval a21_60 (5517731569156563980414000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_62 : H21 := addInterval a21_61 (5517731569156563985965*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_63 : H21 := addInterval a21_62 (5517731623612546158827*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_64 : H21 := addInterval a21_63 (551773602140986966*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_65 : H21 := addInterval a21_64 (55177360268476173142341*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_66 : H21 := addInterval a21_65 (551773602684761731967700001*10^19) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_67 : H21 := addInterval a21_66 (551773602689778*10^31) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_68 : H21 := addInterval a21_67 (5517742805111136867408*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_69 : H21 := addInterval a21_68 (5517786032730949757872*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_70 : H21 := addInterval a21_69 (5517786086128326740692*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_71 : H21 := addInterval a21_70 5517786086128326794085001000000000000000000010 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_72 : H21 := addInterval a21_71 (5517786086173938228593*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_73 : H21 := addInterval a21_72 (551784491581465*10^31) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_74 : H21 := addInterval a21_73 (5523633230368969291141*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_75 : H21 := addInterval a21_74 (55623095578677678*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_76 : H21 := addInterval a21_75 (55623530408872912110400000000000001*10^11) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_77 : H21 := addInterval a21_76 (55623530408872912164880010000001*10^14) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_78 : H21 := addInterval a21_77 (5562353041912348757824*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_79 : H21 := addInterval a21_78 (55623535959035749139970001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_80 : H21 := addInterval a21_79 (556280916507526259*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_81 : H21 := addInterval a21_80 (56202414354866184730890001*10^20) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_82 : H21 := addInterval a21_81 (6696*10^42) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a21_83 : H21 := addInterval a21_82 (10^46) (by decide +kernel)
private theorem pass21 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root21]=true := task_ok (checked a21_83.valid)
private abbrev H22 := Prefix 46 (tree root22)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a22_0 : H22 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass22 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root22]=true := task_ok (checked a22_0.valid)
private abbrev H23 := Prefix 46 (tree root23)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a23_0 : H23 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass23 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root23]=true := task_ok (checked a23_0.valid)
private abbrev H24 := Prefix 46 (tree root24)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a24_0 : H24 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass24 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root24]=true := task_ok (checked a24_0.valid)
private abbrev H25 := Prefix 46 (tree root25)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a25_0 : H25 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass25 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root25]=true := task_ok (checked a25_0.valid)
private abbrev H26 := Prefix 46 (tree root26)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a26_0 : H26 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass26 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root26]=true := task_ok (checked a26_0.valid)
private abbrev H27 := Prefix 46 (tree root27)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_0 : H27 := addInterval emptyPrefix (117851832*10^36) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_1 : H27 := addInterval a27_0 (63291207187911891*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_2 : H27 := addInterval a27_1 (63712002985988*10^31) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_3 : H27 := addInterval a27_2 (63712007940275984639*10^25) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_4 : H27 := addInterval a27_3 (637120079454781496319*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_5 : H27 := addInterval a27_4 (63712007945478669483300000000000001*10^10) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_6 : H27 := addInterval a27_5 637120079454786694880000000000100000000000100 (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_7 : H27 := addInterval a27_6 (63712007945948349*10^28) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_8 : H27 := addInterval a27_7 (637120544409572054552*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_9 : H27 := addInterval a27_8 (637125761087830023*10^27) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_10 : H27 := addInterval a27_9 (6371779847383500137371*10^23) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_11 : H27 := addInterval a27_10 (637699127509130698509*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_12 : H27 := addInterval a27_11 (684192175541990825942*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_13 : H27 := addInterval a27_12 (58088621431*10^35) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a27_14 : H27 := addInterval a27_13 (10^46) (by decide +kernel)
private theorem pass27 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root27]=true := task_ok (checked a27_14.valid)
private abbrev H28 := Prefix 46 (tree root28)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a28_0 : H28 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass28 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root28]=true := task_ok (checked a28_0.valid)
private abbrev H29 := Prefix 46 (tree root29)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a29_0 : H29 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass29 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root29]=true := task_ok (checked a29_0.valid)
private abbrev H30 := Prefix 46 (tree root30)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a30_0 : H30 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass30 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root30]=true := task_ok (checked a30_0.valid)
private abbrev H31 := Prefix 46 (tree root31)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a31_0 : H31 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass31 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root31]=true := task_ok (checked a31_0.valid)
private abbrev H32 := Prefix 46 (tree root32)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a32_0 : H32 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass32 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root32]=true := task_ok (checked a32_0.valid)
private abbrev H33 := Prefix 46 (tree root33)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a33_0 : H33 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass33 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root33]=true := task_ok (checked a33_0.valid)
private abbrev H34 := Prefix 46 (tree root34)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a34_0 : H34 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass34 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root34]=true := task_ok (checked a34_0.valid)
private abbrev H35 := Prefix 46 (tree root35)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a35_0 : H35 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass35 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root35]=true := task_ok (checked a35_0.valid)
private abbrev H36 := Prefix 46 (tree root36)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a36_0 : H36 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass36 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root36]=true := task_ok (checked a36_0.valid)
private abbrev H37 := Prefix 46 (tree root37)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a37_0 : H37 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass37 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root37]=true := task_ok (checked a37_0.valid)
private abbrev H38 := Prefix 46 (tree root38)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a38_0 : H38 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass38 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root38]=true := task_ok (checked a38_0.valid)
private abbrev H39 := Prefix 46 (tree root39)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a39_0 : H39 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass39 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root39]=true := task_ok (checked a39_0.valid)
private abbrev H40 := Prefix 46 (tree root40)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a40_0 : H40 := addInterval emptyPrefix (43251000111644656494*10^26) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a40_1 : H40 := addInterval a40_0 (4325464952618647536875*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a40_2 : H40 := addInterval a40_1 (4325464988370146007923*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a40_3 : H40 := addInterval a40_2 (4325464988741286710543*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a40_4 : H40 := addInterval a40_3 (10^46) (by decide +kernel)
private theorem pass40 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root40]=true := task_ok (checked a40_4.valid)
private abbrev H41 := Prefix 46 (tree root41)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a41_0 : H41 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass41 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root41]=true := task_ok (checked a41_0.valid)
private abbrev H42 := Prefix 46 (tree root42)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a42_0 : H42 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass42 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root42]=true := task_ok (checked a42_0.valid)
private abbrev H43 := Prefix 46 (tree root43)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a43_0 : H43 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass43 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root43]=true := task_ok (checked a43_0.valid)
private abbrev H44 := Prefix 46 (tree root44)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a44_0 : H44 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass44 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root44]=true := task_ok (checked a44_0.valid)
private abbrev H45 := Prefix 46 (tree root45)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a45_0 : H45 := addInterval emptyPrefix (10^46) (by decide +kernel)
private theorem pass45 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root45]=true := task_ok (checked a45_0.valid)
private abbrev H46 := Prefix 46 (tree root46)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a46_0 : H46 := addInterval emptyPrefix (3572888700016035205262000000001*10^15) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a46_1 : H46 := addInterval a46_0 (35830009415191913*10^29) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a46_2 : H46 := addInterval a46_1 (3583000941733419133192*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a46_3 : H46 := addInterval a46_2 (3583098635288384761644*10^24) (by decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private def a46_4 : H46 := addInterval a46_3 (10^46) (by decide +kernel)
private theorem pass46 : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books [root46]=true := task_ok (checked a46_4.valid)
private theorem numerical : casesPassL 5 49 10000000000000000000000000000000000000 leaf L2 books starts = true := (passesCons pass0 (passesCons pass1 (passesCons pass2 (passesCons pass3 (passesCons pass4 (passesCons pass5 (passesCons pass6 (passesCons pass7 (passesCons pass8 (passesCons pass9 (passesCons pass10 (passesCons pass11 (passesCons pass12 (passesCons pass13 (passesCons pass14 (passesCons pass15 (passesCons pass16 (passesCons pass17 (passesCons pass18 (passesCons pass19 (passesCons pass20 (passesCons pass21 (passesCons pass22 (passesCons pass23 (passesCons pass24 (passesCons pass25 (passesCons pass26 (passesCons pass27 (passesCons pass28 (passesCons pass29 (passesCons pass30 (passesCons pass31 (passesCons pass32 (passesCons pass33 (passesCons pass34 (passesCons pass35 (passesCons pass36 (passesCons pass37 (passesCons pass38 (passesCons pass39 (passesCons pass40 (passesCons pass41 (passesCons pass42 (passesCons pass43 (passesCons pass44 (passesCons pass45 (passesCons pass46 rfl)))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem choices : booksOk 5 books = true := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem initial : candidates 5 49=starts := by decide +kernel
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem layers : chain 10000000000000000000000000000000000000000000000000 L2 2 (fast 10000000000000000000000000000000000000000000000000 1500) = true := by decide +kernel
private theorem layerCheck : levels 10000000000000000000000000000000000000000000000000 2 22=L2 := by
  have ok := layers
  rw [fast_eq] at ok
  exact chain_ok L2 2 ok
set_option maxRecDepth 80000 in
set_option maxHeartbeats 12000000 in
private theorem seed : fast 10000000000000000000000000000000000000000000000000 15000000000000000000000000 = cut 10000000000000000000000000000000000000000000000000 (10000000000000000000000000*930673437323956168354898,1+10000000000000000000000000*34663281338021915822551) := by decide +kernel
theorem bound {n : ℕ} (hn : 500 ≤ n) (hb : n < 10^37)
    (hd : OMA.S_oeis_a273003.IsDescendingDigits (Nat.fib n)) :
    (Nat.digits 10 (Nat.fib n)).countP (fun d => d < 5) < 49 := by
  apply finish_linear (cap:=22) (l:=24) (A:=930673437323956168354898) (V:=34663281338021915822551)
    (by decide) (by decide) ?_ books choices ?_ hn hb hd
  · rw [show 10^49=10000000000000000000000000000000000000000000000000 by decide, show periodStep (2+22)=15000000000000000000000000 by decide +kernel,
      show 10^(2+22+1)=10000000000000000000000000 by decide]
    exact (fast_eq _ _).symm.trans seed
  · simpa only [show 10^49=10000000000000000000000000000000000000000000000000 by decide, show 10^37=10000000000000000000000000000000000000 by decide,layerCheck,initial,leaf,
      show periodStep (2+22)=15000000000000000000000000 by decide +kernel,
      show 10^(2+22+1)=10000000000000000000000000 by decide, show 10^24=1000000000000000000000000 by decide] using numerical
end LowFive

/-- Finite suffix-sieve obligation in the host's reduction. -/
theorem OMA.solution : OMA.R_oeis_a273003_R1_H2_R1.H3 := by
  intro e k w mem n hn hb hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h | h <;> cases h
  · exact LowTwo.bound hn hb hd
  · exact LowThree.bound hn hb hd
  · exact LowFour.bound hn hb hd
  · exact LowFive.bound hn hb hd
