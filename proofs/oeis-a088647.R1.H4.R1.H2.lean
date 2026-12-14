import OMAReductions.R_oeis_a088647_R1_H4_R1
import Mathlib

/-! Fourteen-digit range 40000000000000 to 69999999999999: a wheel over the primes up to 19, rows split modulo 23,
bitset sieve by the primes 29 to 1999, gcd against the primes up to 10^5 for each survivor,
explicit factors for the survivors left after that. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_rep (q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^q * a088647h4b_rep q a n + a

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_rep_geom (q a n : ℕ) : (2^q-1)*a088647h4b_rep q a n + a = a*2^(q*n) := by
  have hB : 2^q-1+1 = 2^q := Nat.sub_add_cancel (Nat.two_pow_pos q)
  induction n with
  | zero => simp [a088647h4b_rep]
  | succ n ih =>
    rw [a088647h4b_rep, Nat.mul_succ, pow_add, ← mul_assoc, ← ih]
    nlinarith only [congrArg (fun z : ℕ => z*a) hB]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_rep_scale (q a n : ℕ) : a088647h4b_rep q a n = a * a088647h4b_rep q 1 n := by
  induction n with
  | zero => simp [a088647h4b_rep]
  | succ n ih => rw [a088647h4b_rep,a088647h4b_rep,ih]; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_rep_eq {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    a088647h4b_rep q a n = a * ((2^(q*n)-1)/(2^q-1)) := by
  have h : 0 < 2^q-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hq
    simpa using Nat.sub_pos_of_lt this
  have H := a088647h4b_rep_geom q 1 n
  simp only [one_mul] at H
  have K : (2^q-1) * a088647h4b_rep q 1 n = 2^(q*n)-1 := by omega
  have hdiv := Nat.eq_div_of_mul_eq_right h.ne' K
  rw [a088647h4b_rep_scale,hdiv]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_rep_bit {q a n i : ℕ} (hq : 0 < q) (ha : a < 2^q) (hi : i < q*n) :
    (a088647h4b_rep q a n).testBit i = a.testBit (i%q) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [a088647h4b_rep, Nat.testBit_two_pow_mul_add _ ha]
    by_cases hz : i < q
    · simp [hz,Nat.mod_eq_of_lt hz]
    · have hstep : i-q < q*n := by rw [Nat.mul_succ] at hi; omega
      have he : i-q+q=i := by omega
      rw [if_neg hz, ih hstep]
      conv_rhs => rw [← he, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_extend (w q a : ℕ) : ℕ := a * ((2^(q*((w+2*q-2)/q)) - 1) / (2^q-1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_repeat_bit {w q a i t : ℕ} (hq : 0 < q) (ha : a < 2^q)
    (hi : i < w) (ht : t < q) :
    ((a088647h4b_extend w q a) >>> t).testBit i = a.testBit ((t+i)%q) := by
  have hr := Nat.mod_add_div (w+2*q-2) q
  have hb := Nat.mod_lt (w+2*q-2) hq
  have hbound : t+i < q*((w+2*q-2)/q) := by omega
  rw [Nat.testBit_shiftRight,a088647h4b_extend,← a088647h4b_rep_eq hq,a088647h4b_rep_bit hq ha hbound]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_ones_bit (w i : ℕ) : (2^w-1).testBit i = decide (i < w) := by
  have h := Nat.testBit_two_pow_sub_succ (x := 0) (n := w) (by positivity) i
  simpa using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_bitMask {α : Type} (g : α → ℕ) : List α → ℕ
  | [] => 0
  | a::as => 2^(g a) ||| a088647h4b_bitMask g as

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_bitMask_bit {α : Type} (g : α → ℕ) (as : List α) (i : ℕ) :
    (a088647h4b_bitMask g as).testBit i = true ↔ ∃ a ∈ as, g a = i := by
  induction as with
  | nil => simp [a088647h4b_bitMask]
  | cons a as ih =>
    simp only [a088647h4b_bitMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro (h|⟨b,hb,h⟩)
      · exact ⟨a,List.mem_cons_self,h⟩
      · exact ⟨b,List.mem_cons_of_mem _ hb,h⟩
    · rintro ⟨b,hb,h⟩
      rcases List.mem_cons.mp hb with rfl|hb
      · exact Or.inl h
      · exact Or.inr ⟨b,hb,h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_ix (b q inv x : ℕ) : ℕ := (q - (x*b*inv)%q)%q
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_block (b q inv : ℕ) (xs : List ℕ) : ℕ := (2^q-1) ^^^ a088647h4b_bitMask (a088647h4b_ix b q inv) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_block_lt {q : ℕ} (hq : 0 < q) (b inv : ℕ) (xs : List ℕ) :
    a088647h4b_block b q inv xs < 2^q := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have hn : (a088647h4b_bitMask (a088647h4b_ix b q inv) xs).testBit i ≠ true := by
    intro h
    obtain ⟨x,hx,he⟩ := (a088647h4b_bitMask_bit _ _ _).mp h
    have hm := Nat.mod_lt (q-(x*b*inv)%q) hq
    unfold a088647h4b_ix at he
    omega
  have hf : (a088647h4b_bitMask (a088647h4b_ix b q inv) xs).testBit i = false := Bool.eq_false_iff.mpr hn
  simp [a088647h4b_block,a088647h4b_ones_bit,hf,show ¬ i<q by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_residue_eq {b M first t q inv x : ℕ} (hq : 0 < q)
    (hinv : M*inv%q=1) (hx : a088647h4b_ix b q inv x = (first*inv%q+t)%q) :
    (x*b+(first+M*t))%q=0 := by
  have hr : ((x*b+(first+M*t))*inv)%q = ((x*b*inv)%q + (first*inv%q+t)%q)%q := by
    rw [show (x*b+(first+M*t))*inv = x*b*inv+(first*inv+(M*inv)*t) by ring]
    rw [Nat.add_mod (x*b*inv),Nat.add_mod (first*inv),Nat.mul_mod (M*inv), hinv, one_mul]
    simp only [Nat.mod_mod, Nat.add_mod_mod]
  have he : ((x*b*inv)%q + (first*inv%q+t)%q)%q=0 := by
    rw [← hx,a088647h4b_ix,Nat.add_mod_mod]
    rw [Nat.add_sub_of_le (Nat.mod_lt _ hq).le,Nat.mod_self]
  have z : (((x*b+(first+M*t))*inv)*M)%q=0 := by rw [Nat.mul_mod,hr,he,zero_mul,Nat.zero_mod]
  rw [show (x*b+(first+M*t))*inv*M=(x*b+(first+M*t))*(M*inv) by ring,Nat.mul_mod,hinv,mul_one,Nat.mod_mod] at z
  exact z

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_extendWheel (b M q : ℕ) (xs acc : List ℕ) : List ℕ :=
  acc.flatMap fun a => ((List.range q).map fun i => a+M*i).filter fun z =>
    xs.all fun x => (x*b+z)%q != 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_liftMod (m M q : ℕ) : m%(M*q) = m%M + M*(m/M%q) := by
  have h := Nat.mod_add_div m M
  have h' := Nat.mod_add_div (m/M) q
  have he : m = (m%M + M*(m/M%q))+(M*q)*(m/M/q) := by
    calc
      m = m%M + M*(m/M) := h.symm
      _ = m%M + M*(m/M%q + q*(m/M/q)) := congrArg (fun z => m%M + M*z) h'.symm
      _ = _ := by ring
  by_cases hM : M=0
  · simp [hM]
  by_cases hq : q=0
  · subst q; simpa using h.symm
  have hb : m%M + M*(m/M%q) < M*q := by
    have hl := Nat.mod_lt m (Nat.pos_of_ne_zero hM)
    have ht := Nat.mod_lt (m/M) (Nat.pos_of_ne_zero hq)
    have hmul := Nat.mul_le_mul_left M (show m/M%q+1≤q by omega)
    rw [Nat.mul_succ] at hmul
    omega
  nth_rw 1 [he]
  rw [Nat.add_comm (m%M+M*(m/M%q)), Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_mod_prod (v M q : ℕ) : v%(M*q)%q=v%q :=
  Nat.mod_mod_of_dvd _ (dvd_mul_left q M)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_wheel : List ℕ → ℕ → List ℕ → ℕ → List ℕ → ℕ × List ℕ
  | [], _, _, M, acc => (M,acc)
  | q::qs,b,xs,M,acc => a088647h4b_wheel qs b xs (M*q) (a088647h4b_extendWheel b M q xs acc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_wheel_mem (ps : List ℕ) (b m M : ℕ) (xs acc : List ℕ)
    (hp : ∀ q ∈ ps, 0 < q)
    (hm : ∀ q ∈ ps, ∀ x ∈ xs, (x*b+m)%q ≠ 0)
    (hacc : m%M ∈ acc) : m%(a088647h4b_wheel ps b xs M acc).1 ∈ (a088647h4b_wheel ps b xs M acc).2 := by
  induction ps generalizing M acc with
  | nil => exact hacc
  | cons q qs ih =>
    have hq : 0 < q := hp q List.mem_cons_self
    apply ih (M*q) (a088647h4b_extendWheel b M q xs acc)
    · exact fun a ha => hp a (List.mem_cons_of_mem _ ha)
    · exact fun a ha => hm a (List.mem_cons_of_mem _ ha)
    · refine List.mem_flatMap.mpr ⟨m%M,hacc,List.mem_filter.mpr ⟨?_,?_⟩⟩
      · refine List.mem_map.mpr ⟨m/M%q,List.mem_range.mpr (Nat.mod_lt _ hq),?_⟩
        exact (a088647h4b_liftMod m M q).symm
      · apply List.all_eq_true.mpr
        intro x hx
        rw [bne_iff_ne]
        intro hz
        apply hm q List.mem_cons_self x hx
        rw [Nat.add_mod, ← a088647h4b_mod_prod m M q, ← Nat.add_mod]
        exact hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_firstOf (lo M a : ℕ) := lo+(a+M-lo%M)%M

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_firstOf_congr {lo M m : ℕ} (hM : 0 < M) (hlo : lo ≤ m) :
    a088647h4b_firstOf lo M (m%M) = lo+(m-lo)%M := by
  unfold a088647h4b_firstOf
  congr 1
  have hd : m%M+M-lo%M+lo%M = m%M+M := Nat.sub_add_cancel (by have := Nat.mod_lt lo hM; omega)
  have he : (m-lo)%M+lo%M = m%M + ((m-lo)%M+lo%M)/M*M := by
    have z := Nat.mod_add_div ((m-lo)%M+lo%M) M
    have hm : (m-lo+lo)%M = m%M := by rw [Nat.sub_add_cancel hlo]
    rw [Nat.add_mod] at hm
    rw [hm, mul_comm M] at z
    exact z.symm
  have hf : (m%M+M-lo%M)+((m-lo)%M+lo%M)/M*M = (m-lo)%M+M := by omega
  have hmod := congrArg (· % M) hf
  simpa only [Nat.add_mul_mod_self_right, Nat.add_mod_right, Nat.mod_mod] using hmod

set_option maxHeartbeats 0 in

/-- Some concatenation has a factor q with 1 < q, and either q * q is at most the
concatenation or q divides the fixed modulus P. -/
def a088647h4b_Good (b P : ℕ) (xs : List ℕ) (m : ℕ) : Prop :=
  ∃ x ∈ xs, ∃ q, 1 < q ∧ (q*q ≤ x*b+m ∨ q ∣ P) ∧ (x*b+m)%q = 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_sieve_sound {b P M first t w q inv : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, 0 < x) (hq : 1 < q) (hqq : q*q ≤ b)
    (hinv : M*inv%q=1) (ht : t < w)
    (hb : ((a088647h4b_extend w q (a088647h4b_block b q inv xs)) >>> (first*inv%q)).testBit t = false) :
    a088647h4b_Good b P xs (first+M*t) := by
  rw [a088647h4b_repeat_bit hq.pos (a088647h4b_block_lt hq.pos b inv xs) ht (Nat.mod_lt _ hq.pos)] at hb
  have hi := Nat.mod_lt (first*inv%q+t) hq.pos
  rw [a088647h4b_block,Nat.testBit_xor,a088647h4b_ones_bit,decide_eq_true hi] at hb
  have hbit : (a088647h4b_bitMask (a088647h4b_ix b q inv) xs).testBit ((first*inv%q+t)%q) = true := by
    cases h : (a088647h4b_bitMask (a088647h4b_ix b q inv) xs).testBit ((first*inv%q+t)%q) <;> simp_all
  obtain ⟨x,hx,he⟩ := (a088647h4b_bitMask_bit _ _ _).mp hbit
  have hle : b ≤ x*b := by simpa using Nat.mul_le_mul_right b (hxs x hx)
  exact ⟨x,hx,q,hq,Or.inl (by omega),a088647h4b_residue_eq hq.pos hinv he⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_ruleOK (b M : ℕ) (r : ℕ × ℕ) : Bool :=
  decide (1 < r.1 ∧ r.1*r.1 ≤ b ∧ M*r.2%r.1=1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_masks (b w : ℕ) (xs : List ℕ) (rs : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  rs.map fun r => (r.1,r.2,a088647h4b_extend w r.1 (a088647h4b_block b r.1 r.2 xs))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_maskStep (first v : ℕ) (rule : ℕ × ℕ × ℕ) : ℕ :=
  v &&& (rule.2.2 >>> (first*rule.2.1%rule.1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_fold_sound {b P M first t w : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, 0 < x) (ht : t < w)
    {rs : List (ℕ × ℕ)} (hr : rs.all (a088647h4b_ruleOK b M) = true)
    {v : ℕ} (hstart : v.testBit t = true)
    (hz : ((a088647h4b_masks b w xs rs).foldl (a088647h4b_maskStep first) v).testBit t = false) :
    a088647h4b_Good b P xs (first+M*t) := by
  induction rs generalizing v with
  | nil => simp [a088647h4b_masks,hstart] at hz
  | cons r rs ih =>
    obtain ⟨q,inv⟩ := r
    simp only [List.all_cons,Bool.and_eq_true,a088647h4b_ruleOK,decide_eq_true_eq] at hr
    obtain ⟨⟨hq,hqq,hinv⟩,hrest⟩ := hr
    cases hbit : ((a088647h4b_extend w q (a088647h4b_block b q inv xs)) >>> (first*inv%q)).testBit t with
    | false => exact a088647h4b_sieve_sound hxs hq hqq hinv ht hbit
    | true =>
      apply ih hrest (v := v &&& (a088647h4b_extend w q (a088647h4b_block b q inv xs) >>> (first*inv%q)))
      · simpa only [Nat.testBit_and,hstart,hbit,Bool.true_and]
      · simpa only [a088647h4b_masks,List.map_cons,List.foldl_cons,a088647h4b_maskStep] using hz

/-! Fast versions for kernel evaluation, written with raw primitives and recursors. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_fbm (b q inv : ℕ) (xs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun x _ ih => Nat.lor (Nat.pow 2 (Nat.mod (Nat.sub q (Nat.mod (Nat.mul (Nat.mul x b) inv) q)) q)) ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_fbm_eq (b q inv : ℕ) (xs : List ℕ) :
    a088647h4b_fbm b q inv xs = a088647h4b_bitMask (a088647h4b_ix b q inv) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show Nat.lor _ (a088647h4b_fbm b q inv xs) = _
    rw [ih]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_fmasks (b w : ℕ) (xs : List ℕ) (rs : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
    (fun r _ ih => (r.1, r.2, Nat.mul (Nat.xor (Nat.sub (Nat.pow 2 r.1) 1) (a088647h4b_fbm b r.1 r.2 xs))
      (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul r.1 (Nat.div (Nat.sub (Nat.add w (Nat.mul 2 r.1)) 2) r.1))) 1)
        (Nat.sub (Nat.pow 2 r.1) 1))) :: ih) rs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_fmasks_eq (b w : ℕ) (xs : List ℕ) (rs : List (ℕ × ℕ)) :
    a088647h4b_fmasks b w xs rs = a088647h4b_masks b w xs rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    show _ :: a088647h4b_fmasks b w xs rs = _
    rw [ih]
    simp only [a088647h4b_masks, List.map_cons, List.cons.injEq, and_true]
    rw [a088647h4b_extend, a088647h4b_block, ← a088647h4b_fbm_eq]
    rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_fsv (f : ℕ) (ms : List (ℕ × ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun v => v)
    (fun r _ ih v => ih (Nat.land v (Nat.shiftRight r.2.2 (Nat.mod (Nat.mul f r.2.1) r.1)))) ms

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_fsv_eq (f : ℕ) (ms : List (ℕ × ℕ × ℕ)) (v : ℕ) :
    a088647h4b_fsv f ms v = ms.foldl (a088647h4b_maskStep f) v := by
  induction ms generalizing v with
  | nil => rfl
  | cons r rs ih => exact ih _

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_gcdOK (b P : ℕ) (xs : List ℕ) (m : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Nat.blt 1 (Nat.gcd (Nat.add (Nat.mul x b) m) P) || ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_gcdOK_sound {b P : ℕ} {xs : List ℕ} {m : ℕ} (h : a088647h4b_gcdOK b P xs m = true) :
    a088647h4b_Good b P xs m := by
  induction xs with
  | nil => change false = true at h; cases h
  | cons x xs ih =>
    change (Nat.blt 1 (Nat.gcd (x*b+m) P) || a088647h4b_gcdOK b P xs m) = true at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · have h1 : 1 < Nat.gcd (x*b+m) P := Nat.le_of_ble_eq_true h
      exact ⟨x, List.mem_cons_self, _, h1, Or.inr (Nat.gcd_dvd_right _ _),
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)⟩
    · obtain ⟨y, hy, q, h1, h2, h3⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, q, h1, h2, h3⟩

/-- Every position of every listed row is good. -/
def a088647h4b_RowsGood (b P M hi : ℕ) (xs : List ℕ) (fs : List ℕ) : Prop :=
  ∀ f ∈ fs, ∀ t, t < (hi-f)/M+1 → a088647h4b_Good b P xs (f+M*t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_rowsGood_append {b P M hi : ℕ} {xs fs gs : List ℕ}
    (h1 : a088647h4b_RowsGood b P M hi xs fs) (h2 : a088647h4b_RowsGood b P M hi xs gs) :
    a088647h4b_RowsGood b P M hi xs (fs ++ gs) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h1 f hf
  · exact h2 f hf

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_wheelOK (b : ℕ) (ps : List ℕ) : Bool := ps.all fun q => decide (1 < q ∧ q*q ≤ b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4b_cover (b M lo hi : ℕ) (xs ps : List ℕ) : List ℕ :=
  ((a088647h4b_wheel ps b xs 1 [0]).2.map (a088647h4b_firstOf lo M)).filter (fun f => decide (f ≤ hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_cover_sound {b P M lo hi : ℕ} {xs ps fs : List ℕ}
    (hM : 0 < M) (he : (a088647h4b_wheel ps b xs 1 [0]).1 = M)
    (hxs : ∀ x ∈ xs, 0 < x) (hps : a088647h4b_wheelOK b ps = true)
    (hc : a088647h4b_cover b M lo hi xs ps = fs)
    (hs : a088647h4b_RowsGood b P M hi xs fs) (m : ℕ) (hl : lo ≤ m) (hh : m ≤ hi) :
    a088647h4b_Good b P xs m := by
  by_contra hn
  have hp (q : ℕ) (hq : q ∈ ps) : 1 < q ∧ q*q ≤ b := by
    exact of_decide_eq_true (List.all_eq_true.mp hps q hq)
  have hmod (q : ℕ) (hq : q ∈ ps) (x : ℕ) (hx : x ∈ xs) : (x*b+m)%q ≠ 0 := by
    intro hz
    have hle : b ≤ x*b := by simpa using Nat.mul_le_mul_right b (hxs x hx)
    exact hn ⟨x, hx, q, (hp q hq).1, Or.inl (by have := (hp q hq).2; omega), hz⟩
  have hw := a088647h4b_wheel_mem ps b m 1 xs [0] (fun q hq => (hp q hq).1.pos) hmod (by simp [Nat.mod_one])
  rw [he] at hw
  have hfirst := a088647h4b_firstOf_congr hM hl
  have hmd := Nat.mod_add_div (m-lo) M
  have hle : a088647h4b_firstOf lo M (m%M) ≤ m := by rw [hfirst]; omega
  have hmem : a088647h4b_firstOf lo M (m%M) ∈ fs := by
    rw [← hc, a088647h4b_cover]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m%M,hw,rfl⟩,decide_eq_true (hle.trans hh)⟩
  have hrepr : m = a088647h4b_firstOf lo M (m%M) + M*((m-lo)/M) := by
    rw [hfirst]; omega
  apply hn
  rw [hrepr]
  apply hs _ hmem
  have h1 : M*((m-lo)/M) ≤ hi - a088647h4b_firstOf lo M (m%M) := by omega
  have h2 : (m-lo)/M ≤ (hi - a088647h4b_firstOf lo M (m%M))/M :=
    (Nat.le_div_iff_mul_le hM).mpr (by rw [Nat.mul_comm]; exact h1)
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_prod (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun a _ ih => Nat.mul a ih) l

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_prod_small (l : List ℕ) (hl : ∀ a ∈ l, 0 < a ∧ a ≤ 100000) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ a088647h4b_prod l) : p ≤ 100000 := by
  induction l with
  | nil => exact absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one
  | cons a l ih =>
    change p ∣ a * a088647h4b_prod l at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · have ha := hl a List.mem_cons_self
      exact le_trans (Nat.le_of_dvd ha.1 h) ha.2
    · exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) h



/-! Bit-tree walk over a survivor bitset: every set bit gets the predicate `good`. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_lv (n : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => (Nat.pow 2 k, Nat.sub (Nat.pow 2 (Nat.pow 2 k)) 1) :: ih) n

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_chk (good : ℕ → Bool) (L : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun t0 z => Nat.beq z 0 || (Nat.beq z 1 && good t0))
    (fun hm _ ih t0 z => Nat.beq z 0 ||
      (ih t0 (Nat.land z hm.2) && ih (Nat.add t0 hm.1) (Nat.shiftRight z hm.1))) L

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_chk_sound (good : ℕ → Bool) (n : ℕ) : ∀ (t0 z t : ℕ),
    a088647h4b_chk good (a088647h4b_lv n) t0 z = true → z.testBit t = true → good (t0 + t) = true := by
  induction n with
  | zero =>
    intro t0 z t h hz
    change (Nat.beq z 0 || (Nat.beq z 1 && good t0)) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, hg⟩
    · have h0 : z = 0 := Nat.eq_of_beq_eq_true h
      subst h0; simp at hz
    · have h0 : z = 1 := Nat.eq_of_beq_eq_true h1
      subst h0
      have ht : t = 0 := by
        rcases t with _ | t
        · rfl
        · simp [Nat.testBit_succ] at hz
      subst ht; simpa using hg
  | succ n ih =>
    intro t0 z t h hz
    change (Nat.beq z 0 || (a088647h4b_chk good (a088647h4b_lv n) t0 (Nat.land z (Nat.sub (Nat.pow 2 (Nat.pow 2 n)) 1)) &&
      a088647h4b_chk good (a088647h4b_lv n) (Nat.add t0 (Nat.pow 2 n)) (Nat.shiftRight z (Nat.pow 2 n)))) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have h0 : z = 0 := Nat.eq_of_beq_eq_true h
      subst h0; simp at hz
    · by_cases ht : t < 2^n
      · apply ih t0 _ t h1
        change (z &&& (2^(2^n)-1)).testBit t = true
        have hlt : t < 2^(2^n) := lt_trans ht Nat.lt_two_pow_self
        simp [Nat.testBit_and, hz, a088647h4b_ones_bit, hlt, ht]
      · have hb : (Nat.shiftRight z (Nat.pow 2 n)).testBit (t - 2^n) = true := by
          change (z >>> 2^n).testBit (t - 2^n) = true
          rw [Nat.testBit_shiftRight, show 2^n + (t - 2^n) = t by omega]
          exact hz
        have := ih (Nat.add t0 (Nat.pow 2 n)) _ (t - 2^n) h2 hb
        have he : Nat.add t0 (Nat.pow 2 n) + (t - 2^n) = t0 + t := by
          change t0 + 2^n + (t - 2^n) = t0 + t
          omega
        rwa [he] at this

/-! Explicit factor certificates for the few survivors with no prime factor below 10^5. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_wit (b q m : ℕ) (xs : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => (Nat.blt 1 q && Nat.ble (Nat.mul q q) (Nat.add (Nat.mul x b) m) &&
      Nat.beq (Nat.mod (Nat.add (Nat.mul x b) m) q) 0) || ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_wit_sound {b P q m : ℕ} {xs : List ℕ} (h : a088647h4b_wit b q m xs = true) :
    a088647h4b_Good b P xs m := by
  induction xs with
  | nil => change false = true at h; cases h
  | cons x xs ih =>
    change ((Nat.blt 1 q && Nat.ble (q*q) (x*b+m) && Nat.beq ((x*b+m)%q) 0) ||
      a088647h4b_wit b q m xs) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨x, List.mem_cons_self, q, Nat.le_of_ble_eq_true h1, Or.inl (Nat.le_of_ble_eq_true h2),
        Nat.eq_of_beq_eq_true h3⟩
    · obtain ⟨y, hy, r, h1, h2, h3⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, r, h1, h2, h3⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_hardOK (b m : ℕ) (xs : List ℕ) (H : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun e _ ih => (Nat.beq m e.1 && a088647h4b_wit b e.2 m xs) || ih) H

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_hardOK_sound {b P m : ℕ} {xs : List ℕ} {H : List (ℕ × ℕ)}
    (h : a088647h4b_hardOK b m xs H = true) : a088647h4b_Good b P xs m := by
  induction H with
  | nil => change false = true at h; cases h
  | cons e H ih =>
    change ((Nat.beq m e.1 && a088647h4b_wit b e.2 m xs) || a088647h4b_hardOK b m xs H) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨_, h2⟩ | h
    · exact a088647h4b_wit_sound h2
    · exact ih h

/-! Residues where some concatenation is divisible by 23. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_hit (b z : ℕ) (xs : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Nat.beq (Nat.mod (Nat.add (Nat.mul x b) z) 23) 0 || ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_hit_sound {b P z M19 k : ℕ} {xs : List ℕ} (hxs : ∀ x ∈ xs, 0 < x) (hb : 529 ≤ b)
    (h : a088647h4b_hit b z xs = true) : a088647h4b_Good b P xs (z + (M19*23)*k) := by
  induction xs with
  | nil => change false = true at h; cases h
  | cons x xs ih =>
    change (Nat.beq ((x*b+z)%23) 0 || a088647h4b_hit b z xs) = true at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · have h0 : (x*b+z)%23 = 0 := Nat.eq_of_beq_eq_true h
      have hle : b ≤ x*b := by simpa using Nat.mul_le_mul_right b (hxs x List.mem_cons_self)
      refine ⟨x, List.mem_cons_self, 23, by norm_num, Or.inl (by omega), ?_⟩
      rw [show x*b+(z+(M19*23)*k) = (x*b+z) + 23*(M19*k) by ring, Nat.add_mul_mod_self_left, h0]
    · obtain ⟨y, hy, r, h1, h2, h3⟩ := ih (fun a ha => hxs a (List.mem_cons_of_mem _ ha)) h
      exact ⟨y, List.mem_cons_of_mem _ hy, r, h1, h2, h3⟩

/-! One sub-row: positions g + M*s, sieved by the masks, then gcd or certificate per survivor. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_subOK (b P M hi w : ℕ) (xs : List ℕ) (ms : List (ℕ × ℕ × ℕ))
    (H : List (ℕ × ℕ)) (g : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.div (Nat.sub hi g) M) 1) w &&
    a088647h4b_chk (fun s => a088647h4b_gcdOK b P xs (Nat.add g (Nat.mul M s)) ||
        a088647h4b_hardOK b (Nat.add g (Nat.mul M s)) xs H)
      (a088647h4b_lv 18) 0 (a088647h4b_fsv g ms (Nat.sub (Nat.pow 2 (Nat.add (Nat.div (Nat.sub hi g) M) 1)) 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_subOK_sound {b P M hi w : ℕ} {xs : List ℕ} {rs : List (ℕ × ℕ)} {H : List (ℕ × ℕ)} {g : ℕ}
    (hxs : ∀ x ∈ xs, 0 < x) (hr : rs.all (a088647h4b_ruleOK b M) = true)
    (h : a088647h4b_subOK b P M hi w xs (a088647h4b_fmasks b w xs rs) H g = true) :
    ∀ s, s < (hi-g)/M+1 → a088647h4b_Good b P xs (g+M*s) := by
  change (Nat.ble ((hi-g)/M+1) w && a088647h4b_chk _ (a088647h4b_lv 18) 0
    (a088647h4b_fsv g (a088647h4b_fmasks b w xs rs) (2^((hi-g)/M+1)-1))) = true at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hw, hc⟩ := h
  have hw' : (hi-g)/M+1 ≤ w := Nat.le_of_ble_eq_true hw
  rw [a088647h4b_fmasks_eq, a088647h4b_fsv_eq] at hc
  intro s hs
  cases hbit : ((a088647h4b_masks b w xs rs).foldl (a088647h4b_maskStep g) (2^((hi-g)/M+1)-1)).testBit s with
  | false =>
    exact a088647h4b_fold_sound hxs (by omega) hr (by simp [a088647h4b_ones_bit, hs]) hbit
  | true =>
    have hg := a088647h4b_chk_sound _ 18 0 _ s hc hbit
    rw [Nat.zero_add, Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · exact a088647h4b_gcdOK_sound hg
    · exact a088647h4b_hardOK_sound hg

/-! One row of the wheel modulo M19, split into 23 sub-rows modulo M = 23 * M19. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_allRec (p : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun j _ ih => p j && ih) l

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_allRec_mem {p : ℕ → Bool} {l : List ℕ} (h : a088647h4b_allRec p l = true) :
    ∀ j ∈ l, p j = true := by
  induction l with
  | nil => intro j hj; cases hj
  | cons a l ih =>
    change (p a && a088647h4b_allRec p l) = true at h
    rw [Bool.and_eq_true] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact ih h.2 j hj

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4b_rowOK (b P M19 M hi w : ℕ) (xs : List ℕ) (ms : List (ℕ × ℕ × ℕ))
    (row : ℕ × List (ℕ × ℕ)) : Bool :=
  a088647h4b_allRec (fun j => a088647h4b_hit b (Nat.add row.1 (Nat.mul M19 j)) xs ||
    a088647h4b_subOK b P M hi w xs ms row.2 (Nat.add row.1 (Nat.mul M19 j))) (List.range 23)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_rowOK_sound {b P M19 M hi w : ℕ} {xs : List ℕ} {rs : List (ℕ × ℕ)}
    (hxs : ∀ x ∈ xs, 0 < x) (hb : 529 ≤ b) (hM : M = M19*23) (hM19 : 0 < M19)
    (hr : rs.all (a088647h4b_ruleOK b M) = true) (row : ℕ × List (ℕ × ℕ))
    (h : a088647h4b_rowOK b P M19 M hi w xs (a088647h4b_fmasks b w xs rs) row = true) :
    ∀ t, t < (hi-row.1)/M19+1 → a088647h4b_Good b P xs (row.1+M19*t) := by
  intro t ht
  have hj := a088647h4b_allRec_mem h (t%23) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rw [Bool.or_eq_true] at hj
  have hsplit : row.1+M19*t = (row.1+M19*(t%23)) + M*(t/23) := by
    have := Nat.mod_add_div t 23
    rw [hM]
    calc row.1+M19*t = row.1+M19*(t%23+23*(t/23)) := by rw [this]
      _ = _ := by ring
  rw [hsplit]
  rcases hj with hj | hj
  · rw [hM]; exact a088647h4b_hit_sound hxs hb hj
  · apply a088647h4b_subOK_sound hxs hr hj
    have h1 : t ≤ (hi-row.1)/M19 := by omega
    have h2 : M19*t ≤ hi-row.1 := by
      have := (Nat.le_div_iff_mul_le hM19).mp h1
      rw [Nat.mul_comm]; exact this
    have h3 : M19*t = M19*(t%23) + M*(t/23) := by
      have := Nat.mod_add_div t 23
      rw [hM]
      calc M19*t = M19*(t%23+23*(t/23)) := by rw [this]
        _ = _ := by ring
    have hMpos : 0 < M := by rw [hM]; omega
    have h4 : M*(t/23) ≤ hi - (row.1+M19*(t%23)) := by omega
    have h5 : t/23 ≤ (hi - (row.1+M19*(t%23)))/M :=
      (Nat.le_div_iff_mul_le hMpos).mpr (by rw [Nat.mul_comm]; exact h4)
    show t/23 < (hi - (row.1+M19*(t%23)))/M+1
    omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4b_rows_sound {b P M19 M hi w : ℕ} {xs : List ℕ} {rs : List (ℕ × ℕ)}
    (hxs : ∀ x ∈ xs, 0 < x) (hb : 529 ≤ b) (hM : M = M19*23) (hM19 : 0 < M19)
    (hr : rs.all (a088647h4b_ruleOK b M) = true) (rows : List (ℕ × List (ℕ × ℕ)))
    (h : rows.all (a088647h4b_rowOK b P M19 M hi w xs (a088647h4b_fmasks b w xs rs)) = true) :
    a088647h4b_RowsGood b P M19 hi xs (rows.map Prod.fst) := by
  intro f hf t ht
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hf
  exact a088647h4b_rowOK_sound hxs hb hM hM19 hr row (List.all_eq_true.mp h row hrow) t ht

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_xs : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_rs : List (ℕ × ℕ) := [(29,12),(31,26),(37,1),(41,2),(43,18),(47,26),(53,30),(59,12),(61,55),(67,64),(71,61),(73,66),(79,29),(83,31),(89,76),(97,95),(101,64),(103,67),(107,75),(109,45),(113,70),(127,35),(131,1),(137,64),(139,105),(149,12),(151,40),(157,121),(163,128),(167,49),(173,68),(179,17),(181,41),(191,189),(193,33),(197,60),(199,63),(211,50),(223,129),(227,189),(229,58),(233,101),(239,34),(241,9),(251,172),(257,81),(263,168),(269,145),(271,129),(277,161),(281,235),(283,177),(293,222),(307,244),(311,189),(313,216),(317,316),(331,302),(337,320),(347,181),(349,142),(353,338),(359,28),(367,269),(373,110),(379,159),(383,214),(389,23),(397,339),(401,143),(409,256),(419,198),(421,77),(431,310),(433,397),(439,425),(443,300),(449,237),(457,141),(461,129),(463,328),(467,40),(479,437),(487,227),(491,37),(499,489),(503,238),(509,467),(521,7),(523,282),(541,262),(547,508),(557,184),(563,368),(569,288),(571,542),(577,311),(587,293),(593,75),(599,476),(601,122),(607,342),(613,607),(617,435),(619,255),(631,275),(641,159),(643,258),(647,499),(653,145),(659,437),(661,395),(673,424),(677,426),(683,333),(691,202),(701,297),(709,218),(719,520),(727,127),(733,686),(739,581),(743,592),(751,611),(757,260),(761,548),(769,469),(773,34),(787,126),(797,670),(809,593),(811,629),(821,32),(823,63),(827,574),(829,306),(839,388),(853,588),(857,715),(859,200),(863,813),(877,810),(881,128),(883,391),(887,425),(907,77),(911,660),(919,893),(929,202),(937,733),(941,126),(947,295),(953,165),(967,236),(971,938),(977,491),(983,186),(991,907),(997,917),(1009,177),(1013,650),(1019,962),(1021,689),(1031,571),(1033,129),(1039,480),(1049,633),(1051,997),(1061,631),(1063,354),(1069,948),(1087,550),(1091,704),(1093,415),(1097,784),(1103,527),(1109,302),(1117,422),(1123,193),(1129,229),(1151,913),(1153,1066),(1163,53),(1171,6),(1181,473),(1187,271),(1193,289),(1201,796),(1213,213),(1217,277),(1223,520),(1229,634),(1231,382),(1237,201),(1249,722),(1259,182),(1277,391),(1279,833),(1283,633),(1289,775),(1291,259),(1297,1086),(1301,813),(1303,199),(1307,700),(1319,269),(1321,823),(1327,528),(1361,297),(1367,369),(1373,986),(1381,572),(1399,153),(1409,934),(1423,1105),(1427,246),(1429,1308),(1433,841),(1439,1176),(1447,1352),(1451,850),(1453,711),(1459,134),(1471,1120),(1481,933),(1483,353),(1487,1199),(1489,1269),(1493,575),(1499,1226),(1511,1018),(1523,880),(1531,1349),(1543,797),(1549,734),(1553,1540),(1559,1507),(1567,993),(1571,1237),(1579,367),(1583,1008),(1597,1526),(1601,1285),(1607,1177),(1609,792),(1613,997),(1619,510),(1621,212),(1627,823),(1637,1622),(1657,376),(1663,1444),(1667,137),(1669,756),(1693,1445),(1697,555),(1699,1602),(1709,171),(1721,196),(1723,673),(1733,1010),(1741,738),(1747,697),(1753,732),(1759,702),(1777,666),(1783,1415),(1787,1696),(1789,1578),(1801,1080),(1811,1172),(1823,1232),(1831,970),(1847,709),(1861,1290),(1867,1451),(1871,1115),(1873,199),(1877,297),(1879,1219),(1889,653),(1901,560),(1907,930),(1913,1233),(1931,1039),(1933,1116),(1949,653),(1951,25),(1973,1700),(1979,1791),(1987,282),(1993,32),(1997,1165),(1999,72)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_gs : List ℕ := [2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281,24317,24329,24337,24359,24371,24373,24379,24391,24407,24413,24419,24421,24439,24443,24469,24473,24481,24499,24509,24517,24527,24533,24547,24551,24571,24593,24611,24623,24631,24659,24671,24677,24683,24691,24697,24709,24733,24749,24763,24767,24781,24793,24799,24809,24821,24841,24847,24851,24859,24877,24889,24907,24917,24919,24923,24943,24953,24967,24971,24977,24979,24989,25013,25031,25033,25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25169,25171,25183,25189,25219,25229,25237,25243,25247,25253,25261,25301,25303,25307,25309,25321,25339,25343,25349,25357,25367,25373,25391,25409,25411,25423,25439,25447,25453,25457,25463,25469,25471,25523,25537,25541,25561,25577,25579,25583,25589,25601,25603,25609,25621,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25741,25747,25759,25763,25771,25793,25799,25801,25819,25841,25847,25849,25867,25873,25889,25903,25913,25919,25931,25933,25939,25943,25951,25969,25981,25997,25999,26003,26017,26021,26029,26041,26053,26083,26099,26107,26111,26113,26119,26141,26153,26161,26171,26177,26183,26189,26203,26209,26227,26237,26249,26251,26261,26263,26267,26293,26297,26309,26317,26321,26339,26347,26357,26371,26387,26393,26399,26407,26417,26423,26431,26437,26449,26459,26479,26489,26497,26501,26513,26539,26557,26561,26573,26591,26597,26627,26633,26641,26647,26669,26681,26683,26687,26693,26699,26701,26711,26713,26717,26723,26729,26731,26737,26759,26777,26783,26801,26813,26821,26833,26839,26849,26861,26863,26879,26881,26891,26893,26903,26921,26927,26947,26951,26953,26959,26981,26987,26993,27011,27017,27031,27043,27059,27061,27067,27073,27077,27091,27103,27107,27109,27127,27143,27179,27191,27197,27211,27239,27241,27253,27259,27271,27277,27281,27283,27299,27329,27337,27361,27367,27397,27407,27409,27427,27431,27437,27449,27457,27479,27481,27487,27509,27527,27529,27539,27541,27551,27581,27583,27611,27617,27631,27647,27653,27673,27689,27691,27697,27701,27733,27737,27739,27743,27749,27751,27763,27767,27773,27779,27791,27793,27799,27803,27809,27817,27823,27827,27847,27851,27883,27893,27901,27917,27919,27941,27943,27947,27953,27961,27967,27983,27997,28001,28019,28027,28031,28051,28057,28069,28081,28087,28097,28099,28109,28111,28123,28151,28163,28181,28183,28201,28211,28219,28229,28277,28279,28283,28289,28297,28307,28309,28319,28349,28351,28387,28393,28403,28409,28411,28429,28433,28439,28447,28463,28477,28493,28499,28513,28517,28537,28541,28547,28549,28559,28571,28573,28579,28591,28597,28603,28607,28619,28621,28627,28631,28643,28649,28657,28661,28663,28669,28687,28697,28703,28711,28723,28729,28751,28753,28759,28771,28789,28793,28807,28813,28817,28837,28843,28859,28867,28871,28879,28901,28909,28921,28927,28933,28949,28961,28979,29009,29017,29021,29023,29027,29033,29059,29063,29077,29101,29123,29129,29131,29137,29147,29153,29167,29173,29179,29191,29201,29207,29209,29221,29231,29243,29251,29269,29287,29297,29303,29311,29327,29333,29339,29347,29363,29383,29387,29389,29399,29401,29411,29423,29429,29437,29443,29453,29473,29483,29501,29527,29531,29537,29567,29569,29573,29581,29587,29599,29611,29629,29633,29641,29663,29669,29671,29683,29717,29723,29741,29753,29759,29761,29789,29803,29819,29833,29837,29851,29863,29867,29873,29879,29881,29917,29921,29927,29947,29959,29983,29989,30011,30013,30029,30047,30059,30071,30089,30091,30097,30103,30109,30113,30119,30133,30137,30139,30161,30169,30181,30187,30197,30203,30211,30223,30241,30253,30259,30269,30271,30293,30307,30313,30319,30323,30341,30347,30367,30389,30391,30403,30427,30431,30449,30467,30469,30491,30493,30497,30509,30517,30529,30539,30553,30557,30559,30577,30593,30631,30637,30643,30649,30661,30671,30677,30689,30697,30703,30707,30713,30727,30757,30763,30773,30781,30803,30809,30817,30829,30839,30841,30851,30853,30859,30869,30871,30881,30893,30911,30931,30937,30941,30949,30971,30977,30983,31013,31019,31033,31039,31051,31063,31069,31079,31081,31091,31121,31123,31139,31147,31151,31153,31159,31177,31181,31183,31189,31193,31219,31223,31231,31237,31247,31249,31253,31259,31267,31271,31277,31307,31319,31321,31327,31333,31337,31357,31379,31387,31391,31393,31397,31469,31477,31481,31489,31511,31513,31517,31531,31541,31543,31547,31567,31573,31583,31601,31607,31627,31643,31649,31657,31663,31667,31687,31699,31721,31723,31727,31729,31741,31751,31769,31771,31793,31799,31817,31847,31849,31859,31873,31883,31891,31907,31957,31963,31973,31981,31991,32003,32009,32027,32029,32051,32057,32059,32063,32069,32077,32083,32089,32099,32117,32119,32141,32143,32159,32173,32183,32189,32191,32203,32213,32233,32237,32251,32257,32261,32297,32299,32303,32309,32321,32323,32327,32341,32353,32359,32363,32369,32371,32377,32381,32401,32411,32413,32423,32429,32441,32443,32467,32479,32491,32497,32503,32507,32531,32533,32537,32561,32563,32569,32573,32579,32587,32603,32609,32611,32621,32633,32647,32653,32687,32693,32707,32713,32717,32719,32749,32771,32779,32783,32789,32797,32801,32803,32831,32833,32839,32843,32869,32887,32909,32911,32917,32933,32939,32941,32957,32969,32971,32983,32987,32993,32999,33013,33023,33029,33037,33049,33053,33071,33073,33083,33091,33107,33113,33119,33149,33151,33161,33179,33181,33191,33199,33203,33211,33223,33247,33287,33289,33301,33311,33317,33329,33331,33343,33347,33349,33353,33359,33377,33391,33403,33409,33413,33427,33457,33461,33469,33479,33487,33493,33503,33521,33529,33533,33547,33563,33569,33577,33581,33587,33589,33599,33601,33613,33617,33619,33623,33629,33637,33641,33647,33679,33703,33713,33721,33739,33749,33751,33757,33767,33769,33773,33791,33797,33809,33811,33827,33829,33851,33857,33863,33871,33889,33893,33911,33923,33931,33937,33941,33961,33967,33997,34019,34031,34033,34039,34057,34061,34123,34127,34129,34141,34147,34157,34159,34171,34183,34211,34213,34217,34231,34253,34259,34261,34267,34273,34283,34297,34301,34303,34313,34319,34327,34337,34351,34361,34367,34369,34381,34403,34421,34429,34439,34457,34469,34471,34483,34487,34499,34501,34511,34513,34519,34537,34543,34549,34583,34589,34591,34603,34607,34613,34631,34649,34651,34667,34673,34679,34687,34693,34703,34721,34729,34739,34747,34757,34759,34763,34781,34807,34819,34841,34843,34847,34849,34871,34877,34883,34897,34913,34919,34939,34949,34961,34963,34981,35023,35027,35051,35053,35059,35069,35081,35083,35089,35099,35107,35111,35117,35129,35141,35149,35153,35159,35171,35201,35221,35227,35251,35257,35267,35279,35281,35291,35311,35317,35323,35327,35339,35353,35363,35381,35393,35401,35407,35419,35423,35437,35447,35449,35461,35491,35507,35509,35521,35527,35531,35533,35537,35543,35569,35573,35591,35593,35597,35603,35617,35671,35677,35729,35731,35747,35753,35759,35771,35797,35801,35803,35809,35831,35837,35839,35851,35863,35869,35879,35897,35899,35911,35923,35933,35951,35963,35969,35977,35983,35993,35999,36007,36011,36013,36017,36037,36061,36067,36073,36083,36097,36107,36109,36131,36137,36151,36161,36187,36191,36209,36217,36229,36241,36251,36263,36269,36277,36293,36299,36307,36313,36319,36341,36343,36353,36373,36383,36389,36433,36451,36457,36467,36469,36473,36479,36493,36497,36523,36527,36529,36541,36551,36559,36563,36571,36583,36587,36599,36607,36629,36637,36643,36653,36671,36677,36683,36691,36697,36709,36713,36721,36739,36749,36761,36767,36779,36781,36787,36791,36793,36809,36821,36833,36847,36857,36871,36877,36887,36899,36901,36913,36919,36923,36929,36931,36943,36947,36973,36979,36997,37003,37013,37019,37021,37039,37049,37057,37061,37087,37097,37117,37123,37139,37159,37171,37181,37189,37199,37201,37217,37223,37243,37253,37273,37277,37307,37309,37313,37321,37337,37339,37357,37361,37363,37369,37379,37397,37409,37423,37441,37447,37463,37483,37489,37493,37501,37507,37511,37517,37529,37537,37547,37549,37561,37567,37571,37573,37579,37589,37591,37607,37619,37633,37643,37649,37657,37663,37691,37693,37699,37717,37747,37781,37783,37799,37811,37813,37831,37847,37853,37861,37871,37879,37889,37897,37907,37951,37957,37963,37967,37987,37991,37993,37997,38011,38039,38047,38053,38069,38083,38113,38119,38149,38153,38167,38177,38183,38189,38197,38201,38219,38231,38237,38239,38261,38273,38281,38287,38299,38303,38317,38321,38327,38329,38333,38351,38371,38377,38393,38431,38447,38449,38453,38459,38461,38501,38543,38557,38561,38567,38569,38593,38603,38609,38611,38629,38639,38651,38653,38669,38671,38677,38693,38699,38707,38711,38713,38723,38729,38737,38747,38749,38767,38783,38791,38803,38821,38833,38839,38851,38861,38867,38873,38891,38903,38917,38921,38923,38933,38953,38959,38971,38977,38993,39019,39023,39041,39043,39047,39079,39089,39097,39103,39107,39113,39119,39133,39139,39157,39161,39163,39181,39191,39199,39209,39217,39227,39229,39233,39239,39241,39251,39293,39301,39313,39317,39323,39341,39343,39359,39367,39371,39373,39383,39397,39409,39419,39439,39443,39451,39461,39499,39503,39509,39511,39521,39541,39551,39563,39569,39581,39607,39619,39623,39631,39659,39667,39671,39679,39703,39709,39719,39727,39733,39749,39761,39769,39779,39791,39799,39821,39827,39829,39839,39841,39847,39857,39863,39869,39877,39883,39887,39901,39929,39937,39953,39971,39979,39983,39989,40009,40013,40031,40037,40039,40063,40087,40093,40099,40111,40123,40127,40129,40151,40153,40163,40169,40177,40189,40193,40213,40231,40237,40241,40253,40277,40283,40289,40343,40351,40357,40361,40387,40423,40427,40429,40433,40459,40471,40483,40487,40493,40499,40507,40519,40529,40531,40543,40559,40577,40583,40591,40597,40609,40627,40637,40639,40693,40697,40699,40709,40739,40751,40759,40763,40771,40787,40801,40813,40819,40823,40829,40841,40847,40849,40853,40867,40879,40883,40897,40903,40927,40933,40939,40949,40961,40973,40993,41011,41017,41023,41039,41047,41051,41057,41077,41081,41113,41117,41131,41141,41143,41149,41161,41177,41179,41183,41189,41201,41203,41213,41221,41227,41231,41233,41243,41257,41263,41269,41281,41299,41333,41341,41351,41357,41381,41387,41389,41399,41411,41413,41443,41453,41467,41479,41491,41507,41513,41519,41521,41539,41543,41549,41579,41593,41597,41603,41609,41611,41617,41621,41627,41641,41647,41651,41659,41669,41681,41687,41719,41729,41737,41759,41761,41771,41777,41801,41809,41813,41843,41849,41851,41863,41879,41887,41893,41897,41903,41911,41927,41941,41947,41953,41957,41959,41969,41981,41983,41999,42013,42017,42019,42023,42043,42061,42071,42073,42083,42089,42101,42131,42139,42157,42169,42179,42181,42187,42193,42197,42209,42221,42223,42227,42239,42257,42281,42283,42293,42299,42307,42323,42331,42337,42349,42359,42373,42379,42391,42397,42403,42407,42409,42433,42437,42443,42451,42457,42461,42463,42467,42473,42487,42491,42499,42509,42533,42557,42569,42571,42577,42589,42611,42641,42643,42649,42667,42677,42683,42689,42697,42701,42703,42709,42719,42727,42737,42743,42751,42767,42773,42787,42793,42797,42821,42829,42839,42841,42853,42859,42863,42899,42901,42923,42929,42937,42943,42953,42961,42967,42979,42989,43003,43013,43019,43037,43049,43051,43063,43067,43093,43103,43117,43133,43151,43159,43177,43189,43201,43207,43223,43237,43261,43271,43283,43291,43313,43319,43321,43331,43391,43397,43399,43403,43411,43427,43441,43451,43457,43481,43487,43499,43517,43541,43543,43573,43577,43579,43591,43597,43607,43609,43613,43627,43633,43649,43651,43661,43669,43691,43711,43717,43721,43753,43759,43777,43781,43783,43787,43789,43793,43801,43853,43867,43889,43891,43913,43933,43943,43951,43961,43963,43969,43973,43987,43991,43997,44017,44021,44027,44029,44041,44053,44059,44071,44087,44089,44101,44111,44119,44123,44129,44131,44159,44171,44179,44189,44201,44203,44207,44221,44249,44257,44263,44267,44269,44273,44279,44281,44293,44351,44357,44371,44381,44383,44389,44417,44449,44453,44483,44491,44497,44501,44507,44519,44531,44533,44537,44543,44549,44563,44579,44587,44617,44621,44623,44633,44641,44647,44651,44657,44683,44687,44699,44701,44711,44729,44741,44753,44771,44773,44777,44789,44797,44809,44819,44839,44843,44851,44867,44879,44887,44893,44909,44917,44927,44939,44953,44959,44963,44971,44983,44987,45007,45013,45053,45061,45077,45083,45119,45121,45127,45131,45137,45139,45161,45179,45181,45191,45197,45233,45247,45259,45263,45281,45289,45293,45307,45317,45319,45329,45337,45341,45343,45361,45377,45389,45403,45413,45427,45433,45439,45481,45491,45497,45503,45523,45533,45541,45553,45557,45569,45587,45589,45599,45613,45631,45641,45659,45667,45673,45677,45691,45697,45707,45737,45751,45757,45763,45767,45779,45817,45821,45823,45827,45833,45841,45853,45863,45869,45887,45893,45943,45949,45953,45959,45971,45979,45989,46021,46027,46049,46051,46061,46073,46091,46093,46099,46103,46133,46141,46147,46153,46171,46181,46183,46187,46199,46219,46229,46237,46261,46271,46273,46279,46301,46307,46309,46327,46337,46349,46351,46381,46399,46411,46439,46441,46447,46451,46457,46471,46477,46489,46499,46507,46511,46523,46549,46559,46567,46573,46589,46591,46601,46619,46633,46639,46643,46649,46663,46679,46681,46687,46691,46703,46723,46727,46747,46751,46757,46769,46771,46807,46811,46817,46819,46829,46831,46853,46861,46867,46877,46889,46901,46919,46933,46957,46993,46997,47017,47041,47051,47057,47059,47087,47093,47111,47119,47123,47129,47137,47143,47147,47149,47161,47189,47207,47221,47237,47251,47269,47279,47287,47293,47297,47303,47309,47317,47339,47351,47353,47363,47381,47387,47389,47407,47417,47419,47431,47441,47459,47491,47497,47501,47507,47513,47521,47527,47533,47543,47563,47569,47581,47591,47599,47609,47623,47629,47639,47653,47657,47659,47681,47699,47701,47711,47713,47717,47737,47741,47743,47777,47779,47791,47797,47807,47809,47819,47837,47843,47857,47869,47881,47903,47911,47917,47933,47939,47947,47951,47963,47969,47977,47981,48017,48023,48029,48049,48073,48079,48091,48109,48119,48121,48131,48157,48163,48179,48187,48193,48197,48221,48239,48247,48259,48271,48281,48299,48311,48313,48337,48341,48353,48371,48383,48397,48407,48409,48413,48437,48449,48463,48473,48479,48481,48487,48491,48497,48523,48527,48533,48539,48541,48563,48571,48589,48593,48611,48619,48623,48647,48649,48661,48673,48677,48679,48731,48733,48751,48757,48761,48767,48779,48781,48787,48799,48809,48817,48821,48823,48847,48857,48859,48869,48871,48883,48889,48907,48947,48953,48973,48989,48991,49003,49009,49019,49031,49033,49037,49043,49057,49069,49081,49103,49109,49117,49121,49123,49139,49157,49169,49171,49177,49193,49199,49201,49207,49211,49223,49253,49261,49277,49279,49297,49307,49331,49333,49339,49363,49367,49369,49391,49393,49409,49411,49417,49429,49433,49451,49459,49463,49477,49481,49499,49523,49529,49531,49537,49547,49549,49559,49597,49603,49613,49627,49633,49639,49663,49667,49669,49681,49697,49711,49727,49739,49741,49747,49757,49783,49787,49789,49801,49807,49811,49823,49831,49843,49853,49871,49877,49891,49919,49921,49927,49937,49939,49943,49957,49991,49993,49999,50021,50023,50033,50047,50051,50053,50069,50077,50087,50093,50101,50111,50119,50123,50129,50131,50147,50153,50159,50177,50207,50221,50227,50231,50261,50263,50273,50287,50291,50311,50321,50329,50333,50341,50359,50363,50377,50383,50387,50411,50417,50423,50441,50459,50461,50497,50503,50513,50527,50539,50543,50549,50551,50581,50587,50591,50593,50599,50627,50647,50651,50671,50683,50707,50723,50741,50753,50767,50773,50777,50789,50821,50833,50839,50849,50857,50867,50873,50891,50893,50909,50923,50929,50951,50957,50969,50971,50989,50993,51001,51031,51043,51047,51059,51061,51071,51109,51131,51133,51137,51151,51157,51169,51193,51197,51199,51203,51217,51229,51239,51241,51257,51263,51283,51287,51307,51329,51341,51343,51347,51349,51361,51383,51407,51413,51419,51421,51427,51431,51437,51439,51449,51461,51473,51479,51481,51487,51503,51511,51517,51521,51539,51551,51563,51577,51581,51593,51599,51607,51613,51631,51637,51647,51659,51673,51679,51683,51691,51713,51719,51721,51749,51767,51769,51787,51797,51803,51817,51827,51829,51839,51853,51859,51869,51871,51893,51899,51907,51913,51929,51941,51949,51971,51973,51977,51991,52009,52021,52027,52051,52057,52067,52069,52081,52103,52121,52127,52147,52153,52163,52177,52181,52183,52189,52201,52223,52237,52249,52253,52259,52267,52289,52291,52301,52313,52321,52361,52363,52369,52379,52387,52391,52433,52453,52457,52489,52501,52511,52517,52529,52541,52543,52553,52561,52567,52571,52579,52583,52609,52627,52631,52639,52667,52673,52691,52697,52709,52711,52721,52727,52733,52747,52757,52769,52783,52807,52813,52817,52837,52859,52861,52879,52883,52889,52901,52903,52919,52937,52951,52957,52963,52967,52973,52981,52999,53003,53017,53047,53051,53069,53077,53087,53089,53093,53101,53113,53117,53129,53147,53149,53161,53171,53173,53189,53197,53201,53231,53233,53239,53267,53269,53279,53281,53299,53309,53323,53327,53353,53359,53377,53381,53401,53407,53411,53419,53437,53441,53453,53479,53503,53507,53527,53549,53551,53569,53591,53593,53597,53609,53611,53617,53623,53629,53633,53639,53653,53657,53681,53693,53699,53717,53719,53731,53759,53773,53777,53783,53791,53813,53819,53831,53849,53857,53861,53881,53887,53891,53897,53899,53917,53923,53927,53939,53951,53959,53987,53993,54001,54011,54013,54037,54049,54059,54083,54091,54101,54121,54133,54139,54151,54163,54167,54181,54193,54217,54251,54269,54277,54287,54293,54311,54319,54323,54331,54347,54361,54367,54371,54377,54401,54403,54409,54413,54419,54421,54437,54443,54449,54469,54493,54497,54499,54503,54517,54521,54539,54541,54547,54559,54563,54577,54581,54583,54601,54617,54623,54629,54631,54647,54667,54673,54679,54709,54713,54721,54727,54751,54767,54773,54779,54787,54799,54829,54833,54851,54869,54877,54881,54907,54917,54919,54941,54949,54959,54973,54979,54983,55001,55009,55021,55049,55051,55057,55061,55073,55079,55103,55109,55117,55127,55147,55163,55171,55201,55207,55213,55217,55219,55229,55243,55249,55259,55291,55313,55331,55333,55337,55339,55343,55351,55373,55381,55399,55411,55439,55441,55457,55469,55487,55501,55511,55529,55541,55547,55579,55589,55603,55609,55619,55621,55631,55633,55639,55661,55663,55667,55673,55681,55691,55697,55711,55717,55721,55733,55763,55787,55793,55799,55807,55813,55817,55819,55823,55829,55837,55843,55849,55871,55889,55897,55901,55903,55921,55927,55931,55933,55949,55967,55987,55997,56003,56009,56039,56041,56053,56081,56087,56093,56099,56101,56113,56123,56131,56149,56167,56171,56179,56197,56207,56209,56237,56239,56249,56263,56267,56269,56299,56311,56333,56359,56369,56377,56383,56393,56401,56417,56431,56437,56443,56453,56467,56473,56477,56479,56489,56501,56503,56509,56519,56527,56531,56533,56543,56569,56591,56597,56599,56611,56629,56633,56659,56663,56671,56681,56687,56701,56711,56713,56731,56737,56747,56767,56773,56779,56783,56807,56809,56813,56821,56827,56843,56857,56873,56891,56893,56897,56909,56911,56921,56923,56929,56941,56951,56957,56963,56983,56989,56993,56999,57037,57041,57047,57059,57073,57077,57089,57097,57107,57119,57131,57139,57143,57149,57163,57173,57179,57191,57193,57203,57221,57223,57241,57251,57259,57269,57271,57283,57287,57301,57329,57331,57347,57349,57367,57373,57383,57389,57397,57413,57427,57457,57467,57487,57493,57503,57527,57529,57557,57559,57571,57587,57593,57601,57637,57641,57649,57653,57667,57679,57689,57697,57709,57713,57719,57727,57731,57737,57751,57773,57781,57787,57791,57793,57803,57809,57829,57839,57847,57853,57859,57881,57899,57901,57917,57923,57943,57947,57973,57977,57991,58013,58027,58031,58043,58049,58057,58061,58067,58073,58099,58109,58111,58129,58147,58151,58153,58169,58171,58189,58193,58199,58207,58211,58217,58229,58231,58237,58243,58271,58309,58313,58321,58337,58363,58367,58369,58379,58391,58393,58403,58411,58417,58427,58439,58441,58451,58453,58477,58481,58511,58537,58543,58549,58567,58573,58579,58601,58603,58613,58631,58657,58661,58679,58687,58693,58699,58711,58727,58733,58741,58757,58763,58771,58787,58789,58831,58889,58897,58901,58907,58909,58913,58921,58937,58943,58963,58967,58979,58991,58997,59009,59011,59021,59023,59029,59051,59053,59063,59069,59077,59083,59093,59107,59113,59119,59123,59141,59149,59159,59167,59183,59197,59207,59209,59219,59221,59233,59239,59243,59263,59273,59281,59333,59341,59351,59357,59359,59369,59377,59387,59393,59399,59407,59417,59419,59441,59443,59447,59453,59467,59471,59473,59497,59509,59513,59539,59557,59561,59567,59581,59611,59617,59621,59627,59629,59651,59659,59663,59669,59671,59693,59699,59707,59723,59729,59743,59747,59753,59771,59779,59791,59797,59809,59833,59863,59879,59887,59921,59929,59951,59957,59971,59981,59999,60013,60017,60029,60037,60041,60077,60083,60089,60091,60101,60103,60107,60127,60133,60139,60149,60161,60167,60169,60209,60217,60223,60251,60257,60259,60271,60289,60293,60317,60331,60337,60343,60353,60373,60383,60397,60413,60427,60443,60449,60457,60493,60497,60509,60521,60527,60539,60589,60601,60607,60611,60617,60623,60631,60637,60647,60649,60659,60661,60679,60689,60703,60719,60727,60733,60737,60757,60761,60763,60773,60779,60793,60811,60821,60859,60869,60887,60889,60899,60901,60913,60917,60919,60923,60937,60943,60953,60961,61001,61007,61027,61031,61043,61051,61057,61091,61099,61121,61129,61141,61151,61153,61169,61211,61223,61231,61253,61261,61283,61291,61297,61331,61333,61339,61343,61357,61363,61379,61381,61403,61409,61417,61441,61463,61469,61471,61483,61487,61493,61507,61511,61519,61543,61547,61553,61559,61561,61583,61603,61609,61613,61627,61631,61637,61643,61651,61657,61667,61673,61681,61687,61703,61717,61723,61729,61751,61757,61781,61813,61819,61837,61843,61861,61871,61879,61909,61927,61933,61949,61961,61967,61979,61981,61987,61991,62003,62011,62017,62039,62047,62053,62057,62071,62081,62099,62119,62129,62131,62137,62141,62143,62171,62189,62191,62201,62207,62213,62219,62233,62273,62297,62299,62303,62311,62323,62327,62347,62351,62383,62401,62417,62423,62459,62467,62473,62477,62483,62497,62501,62507,62533,62539,62549,62563,62581,62591,62597,62603,62617,62627,62633,62639,62653,62659,62683,62687,62701,62723,62731,62743,62753,62761,62773,62791,62801,62819,62827,62851,62861,62869,62873,62897,62903,62921,62927,62929,62939,62969,62971,62981,62983,62987,62989,63029,63031,63059,63067,63073,63079,63097,63103,63113,63127,63131,63149,63179,63197,63199,63211,63241,63247,63277,63281,63299,63311,63313,63317,63331,63337,63347,63353,63361,63367,63377,63389,63391,63397,63409,63419,63421,63439,63443,63463,63467,63473,63487,63493,63499,63521,63527,63533,63541,63559,63577,63587,63589,63599,63601,63607,63611,63617,63629,63647,63649,63659,63667,63671,63689,63691,63697,63703,63709,63719,63727,63737,63743,63761,63773,63781,63793,63799,63803,63809,63823,63839,63841,63853,63857,63863,63901,63907,63913,63929,63949,63977,63997,64007,64013,64019,64033,64037,64063,64067,64081,64091,64109,64123,64151,64153,64157,64171,64187,64189,64217,64223,64231,64237,64271,64279,64283,64301,64303,64319,64327,64333,64373,64381,64399,64403,64433,64439,64451,64453,64483,64489,64499,64513,64553,64567,64577,64579,64591,64601,64609,64613,64621,64627,64633,64661,64663,64667,64679,64693,64709,64717,64747,64763,64781,64783,64793,64811,64817,64849,64853,64871,64877,64879,64891,64901,64919,64921,64927,64937,64951,64969,64997,65003,65011,65027,65029,65033,65053,65063,65071,65089,65099,65101,65111,65119,65123,65129,65141,65147,65167,65171,65173,65179,65183,65203,65213,65239,65257,65267,65269,65287,65293,65309,65323,65327,65353,65357,65371,65381,65393,65407,65413,65419,65423,65437,65447,65449,65479,65497,65519,65521,65537,65539,65543,65551,65557,65563,65579,65581,65587,65599,65609,65617,65629,65633,65647,65651,65657,65677,65687,65699,65701,65707,65713,65717,65719,65729,65731,65761,65777,65789,65809,65827,65831,65837,65839,65843,65851,65867,65881,65899,65921,65927,65929,65951,65957,65963,65981,65983,65993,66029,66037,66041,66047,66067,66071,66083,66089,66103,66107,66109,66137,66161,66169,66173,66179,66191,66221,66239,66271,66293,66301,66337,66343,66347,66359,66361,66373,66377,66383,66403,66413,66431,66449,66457,66463,66467,66491,66499,66509,66523,66529,66533,66541,66553,66569,66571,66587,66593,66601,66617,66629,66643,66653,66683,66697,66701,66713,66721,66733,66739,66749,66751,66763,66791,66797,66809,66821,66841,66851,66853,66863,66877,66883,66889,66919,66923,66931,66943,66947,66949,66959,66973,66977,67003,67021,67033,67043,67049,67057,67061,67073,67079,67103,67121,67129,67139,67141,67153,67157,67169,67181,67187,67189,67211,67213,67217,67219,67231,67247,67261,67271,67273,67289,67307,67339,67343,67349,67369,67391,67399,67409,67411,67421,67427,67429,67433,67447,67453,67477,67481,67489,67493,67499,67511,67523,67531,67537,67547,67559,67567,67577,67579,67589,67601,67607,67619,67631,67651,67679,67699,67709,67723,67733,67741,67751,67757,67759,67763,67777,67783,67789,67801,67807,67819,67829,67843,67853,67867,67883,67891,67901,67927,67931,67933,67939,67943,67957,67961,67967,67979,67987,67993,68023,68041,68053,68059,68071,68087,68099,68111,68113,68141,68147,68161,68171,68207,68209,68213,68219,68227,68239,68261,68279,68281,68311,68329,68351,68371,68389,68399,68437,68443,68447,68449,68473,68477,68483,68489,68491,68501,68507,68521,68531,68539,68543,68567,68581,68597,68611,68633,68639,68659,68669,68683,68687,68699,68711,68713,68729,68737,68743,68749,68767,68771,68777,68791,68813,68819,68821,68863,68879,68881,68891,68897,68899,68903,68909,68917,68927,68947,68963,68993,69001,69011,69019,69029,69031,69061,69067,69073,69109,69119,69127,69143,69149,69151,69163,69191,69193,69197,69203,69221,69233,69239,69247,69257,69259,69263,69313,69317,69337,69341,69371,69379,69383,69389,69401,69403,69427,69431,69439,69457,69463,69467,69473,69481,69491,69493,69497,69499,69539,69557,69593,69623,69653,69661,69677,69691,69697,69709,69737,69739,69761,69763,69767,69779,69809,69821,69827,69829,69833,69847,69857,69859,69877,69899,69911,69929,69931,69941,69959,69991,69997,70001,70003,70009,70019,70039,70051,70061,70067,70079,70099,70111,70117,70121,70123,70139,70141,70157,70163,70177,70181,70183,70199,70201,70207,70223,70229,70237,70241,70249,70271,70289,70297,70309,70313,70321,70327,70351,70373,70379,70381,70393,70423,70429,70439,70451,70457,70459,70481,70487,70489,70501,70507,70529,70537,70549,70571,70573,70583,70589,70607,70619,70621,70627,70639,70657,70663,70667,70687,70709,70717,70729,70753,70769,70783,70793,70823,70841,70843,70849,70853,70867,70877,70879,70891,70901,70913,70919,70921,70937,70949,70951,70957,70969,70979,70981,70991,70997,70999,71011,71023,71039,71059,71069,71081,71089,71119,71129,71143,71147,71153,71161,71167,71171,71191,71209,71233,71237,71249,71257,71261,71263,71287,71293,71317,71327,71329,71333,71339,71341,71347,71353,71359,71363,71387,71389,71399,71411,71413,71419,71429,71437,71443,71453,71471,71473,71479,71483,71503,71527,71537,71549,71551,71563,71569,71593,71597,71633,71647,71663,71671,71693,71699,71707,71711,71713,71719,71741,71761,71777,71789,71807,71809,71821,71837,71843,71849,71861,71867,71879,71881,71887,71899,71909,71917,71933,71941,71947,71963,71971,71983,71987,71993,71999,72019,72031,72043,72047,72053,72073,72077,72089,72091,72101,72103,72109,72139,72161,72167,72169,72173,72211,72221,72223,72227,72229,72251,72253,72269,72271,72277,72287,72307,72313,72337,72341,72353,72367,72379,72383,72421,72431,72461,72467,72469,72481,72493,72497,72503,72533,72547,72551,72559,72577,72613,72617,72623,72643,72647,72649,72661,72671,72673,72679,72689,72701,72707,72719,72727,72733,72739,72763,72767,72797,72817,72823,72859,72869,72871,72883,72889,72893,72901,72907,72911,72923,72931,72937,72949,72953,72959,72973,72977,72997,73009,73013,73019,73037,73039,73043,73061,73063,73079,73091,73121,73127,73133,73141,73181,73189,73237,73243,73259,73277,73291,73303,73309,73327,73331,73351,73361,73363,73369,73379,73387,73417,73421,73433,73453,73459,73471,73477,73483,73517,73523,73529,73547,73553,73561,73571,73583,73589,73597,73607,73609,73613,73637,73643,73651,73673,73679,73681,73693,73699,73709,73721,73727,73751,73757,73771,73783,73819,73823,73847,73849,73859,73867,73877,73883,73897,73907,73939,73943,73951,73961,73973,73999,74017,74021,74027,74047,74051,74071,74077,74093,74099,74101,74131,74143,74149,74159,74161,74167,74177,74189,74197,74201,74203,74209,74219,74231,74257,74279,74287,74293,74297,74311,74317,74323,74353,74357,74363,74377,74381,74383,74411,74413,74419,74441,74449,74453,74471,74489,74507,74509,74521,74527,74531,74551,74561,74567,74573,74587,74597,74609,74611,74623,74653,74687,74699,74707,74713,74717,74719,74729,74731,74747,74759,74761,74771,74779,74797,74821,74827,74831,74843,74857,74861,74869,74873,74887,74891,74897,74903,74923,74929,74933,74941,74959,75011,75013,75017,75029,75037,75041,75079,75083,75109,75133,75149,75161,75167,75169,75181,75193,75209,75211,75217,75223,75227,75239,75253,75269,75277,75289,75307,75323,75329,75337,75347,75353,75367,75377,75389,75391,75401,75403,75407,75431,75437,75479,75503,75511,75521,75527,75533,75539,75541,75553,75557,75571,75577,75583,75611,75617,75619,75629,75641,75653,75659,75679,75683,75689,75703,75707,75709,75721,75731,75743,75767,75773,75781,75787,75793,75797,75821,75833,75853,75869,75883,75913,75931,75937,75941,75967,75979,75983,75989,75991,75997,76001,76003,76031,76039,76079,76081,76091,76099,76103,76123,76129,76147,76157,76159,76163,76207,76213,76231,76243,76249,76253,76259,76261,76283,76289,76303,76333,76343,76367,76369,76379,76387,76403,76421,76423,76441,76463,76471,76481,76487,76493,76507,76511,76519,76537,76541,76543,76561,76579,76597,76603,76607,76631,76649,76651,76667,76673,76679,76697,76717,76733,76753,76757,76771,76777,76781,76801,76819,76829,76831,76837,76847,76871,76873,76883,76907,76913,76919,76943,76949,76961,76963,76991,77003,77017,77023,77029,77041,77047,77069,77081,77093,77101,77137,77141,77153,77167,77171,77191,77201,77213,77237,77239,77243,77249,77261,77263,77267,77269,77279,77291,77317,77323,77339,77347,77351,77359,77369,77377,77383,77417,77419,77431,77447,77471,77477,77479,77489,77491,77509,77513,77521,77527,77543,77549,77551,77557,77563,77569,77573,77587,77591,77611,77617,77621,77641,77647,77659,77681,77687,77689,77699,77711,77713,77719,77723,77731,77743,77747,77761,77773,77783,77797,77801,77813,77839,77849,77863,77867,77893,77899,77929,77933,77951,77969,77977,77983,77999,78007,78017,78031,78041,78049,78059,78079,78101,78121,78137,78139,78157,78163,78167,78173,78179,78191,78193,78203,78229,78233,78241,78259,78277,78283,78301,78307,78311,78317,78341,78347,78367,78401,78427,78437,78439,78467,78479,78487,78497,78509,78511,78517,78539,78541,78553,78569,78571,78577,78583,78593,78607,78623,78643,78649,78653,78691,78697,78707,78713,78721,78737,78779,78781,78787,78791,78797,78803,78809,78823,78839,78853,78857,78877,78887,78889,78893,78901,78919,78929,78941,78977,78979,78989,79031,79039,79043,79063,79087,79103,79111,79133,79139,79147,79151,79153,79159,79181,79187,79193,79201,79229,79231,79241,79259,79273,79279,79283,79301,79309,79319,79333,79337,79349,79357,79367,79379,79393,79397,79399,79411,79423,79427,79433,79451,79481,79493,79531,79537,79549,79559,79561,79579,79589,79601,79609,79613,79621,79627,79631,79633,79657,79669,79687,79691,79693,79697,79699,79757,79769,79777,79801,79811,79813,79817,79823,79829,79841,79843,79847,79861,79867,79873,79889,79901,79903,79907,79939,79943,79967,79973,79979,79987,79997,79999,80021,80039,80051,80071,80077,80107,80111,80141,80147,80149,80153,80167,80173,80177,80191,80207,80209,80221,80231,80233,80239,80251,80263,80273,80279,80287,80309,80317,80329,80341,80347,80363,80369,80387,80407,80429,80447,80449,80471,80473,80489,80491,80513,80527,80537,80557,80567,80599,80603,80611,80621,80627,80629,80651,80657,80669,80671,80677,80681,80683,80687,80701,80713,80737,80747,80749,80761,80777,80779,80783,80789,80803,80809,80819,80831,80833,80849,80863,80897,80909,80911,80917,80923,80929,80933,80953,80963,80989,81001,81013,81017,81019,81023,81031,81041,81043,81047,81049,81071,81077,81083,81097,81101,81119,81131,81157,81163,81173,81181,81197,81199,81203,81223,81233,81239,81281,81283,81293,81299,81307,81331,81343,81349,81353,81359,81371,81373,81401,81409,81421,81439,81457,81463,81509,81517,81527,81533,81547,81551,81553,81559,81563,81569,81611,81619,81629,81637,81647,81649,81667,81671,81677,81689,81701,81703,81707,81727,81737,81749,81761,81769,81773,81799,81817,81839,81847,81853,81869,81883,81899,81901,81919,81929,81931,81937,81943,81953,81967,81971,81973,82003,82007,82009,82013,82021,82031,82037,82039,82051,82067,82073,82129,82139,82141,82153,82163,82171,82183,82189,82193,82207,82217,82219,82223,82231,82237,82241,82261,82267,82279,82301,82307,82339,82349,82351,82361,82373,82387,82393,82421,82457,82463,82469,82471,82483,82487,82493,82499,82507,82529,82531,82549,82559,82561,82567,82571,82591,82601,82609,82613,82619,82633,82651,82657,82699,82721,82723,82727,82729,82757,82759,82763,82781,82787,82793,82799,82811,82813,82837,82847,82883,82889,82891,82903,82913,82939,82963,82981,82997,83003,83009,83023,83047,83059,83063,83071,83077,83089,83093,83101,83117,83137,83177,83203,83207,83219,83221,83227,83231,83233,83243,83257,83267,83269,83273,83299,83311,83339,83341,83357,83383,83389,83399,83401,83407,83417,83423,83431,83437,83443,83449,83459,83471,83477,83497,83537,83557,83561,83563,83579,83591,83597,83609,83617,83621,83639,83641,83653,83663,83689,83701,83717,83719,83737,83761,83773,83777,83791,83813,83833,83843,83857,83869,83873,83891,83903,83911,83921,83933,83939,83969,83983,83987,84011,84017,84047,84053,84059,84061,84067,84089,84121,84127,84131,84137,84143,84163,84179,84181,84191,84199,84211,84221,84223,84229,84239,84247,84263,84299,84307,84313,84317,84319,84347,84349,84377,84389,84391,84401,84407,84421,84431,84437,84443,84449,84457,84463,84467,84481,84499,84503,84509,84521,84523,84533,84551,84559,84589,84629,84631,84649,84653,84659,84673,84691,84697,84701,84713,84719,84731,84737,84751,84761,84787,84793,84809,84811,84827,84857,84859,84869,84871,84913,84919,84947,84961,84967,84977,84979,84991,85009,85021,85027,85037,85049,85061,85081,85087,85091,85093,85103,85109,85121,85133,85147,85159,85193,85199,85201,85213,85223,85229,85237,85243,85247,85259,85297,85303,85313,85331,85333,85361,85363,85369,85381,85411,85427,85429,85439,85447,85451,85453,85469,85487,85513,85517,85523,85531,85549,85571,85577,85597,85601,85607,85619,85621,85627,85639,85643,85661,85667,85669,85691,85703,85711,85717,85733,85751,85781,85793,85817,85819,85829,85831,85837,85843,85847,85853,85889,85903,85909,85931,85933,85991,85999,86011,86017,86027,86029,86069,86077,86083,86111,86113,86117,86131,86137,86143,86161,86171,86179,86183,86197,86201,86209,86239,86243,86249,86257,86263,86269,86287,86291,86293,86297,86311,86323,86341,86351,86353,86357,86369,86371,86381,86389,86399,86413,86423,86441,86453,86461,86467,86477,86491,86501,86509,86531,86533,86539,86561,86573,86579,86587,86599,86627,86629,86677,86689,86693,86711,86719,86729,86743,86753,86767,86771,86783,86813,86837,86843,86851,86857,86861,86869,86923,86927,86929,86939,86951,86959,86969,86981,86993,87011,87013,87037,87041,87049,87071,87083,87103,87107,87119,87121,87133,87149,87151,87179,87181,87187,87211,87221,87223,87251,87253,87257,87277,87281,87293,87299,87313,87317,87323,87337,87359,87383,87403,87407,87421,87427,87433,87443,87473,87481,87491,87509,87511,87517,87523,87539,87541,87547,87553,87557,87559,87583,87587,87589,87613,87623,87629,87631,87641,87643,87649,87671,87679,87683,87691,87697,87701,87719,87721,87739,87743,87751,87767,87793,87797,87803,87811,87833,87853,87869,87877,87881,87887,87911,87917,87931,87943,87959,87961,87973,87977,87991,88001,88003,88007,88019,88037,88069,88079,88093,88117,88129,88169,88177,88211,88223,88237,88241,88259,88261,88289,88301,88321,88327,88337,88339,88379,88397,88411,88423,88427,88463,88469,88471,88493,88499,88513,88523,88547,88589,88591,88607,88609,88643,88651,88657,88661,88663,88667,88681,88721,88729,88741,88747,88771,88789,88793,88799,88801,88807,88811,88813,88817,88819,88843,88853,88861,88867,88873,88883,88897,88903,88919,88937,88951,88969,88993,88997,89003,89009,89017,89021,89041,89051,89057,89069,89071,89083,89087,89101,89107,89113,89119,89123,89137,89153,89189,89203,89209,89213,89227,89231,89237,89261,89269,89273,89293,89303,89317,89329,89363,89371,89381,89387,89393,89399,89413,89417,89431,89443,89449,89459,89477,89491,89501,89513,89519,89521,89527,89533,89561,89563,89567,89591,89597,89599,89603,89611,89627,89633,89653,89657,89659,89669,89671,89681,89689,89753,89759,89767,89779,89783,89797,89809,89819,89821,89833,89839,89849,89867,89891,89897,89899,89909,89917,89923,89939,89959,89963,89977,89983,89989,90001,90007,90011,90017,90019,90023,90031,90053,90059,90067,90071,90073,90089,90107,90121,90127,90149,90163,90173,90187,90191,90197,90199,90203,90217,90227,90239,90247,90263,90271,90281,90289,90313,90353,90359,90371,90373,90379,90397,90401,90403,90407,90437,90439,90469,90473,90481,90499,90511,90523,90527,90529,90533,90547,90583,90599,90617,90619,90631,90641,90647,90659,90677,90679,90697,90703,90709,90731,90749,90787,90793,90803,90821,90823,90833,90841,90847,90863,90887,90901,90907,90911,90917,90931,90947,90971,90977,90989,90997,91009,91019,91033,91079,91081,91097,91099,91121,91127,91129,91139,91141,91151,91153,91159,91163,91183,91193,91199,91229,91237,91243,91249,91253,91283,91291,91297,91303,91309,91331,91367,91369,91373,91381,91387,91393,91397,91411,91423,91433,91453,91457,91459,91463,91493,91499,91513,91529,91541,91571,91573,91577,91583,91591,91621,91631,91639,91673,91691,91703,91711,91733,91753,91757,91771,91781,91801,91807,91811,91813,91823,91837,91841,91867,91873,91909,91921,91939,91943,91951,91957,91961,91967,91969,91997,92003,92009,92033,92041,92051,92077,92083,92107,92111,92119,92143,92153,92173,92177,92179,92189,92203,92219,92221,92227,92233,92237,92243,92251,92269,92297,92311,92317,92333,92347,92353,92357,92363,92369,92377,92381,92383,92387,92399,92401,92413,92419,92431,92459,92461,92467,92479,92489,92503,92507,92551,92557,92567,92569,92581,92593,92623,92627,92639,92641,92647,92657,92669,92671,92681,92683,92693,92699,92707,92717,92723,92737,92753,92761,92767,92779,92789,92791,92801,92809,92821,92831,92849,92857,92861,92863,92867,92893,92899,92921,92927,92941,92951,92957,92959,92987,92993,93001,93047,93053,93059,93077,93083,93089,93097,93103,93113,93131,93133,93139,93151,93169,93179,93187,93199,93229,93239,93241,93251,93253,93257,93263,93281,93283,93287,93307,93319,93323,93329,93337,93371,93377,93383,93407,93419,93427,93463,93479,93481,93487,93491,93493,93497,93503,93523,93529,93553,93557,93559,93563,93581,93601,93607,93629,93637,93683,93701,93703,93719,93739,93761,93763,93787,93809,93811,93827,93851,93871,93887,93889,93893,93901,93911,93913,93923,93937,93941,93949,93967,93971,93979,93983,93997,94007,94009,94033,94049,94057,94063,94079,94099,94109,94111,94117,94121,94151,94153,94169,94201,94207,94219,94229,94253,94261,94273,94291,94307,94309,94321,94327,94331,94343,94349,94351,94379,94397,94399,94421,94427,94433,94439,94441,94447,94463,94477,94483,94513,94529,94531,94541,94543,94547,94559,94561,94573,94583,94597,94603,94613,94621,94649,94651,94687,94693,94709,94723,94727,94747,94771,94777,94781,94789,94793,94811,94819,94823,94837,94841,94847,94849,94873,94889,94903,94907,94933,94949,94951,94961,94993,94999,95003,95009,95021,95027,95063,95071,95083,95087,95089,95093,95101,95107,95111,95131,95143,95153,95177,95189,95191,95203,95213,95219,95231,95233,95239,95257,95261,95267,95273,95279,95287,95311,95317,95327,95339,95369,95383,95393,95401,95413,95419,95429,95441,95443,95461,95467,95471,95479,95483,95507,95527,95531,95539,95549,95561,95569,95581,95597,95603,95617,95621,95629,95633,95651,95701,95707,95713,95717,95723,95731,95737,95747,95773,95783,95789,95791,95801,95803,95813,95819,95857,95869,95873,95881,95891,95911,95917,95923,95929,95947,95957,95959,95971,95987,95989,96001,96013,96017,96043,96053,96059,96079,96097,96137,96149,96157,96167,96179,96181,96199,96211,96221,96223,96233,96259,96263,96269,96281,96289,96293,96323,96329,96331,96337,96353,96377,96401,96419,96431,96443,96451,96457,96461,96469,96479,96487,96493,96497,96517,96527,96553,96557,96581,96587,96589,96601,96643,96661,96667,96671,96697,96703,96731,96737,96739,96749,96757,96763,96769,96779,96787,96797,96799,96821,96823,96827,96847,96851,96857,96893,96907,96911,96931,96953,96959,96973,96979,96989,96997,97001,97003,97007,97021,97039,97073,97081,97103,97117,97127,97151,97157,97159,97169,97171,97177,97187,97213,97231,97241,97259,97283,97301,97303,97327,97367,97369,97373,97379,97381,97387,97397,97423,97429,97441,97453,97459,97463,97499,97501,97511,97523,97547,97549,97553,97561,97571,97577,97579,97583,97607,97609,97613,97649,97651,97673,97687,97711,97729,97771,97777,97787,97789,97813,97829,97841,97843,97847,97849,97859,97861,97871,97879,97883,97919,97927,97931,97943,97961,97967,97973,97987,98009,98011,98017,98041,98047,98057,98081,98101,98123,98129,98143,98179,98207,98213,98221,98227,98251,98257,98269,98297,98299,98317,98321,98323,98327,98347,98369,98377,98387,98389,98407,98411,98419,98429,98443,98453,98459,98467,98473,98479,98491,98507,98519,98533,98543,98561,98563,98573,98597,98621,98627,98639,98641,98663,98669,98689,98711,98713,98717,98729,98731,98737,98773,98779,98801,98807,98809,98837,98849,98867,98869,98873,98887,98893,98897,98899,98909,98911,98927,98929,98939,98947,98953,98963,98981,98993,98999,99013,99017,99023,99041,99053,99079,99083,99089,99103,99109,99119,99131,99133,99137,99139,99149,99173,99181,99191,99223,99233,99241,99251,99257,99259,99277,99289,99317,99347,99349,99367,99371,99377,99391,99397,99401,99409,99431,99439,99469,99487,99497,99523,99527,99529,99551,99559,99563,99571,99577,99581,99607,99611,99623,99643,99661,99667,99679,99689,99707,99709,99713,99719,99721,99733,99761,99767,99787,99793,99809,99817,99823,99829,99833,99839,99859,99871,99877,99881,99901,99907,99923,99929,99961,99971,99989,99991]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def a088647h4b_P : ℕ := a088647h4b_prod a088647h4b_gs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R0 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008469291,[(51346676732221,1658161),(54504226517611,1058107)]),
  (40000000811641,[]),
  (40000001322151,[]),
  (40000001832661,[(44944651602721,641057),(52257024800851,3316253),(66835940161861,1311617)]),
  (40000003364191,[(56971938944791,974713),(66231233919721,476611)]),
  (40000004385211,[]),
  (40000004895721,[(47952470336641,269387)]),
  (40000006937761,[(67957937508331,332467)]),
  (40000007958781,[]),
  (40000008529351,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R1 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009039861,[(53137938454471,271211)]),
  (40000001382211,[(50595292858981,7673261)]),
  (40000001892721,[(42729455859961,686267),(54545463022921,7272929)]),
  (40000002403231,[(63806611149151,5314819)]),
  (40000003934761,[]),
  (40000004955781,[]),
  (40000005466291,[(50040959659561,164201)]),
  (40000007508331,[]),
  (40000008679501,[]),
  (40000000511341,[(51840431493721,12533519)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R2 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001532361,[]),
  (40000002042871,[]),
  (40000004084911,[]),
  (40000005105931,[]),
  (40000005616441,[]),
  (40000007658481,[(49806665839801,35402951),(69086060674501,3458557)]),
  (40000008168991,[(49724830065781,17890421)]),
  (40000008739561,[]),
  (40000009250071,[]),
  (40000001081911,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R3 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002102931,[(53800517341441,1530227)]),
  (40000002613441,[(58875521755921,113149),(63728334861061,110339)]),
  (40000004655481,[(55573002445831,5290231)]),
  (40000005676501,[(54104800190311,339223),(56347998998161,650317),(57218895364501,1364183),(66412154849911,40321117)]),
  (40000006187011,[(48069517787161,1214453)]),
  (40000008229051,[]),
  (40000000090921,[]),
  (40000001111941,[(57619216405621,3529937)]),
  (40000001622451,[]),
  (40000003664491,[(66533622055771,9710707)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R4 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004175001,[]),
  (40000004685511,[(45380752517971,4589549)]),
  (40000006217041,[]),
  (40000007238061,[(41216280466231,6565807),(54996329358841,11134601),(65177909657731,1112567)]),
  (40000007748571,[(59849540661781,470959),(69093723519691,956513)]),
  (40000000661491,[(62640949161661,427993)]),
  (40000001682511,[]),
  (40000002193021,[]),
  (40000004235061,[(57401665181731,999023)]),
  (40000004745571,[(68270372030731,2214073)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R5 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005256081,[(51188791664881,1000199)]),
  (40000006787611,[(51682769309041,2790841)]),
  (40000007808631,[(51477321196171,3404729)]),
  (40000008319141,[]),
  (40000009370191,[(47506977749101,10441133)]),
  (40000000181011,[]),
  (40000000691521,[]),
  (40000002223051,[(62017784439481,843497)]),
  (40000003244071,[(50937451285591,1726937),(68424905990311,778223)]),
  (40000003754581,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R6 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005796621,[(62242626827251,31444789),(62819389794031,285533),(67520179657801,5063717)]),
  (40000006817641,[(60026491175521,120641)]),
  (40000007328151,[(41441837147581,12440479)]),
  (40000008889711,[(57871949606341,5096251),(69065391866341,21734749)]),
  (40000001232061,[]),
  (40000002253081,[]),
  (40000002763591,[(46537972111501,125803),(47643348783901,294703),(59890264675111,6302143)]),
  (40000004805631,[]),
  (40000005316141,[(42684219929221,244939),(44539809424981,6552773)]),
  (40000005826651,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R7 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007358181,[(44256037336381,1564921)]),
  (40000008379201,[]),
  (40000008411541,[]),
  (40000009432561,[(42497640808801,4442041)]),
  (40000000243381,[]),
  (40000002285421,[]),
  (40000003306441,[]),
  (40000003816951,[(43039721768221,229153),(69809973796741,1708573)]),
  (40000005858991,[]),
  (40000006369501,[(46752794751841,67152103),(57078415447231,244423)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R8 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006880011,[]),
  (40000008561691,[(45490983671311,208457),(67378984035541,671591)]),
  (40000009582711,[(58559105438011,21918301)]),
  (40000000393531,[]),
  (40000002435571,[(45506749241131,18557423)]),
  (40000002946081,[(67737090974731,13069009)]),
  (40000003456591,[]),
  (40000004988121,[(51134056046251,3721087)]),
  (40000006009141,[(53769879926941,145771)]),
  (40000006519651,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R9 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009132261,[]),
  (40000000453591,[]),
  (40000000964101,[]),
  (40000003006141,[]),
  (40000003516651,[]),
  (40000004027161,[]),
  (40000005558691,[(63704476568911,226169)]),
  (40000006579711,[]),
  (40000007090221,[]),
  (40000008651781,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R10 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009162291,[(56528484615781,954277)]),
  (40000000994131,[]),
  (40000002015151,[]),
  (40000002525661,[]),
  (40000004567701,[]),
  (40000005588721,[(43746811541611,4699967)]),
  (40000006099231,[(67146247211221,10015919)]),
  (40000008141271,[(54330611438281,977047)]),
  (40000008711841,[]),
  (40000009222351,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R11 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000033171,[(53794258971631,236329)]),
  (40000001564701,[]),
  (40000002585721,[]),
  (40000003096231,[(54304911914431,4962409),(61197327334321,2153507)]),
  (40000005138271,[(40870853006161,3850633),(57080043763921,114203)]),
  (40000006159291,[]),
  (40000006669801,[(62620372427791,1319167),(64344123737071,3838099)]),
  (40000000573711,[(64994898942151,1334339)]),
  (40000001594731,[(47698228461061,715919)]),
  (40000002105241,[(43120586372041,1148549)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R12 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004147281,[(42179990075401,11737553)]),
  (40000004657791,[(51499472137291,1100443)]),
  (40000005168301,[]),
  (40000006699831,[(68871560771191,298223)]),
  (40000007720851,[(44991526392991,108881),(55927897768921,1888907)]),
  (40000008231361,[]),
  (40000009282411,[]),
  (40000000093231,[(48237927410851,169259),(65771310147721,2273309),(67465797492271,2341459)]),
  (40000000603741,[(55033336741561,6337049)]),
  (40000002135271,[(57949617969421,2065559)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R13 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003156291,[(56030632320841,350219)]),
  (40000003666801,[(59846287183861,408959)]),
  (40000005708841,[(57624352138531,138883)]),
  (40000006729861,[]),
  (40000007240371,[]),
  (40000008861991,[(52684700861971,190529),(57274613569351,4484197)]),
  (40000009372501,[(63416457787861,1181413)]),
  (40000001714851,[]),
  (40000002735871,[(56527023235861,706747)]),
  (40000003246381,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R14 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005288421,[(57872363091721,8399927)]),
  (40000005798931,[]),
  (40000006309441,[(62173410352231,538411)]),
  (40000007840971,[(42371388052171,5589167),(61661336149591,7534649)]),
  (40000009464901,[]),
  (40000000786231,[(63477033465331,2428243)]),
  (40000001296741,[]),
  (40000003338781,[]),
  (40000004359801,[(69542262895591,116797)]),
  (40000004870311,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R15 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006912351,[]),
  (40000007422861,[(57662813123401,391693)]),
  (40000007933371,[(42863880204631,331897),(49116135483901,1937641),(53682216052951,12132739)]),
  (40000008503941,[(56786505411121,31908059)]),
  (40000000335781,[(57181003034641,554677),(62140124742181,509633)]),
  (40000001356801,[(49636653071491,383759),(54318858329221,2051233)]),
  (40000001867311,[(44505536971381,128483)]),
  (40000003909351,[(53686043406481,546097)]),
  (40000004930371,[]),
  (40000005440881,[(43846233216271,5753063)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R16 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007482921,[]),
  (40000007993431,[]),
  (40000009044481,[(56161312432711,755759),(61110191267611,1218367)]),
  (40000000365811,[(45900622483201,924437),(64521243472171,11427509)]),
  (40000000876321,[(41745634686241,556727),(69779407132921,7350983)]),
  (40000002918361,[]),
  (40000003428871,[(56200842753541,1253803)]),
  (40000003939381,[]),
  (40000005470911,[]),
  (40000006491931,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R17 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007002441,[(65426861665651,811649)]),
  (40000009615051,[(62227373033311,197105717)]),
  (40000000936381,[(50261797671571,846757),(54315851004901,183263)]),
  (40000001446891,[(41918124844081,4792789),(64608182874721,9360577)]),
  (40000003488931,[]),
  (40000003999441,[(60797933802091,998311),(66265319265631,672059)]),
  (40000004509951,[]),
  (40000006041481,[]),
  (40000007062501,[]),
  (40000007573011,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R18 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008624061,[(49601479563121,495181)]),
  (40000009134571,[(61025260872061,646273)]),
  (40000009645081,[(55149693564451,11225947),(58734563192791,841559)]),
  (40000001476921,[(43546586428831,828383),(59287602249361,1047689)]),
  (40000002497941,[]),
  (40000003008451,[]),
  (40000005050491,[]),
  (40000006071511,[(59642179011901,747619),(61317945954751,211297)]),
  (40000006582021,[]),
  (40000000485931,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R19 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001506951,[]),
  (40000002017461,[]),
  (40000004059501,[]),
  (40000004570011,[(54597756729001,758971)]),
  (40000005080521,[]),
  (40000006612051,[(58956401769751,2127077)]),
  (40000007633071,[(43934851776301,104347),(50515140871681,1523453)]),
  (40000008143581,[(46544854571701,3067849)]),
  (40000000065511,[]),
  (40000000576021,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R20 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001086531,[(48648593879371,915769)]),
  (40000002618061,[(44154544739791,178819)]),
  (40000003639081,[(47388887991931,773363)]),
  (40000004149591,[(47632088829811,1312153),(54411279768331,3642239)]),
  (40000006191631,[]),
  (40000007212651,[(52009930578091,1008779)]),
  (40000007723161,[(67603851110281,551723)]),
  (40000000636081,[(52920142911121,6008087)]),
  (40000001146591,[]),
  (40000001657101,[(56004247664851,72953651)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R21 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003188631,[(56016655099891,724807)]),
  (40000004209651,[]),
  (40000004720161,[]),
  (40000006762201,[(43577291232961,414467),(60539692018291,150151)]),
  (40000007783221,[(57451534836181,1905697)]),
  (40000008293731,[]),
  (40000008416161,[]),
  (40000000248001,[(55274596775191,6576571)]),
  (40000001269021,[(65549246620651,1163077)]),
  (40000001779531,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R22 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003821571,[(46708571317201,9903931)]),
  (40000004842591,[(69946080872461,1450147)]),
  (40000005353101,[]),
  (40000007395141,[]),
  (40000007905651,[]),
  (40000008476221,[(46945830389251,1326691)]),
  (40000008986731,[]),
  (40000000818571,[]),
  (40000001839591,[(57532385508391,1883857)]),
  (40000002350101,[(40583642397091,962789)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R23 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004392141,[(67113509050381,390437)]),
  (40000005413161,[]),
  (40000005923671,[(64266021087061,13429571)]),
  (40000007965711,[]),
  (40000009527271,[]),
  (40000000848601,[(52422083441521,6931877)]),
  (40000001359111,[(44109216829471,23576557)]),
  (40000003401151,[(48270511977481,265804481),(48489715271791,11260723)]),
  (40000003911661,[]),
  (40000004422171,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R24 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005953701,[]),
  (40000006974721,[(67545923813161,156071)]),
  (40000007485231,[(43627633347091,2150209)]),
  (40000008536281,[]),
  (40000009046791,[]),
  (40000009557301,[(43965844210081,405607)]),
  (40000001389141,[(41268226156951,795083)]),
  (40000002410161,[(57712305628771,650483)]),
  (40000002920671,[]),
  (40000004962711,[(61765003558051,216149)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R25 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005983731,[]),
  (40000006494241,[]),
  (40000008626371,[]),
  (40000000968721,[]),
  (40000001989741,[(68665379450461,1447123)]),
  (40000002500251,[(55317316462201,4430689)]),
  (40000004542291,[]),
  (40000005052801,[(42054098704411,151622659)]),
  (40000005563311,[(61083533038321,2046133)]),
  (40000007094841,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R26 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008115861,[]),
  (40000008686431,[(56579310515521,1129897)]),
  (40000009196941,[(46734348768901,4839997)]),
  (40000001539291,[(55028497531801,7958623)]),
  (40000002560311,[(58682711264971,3951169)]),
  (40000003070821,[(62765621686561,9871483)]),
  (40000005112861,[(44401084255321,170887)]),
  (40000005623371,[(57410464188871,2333399)]),
  (40000006133881,[(59849665143061,959773)]),
  (40000007665411,[(65603464584451,12477863)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R27 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008836581,[]),
  (40000009347091,[]),
  (40000001689441,[]),
  (40000002199951,[(43126163788501,8130673)]),
  (40000002710461,[]),
  (40000004241991,[(52662057165511,137197),(56623294165231,704731),(62623260507601,242449)]),
  (40000005263011,[]),
  (40000005773521,[]),
  (40000007815561,[(42750131822191,535741)]),
  (40000009407151,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R28 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000217971,[(45396917433661,305419),(49695441753751,7528151)]),
  (40000002260011,[]),
  (40000002770521,[(43408318641481,2735881),(49082278402951,241537),(57232578721111,760871)]),
  (40000003281031,[(47798554041031,144439)]),
  (40000004812561,[]),
  (40000005833581,[(48377996674801,6656927)]),
  (40000006344091,[]),
  (40000008386131,[]),
  (40000008425401,[(43882736134261,7739671)]),
  (40000000767751,[(52837297990501,171263),(66272784795241,446227)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R29 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001278261,[(49145703183601,1538461),(65995878555631,3589981)]),
  (40000001788771,[(50973697571821,151013),(69913234668301,1179989)]),
  (40000003320301,[]),
  (40000004341321,[(64819920302161,1189579)]),
  (40000004851831,[(44134313420221,1356473),(45605833990741,962587)]),
  (40000006893871,[]),
  (40000007914891,[(46059142366261,5985647)]),
  (40000008455431,[(47944471652101,1761853)]),
  (40000009476451,[]),
  (40000000287271,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R30 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002329311,[(55473190309561,170759)]),
  (40000003350331,[]),
  (40000003860841,[]),
  (40000005902881,[(51933127122901,211247),(57658999625251,1056779),(60923604889171,9663391)]),
  (40000006413391,[]),
  (40000006923901,[(50768622161281,12609271),(52891709707861,15690583)]),
  (40000009026001,[]),
  (40000000347331,[]),
  (40000000857841,[(45101116327291,1570913),(69367005394711,798379759)]),
  (40000002899881,[(56640500073181,1727057)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R31 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003920901,[]),
  (40000004431411,[(64827524949211,1144519),(65114199287161,10399261)]),
  (40000006473451,[]),
  (40000006983961,[]),
  (40000007494471,[]),
  (40000009056031,[]),
  (40000009566541,[]),
  (40000001908891,[]),
  (40000002419401,[(54029750431681,47302901)]),
  (40000002929911,[(60858662491651,213491)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R32 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004461441,[(43632780858691,2098427)]),
  (40000005482461,[]),
  (40000005992971,[(57518451207241,9585151),(58949853859921,483211)]),
  (40000008035011,[(67022267709421,11542203901)]),
  (40000009596571,[]),
  (40000000917901,[(48078610827271,8739869)]),
  (40000001428411,[]),
  (40000003470451,[(51791771108101,5513351),(52508636397241,873553)]),
  (40000004491471,[]),
  (40000005001981,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R33 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007044021,[(44549666037901,2392669)]),
  (40000007554531,[]),
  (40000008065041,[]),
  (40000009176151,[(45876934950871,7813297),(68859506532841,107507)]),
  (40000000497481,[]),
  (40000001007991,[]),
  (40000003050031,[(57321243866911,425273),(63209886867151,3858259)]),
  (40000003560541,[]),
  (40000004071051,[(65420078650951,9451843)]),
  (40000005602581,[(47757769166131,393401),(66225474542251,8262347)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R34 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006623601,[]),
  (40000007134111,[(40576353014221,278347),(68366226755851,409021),(69645674064991,1834999)]),
  (40000000047031,[(46701913555321,162553)]),
  (40000001068051,[]),
  (40000001578561,[(44891516446801,1313633),(45824374432861,382769),(56102282353141,194543),(61880280989551,1344869)]),
  (40000003620601,[(64067495228761,221827)]),
  (40000004131111,[(42285871875271,174049)]),
  (40000004641621,[(54696082558141,907481)]),
  (40000006173151,[]),
  (40000007194171,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R35 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007704681,[(45288608482141,151189)]),
  (40000000197181,[(41184506940601,9901343),(57406937775211,6771551),(62572430087191,2608103)]),
  (40000000707691,[]),
  (40000001218201,[(58187298256111,128399),(63558268801051,2626969),(65682442712911,7361999)]),
  (40000002749731,[(41754812466391,2463313)]),
  (40000003770751,[(51657236708101,894343)]),
  (40000004281261,[(40003263377101,4282177),(66689273597971,9326167)]),
  (40000006323301,[]),
  (40000007344321,[(60134623846321,214723)]),
  (40000007854831,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R36 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008922261,[]),
  (40000000243591,[]),
  (40000000754101,[(40470270824371,360947),(69825878225491,773863)]),
  (40000002796141,[(43246780029841,1882169)]),
  (40000003817161,[(54107320250371,2898053),(62787776524861,1707457)]),
  (40000004327671,[]),
  (40000006369711,[(68552333943481,11947717)]),
  (40000006880221,[]),
  (40000007390731,[]),
  (40000009492831,[(51707874811981,74589811)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R37 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000814161,[(53427087687361,2509061)]),
  (40000001324671,[]),
  (40000003366711,[(44836423995751,6835883)]),
  (40000004387731,[(66545873487481,944137)]),
  (40000004898241,[(52443155217841,12262199)]),
  (40000006940281,[]),
  (40000007450791,[(51553637999251,786833),(61799469044701,146023)]),
  (40000007961301,[]),
  (40000008501841,[(56147354036161,120829)]),
  (40000009522861,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R38 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000333681,[]),
  (40000002375721,[(63923337191101,653357)]),
  (40000002886231,[(42073728710401,116243),(54655216008781,36903151)]),
  (40000003396741,[]),
  (40000004928271,[(42165548017981,2963407),(43726354234951,3117487),(67782468106741,4832467)]),
  (40000005949291,[]),
  (40000006459801,[]),
  (40000009072411,[(42601747221421,9042221)]),
  (40000000393741,[(68233799847601,15346063)]),
  (40000000904251,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R39 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002946291,[(56075871465001,5446667),(58581204395101,211727)]),
  (40000003456801,[]),
  (40000003967311,[]),
  (40000005498841,[]),
  (40000006519861,[]),
  (40000007030371,[(44909029839061,4242709),(61832340873691,3351883)]),
  (40000008591931,[]),
  (40000009102441,[]),
  (40000000934281,[(68225681747611,2861051)]),
  (40000001955301,[(67511475194551,1911311)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R40 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002465811,[]),
  (40000004507851,[(46268691061981,110527),(47156668582411,344353),(69978516301081,1383323)]),
  (40000005528871,[]),
  (40000006039381,[(54626158890691,175621)]),
  (40000008081421,[(60089433727711,2111771)]),
  (40000009642981,[]),
  (40000000964311,[]),
  (40000001474821,[(53705071763731,317711)]),
  (40000003516861,[(49322074885471,14595599)]),
  (40000004027371,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R41 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004537881,[(55966984336651,303013)]),
  (40000006069411,[(54706006768801,1551647)]),
  (40000007090431,[]),
  (40000007600941,[(57557930553511,5547953),(62162887480081,9262889)]),
  (40000009222561,[]),
  (40000000033381,[(55598798999131,1604509)]),
  (40000000543891,[]),
  (40000002075421,[]),
  (40000003096441,[]),
  (40000003606951,[(55566580202521,771109)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R42 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005648991,[]),
  (40000006670011,[(60950241005041,1348493),(64691634530911,129223)]),
  (40000007180521,[(54857536437091,8784557)]),
  (40000000093441,[(41858208505501,3090679)]),
  (40000000603951,[(67574706122311,184291)]),
  (40000001114461,[]),
  (40000002645991,[]),
  (40000003667011,[]),
  (40000004177521,[]),
  (40000006219561,[(62671557241681,287173),(64774323937711,105277)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R43 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007240581,[]),
  (40000007751091,[]),
  (40000008425611,[]),
  (40000008936121,[(49291991866351,3543469),(51287324795941,6328711),(68131185669781,385057)]),
  (40000001278471,[(48704318790361,256517)]),
  (40000001788981,[(58775012743681,11566897)]),
  (40000002299491,[(58440247853221,9296191),(68066026215421,182286449)]),
  (40000003831021,[(59281377402481,228199)]),
  (40000004852041,[]),
  (40000005362551,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R44 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007404591,[]),
  (40000009536721,[]),
  (40000000858051,[(50558064924601,511151)]),
  (40000001368561,[]),
  (40000003410601,[]),
  (40000004431621,[(58278779245921,8761007),(58981667281771,2054617)]),
  (40000004942131,[]),
  (40000006984171,[(44193435163111,20831849),(46733075896741,10173469),(54008667870391,9092381),(68461564858921,2036861)]),
  (40000007494681,[(52865007032071,1834253),(57474590710771,1131643)]),
  (40000008005191,[(45801247098841,5505179)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R45 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008575761,[]),
  (40000000407601,[(69052870784131,8004877)]),
  (40000001428621,[(64697323007551,167471)]),
  (40000001939131,[(66666874671631,1124147)]),
  (40000003981171,[(51726958290241,20900093)]),
  (40000005002191,[(40211021758141,4014239),(54020082423541,10812887)]),
  (40000005512701,[]),
  (40000007554741,[]),
  (40000008065251,[(60533223628111,3261961)]),
  (40000000557751,[(40544201665201,147541),(63027054918061,18344299)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R46 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001578771,[]),
  (40000002089281,[]),
  (40000004131321,[]),
  (40000004641831,[]),
  (40000005152341,[(47835569929381,1434571)]),
  (40000006683871,[(56921125588561,3301091)]),
  (40000007704891,[]),
  (40000008215401,[]),
  (40000008785971,[(47625846865831,4163611)]),
  (40000001128321,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R47 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002149341,[(65943598097611,1512431)]),
  (40000002659851,[(64352209268581,1614383)]),
  (40000004701891,[]),
  (40000005212401,[(43341005234761,91588009)]),
  (40000005722911,[]),
  (40000007254441,[]),
  (40000008275461,[(51867055207201,399023),(59047764813271,354727),(61281972008491,806857)]),
  (40000000137331,[]),
  (40000000647841,[]),
  (40000001158351,[(63655149244921,3029101)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R48 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002689881,[]),
  (40000003710901,[(43081973511811,143137),(66274582181041,140557)]),
  (40000004221411,[]),
  (40000006263451,[]),
  (40000007284471,[]),
  (40000007794981,[]),
  (40000000707901,[]),
  (40000001218411,[]),
  (40000001728921,[]),
  (40000003260451,[(50622609064261,671701)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R49 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004281471,[]),
  (40000004791981,[]),
  (40000006834021,[]),
  (40000007855041,[(64465089756301,2382473)]),
  (40000008365551,[]),
  (40000009416601,[(42708240462121,554003),(67821368351971,9084391)]),
  (40000000227421,[(40689793681771,5883827),(47961418482211,11757337)]),
  (40000002269461,[]),
  (40000003290481,[]),
  (40000003800991,[(54297531155101,1846847),(63261315374491,279707)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R50 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005843031,[(50178307646701,16904039)]),
  (40000006353541,[]),
  (40000006864051,[]),
  (40000008395581,[(58127807535031,735653)]),
  (40000008457951,[(51450133614421,5408779)]),
  (40000009478971,[]),
  (40000000289791,[]),
  (40000002331831,[]),
  (40000002842341,[(57325026538321,12634231)]),
  (40000003352851,[(53797210997071,2112017),(59069681190061,755213)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R51 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004884381,[]),
  (40000005905401,[]),
  (40000006415911,[]),
  (40000008608101,[]),
  (40000009118611,[]),
  (40000009629121,[]),
  (40000001460961,[]),
  (40000002481981,[(41622760618981,6111241)]),
  (40000002992491,[(47259231589111,1014173)]),
  (40000005034531,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R52 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006055551,[(62029224206491,3256531)]),
  (40000006566061,[]),
  (40000009178671,[]),
  (40000009689181,[(48708866655991,172867)]),
  (40000000500001,[]),
  (40000002031531,[(58462159184971,4233553)]),
  (40000003052551,[(63909826199761,5166619)]),
  (40000003563061,[(60258562703881,1958107),(60597110983951,474433)]),
  (40000005605101,[(52759482214981,261077)]),
  (40000006626121,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R53 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007136631,[(60543300677401,1517393)]),
  (40000008698191,[]),
  (40000001040541,[]),
  (40000002061561,[(55245324924331,1794431)]),
  (40000002572071,[(55147048175761,660617)]),
  (40000004614111,[]),
  (40000005124621,[(56212290083491,9739559)]),
  (40000005635131,[(50076567390391,132383)]),
  (40000007166661,[]),
  (40000008187681,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R54 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008758251,[(60753048395581,902029)]),
  (40000009268761,[]),
  (40000001611111,[(54788420576431,303139)]),
  (40000002632131,[]),
  (40000003142641,[]),
  (40000005184681,[(56491456921441,875011),(69690542881501,12626227)]),
  (40000005695191,[]),
  (40000006205701,[(48975594947821,63801359)]),
  (40000007737231,[]),
  (40000000620121,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R55 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001130631,[(43508524498981,105389)]),
  (40000001641141,[]),
  (40000003172671,[(48451013280211,2056687)]),
  (40000004193691,[]),
  (40000004704201,[(54871996198561,118687),(64707801948331,7980509),(69434567581921,822973)]),
  (40000006746241,[(56263234476991,350899)]),
  (40000007767261,[]),
  (40000008277771,[(46558657364761,330997),(67736456126881,461273),(68207085085681,343639)]),
  (40000009328821,[]),
  (40000000139641,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R56 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002181681,[]),
  (40000003202701,[]),
  (40000003713211,[(63812965756081,265987),(67725432714481,5150773)]),
  (40000005755251,[]),
  (40000006265761,[(50468386998571,1417123)]),
  (40000006776271,[]),
  (40000008307801,[(44076487324411,14995109)]),
  (40000008908401,[]),
  (40000009418911,[(59885178993181,634471),(66713139973021,3463513)]),
  (40000001761261,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R57 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002271771,[]),
  (40000002782281,[(46881059865181,3641629)]),
  (40000004313811,[(44126815021831,714529),(55505734754011,16057649)]),
  (40000005334831,[(40181709627601,339173),(46218670587631,239357)]),
  (40000005845341,[(41520393454081,819673),(42148264087471,5961287)]),
  (40000007887381,[]),
  (40000009511311,[]),
  (40000000832641,[]),
  (40000001343151,[]),
  (40000003385191,[(66537181562701,7104359)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R58 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003895701,[(59850865666441,619189)]),
  (40000004406211,[(40692213083371,2715263),(45461899845211,338339),(51396402979771,4147163)]),
  (40000005937741,[(47386960052281,139891),(54806767016851,848297)]),
  (40000006958761,[(50660713144891,10837627)]),
  (40000007469271,[(61573689379051,446293)]),
  (40000000382191,[(44369206343311,1812409)]),
  (40000001403211,[]),
  (40000001913721,[]),
  (40000003955761,[]),
  (40000004466271,[(43391064588721,1327793)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R59 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004976781,[]),
  (40000006508311,[(45980204882461,326903),(63868596273331,505763)]),
  (40000007529331,[(58279306126891,329207),(58785629944891,1171847),(69463397885731,526543)]),
  (40000008039841,[(61780041154681,256471),(62006975101921,12114857),(64637414633641,857321)]),
  (40000009090891,[(45847215015451,469219),(50898328582951,4919569)]),
  (40000009601401,[]),
  (40000000412221,[(66811893209911,3507367)]),
  (40000001943751,[]),
  (40000002964771,[(47243324069791,829399),(61674260960161,3077257)]),
  (40000003475281,[(44696273283511,523603)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R60 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005517321,[(55090967513431,8925031)]),
  (40000006538341,[(42229111696621,14724971),(45073264498111,804211)]),
  (40000007048851,[(42521111674891,768107)]),
  (40000009661461,[(41789505469561,867589),(58566952565971,4285157)]),
  (40000000472281,[]),
  (40000000982791,[(66990241980511,1884293)]),
  (40000002514321,[(44807324073361,214051)]),
  (40000003535341,[(60676958804311,5044547),(63787542690721,4855511)]),
  (40000004045851,[(53521876289731,1003943)]),
  (40000006087891,[(41200556118571,251261),(43320112977991,11131019)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R61 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007108911,[(68726444118181,139303)]),
  (40000007619421,[]),
  (40000008670471,[(69636160205461,3586073)]),
  (40000009180981,[]),
  (40000001523331,[]),
  (40000002544351,[]),
  (40000003054861,[]),
  (40000005096901,[]),
  (40000005607411,[(53180817351511,5331919),(64983371044441,446609)]),
  (40000006117921,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R62 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007649451,[(40965136504141,100787),(42271248261091,140317)]),
  (40000000532341,[]),
  (40000001042851,[(66280282930711,24768017)]),
  (40000001553361,[(40044387334801,1809169),(51914703062071,231967)]),
  (40000003084891,[(45212529193681,10727471)]),
  (40000004105911,[(49771714304161,180179)]),
  (40000004616421,[]),
  (40000006658461,[]),
  (40000007679481,[]),
  (40000008189991,[(54724835987671,896723)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R63 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008790591,[]),
  (40000000111921,[]),
  (40000000622431,[(51571517399251,494141)]),
  (40000002664471,[]),
  (40000003685491,[]),
  (40000004196001,[(50861086578151,2719511)]),
  (40000006238041,[(68227452394951,142123)]),
  (40000006748551,[(53448714230761,15231277),(56546349031021,77153047)]),
  (40000007259061,[]),
  (40000009361161,[(64677756965671,1481783)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R64 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000682491,[(48098203965661,466801),(49598833305871,250741),(52535259258331,104683),(61132754084251,9966823),(61223902071181,8257787)]),
  (40000001193001,[]),
  (40000003235041,[(58879014265921,338687)]),
  (40000004256061,[(64333189772701,9702271)]),
  (40000004766571,[(49301667987421,1331261),(53789181067471,397757),(54954201133681,449441),(61674456755761,3497071)]),
  (40000006808611,[]),
  (40000007319121,[]),
  (40000007829631,[]),
  (40000008432541,[]),
  (40000008943051,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R65 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009453561,[(58571714905861,3304901)]),
  (40000001285401,[]),
  (40000002306421,[(63816097349161,160387)]),
  (40000002816931,[]),
  (40000004858971,[]),
  (40000005879991,[(46788460022461,4765529),(66796796260351,14906779)]),
  (40000006390501,[]),
  (40000000294411,[(41264413084051,209579),(57917345259931,474619)]),
  (40000001315431,[]),
  (40000001825941,[(40112072044201,113381),(50155063172371,9855481),(59245205253391,201247)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R66 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003867981,[]),
  (40000004378491,[(49327565771641,622019)]),
  (40000004889001,[(65023003259371,4666253)]),
  (40000006420531,[(44759741300431,287279)]),
  (40000007441551,[]),
  (40000007952061,[(41143029121351,2454671),(63427368518671,4233419)]),
  (40000008522631,[(55371388556641,267721),(65715584158381,351457)]),
  (40000000864981,[]),
  (40000001886001,[(56209658228881,216947)]),
  (40000002396511,[(69214382311231,513313)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R67 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004438551,[(41328444881881,145477),(49062269610511,2542087)]),
  (40000004949061,[]),
  (40000005459571,[]),
  (40000006991101,[(47123158636711,1946713)]),
  (40000008012121,[(41491917331021,165901)]),
  (40000009573681,[]),
  (40000000384501,[(59236512889711,8921911)]),
  (40000000895011,[(58704058617361,65184311)]),
  (40000002426541,[(48832869930001,155552503)]),
  (40000003447561,[(41511903827551,2690629),(56996741135491,1167853),(62468210168521,992023),(63315109501801,2931683)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R68 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003958071,[]),
  (40000006000111,[(64536303025351,234089)]),
  (40000007021131,[(43063275819721,140839),(65302521358231,404269)]),
  (40000007531641,[]),
  (40000008582691,[(47272341460501,2419507),(54971033911951,2405251)]),
  (40000009093201,[]),
  (40000001435551,[(50280101485771,407879)]),
  (40000002456571,[(41004318058861,1461601)]),
  (40000002967081,[(48231130802011,998147)]),
  (40000005009121,[(68770236118741,3226891)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R69 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005519631,[(68180088090271,672283)]),
  (40000006030141,[(67715589846061,445447)]),
  (40000007561671,[(48965557124641,5620799)]),
  (40000008672781,[]),
  (40000001015131,[(58726212829441,183497)]),
  (40000001525641,[(43654214237791,380207)]),
  (40000002036151,[]),
  (40000003567681,[(68144934461761,5176183)]),
  (40000004588701,[(59014850078341,3118267)]),
  (40000005099211,[(64078631951491,317599)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R70 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007141251,[]),
  (40000008162271,[(68654842059961,180317)]),
  (40000008732841,[(52422702406231,1574479)]),
  (40000009243351,[(50093642453011,7070731)]),
  (40000001585701,[]),
  (40000002096211,[]),
  (40000002606721,[]),
  (40000004138251,[]),
  (40000005159271,[(40350503457421,1128691),(64138847687071,1003549)]),
  (40000005669781,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R71 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007711821,[(43939798696951,1365913)]),
  (40000008882991,[(49818403689211,222553)]),
  (40000000714831,[]),
  (40000001735851,[]),
  (40000002246361,[]),
  (40000004288401,[]),
  (40000005309421,[(61133330992891,216803)]),
  (40000005819931,[(46619307068491,509389),(52298582260081,629927),(69328589884711,180071)]),
  (40000007861971,[(58554341169481,234319)]),
  (40000008372481,[(43259259407521,292839181)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R72 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008468577,[(59332489706647,34026611)]),
  (40000008979087,[(48634236531037,133451),(54014392682407,168499),(57918469408957,7483783)]),
  (40000001321437,[]),
  (40000002342457,[(60405201396697,4919023),(62070482974657,3104833)]),
  (40000002852967,[(45908462319877,957731)]),
  (40000004895007,[]),
  (40000005405517,[]),
  (40000005916027,[(63613571431567,101947667)]),
  (40000007447557,[(44485716385267,3405613),(44555554153267,696263),(68753293198747,510203)]),
  (40000009039147,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R73 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009549657,[(42308923757257,763771),(59796776149267,12234991)]),
  (40000001892007,[(47441652558457,11519933)]),
  (40000002913027,[(48162670335937,194723)]),
  (40000003423537,[]),
  (40000005465577,[]),
  (40000005976087,[]),
  (40000006486597,[(49874989284277,244457),(52592260440877,5640361)]),
  (40000008018127,[]),
  (40000009189297,[]),
  (40000000000117,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R74 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002042157,[]),
  (40000002552667,[]),
  (40000003063177,[]),
  (40000004594707,[(51629127830437,128717),(52316486662597,7219013),(62903998987987,197963)]),
  (40000005615727,[(51721595996227,3074369)]),
  (40000006126237,[(47347531000927,5957261)]),
  (40000008168277,[(59375536630567,101599)]),
  (40000008738847,[]),
  (40000000060177,[]),
  (40000000570687,[(46489083480997,2681039),(53843388438997,579643),(59414356892047,6206503),(66189900747127,13270067)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R75 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002612727,[]),
  (40000003123237,[(49471624312267,2405209)]),
  (40000003633747,[]),
  (40000005165277,[(40299948679147,2069723),(49297274426557,438983),(57013901604817,169224533)]),
  (40000006186297,[(63208793938447,4175551)]),
  (40000006696807,[]),
  (40000008768877,[(65966971270357,407203)]),
  (40000000600717,[(55764159881587,1138997),(55853232134857,11057477),(57989569457977,5142083)]),
  (40000001621737,[(47952185771647,570527)]),
  (40000002132247,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R76 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004174287,[(49739220411037,11219447)]),
  (40000005195307,[]),
  (40000005705817,[]),
  (40000007747857,[]),
  (40000008258367,[(58464076250737,2322961)]),
  (40000008828937,[(60153762819307,7907813)]),
  (40000009339447,[(64188000196477,872791)]),
  (40000001171287,[]),
  (40000002192307,[(49563052659277,456539)]),
  (40000002702817,[(48526854686467,5404123)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R77 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004744857,[(40132211519557,84240953)]),
  (40000005765877,[]),
  (40000006276387,[]),
  (40000008318427,[(51711753513577,867563)]),
  (40000000180297,[]),
  (40000001201317,[(53379268602817,11931527),(55770707772937,3489413),(62962387728397,27946447)]),
  (40000001711827,[(55083339751597,6678383),(65053389210967,174767)]),
  (40000003753867,[(45443692874737,476299)]),
  (40000004264377,[(45576268748167,298451)]),
  (40000004774887,[(65914938139207,121283)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R78 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006306417,[(66229452118987,171799)]),
  (40000007327437,[]),
  (40000007837947,[(50868481383877,2740069),(60785686932127,12247909)]),
  (40000008888997,[]),
  (40000009399507,[]),
  (40000000210327,[]),
  (40000001741857,[(44473944955597,196039)]),
  (40000002762877,[(45842019353287,934441),(59667200903467,918563)]),
  (40000003273387,[(51278414817787,998759),(54832584927277,799837),(61136869343707,10191409),(64702155297937,449399)]),
  (40000005315427,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R79 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006336447,[(49577984626327,2162401)]),
  (40000006846957,[(45156032261497,2205233)]),
  (40000008417757,[(49747605186667,1667747),(56007154632817,101383),(57219829275997,961847)]),
  (40000000249597,[]),
  (40000001270617,[(57782142257227,743297)]),
  (40000001781127,[(64791206659567,303581)]),
  (40000003823167,[(45549788153257,434509)]),
  (40000004844187,[(61126938431947,458849)]),
  (40000005354697,[]),
  (40000007396737,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R80 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007907247,[]),
  (40000009528867,[]),
  (40000000850197,[]),
  (40000001360707,[(65277645692647,451903),(68435787159127,53696535859)]),
  (40000003402747,[]),
  (40000003913257,[(47572881685717,5932483),(54606010508437,9294049),(69016248260347,10187651)]),
  (40000004423767,[]),
  (40000005955297,[(40164309004207,27617671)]),
  (40000006976317,[]),
  (40000007486827,[(54909934468777,19153669)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R81 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000399747,[(63056018034397,997259)]),
  (40000001420767,[]),
  (40000001931277,[]),
  (40000003973317,[(41128853895517,16509569)]),
  (40000004483827,[(41929001233507,4599737),(43805891248507,113063)]),
  (40000004994337,[(58103312416537,3705839),(63302035866457,7652657)]),
  (40000006525867,[(55188789895627,4139477),(61667833626787,2110223)]),
  (40000007546887,[]),
  (40000008057397,[(64543473153547,4624537)]),
  (40000000549897,[(65467477514827,3254821)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R82 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001060407,[]),
  (40000001570917,[]),
  (40000003102447,[]),
  (40000004123467,[]),
  (40000004633977,[(43909067001187,9743963)]),
  (40000006676017,[(45637020318277,9115013),(56365081151767,193937)]),
  (40000007697037,[]),
  (40000008207547,[]),
  (40000008778117,[(55447017295057,1734769)]),
  (40000001120467,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R83 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001630977,[(42911664274867,2199889)]),
  (40000002141487,[]),
  (40000003673017,[(40377399211537,722389),(55911122957077,12508487)]),
  (40000004694037,[(45253317999277,478039),(50307661563547,2734129)]),
  (40000005204547,[]),
  (40000007246587,[(66344093695267,151429)]),
  (40000008267607,[(58825428511237,160981)]),
  (40000008808147,[(44188790835577,3000961),(58765504366957,17926837)]),
  (40000000129477,[(62420067288967,110291)]),
  (40000000639987,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R84 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002682027,[]),
  (40000003703047,[(47054937428887,139397),(60110681370127,108191)]),
  (40000004213557,[]),
  (40000006255597,[(62101118508817,7200131)]),
  (40000006766107,[]),
  (40000007276617,[(46681435039627,5116897),(50038585045837,126173),(51285732387277,4358329),(52142884292887,3701119)]),
  (40000009378717,[(55972042715977,123091)]),
  (40000000700047,[(44239133818267,2319241)]),
  (40000001210557,[(41816248763677,240719),(63897680345887,331547)]),
  (40000003252597,[(55627493901367,120619)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R85 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004273617,[]),
  (40000004784127,[(66221050665157,170707)]),
  (40000006826167,[(62504063601367,179119)]),
  (40000007336677,[(68093093387707,582247)]),
  (40000007847187,[]),
  (40000009408747,[(51769506558157,58763989)]),
  (40000000219567,[(61440030100837,1407337),(63554019338197,2593751)]),
  (40000002261607,[]),
  (40000002772117,[(55015142291497,514783)]),
  (40000003282627,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R86 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004814157,[(46598005543477,195427)]),
  (40000005835177,[(56748324762517,1117243)]),
  (40000006345687,[(61854290587477,762211)]),
  (40000008387727,[(49129259618827,587485081),(62120966206687,3875359)]),
  (40000008521707,[(64175496478327,150067)]),
  (40000009032217,[]),
  (40000000864057,[(55540475593837,265493)]),
  (40000001885077,[]),
  (40000002395587,[(42167233231357,58177541),(68535656202247,1367447)]),
  (40000004437627,[(43041992116357,108023)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R87 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005458647,[(63609681398497,1163417)]),
  (40000005969157,[(59060585497147,1465801)]),
  (40000008011197,[(58998800513887,855581),(67879739680987,4523171)]),
  (40000008581767,[]),
  (40000009092277,[]),
  (40000009602787,[(56167239501607,889453),(69401176447837,2543423)]),
  (40000001434627,[(51915158828767,278581),(52199262748867,135559)]),
  (40000002455647,[]),
  (40000002966157,[]),
  (40000005008197,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R88 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006029217,[(54047339579467,565177)]),
  (40000006539727,[]),
  (40000000443637,[]),
  (40000001464657,[]),
  (40000001975167,[]),
  (40000004017207,[]),
  (40000004527717,[]),
  (40000005038227,[(60696922269217,772903)]),
  (40000006569757,[]),
  (40000007590777,[(52953633195697,3355021),(59495637614647,9642233)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R89 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008101287,[(59580820802737,1194679)]),
  (40000008671857,[]),
  (40000001014207,[(69879323777497,974273)]),
  (40000002035227,[]),
  (40000002545737,[(42250844709307,11429339),(52590161366977,507713),(61432330873147,1014973)]),
  (40000004587777,[]),
  (40000005098287,[(50799184058857,658123)]),
  (40000005608797,[]),
  (40000007140327,[(52147132620817,835927)]),
  (40000008161347,[(46404276982297,345869)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R90 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000023217,[(45984893047327,100379),(56372485062127,165721)]),
  (40000000533727,[(69126831046507,2253721)]),
  (40000001044237,[]),
  (40000002575767,[]),
  (40000003596787,[(69950405688397,12482231)]),
  (40000004107297,[(58663468626997,209221)]),
  (40000006149337,[]),
  (40000007170357,[]),
  (40000007680867,[]),
  (40000008731917,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R91 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009242427,[(48437866570327,2396419),(51771194137897,2907547),(63805851712837,143537)]),
  (40000001584777,[(64623246631177,195389)]),
  (40000002605797,[]),
  (40000003116307,[]),
  (40000005158347,[(60634776475507,490829)]),
  (40000005668857,[(64288145825137,444877)]),
  (40000006179367,[(60320565738667,926017)]),
  (40000007710897,[]),
  (40000008822007,[(56283605901757,7187251)]),
  (40000001164357,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R92 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001674867,[]),
  (40000002185377,[(41678087354137,654223)]),
  (40000003716907,[]),
  (40000004737927,[]),
  (40000005248437,[]),
  (40000007290477,[]),
  (40000008311497,[]),
  (40000008882067,[(51350120534947,1118723)]),
  (40000009392577,[(51537460858117,47280679)]),
  (40000001734927,[(43742850214297,635653)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R93 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002245437,[]),
  (40000002755947,[(69444469017157,180497)]),
  (40000004287477,[(62467793921767,1550789),(63599990237017,954671)]),
  (40000005308497,[]),
  (40000005819007,[]),
  (40000007861047,[]),
  (40000009484977,[]),
  (40000000806307,[]),
  (40000001316817,[]),
  (40000003358857,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R94 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003869367,[]),
  (40000004379877,[(65449042234117,2644339)]),
  (40000005911407,[]),
  (40000006932427,[]),
  (40000007442937,[]),
  (40000008493987,[]),
  (40000009004497,[]),
  (40000009515007,[]),
  (40000001346847,[(60392067020827,1046657)]),
  (40000002367867,[(55308945497347,7808459),(57784199688757,1561597)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R95 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002878377,[(52163831225047,172157)]),
  (40000004920417,[]),
  (40000005941437,[(64829864084527,2917219)]),
  (40000006451947,[]),
  (40000009064557,[(44038940581177,775739),(52122924118807,2629787)]),
  (40000009575067,[]),
  (40000000385887,[]),
  (40000001917417,[]),
  (40000002938437,[]),
  (40000003448947,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R96 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005490987,[(61307304814297,47282453)]),
  (40000006512007,[]),
  (40000007022517,[]),
  (40000008584077,[]),
  (40000000926427,[(49570558953457,269617),(62903326041097,1584551)]),
  (40000001947447,[]),
  (40000002457957,[]),
  (40000004499997,[(65604906672847,330587)]),
  (40000005010507,[(64271849687587,3109091)]),
  (40000005521017,[(60077452050157,7885837)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R97 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007052547,[]),
  (40000008073567,[]),
  (40000009635127,[(51514802624827,2662813)]),
  (40000000445947,[]),
  (40000000956457,[(52059489737797,7891211)]),
  (40000002487987,[(42488651951287,131129)]),
  (40000003509007,[(62858040771067,1379663)]),
  (40000004019517,[]),
  (40000006061557,[]),
  (40000007082577,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R98 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007593087,[(65711936145397,390263)]),
  (40000009214707,[(50966507827777,2273833),(54959666507287,2515651)]),
  (40000000025527,[]),
  (40000002067567,[(56140606317337,69948763)]),
  (40000003088587,[]),
  (40000003599097,[]),
  (40000005641137,[(41493631805167,144163343),(64683660356857,317771)]),
  (40000006151647,[(65173446713917,114883)]),
  (40000006662157,[(65795595040717,781321)]),
  (40000008193687,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R99 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008764257,[]),
  (40000000085587,[]),
  (40000000596097,[(48373684774957,1412107)]),
  (40000002638137,[]),
  (40000003659157,[(42539605594027,49255057),(61969248626827,470903)]),
  (40000004169667,[(62672272968847,326323)]),
  (40000006211707,[(55116759683527,2424481)]),
  (40000006722217,[]),
  (40000007232727,[]),
  (40000008914407,[(67351514866177,109481)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R100 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000235737,[(60579570617107,774119)]),
  (40000000746247,[]),
  (40000002788287,[(44716709843347,5709097),(50024952493057,185057)]),
  (40000003298797,[]),
  (40000003809307,[(42052409714857,374089),(44268623985127,1625791)]),
  (40000005340837,[(42498538788247,13471033)]),
  (40000006361857,[(42912124891177,4716487),(52533092207137,7733941)]),
  (40000006872367,[]),
  (40000000268077,[(66020214067657,8427569)]),
  (40000001289097,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R101 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001799607,[(53278159632547,230383)]),
  (40000003841647,[(43431337076977,438661),(51344906760997,100333),(68753793976717,65976919)]),
  (40000004352157,[]),
  (40000004862667,[(53980575446647,12296567)]),
  (40000006394197,[(43731913623247,1721827),(59712589384297,216451)]),
  (40000007415217,[]),
  (40000007925727,[]),
  (40000008976777,[]),
  (40000009487287,[(55256176603477,47846683)]),
  (40000000298107,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R102 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001829637,[(65700892134727,18806861)]),
  (40000002850657,[]),
  (40000003361167,[(60664591525387,5351513)]),
  (40000005403207,[]),
  (40000006424227,[(63927415109407,872863),(68450768544007,337607)]),
  (40000006934737,[(65767980295867,110459)]),
  (40000008496297,[]),
  (40000000838647,[]),
  (40000001859667,[(57132961993957,578881),(57708580397317,1577941),(64909329562927,2725823)]),
  (40000002370177,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R103 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004412217,[]),
  (40000004922727,[]),
  (40000005433237,[(56080442505937,10472047)]),
  (40000006964767,[(65988551276497,136261)]),
  (40000007985787,[(55198772336557,191461)]),
  (40000000418227,[(69736786236967,417181)]),
  (40000000928737,[]),
  (40000001439247,[(58401477332047,3403441)]),
  (40000002970777,[(58811213168557,1433293)]),
  (40000003991797,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R104 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004502307,[]),
  (40000006544347,[(64429548781447,481207)]),
  (40000007565367,[(47019120336037,462401)]),
  (40000008075877,[]),
  (40000008646447,[(58590085311607,1891243),(58610609855647,108947),(68836896025747,2852587),(69434610322927,2902477)]),
  (40000000988797,[(53470164185287,10180609)]),
  (40000001499307,[]),
  (40000002009817,[(57359527503127,3939779)]),
  (40000003541347,[]),
  (40000004562367,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R105 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005072877,[]),
  (40000007114917,[]),
  (40000008135937,[]),
  (40000000117927,[]),
  (40000001138947,[(49234610402827,1507369)]),
  (40000001649457,[]),
  (40000003691497,[]),
  (40000004712517,[]),
  (40000005223027,[]),
  (40000007265067,[(42537475268137,128888923)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R106 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007775577,[]),
  (40000008286087,[(47629920235747,13029931),(64110479220637,13365559)]),
  (40000008856657,[(49728953121697,1157831),(58594634676427,16829741)]),
  (40000000688497,[]),
  (40000001709517,[(54279943525657,377137)]),
  (40000002220027,[(69465924195517,11071531)]),
  (40000004262067,[(40056330361897,5637881),(59273327090827,576461)]),
  (40000005283087,[]),
  (40000005793597,[(45547190606767,458947),(60122041797667,102367),(62250619368787,1606261)]),
  (40000007835637,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R107 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008346147,[]),
  (40000009397197,[]),
  (40000000718527,[]),
  (40000001229037,[(51205015219207,216553),(52131238617307,1900159)]),
  (40000003271077,[(57123205517227,127583)]),
  (40000003781587,[]),
  (40000004292097,[(61414543388047,11439721)]),
  (40000005823627,[(43369978820017,952439)]),
  (40000006844647,[]),
  (40000007355157,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R108 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008985807,[]),
  (40000009496317,[]),
  (40000001838667,[(68946650910007,21625091)]),
  (40000002349177,[(44169569290717,476681),(51147312883537,21199933),(54369598399987,1327889)]),
  (40000002859687,[(52765017992557,298477)]),
  (40000004391217,[(41439428687527,373301),(45729203887237,2334263),(63777223076437,7261483)]),
  (40000005412237,[(62684602517407,2910539),(63075034439287,3556031)]),
  (40000005922747,[]),
  (40000007964787,[]),
  (40000008535357,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R109 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009556377,[]),
  (40000000367197,[(63996703637737,116293)]),
  (40000002409237,[]),
  (40000002919747,[(51076408720207,2162059)]),
  (40000003430257,[(66610841053627,181201)]),
  (40000004961787,[(47179405109707,4659511),(55765095412897,198761),(56622043625017,419791)]),
  (40000005982807,[(68379174690697,794191)]),
  (40000006493317,[]),
  (40000008565387,[]),
  (40000000397227,[(60931504630867,3108283),(63436672666237,3672023),(69554713334977,5068279)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R110 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001418247,[(52237295216977,1401203)]),
  (40000001928757,[(65306793829147,10979557)]),
  (40000003970797,[(44484287054077,111263),(55747101496957,291791)]),
  (40000004991817,[]),
  (40000005502327,[(59160326942587,130349)]),
  (40000007544367,[]),
  (40000008054877,[]),
  (40000008625447,[(44623385263327,750311),(51292911506707,1510273),(54019940551447,4196893),(62814436081267,53207669)]),
  (40000009135957,[(67601931984457,9980297)]),
  (40000000967797,[(51904808792707,58735913)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R111 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001988817,[(43254315881647,2322631)]),
  (40000002499327,[(57827761128007,333397),(61237619249677,7228499)]),
  (40000004541367,[(49936075986667,2849771),(54461010470737,217691),(57831070764337,4993411)]),
  (40000005562387,[]),
  (40000006072897,[(45593468107057,1050853)]),
  (40000008114937,[]),
  (40000009676497,[]),
  (40000000997827,[(42459289499497,145259)]),
  (40000001508337,[]),
  (40000003550377,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R112 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004060887,[]),
  (40000004571397,[]),
  (40000006102927,[]),
  (40000007123947,[(58072071844657,238079)]),
  (40000007634457,[]),
  (40000008685507,[(51408861661027,532783),(67375822060417,105467)]),
  (40000009196017,[(41520425903827,5883509)]),
  (40000000006837,[(66191151443287,124793)]),
  (40000001538367,[]),
  (40000002559387,[(47962419882247,677459)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R113 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003069897,[(69392896079377,119549)]),
  (40000005111937,[]),
  (40000006132957,[]),
  (40000006643467,[]),
  (40000008775597,[(45066282958567,910207)]),
  (40000001117947,[(45456610225897,198091),(47716696194037,1428233),(67829585390437,341827),(69352504618267,1787479)]),
  (40000002138967,[(44930771652637,322051)]),
  (40000002649477,[(59781996621217,500677),(68304832933207,27134407)]),
  (40000004691517,[]),
  (40000005202027,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R114 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005712537,[(49052930083027,165397)]),
  (40000007244067,[(46765948406047,11762987),(49293377229967,1271687)]),
  (40000008265087,[(53833725542467,1953587),(62742192429787,7314337)]),
  (40000008835657,[(63674323509667,2656321)]),
  (40000009346167,[]),
  (40000001688517,[(42064289714317,10403213)]),
  (40000002709537,[]),
  (40000003220047,[]),
  (40000005262087,[(57413664725287,1485619)]),
  (40000005772597,[(50423379943807,1475833)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R115 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006283107,[]),
  (40000007814637,[(52830544353457,3420367),(57343674314797,3292813),(65243334643357,238723)]),
  (40000009438567,[]),
  (40000000759897,[]),
  (40000001270407,[(40221173601787,9933277)]),
  (40000003312447,[]),
  (40000004333467,[]),
  (40000004843977,[]),
  (40000006886017,[(47794668070327,15023483),(50496410023237,792821),(59567162423947,620663)]),
  (40000007396527,[(61933741799107,20021821)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R116 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007907037,[(66522248561947,649849)]),
  (40000008447577,[]),
  (40000009468597,[]),
  (40000000279417,[]),
  (40000002321457,[(60384861125767,214439)]),
  (40000002831967,[]),
  (40000003342477,[(47187027446737,13664527),(56276830038607,54475723),(61389895526137,26456011),(63624839897797,601849)]),
  (40000004874007,[]),
  (40000005895027,[(63707677802947,3445109)]),
  (40000006405537,[(64873590751147,10840242841)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R117 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009018147,[]),
  (40000000339477,[(47902163188057,8913743)]),
  (40000000849987,[]),
  (40000002892027,[]),
  (40000003402537,[(41648834306257,549037),(44648337342787,265621),(46680364199647,555097)]),
  (40000003913047,[]),
  (40000005444577,[(52462341750997,4773641)]),
  (40000006465597,[]),
  (40000006976107,[]),
  (40000008537667,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R118 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009048177,[(58080677393917,8408599),(65088519124807,180137)]),
  (40000000880017,[]),
  (40000001901037,[(64657137664297,161339)]),
  (40000002411547,[]),
  (40000004453587,[]),
  (40000005474607,[(57701154049717,368099)]),
  (40000005985117,[(57229817524057,579277)]),
  (40000008027157,[(53784460579027,161531),(68474000904487,719689)]),
  (40000009588717,[(61877582786197,831587),(63082284284197,1641131)]),
  (40000000910047,[(61575176572087,1181723),(67567257066487,71095361)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R119 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001420557,[(60039881050327,120943)]),
  (40000003462597,[(65367835512157,3708521)]),
  (40000003973107,[(54199215269377,20704729)]),
  (40000004483617,[(51931253663467,8743717)]),
  (40000006015147,[(62122011400627,11795239)]),
  (40000007036167,[(49074435619387,1206577)]),
  (40000007546677,[]),
  (40000009168297,[(45792295448077,374203),(62818180704457,10459987)]),
  (40000009678807,[]),
  (40000000489627,[(40493937803497,889829)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R120 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002021157,[]),
  (40000003042177,[(63270888209707,3924047)]),
  (40000003552687,[]),
  (40000005594727,[]),
  (40000006615747,[]),
  (40000007126257,[(56992195659577,114997)]),
  (40000000039177,[]),
  (40000000549687,[]),
  (40000001060197,[]),
  (40000002591727,[(45474274835167,1014749)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R121 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003612747,[(41481640959937,1627781)]),
  (40000004123257,[]),
  (40000006165297,[]),
  (40000007186317,[(57949865512717,2693833)]),
  (40000007696827,[(69294642846607,77405821)]),
  (40000008867997,[]),
  (40000000189327,[]),
  (40000000699837,[(69221868775237,102643)]),
  (40000002741877,[(64982136318277,4514249)]),
  (40000003762897,[(44973587708227,2601091),(59910683521867,100174433)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R122 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004273407,[(48544994677357,223151)]),
  (40000006315447,[(49518758298187,350191),(51358256008237,1871351)]),
  (40000006825957,[(40928868539737,102059),(65244614013757,1783009)]),
  (40000007336467,[]),
  (40000008930367,[(65066219419687,1072969)]),
  (40000000251697,[(59522973701677,2112053)]),
  (40000000762207,[]),
  (40000002804247,[(50620338880597,1382159)]),
  (40000003314757,[]),
  (40000003825267,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R123 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005356797,[]),
  (40000006377817,[(52531006789747,504017),(61642876176367,1569149)]),
  (40000006888327,[(55804031895097,9821321)]),
  (40000008449887,[]),
  (40000008960397,[]),
  (40000000792237,[]),
  (40000001813257,[(55650199436317,1094377)]),
  (40000002323767,[(69918366339307,4869617)]),
  (40000004365807,[(67591422450037,222043)]),
  (40000005386827,[(60560040592537,586631),(62922312794827,981473)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R124 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005897337,[(54181757751607,9749591)]),
  (40000007939377,[]),
  (40000000371817,[]),
  (40000001392837,[]),
  (40000001903347,[]),
  (40000003945387,[]),
  (40000004455897,[]),
  (40000004966407,[(54746433973717,311567),(62960209063237,387613)]),
  (40000006497937,[]),
  (40000007518957,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R125 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008029467,[]),
  (40000008600037,[]),
  (40000000942387,[]),
  (40000001963407,[(54389666672827,5790481)]),
  (40000002473917,[(41274881229067,272927),(43581186220057,661189)]),
  (40000004515957,[(42561576248677,132961),(61319447851147,4676117)]),
  (40000005026467,[]),
  (40000005536977,[]),
  (40000007068507,[]),
  (40000008089527,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R126 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008750187,[]),
  (40000001092537,[]),
  (40000001603047,[(50869871904337,3841361),(54521494799257,1838983)]),
  (40000002113557,[(51064225103377,974143),(58907258641717,12735893),(69875260706737,510241)]),
  (40000003645087,[(44685254605477,702511),(59783850257617,6739333),(68280992090797,2434049)]),
  (40000004666107,[]),
  (40000005176617,[]),
  (40000007218657,[(57006803485117,155291)]),
  (40000008239677,[(56356226898457,205463)]),
  (40000008810247,[(58142648475397,1753963)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R127 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009320757,[]),
  (40000001663107,[]),
  (40000002173617,[(50465890086097,169483),(67466915037007,21244583)]),
  (40000002684127,[(42333942091927,108041),(60836382057937,74340451)]),
  (40000004215657,[]),
  (40000005236677,[]),
  (40000005747187,[]),
  (40000007789227,[(65285295476887,16044559)]),
  (40000009350787,[]),
  (40000000672117,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R128 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001182627,[(41239068682297,150881),(51501195206947,5156663),(58005681224977,25574539)]),
  (40000003224667,[]),
  (40000004245687,[(54303720002017,1829441)]),
  (40000004756197,[(63237057405007,2886509)]),
  (40000006798237,[(68118787328077,961187)]),
  (40000007308747,[]),
  (40000007819257,[]),
  (40000000221667,[(67789466576317,543161)]),
  (40000001242687,[]),
  (40000001753197,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R129 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003795237,[]),
  (40000004816257,[]),
  (40000005326767,[(47647919901067,15111599),(60313358016397,1686029),(62096772118867,19833629)]),
  (40000007368807,[(42863113364557,26243429),(65396249810377,2935939),(69269365126447,19082633)]),
  (40000007879317,[]),
  (40000008389827,[]),
  (40000008422167,[(42384977899057,1164287),(46215773467657,2778151)]),
  (40000008932677,[]),
  (40000009443187,[(61965733423387,1293791)]),
  (40000001275027,[(48441631782337,294761)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R130 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002296047,[]),
  (40000002806557,[]),
  (40000004848597,[]),
  (40000005869617,[]),
  (40000006380127,[]),
  (40000008992737,[(40530339543487,2166511)]),
  (40000009503247,[]),
  (40000000314067,[]),
  (40000001845597,[(41871615229237,3180523)]),
  (40000002866617,[(54512582047717,2132233)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R131 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003377127,[(47576809524037,10605559),(54778121271667,10135507),(57873369948187,17700439)]),
  (40000005419167,[]),
  (40000006440187,[(60760592436337,2083139),(62580875060497,485993)]),
  (40000006950697,[(49293027747757,501707),(68962679909917,11322859)]),
  (40000009142887,[(43010569826017,114229),(57242895863947,2666891)]),
  (40000009653397,[(61734939209737,6627811)]),
  (40000001995747,[(46661351400457,10450633),(51488052940117,459649)]),
  (40000003016767,[(49404638146657,1602187)]),
  (40000003527277,[(52585516197007,4002209)]),
  (40000005569317,[(44447788719127,1356697)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R132 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006079827,[]),
  (40000006590337,[]),
  (40000008121867,[]),
  (40000008692437,[]),
  (40000000013767,[(52075716376477,122021)]),
  (40000000524277,[(48056242948507,721261),(54019515363607,1755451)]),
  (40000002566317,[(42560963218567,48778507),(57933196825297,1612927)]),
  (40000003587337,[(58577897441857,2887081)]),
  (40000004097847,[(40099959403297,1671337),(57327404217877,628357)]),
  (40000006139887,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R133 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006650397,[]),
  (40000007160907,[]),
  (40000008722467,[(43898003743387,10623143),(49453976475697,16977929)]),
  (40000009232977,[]),
  (40000001575327,[(63772137622987,2374289)]),
  (40000002085837,[(42868345914187,11825053),(46310048118127,2425193)]),
  (40000002596347,[]),
  (40000004127877,[(58982578748887,130201),(62285720881177,651361)]),
  (40000005148897,[(62661487892797,7902581)]),
  (40000005659407,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R134 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007701447,[(52992645459547,1359689)]),
  (40000009293037,[(51045667076197,232621),(63637950129547,1144223)]),
  (40000000103857,[]),
  (40000002145897,[(56547488991787,2169073),(63424966889077,6591779)]),
  (40000002656407,[(51928885111897,320303)]),
  (40000003166917,[(47073075313057,3014041)]),
  (40000004698447,[(67298657039407,206203)]),
  (40000005719467,[(69059277891397,3157571)]),
  (40000006229977,[(41176588326667,3910121)]),
  (40000008272017,[(55119060570367,6977251)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R135 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000133887,[(69408984929077,916103)]),
  (40000001154907,[(53905932624337,6737677)]),
  (40000001665417,[]),
  (40000003707457,[(56731251180397,8018071)]),
  (40000004728477,[]),
  (40000005238987,[]),
  (40000007281027,[(68429982965137,1662527)]),
  (40000007791537,[(48275211017827,3114719)]),
  (40000008302047,[(51620207822977,230611)]),
  (40000008842587,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R136 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000163917,[]),
  (40000000674427,[(45377246918797,180023),(61774863854497,14994013)]),
  (40000002716467,[]),
  (40000003226977,[(45965370775117,4519639),(48611232813937,75605861),(61425221681617,442147)]),
  (40000003737487,[(41677051039417,43513823)]),
  (40000005269017,[(69579520314097,390199)]),
  (40000006290037,[]),
  (40000006800547,[(48419095228297,3298019)]),
  (40000009482457,[]),
  (40000000803787,[(51282913004347,680507)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R137 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001314297,[(48311442582427,1394573)]),
  (40000003356337,[(54041100005917,10951189)]),
  (40000004377357,[]),
  (40000004887867,[]),
  (40000006929907,[]),
  (40000007440417,[]),
  (40000007950927,[]),
  (40000008521497,[(51166262550427,2635063)]),
  (40000000353337,[(57361320289297,2824609)]),
  (40000001374357,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R138 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001884867,[(41695100309887,15472871),(62270732617117,127033),(67281456675457,189977)]),
  (40000003926907,[]),
  (40000004947927,[(65114568391897,1075489)]),
  (40000005458437,[(45251669816377,4429511),(55795029152887,533959)]),
  (40000007500477,[]),
  (40000008010987,[(45586806358117,67406299)]),
  (40000000503487,[]),
  (40000001524507,[]),
  (40000002035017,[(62595846976687,1220249),(66641112390877,482569),(68170540110697,331159)]),
  (40000004077057,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R139 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004587567,[(55235860552897,104149)]),
  (40000005098077,[]),
  (40000006629607,[(53309057975197,190367),(53570066933407,13330927),(66608894615287,12279119)]),
  (40000007650627,[]),
  (40000008161137,[]),
  (40000008731707,[(64777071462127,139457)]),
  (40000001074057,[]),
  (40000002095077,[(67069479860407,2204207)]),
  (40000002605587,[]),
  (40000004647627,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R140 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005158137,[(47457476018977,1605887),(65663250966337,7065173)]),
  (40000005668647,[]),
  (40000007200177,[]),
  (40000008221197,[(49878221015647,497677)]),
  (40000000083067,[(67277157910987,8014049)]),
  (40000000593577,[(58002528236677,113749)]),
  (40000001104087,[(55444187011237,1736849),(60013507276747,645857)]),
  (40000002635617,[(41390230104247,195193)]),
  (40000003656637,[]),
  (40000004167147,[(63540172128457,413579)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R141 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006209187,[(66866653756927,608357)]),
  (40000007230207,[]),
  (40000007740717,[(65577925375987,2914507)]),
  (40000000653637,[(56323201567657,3738209)]),
  (40000001164147,[(52941046271137,1035241),(56654378593837,57139463)]),
  (40000001674657,[]),
  (40000003206187,[(43483540173097,1439561),(69469795357987,217499)]),
  (40000004227207,[]),
  (40000004737717,[(68839006649437,993617)]),
  (40000006779757,[(40204544142787,483323),(51020319272947,21285181),(60272872963327,6241009)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R142 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007800777,[(53963914317337,181303),(66494604339187,892523)]),
  (40000008311287,[]),
  (40000009362337,[]),
  (40000000173157,[(51673741982887,246809),(58774225452967,183503),(59186695070527,11593121)]),
  (40000002215197,[(43329207414517,19634063)]),
  (40000003236217,[(41311003636927,27566881)]),
  (40000003746727,[(40018006371367,10316239),(51018832187347,968557)]),
  (40000005788767,[(56629299820117,2874617)]),
  (40000006299277,[]),
  (40000006809787,[(41781752565577,497461),(42587787104887,903709)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R143 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008341317,[]),
  (40000008881857,[]),
  (40000001224207,[(61279249044037,19910183)]),
  (40000001734717,[]),
  (40000002245227,[]),
  (40000003776757,[]),
  (40000004797777,[(56783155311907,2048911)]),
  (40000005308287,[]),
  (40000007350327,[]),
  (40000008371347,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R144 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008421243,[(51503394575503,1764661)]),
  (40000009442263,[(42664019601073,41911559)]),
  (40000000253083,[]),
  (40000002295123,[(51803535656743,773609)]),
  (40000002805633,[]),
  (40000003316143,[(58321466466133,282589)]),
  (40000004847673,[]),
  (40000005868693,[(55094498551963,3867133)]),
  (40000006379203,[]),
  (40000008451273,[(46329288968833,762529),(58329890932183,52519627)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R145 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000283113,[(56416851704083,13997629),(63915439550833,10951069)]),
  (40000001304133,[]),
  (40000001814643,[]),
  (40000003856683,[(42699165692053,3593351),(53932124489113,28003037)]),
  (40000004877703,[(40505727314923,303337),(54490459065913,474413),(57044988823693,39321817),(63495874354783,151463989)]),
  (40000005388213,[(68804389106323,1498997)]),
  (40000007430253,[(66259105195153,3681031)]),
  (40000007940763,[(50510553226003,2499859),(64336627147663,17799583)]),
  (40000008991813,[]),
  (40000000313143,[(47890572032173,398557),(66427785386833,4017551)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R146 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000823653,[]),
  (40000002865693,[]),
  (40000003376203,[(58139461543033,326939)]),
  (40000003886713,[(54477334394353,135899)]),
  (40000005418243,[]),
  (40000006439263,[(62958163901503,142607)]),
  (40000006949773,[]),
  (40000008571393,[]),
  (40000009081903,[(54179966493523,300761)]),
  (40000009592413,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R147 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001424253,[(41269972136263,862297),(67058431242673,3960403)]),
  (40000002445273,[(57341990899063,425609)]),
  (40000002955783,[(47760627927883,8070781)]),
  (40000004997823,[(41029171205893,484111),(63236756956243,1065893)]),
  (40000006018843,[(49910450883163,1857281),(62137278716383,17065907)]),
  (40000006529353,[]),
  (40000009141963,[(61227644911303,10027819)]),
  (40000009652473,[]),
  (40000000463293,[(42806314774093,165311)]),
  (40000001994823,[(63954036329053,17043293),(66373720996453,486839)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R148 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003015843,[]),
  (40000003526353,[(48890933374153,15393421)]),
  (40000005568393,[(45355214117083,228539),(57647010473923,2010667)]),
  (40000006589413,[(59199786368593,126851)]),
  (40000007099923,[(50493092943163,4219231),(58347087131203,7518961)]),
  (40000009292113,[(62351557841443,5490941)]),
  (40000000102933,[(68030503754083,7411601)]),
  (40000002144973,[(45975049983733,6260599),(54984160854493,2352677)]),
  (40000003165993,[]),
  (40000003676503,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R149 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005718543,[]),
  (40000006229053,[]),
  (40000006739563,[(52279067403433,2440799),(54224446929523,4829723),(55961312219683,585269)]),
  (40000008271093,[(67581076786093,439811),(68852686745713,515279)]),
  (40000008841663,[]),
  (40000000162993,[]),
  (40000000673503,[]),
  (40000002715543,[]),
  (40000003736563,[(55617154515793,336239)]),
  (40000004247073,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R150 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006289113,[(46744288043323,246661),(59758274819113,4612957)]),
  (40000006799623,[]),
  (40000007310133,[]),
  (40000008871693,[(61003106517223,105023)]),
  (40000009382203,[]),
  (40000001724553,[]),
  (40000002235063,[]),
  (40000002745573,[(46210646354743,2343857)]),
  (40000004277103,[]),
  (40000005298123,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R151 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005808633,[(61003365345793,2751557)]),
  (40000007850673,[]),
  (40000009474603,[]),
  (40000000795933,[]),
  (40000001306443,[(63147021432673,108917)]),
  (40000003348483,[]),
  (40000003858993,[(45663720747823,10054339)]),
  (40000004369503,[(45120102132283,286999)]),
  (40000005901033,[(57708923927833,9092183)]),
  (40000006922053,[(53861125823683,2922659),(65343153260563,537497)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R152 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007432563,[(59049655409923,9267623)]),
  (40000000345483,[]),
  (40000001366503,[]),
  (40000001877013,[(65968933415563,250777)]),
  (40000003919053,[]),
  (40000004429563,[]),
  (40000004940073,[(68310170053303,436727)]),
  (40000006471603,[]),
  (40000007492623,[]),
  (40000008003133,[(65073987944143,5141393)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R153 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000495633,[]),
  (40000001006143,[]),
  (40000001516653,[]),
  (40000003048183,[(43768827297373,816887),(51907206696523,6220897),(62021791236583,1916351)]),
  (40000004069203,[(53965850523763,2000303)]),
  (40000004579713,[]),
  (40000006621753,[(66686831616583,2348597)]),
  (40000007642773,[(40075995014233,1230667),(53222033369683,700907)]),
  (40000008153283,[(42257688598303,393473),(68612095517143,424007)]),
  (40000008723853,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R154 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001066203,[(62320791898543,21252799),(69496515863953,2646179)]),
  (40000001576713,[(49939584309793,1699877)]),
  (40000002087223,[]),
  (40000003618753,[]),
  (40000004639773,[(54580995734443,109451)]),
  (40000005150283,[]),
  (40000007192323,[]),
  (40000008213343,[(66952924803943,124247)]),
  (40000008753883,[]),
  (40000000075213,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R155 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000585723,[(56430324876103,5679829),(59945395535203,683759)]),
  (40000002627763,[]),
  (40000003648783,[(65102510378083,5524943)]),
  (40000004159293,[]),
  (40000006201333,[]),
  (40000006711843,[(50932275118903,1384231)]),
  (40000007222353,[(64567585747843,3459853)]),
  (40000009324453,[(68552162303803,10558421)]),
  (40000000645783,[(46126984428703,3772757),(48956461599223,3367387)]),
  (40000001156293,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R156 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003198333,[(64737500893243,17493037)]),
  (40000004219353,[]),
  (40000004729863,[]),
  (40000006771903,[(65653378295683,443167)]),
  (40000007282413,[(45460496266363,5202709),(66518765748613,2834983)]),
  (40000007792923,[(66648334718143,8081537)]),
  (40000009354483,[]),
  (40000000165303,[(60244785746323,504187),(69296002971373,3949487)]),
  (40000002207343,[]),
  (40000002717853,[(46170974594923,44657131),(48387906642253,18676331),(55746013878733,934403),(58790601074383,329551)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R157 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003228363,[(41330752197913,2658661),(68860926439483,118132249)]),
  (40000004759893,[]),
  (40000005780913,[]),
  (40000006291423,[(55806504719143,6122927),(65815217142853,4087151)]),
  (40000008333463,[(58883636416783,439421)]),
  (40000000195333,[]),
  (40000001216353,[(50897942420503,1609163),(51843322706353,1198073),(51956876977183,3496489)]),
  (40000001726863,[(45863318836513,6809063),(67466109515983,2921729)]),
  (40000003768903,[]),
  (40000004789923,[(66482001431023,388963)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R158 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005300433,[]),
  (40000007342473,[(43723563138433,116911)]),
  (40000007852983,[(64037876607883,5566387)]),
  (40000008363493,[(42439548296323,594571),(55016971424593,585601)]),
  (40000008545983,[]),
  (40000009056493,[(53897278702753,16869887)]),
  (40000001398843,[]),
  (40000002419863,[(60331580827003,242629)]),
  (40000002930373,[]),
  (40000004972413,[(41792546483173,1987031),(65317078544203,242279)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R159 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005482923,[(45253745574523,233347)]),
  (40000005993433,[(56696518876483,5293853)]),
  (40000007524963,[]),
  (40000009116553,[]),
  (40000009627063,[(51110364342523,1034731),(60511235992693,6311057)]),
  (40000001969413,[]),
  (40000002990433,[]),
  (40000003500943,[]),
  (40000005542983,[]),
  (40000006053493,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R160 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006564003,[(63953614111873,1159601),(67527542489893,401507)]),
  (40000008095533,[]),
  (40000008636073,[(63229029941563,6298037),(66204215855263,30042827),(66894310000003,493447)]),
  (40000000978423,[]),
  (40000001488933,[]),
  (40000001999443,[]),
  (40000003530973,[]),
  (40000004551993,[(63181885364083,106747)]),
  (40000005062503,[(42105031786303,142369)]),
  (40000007104543,[(40482101096923,979907)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R161 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008125563,[(57493660932193,4185473)]),
  (40000008696133,[]),
  (40000009206643,[(47551625258623,260441)]),
  (40000001548993,[(48608088436393,152249)]),
  (40000002059503,[(68452277330923,187417)]),
  (40000002570013,[]),
  (40000004101543,[]),
  (40000005122563,[]),
  (40000005633073,[(60412586151403,5354719)]),
  (40000007675113,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R162 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009236673,[]),
  (40000000558003,[]),
  (40000001068513,[]),
  (40000003110553,[(48101630384293,26086289),(57213063284863,442753)]),
  (40000004131573,[(47972916519013,389539)]),
  (40000004642083,[(43514037434353,16660151),(45886319716723,2977033),(53891599969693,264769)]),
  (40000006684123,[(58494696597823,2783191),(61938804324883,106219),(64106937231823,436523)]),
  (40000007194633,[]),
  (40000007705143,[(67003420881883,4100293)]),
  (40000009266703,[(52350110460133,1475777),(62579801221423,256471)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R163 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000077523,[]),
  (40000002119563,[(45377209565173,2170141),(49908196655803,846359)]),
  (40000002630073,[]),
  (40000003140583,[(42514007593543,5359841),(51180409017223,12601093)]),
  (40000004672113,[]),
  (40000005693133,[(41036553365293,2449451),(43931348248273,6370849)]),
  (40000006203643,[(65391098109823,480937),(67274671211233,1773703)]),
  (40000008245683,[(43440430090543,566821)]),
  (40000008846283,[]),
  (40000000678123,[(63268043836483,4126513)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R164 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001699143,[]),
  (40000002209653,[]),
  (40000004251693,[]),
  (40000005272713,[(67085846415073,1416941)]),
  (40000005783223,[(55644538787323,179049229)]),
  (40000007825263,[(49933925939383,188285281),(54744875182483,246569),(69215163715183,3291311)]),
  (40000008335773,[(49716866787073,4210831),(64787837722093,457001)]),
  (40000008906343,[]),
  (40000009416853,[(45439197881563,313009)]),
  (40000001248693,[(64401065195953,8255561)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R165 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002269713,[]),
  (40000002780223,[(64070549790733,26820181),(69124864255933,5412689)]),
  (40000004822263,[]),
  (40000005843283,[(46823029680913,170239),(66472438590043,1490171)]),
  (40000006353793,[]),
  (40000008395833,[]),
  (40000009449193,[(43155784191313,6091663),(65918648095093,16323833)]),
  (40000000260013,[]),
  (40000000770523,[(56869866513253,386677),(61111870739713,33235691)]),
  (40000002302053,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R166 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003323073,[(51116061456253,1079621)]),
  (40000003833583,[]),
  (40000005875623,[]),
  (40000006896643,[(62837296521793,488239)]),
  (40000007407153,[]),
  (40000000320073,[]),
  (40000000830583,[]),
  (40000001341093,[(48426510031693,15773963)]),
  (40000002872623,[]),
  (40000003893643,[(47928094013593,1539961),(65153492193583,22706309)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R167 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004404153,[(57521572918603,1857617)]),
  (40000006446193,[(42515165162263,11934761)]),
  (40000007467213,[(61444935691933,587441),(67301201126953,946993),(69065894827723,183509)]),
  (40000007977723,[]),
  (40000009028773,[(40216457611123,721129),(65642914587043,361241)]),
  (40000009539283,[]),
  (40000001881633,[]),
  (40000002902653,[(42527053438663,8138443)]),
  (40000003413163,[]),
  (40000005455203,[(67107341110603,3580751)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R168 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005965713,[]),
  (40000006476223,[(49199677456723,218521)]),
  (40000008007753,[(46799461598683,840841)]),
  (40000008578323,[]),
  (40000009599343,[(56368653561013,5757989)]),
  (40000000410163,[]),
  (40000002452203,[(42633448887823,310447)]),
  (40000003473223,[]),
  (40000003983733,[]),
  (40000006025773,[(53988045371053,5624891)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R169 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006536283,[]),
  (40000007046793,[(41417558542153,1143161),(49498040491693,4588159)]),
  (40000008608353,[]),
  (40000009118863,[]),
  (40000001461213,[(41467205669683,4610153)]),
  (40000001971723,[]),
  (40000002482233,[]),
  (40000004013763,[(52634859006523,687749)]),
  (40000005034783,[]),
  (40000005545293,[(51006796670623,6480269)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R170 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007587333,[(42520452634453,2688373),(55893327940243,474541)]),
  (40000009148893,[(41669461593553,104971)]),
  (40000000470223,[]),
  (40000000980733,[]),
  (40000003022773,[]),
  (40000004043793,[]),
  (40000004554303,[(55939466332543,272347)]),
  (40000006596343,[]),
  (40000007106853,[(54025972240033,154157)]),
  (40000007617363,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R171 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008728473,[]),
  (40000000049803,[(40326103627603,4812329)]),
  (40000000560313,[(60381086185213,167047)]),
  (40000002602353,[]),
  (40000003112863,[(42519225999043,162389)]),
  (40000003623373,[(57595018190503,286397)]),
  (40000005154903,[(47745178520833,1648223),(51703088526883,3173539),(59890470759913,296279),(69847173445843,174989)]),
  (40000006175923,[]),
  (40000006686433,[]),
  (40000009299043,[(54148530015373,149531)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R172 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000620373,[]),
  (40000001130883,[]),
  (40000003172923,[(57880780307143,7790219)]),
  (40000003683433,[(58635930783223,429731)]),
  (40000004193943,[]),
  (40000005725473,[(50627247981103,455761),(54692465657623,5531347)]),
  (40000006746493,[]),
  (40000007257003,[(62014860167053,5986291)]),
  (40000008467443,[(55968385021573,2735713),(62208108301363,4514351)]),
  (40000008977953,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R173 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000809793,[]),
  (40000001830813,[(50158302873703,4838017),(59235030283453,324251)]),
  (40000002341323,[(40921201300003,158507),(50745852406273,14687843)]),
  (40000004383363,[(47116928827993,2535823),(48175843985293,5124569)]),
  (40000005404383,[]),
  (40000005914893,[]),
  (40000007956933,[]),
  (40000008527503,[]),
  (40000009038013,[(54602659540453,1235831),(59106118910863,119447),(66947173712443,4160881)]),
  (40000009548523,[(40807198350943,378503)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R174 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001380363,[(51628610532523,355939)]),
  (40000002401383,[(55385961069463,117281)]),
  (40000002911893,[]),
  (40000004953933,[(57161821665973,18868207)]),
  (40000005974953,[(56910979003903,752707)]),
  (40000006485463,[]),
  (40000000389373,[]),
  (40000001410393,[(45893232364003,303491)]),
  (40000001920903,[]),
  (40000003962943,[(51247919681983,102199)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R175 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004473453,[(57073321213933,3037109)]),
  (40000004983963,[(45526092971383,9143383),(48547080821263,108271),(48878965414303,253733)]),
  (40000006515493,[(56175500550193,8337103)]),
  (40000007536513,[(56010180054853,623341)]),
  (40000008047023,[(55141971013153,139387)]),
  (40000008617593,[(52680005967613,7258789)]),
  (40000000959943,[(56836577366593,667243),(65629841035783,3332501)]),
  (40000001980963,[(66017412570133,472469)]),
  (40000002491473,[(64940378902423,68374291)]),
  (40000004533513,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R176 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005044023,[(53773380549913,174749)]),
  (40000005554533,[]),
  (40000007086063,[]),
  (40000008107083,[]),
  (40000009668643,[]),
  (40000000479463,[]),
  (40000000989973,[]),
  (40000002521503,[]),
  (40000003542523,[]),
  (40000004053033,[(58178687766223,304879),(58869810078103,497741)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R177 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006095073,[(62832193683283,289169)]),
  (40000007116093,[(51242820798193,118457)]),
  (40000007626603,[(62656107042553,298201)]),
  (40000008677653,[]),
  (40000009188163,[(42181129980013,2552191),(66245362492333,45352733)]),
  (40000001530513,[]),
  (40000002551533,[]),
  (40000003062043,[]),
  (40000005104083,[(43058695648993,235783)]),
  (40000005614593,[(46241659132693,354701)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R178 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006125103,[(46153120872883,8529413)]),
  (40000007656633,[]),
  (40000008767743,[(65338955140483,114487)]),
  (40000001110093,[]),
  (40000001620603,[(46872183487153,128271127),(57537147837193,280069)]),
  (40000002131113,[(49357739259853,322901),(59607527778823,489689)]),
  (40000003662643,[]),
  (40000004683663,[(54825641359513,11124353)]),
  (40000005194173,[]),
  (40000007236213,[(51494159285593,4212127)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R179 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008257233,[]),
  (40000008827803,[]),
  (40000009338313,[]),
  (40000001680663,[(42203577254863,6496859),(53260719470983,8155943)]),
  (40000002191173,[]),
  (40000002701683,[(45113669569993,1539773),(56004772492693,556651)]),
  (40000004233213,[(49885123206943,1949719)]),
  (40000005254233,[]),
  (40000005764743,[(45797597774953,773081)]),
  (40000007806783,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R180 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000241743,[(43510570244683,386609)]),
  (40000001262763,[(44853958931323,235397)]),
  (40000001773273,[(41609752625983,5281657),(44906522061943,154897)]),
  (40000003815313,[(42439466150623,10826801)]),
  (40000004325823,[]),
  (40000004836333,[(42993135176533,7180819)]),
  (40000006367863,[(41123734853743,805573),(68216685868873,5065283)]),
  (40000007388883,[]),
  (40000007899393,[(41622950330503,185161)]),
  (40000009521013,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R181 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000331833,[(53800564068793,1053707),(60335478014353,2031791)]),
  (40000000842343,[]),
  (40000002373873,[(44573600202673,173969)]),
  (40000003394893,[(48688520111773,1212755419),(51127836951733,5305481)]),
  (40000003905403,[(47252995601353,707939)]),
  (40000005947443,[(55421989264183,553249)]),
  (40000006968463,[]),
  (40000007478973,[]),
  (40000000391893,[]),
  (40000000902403,[(60991294025203,224813),(62880163157353,942901)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R182 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001412913,[(62603906796973,234833)]),
  (40000002944443,[(51654539367973,21793987)]),
  (40000003965463,[(50237658172243,469439),(60680169831823,289001)]),
  (40000004475973,[(56617532783353,6538453)]),
  (40000006518013,[]),
  (40000007539033,[(56349446114503,8497639),(69249956216983,6502501)]),
  (40000008049543,[]),
  (40000009220713,[]),
  (40000000542043,[(56479511960413,885869)]),
  (40000001052553,[(50898572736553,1668509)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R183 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003094593,[(45578605203673,11188351),(47598546246793,455573),(50290559410633,153523)]),
  (40000004115613,[(59052591099043,460627),(66217936396153,69704287)]),
  (40000004626123,[(57164702146093,10192001)]),
  (40000006668163,[]),
  (40000007178673,[(48028198099423,152311),(60531418599193,358373)]),
  (40000007689183,[(58663743800203,3235649)]),
  (40000000091593,[(60289704937003,720179),(60862103043283,10390277)]),
  (40000001112613,[]),
  (40000001623123,[(49663909466713,263609)]),
  (40000003665163,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R184 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004686183,[(60052474513573,8466569),(66251536692883,217771)]),
  (40000005196693,[(44663567650243,1881617),(49761685915483,7002029)]),
  (40000007238733,[(40722769939393,1195721),(48715178703733,137453)]),
  (40000007749243,[(42130787149993,476647),(55036195595923,15952121),(59100656696623,437651)]),
  (40000008259753,[]),
  (40000008800293,[(58018201442743,2864209)]),
  (40000000121623,[(62493387237823,10818403),(63786404413273,661393)]),
  (40000000632133,[]),
  (40000002674173,[(41322448709083,1025749),(46837711842463,743377)]),
  (40000003184683,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R185 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003695193,[]),
  (40000005226723,[(47748903273613,1042133),(53869223369503,10634627),(57793242658693,814949)]),
  (40000006247743,[]),
  (40000006758253,[]),
  (40000009370863,[(54263878800673,851519),(56899759858483,7255253),(64927048708063,118055713)]),
  (40000000692193,[(66549652671043,562043)]),
  (40000001202703,[]),
  (40000003244743,[(67278751821823,18794119)]),
  (40000003755253,[(53758412639473,265483)]),
  (40000004265763,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R186 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005797293,[(63719705320813,1854233)]),
  (40000006818313,[(50125707203113,1154017),(56769538967683,10863701)]),
  (40000007328823,[]),
  (40000008890383,[]),
  (40000009400893,[(50526665871223,510823),(69415037102953,104999)]),
  (40000001232733,[(42710802696103,337859)]),
  (40000002253753,[]),
  (40000002764263,[(53780109855013,22864123),(57650111570593,174137)]),
  (40000004806303,[(65803042546783,3379633)]),
  (40000005827323,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R187 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006337833,[]),
  (40000008379873,[(46821441468343,1591033),(67877150232433,1638653)]),
  (40000008442243,[]),
  (40000008952753,[]),
  (40000001295103,[(56351728997413,53989681)]),
  (40000002316123,[]),
  (40000002826633,[(54798422172343,367687),(58663418847883,10194857)]),
  (40000004868673,[]),
  (40000005379183,[]),
  (40000005889693,[(57232630338733,293723)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R188 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007421223,[(55135956579553,191467)]),
  (40000008592393,[(69600455568493,319211)]),
  (40000009102903,[(64822088094613,319339)]),
  (40000001445253,[(47489655877513,1618453)]),
  (40000001955763,[]),
  (40000002466273,[]),
  (40000003997803,[(66795756511333,58892453)]),
  (40000005018823,[(52977860449363,132863),(57044930766673,1390111)]),
  (40000005529333,[]),
  (40000007571373,[(47154401918473,594157),(58761856046743,709211),(64417221502483,942041)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R189 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009162963,[]),
  (40000009673473,[(47455278704683,8243531)]),
  (40000002015823,[(61944066588253,11753869)]),
  (40000002526333,[]),
  (40000003036843,[]),
  (40000004568373,[]),
  (40000005589393,[(63931672438483,15771551)]),
  (40000006099903,[]),
  (40000008141943,[(49910724597583,1486057),(63136814494603,139753)]),
  (40000000003813,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R190 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001024833,[(55911120308893,6417599)]),
  (40000001535343,[]),
  (40000003577383,[]),
  (40000004598403,[]),
  (40000005108913,[]),
  (40000007150953,[]),
  (40000007661463,[(40793772092923,7216423),(49559731134763,3759211)]),
  (40000008171973,[(63682208693953,319819)]),
  (40000008742543,[]),
  (40000000574383,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R191 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001595403,[(66191482821313,253157),(69350487560203,2336471)]),
  (40000002105913,[(61374093494563,936451)]),
  (40000004147953,[(47918840763643,9311473),(64303751105443,2402293)]),
  (40000005168973,[(42177129688543,1750423)]),
  (40000005679483,[]),
  (40000007721523,[]),
  (40000008232033,[]),
  (40000009283083,[(56542025503813,1964447)]),
  (40000000604413,[(57816158403853,206411)]),
  (40000001114923,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R192 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003156963,[]),
  (40000003667473,[]),
  (40000004177983,[(62935173374923,500729)]),
  (40000005709513,[]),
  (40000006730533,[(65287088860843,3499843)]),
  (40000007241043,[(60003231742303,3271507)]),
  (40000008802603,[]),
  (40000009313113,[(47410756767223,223129),(51549527193013,12425713)]),
  (40000001144953,[(54356764505893,4633679)]),
  (40000002165973,[(48595527954823,119267),(54469728116653,232513),(57954729736753,828071),(69820690303213,9867467)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R193 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002676483,[]),
  (40000004718523,[(58237429754353,2810411)]),
  (40000005739543,[(43889009147833,148147),(57356126641663,15334841)]),
  (40000006250053,[(66182282470153,941989)]),
  (40000008292093,[]),
  (40000000724533,[]),
  (40000001745553,[]),
  (40000002256063,[(64715219763043,3950179)]),
  (40000004298103,[(45874437252493,882359)]),
  (40000004808613,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R194 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005319123,[(49634115715033,1603013),(54525271694743,4312447)]),
  (40000006850653,[(57690243274513,413579)]),
  (40000007871673,[(42006776735773,601189)]),
  (40000008382183,[]),
  (40000008474583,[]),
  (40000009495603,[(57116499556273,1360781)]),
  (40000000306423,[(62891666393713,289111)]),
  (40000002348463,[]),
  (40000003369483,[]),
  (40000003879993,[(69240184970113,242273)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R195 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005922033,[]),
  (40000006432543,[(60161423178013,8708173)]),
  (40000006943053,[]),
  (40000009045153,[(58921747210483,10733711)]),
  (40000000366483,[(61117253663623,1328603),(66635834090983,129263)]),
  (40000000876993,[(49263893504983,447323)]),
  (40000002919033,[(43592894191003,12943517),(63084130255303,595123)]),
  (40000003940053,[(69007916253433,216373)]),
  (40000004450563,[]),
  (40000006492603,[(43370833061713,508841)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R196 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007003113,[(58816154343103,303907),(60829179507253,113497)]),
  (40000007513623,[]),
  (40000009075183,[(69891922036093,829693)]),
  (40000009585693,[(43537874516293,579949)]),
  (40000001928043,[(50924646378763,2700917)]),
  (40000002438553,[]),
  (40000002949063,[(43732249667263,6241783)]),
  (40000004480593,[(68220874247683,46173637)]),
  (40000005501613,[(52638177788353,338137),(57586823830693,1093717),(65893871139253,743143),(66184677545143,126143)]),
  (40000006012123,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R197 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008054163,[]),
  (40000008624733,[(49798567564903,2322949),(56383687105903,236749)]),
  (40000009645753,[]),
  (40000000456573,[(51506383815043,369029),(56584384923223,161471)]),
  (40000002498613,[(61677878478373,830237)]),
  (40000003009123,[]),
  (40000003519633,[(67145565653323,1182703)]),
  (40000005051163,[(41828881600663,35661239),(60410015151643,140191)]),
  (40000006072183,[]),
  (40000006582693,[(62275461063973,251059)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R198 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008654763,[]),
  (40000000486603,[(63902995052053,6077833),(67926019077073,2121781)]),
  (40000001507623,[(69820922437423,16410703)]),
  (40000002018133,[(68231599642363,4137929)]),
  (40000004060173,[]),
  (40000005081193,[]),
  (40000005591703,[(41010014912023,3051017),(47732181373033,851723)]),
  (40000007633743,[]),
  (40000008144253,[]),
  (40000009195303,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R199 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000516633,[(68480404889053,1426627)]),
  (40000001027143,[(56264887404883,2076689),(66946186032883,127219)]),
  (40000003069183,[]),
  (40000003579693,[(59780106111883,4345039),(61565440752973,218143)]),
  (40000004090203,[]),
  (40000005621733,[]),
  (40000006642753,[]),
  (40000007153263,[(59189485861663,301237)]),
  (40000008774883,[(43715019143953,194119)]),
  (40000009285393,[(57801520552933,2171243)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R200 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000096213,[]),
  (40000001627743,[]),
  (40000002648763,[(41551933649383,605861),(55020059910973,3507689)]),
  (40000003159273,[(68362313805943,144139)]),
  (40000005201313,[(67805815533613,192103)]),
  (40000006222333,[(57410028301783,10390693)]),
  (40000006732843,[]),
  (40000009345453,[]),
  (40000000156273,[(43971528527083,119891),(51848384884453,2968223)]),
  (40000000666783,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R201 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002198313,[(44267342015053,1527677),(65600394015313,573109)]),
  (40000003219333,[(51157042542763,587621)]),
  (40000003729843,[(48295935193663,10640831)]),
  (40000005771883,[(65910438480043,3922637)]),
  (40000006792903,[]),
  (40000007303413,[(47776704661843,22479181),(55862075255143,263561)]),
  (40000008513853,[(55408140673273,6682009)]),
  (40000000856203,[]),
  (40000001877223,[(42607918728763,267523)]),
  (40000002387733,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R202 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004429773,[]),
  (40000004940283,[]),
  (40000005450793,[(44974074380623,503407)]),
  (40000006982323,[]),
  (40000008003343,[(60353837499343,992309),(60474676237363,1293533),(67384638396463,3277507)]),
  (40000008573913,[(45144937543093,112139),(64514781987043,10898273)]),
  (40000009084423,[]),
  (40000001426773,[(40165992221743,161779)]),
  (40000002447793,[(57751162624543,818569)]),
  (40000002958303,[(53049888286783,507079)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R203 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005000343,[]),
  (40000005510853,[]),
  (40000006021363,[]),
  (40000007552893,[(42289367185453,2654273),(49405758147133,174721),(60858657414943,608191)]),
  (40000000435783,[]),
  (40000000946293,[]),
  (40000001456803,[(61340677413403,1792277)]),
  (40000002988333,[(50337854992813,177889)]),
  (40000004009353,[(48201508991023,2982869),(63571181879593,13635253)]),
  (40000004519863,[(43973075141383,3992419)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R204 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006561903,[(43521983400283,1568053)]),
  (40000007582923,[(51470967673513,439601),(57457975230043,1786613),(68740421845483,876131)]),
  (40000008093433,[]),
  (40000008664003,[(59970681005623,18616123)]),
  (40000001006353,[(54760310270053,7986259)]),
  (40000001516863,[(40272213617023,624229),(60296292451783,7693709)]),
  (40000002027373,[]),
  (40000003558903,[]),
  (40000004579923,[]),
  (40000005090433,[(59416175253823,186552139)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R205 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007132473,[]),
  (40000008153493,[]),
  (40000008694033,[(56244128035483,166609),(65207640663553,20734267)]),
  (40000000015363,[(61238295744013,330917)]),
  (40000000525873,[(66610197969703,2206081)]),
  (40000002567913,[]),
  (40000003588933,[]),
  (40000004099443,[]),
  (40000006141483,[(50367015414103,25010939)]),
  (40000006651993,[(51918384343213,4212457),(64187929611193,158749),(64189074174613,9133409)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R206 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007162503,[]),
  (40000008724063,[(54312066213793,1110617)]),
  (40000009234573,[]),
  (40000001576923,[]),
  (40000002087433,[(43738883393593,959159)]),
  (40000002597943,[(43485246710293,210097),(45742985353453,8029243)]),
  (40000004129473,[(50134793123803,1917173)]),
  (40000005150493,[(52539754682803,5185487)]),
  (40000005661003,[]),
  (40000007703043,[(40596878127193,305407)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R207 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000135483,[]),
  (40000001156503,[]),
  (40000001667013,[(68928046732933,1057487)]),
  (40000003709053,[]),
  (40000004730073,[]),
  (40000005240583,[]),
  (40000007282623,[]),
  (40000007793133,[(63337364936233,114593)]),
  (40000008303643,[(42498696946093,192187)]),
  (40000008874213,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R208 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000706053,[]),
  (40000001727073,[(66003114973183,7723777)]),
  (40000002237583,[(40836678097603,170351)]),
  (40000004279623,[]),
  (40000005300643,[]),
  (40000005811153,[]),
  (40000007853193,[(50462316580063,1648181),(52250037344893,135349)]),
  (40000008363703,[(69517299897433,502321)]),
  (40000008467653,[(60745996430353,11680189)]),
  (40000008978163,[(45804371371993,2058611),(47069676533113,170609)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R209 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009488673,[(53254878365923,442319),(62406661976893,962459)]),
  (40000001320513,[]),
  (40000002341533,[]),
  (40000002852043,[]),
  (40000004894083,[]),
  (40000005915103,[(42869765898193,1781119)]),
  (40000006425613,[]),
  (40000000329523,[]),
  (40000001350543,[]),
  (40000001861053,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R210 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003903093,[(44761096739593,5520673)]),
  (40000004413603,[]),
  (40000004924113,[]),
  (40000006455643,[]),
  (40000007476663,[(53046090526663,109133),(54793208389153,188939)]),
  (40000007987173,[(67802016040993,169859)]),
  (40000009038223,[(46258297524673,13171163)]),
  (40000009548733,[(59604043308043,5113351)]),
  (40000000359553,[]),
  (40000001891083,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R211 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002912103,[(42698194778473,233693),(47035042573753,1103437),(64147012578883,2425417)]),
  (40000003422613,[(54757819865983,413557)]),
  (40000005464653,[(45675158287993,7283863),(66698033601433,443231)]),
  (40000006485673,[(66917829597853,2411219),(66966425044753,183283)]),
  (40000006996183,[(40641127406113,891659)]),
  (40000008617803,[(51610343554003,228211)]),
  (40000009128313,[(56841726370663,1498513)]),
  (40000001470663,[(56104173684793,490393)]),
  (40000002491683,[(56527672870903,1052479),(67411559224243,1175617)]),
  (40000003002193,[(56911907201383,34582157),(64191718540183,1473341)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R212 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005044233,[]),
  (40000005554743,[(42891327948703,120623),(47725701943153,767549)]),
  (40000006065253,[(49659500549893,5654221)]),
  (40000007596783,[(62228583476293,163129),(67660438975363,109509571)]),
  (40000009188373,[(45096944091433,16432259),(53284714312063,11500817)]),
  (40000009698883,[]),
  (40000002041233,[(65445974793433,6945313)]),
  (40000003062253,[]),
  (40000003572763,[(61503760417333,650401),(66393859130833,8864641)]),
  (40000005614803,[(65700818322373,13163159)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R213 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006125313,[]),
  (40000006635823,[]),
  (40000008167353,[(60608406027403,3162811)]),
  (40000009338523,[(52854164622493,648631)]),
  (40000000149343,[(41864988644713,5330219)]),
  (40000002191383,[(66597522140383,13258939)]),
  (40000002701893,[]),
  (40000003212403,[]),
  (40000004743933,[]),
  (40000005764953,[(44788364430043,172519)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R214 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006275463,[(63663932581483,1237493)]),
  (40000008317503,[]),
  (40000008888073,[]),
  (40000000209403,[(58446569961013,390829)]),
  (40000000719913,[(66652750703773,4774579),(69821726723983,327629)]),
  (40000002761953,[(59680023892723,8683637)]),
  (40000003272463,[(42216081747073,1621349),(58557236787283,919769)]),
  (40000003782973,[]),
  (40000005314503,[(51122232450523,5441083)]),
  (40000006335523,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R215 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006846033,[]),
  (40000008918103,[]),
  (40000000749943,[]),
  (40000001770963,[(44658433088503,1767569),(50909155816753,30935027),(53218399813813,106277)]),
  (40000002281473,[]),
  (40000004323513,[]),
  (40000005344533,[(44419387802023,327407)]),
  (40000005855043,[(60599043514243,1687853)]),
  (40000007897083,[(43517687772793,1625977)]),
  (40000008407593,[(57516853173013,1323899)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R216 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008413389,[(46472980138609,556403)]),
  (40000008923899,[(47413278297409,130729)]),
  (40000009434409,[]),
  (40000001266249,[(62572285660909,11314487)]),
  (40000002287269,[(43371857023519,133319)]),
  (40000002797779,[]),
  (40000004839819,[(66098951023129,279523)]),
  (40000005860839,[(58380569221999,151967)]),
  (40000006371349,[]),
  (40000000275259,[(58098535449979,29376253)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R217 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001296279,[(59520656520349,337291)]),
  (40000001806789,[(59709781586479,79350413)]),
  (40000003848829,[(52443542156029,692401)]),
  (40000004359339,[]),
  (40000004869849,[(53504116981339,6935491),(54148515886489,3809957)]),
  (40000006401379,[(43817484295609,1531909),(47656243309699,411469),(52196202613579,419623)]),
  (40000007422399,[]),
  (40000007932909,[(50959542168559,812363),(55574441277379,9404491)]),
  (40000008983959,[(40405349329369,2282711)]),
  (40000009494469,[(51649395382609,1461931)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R218 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000305289,[(56868896079019,2700449)]),
  (40000001836819,[(46744613380489,5747179)]),
  (40000002857839,[(53162986571719,2836879)]),
  (40000003368349,[]),
  (40000005410389,[(58699329684019,101021)]),
  (40000006431409,[(54339698337949,5785399)]),
  (40000006941919,[]),
  (40000008563539,[]),
  (40000009074049,[]),
  (40000001416399,[(69489726431149,897433)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R219 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002437419,[(57587829534259,377219)]),
  (40000002947929,[(42528634533409,1528441),(51981418924459,28056403)]),
  (40000004989969,[(58600790112889,465587)]),
  (40000005500479,[(55420291371469,10462643)]),
  (40000006010989,[]),
  (40000007542519,[(67164561669229,535991)]),
  (40000009134109,[]),
  (40000009644619,[(41226021361549,1059293)]),
  (40000001986969,[]),
  (40000003007989,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R220 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003518499,[(57945894671689,398023),(69826589067259,168527)]),
  (40000005560539,[]),
  (40000006071049,[(67641784945759,18432041)]),
  (40000006581559,[(51501413999059,580837)]),
  (40000008113089,[(47452697026759,18318889)]),
  (40000009284259,[(55014324329989,776287),(58390058942239,1361291),(60385663463149,230999)]),
  (40000000095079,[(41980414901449,380557)]),
  (40000002137119,[]),
  (40000002647629,[(42873031426249,262153),(67847036662429,928471)]),
  (40000003158139,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R221 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004689669,[(68514551970889,4651001)]),
  (40000005710689,[]),
  (40000006221199,[]),
  (40000008263239,[(58569414889009,20367349)]),
  (40000008833809,[]),
  (40000000155139,[]),
  (40000000665649,[]),
  (40000002707689,[]),
  (40000003218199,[(45086530353889,691181),(57994383121699,649457),(62436618048829,275783)]),
  (40000003728709,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R222 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005260239,[]),
  (40000006281259,[]),
  (40000006791769,[]),
  (40000008863839,[(62987022903829,440681)]),
  (40000000695679,[]),
  (40000001716699,[(67153633992469,9299723)]),
  (40000002227209,[(43227544975639,1145741)]),
  (40000004269249,[(42542312417629,841223)]),
  (40000005290269,[]),
  (40000005800779,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R223 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007842819,[(42307758087619,139187),(46486898623189,633377),(50818974170989,1092391)]),
  (40000008353329,[(63742356652999,31771547)]),
  (40000009448269,[]),
  (40000000769599,[]),
  (40000001280109,[]),
  (40000003322149,[(67345883453719,160649)]),
  (40000003832659,[(42153810297469,2077007),(48076673804029,1263931)]),
  (40000004343169,[(48281871256489,79797673),(69968176266859,4506283)]),
  (40000005874699,[(52922223883399,13345679)]),
  (40000006895719,[(57349318615459,427181)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R224 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007406229,[]),
  (40000009598419,[(68285052514549,7101683)]),
  (40000000409239,[(57271336321069,120871),(59074945178119,573901)]),
  (40000000919749,[]),
  (40000002451279,[(67691686231039,25864151)]),
  (40000003472299,[(48268610909389,3832783)]),
  (40000003982809,[(46906910739559,173807)]),
  (40000006024849,[(62855986952629,5035021)]),
  (40000007045869,[]),
  (40000007556379,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R225 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000469299,[(54491909611009,1079629),(59639224703929,1515419)]),
  (40000000979809,[]),
  (40000001490319,[(45575266906039,904559),(50673792558259,337367)]),
  (40000003021849,[(55532048721019,18979153),(58973265940459,21349541)]),
  (40000004042869,[(40027192273939,803399),(46386192641659,154369),(64379243687629,4028429)]),
  (40000004553379,[]),
  (40000006595419,[]),
  (40000007616439,[(48422161146229,4558823)]),
  (40000008126949,[(55156530327769,286673),(68926801932859,197203)]),
  (40000009177999,[(69000472129459,3828947)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R226 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009688509,[(57067002231109,7141177)]),
  (40000002030859,[(48967510931209,474899),(65244056336329,3033671)]),
  (40000003051879,[]),
  (40000003562389,[(42966382157569,1644823)]),
  (40000005604429,[]),
  (40000006114939,[(52876722877849,3230371)]),
  (40000006625449,[(56078969345269,9979297)]),
  (40000008156979,[(40701693431269,5439509)]),
  (40000008727549,[]),
  (40000000048879,[(47583295288399,380867),(48178332471139,443041)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R227 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000559389,[(57329845001299,2525687)]),
  (40000002601429,[]),
  (40000003622449,[]),
  (40000004132959,[(58431985550809,248981)]),
  (40000006174999,[(64018543447729,642407)]),
  (40000006685509,[(48993442857229,1122841),(50956679512609,206009),(55999839334309,2281151),(67972525589839,81366671)]),
  (40000007196019,[]),
  (40000008757579,[(40244188753639,68365511)]),
  (40000009268089,[(65810147181649,550441)]),
  (40000001610439,[(56377918475749,960667)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R228 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002120949,[(47964456378709,1328711)]),
  (40000002631459,[]),
  (40000004162989,[(42035037923749,222193),(69561109196449,282889)]),
  (40000005184009,[]),
  (40000005694519,[(60831855313099,3950659)]),
  (40000007736559,[]),
  (40000009298119,[(62764046864389,1180351)]),
  (40000000619449,[]),
  (40000001129959,[]),
  (40000003171999,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R229 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004193019,[(50083501226629,2608589)]),
  (40000004703529,[]),
  (40000006745569,[(57323294197039,1487273),(67087050649489,132049)]),
  (40000007256079,[]),
  (40000007766589,[]),
  (40000008877699,[]),
  (40000000199029,[(54358179714709,238639),(64199494888399,3200737)]),
  (40000000709539,[]),
  (40000002751579,[(57975390662059,4014709)]),
  (40000003262089,[(58914534557749,2284703),(60513392658589,4836257)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R230 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003772599,[(44627813168809,21144743)]),
  (40000005304129,[(51257358821539,471391)]),
  (40000006325149,[(56949884810689,176699)]),
  (40000006835659,[]),
  (40000008459589,[(54019668794269,2282321)]),
  (40000000801939,[]),
  (40000001822959,[(50315913128659,115601)]),
  (40000002333469,[]),
  (40000004375509,[]),
  (40000004886019,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R231 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005396529,[]),
  (40000006928059,[]),
  (40000007949079,[(43140680273869,2234677),(44833053085999,1582597),(65787758978119,3329839)]),
  (40000008519649,[(67646957329129,750137)]),
  (40000009030159,[(41242655715439,738264103)]),
  (40000001372509,[(62968430806459,2155609),(66113768682139,103069)]),
  (40000002393529,[(52884090920839,2764561),(58185844477939,126349),(64921163718589,11757341)]),
  (40000002904039,[]),
  (40000004946079,[]),
  (40000005456589,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R232 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005967099,[(58107387259099,2400161)]),
  (40000007498629,[(40854618085459,5057053),(51854415734299,227685841)]),
  (40000000381519,[(53482637379349,308317)]),
  (40000000892029,[]),
  (40000001402539,[]),
  (40000002934069,[(59414184661009,4100527)]),
  (40000003955089,[]),
  (40000004465599,[]),
  (40000006507639,[(43481690833759,5950927),(69654500156419,210153019)]),
  (40000007528659,[(56479751739589,3029339),(62290651724479,165331)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R233 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008039169,[(47985617320819,9018071),(69341948577079,743179)]),
  (40000008609739,[(57449634523459,4000343)]),
  (40000000952089,[]),
  (40000001462599,[(46501470877039,131927)]),
  (40000001973109,[]),
  (40000003504639,[(48168791431939,638051)]),
  (40000004525659,[(67586223576049,747563)]),
  (40000005036169,[]),
  (40000007078209,[]),
  (40000008099229,[(52983431151829,42480353),(69017891693929,113621)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R234 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008639769,[]),
  (40000009660789,[(43428287493769,120641)]),
  (40000000471609,[]),
  (40000002513649,[(41296996561999,9901543),(66350335562689,129293)]),
  (40000003534669,[]),
  (40000004045179,[(68823020867779,10288093)]),
  (40000006087219,[(62479852436179,518953)]),
  (40000006597729,[(40250665986709,10290901)]),
  (40000007108239,[]),
  (40000008669799,[(40609168601179,129509),(40679927839729,30605819),(48389707036849,360053)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R235 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009180309,[(54529844109919,406577),(58663560997219,5141743),(65622719983999,642881)]),
  (40000001522659,[]),
  (40000002033169,[(47350058526949,3487037)]),
  (40000002543679,[]),
  (40000004075209,[]),
  (40000005096229,[(43864245195949,5207347),(46409831839549,266009)]),
  (40000005606739,[(66086477988709,31385503)]),
  (40000007648779,[]),
  (40000000081219,[(58736037681499,301673)]),
  (40000001102239,[(50636749054069,10057549),(56850748755979,9432347)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R236 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001612749,[]),
  (40000003654789,[]),
  (40000004675809,[]),
  (40000005186319,[]),
  (40000007228359,[(43742293125709,3816647),(53728395572029,3022871),(58756491775159,120713),(67910971899949,167339)]),
  (40000007738869,[(55945376628319,270799)]),
  (40000008249379,[]),
  (40000008819949,[(45995940091279,1410217)]),
  (40000000651789,[]),
  (40000001672809,[(63544650890899,4817177)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R237 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002183319,[]),
  (40000004225359,[]),
  (40000005246379,[(42267501777679,6051797)]),
  (40000005756889,[(57464559493519,3895039)]),
  (40000007798929,[(41403106756189,491527)]),
  (40000008309439,[]),
  (40000008431869,[(52424981532409,503039)]),
  (40000008942379,[]),
  (40000001284729,[(63264901743529,1612669)]),
  (40000002305749,[(45414931845769,1189631),(46297147750339,1406387)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R238 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002816259,[(63348068417119,6109813),(65592654280639,7462913)]),
  (40000004858299,[]),
  (40000005368809,[(66104470675729,1600367)]),
  (40000005879319,[(67813023081289,1798633)]),
  (40000007410849,[]),
  (40000009002439,[(40289612646769,2244257)]),
  (40000009512949,[]),
  (40000001855299,[(43925126909149,295187)]),
  (40000002876319,[(53159727494359,794579),(58869595508209,110749)]),
  (40000003386829,[(56152208465839,305663),(65153928172819,205297)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R239 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005428869,[(56293108204819,336403)]),
  (40000005939379,[(54285486278509,2457613)]),
  (40000006449889,[(53305294315759,1265603)]),
  (40000007981419,[(44328096956629,3367027)]),
  (40000008521959,[(59502030641539,2487659)]),
  (40000000864309,[]),
  (40000001374819,[]),
  (40000001885329,[]),
  (40000003416859,[]),
  (40000004437879,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R240 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004948389,[(42113858390089,309109),(45650142271219,3443059)]),
  (40000006990429,[(69611065427389,288851)]),
  (40000008011449,[(40204312581919,1430641)]),
  (40000008551989,[(66702682840279,373567)]),
  (40000009573009,[(64753899744019,5971027)]),
  (40000000383829,[(62544378770359,4484219)]),
  (40000002425869,[(49486163450209,4818469),(63532022647579,13511777)]),
  (40000003446889,[]),
  (40000003957399,[]),
  (40000005999439,[(46072807314019,3084223)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R241 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006509949,[(62787711319819,1404439)]),
  (40000007020459,[]),
  (40000009152589,[(47097611814739,1001839),(61214928628339,867631)]),
  (40000009663099,[]),
  (40000002005449,[]),
  (40000002515959,[(60529726190419,52391359)]),
  (40000003026469,[]),
  (40000004557999,[(45047771732449,11631647)]),
  (40000005579019,[(58685430196879,6964799)]),
  (40000006089529,[(53325585706879,1017437)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R242 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008131569,[]),
  (40000008702139,[]),
  (40000000023469,[(43792889203549,1436297)]),
  (40000000533979,[]),
  (40000002576019,[]),
  (40000003086529,[(44892730416019,189643933)]),
  (40000003597039,[]),
  (40000005128569,[]),
  (40000006149589,[]),
  (40000006660099,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R243 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008852289,[(66569370601219,14437561)]),
  (40000009362799,[(42142952174809,132893)]),
  (40000000173619,[(43493227130839,581657)]),
  (40000001705149,[]),
  (40000002726169,[]),
  (40000003236679,[(62237231239669,235397)]),
  (40000005278719,[(43826445686509,1161091)]),
  (40000006299739,[(55620901159309,11567729)]),
  (40000006810249,[]),
  (40000009422859,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R244 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000233679,[(43976630641429,985079)]),
  (40000000744189,[(57747203447419,13526329)]),
  (40000002275719,[(62206036075669,1068677)]),
  (40000003296739,[]),
  (40000003807249,[(44391451157539,1586699)]),
  (40000005849289,[]),
  (40000006870309,[]),
  (40000007380819,[(47303127074689,7783873),(51843144576709,7115891)]),
  (40000008434179,[(45550432943809,514933),(52675699121839,4721737)]),
  (40000000776529,[(46064130568249,8843641)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R245 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001287039,[(48975648227299,3452821)]),
  (40000001797549,[]),
  (40000003329079,[(64430205145099,2039929)]),
  (40000004350099,[(47591389131079,261707),(60583551604369,4039901)]),
  (40000004860609,[]),
  (40000006902649,[(43343868333559,2717327),(60676477187119,1496393)]),
  (40000007923669,[]),
  (40000009034779,[(41792317752979,357241),(54166803967069,566723)]),
  (40000000356109,[(60918439107319,23029459)]),
  (40000000866619,[(48008685710779,3070789)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R246 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002908659,[(51556717958539,8597651),(61596624585289,235813)]),
  (40000003929679,[(51404385348109,1776941)]),
  (40000004440189,[]),
  (40000006482229,[]),
  (40000006992739,[]),
  (40000007503249,[]),
  (40000009605349,[(48418380256039,5560267),(56357372827549,128437)]),
  (40000000926679,[(44381195704639,3391939)]),
  (40000001437189,[(42676456298269,22836679),(51400522378999,9310111),(53406127280299,2327207)]),
  (40000003479229,[(42521583390079,14617891)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R247 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004500249,[(43660880899429,921761)]),
  (40000005010759,[]),
  (40000007052799,[(40603347170179,11374283)]),
  (40000007563309,[(63250145093929,20743831)]),
  (40000008073819,[]),
  (40000000055809,[(42118053463279,16586501641),(58379932937119,236167)]),
  (40000001076829,[]),
  (40000001587339,[]),
  (40000003629379,[(62720887274839,144704591)]),
  (40000004139889,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R248 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004650399,[]),
  (40000006181929,[(59847298466749,1419533)]),
  (40000007202949,[]),
  (40000007713459,[(45483766253719,7797511)]),
  (40000000626379,[(63686449612579,1318139)]),
  (40000001647399,[]),
  (40000002157909,[(56155796122219,447743)]),
  (40000004199949,[(43496335057969,403969),(57469756970419,235998293)]),
  (40000004710459,[]),
  (40000005220969,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R249 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006752499,[]),
  (40000007773519,[]),
  (40000008284029,[]),
  (40000009335079,[]),
  (40000000145899,[(62948322122479,1733177)]),
  (40000000656409,[]),
  (40000002187939,[(56377628062549,1163039)]),
  (40000003208959,[(44035103348029,10645241)]),
  (40000003719469,[]),
  (40000005761509,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R250 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006782529,[]),
  (40000007293039,[(68233001672629,411311)]),
  (40000000205959,[]),
  (40000000716469,[(53765422476559,748217),(61878679678609,65865187),(64182171759499,2228543)]),
  (40000001226979,[(54838800382159,2897053)]),
  (40000002758509,[]),
  (40000003779529,[]),
  (40000004290039,[]),
  (40000006332079,[]),
  (40000007353099,[(45070801591609,3994897),(63664699934629,15175241)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R251 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007863609,[]),
  (40000008914659,[(67753664013829,4562219)]),
  (40000009425169,[]),
  (40000001767519,[(68876783971789,468983)]),
  (40000002788539,[]),
  (40000003299049,[(42222551466889,276041),(43967506298509,142789),(64396973977129,47477597)]),
  (40000005341089,[(57397243229119,489901)]),
  (40000005851599,[]),
  (40000006362109,[(43188168369139,15720517)]),
  (40000007893639,[(40310262177979,1826873),(55431409609369,4158887),(65193313421029,136991)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R252 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008924109,[(59405674323229,144737)]),
  (40000009434619,[]),
  (40000000245439,[(51139027244539,423727),(57594384332719,752639)]),
  (40000001776969,[]),
  (40000002797989,[]),
  (40000003308499,[(50471992325989,2937757)]),
  (40000005350539,[(57487547352469,124493)]),
  (40000006371559,[(65918800212499,432979)]),
  (40000006882069,[]),
  (40000009494679,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R253 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000305499,[]),
  (40000000816009,[(49517685832849,204923)]),
  (40000002347539,[(58875240199009,2983417)]),
  (40000003368559,[(63915723927289,127291)]),
  (40000003879069,[]),
  (40000005921109,[]),
  (40000006942129,[]),
  (40000007452639,[(42629603111329,403969),(60325038569029,1123897),(66565528124329,5350861)]),
  (40000008623809,[]),
  (40000009644829,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R254 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000455649,[]),
  (40000002497689,[]),
  (40000003518709,[(41868687595969,7185341)]),
  (40000004029219,[(42891277924729,2732441)]),
  (40000006071259,[]),
  (40000006581769,[]),
  (40000007092279,[(47837831897089,2837777),(49151072926189,354883),(57447314780089,1946801)]),
  (40000009194379,[(68887916943079,4160899)]),
  (40000000515709,[(64260845744329,232433)]),
  (40000001026219,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R255 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003068259,[(41167302561619,785303)]),
  (40000004089279,[(54557250342829,10239847)]),
  (40000004599789,[]),
  (40000006641829,[(55811975694709,260213),(62356618429339,4482391)]),
  (40000007152339,[(49282397089159,2368297)]),
  (40000007662849,[(47797481757259,811933),(60579073660339,9278119),(68162397998929,9227641)]),
  (40000009224409,[]),
  (40000000035229,[]),
  (40000002077269,[]),
  (40000002587779,[(62163163757929,833461),(65445199364779,8762911)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R256 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003098289,[]),
  (40000004629819,[]),
  (40000005650839,[(53755504628059,11968547),(55745774319469,45505237)]),
  (40000006161349,[(44688399821299,440497)]),
  (40000008203389,[]),
  (40000008773959,[(40235788838479,110321),(57696132909649,259123),(59736511199599,1737559)]),
  (40000000095289,[(50597881389289,1418023),(56458938471169,13144543)]),
  (40000000605799,[(60579532188409,3761419)]),
  (40000002647839,[]),
  (40000003158349,[(45416707741639,274889)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R257 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003668859,[]),
  (40000005200389,[]),
  (40000006221409,[(40325518118119,2327371),(57383460849949,581797)]),
  (40000006731919,[(59998070998099,113287)]),
  (40000008803989,[(54522180978499,1361273),(60944830711999,5047267)]),
  (40000000635829,[]),
  (40000001656849,[]),
  (40000002167359,[(64404228213559,2541229)]),
  (40000004209399,[]),
  (40000005230419,[(61511851616449,10948159)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R258 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005740929,[]),
  (40000007782969,[(40452449823019,249059),(59678360567059,1078739)]),
  (40000008293479,[(41790939655699,8065727)]),
  (40000009344529,[]),
  (40000000665859,[]),
  (40000001176369,[(59766155554339,1282783),(68732810881969,4425181)]),
  (40000003218409,[(51040122478579,11528609),(62246339230309,6084367)]),
  (40000003728919,[]),
  (40000004239429,[]),
  (40000005770959,[(43116933254629,1733227),(51033383746579,1663747)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R259 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006791979,[(65367547850839,269057)]),
  (40000007302489,[]),
  (40000008505999,[]),
  (40000000848349,[(58888090789069,294247)]),
  (40000001358859,[]),
  (40000001869369,[]),
  (40000003400899,[]),
  (40000004421919,[(61293695080159,196439)]),
  (40000004932429,[(45296462458789,1315159),(49636937938129,5060777)]),
  (40000006974469,[(43944424711729,130873)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R260 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007995489,[(41699422782559,1452329)]),
  (40000008566059,[]),
  (40000009076569,[]),
  (40000001418919,[]),
  (40000001929429,[]),
  (40000002439939,[(41901170779009,7782403),(51457848549649,377369)]),
  (40000003971469,[(46447455812299,412019),(54717644298859,502787),(56775899117479,18497177),(67259906050879,1196633)]),
  (40000004992489,[]),
  (40000005502999,[(62168016518149,79804451)]),
  (40000007545039,[(55436288204839,20337413)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R261 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009106599,[(40488010210189,8834041)]),
  (40000000427929,[(65442296997619,6606469)]),
  (40000000938439,[(65642450611279,3181259)]),
  (40000002980479,[(43963354512619,488303),(44382099829609,2740603),(65148893627359,7242523)]),
  (40000004001499,[(46693934664919,10153007),(47304132463129,102181319)]),
  (40000004512009,[(57302534626879,13560467),(68383276188769,11533721)]),
  (40000006554049,[(59012475619639,8557229)]),
  (40000007064559,[(55733389229059,431521)]),
  (40000007575069,[(45751817048479,5589293)]),
  (40000009677169,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R262 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000998499,[(60033226640929,699119)]),
  (40000001509009,[]),
  (40000003551049,[]),
  (40000004572069,[]),
  (40000005082579,[(55607300976769,381757),(66124723342219,112213)]),
  (40000007124619,[]),
  (40000007635129,[(50017236386659,26696041)]),
  (40000008145639,[(63834639295969,432923),(65613610940419,1852189)]),
  (40000008686179,[]),
  (40000000007509,[(52560662071459,243453053)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R263 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000518019,[(47907488496409,101477),(68451005130049,983261)]),
  (40000002560059,[]),
  (40000003070569,[]),
  (40000003581079,[]),
  (40000005112609,[(58676535114739,189593)]),
  (40000006133629,[(49949996634079,1110449)]),
  (40000006644139,[]),
  (40000008716209,[(66012647057899,354247)]),
  (40000000548049,[]),
  (40000001569069,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R264 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002079579,[(54503065864789,15731501)]),
  (40000004121619,[(56201929811569,6208309),(58369277043619,370399)]),
  (40000005142639,[(51513430476049,180413)]),
  (40000005653149,[(67557649416799,10908949)]),
  (40000007695189,[(55748686270819,112643),(68624268169999,4422127)]),
  (40000008205699,[]),
  (40000000127629,[(50762388164029,439357)]),
  (40000001148649,[(69870138305509,3970579)]),
  (40000001659159,[(47420623397689,162989),(68629393269979,1841821)]),
  (40000003701199,[(41580354793519,5462467),(55957012218649,1267831)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R265 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004211709,[]),
  (40000004722219,[]),
  (40000006253749,[(62025548222179,153469)]),
  (40000007274769,[(68921883337849,877351)]),
  (40000007785279,[(51995013027499,704243)]),
  (40000000698199,[(41332224020629,512311)]),
  (40000001719219,[]),
  (40000002229729,[(56345648226409,222329)]),
  (40000004271769,[(46306927003879,8183633),(63631436616289,1195121)]),
  (40000004782279,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R266 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005292789,[]),
  (40000006824319,[]),
  (40000007845339,[(61525472596129,5915339)]),
  (40000008355849,[(40958793613279,5417221),(43298562534769,243707)]),
  (40000008448249,[]),
  (40000009469269,[(68074346019529,4801039)]),
  (40000000280089,[(42437299584529,3826393),(47508743702269,2406721)]),
  (40000002322129,[(68507643424069,4607333)]),
  (40000003343149,[]),
  (40000003853659,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R267 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005895699,[(40275506190769,8222303),(65647286014159,570049)]),
  (40000006406209,[]),
  (40000006916719,[]),
  (40000008478279,[(50517983726059,9927623),(60948613265389,2765813)]),
  (40000008988789,[]),
  (40000001331139,[(59334024819919,108463)]),
  (40000001841649,[(59001325963429,5693683)]),
  (40000002352159,[(43044667145329,950281),(47385385116919,1902421)]),
  (40000003883689,[]),
  (40000004904709,[(52495950636979,1425293)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R268 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005415219,[(42446015041279,2753533)]),
  (40000007457259,[(50005092196909,4023473)]),
  (40000009048849,[(43786515832909,12897251),(65610207252439,315199)]),
  (40000009559359,[]),
  (40000001901709,[(60185105290159,1263607),(67627202142349,7473041)]),
  (40000002412219,[(43399433367139,157229),(48073287191779,716531)]),
  (40000002922729,[(41324311298119,17748977)]),
  (40000004454259,[]),
  (40000005475279,[(62975234391919,267373)]),
  (40000005985789,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R269 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008027829,[]),
  (40000009589389,[(61211340179839,8749219)]),
  (40000000910719,[(45809310146449,733127)]),
  (40000001421229,[(42248699953309,11660647),(68862408684919,523177)]),
  (40000003463269,[(44679648002839,346309),(63681573505399,12696451),(64234659528889,449759)]),
  (40000004484289,[]),
  (40000004994799,[]),
  (40000007036839,[]),
  (40000007547349,[(64847519126239,102367)]),
  (40000008057859,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R270 : List (ℕ × List (ℕ × ℕ)) := [
  (40000008598399,[(49484928062419,3566461)]),
  (40000009619419,[]),
  (40000000430239,[(44169121186039,243973),(54855143563069,647131),(67033453546909,8952679)]),
  (40000002472279,[]),
  (40000002982789,[]),
  (40000003493299,[(43095271569199,390157),(60721519138129,1070291)]),
  (40000005024829,[]),
  (40000006045849,[(51333783420769,293261)]),
  (40000006556359,[]),
  (40000008688489,[(63420375778609,1301879)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R271 : List (ℕ × List (ℕ × ℕ)) := [
  (40000009198999,[(44396849576929,212154947)]),
  (40000001030839,[]),
  (40000002051859,[(42037722626749,132817)]),
  (40000002562369,[]),
  (40000004604409,[(57513764868409,499819)]),
  (40000005625429,[]),
  (40000006135939,[]),
  (40000008177979,[]),
  (40000008748549,[]),
  (40000009259059,[(53075637564799,584777),(69460994092339,11649661939)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R272 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000069879,[]),
  (40000001601409,[]),
  (40000002622429,[]),
  (40000003132939,[(44183139940789,7197397),(56500882968379,1751551),(63233486295829,261229),(65231234448229,472847)]),
  (40000005174979,[]),
  (40000006195999,[(50609071232569,7426681),(68550752720299,475751)]),
  (40000006706509,[(49608956106559,81734347),(68835574927969,1527803)]),
  (40000008898699,[]),
  (40000009409209,[(50437467530299,9092971)]),
  (40000001751559,[(64315271940769,3541757)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R273 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002772579,[(45753160502899,1009927)]),
  (40000003283089,[]),
  (40000005325129,[(57596494245139,495559)]),
  (40000005835639,[(43514620609309,262133),(59620257476629,388369)]),
  (40000006346149,[]),
  (40000007877679,[(58199322831499,994271)]),
  (40000008931039,[]),
  (40000000252369,[(43854298169839,1963883)]),
  (40000000762879,[(47607603425539,2156039),(64534687639579,999133)]),
  (40000002804919,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R274 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003825939,[(40268045059399,1846297)]),
  (40000004336449,[]),
  (40000006378489,[(42596264202649,163841),(43873829771929,829121)]),
  (40000006888999,[]),
  (40000007399509,[]),
  (40000008961069,[(48772980878779,3216449),(52426010228749,173993)]),
  (40000009471579,[]),
  (40000001813929,[(55732705000129,195527)]),
  (40000002324439,[]),
  (40000002834949,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R275 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004366479,[]),
  (40000005387499,[]),
  (40000005898009,[(52898275372099,560317)]),
  (40000007940049,[]),
  (40000009501609,[(47598281062489,11457431),(47961359858569,359311),(51127881857209,43867363)]),
  (40000000822939,[(46253090275549,306253),(56938996256299,404251)]),
  (40000001333449,[(56819477186629,2441041)]),
  (40000003375489,[]),
  (40000004396509,[]),
  (40000004907019,[(55459758816619,905963)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R276 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006949059,[(64729764291349,1164589)]),
  (40000007459569,[]),
  (40000007970079,[(55059659366869,9725741)]),
  (40000009081189,[(45357720149899,143483),(50632954754539,1421813),(50674304533009,2122123)]),
  (40000000402519,[]),
  (40000000913029,[(52259264509609,10976711)]),
  (40000002955069,[(53915740811089,327277)]),
  (40000003465579,[]),
  (40000003976089,[(51534797726569,1584767)]),
  (40000005507619,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R277 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006528639,[(59211707226829,142573),(68512575073099,561521)]),
  (40000007039149,[(63857674953229,781883),(67300773912529,491837)]),
  (40000009651759,[(65180123600749,7612883)]),
  (40000000973089,[]),
  (40000001483599,[]),
  (40000003525639,[]),
  (40000004036149,[(48498872414149,640691)]),
  (40000004546659,[(42005075965009,4611209),(57272514120979,389923)]),
  (40000006078189,[]),
  (40000007099209,[(40622989088839,1094143),(69123006234439,2477947)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R278 : List (ℕ × List (ℕ × ℕ)) := [
  (40000007609719,[(55996600562059,8926201)]),
  (40000000102219,[]),
  (40000000612729,[]),
  (40000001123239,[]),
  (40000002654769,[(42207855792259,1321247)]),
  (40000003675789,[(43676680869979,8519009),(47981306295079,168491)]),
  (40000004186299,[(42036104912959,52374793)]),
  (40000006228339,[(40083724252729,790523),(48398851403059,239633)]),
  (40000007249359,[]),
  (40000007759869,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R279 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000672789,[(50103993151369,306763),(61184977205509,5828309)]),
  (40000001183299,[]),
  (40000001693809,[]),
  (40000003225339,[]),
  (40000004246359,[]),
  (40000004756869,[(42089899964269,4079837),(50823044954839,433429)]),
  (40000006798909,[]),
  (40000007819929,[(44645102063719,676573),(56980741019359,6948947)]),
  (40000008330439,[(41396036213689,2240747),(55703845239199,1258783)]),
  (40000009381489,[(64514530602679,3672283)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R280 : List (ℕ × List (ℕ × ℕ)) := [
  (40000000192309,[]),
  (40000002234349,[]),
  (40000003255369,[(64686810370339,238573)]),
  (40000003765879,[(62062724646079,159899)]),
  (40000005807919,[(45164790042529,59740019)]),
  (40000006318429,[(40008406249969,3649001),(42389893538149,3466343)]),
  (40000006828939,[]),
  (40000008360469,[(45765746588719,1052237)]),
  (40000008459799,[(40611661211509,318569),(46410698475529,1264933)]),
  (40000008970309,[(47071732859539,289253)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R281 : List (ℕ × List (ℕ × ℕ)) := [
  (40000001312659,[(62532235687309,213833),(66737400491149,496477)]),
  (40000002333679,[(50009122144369,818683)]),
  (40000002844189,[]),
  (40000004886229,[]),
  (40000005396739,[]),
  (40000005907249,[]),
  (40000007438779,[]),
  (40000000321669,[(68052163380589,793159)]),
  (40000000832179,[(63451484527819,1959739)]),
  (40000001342689,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R282 : List (ℕ × List (ℕ × ℕ)) := [
  (40000002874219,[]),
  (40000003895239,[]),
  (40000004405749,[(57922073120299,1547431),(67034931875299,477277)]),
  (40000006447789,[(66656549010439,15183661),(67726929201319,1287947)]),
  (40000007468809,[(62277760776619,9859373)]),
  (40000007979319,[]),
  (40000009030369,[(51769399483189,518657)]),
  (40000009540879,[(62997974530879,1531633)]),
  (40000001883229,[]),
  (40000002904249,[(42644497286779,3268847),(48089301871999,3924181)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R283 : List (ℕ × List (ℕ × ℕ)) := [
  (40000003414759,[(63717006424459,368899),(66356825556409,3113569)]),
  (40000005456799,[]),
  (40000005967309,[]),
  (40000006477819,[]),
  (40000008009349,[(60844118036089,945731)]),
  (40000008609949,[(41611621803139,121343)]),
  (40000009120459,[]),
  (40000001462809,[(51927555060769,16572019)]),
  (40000001973319,[(62680690103419,7491821),(65835475477159,1715309),(65902432437229,2128837)]),
  (40000002483829,[(63170350364509,7605473)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R284 : List (ℕ × List (ℕ × ℕ)) := [
  (40000004015359,[]),
  (40000005036379,[]),
  (40000005546889,[(59539904955919,4822163)]),
  (40000007588929,[(59265619164139,3846863)]),
  (40000009180519,[(46707655205599,210853),(53000009003329,327757),(69356741745679,154823),(69979607339029,113134537)]),
  (40000009691029,[(61349037080719,130687)]),
  (40000002033379,[(44121545809729,204301)]),
  (40000002543889,[]),
  (40000003054399,[]),
  (40000004585929,[(51989985388729,171469),(63406520518729,154159)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R285 : List (ℕ × List (ℕ × ℕ)) := [
  (40000005606949,[]),
  (40000006117459,[(64343870992789,252313)]),
  (40000008159499,[(68519492582929,6290909)]),
  (40000008820159,[(46382802527449,3460993)]),
  (40000009330669,[(63566861139169,77598203)]),
  (40000001162509,[(45981635090779,143489)]),
  (40000002183529,[]),
  (40000002694039,[(54220078023499,69287671)]),
  (40000004736079,[]),
  (40000005757099,[(51403494804049,56140831),(54190982016559,114713)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R286 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006267609,[]),
  (40000008309649,[(44067185323549,1088209)]),
  (40000008880219,[(45388012080799,1026979),(45884034828019,3064651),(61579791895009,3776557),(67393339895269,2345753)]),
  (40000009390729,[]),
  (40000000201549,[(67654291676359,295663)]),
  (40000001733079,[(50307319113439,372629),(62645092000879,119533)]),
  (40000002754099,[(65583565608949,299017)]),
  (40000003264609,[]),
  (40000005306649,[(40646479945459,2157361)]),
  (40000006327669,[(65500598034259,1187897)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_R287 : List (ℕ × List (ℕ × ℕ)) := [
  (40000006838179,[(45180029285779,53147239),(50218969742329,2079041)]),
  (40000000742089,[(44350796691589,415543),(48431281680169,1245847)]),
  (40000001763109,[(45836538028669,2206993),(48534409805269,9838553),(57644950334359,9473467)]),
  (40000002273619,[]),
  (40000004315659,[]),
  (40000004826169,[(44459689495609,122033)]),
  (40000005336679,[(59734073140129,4654603)]),
  (40000006868209,[]),
  (40000007889229,[]),
  (40000008399739,[(45402396240589,223589)])]

theorem a088647h4b_hxs : ∀ x ∈ a088647h4b_xs, 0 < x := by simp [a088647h4b_xs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4b_hr : a088647h4b_rs.all (a088647h4b_ruleOK (10^14) 223092870) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c0 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R0.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c1 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R1.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c2 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R2.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c3 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R3.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c4 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R4.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c5 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R5.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c6 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R6.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c7 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R7.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c8 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R8.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c9 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R9.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c10 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R10.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R10 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c11 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R11.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R11 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c12 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R12.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c13 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R13.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c14 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R14.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R14 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c15 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R15.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c16 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R16.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c17 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R17.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R17 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c18 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R18.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R18 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c19 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R19.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R19 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c20 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R20.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R20 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c21 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R21.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R21 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c22 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R22.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R22 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c23 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R23.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c24 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R24.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c25 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R25.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c26 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R26.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R26 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c27 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R27.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R27 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c28 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R28.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R28 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c29 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R29.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R29 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c30 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R30.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R30 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c31 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R31.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R31 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c32 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R32.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c33 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R33.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R33 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c34 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R34.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R34 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c35 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R35.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R35 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c36 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R36.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c37 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R37.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R37 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c38 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R38.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R38 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c39 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R39.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R39 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c40 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R40.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R40 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c41 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R41.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R41 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c42 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R42.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R42 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c43 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R43.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R43 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c44 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R44.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R44 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c45 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R45.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R45 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c46 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R46.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R46 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c47 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R47.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R47 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c48 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R48.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c49 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R49.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R49 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c50 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R50.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R50 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c51 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R51.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R51 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c52 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R52.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R52 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c53 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R53.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c54 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R54.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c55 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R55.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c56 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R56.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R56 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c57 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R57.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c58 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R58.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R58 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c59 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R59.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R59 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c60 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R60.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R60 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c61 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R61.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R61 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c62 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R62.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R62 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c63 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R63.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R63 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c64 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R64.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R64 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c65 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R65.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R65 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c66 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R66.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R66 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c67 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R67.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R67 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c68 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R68.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c69 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R69.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R69 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c70 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R70.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R70 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c71 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R71.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R71 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c72 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R72.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R72 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c73 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R73.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R73 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c74 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R74.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c75 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R75.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R75 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c76 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R76.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R76 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c77 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R77.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R77 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c78 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R78.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R78 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c79 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R79.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c80 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R80.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R80 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c81 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R81.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R81 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c82 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R82.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R82 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c83 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R83.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c84 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R84.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R84 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c85 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R85.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c86 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R86.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R86 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c87 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R87.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c88 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R88.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R88 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c89 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R89.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R89 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c90 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R90.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R90 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c91 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R91.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c92 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R92.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R92 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c93 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R93.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c94 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R94.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R94 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c95 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R95.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c96 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R96.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R96 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c97 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R97.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R97 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c98 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R98.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R98 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c99 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R99.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c100 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R100.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R100 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c101 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R101.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R101 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c102 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R102.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R102 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c103 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R103.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R103 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c104 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R104.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c105 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R105.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R105 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c106 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R106.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R106 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c107 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R107.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R107 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c108 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R108.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R108 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c109 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R109.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R109 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c110 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R110.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R110 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c111 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R111.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R111 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c112 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R112.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R112 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c113 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R113.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R113 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c114 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R114.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R114 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c115 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R115.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R115 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c116 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R116.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R116 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c117 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R117.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R117 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c118 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R118.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R118 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c119 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R119.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R119 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c120 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R120.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R120 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c121 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R121.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R121 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c122 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R122.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R122 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c123 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R123.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R123 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c124 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R124.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R124 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c125 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R125.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R125 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c126 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R126.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R126 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c127 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R127.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R127 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c128 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R128.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R128 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c129 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R129.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R129 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c130 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R130.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R130 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c131 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R131.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R131 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c132 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R132.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R132 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c133 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R133.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R133 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c134 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R134.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R134 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c135 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R135.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R135 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c136 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R136.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c137 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R137.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R137 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c138 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R138.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R138 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c139 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R139.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R139 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c140 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R140.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R140 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c141 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R141.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R141 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c142 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R142.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R142 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c143 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R143.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R143 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c144 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R144.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c145 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R145.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R145 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c146 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R146.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R146 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c147 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R147.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R147 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c148 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R148.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R148 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c149 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R149.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R149 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c150 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R150.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R150 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c151 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R151.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R151 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c152 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R152.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c153 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R153.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R153 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c154 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R154.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R154 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c155 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R155.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R155 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c156 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R156.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R156 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c157 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R157.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R157 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c158 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R158.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R158 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c159 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R159.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R159 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c160 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R160.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R160 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c161 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R161.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R161 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c162 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R162.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R162 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c163 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R163.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R163 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c164 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R164.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R164 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c165 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R165.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R165 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c166 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R166.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R166 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c167 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R167.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R167 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c168 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R168.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R168 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c169 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R169.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R169 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c170 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R170.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R170 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c171 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R171.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R171 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c172 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R172.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R172 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c173 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R173.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R173 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c174 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R174.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R174 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c175 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R175.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R175 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c176 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R176.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c177 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R177.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R177 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c178 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R178.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R178 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c179 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R179.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R179 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c180 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R180.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R180 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c181 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R181.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R181 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c182 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R182.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R182 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c183 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R183.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R183 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c184 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R184.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R184 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c185 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R185.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R185 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c186 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R186.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R186 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c187 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R187.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R187 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c188 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R188.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R188 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c189 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R189.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R189 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c190 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R190.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R190 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c191 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R191.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R191 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c192 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R192.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R192 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c193 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R193.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R193 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c194 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R194.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R194 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c195 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R195.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R195 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c196 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R196.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R196 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c197 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R197.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R197 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c198 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R198.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R198 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c199 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R199.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R199 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c200 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R200.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R200 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c201 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R201.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R201 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c202 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R202.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R202 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c203 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R203.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R203 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c204 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R204.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R204 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c205 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R205.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R205 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c206 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R206.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R206 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c207 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R207.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R207 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c208 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R208.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c209 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R209.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R209 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c210 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R210.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R210 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c211 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R211.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R211 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c212 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R212.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R212 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c213 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R213.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R213 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c214 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R214.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R214 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c215 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R215.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R215 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c216 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R216.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R216 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c217 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R217.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R217 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c218 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R218.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R218 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c219 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R219.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R219 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c220 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R220.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R220 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c221 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R221.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R221 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c222 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R222.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R222 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c223 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R223.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R223 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c224 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R224.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R224 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c225 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R225.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R225 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c226 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R226.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R226 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c227 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R227.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R227 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c228 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R228.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R228 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c229 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R229.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R229 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c230 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R230.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R230 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c231 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R231.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R231 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c232 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R232.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R232 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c233 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R233.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R233 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c234 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R234.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R234 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c235 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R235.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R235 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c236 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R236.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R236 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c237 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R237.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R237 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c238 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R238.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R238 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c239 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R239.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R239 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c240 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R240.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R240 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c241 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R241.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R241 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c242 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R242.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R242 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c243 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R243.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R243 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c244 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R244.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R244 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c245 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R245.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R245 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c246 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R246.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R246 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c247 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R247.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R247 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c248 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R248.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c249 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R249.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R249 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c250 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R250.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R250 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c251 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R251.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R251 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c252 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R252.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R252 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c253 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R253.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c254 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R254.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R254 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c255 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R255.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R255 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c256 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R256.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R256 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c257 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R257.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R257 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c258 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R258.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R258 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c259 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R259.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R259 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c260 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R260.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R260 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c261 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R261.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R261 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c262 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R262.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R262 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c263 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R263.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R263 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c264 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R264.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R264 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c265 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R265.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R265 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c266 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R266.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R266 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c267 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R267.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R267 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c268 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R268.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R268 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c269 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R269.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R269 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c270 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R270.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R270 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c271 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R271.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R271 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c272 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R272.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R272 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c273 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R273.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R273 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c274 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R274.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R274 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c275 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R275.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R275 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c276 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R276.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R276 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c277 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R277.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R277 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c278 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R278.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R278 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c279 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R279.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R279 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c280 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R280.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R280 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c281 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R281.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R281 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c282 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R282.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R282 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c283 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R283.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R283 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c284 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R284.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R284 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c285 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R285.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R285 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c286 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R286.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R286 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4b_c287 : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R287.map Prod.fst) :=
  a088647h4b_rows_sound (b := (10^14)) (P := a088647h4b_P) (M19 := 9699690) (M := 223092870) (hi := 69999999999999) (w := 134474) a088647h4b_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4b_hr a088647h4b_R287 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4b_rows : a088647h4b_RowsGood (10^14) a088647h4b_P 9699690 69999999999999 a088647h4b_xs (a088647h4b_R0.map Prod.fst ++ (a088647h4b_R1.map Prod.fst ++ (a088647h4b_R2.map Prod.fst ++ (a088647h4b_R3.map Prod.fst ++ (a088647h4b_R4.map Prod.fst ++ (a088647h4b_R5.map Prod.fst ++ (a088647h4b_R6.map Prod.fst ++ (a088647h4b_R7.map Prod.fst ++ (a088647h4b_R8.map Prod.fst ++ (a088647h4b_R9.map Prod.fst ++ (a088647h4b_R10.map Prod.fst ++ (a088647h4b_R11.map Prod.fst ++ (a088647h4b_R12.map Prod.fst ++ (a088647h4b_R13.map Prod.fst ++ (a088647h4b_R14.map Prod.fst ++ (a088647h4b_R15.map Prod.fst ++ (a088647h4b_R16.map Prod.fst ++ (a088647h4b_R17.map Prod.fst ++ (a088647h4b_R18.map Prod.fst ++ (a088647h4b_R19.map Prod.fst ++ (a088647h4b_R20.map Prod.fst ++ (a088647h4b_R21.map Prod.fst ++ (a088647h4b_R22.map Prod.fst ++ (a088647h4b_R23.map Prod.fst ++ (a088647h4b_R24.map Prod.fst ++ (a088647h4b_R25.map Prod.fst ++ (a088647h4b_R26.map Prod.fst ++ (a088647h4b_R27.map Prod.fst ++ (a088647h4b_R28.map Prod.fst ++ (a088647h4b_R29.map Prod.fst ++ (a088647h4b_R30.map Prod.fst ++ (a088647h4b_R31.map Prod.fst ++ (a088647h4b_R32.map Prod.fst ++ (a088647h4b_R33.map Prod.fst ++ (a088647h4b_R34.map Prod.fst ++ (a088647h4b_R35.map Prod.fst ++ (a088647h4b_R36.map Prod.fst ++ (a088647h4b_R37.map Prod.fst ++ (a088647h4b_R38.map Prod.fst ++ (a088647h4b_R39.map Prod.fst ++ (a088647h4b_R40.map Prod.fst ++ (a088647h4b_R41.map Prod.fst ++ (a088647h4b_R42.map Prod.fst ++ (a088647h4b_R43.map Prod.fst ++ (a088647h4b_R44.map Prod.fst ++ (a088647h4b_R45.map Prod.fst ++ (a088647h4b_R46.map Prod.fst ++ (a088647h4b_R47.map Prod.fst ++ (a088647h4b_R48.map Prod.fst ++ (a088647h4b_R49.map Prod.fst ++ (a088647h4b_R50.map Prod.fst ++ (a088647h4b_R51.map Prod.fst ++ (a088647h4b_R52.map Prod.fst ++ (a088647h4b_R53.map Prod.fst ++ (a088647h4b_R54.map Prod.fst ++ (a088647h4b_R55.map Prod.fst ++ (a088647h4b_R56.map Prod.fst ++ (a088647h4b_R57.map Prod.fst ++ (a088647h4b_R58.map Prod.fst ++ (a088647h4b_R59.map Prod.fst ++ (a088647h4b_R60.map Prod.fst ++ (a088647h4b_R61.map Prod.fst ++ (a088647h4b_R62.map Prod.fst ++ (a088647h4b_R63.map Prod.fst ++ (a088647h4b_R64.map Prod.fst ++ (a088647h4b_R65.map Prod.fst ++ (a088647h4b_R66.map Prod.fst ++ (a088647h4b_R67.map Prod.fst ++ (a088647h4b_R68.map Prod.fst ++ (a088647h4b_R69.map Prod.fst ++ (a088647h4b_R70.map Prod.fst ++ (a088647h4b_R71.map Prod.fst ++ (a088647h4b_R72.map Prod.fst ++ (a088647h4b_R73.map Prod.fst ++ (a088647h4b_R74.map Prod.fst ++ (a088647h4b_R75.map Prod.fst ++ (a088647h4b_R76.map Prod.fst ++ (a088647h4b_R77.map Prod.fst ++ (a088647h4b_R78.map Prod.fst ++ (a088647h4b_R79.map Prod.fst ++ (a088647h4b_R80.map Prod.fst ++ (a088647h4b_R81.map Prod.fst ++ (a088647h4b_R82.map Prod.fst ++ (a088647h4b_R83.map Prod.fst ++ (a088647h4b_R84.map Prod.fst ++ (a088647h4b_R85.map Prod.fst ++ (a088647h4b_R86.map Prod.fst ++ (a088647h4b_R87.map Prod.fst ++ (a088647h4b_R88.map Prod.fst ++ (a088647h4b_R89.map Prod.fst ++ (a088647h4b_R90.map Prod.fst ++ (a088647h4b_R91.map Prod.fst ++ (a088647h4b_R92.map Prod.fst ++ (a088647h4b_R93.map Prod.fst ++ (a088647h4b_R94.map Prod.fst ++ (a088647h4b_R95.map Prod.fst ++ (a088647h4b_R96.map Prod.fst ++ (a088647h4b_R97.map Prod.fst ++ (a088647h4b_R98.map Prod.fst ++ (a088647h4b_R99.map Prod.fst ++ (a088647h4b_R100.map Prod.fst ++ (a088647h4b_R101.map Prod.fst ++ (a088647h4b_R102.map Prod.fst ++ (a088647h4b_R103.map Prod.fst ++ (a088647h4b_R104.map Prod.fst ++ (a088647h4b_R105.map Prod.fst ++ (a088647h4b_R106.map Prod.fst ++ (a088647h4b_R107.map Prod.fst ++ (a088647h4b_R108.map Prod.fst ++ (a088647h4b_R109.map Prod.fst ++ (a088647h4b_R110.map Prod.fst ++ (a088647h4b_R111.map Prod.fst ++ (a088647h4b_R112.map Prod.fst ++ (a088647h4b_R113.map Prod.fst ++ (a088647h4b_R114.map Prod.fst ++ (a088647h4b_R115.map Prod.fst ++ (a088647h4b_R116.map Prod.fst ++ (a088647h4b_R117.map Prod.fst ++ (a088647h4b_R118.map Prod.fst ++ (a088647h4b_R119.map Prod.fst ++ (a088647h4b_R120.map Prod.fst ++ (a088647h4b_R121.map Prod.fst ++ (a088647h4b_R122.map Prod.fst ++ (a088647h4b_R123.map Prod.fst ++ (a088647h4b_R124.map Prod.fst ++ (a088647h4b_R125.map Prod.fst ++ (a088647h4b_R126.map Prod.fst ++ (a088647h4b_R127.map Prod.fst ++ (a088647h4b_R128.map Prod.fst ++ (a088647h4b_R129.map Prod.fst ++ (a088647h4b_R130.map Prod.fst ++ (a088647h4b_R131.map Prod.fst ++ (a088647h4b_R132.map Prod.fst ++ (a088647h4b_R133.map Prod.fst ++ (a088647h4b_R134.map Prod.fst ++ (a088647h4b_R135.map Prod.fst ++ (a088647h4b_R136.map Prod.fst ++ (a088647h4b_R137.map Prod.fst ++ (a088647h4b_R138.map Prod.fst ++ (a088647h4b_R139.map Prod.fst ++ (a088647h4b_R140.map Prod.fst ++ (a088647h4b_R141.map Prod.fst ++ (a088647h4b_R142.map Prod.fst ++ (a088647h4b_R143.map Prod.fst ++ (a088647h4b_R144.map Prod.fst ++ (a088647h4b_R145.map Prod.fst ++ (a088647h4b_R146.map Prod.fst ++ (a088647h4b_R147.map Prod.fst ++ (a088647h4b_R148.map Prod.fst ++ (a088647h4b_R149.map Prod.fst ++ (a088647h4b_R150.map Prod.fst ++ (a088647h4b_R151.map Prod.fst ++ (a088647h4b_R152.map Prod.fst ++ (a088647h4b_R153.map Prod.fst ++ (a088647h4b_R154.map Prod.fst ++ (a088647h4b_R155.map Prod.fst ++ (a088647h4b_R156.map Prod.fst ++ (a088647h4b_R157.map Prod.fst ++ (a088647h4b_R158.map Prod.fst ++ (a088647h4b_R159.map Prod.fst ++ (a088647h4b_R160.map Prod.fst ++ (a088647h4b_R161.map Prod.fst ++ (a088647h4b_R162.map Prod.fst ++ (a088647h4b_R163.map Prod.fst ++ (a088647h4b_R164.map Prod.fst ++ (a088647h4b_R165.map Prod.fst ++ (a088647h4b_R166.map Prod.fst ++ (a088647h4b_R167.map Prod.fst ++ (a088647h4b_R168.map Prod.fst ++ (a088647h4b_R169.map Prod.fst ++ (a088647h4b_R170.map Prod.fst ++ (a088647h4b_R171.map Prod.fst ++ (a088647h4b_R172.map Prod.fst ++ (a088647h4b_R173.map Prod.fst ++ (a088647h4b_R174.map Prod.fst ++ (a088647h4b_R175.map Prod.fst ++ (a088647h4b_R176.map Prod.fst ++ (a088647h4b_R177.map Prod.fst ++ (a088647h4b_R178.map Prod.fst ++ (a088647h4b_R179.map Prod.fst ++ (a088647h4b_R180.map Prod.fst ++ (a088647h4b_R181.map Prod.fst ++ (a088647h4b_R182.map Prod.fst ++ (a088647h4b_R183.map Prod.fst ++ (a088647h4b_R184.map Prod.fst ++ (a088647h4b_R185.map Prod.fst ++ (a088647h4b_R186.map Prod.fst ++ (a088647h4b_R187.map Prod.fst ++ (a088647h4b_R188.map Prod.fst ++ (a088647h4b_R189.map Prod.fst ++ (a088647h4b_R190.map Prod.fst ++ (a088647h4b_R191.map Prod.fst ++ (a088647h4b_R192.map Prod.fst ++ (a088647h4b_R193.map Prod.fst ++ (a088647h4b_R194.map Prod.fst ++ (a088647h4b_R195.map Prod.fst ++ (a088647h4b_R196.map Prod.fst ++ (a088647h4b_R197.map Prod.fst ++ (a088647h4b_R198.map Prod.fst ++ (a088647h4b_R199.map Prod.fst ++ (a088647h4b_R200.map Prod.fst ++ (a088647h4b_R201.map Prod.fst ++ (a088647h4b_R202.map Prod.fst ++ (a088647h4b_R203.map Prod.fst ++ (a088647h4b_R204.map Prod.fst ++ (a088647h4b_R205.map Prod.fst ++ (a088647h4b_R206.map Prod.fst ++ (a088647h4b_R207.map Prod.fst ++ (a088647h4b_R208.map Prod.fst ++ (a088647h4b_R209.map Prod.fst ++ (a088647h4b_R210.map Prod.fst ++ (a088647h4b_R211.map Prod.fst ++ (a088647h4b_R212.map Prod.fst ++ (a088647h4b_R213.map Prod.fst ++ (a088647h4b_R214.map Prod.fst ++ (a088647h4b_R215.map Prod.fst ++ (a088647h4b_R216.map Prod.fst ++ (a088647h4b_R217.map Prod.fst ++ (a088647h4b_R218.map Prod.fst ++ (a088647h4b_R219.map Prod.fst ++ (a088647h4b_R220.map Prod.fst ++ (a088647h4b_R221.map Prod.fst ++ (a088647h4b_R222.map Prod.fst ++ (a088647h4b_R223.map Prod.fst ++ (a088647h4b_R224.map Prod.fst ++ (a088647h4b_R225.map Prod.fst ++ (a088647h4b_R226.map Prod.fst ++ (a088647h4b_R227.map Prod.fst ++ (a088647h4b_R228.map Prod.fst ++ (a088647h4b_R229.map Prod.fst ++ (a088647h4b_R230.map Prod.fst ++ (a088647h4b_R231.map Prod.fst ++ (a088647h4b_R232.map Prod.fst ++ (a088647h4b_R233.map Prod.fst ++ (a088647h4b_R234.map Prod.fst ++ (a088647h4b_R235.map Prod.fst ++ (a088647h4b_R236.map Prod.fst ++ (a088647h4b_R237.map Prod.fst ++ (a088647h4b_R238.map Prod.fst ++ (a088647h4b_R239.map Prod.fst ++ (a088647h4b_R240.map Prod.fst ++ (a088647h4b_R241.map Prod.fst ++ (a088647h4b_R242.map Prod.fst ++ (a088647h4b_R243.map Prod.fst ++ (a088647h4b_R244.map Prod.fst ++ (a088647h4b_R245.map Prod.fst ++ (a088647h4b_R246.map Prod.fst ++ (a088647h4b_R247.map Prod.fst ++ (a088647h4b_R248.map Prod.fst ++ (a088647h4b_R249.map Prod.fst ++ (a088647h4b_R250.map Prod.fst ++ (a088647h4b_R251.map Prod.fst ++ (a088647h4b_R252.map Prod.fst ++ (a088647h4b_R253.map Prod.fst ++ (a088647h4b_R254.map Prod.fst ++ (a088647h4b_R255.map Prod.fst ++ (a088647h4b_R256.map Prod.fst ++ (a088647h4b_R257.map Prod.fst ++ (a088647h4b_R258.map Prod.fst ++ (a088647h4b_R259.map Prod.fst ++ (a088647h4b_R260.map Prod.fst ++ (a088647h4b_R261.map Prod.fst ++ (a088647h4b_R262.map Prod.fst ++ (a088647h4b_R263.map Prod.fst ++ (a088647h4b_R264.map Prod.fst ++ (a088647h4b_R265.map Prod.fst ++ (a088647h4b_R266.map Prod.fst ++ (a088647h4b_R267.map Prod.fst ++ (a088647h4b_R268.map Prod.fst ++ (a088647h4b_R269.map Prod.fst ++ (a088647h4b_R270.map Prod.fst ++ (a088647h4b_R271.map Prod.fst ++ (a088647h4b_R272.map Prod.fst ++ (a088647h4b_R273.map Prod.fst ++ (a088647h4b_R274.map Prod.fst ++ (a088647h4b_R275.map Prod.fst ++ (a088647h4b_R276.map Prod.fst ++ (a088647h4b_R277.map Prod.fst ++ (a088647h4b_R278.map Prod.fst ++ (a088647h4b_R279.map Prod.fst ++ (a088647h4b_R280.map Prod.fst ++ (a088647h4b_R281.map Prod.fst ++ (a088647h4b_R282.map Prod.fst ++ (a088647h4b_R283.map Prod.fst ++ (a088647h4b_R284.map Prod.fst ++ (a088647h4b_R285.map Prod.fst ++ (a088647h4b_R286.map Prod.fst ++ (a088647h4b_R287.map Prod.fst)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  (a088647h4b_rowsGood_append a088647h4b_c0 (a088647h4b_rowsGood_append a088647h4b_c1 (a088647h4b_rowsGood_append a088647h4b_c2 (a088647h4b_rowsGood_append a088647h4b_c3 (a088647h4b_rowsGood_append a088647h4b_c4 (a088647h4b_rowsGood_append a088647h4b_c5 (a088647h4b_rowsGood_append a088647h4b_c6 (a088647h4b_rowsGood_append a088647h4b_c7 (a088647h4b_rowsGood_append a088647h4b_c8 (a088647h4b_rowsGood_append a088647h4b_c9 (a088647h4b_rowsGood_append a088647h4b_c10 (a088647h4b_rowsGood_append a088647h4b_c11 (a088647h4b_rowsGood_append a088647h4b_c12 (a088647h4b_rowsGood_append a088647h4b_c13 (a088647h4b_rowsGood_append a088647h4b_c14 (a088647h4b_rowsGood_append a088647h4b_c15 (a088647h4b_rowsGood_append a088647h4b_c16 (a088647h4b_rowsGood_append a088647h4b_c17 (a088647h4b_rowsGood_append a088647h4b_c18 (a088647h4b_rowsGood_append a088647h4b_c19 (a088647h4b_rowsGood_append a088647h4b_c20 (a088647h4b_rowsGood_append a088647h4b_c21 (a088647h4b_rowsGood_append a088647h4b_c22 (a088647h4b_rowsGood_append a088647h4b_c23 (a088647h4b_rowsGood_append a088647h4b_c24 (a088647h4b_rowsGood_append a088647h4b_c25 (a088647h4b_rowsGood_append a088647h4b_c26 (a088647h4b_rowsGood_append a088647h4b_c27 (a088647h4b_rowsGood_append a088647h4b_c28 (a088647h4b_rowsGood_append a088647h4b_c29 (a088647h4b_rowsGood_append a088647h4b_c30 (a088647h4b_rowsGood_append a088647h4b_c31 (a088647h4b_rowsGood_append a088647h4b_c32 (a088647h4b_rowsGood_append a088647h4b_c33 (a088647h4b_rowsGood_append a088647h4b_c34 (a088647h4b_rowsGood_append a088647h4b_c35 (a088647h4b_rowsGood_append a088647h4b_c36 (a088647h4b_rowsGood_append a088647h4b_c37 (a088647h4b_rowsGood_append a088647h4b_c38 (a088647h4b_rowsGood_append a088647h4b_c39 (a088647h4b_rowsGood_append a088647h4b_c40 (a088647h4b_rowsGood_append a088647h4b_c41 (a088647h4b_rowsGood_append a088647h4b_c42 (a088647h4b_rowsGood_append a088647h4b_c43 (a088647h4b_rowsGood_append a088647h4b_c44 (a088647h4b_rowsGood_append a088647h4b_c45 (a088647h4b_rowsGood_append a088647h4b_c46 (a088647h4b_rowsGood_append a088647h4b_c47 (a088647h4b_rowsGood_append a088647h4b_c48 (a088647h4b_rowsGood_append a088647h4b_c49 (a088647h4b_rowsGood_append a088647h4b_c50 (a088647h4b_rowsGood_append a088647h4b_c51 (a088647h4b_rowsGood_append a088647h4b_c52 (a088647h4b_rowsGood_append a088647h4b_c53 (a088647h4b_rowsGood_append a088647h4b_c54 (a088647h4b_rowsGood_append a088647h4b_c55 (a088647h4b_rowsGood_append a088647h4b_c56 (a088647h4b_rowsGood_append a088647h4b_c57 (a088647h4b_rowsGood_append a088647h4b_c58 (a088647h4b_rowsGood_append a088647h4b_c59 (a088647h4b_rowsGood_append a088647h4b_c60 (a088647h4b_rowsGood_append a088647h4b_c61 (a088647h4b_rowsGood_append a088647h4b_c62 (a088647h4b_rowsGood_append a088647h4b_c63 (a088647h4b_rowsGood_append a088647h4b_c64 (a088647h4b_rowsGood_append a088647h4b_c65 (a088647h4b_rowsGood_append a088647h4b_c66 (a088647h4b_rowsGood_append a088647h4b_c67 (a088647h4b_rowsGood_append a088647h4b_c68 (a088647h4b_rowsGood_append a088647h4b_c69 (a088647h4b_rowsGood_append a088647h4b_c70 (a088647h4b_rowsGood_append a088647h4b_c71 (a088647h4b_rowsGood_append a088647h4b_c72 (a088647h4b_rowsGood_append a088647h4b_c73 (a088647h4b_rowsGood_append a088647h4b_c74 (a088647h4b_rowsGood_append a088647h4b_c75 (a088647h4b_rowsGood_append a088647h4b_c76 (a088647h4b_rowsGood_append a088647h4b_c77 (a088647h4b_rowsGood_append a088647h4b_c78 (a088647h4b_rowsGood_append a088647h4b_c79 (a088647h4b_rowsGood_append a088647h4b_c80 (a088647h4b_rowsGood_append a088647h4b_c81 (a088647h4b_rowsGood_append a088647h4b_c82 (a088647h4b_rowsGood_append a088647h4b_c83 (a088647h4b_rowsGood_append a088647h4b_c84 (a088647h4b_rowsGood_append a088647h4b_c85 (a088647h4b_rowsGood_append a088647h4b_c86 (a088647h4b_rowsGood_append a088647h4b_c87 (a088647h4b_rowsGood_append a088647h4b_c88 (a088647h4b_rowsGood_append a088647h4b_c89 (a088647h4b_rowsGood_append a088647h4b_c90 (a088647h4b_rowsGood_append a088647h4b_c91 (a088647h4b_rowsGood_append a088647h4b_c92 (a088647h4b_rowsGood_append a088647h4b_c93 (a088647h4b_rowsGood_append a088647h4b_c94 (a088647h4b_rowsGood_append a088647h4b_c95 (a088647h4b_rowsGood_append a088647h4b_c96 (a088647h4b_rowsGood_append a088647h4b_c97 (a088647h4b_rowsGood_append a088647h4b_c98 (a088647h4b_rowsGood_append a088647h4b_c99 (a088647h4b_rowsGood_append a088647h4b_c100 (a088647h4b_rowsGood_append a088647h4b_c101 (a088647h4b_rowsGood_append a088647h4b_c102 (a088647h4b_rowsGood_append a088647h4b_c103 (a088647h4b_rowsGood_append a088647h4b_c104 (a088647h4b_rowsGood_append a088647h4b_c105 (a088647h4b_rowsGood_append a088647h4b_c106 (a088647h4b_rowsGood_append a088647h4b_c107 (a088647h4b_rowsGood_append a088647h4b_c108 (a088647h4b_rowsGood_append a088647h4b_c109 (a088647h4b_rowsGood_append a088647h4b_c110 (a088647h4b_rowsGood_append a088647h4b_c111 (a088647h4b_rowsGood_append a088647h4b_c112 (a088647h4b_rowsGood_append a088647h4b_c113 (a088647h4b_rowsGood_append a088647h4b_c114 (a088647h4b_rowsGood_append a088647h4b_c115 (a088647h4b_rowsGood_append a088647h4b_c116 (a088647h4b_rowsGood_append a088647h4b_c117 (a088647h4b_rowsGood_append a088647h4b_c118 (a088647h4b_rowsGood_append a088647h4b_c119 (a088647h4b_rowsGood_append a088647h4b_c120 (a088647h4b_rowsGood_append a088647h4b_c121 (a088647h4b_rowsGood_append a088647h4b_c122 (a088647h4b_rowsGood_append a088647h4b_c123 (a088647h4b_rowsGood_append a088647h4b_c124 (a088647h4b_rowsGood_append a088647h4b_c125 (a088647h4b_rowsGood_append a088647h4b_c126 (a088647h4b_rowsGood_append a088647h4b_c127 (a088647h4b_rowsGood_append a088647h4b_c128 (a088647h4b_rowsGood_append a088647h4b_c129 (a088647h4b_rowsGood_append a088647h4b_c130 (a088647h4b_rowsGood_append a088647h4b_c131 (a088647h4b_rowsGood_append a088647h4b_c132 (a088647h4b_rowsGood_append a088647h4b_c133 (a088647h4b_rowsGood_append a088647h4b_c134 (a088647h4b_rowsGood_append a088647h4b_c135 (a088647h4b_rowsGood_append a088647h4b_c136 (a088647h4b_rowsGood_append a088647h4b_c137 (a088647h4b_rowsGood_append a088647h4b_c138 (a088647h4b_rowsGood_append a088647h4b_c139 (a088647h4b_rowsGood_append a088647h4b_c140 (a088647h4b_rowsGood_append a088647h4b_c141 (a088647h4b_rowsGood_append a088647h4b_c142 (a088647h4b_rowsGood_append a088647h4b_c143 (a088647h4b_rowsGood_append a088647h4b_c144 (a088647h4b_rowsGood_append a088647h4b_c145 (a088647h4b_rowsGood_append a088647h4b_c146 (a088647h4b_rowsGood_append a088647h4b_c147 (a088647h4b_rowsGood_append a088647h4b_c148 (a088647h4b_rowsGood_append a088647h4b_c149 (a088647h4b_rowsGood_append a088647h4b_c150 (a088647h4b_rowsGood_append a088647h4b_c151 (a088647h4b_rowsGood_append a088647h4b_c152 (a088647h4b_rowsGood_append a088647h4b_c153 (a088647h4b_rowsGood_append a088647h4b_c154 (a088647h4b_rowsGood_append a088647h4b_c155 (a088647h4b_rowsGood_append a088647h4b_c156 (a088647h4b_rowsGood_append a088647h4b_c157 (a088647h4b_rowsGood_append a088647h4b_c158 (a088647h4b_rowsGood_append a088647h4b_c159 (a088647h4b_rowsGood_append a088647h4b_c160 (a088647h4b_rowsGood_append a088647h4b_c161 (a088647h4b_rowsGood_append a088647h4b_c162 (a088647h4b_rowsGood_append a088647h4b_c163 (a088647h4b_rowsGood_append a088647h4b_c164 (a088647h4b_rowsGood_append a088647h4b_c165 (a088647h4b_rowsGood_append a088647h4b_c166 (a088647h4b_rowsGood_append a088647h4b_c167 (a088647h4b_rowsGood_append a088647h4b_c168 (a088647h4b_rowsGood_append a088647h4b_c169 (a088647h4b_rowsGood_append a088647h4b_c170 (a088647h4b_rowsGood_append a088647h4b_c171 (a088647h4b_rowsGood_append a088647h4b_c172 (a088647h4b_rowsGood_append a088647h4b_c173 (a088647h4b_rowsGood_append a088647h4b_c174 (a088647h4b_rowsGood_append a088647h4b_c175 (a088647h4b_rowsGood_append a088647h4b_c176 (a088647h4b_rowsGood_append a088647h4b_c177 (a088647h4b_rowsGood_append a088647h4b_c178 (a088647h4b_rowsGood_append a088647h4b_c179 (a088647h4b_rowsGood_append a088647h4b_c180 (a088647h4b_rowsGood_append a088647h4b_c181 (a088647h4b_rowsGood_append a088647h4b_c182 (a088647h4b_rowsGood_append a088647h4b_c183 (a088647h4b_rowsGood_append a088647h4b_c184 (a088647h4b_rowsGood_append a088647h4b_c185 (a088647h4b_rowsGood_append a088647h4b_c186 (a088647h4b_rowsGood_append a088647h4b_c187 (a088647h4b_rowsGood_append a088647h4b_c188 (a088647h4b_rowsGood_append a088647h4b_c189 (a088647h4b_rowsGood_append a088647h4b_c190 (a088647h4b_rowsGood_append a088647h4b_c191 (a088647h4b_rowsGood_append a088647h4b_c192 (a088647h4b_rowsGood_append a088647h4b_c193 (a088647h4b_rowsGood_append a088647h4b_c194 (a088647h4b_rowsGood_append a088647h4b_c195 (a088647h4b_rowsGood_append a088647h4b_c196 (a088647h4b_rowsGood_append a088647h4b_c197 (a088647h4b_rowsGood_append a088647h4b_c198 (a088647h4b_rowsGood_append a088647h4b_c199 (a088647h4b_rowsGood_append a088647h4b_c200 (a088647h4b_rowsGood_append a088647h4b_c201 (a088647h4b_rowsGood_append a088647h4b_c202 (a088647h4b_rowsGood_append a088647h4b_c203 (a088647h4b_rowsGood_append a088647h4b_c204 (a088647h4b_rowsGood_append a088647h4b_c205 (a088647h4b_rowsGood_append a088647h4b_c206 (a088647h4b_rowsGood_append a088647h4b_c207 (a088647h4b_rowsGood_append a088647h4b_c208 (a088647h4b_rowsGood_append a088647h4b_c209 (a088647h4b_rowsGood_append a088647h4b_c210 (a088647h4b_rowsGood_append a088647h4b_c211 (a088647h4b_rowsGood_append a088647h4b_c212 (a088647h4b_rowsGood_append a088647h4b_c213 (a088647h4b_rowsGood_append a088647h4b_c214 (a088647h4b_rowsGood_append a088647h4b_c215 (a088647h4b_rowsGood_append a088647h4b_c216 (a088647h4b_rowsGood_append a088647h4b_c217 (a088647h4b_rowsGood_append a088647h4b_c218 (a088647h4b_rowsGood_append a088647h4b_c219 (a088647h4b_rowsGood_append a088647h4b_c220 (a088647h4b_rowsGood_append a088647h4b_c221 (a088647h4b_rowsGood_append a088647h4b_c222 (a088647h4b_rowsGood_append a088647h4b_c223 (a088647h4b_rowsGood_append a088647h4b_c224 (a088647h4b_rowsGood_append a088647h4b_c225 (a088647h4b_rowsGood_append a088647h4b_c226 (a088647h4b_rowsGood_append a088647h4b_c227 (a088647h4b_rowsGood_append a088647h4b_c228 (a088647h4b_rowsGood_append a088647h4b_c229 (a088647h4b_rowsGood_append a088647h4b_c230 (a088647h4b_rowsGood_append a088647h4b_c231 (a088647h4b_rowsGood_append a088647h4b_c232 (a088647h4b_rowsGood_append a088647h4b_c233 (a088647h4b_rowsGood_append a088647h4b_c234 (a088647h4b_rowsGood_append a088647h4b_c235 (a088647h4b_rowsGood_append a088647h4b_c236 (a088647h4b_rowsGood_append a088647h4b_c237 (a088647h4b_rowsGood_append a088647h4b_c238 (a088647h4b_rowsGood_append a088647h4b_c239 (a088647h4b_rowsGood_append a088647h4b_c240 (a088647h4b_rowsGood_append a088647h4b_c241 (a088647h4b_rowsGood_append a088647h4b_c242 (a088647h4b_rowsGood_append a088647h4b_c243 (a088647h4b_rowsGood_append a088647h4b_c244 (a088647h4b_rowsGood_append a088647h4b_c245 (a088647h4b_rowsGood_append a088647h4b_c246 (a088647h4b_rowsGood_append a088647h4b_c247 (a088647h4b_rowsGood_append a088647h4b_c248 (a088647h4b_rowsGood_append a088647h4b_c249 (a088647h4b_rowsGood_append a088647h4b_c250 (a088647h4b_rowsGood_append a088647h4b_c251 (a088647h4b_rowsGood_append a088647h4b_c252 (a088647h4b_rowsGood_append a088647h4b_c253 (a088647h4b_rowsGood_append a088647h4b_c254 (a088647h4b_rowsGood_append a088647h4b_c255 (a088647h4b_rowsGood_append a088647h4b_c256 (a088647h4b_rowsGood_append a088647h4b_c257 (a088647h4b_rowsGood_append a088647h4b_c258 (a088647h4b_rowsGood_append a088647h4b_c259 (a088647h4b_rowsGood_append a088647h4b_c260 (a088647h4b_rowsGood_append a088647h4b_c261 (a088647h4b_rowsGood_append a088647h4b_c262 (a088647h4b_rowsGood_append a088647h4b_c263 (a088647h4b_rowsGood_append a088647h4b_c264 (a088647h4b_rowsGood_append a088647h4b_c265 (a088647h4b_rowsGood_append a088647h4b_c266 (a088647h4b_rowsGood_append a088647h4b_c267 (a088647h4b_rowsGood_append a088647h4b_c268 (a088647h4b_rowsGood_append a088647h4b_c269 (a088647h4b_rowsGood_append a088647h4b_c270 (a088647h4b_rowsGood_append a088647h4b_c271 (a088647h4b_rowsGood_append a088647h4b_c272 (a088647h4b_rowsGood_append a088647h4b_c273 (a088647h4b_rowsGood_append a088647h4b_c274 (a088647h4b_rowsGood_append a088647h4b_c275 (a088647h4b_rowsGood_append a088647h4b_c276 (a088647h4b_rowsGood_append a088647h4b_c277 (a088647h4b_rowsGood_append a088647h4b_c278 (a088647h4b_rowsGood_append a088647h4b_c279 (a088647h4b_rowsGood_append a088647h4b_c280 (a088647h4b_rowsGood_append a088647h4b_c281 (a088647h4b_rowsGood_append a088647h4b_c282 (a088647h4b_rowsGood_append a088647h4b_c283 (a088647h4b_rowsGood_append a088647h4b_c284 (a088647h4b_rowsGood_append a088647h4b_c285 (a088647h4b_rowsGood_append a088647h4b_c286 a088647h4b_c287)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4b_main (m : ℕ) (hl : 40000000000000 ≤ m) (hh : m ≤ 69999999999999) : a088647h4b_Good (10^14) a088647h4b_P a088647h4b_xs m :=
  a088647h4b_cover_sound (M := 9699690) (ps := [2, 3, 5, 7, 11, 13, 17, 19]) (by norm_num) (by decide +kernel)
    (by simp [a088647h4b_xs]) (by decide +kernel) (by decide +kernel) a088647h4b_rows m hl hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4b_P_small (p : ℕ) (hp : p.Prime) (hd : p ∣ a088647h4b_P) : p ≤ 100000 :=
  a088647h4b_prod_small a088647h4b_gs (by decide +kernel) p hp hd

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a088647_R1_H4_R1.H2 := by
  intro m hlo hhi
  obtain ⟨x, hx, q, hq1, hq2, hmod⟩ := a088647h4b_main m hlo (by omega)
  have hbase : 1 < (10 : ℕ) := by decide
  have hlen : (Nat.digits 10 m).length = 14 := by
    have h1 := (Nat.lt_digits_length_iff hbase m).2 (show 10^13 ≤ m by norm_num; omega)
    have h2 := (Nat.digits_length_le_iff hbase m).2 (show m < 10^14 by norm_num; omega)
    omega
  refine ⟨x, hx, ?_⟩
  rw [OMA.S_oeis_a088647.concatenate, hlen]
  intro hp
  have hdvd : q ∣ x*10^14+m := Nat.dvd_of_mod_eq_zero hmod
  have hge : m ≤ x*10^14+m := Nat.le_add_left _ _
  rcases hp.eq_one_or_self_of_dvd q hdvd with h | h
  · omega
  · rcases hq2 with hq2 | hq2
    · rw [h] at hq2
      have h2 : 2*(x*10^14+m) ≤ (x*10^14+m)*(x*10^14+m) := Nat.mul_le_mul_right _ (by omega)
      omega
    · have := a088647h4b_P_small _ hp (h ▸ hq2)
      omega
