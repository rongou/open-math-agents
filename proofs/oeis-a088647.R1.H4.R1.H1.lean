import OMAReductions.R_oeis_a088647_R1_H4_R1
import Mathlib

/-! Fourteen-digit range 10000000000000 to 39999999999999: a wheel over the primes up to 19, rows split modulo 23,
bitset sieve by the primes 29 to 1999, gcd against the primes up to 10^5 for each survivor,
explicit factors for the survivors left after that. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_rep (q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^q * a088647h4a_rep q a n + a

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_rep_geom (q a n : ℕ) : (2^q-1)*a088647h4a_rep q a n + a = a*2^(q*n) := by
  have hB : 2^q-1+1 = 2^q := Nat.sub_add_cancel (Nat.two_pow_pos q)
  induction n with
  | zero => simp [a088647h4a_rep]
  | succ n ih =>
    rw [a088647h4a_rep, Nat.mul_succ, pow_add, ← mul_assoc, ← ih]
    nlinarith only [congrArg (fun z : ℕ => z*a) hB]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_rep_scale (q a n : ℕ) : a088647h4a_rep q a n = a * a088647h4a_rep q 1 n := by
  induction n with
  | zero => simp [a088647h4a_rep]
  | succ n ih => rw [a088647h4a_rep,a088647h4a_rep,ih]; ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_rep_eq {q : ℕ} (hq : 0 < q) (a n : ℕ) :
    a088647h4a_rep q a n = a * ((2^(q*n)-1)/(2^q-1)) := by
  have h : 0 < 2^q-1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hq
    simpa using Nat.sub_pos_of_lt this
  have H := a088647h4a_rep_geom q 1 n
  simp only [one_mul] at H
  have K : (2^q-1) * a088647h4a_rep q 1 n = 2^(q*n)-1 := by omega
  have hdiv := Nat.eq_div_of_mul_eq_right h.ne' K
  rw [a088647h4a_rep_scale,hdiv]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_rep_bit {q a n i : ℕ} (hq : 0 < q) (ha : a < 2^q) (hi : i < q*n) :
    (a088647h4a_rep q a n).testBit i = a.testBit (i%q) := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [a088647h4a_rep, Nat.testBit_two_pow_mul_add _ ha]
    by_cases hz : i < q
    · simp [hz,Nat.mod_eq_of_lt hz]
    · have hstep : i-q < q*n := by rw [Nat.mul_succ] at hi; omega
      have he : i-q+q=i := by omega
      rw [if_neg hz, ih hstep]
      conv_rhs => rw [← he, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_extend (w q a : ℕ) : ℕ := a * ((2^(q*((w+2*q-2)/q)) - 1) / (2^q-1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_repeat_bit {w q a i t : ℕ} (hq : 0 < q) (ha : a < 2^q)
    (hi : i < w) (ht : t < q) :
    ((a088647h4a_extend w q a) >>> t).testBit i = a.testBit ((t+i)%q) := by
  have hr := Nat.mod_add_div (w+2*q-2) q
  have hb := Nat.mod_lt (w+2*q-2) hq
  have hbound : t+i < q*((w+2*q-2)/q) := by omega
  rw [Nat.testBit_shiftRight,a088647h4a_extend,← a088647h4a_rep_eq hq,a088647h4a_rep_bit hq ha hbound]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_ones_bit (w i : ℕ) : (2^w-1).testBit i = decide (i < w) := by
  have h := Nat.testBit_two_pow_sub_succ (x := 0) (n := w) (by positivity) i
  simpa using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_bitMask {α : Type} (g : α → ℕ) : List α → ℕ
  | [] => 0
  | a::as => 2^(g a) ||| a088647h4a_bitMask g as

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_bitMask_bit {α : Type} (g : α → ℕ) (as : List α) (i : ℕ) :
    (a088647h4a_bitMask g as).testBit i = true ↔ ∃ a ∈ as, g a = i := by
  induction as with
  | nil => simp [a088647h4a_bitMask]
  | cons a as ih =>
    simp only [a088647h4a_bitMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih]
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
def a088647h4a_ix (b q inv x : ℕ) : ℕ := (q - (x*b*inv)%q)%q
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_block (b q inv : ℕ) (xs : List ℕ) : ℕ := (2^q-1) ^^^ a088647h4a_bitMask (a088647h4a_ix b q inv) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_block_lt {q : ℕ} (hq : 0 < q) (b inv : ℕ) (xs : List ℕ) :
    a088647h4a_block b q inv xs < 2^q := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have hn : (a088647h4a_bitMask (a088647h4a_ix b q inv) xs).testBit i ≠ true := by
    intro h
    obtain ⟨x,hx,he⟩ := (a088647h4a_bitMask_bit _ _ _).mp h
    have hm := Nat.mod_lt (q-(x*b*inv)%q) hq
    unfold a088647h4a_ix at he
    omega
  have hf : (a088647h4a_bitMask (a088647h4a_ix b q inv) xs).testBit i = false := Bool.eq_false_iff.mpr hn
  simp [a088647h4a_block,a088647h4a_ones_bit,hf,show ¬ i<q by omega]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_residue_eq {b M first t q inv x : ℕ} (hq : 0 < q)
    (hinv : M*inv%q=1) (hx : a088647h4a_ix b q inv x = (first*inv%q+t)%q) :
    (x*b+(first+M*t))%q=0 := by
  have hr : ((x*b+(first+M*t))*inv)%q = ((x*b*inv)%q + (first*inv%q+t)%q)%q := by
    rw [show (x*b+(first+M*t))*inv = x*b*inv+(first*inv+(M*inv)*t) by ring]
    rw [Nat.add_mod (x*b*inv),Nat.add_mod (first*inv),Nat.mul_mod (M*inv), hinv, one_mul]
    simp only [Nat.mod_mod, Nat.add_mod_mod]
  have he : ((x*b*inv)%q + (first*inv%q+t)%q)%q=0 := by
    rw [← hx,a088647h4a_ix,Nat.add_mod_mod]
    rw [Nat.add_sub_of_le (Nat.mod_lt _ hq).le,Nat.mod_self]
  have z : (((x*b+(first+M*t))*inv)*M)%q=0 := by rw [Nat.mul_mod,hr,he,zero_mul,Nat.zero_mod]
  rw [show (x*b+(first+M*t))*inv*M=(x*b+(first+M*t))*(M*inv) by ring,Nat.mul_mod,hinv,mul_one,Nat.mod_mod] at z
  exact z

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_extendWheel (b M q : ℕ) (xs acc : List ℕ) : List ℕ :=
  acc.flatMap fun a => ((List.range q).map fun i => a+M*i).filter fun z =>
    xs.all fun x => (x*b+z)%q != 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_liftMod (m M q : ℕ) : m%(M*q) = m%M + M*(m/M%q) := by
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
theorem a088647h4a_mod_prod (v M q : ℕ) : v%(M*q)%q=v%q :=
  Nat.mod_mod_of_dvd _ (dvd_mul_left q M)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_wheel : List ℕ → ℕ → List ℕ → ℕ → List ℕ → ℕ × List ℕ
  | [], _, _, M, acc => (M,acc)
  | q::qs,b,xs,M,acc => a088647h4a_wheel qs b xs (M*q) (a088647h4a_extendWheel b M q xs acc)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_wheel_mem (ps : List ℕ) (b m M : ℕ) (xs acc : List ℕ)
    (hp : ∀ q ∈ ps, 0 < q)
    (hm : ∀ q ∈ ps, ∀ x ∈ xs, (x*b+m)%q ≠ 0)
    (hacc : m%M ∈ acc) : m%(a088647h4a_wheel ps b xs M acc).1 ∈ (a088647h4a_wheel ps b xs M acc).2 := by
  induction ps generalizing M acc with
  | nil => exact hacc
  | cons q qs ih =>
    have hq : 0 < q := hp q List.mem_cons_self
    apply ih (M*q) (a088647h4a_extendWheel b M q xs acc)
    · exact fun a ha => hp a (List.mem_cons_of_mem _ ha)
    · exact fun a ha => hm a (List.mem_cons_of_mem _ ha)
    · refine List.mem_flatMap.mpr ⟨m%M,hacc,List.mem_filter.mpr ⟨?_,?_⟩⟩
      · refine List.mem_map.mpr ⟨m/M%q,List.mem_range.mpr (Nat.mod_lt _ hq),?_⟩
        exact (a088647h4a_liftMod m M q).symm
      · apply List.all_eq_true.mpr
        intro x hx
        rw [bne_iff_ne]
        intro hz
        apply hm q List.mem_cons_self x hx
        rw [Nat.add_mod, ← a088647h4a_mod_prod m M q, ← Nat.add_mod]
        exact hz

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_firstOf (lo M a : ℕ) := lo+(a+M-lo%M)%M

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_firstOf_congr {lo M m : ℕ} (hM : 0 < M) (hlo : lo ≤ m) :
    a088647h4a_firstOf lo M (m%M) = lo+(m-lo)%M := by
  unfold a088647h4a_firstOf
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
def a088647h4a_Good (b P : ℕ) (xs : List ℕ) (m : ℕ) : Prop :=
  ∃ x ∈ xs, ∃ q, 1 < q ∧ (q*q ≤ x*b+m ∨ q ∣ P) ∧ (x*b+m)%q = 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_sieve_sound {b P M first t w q inv : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, 0 < x) (hq : 1 < q) (hqq : q*q ≤ b)
    (hinv : M*inv%q=1) (ht : t < w)
    (hb : ((a088647h4a_extend w q (a088647h4a_block b q inv xs)) >>> (first*inv%q)).testBit t = false) :
    a088647h4a_Good b P xs (first+M*t) := by
  rw [a088647h4a_repeat_bit hq.pos (a088647h4a_block_lt hq.pos b inv xs) ht (Nat.mod_lt _ hq.pos)] at hb
  have hi := Nat.mod_lt (first*inv%q+t) hq.pos
  rw [a088647h4a_block,Nat.testBit_xor,a088647h4a_ones_bit,decide_eq_true hi] at hb
  have hbit : (a088647h4a_bitMask (a088647h4a_ix b q inv) xs).testBit ((first*inv%q+t)%q) = true := by
    cases h : (a088647h4a_bitMask (a088647h4a_ix b q inv) xs).testBit ((first*inv%q+t)%q) <;> simp_all
  obtain ⟨x,hx,he⟩ := (a088647h4a_bitMask_bit _ _ _).mp hbit
  have hle : b ≤ x*b := by simpa using Nat.mul_le_mul_right b (hxs x hx)
  exact ⟨x,hx,q,hq,Or.inl (by omega),a088647h4a_residue_eq hq.pos hinv he⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_ruleOK (b M : ℕ) (r : ℕ × ℕ) : Bool :=
  decide (1 < r.1 ∧ r.1*r.1 ≤ b ∧ M*r.2%r.1=1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_masks (b w : ℕ) (xs : List ℕ) (rs : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  rs.map fun r => (r.1,r.2,a088647h4a_extend w r.1 (a088647h4a_block b r.1 r.2 xs))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_maskStep (first v : ℕ) (rule : ℕ × ℕ × ℕ) : ℕ :=
  v &&& (rule.2.2 >>> (first*rule.2.1%rule.1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_fold_sound {b P M first t w : ℕ} {xs : List ℕ}
    (hxs : ∀ x ∈ xs, 0 < x) (ht : t < w)
    {rs : List (ℕ × ℕ)} (hr : rs.all (a088647h4a_ruleOK b M) = true)
    {v : ℕ} (hstart : v.testBit t = true)
    (hz : ((a088647h4a_masks b w xs rs).foldl (a088647h4a_maskStep first) v).testBit t = false) :
    a088647h4a_Good b P xs (first+M*t) := by
  induction rs generalizing v with
  | nil => simp [a088647h4a_masks,hstart] at hz
  | cons r rs ih =>
    obtain ⟨q,inv⟩ := r
    simp only [List.all_cons,Bool.and_eq_true,a088647h4a_ruleOK,decide_eq_true_eq] at hr
    obtain ⟨⟨hq,hqq,hinv⟩,hrest⟩ := hr
    cases hbit : ((a088647h4a_extend w q (a088647h4a_block b q inv xs)) >>> (first*inv%q)).testBit t with
    | false => exact a088647h4a_sieve_sound hxs hq hqq hinv ht hbit
    | true =>
      apply ih hrest (v := v &&& (a088647h4a_extend w q (a088647h4a_block b q inv xs) >>> (first*inv%q)))
      · simpa only [Nat.testBit_and,hstart,hbit,Bool.true_and]
      · simpa only [a088647h4a_masks,List.map_cons,List.foldl_cons,a088647h4a_maskStep] using hz

/-! Fast versions for kernel evaluation, written with raw primitives and recursors. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4a_fbm (b q inv : ℕ) (xs : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun x _ ih => Nat.lor (Nat.pow 2 (Nat.mod (Nat.sub q (Nat.mod (Nat.mul (Nat.mul x b) inv) q)) q)) ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_fbm_eq (b q inv : ℕ) (xs : List ℕ) :
    a088647h4a_fbm b q inv xs = a088647h4a_bitMask (a088647h4a_ix b q inv) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show Nat.lor _ (a088647h4a_fbm b q inv xs) = _
    rw [ih]; rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4a_fmasks (b w : ℕ) (xs : List ℕ) (rs : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ × ℕ)) []
    (fun r _ ih => (r.1, r.2, Nat.mul (Nat.xor (Nat.sub (Nat.pow 2 r.1) 1) (a088647h4a_fbm b r.1 r.2 xs))
      (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul r.1 (Nat.div (Nat.sub (Nat.add w (Nat.mul 2 r.1)) 2) r.1))) 1)
        (Nat.sub (Nat.pow 2 r.1) 1))) :: ih) rs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_fmasks_eq (b w : ℕ) (xs : List ℕ) (rs : List (ℕ × ℕ)) :
    a088647h4a_fmasks b w xs rs = a088647h4a_masks b w xs rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    show _ :: a088647h4a_fmasks b w xs rs = _
    rw [ih]
    simp only [a088647h4a_masks, List.map_cons, List.cons.injEq, and_true]
    rw [a088647h4a_extend, a088647h4a_block, ← a088647h4a_fbm_eq]
    rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4a_fsv (f : ℕ) (ms : List (ℕ × ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun v => v)
    (fun r _ ih v => ih (Nat.land v (Nat.shiftRight r.2.2 (Nat.mod (Nat.mul f r.2.1) r.1)))) ms

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_fsv_eq (f : ℕ) (ms : List (ℕ × ℕ × ℕ)) (v : ℕ) :
    a088647h4a_fsv f ms v = ms.foldl (a088647h4a_maskStep f) v := by
  induction ms generalizing v with
  | nil => rfl
  | cons r rs ih => exact ih _

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4a_gcdOK (b P : ℕ) (xs : List ℕ) (m : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Nat.blt 1 (Nat.gcd (Nat.add (Nat.mul x b) m) P) || ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_gcdOK_sound {b P : ℕ} {xs : List ℕ} {m : ℕ} (h : a088647h4a_gcdOK b P xs m = true) :
    a088647h4a_Good b P xs m := by
  induction xs with
  | nil => change false = true at h; cases h
  | cons x xs ih =>
    change (Nat.blt 1 (Nat.gcd (x*b+m) P) || a088647h4a_gcdOK b P xs m) = true at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · have h1 : 1 < Nat.gcd (x*b+m) P := Nat.le_of_ble_eq_true h
      exact ⟨x, List.mem_cons_self, _, h1, Or.inr (Nat.gcd_dvd_right _ _),
        Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)⟩
    · obtain ⟨y, hy, q, h1, h2, h3⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, q, h1, h2, h3⟩

/-- Every position of every listed row is good. -/
def a088647h4a_RowsGood (b P M hi : ℕ) (xs : List ℕ) (fs : List ℕ) : Prop :=
  ∀ f ∈ fs, ∀ t, t < (hi-f)/M+1 → a088647h4a_Good b P xs (f+M*t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_rowsGood_append {b P M hi : ℕ} {xs fs gs : List ℕ}
    (h1 : a088647h4a_RowsGood b P M hi xs fs) (h2 : a088647h4a_RowsGood b P M hi xs gs) :
    a088647h4a_RowsGood b P M hi xs (fs ++ gs) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h1 f hf
  · exact h2 f hf

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_wheelOK (b : ℕ) (ps : List ℕ) : Bool := ps.all fun q => decide (1 < q ∧ q*q ≤ b)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
def a088647h4a_cover (b M lo hi : ℕ) (xs ps : List ℕ) : List ℕ :=
  ((a088647h4a_wheel ps b xs 1 [0]).2.map (a088647h4a_firstOf lo M)).filter (fun f => decide (f ≤ hi))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_cover_sound {b P M lo hi : ℕ} {xs ps fs : List ℕ}
    (hM : 0 < M) (he : (a088647h4a_wheel ps b xs 1 [0]).1 = M)
    (hxs : ∀ x ∈ xs, 0 < x) (hps : a088647h4a_wheelOK b ps = true)
    (hc : a088647h4a_cover b M lo hi xs ps = fs)
    (hs : a088647h4a_RowsGood b P M hi xs fs) (m : ℕ) (hl : lo ≤ m) (hh : m ≤ hi) :
    a088647h4a_Good b P xs m := by
  by_contra hn
  have hp (q : ℕ) (hq : q ∈ ps) : 1 < q ∧ q*q ≤ b := by
    exact of_decide_eq_true (List.all_eq_true.mp hps q hq)
  have hmod (q : ℕ) (hq : q ∈ ps) (x : ℕ) (hx : x ∈ xs) : (x*b+m)%q ≠ 0 := by
    intro hz
    have hle : b ≤ x*b := by simpa using Nat.mul_le_mul_right b (hxs x hx)
    exact hn ⟨x, hx, q, (hp q hq).1, Or.inl (by have := (hp q hq).2; omega), hz⟩
  have hw := a088647h4a_wheel_mem ps b m 1 xs [0] (fun q hq => (hp q hq).1.pos) hmod (by simp [Nat.mod_one])
  rw [he] at hw
  have hfirst := a088647h4a_firstOf_congr hM hl
  have hmd := Nat.mod_add_div (m-lo) M
  have hle : a088647h4a_firstOf lo M (m%M) ≤ m := by rw [hfirst]; omega
  have hmem : a088647h4a_firstOf lo M (m%M) ∈ fs := by
    rw [← hc, a088647h4a_cover]
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨m%M,hw,rfl⟩,decide_eq_true (hle.trans hh)⟩
  have hrepr : m = a088647h4a_firstOf lo M (m%M) + M*((m-lo)/M) := by
    rw [hfirst]; omega
  apply hn
  rw [hrepr]
  apply hs _ hmem
  have h1 : M*((m-lo)/M) ≤ hi - a088647h4a_firstOf lo M (m%M) := by omega
  have h2 : (m-lo)/M ≤ (hi - a088647h4a_firstOf lo M (m%M))/M :=
    (Nat.le_div_iff_mul_le hM).mpr (by rw [Nat.mul_comm]; exact h1)
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4a_prod (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1 (fun a _ ih => Nat.mul a ih) l

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_prod_small (l : List ℕ) (hl : ∀ a ∈ l, 0 < a ∧ a ≤ 100000) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ a088647h4a_prod l) : p ≤ 100000 := by
  induction l with
  | nil => exact absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one
  | cons a l ih =>
    change p ∣ a * a088647h4a_prod l at hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · have ha := hl a List.mem_cons_self
      exact le_trans (Nat.le_of_dvd ha.1 h) ha.2
    · exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) h



/-! Bit-tree walk over a survivor bitset: every set bit gets the predicate `good`. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4a_lv (n : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => (Nat.pow 2 k, Nat.sub (Nat.pow 2 (Nat.pow 2 k)) 1) :: ih) n

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4a_chk (good : ℕ → Bool) (L : List (ℕ × ℕ)) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun t0 z => Nat.beq z 0 || (Nat.beq z 1 && good t0))
    (fun hm _ ih t0 z => Nat.beq z 0 ||
      (ih t0 (Nat.land z hm.2) && ih (Nat.add t0 hm.1) (Nat.shiftRight z hm.1))) L

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_chk_sound (good : ℕ → Bool) (n : ℕ) : ∀ (t0 z t : ℕ),
    a088647h4a_chk good (a088647h4a_lv n) t0 z = true → z.testBit t = true → good (t0 + t) = true := by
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
    change (Nat.beq z 0 || (a088647h4a_chk good (a088647h4a_lv n) t0 (Nat.land z (Nat.sub (Nat.pow 2 (Nat.pow 2 n)) 1)) &&
      a088647h4a_chk good (a088647h4a_lv n) (Nat.add t0 (Nat.pow 2 n)) (Nat.shiftRight z (Nat.pow 2 n)))) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · have h0 : z = 0 := Nat.eq_of_beq_eq_true h
      subst h0; simp at hz
    · by_cases ht : t < 2^n
      · apply ih t0 _ t h1
        change (z &&& (2^(2^n)-1)).testBit t = true
        have hlt : t < 2^(2^n) := lt_trans ht Nat.lt_two_pow_self
        simp [Nat.testBit_and, hz, a088647h4a_ones_bit, hlt, ht]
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
noncomputable def a088647h4a_wit (b q m : ℕ) (xs : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => (Nat.blt 1 q && Nat.ble (Nat.mul q q) (Nat.add (Nat.mul x b) m) &&
      Nat.beq (Nat.mod (Nat.add (Nat.mul x b) m) q) 0) || ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_wit_sound {b P q m : ℕ} {xs : List ℕ} (h : a088647h4a_wit b q m xs = true) :
    a088647h4a_Good b P xs m := by
  induction xs with
  | nil => change false = true at h; cases h
  | cons x xs ih =>
    change ((Nat.blt 1 q && Nat.ble (q*q) (x*b+m) && Nat.beq ((x*b+m)%q) 0) ||
      a088647h4a_wit b q m xs) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨x, List.mem_cons_self, q, Nat.le_of_ble_eq_true h1, Or.inl (Nat.le_of_ble_eq_true h2),
        Nat.eq_of_beq_eq_true h3⟩
    · obtain ⟨y, hy, r, h1, h2, h3⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, r, h1, h2, h3⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4a_hardOK (b m : ℕ) (xs : List ℕ) (H : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun e _ ih => (Nat.beq m e.1 && a088647h4a_wit b e.2 m xs) || ih) H

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_hardOK_sound {b P m : ℕ} {xs : List ℕ} {H : List (ℕ × ℕ)}
    (h : a088647h4a_hardOK b m xs H = true) : a088647h4a_Good b P xs m := by
  induction H with
  | nil => change false = true at h; cases h
  | cons e H ih =>
    change ((Nat.beq m e.1 && a088647h4a_wit b e.2 m xs) || a088647h4a_hardOK b m xs H) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨_, h2⟩ | h
    · exact a088647h4a_wit_sound h2
    · exact ih h

/-! Residues where some concatenation is divisible by 23. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4a_hit (b z : ℕ) (xs : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Nat.beq (Nat.mod (Nat.add (Nat.mul x b) z) 23) 0 || ih) xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_hit_sound {b P z M19 k : ℕ} {xs : List ℕ} (hxs : ∀ x ∈ xs, 0 < x) (hb : 529 ≤ b)
    (h : a088647h4a_hit b z xs = true) : a088647h4a_Good b P xs (z + (M19*23)*k) := by
  induction xs with
  | nil => change false = true at h; cases h
  | cons x xs ih =>
    change (Nat.beq ((x*b+z)%23) 0 || a088647h4a_hit b z xs) = true at h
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
noncomputable def a088647h4a_subOK (b P M hi w : ℕ) (xs : List ℕ) (ms : List (ℕ × ℕ × ℕ))
    (H : List (ℕ × ℕ)) (g : ℕ) : Bool :=
  Nat.ble (Nat.add (Nat.div (Nat.sub hi g) M) 1) w &&
    a088647h4a_chk (fun s => a088647h4a_gcdOK b P xs (Nat.add g (Nat.mul M s)) ||
        a088647h4a_hardOK b (Nat.add g (Nat.mul M s)) xs H)
      (a088647h4a_lv 18) 0 (a088647h4a_fsv g ms (Nat.sub (Nat.pow 2 (Nat.add (Nat.div (Nat.sub hi g) M) 1)) 1))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_subOK_sound {b P M hi w : ℕ} {xs : List ℕ} {rs : List (ℕ × ℕ)} {H : List (ℕ × ℕ)} {g : ℕ}
    (hxs : ∀ x ∈ xs, 0 < x) (hr : rs.all (a088647h4a_ruleOK b M) = true)
    (h : a088647h4a_subOK b P M hi w xs (a088647h4a_fmasks b w xs rs) H g = true) :
    ∀ s, s < (hi-g)/M+1 → a088647h4a_Good b P xs (g+M*s) := by
  change (Nat.ble ((hi-g)/M+1) w && a088647h4a_chk _ (a088647h4a_lv 18) 0
    (a088647h4a_fsv g (a088647h4a_fmasks b w xs rs) (2^((hi-g)/M+1)-1))) = true at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hw, hc⟩ := h
  have hw' : (hi-g)/M+1 ≤ w := Nat.le_of_ble_eq_true hw
  rw [a088647h4a_fmasks_eq, a088647h4a_fsv_eq] at hc
  intro s hs
  cases hbit : ((a088647h4a_masks b w xs rs).foldl (a088647h4a_maskStep g) (2^((hi-g)/M+1)-1)).testBit s with
  | false =>
    exact a088647h4a_fold_sound hxs (by omega) hr (by simp [a088647h4a_ones_bit, hs]) hbit
  | true =>
    have hg := a088647h4a_chk_sound _ 18 0 _ s hc hbit
    rw [Nat.zero_add, Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · exact a088647h4a_gcdOK_sound hg
    · exact a088647h4a_hardOK_sound hg

/-! One row of the wheel modulo M19, split into 23 sub-rows modulo M = 23 * M19. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4a_allRec (p : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun j _ ih => p j && ih) l

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_allRec_mem {p : ℕ → Bool} {l : List ℕ} (h : a088647h4a_allRec p l = true) :
    ∀ j ∈ l, p j = true := by
  induction l with
  | nil => intro j hj; cases hj
  | cons a l ih =>
    change (p a && a088647h4a_allRec p l) = true at h
    rw [Bool.and_eq_true] at h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h.1
    · exact ih h.2 j hj

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
noncomputable def a088647h4a_rowOK (b P M19 M hi w : ℕ) (xs : List ℕ) (ms : List (ℕ × ℕ × ℕ))
    (row : ℕ × List (ℕ × ℕ)) : Bool :=
  a088647h4a_allRec (fun j => a088647h4a_hit b (Nat.add row.1 (Nat.mul M19 j)) xs ||
    a088647h4a_subOK b P M hi w xs ms row.2 (Nat.add row.1 (Nat.mul M19 j))) (List.range 23)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem a088647h4a_rowOK_sound {b P M19 M hi w : ℕ} {xs : List ℕ} {rs : List (ℕ × ℕ)}
    (hxs : ∀ x ∈ xs, 0 < x) (hb : 529 ≤ b) (hM : M = M19*23) (hM19 : 0 < M19)
    (hr : rs.all (a088647h4a_ruleOK b M) = true) (row : ℕ × List (ℕ × ℕ))
    (h : a088647h4a_rowOK b P M19 M hi w xs (a088647h4a_fmasks b w xs rs) row = true) :
    ∀ t, t < (hi-row.1)/M19+1 → a088647h4a_Good b P xs (row.1+M19*t) := by
  intro t ht
  have hj := a088647h4a_allRec_mem h (t%23) (List.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  rw [Bool.or_eq_true] at hj
  have hsplit : row.1+M19*t = (row.1+M19*(t%23)) + M*(t/23) := by
    have := Nat.mod_add_div t 23
    rw [hM]
    calc row.1+M19*t = row.1+M19*(t%23+23*(t/23)) := by rw [this]
      _ = _ := by ring
  rw [hsplit]
  rcases hj with hj | hj
  · rw [hM]; exact a088647h4a_hit_sound hxs hb hj
  · apply a088647h4a_subOK_sound hxs hr hj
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
theorem a088647h4a_rows_sound {b P M19 M hi w : ℕ} {xs : List ℕ} {rs : List (ℕ × ℕ)}
    (hxs : ∀ x ∈ xs, 0 < x) (hb : 529 ≤ b) (hM : M = M19*23) (hM19 : 0 < M19)
    (hr : rs.all (a088647h4a_ruleOK b M) = true) (rows : List (ℕ × List (ℕ × ℕ)))
    (h : rows.all (a088647h4a_rowOK b P M19 M hi w xs (a088647h4a_fmasks b w xs rs)) = true) :
    a088647h4a_RowsGood b P M19 hi xs (rows.map Prod.fst) := by
  intro f hf t ht
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hf
  exact a088647h4a_rowOK_sound hxs hb hM hM19 hr row (List.all_eq_true.mp h row hrow) t ht

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_xs : List ℕ := [1, 3, 7, 73, 433, 607, 13381, 37279, 4800307, 1281054613, 63338216281, 510720654589]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_rs : List (ℕ × ℕ) := [(29,12),(31,26),(37,1),(41,2),(43,18),(47,26),(53,30),(59,12),(61,55),(67,64),(71,61),(73,66),(79,29),(83,31),(89,76),(97,95),(101,64),(103,67),(107,75),(109,45),(113,70),(127,35),(131,1),(137,64),(139,105),(149,12),(151,40),(157,121),(163,128),(167,49),(173,68),(179,17),(181,41),(191,189),(193,33),(197,60),(199,63),(211,50),(223,129),(227,189),(229,58),(233,101),(239,34),(241,9),(251,172),(257,81),(263,168),(269,145),(271,129),(277,161),(281,235),(283,177),(293,222),(307,244),(311,189),(313,216),(317,316),(331,302),(337,320),(347,181),(349,142),(353,338),(359,28),(367,269),(373,110),(379,159),(383,214),(389,23),(397,339),(401,143),(409,256),(419,198),(421,77),(431,310),(433,397),(439,425),(443,300),(449,237),(457,141),(461,129),(463,328),(467,40),(479,437),(487,227),(491,37),(499,489),(503,238),(509,467),(521,7),(523,282),(541,262),(547,508),(557,184),(563,368),(569,288),(571,542),(577,311),(587,293),(593,75),(599,476),(601,122),(607,342),(613,607),(617,435),(619,255),(631,275),(641,159),(643,258),(647,499),(653,145),(659,437),(661,395),(673,424),(677,426),(683,333),(691,202),(701,297),(709,218),(719,520),(727,127),(733,686),(739,581),(743,592),(751,611),(757,260),(761,548),(769,469),(773,34),(787,126),(797,670),(809,593),(811,629),(821,32),(823,63),(827,574),(829,306),(839,388),(853,588),(857,715),(859,200),(863,813),(877,810),(881,128),(883,391),(887,425),(907,77),(911,660),(919,893),(929,202),(937,733),(941,126),(947,295),(953,165),(967,236),(971,938),(977,491),(983,186),(991,907),(997,917),(1009,177),(1013,650),(1019,962),(1021,689),(1031,571),(1033,129),(1039,480),(1049,633),(1051,997),(1061,631),(1063,354),(1069,948),(1087,550),(1091,704),(1093,415),(1097,784),(1103,527),(1109,302),(1117,422),(1123,193),(1129,229),(1151,913),(1153,1066),(1163,53),(1171,6),(1181,473),(1187,271),(1193,289),(1201,796),(1213,213),(1217,277),(1223,520),(1229,634),(1231,382),(1237,201),(1249,722),(1259,182),(1277,391),(1279,833),(1283,633),(1289,775),(1291,259),(1297,1086),(1301,813),(1303,199),(1307,700),(1319,269),(1321,823),(1327,528),(1361,297),(1367,369),(1373,986),(1381,572),(1399,153),(1409,934),(1423,1105),(1427,246),(1429,1308),(1433,841),(1439,1176),(1447,1352),(1451,850),(1453,711),(1459,134),(1471,1120),(1481,933),(1483,353),(1487,1199),(1489,1269),(1493,575),(1499,1226),(1511,1018),(1523,880),(1531,1349),(1543,797),(1549,734),(1553,1540),(1559,1507),(1567,993),(1571,1237),(1579,367),(1583,1008),(1597,1526),(1601,1285),(1607,1177),(1609,792),(1613,997),(1619,510),(1621,212),(1627,823),(1637,1622),(1657,376),(1663,1444),(1667,137),(1669,756),(1693,1445),(1697,555),(1699,1602),(1709,171),(1721,196),(1723,673),(1733,1010),(1741,738),(1747,697),(1753,732),(1759,702),(1777,666),(1783,1415),(1787,1696),(1789,1578),(1801,1080),(1811,1172),(1823,1232),(1831,970),(1847,709),(1861,1290),(1867,1451),(1871,1115),(1873,199),(1877,297),(1879,1219),(1889,653),(1901,560),(1907,930),(1913,1233),(1931,1039),(1933,1116),(1949,653),(1951,25),(1973,1700),(1979,1791),(1987,282),(1993,32),(1997,1165),(1999,72)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_gs : List ℕ := [2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011,20021,20023,20029,20047,20051,20063,20071,20089,20101,20107,20113,20117,20123,20129,20143,20147,20149,20161,20173,20177,20183,20201,20219,20231,20233,20249,20261,20269,20287,20297,20323,20327,20333,20341,20347,20353,20357,20359,20369,20389,20393,20399,20407,20411,20431,20441,20443,20477,20479,20483,20507,20509,20521,20533,20543,20549,20551,20563,20593,20599,20611,20627,20639,20641,20663,20681,20693,20707,20717,20719,20731,20743,20747,20749,20753,20759,20771,20773,20789,20807,20809,20849,20857,20873,20879,20887,20897,20899,20903,20921,20929,20939,20947,20959,20963,20981,20983,21001,21011,21013,21017,21019,21023,21031,21059,21061,21067,21089,21101,21107,21121,21139,21143,21149,21157,21163,21169,21179,21187,21191,21193,21211,21221,21227,21247,21269,21277,21283,21313,21317,21319,21323,21341,21347,21377,21379,21383,21391,21397,21401,21407,21419,21433,21467,21481,21487,21491,21493,21499,21503,21517,21521,21523,21529,21557,21559,21563,21569,21577,21587,21589,21599,21601,21611,21613,21617,21647,21649,21661,21673,21683,21701,21713,21727,21737,21739,21751,21757,21767,21773,21787,21799,21803,21817,21821,21839,21841,21851,21859,21863,21871,21881,21893,21911,21929,21937,21943,21961,21977,21991,21997,22003,22013,22027,22031,22037,22039,22051,22063,22067,22073,22079,22091,22093,22109,22111,22123,22129,22133,22147,22153,22157,22159,22171,22189,22193,22229,22247,22259,22271,22273,22277,22279,22283,22291,22303,22307,22343,22349,22367,22369,22381,22391,22397,22409,22433,22441,22447,22453,22469,22481,22483,22501,22511,22531,22541,22543,22549,22567,22571,22573,22613,22619,22621,22637,22639,22643,22651,22669,22679,22691,22697,22699,22709,22717,22721,22727,22739,22741,22751,22769,22777,22783,22787,22807,22811,22817,22853,22859,22861,22871,22877,22901,22907,22921,22937,22943,22961,22963,22973,22993,23003,23011,23017,23021,23027,23029,23039,23041,23053,23057,23059,23063,23071,23081,23087,23099,23117,23131,23143,23159,23167,23173,23189,23197,23201,23203,23209,23227,23251,23269,23279,23291,23293,23297,23311,23321,23327,23333,23339,23357,23369,23371,23399,23417,23431,23447,23459,23473,23497,23509,23531,23537,23539,23549,23557,23561,23563,23567,23581,23593,23599,23603,23609,23623,23627,23629,23633,23663,23669,23671,23677,23687,23689,23719,23741,23743,23747,23753,23761,23767,23773,23789,23801,23813,23819,23827,23831,23833,23857,23869,23873,23879,23887,23893,23899,23909,23911,23917,23929,23957,23971,23977,23981,23993,24001,24007,24019,24023,24029,24043,24049,24061,24071,24077,24083,24091,24097,24103,24107,24109,24113,24121,24133,24137,24151,24169,24179,24181,24197,24203,24223,24229,24239,24247,24251,24281,24317,24329,24337,24359,24371,24373,24379,24391,24407,24413,24419,24421,24439,24443,24469,24473,24481,24499,24509,24517,24527,24533,24547,24551,24571,24593,24611,24623,24631,24659,24671,24677,24683,24691,24697,24709,24733,24749,24763,24767,24781,24793,24799,24809,24821,24841,24847,24851,24859,24877,24889,24907,24917,24919,24923,24943,24953,24967,24971,24977,24979,24989,25013,25031,25033,25037,25057,25073,25087,25097,25111,25117,25121,25127,25147,25153,25163,25169,25171,25183,25189,25219,25229,25237,25243,25247,25253,25261,25301,25303,25307,25309,25321,25339,25343,25349,25357,25367,25373,25391,25409,25411,25423,25439,25447,25453,25457,25463,25469,25471,25523,25537,25541,25561,25577,25579,25583,25589,25601,25603,25609,25621,25633,25639,25643,25657,25667,25673,25679,25693,25703,25717,25733,25741,25747,25759,25763,25771,25793,25799,25801,25819,25841,25847,25849,25867,25873,25889,25903,25913,25919,25931,25933,25939,25943,25951,25969,25981,25997,25999,26003,26017,26021,26029,26041,26053,26083,26099,26107,26111,26113,26119,26141,26153,26161,26171,26177,26183,26189,26203,26209,26227,26237,26249,26251,26261,26263,26267,26293,26297,26309,26317,26321,26339,26347,26357,26371,26387,26393,26399,26407,26417,26423,26431,26437,26449,26459,26479,26489,26497,26501,26513,26539,26557,26561,26573,26591,26597,26627,26633,26641,26647,26669,26681,26683,26687,26693,26699,26701,26711,26713,26717,26723,26729,26731,26737,26759,26777,26783,26801,26813,26821,26833,26839,26849,26861,26863,26879,26881,26891,26893,26903,26921,26927,26947,26951,26953,26959,26981,26987,26993,27011,27017,27031,27043,27059,27061,27067,27073,27077,27091,27103,27107,27109,27127,27143,27179,27191,27197,27211,27239,27241,27253,27259,27271,27277,27281,27283,27299,27329,27337,27361,27367,27397,27407,27409,27427,27431,27437,27449,27457,27479,27481,27487,27509,27527,27529,27539,27541,27551,27581,27583,27611,27617,27631,27647,27653,27673,27689,27691,27697,27701,27733,27737,27739,27743,27749,27751,27763,27767,27773,27779,27791,27793,27799,27803,27809,27817,27823,27827,27847,27851,27883,27893,27901,27917,27919,27941,27943,27947,27953,27961,27967,27983,27997,28001,28019,28027,28031,28051,28057,28069,28081,28087,28097,28099,28109,28111,28123,28151,28163,28181,28183,28201,28211,28219,28229,28277,28279,28283,28289,28297,28307,28309,28319,28349,28351,28387,28393,28403,28409,28411,28429,28433,28439,28447,28463,28477,28493,28499,28513,28517,28537,28541,28547,28549,28559,28571,28573,28579,28591,28597,28603,28607,28619,28621,28627,28631,28643,28649,28657,28661,28663,28669,28687,28697,28703,28711,28723,28729,28751,28753,28759,28771,28789,28793,28807,28813,28817,28837,28843,28859,28867,28871,28879,28901,28909,28921,28927,28933,28949,28961,28979,29009,29017,29021,29023,29027,29033,29059,29063,29077,29101,29123,29129,29131,29137,29147,29153,29167,29173,29179,29191,29201,29207,29209,29221,29231,29243,29251,29269,29287,29297,29303,29311,29327,29333,29339,29347,29363,29383,29387,29389,29399,29401,29411,29423,29429,29437,29443,29453,29473,29483,29501,29527,29531,29537,29567,29569,29573,29581,29587,29599,29611,29629,29633,29641,29663,29669,29671,29683,29717,29723,29741,29753,29759,29761,29789,29803,29819,29833,29837,29851,29863,29867,29873,29879,29881,29917,29921,29927,29947,29959,29983,29989,30011,30013,30029,30047,30059,30071,30089,30091,30097,30103,30109,30113,30119,30133,30137,30139,30161,30169,30181,30187,30197,30203,30211,30223,30241,30253,30259,30269,30271,30293,30307,30313,30319,30323,30341,30347,30367,30389,30391,30403,30427,30431,30449,30467,30469,30491,30493,30497,30509,30517,30529,30539,30553,30557,30559,30577,30593,30631,30637,30643,30649,30661,30671,30677,30689,30697,30703,30707,30713,30727,30757,30763,30773,30781,30803,30809,30817,30829,30839,30841,30851,30853,30859,30869,30871,30881,30893,30911,30931,30937,30941,30949,30971,30977,30983,31013,31019,31033,31039,31051,31063,31069,31079,31081,31091,31121,31123,31139,31147,31151,31153,31159,31177,31181,31183,31189,31193,31219,31223,31231,31237,31247,31249,31253,31259,31267,31271,31277,31307,31319,31321,31327,31333,31337,31357,31379,31387,31391,31393,31397,31469,31477,31481,31489,31511,31513,31517,31531,31541,31543,31547,31567,31573,31583,31601,31607,31627,31643,31649,31657,31663,31667,31687,31699,31721,31723,31727,31729,31741,31751,31769,31771,31793,31799,31817,31847,31849,31859,31873,31883,31891,31907,31957,31963,31973,31981,31991,32003,32009,32027,32029,32051,32057,32059,32063,32069,32077,32083,32089,32099,32117,32119,32141,32143,32159,32173,32183,32189,32191,32203,32213,32233,32237,32251,32257,32261,32297,32299,32303,32309,32321,32323,32327,32341,32353,32359,32363,32369,32371,32377,32381,32401,32411,32413,32423,32429,32441,32443,32467,32479,32491,32497,32503,32507,32531,32533,32537,32561,32563,32569,32573,32579,32587,32603,32609,32611,32621,32633,32647,32653,32687,32693,32707,32713,32717,32719,32749,32771,32779,32783,32789,32797,32801,32803,32831,32833,32839,32843,32869,32887,32909,32911,32917,32933,32939,32941,32957,32969,32971,32983,32987,32993,32999,33013,33023,33029,33037,33049,33053,33071,33073,33083,33091,33107,33113,33119,33149,33151,33161,33179,33181,33191,33199,33203,33211,33223,33247,33287,33289,33301,33311,33317,33329,33331,33343,33347,33349,33353,33359,33377,33391,33403,33409,33413,33427,33457,33461,33469,33479,33487,33493,33503,33521,33529,33533,33547,33563,33569,33577,33581,33587,33589,33599,33601,33613,33617,33619,33623,33629,33637,33641,33647,33679,33703,33713,33721,33739,33749,33751,33757,33767,33769,33773,33791,33797,33809,33811,33827,33829,33851,33857,33863,33871,33889,33893,33911,33923,33931,33937,33941,33961,33967,33997,34019,34031,34033,34039,34057,34061,34123,34127,34129,34141,34147,34157,34159,34171,34183,34211,34213,34217,34231,34253,34259,34261,34267,34273,34283,34297,34301,34303,34313,34319,34327,34337,34351,34361,34367,34369,34381,34403,34421,34429,34439,34457,34469,34471,34483,34487,34499,34501,34511,34513,34519,34537,34543,34549,34583,34589,34591,34603,34607,34613,34631,34649,34651,34667,34673,34679,34687,34693,34703,34721,34729,34739,34747,34757,34759,34763,34781,34807,34819,34841,34843,34847,34849,34871,34877,34883,34897,34913,34919,34939,34949,34961,34963,34981,35023,35027,35051,35053,35059,35069,35081,35083,35089,35099,35107,35111,35117,35129,35141,35149,35153,35159,35171,35201,35221,35227,35251,35257,35267,35279,35281,35291,35311,35317,35323,35327,35339,35353,35363,35381,35393,35401,35407,35419,35423,35437,35447,35449,35461,35491,35507,35509,35521,35527,35531,35533,35537,35543,35569,35573,35591,35593,35597,35603,35617,35671,35677,35729,35731,35747,35753,35759,35771,35797,35801,35803,35809,35831,35837,35839,35851,35863,35869,35879,35897,35899,35911,35923,35933,35951,35963,35969,35977,35983,35993,35999,36007,36011,36013,36017,36037,36061,36067,36073,36083,36097,36107,36109,36131,36137,36151,36161,36187,36191,36209,36217,36229,36241,36251,36263,36269,36277,36293,36299,36307,36313,36319,36341,36343,36353,36373,36383,36389,36433,36451,36457,36467,36469,36473,36479,36493,36497,36523,36527,36529,36541,36551,36559,36563,36571,36583,36587,36599,36607,36629,36637,36643,36653,36671,36677,36683,36691,36697,36709,36713,36721,36739,36749,36761,36767,36779,36781,36787,36791,36793,36809,36821,36833,36847,36857,36871,36877,36887,36899,36901,36913,36919,36923,36929,36931,36943,36947,36973,36979,36997,37003,37013,37019,37021,37039,37049,37057,37061,37087,37097,37117,37123,37139,37159,37171,37181,37189,37199,37201,37217,37223,37243,37253,37273,37277,37307,37309,37313,37321,37337,37339,37357,37361,37363,37369,37379,37397,37409,37423,37441,37447,37463,37483,37489,37493,37501,37507,37511,37517,37529,37537,37547,37549,37561,37567,37571,37573,37579,37589,37591,37607,37619,37633,37643,37649,37657,37663,37691,37693,37699,37717,37747,37781,37783,37799,37811,37813,37831,37847,37853,37861,37871,37879,37889,37897,37907,37951,37957,37963,37967,37987,37991,37993,37997,38011,38039,38047,38053,38069,38083,38113,38119,38149,38153,38167,38177,38183,38189,38197,38201,38219,38231,38237,38239,38261,38273,38281,38287,38299,38303,38317,38321,38327,38329,38333,38351,38371,38377,38393,38431,38447,38449,38453,38459,38461,38501,38543,38557,38561,38567,38569,38593,38603,38609,38611,38629,38639,38651,38653,38669,38671,38677,38693,38699,38707,38711,38713,38723,38729,38737,38747,38749,38767,38783,38791,38803,38821,38833,38839,38851,38861,38867,38873,38891,38903,38917,38921,38923,38933,38953,38959,38971,38977,38993,39019,39023,39041,39043,39047,39079,39089,39097,39103,39107,39113,39119,39133,39139,39157,39161,39163,39181,39191,39199,39209,39217,39227,39229,39233,39239,39241,39251,39293,39301,39313,39317,39323,39341,39343,39359,39367,39371,39373,39383,39397,39409,39419,39439,39443,39451,39461,39499,39503,39509,39511,39521,39541,39551,39563,39569,39581,39607,39619,39623,39631,39659,39667,39671,39679,39703,39709,39719,39727,39733,39749,39761,39769,39779,39791,39799,39821,39827,39829,39839,39841,39847,39857,39863,39869,39877,39883,39887,39901,39929,39937,39953,39971,39979,39983,39989,40009,40013,40031,40037,40039,40063,40087,40093,40099,40111,40123,40127,40129,40151,40153,40163,40169,40177,40189,40193,40213,40231,40237,40241,40253,40277,40283,40289,40343,40351,40357,40361,40387,40423,40427,40429,40433,40459,40471,40483,40487,40493,40499,40507,40519,40529,40531,40543,40559,40577,40583,40591,40597,40609,40627,40637,40639,40693,40697,40699,40709,40739,40751,40759,40763,40771,40787,40801,40813,40819,40823,40829,40841,40847,40849,40853,40867,40879,40883,40897,40903,40927,40933,40939,40949,40961,40973,40993,41011,41017,41023,41039,41047,41051,41057,41077,41081,41113,41117,41131,41141,41143,41149,41161,41177,41179,41183,41189,41201,41203,41213,41221,41227,41231,41233,41243,41257,41263,41269,41281,41299,41333,41341,41351,41357,41381,41387,41389,41399,41411,41413,41443,41453,41467,41479,41491,41507,41513,41519,41521,41539,41543,41549,41579,41593,41597,41603,41609,41611,41617,41621,41627,41641,41647,41651,41659,41669,41681,41687,41719,41729,41737,41759,41761,41771,41777,41801,41809,41813,41843,41849,41851,41863,41879,41887,41893,41897,41903,41911,41927,41941,41947,41953,41957,41959,41969,41981,41983,41999,42013,42017,42019,42023,42043,42061,42071,42073,42083,42089,42101,42131,42139,42157,42169,42179,42181,42187,42193,42197,42209,42221,42223,42227,42239,42257,42281,42283,42293,42299,42307,42323,42331,42337,42349,42359,42373,42379,42391,42397,42403,42407,42409,42433,42437,42443,42451,42457,42461,42463,42467,42473,42487,42491,42499,42509,42533,42557,42569,42571,42577,42589,42611,42641,42643,42649,42667,42677,42683,42689,42697,42701,42703,42709,42719,42727,42737,42743,42751,42767,42773,42787,42793,42797,42821,42829,42839,42841,42853,42859,42863,42899,42901,42923,42929,42937,42943,42953,42961,42967,42979,42989,43003,43013,43019,43037,43049,43051,43063,43067,43093,43103,43117,43133,43151,43159,43177,43189,43201,43207,43223,43237,43261,43271,43283,43291,43313,43319,43321,43331,43391,43397,43399,43403,43411,43427,43441,43451,43457,43481,43487,43499,43517,43541,43543,43573,43577,43579,43591,43597,43607,43609,43613,43627,43633,43649,43651,43661,43669,43691,43711,43717,43721,43753,43759,43777,43781,43783,43787,43789,43793,43801,43853,43867,43889,43891,43913,43933,43943,43951,43961,43963,43969,43973,43987,43991,43997,44017,44021,44027,44029,44041,44053,44059,44071,44087,44089,44101,44111,44119,44123,44129,44131,44159,44171,44179,44189,44201,44203,44207,44221,44249,44257,44263,44267,44269,44273,44279,44281,44293,44351,44357,44371,44381,44383,44389,44417,44449,44453,44483,44491,44497,44501,44507,44519,44531,44533,44537,44543,44549,44563,44579,44587,44617,44621,44623,44633,44641,44647,44651,44657,44683,44687,44699,44701,44711,44729,44741,44753,44771,44773,44777,44789,44797,44809,44819,44839,44843,44851,44867,44879,44887,44893,44909,44917,44927,44939,44953,44959,44963,44971,44983,44987,45007,45013,45053,45061,45077,45083,45119,45121,45127,45131,45137,45139,45161,45179,45181,45191,45197,45233,45247,45259,45263,45281,45289,45293,45307,45317,45319,45329,45337,45341,45343,45361,45377,45389,45403,45413,45427,45433,45439,45481,45491,45497,45503,45523,45533,45541,45553,45557,45569,45587,45589,45599,45613,45631,45641,45659,45667,45673,45677,45691,45697,45707,45737,45751,45757,45763,45767,45779,45817,45821,45823,45827,45833,45841,45853,45863,45869,45887,45893,45943,45949,45953,45959,45971,45979,45989,46021,46027,46049,46051,46061,46073,46091,46093,46099,46103,46133,46141,46147,46153,46171,46181,46183,46187,46199,46219,46229,46237,46261,46271,46273,46279,46301,46307,46309,46327,46337,46349,46351,46381,46399,46411,46439,46441,46447,46451,46457,46471,46477,46489,46499,46507,46511,46523,46549,46559,46567,46573,46589,46591,46601,46619,46633,46639,46643,46649,46663,46679,46681,46687,46691,46703,46723,46727,46747,46751,46757,46769,46771,46807,46811,46817,46819,46829,46831,46853,46861,46867,46877,46889,46901,46919,46933,46957,46993,46997,47017,47041,47051,47057,47059,47087,47093,47111,47119,47123,47129,47137,47143,47147,47149,47161,47189,47207,47221,47237,47251,47269,47279,47287,47293,47297,47303,47309,47317,47339,47351,47353,47363,47381,47387,47389,47407,47417,47419,47431,47441,47459,47491,47497,47501,47507,47513,47521,47527,47533,47543,47563,47569,47581,47591,47599,47609,47623,47629,47639,47653,47657,47659,47681,47699,47701,47711,47713,47717,47737,47741,47743,47777,47779,47791,47797,47807,47809,47819,47837,47843,47857,47869,47881,47903,47911,47917,47933,47939,47947,47951,47963,47969,47977,47981,48017,48023,48029,48049,48073,48079,48091,48109,48119,48121,48131,48157,48163,48179,48187,48193,48197,48221,48239,48247,48259,48271,48281,48299,48311,48313,48337,48341,48353,48371,48383,48397,48407,48409,48413,48437,48449,48463,48473,48479,48481,48487,48491,48497,48523,48527,48533,48539,48541,48563,48571,48589,48593,48611,48619,48623,48647,48649,48661,48673,48677,48679,48731,48733,48751,48757,48761,48767,48779,48781,48787,48799,48809,48817,48821,48823,48847,48857,48859,48869,48871,48883,48889,48907,48947,48953,48973,48989,48991,49003,49009,49019,49031,49033,49037,49043,49057,49069,49081,49103,49109,49117,49121,49123,49139,49157,49169,49171,49177,49193,49199,49201,49207,49211,49223,49253,49261,49277,49279,49297,49307,49331,49333,49339,49363,49367,49369,49391,49393,49409,49411,49417,49429,49433,49451,49459,49463,49477,49481,49499,49523,49529,49531,49537,49547,49549,49559,49597,49603,49613,49627,49633,49639,49663,49667,49669,49681,49697,49711,49727,49739,49741,49747,49757,49783,49787,49789,49801,49807,49811,49823,49831,49843,49853,49871,49877,49891,49919,49921,49927,49937,49939,49943,49957,49991,49993,49999,50021,50023,50033,50047,50051,50053,50069,50077,50087,50093,50101,50111,50119,50123,50129,50131,50147,50153,50159,50177,50207,50221,50227,50231,50261,50263,50273,50287,50291,50311,50321,50329,50333,50341,50359,50363,50377,50383,50387,50411,50417,50423,50441,50459,50461,50497,50503,50513,50527,50539,50543,50549,50551,50581,50587,50591,50593,50599,50627,50647,50651,50671,50683,50707,50723,50741,50753,50767,50773,50777,50789,50821,50833,50839,50849,50857,50867,50873,50891,50893,50909,50923,50929,50951,50957,50969,50971,50989,50993,51001,51031,51043,51047,51059,51061,51071,51109,51131,51133,51137,51151,51157,51169,51193,51197,51199,51203,51217,51229,51239,51241,51257,51263,51283,51287,51307,51329,51341,51343,51347,51349,51361,51383,51407,51413,51419,51421,51427,51431,51437,51439,51449,51461,51473,51479,51481,51487,51503,51511,51517,51521,51539,51551,51563,51577,51581,51593,51599,51607,51613,51631,51637,51647,51659,51673,51679,51683,51691,51713,51719,51721,51749,51767,51769,51787,51797,51803,51817,51827,51829,51839,51853,51859,51869,51871,51893,51899,51907,51913,51929,51941,51949,51971,51973,51977,51991,52009,52021,52027,52051,52057,52067,52069,52081,52103,52121,52127,52147,52153,52163,52177,52181,52183,52189,52201,52223,52237,52249,52253,52259,52267,52289,52291,52301,52313,52321,52361,52363,52369,52379,52387,52391,52433,52453,52457,52489,52501,52511,52517,52529,52541,52543,52553,52561,52567,52571,52579,52583,52609,52627,52631,52639,52667,52673,52691,52697,52709,52711,52721,52727,52733,52747,52757,52769,52783,52807,52813,52817,52837,52859,52861,52879,52883,52889,52901,52903,52919,52937,52951,52957,52963,52967,52973,52981,52999,53003,53017,53047,53051,53069,53077,53087,53089,53093,53101,53113,53117,53129,53147,53149,53161,53171,53173,53189,53197,53201,53231,53233,53239,53267,53269,53279,53281,53299,53309,53323,53327,53353,53359,53377,53381,53401,53407,53411,53419,53437,53441,53453,53479,53503,53507,53527,53549,53551,53569,53591,53593,53597,53609,53611,53617,53623,53629,53633,53639,53653,53657,53681,53693,53699,53717,53719,53731,53759,53773,53777,53783,53791,53813,53819,53831,53849,53857,53861,53881,53887,53891,53897,53899,53917,53923,53927,53939,53951,53959,53987,53993,54001,54011,54013,54037,54049,54059,54083,54091,54101,54121,54133,54139,54151,54163,54167,54181,54193,54217,54251,54269,54277,54287,54293,54311,54319,54323,54331,54347,54361,54367,54371,54377,54401,54403,54409,54413,54419,54421,54437,54443,54449,54469,54493,54497,54499,54503,54517,54521,54539,54541,54547,54559,54563,54577,54581,54583,54601,54617,54623,54629,54631,54647,54667,54673,54679,54709,54713,54721,54727,54751,54767,54773,54779,54787,54799,54829,54833,54851,54869,54877,54881,54907,54917,54919,54941,54949,54959,54973,54979,54983,55001,55009,55021,55049,55051,55057,55061,55073,55079,55103,55109,55117,55127,55147,55163,55171,55201,55207,55213,55217,55219,55229,55243,55249,55259,55291,55313,55331,55333,55337,55339,55343,55351,55373,55381,55399,55411,55439,55441,55457,55469,55487,55501,55511,55529,55541,55547,55579,55589,55603,55609,55619,55621,55631,55633,55639,55661,55663,55667,55673,55681,55691,55697,55711,55717,55721,55733,55763,55787,55793,55799,55807,55813,55817,55819,55823,55829,55837,55843,55849,55871,55889,55897,55901,55903,55921,55927,55931,55933,55949,55967,55987,55997,56003,56009,56039,56041,56053,56081,56087,56093,56099,56101,56113,56123,56131,56149,56167,56171,56179,56197,56207,56209,56237,56239,56249,56263,56267,56269,56299,56311,56333,56359,56369,56377,56383,56393,56401,56417,56431,56437,56443,56453,56467,56473,56477,56479,56489,56501,56503,56509,56519,56527,56531,56533,56543,56569,56591,56597,56599,56611,56629,56633,56659,56663,56671,56681,56687,56701,56711,56713,56731,56737,56747,56767,56773,56779,56783,56807,56809,56813,56821,56827,56843,56857,56873,56891,56893,56897,56909,56911,56921,56923,56929,56941,56951,56957,56963,56983,56989,56993,56999,57037,57041,57047,57059,57073,57077,57089,57097,57107,57119,57131,57139,57143,57149,57163,57173,57179,57191,57193,57203,57221,57223,57241,57251,57259,57269,57271,57283,57287,57301,57329,57331,57347,57349,57367,57373,57383,57389,57397,57413,57427,57457,57467,57487,57493,57503,57527,57529,57557,57559,57571,57587,57593,57601,57637,57641,57649,57653,57667,57679,57689,57697,57709,57713,57719,57727,57731,57737,57751,57773,57781,57787,57791,57793,57803,57809,57829,57839,57847,57853,57859,57881,57899,57901,57917,57923,57943,57947,57973,57977,57991,58013,58027,58031,58043,58049,58057,58061,58067,58073,58099,58109,58111,58129,58147,58151,58153,58169,58171,58189,58193,58199,58207,58211,58217,58229,58231,58237,58243,58271,58309,58313,58321,58337,58363,58367,58369,58379,58391,58393,58403,58411,58417,58427,58439,58441,58451,58453,58477,58481,58511,58537,58543,58549,58567,58573,58579,58601,58603,58613,58631,58657,58661,58679,58687,58693,58699,58711,58727,58733,58741,58757,58763,58771,58787,58789,58831,58889,58897,58901,58907,58909,58913,58921,58937,58943,58963,58967,58979,58991,58997,59009,59011,59021,59023,59029,59051,59053,59063,59069,59077,59083,59093,59107,59113,59119,59123,59141,59149,59159,59167,59183,59197,59207,59209,59219,59221,59233,59239,59243,59263,59273,59281,59333,59341,59351,59357,59359,59369,59377,59387,59393,59399,59407,59417,59419,59441,59443,59447,59453,59467,59471,59473,59497,59509,59513,59539,59557,59561,59567,59581,59611,59617,59621,59627,59629,59651,59659,59663,59669,59671,59693,59699,59707,59723,59729,59743,59747,59753,59771,59779,59791,59797,59809,59833,59863,59879,59887,59921,59929,59951,59957,59971,59981,59999,60013,60017,60029,60037,60041,60077,60083,60089,60091,60101,60103,60107,60127,60133,60139,60149,60161,60167,60169,60209,60217,60223,60251,60257,60259,60271,60289,60293,60317,60331,60337,60343,60353,60373,60383,60397,60413,60427,60443,60449,60457,60493,60497,60509,60521,60527,60539,60589,60601,60607,60611,60617,60623,60631,60637,60647,60649,60659,60661,60679,60689,60703,60719,60727,60733,60737,60757,60761,60763,60773,60779,60793,60811,60821,60859,60869,60887,60889,60899,60901,60913,60917,60919,60923,60937,60943,60953,60961,61001,61007,61027,61031,61043,61051,61057,61091,61099,61121,61129,61141,61151,61153,61169,61211,61223,61231,61253,61261,61283,61291,61297,61331,61333,61339,61343,61357,61363,61379,61381,61403,61409,61417,61441,61463,61469,61471,61483,61487,61493,61507,61511,61519,61543,61547,61553,61559,61561,61583,61603,61609,61613,61627,61631,61637,61643,61651,61657,61667,61673,61681,61687,61703,61717,61723,61729,61751,61757,61781,61813,61819,61837,61843,61861,61871,61879,61909,61927,61933,61949,61961,61967,61979,61981,61987,61991,62003,62011,62017,62039,62047,62053,62057,62071,62081,62099,62119,62129,62131,62137,62141,62143,62171,62189,62191,62201,62207,62213,62219,62233,62273,62297,62299,62303,62311,62323,62327,62347,62351,62383,62401,62417,62423,62459,62467,62473,62477,62483,62497,62501,62507,62533,62539,62549,62563,62581,62591,62597,62603,62617,62627,62633,62639,62653,62659,62683,62687,62701,62723,62731,62743,62753,62761,62773,62791,62801,62819,62827,62851,62861,62869,62873,62897,62903,62921,62927,62929,62939,62969,62971,62981,62983,62987,62989,63029,63031,63059,63067,63073,63079,63097,63103,63113,63127,63131,63149,63179,63197,63199,63211,63241,63247,63277,63281,63299,63311,63313,63317,63331,63337,63347,63353,63361,63367,63377,63389,63391,63397,63409,63419,63421,63439,63443,63463,63467,63473,63487,63493,63499,63521,63527,63533,63541,63559,63577,63587,63589,63599,63601,63607,63611,63617,63629,63647,63649,63659,63667,63671,63689,63691,63697,63703,63709,63719,63727,63737,63743,63761,63773,63781,63793,63799,63803,63809,63823,63839,63841,63853,63857,63863,63901,63907,63913,63929,63949,63977,63997,64007,64013,64019,64033,64037,64063,64067,64081,64091,64109,64123,64151,64153,64157,64171,64187,64189,64217,64223,64231,64237,64271,64279,64283,64301,64303,64319,64327,64333,64373,64381,64399,64403,64433,64439,64451,64453,64483,64489,64499,64513,64553,64567,64577,64579,64591,64601,64609,64613,64621,64627,64633,64661,64663,64667,64679,64693,64709,64717,64747,64763,64781,64783,64793,64811,64817,64849,64853,64871,64877,64879,64891,64901,64919,64921,64927,64937,64951,64969,64997,65003,65011,65027,65029,65033,65053,65063,65071,65089,65099,65101,65111,65119,65123,65129,65141,65147,65167,65171,65173,65179,65183,65203,65213,65239,65257,65267,65269,65287,65293,65309,65323,65327,65353,65357,65371,65381,65393,65407,65413,65419,65423,65437,65447,65449,65479,65497,65519,65521,65537,65539,65543,65551,65557,65563,65579,65581,65587,65599,65609,65617,65629,65633,65647,65651,65657,65677,65687,65699,65701,65707,65713,65717,65719,65729,65731,65761,65777,65789,65809,65827,65831,65837,65839,65843,65851,65867,65881,65899,65921,65927,65929,65951,65957,65963,65981,65983,65993,66029,66037,66041,66047,66067,66071,66083,66089,66103,66107,66109,66137,66161,66169,66173,66179,66191,66221,66239,66271,66293,66301,66337,66343,66347,66359,66361,66373,66377,66383,66403,66413,66431,66449,66457,66463,66467,66491,66499,66509,66523,66529,66533,66541,66553,66569,66571,66587,66593,66601,66617,66629,66643,66653,66683,66697,66701,66713,66721,66733,66739,66749,66751,66763,66791,66797,66809,66821,66841,66851,66853,66863,66877,66883,66889,66919,66923,66931,66943,66947,66949,66959,66973,66977,67003,67021,67033,67043,67049,67057,67061,67073,67079,67103,67121,67129,67139,67141,67153,67157,67169,67181,67187,67189,67211,67213,67217,67219,67231,67247,67261,67271,67273,67289,67307,67339,67343,67349,67369,67391,67399,67409,67411,67421,67427,67429,67433,67447,67453,67477,67481,67489,67493,67499,67511,67523,67531,67537,67547,67559,67567,67577,67579,67589,67601,67607,67619,67631,67651,67679,67699,67709,67723,67733,67741,67751,67757,67759,67763,67777,67783,67789,67801,67807,67819,67829,67843,67853,67867,67883,67891,67901,67927,67931,67933,67939,67943,67957,67961,67967,67979,67987,67993,68023,68041,68053,68059,68071,68087,68099,68111,68113,68141,68147,68161,68171,68207,68209,68213,68219,68227,68239,68261,68279,68281,68311,68329,68351,68371,68389,68399,68437,68443,68447,68449,68473,68477,68483,68489,68491,68501,68507,68521,68531,68539,68543,68567,68581,68597,68611,68633,68639,68659,68669,68683,68687,68699,68711,68713,68729,68737,68743,68749,68767,68771,68777,68791,68813,68819,68821,68863,68879,68881,68891,68897,68899,68903,68909,68917,68927,68947,68963,68993,69001,69011,69019,69029,69031,69061,69067,69073,69109,69119,69127,69143,69149,69151,69163,69191,69193,69197,69203,69221,69233,69239,69247,69257,69259,69263,69313,69317,69337,69341,69371,69379,69383,69389,69401,69403,69427,69431,69439,69457,69463,69467,69473,69481,69491,69493,69497,69499,69539,69557,69593,69623,69653,69661,69677,69691,69697,69709,69737,69739,69761,69763,69767,69779,69809,69821,69827,69829,69833,69847,69857,69859,69877,69899,69911,69929,69931,69941,69959,69991,69997,70001,70003,70009,70019,70039,70051,70061,70067,70079,70099,70111,70117,70121,70123,70139,70141,70157,70163,70177,70181,70183,70199,70201,70207,70223,70229,70237,70241,70249,70271,70289,70297,70309,70313,70321,70327,70351,70373,70379,70381,70393,70423,70429,70439,70451,70457,70459,70481,70487,70489,70501,70507,70529,70537,70549,70571,70573,70583,70589,70607,70619,70621,70627,70639,70657,70663,70667,70687,70709,70717,70729,70753,70769,70783,70793,70823,70841,70843,70849,70853,70867,70877,70879,70891,70901,70913,70919,70921,70937,70949,70951,70957,70969,70979,70981,70991,70997,70999,71011,71023,71039,71059,71069,71081,71089,71119,71129,71143,71147,71153,71161,71167,71171,71191,71209,71233,71237,71249,71257,71261,71263,71287,71293,71317,71327,71329,71333,71339,71341,71347,71353,71359,71363,71387,71389,71399,71411,71413,71419,71429,71437,71443,71453,71471,71473,71479,71483,71503,71527,71537,71549,71551,71563,71569,71593,71597,71633,71647,71663,71671,71693,71699,71707,71711,71713,71719,71741,71761,71777,71789,71807,71809,71821,71837,71843,71849,71861,71867,71879,71881,71887,71899,71909,71917,71933,71941,71947,71963,71971,71983,71987,71993,71999,72019,72031,72043,72047,72053,72073,72077,72089,72091,72101,72103,72109,72139,72161,72167,72169,72173,72211,72221,72223,72227,72229,72251,72253,72269,72271,72277,72287,72307,72313,72337,72341,72353,72367,72379,72383,72421,72431,72461,72467,72469,72481,72493,72497,72503,72533,72547,72551,72559,72577,72613,72617,72623,72643,72647,72649,72661,72671,72673,72679,72689,72701,72707,72719,72727,72733,72739,72763,72767,72797,72817,72823,72859,72869,72871,72883,72889,72893,72901,72907,72911,72923,72931,72937,72949,72953,72959,72973,72977,72997,73009,73013,73019,73037,73039,73043,73061,73063,73079,73091,73121,73127,73133,73141,73181,73189,73237,73243,73259,73277,73291,73303,73309,73327,73331,73351,73361,73363,73369,73379,73387,73417,73421,73433,73453,73459,73471,73477,73483,73517,73523,73529,73547,73553,73561,73571,73583,73589,73597,73607,73609,73613,73637,73643,73651,73673,73679,73681,73693,73699,73709,73721,73727,73751,73757,73771,73783,73819,73823,73847,73849,73859,73867,73877,73883,73897,73907,73939,73943,73951,73961,73973,73999,74017,74021,74027,74047,74051,74071,74077,74093,74099,74101,74131,74143,74149,74159,74161,74167,74177,74189,74197,74201,74203,74209,74219,74231,74257,74279,74287,74293,74297,74311,74317,74323,74353,74357,74363,74377,74381,74383,74411,74413,74419,74441,74449,74453,74471,74489,74507,74509,74521,74527,74531,74551,74561,74567,74573,74587,74597,74609,74611,74623,74653,74687,74699,74707,74713,74717,74719,74729,74731,74747,74759,74761,74771,74779,74797,74821,74827,74831,74843,74857,74861,74869,74873,74887,74891,74897,74903,74923,74929,74933,74941,74959,75011,75013,75017,75029,75037,75041,75079,75083,75109,75133,75149,75161,75167,75169,75181,75193,75209,75211,75217,75223,75227,75239,75253,75269,75277,75289,75307,75323,75329,75337,75347,75353,75367,75377,75389,75391,75401,75403,75407,75431,75437,75479,75503,75511,75521,75527,75533,75539,75541,75553,75557,75571,75577,75583,75611,75617,75619,75629,75641,75653,75659,75679,75683,75689,75703,75707,75709,75721,75731,75743,75767,75773,75781,75787,75793,75797,75821,75833,75853,75869,75883,75913,75931,75937,75941,75967,75979,75983,75989,75991,75997,76001,76003,76031,76039,76079,76081,76091,76099,76103,76123,76129,76147,76157,76159,76163,76207,76213,76231,76243,76249,76253,76259,76261,76283,76289,76303,76333,76343,76367,76369,76379,76387,76403,76421,76423,76441,76463,76471,76481,76487,76493,76507,76511,76519,76537,76541,76543,76561,76579,76597,76603,76607,76631,76649,76651,76667,76673,76679,76697,76717,76733,76753,76757,76771,76777,76781,76801,76819,76829,76831,76837,76847,76871,76873,76883,76907,76913,76919,76943,76949,76961,76963,76991,77003,77017,77023,77029,77041,77047,77069,77081,77093,77101,77137,77141,77153,77167,77171,77191,77201,77213,77237,77239,77243,77249,77261,77263,77267,77269,77279,77291,77317,77323,77339,77347,77351,77359,77369,77377,77383,77417,77419,77431,77447,77471,77477,77479,77489,77491,77509,77513,77521,77527,77543,77549,77551,77557,77563,77569,77573,77587,77591,77611,77617,77621,77641,77647,77659,77681,77687,77689,77699,77711,77713,77719,77723,77731,77743,77747,77761,77773,77783,77797,77801,77813,77839,77849,77863,77867,77893,77899,77929,77933,77951,77969,77977,77983,77999,78007,78017,78031,78041,78049,78059,78079,78101,78121,78137,78139,78157,78163,78167,78173,78179,78191,78193,78203,78229,78233,78241,78259,78277,78283,78301,78307,78311,78317,78341,78347,78367,78401,78427,78437,78439,78467,78479,78487,78497,78509,78511,78517,78539,78541,78553,78569,78571,78577,78583,78593,78607,78623,78643,78649,78653,78691,78697,78707,78713,78721,78737,78779,78781,78787,78791,78797,78803,78809,78823,78839,78853,78857,78877,78887,78889,78893,78901,78919,78929,78941,78977,78979,78989,79031,79039,79043,79063,79087,79103,79111,79133,79139,79147,79151,79153,79159,79181,79187,79193,79201,79229,79231,79241,79259,79273,79279,79283,79301,79309,79319,79333,79337,79349,79357,79367,79379,79393,79397,79399,79411,79423,79427,79433,79451,79481,79493,79531,79537,79549,79559,79561,79579,79589,79601,79609,79613,79621,79627,79631,79633,79657,79669,79687,79691,79693,79697,79699,79757,79769,79777,79801,79811,79813,79817,79823,79829,79841,79843,79847,79861,79867,79873,79889,79901,79903,79907,79939,79943,79967,79973,79979,79987,79997,79999,80021,80039,80051,80071,80077,80107,80111,80141,80147,80149,80153,80167,80173,80177,80191,80207,80209,80221,80231,80233,80239,80251,80263,80273,80279,80287,80309,80317,80329,80341,80347,80363,80369,80387,80407,80429,80447,80449,80471,80473,80489,80491,80513,80527,80537,80557,80567,80599,80603,80611,80621,80627,80629,80651,80657,80669,80671,80677,80681,80683,80687,80701,80713,80737,80747,80749,80761,80777,80779,80783,80789,80803,80809,80819,80831,80833,80849,80863,80897,80909,80911,80917,80923,80929,80933,80953,80963,80989,81001,81013,81017,81019,81023,81031,81041,81043,81047,81049,81071,81077,81083,81097,81101,81119,81131,81157,81163,81173,81181,81197,81199,81203,81223,81233,81239,81281,81283,81293,81299,81307,81331,81343,81349,81353,81359,81371,81373,81401,81409,81421,81439,81457,81463,81509,81517,81527,81533,81547,81551,81553,81559,81563,81569,81611,81619,81629,81637,81647,81649,81667,81671,81677,81689,81701,81703,81707,81727,81737,81749,81761,81769,81773,81799,81817,81839,81847,81853,81869,81883,81899,81901,81919,81929,81931,81937,81943,81953,81967,81971,81973,82003,82007,82009,82013,82021,82031,82037,82039,82051,82067,82073,82129,82139,82141,82153,82163,82171,82183,82189,82193,82207,82217,82219,82223,82231,82237,82241,82261,82267,82279,82301,82307,82339,82349,82351,82361,82373,82387,82393,82421,82457,82463,82469,82471,82483,82487,82493,82499,82507,82529,82531,82549,82559,82561,82567,82571,82591,82601,82609,82613,82619,82633,82651,82657,82699,82721,82723,82727,82729,82757,82759,82763,82781,82787,82793,82799,82811,82813,82837,82847,82883,82889,82891,82903,82913,82939,82963,82981,82997,83003,83009,83023,83047,83059,83063,83071,83077,83089,83093,83101,83117,83137,83177,83203,83207,83219,83221,83227,83231,83233,83243,83257,83267,83269,83273,83299,83311,83339,83341,83357,83383,83389,83399,83401,83407,83417,83423,83431,83437,83443,83449,83459,83471,83477,83497,83537,83557,83561,83563,83579,83591,83597,83609,83617,83621,83639,83641,83653,83663,83689,83701,83717,83719,83737,83761,83773,83777,83791,83813,83833,83843,83857,83869,83873,83891,83903,83911,83921,83933,83939,83969,83983,83987,84011,84017,84047,84053,84059,84061,84067,84089,84121,84127,84131,84137,84143,84163,84179,84181,84191,84199,84211,84221,84223,84229,84239,84247,84263,84299,84307,84313,84317,84319,84347,84349,84377,84389,84391,84401,84407,84421,84431,84437,84443,84449,84457,84463,84467,84481,84499,84503,84509,84521,84523,84533,84551,84559,84589,84629,84631,84649,84653,84659,84673,84691,84697,84701,84713,84719,84731,84737,84751,84761,84787,84793,84809,84811,84827,84857,84859,84869,84871,84913,84919,84947,84961,84967,84977,84979,84991,85009,85021,85027,85037,85049,85061,85081,85087,85091,85093,85103,85109,85121,85133,85147,85159,85193,85199,85201,85213,85223,85229,85237,85243,85247,85259,85297,85303,85313,85331,85333,85361,85363,85369,85381,85411,85427,85429,85439,85447,85451,85453,85469,85487,85513,85517,85523,85531,85549,85571,85577,85597,85601,85607,85619,85621,85627,85639,85643,85661,85667,85669,85691,85703,85711,85717,85733,85751,85781,85793,85817,85819,85829,85831,85837,85843,85847,85853,85889,85903,85909,85931,85933,85991,85999,86011,86017,86027,86029,86069,86077,86083,86111,86113,86117,86131,86137,86143,86161,86171,86179,86183,86197,86201,86209,86239,86243,86249,86257,86263,86269,86287,86291,86293,86297,86311,86323,86341,86351,86353,86357,86369,86371,86381,86389,86399,86413,86423,86441,86453,86461,86467,86477,86491,86501,86509,86531,86533,86539,86561,86573,86579,86587,86599,86627,86629,86677,86689,86693,86711,86719,86729,86743,86753,86767,86771,86783,86813,86837,86843,86851,86857,86861,86869,86923,86927,86929,86939,86951,86959,86969,86981,86993,87011,87013,87037,87041,87049,87071,87083,87103,87107,87119,87121,87133,87149,87151,87179,87181,87187,87211,87221,87223,87251,87253,87257,87277,87281,87293,87299,87313,87317,87323,87337,87359,87383,87403,87407,87421,87427,87433,87443,87473,87481,87491,87509,87511,87517,87523,87539,87541,87547,87553,87557,87559,87583,87587,87589,87613,87623,87629,87631,87641,87643,87649,87671,87679,87683,87691,87697,87701,87719,87721,87739,87743,87751,87767,87793,87797,87803,87811,87833,87853,87869,87877,87881,87887,87911,87917,87931,87943,87959,87961,87973,87977,87991,88001,88003,88007,88019,88037,88069,88079,88093,88117,88129,88169,88177,88211,88223,88237,88241,88259,88261,88289,88301,88321,88327,88337,88339,88379,88397,88411,88423,88427,88463,88469,88471,88493,88499,88513,88523,88547,88589,88591,88607,88609,88643,88651,88657,88661,88663,88667,88681,88721,88729,88741,88747,88771,88789,88793,88799,88801,88807,88811,88813,88817,88819,88843,88853,88861,88867,88873,88883,88897,88903,88919,88937,88951,88969,88993,88997,89003,89009,89017,89021,89041,89051,89057,89069,89071,89083,89087,89101,89107,89113,89119,89123,89137,89153,89189,89203,89209,89213,89227,89231,89237,89261,89269,89273,89293,89303,89317,89329,89363,89371,89381,89387,89393,89399,89413,89417,89431,89443,89449,89459,89477,89491,89501,89513,89519,89521,89527,89533,89561,89563,89567,89591,89597,89599,89603,89611,89627,89633,89653,89657,89659,89669,89671,89681,89689,89753,89759,89767,89779,89783,89797,89809,89819,89821,89833,89839,89849,89867,89891,89897,89899,89909,89917,89923,89939,89959,89963,89977,89983,89989,90001,90007,90011,90017,90019,90023,90031,90053,90059,90067,90071,90073,90089,90107,90121,90127,90149,90163,90173,90187,90191,90197,90199,90203,90217,90227,90239,90247,90263,90271,90281,90289,90313,90353,90359,90371,90373,90379,90397,90401,90403,90407,90437,90439,90469,90473,90481,90499,90511,90523,90527,90529,90533,90547,90583,90599,90617,90619,90631,90641,90647,90659,90677,90679,90697,90703,90709,90731,90749,90787,90793,90803,90821,90823,90833,90841,90847,90863,90887,90901,90907,90911,90917,90931,90947,90971,90977,90989,90997,91009,91019,91033,91079,91081,91097,91099,91121,91127,91129,91139,91141,91151,91153,91159,91163,91183,91193,91199,91229,91237,91243,91249,91253,91283,91291,91297,91303,91309,91331,91367,91369,91373,91381,91387,91393,91397,91411,91423,91433,91453,91457,91459,91463,91493,91499,91513,91529,91541,91571,91573,91577,91583,91591,91621,91631,91639,91673,91691,91703,91711,91733,91753,91757,91771,91781,91801,91807,91811,91813,91823,91837,91841,91867,91873,91909,91921,91939,91943,91951,91957,91961,91967,91969,91997,92003,92009,92033,92041,92051,92077,92083,92107,92111,92119,92143,92153,92173,92177,92179,92189,92203,92219,92221,92227,92233,92237,92243,92251,92269,92297,92311,92317,92333,92347,92353,92357,92363,92369,92377,92381,92383,92387,92399,92401,92413,92419,92431,92459,92461,92467,92479,92489,92503,92507,92551,92557,92567,92569,92581,92593,92623,92627,92639,92641,92647,92657,92669,92671,92681,92683,92693,92699,92707,92717,92723,92737,92753,92761,92767,92779,92789,92791,92801,92809,92821,92831,92849,92857,92861,92863,92867,92893,92899,92921,92927,92941,92951,92957,92959,92987,92993,93001,93047,93053,93059,93077,93083,93089,93097,93103,93113,93131,93133,93139,93151,93169,93179,93187,93199,93229,93239,93241,93251,93253,93257,93263,93281,93283,93287,93307,93319,93323,93329,93337,93371,93377,93383,93407,93419,93427,93463,93479,93481,93487,93491,93493,93497,93503,93523,93529,93553,93557,93559,93563,93581,93601,93607,93629,93637,93683,93701,93703,93719,93739,93761,93763,93787,93809,93811,93827,93851,93871,93887,93889,93893,93901,93911,93913,93923,93937,93941,93949,93967,93971,93979,93983,93997,94007,94009,94033,94049,94057,94063,94079,94099,94109,94111,94117,94121,94151,94153,94169,94201,94207,94219,94229,94253,94261,94273,94291,94307,94309,94321,94327,94331,94343,94349,94351,94379,94397,94399,94421,94427,94433,94439,94441,94447,94463,94477,94483,94513,94529,94531,94541,94543,94547,94559,94561,94573,94583,94597,94603,94613,94621,94649,94651,94687,94693,94709,94723,94727,94747,94771,94777,94781,94789,94793,94811,94819,94823,94837,94841,94847,94849,94873,94889,94903,94907,94933,94949,94951,94961,94993,94999,95003,95009,95021,95027,95063,95071,95083,95087,95089,95093,95101,95107,95111,95131,95143,95153,95177,95189,95191,95203,95213,95219,95231,95233,95239,95257,95261,95267,95273,95279,95287,95311,95317,95327,95339,95369,95383,95393,95401,95413,95419,95429,95441,95443,95461,95467,95471,95479,95483,95507,95527,95531,95539,95549,95561,95569,95581,95597,95603,95617,95621,95629,95633,95651,95701,95707,95713,95717,95723,95731,95737,95747,95773,95783,95789,95791,95801,95803,95813,95819,95857,95869,95873,95881,95891,95911,95917,95923,95929,95947,95957,95959,95971,95987,95989,96001,96013,96017,96043,96053,96059,96079,96097,96137,96149,96157,96167,96179,96181,96199,96211,96221,96223,96233,96259,96263,96269,96281,96289,96293,96323,96329,96331,96337,96353,96377,96401,96419,96431,96443,96451,96457,96461,96469,96479,96487,96493,96497,96517,96527,96553,96557,96581,96587,96589,96601,96643,96661,96667,96671,96697,96703,96731,96737,96739,96749,96757,96763,96769,96779,96787,96797,96799,96821,96823,96827,96847,96851,96857,96893,96907,96911,96931,96953,96959,96973,96979,96989,96997,97001,97003,97007,97021,97039,97073,97081,97103,97117,97127,97151,97157,97159,97169,97171,97177,97187,97213,97231,97241,97259,97283,97301,97303,97327,97367,97369,97373,97379,97381,97387,97397,97423,97429,97441,97453,97459,97463,97499,97501,97511,97523,97547,97549,97553,97561,97571,97577,97579,97583,97607,97609,97613,97649,97651,97673,97687,97711,97729,97771,97777,97787,97789,97813,97829,97841,97843,97847,97849,97859,97861,97871,97879,97883,97919,97927,97931,97943,97961,97967,97973,97987,98009,98011,98017,98041,98047,98057,98081,98101,98123,98129,98143,98179,98207,98213,98221,98227,98251,98257,98269,98297,98299,98317,98321,98323,98327,98347,98369,98377,98387,98389,98407,98411,98419,98429,98443,98453,98459,98467,98473,98479,98491,98507,98519,98533,98543,98561,98563,98573,98597,98621,98627,98639,98641,98663,98669,98689,98711,98713,98717,98729,98731,98737,98773,98779,98801,98807,98809,98837,98849,98867,98869,98873,98887,98893,98897,98899,98909,98911,98927,98929,98939,98947,98953,98963,98981,98993,98999,99013,99017,99023,99041,99053,99079,99083,99089,99103,99109,99119,99131,99133,99137,99139,99149,99173,99181,99191,99223,99233,99241,99251,99257,99259,99277,99289,99317,99347,99349,99367,99371,99377,99391,99397,99401,99409,99431,99439,99469,99487,99497,99523,99527,99529,99551,99559,99563,99571,99577,99581,99607,99611,99623,99643,99661,99667,99679,99689,99707,99709,99713,99719,99721,99733,99761,99767,99787,99793,99809,99817,99823,99829,99833,99839,99859,99871,99877,99881,99901,99907,99923,99929,99961,99971,99989,99991]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def a088647h4a_P : ℕ := a088647h4a_prod a088647h4a_gs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R0 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002163021,[(29875714539541,12518887)]),
  (10000004205061,[(23250382125841,578251),(27750407805991,4995713)]),
  (10000004715571,[(34708820427151,9292961)]),
  (10000005226081,[]),
  (10000006757611,[(12870542715901,113489),(33876356274631,4450931)]),
  (10000007778631,[]),
  (10000008289141,[(24169334840521,8397887)]),
  (10000000631491,[]),
  (10000001652511,[(38655902516101,239587)]),
  (10000002223081,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R1 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002733591,[]),
  (10000004775631,[]),
  (10000005286141,[(35331308303161,414331)]),
  (10000005796651,[(37475793876391,5914267),(37591802168791,544001)]),
  (10000007328181,[]),
  (10000008349201,[(25503245969071,6520207)]),
  (10000008859711,[(36594405508531,12333833)]),
  (10000001202061,[]),
  (10000002373231,[(30318175808791,1533163)]),
  (10000003904761,[(24482290953991,2975029)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R2 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004925781,[(27919037637361,1348357)]),
  (10000005436291,[(24854130101671,5937851)]),
  (10000007478331,[(32524520899741,270001)]),
  (10000008499351,[(16868009799511,3517463)]),
  (10000009009861,[]),
  (10000001352211,[]),
  (10000001862721,[]),
  (10000002433291,[]),
  (10000002943801,[]),
  (10000004475331,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R3 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005496351,[]),
  (10000006006861,[(14052681984211,629429)]),
  (10000008048901,[]),
  (10000009069921,[]),
  (10000009580431,[(14617624602451,5110603)]),
  (10000001922781,[(19352074432561,211747),(20594992709161,187123)]),
  (10000003484341,[(34383792283711,135497),(38579548388251,9198779)]),
  (10000004505361,[]),
  (10000005015871,[(15378667414981,2994083)]),
  (10000007057911,[(24263042314381,1430041)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R4 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007568421,[]),
  (10000008078931,[]),
  (10000009610461,[]),
  (10000000931791,[(16003808351401,16951027)]),
  (10000001442301,[(28858720721701,3470699),(29381262421381,52657811)]),
  (10000004054911,[(11965520137441,124919),(13194082872841,237271),(20742934513171,4869763),(25001273017591,5714461)]),
  (10000005075931,[]),
  (10000005586441,[(10050870760801,306209)]),
  (10000007628481,[(33315967255441,428809)]),
  (10000008138991,[(27970778997031,6687497)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R5 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008649501,[]),
  (10000000481341,[]),
  (10000001502361,[(35110374680251,5150773)]),
  (10000002012871,[]),
  (10000003063921,[(15837994282981,326257),(22356991037251,128237)]),
  (10000003574431,[(10825757583511,5127007)]),
  (10000004084941,[(10783215253681,460633)]),
  (10000005616471,[]),
  (10000006637491,[(39262749206551,20748383)]),
  (10000007148001,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R6 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009190041,[(11310408209971,869179)]),
  (10000000511371,[(27575101614931,4691969),(33481737540121,110273),(36318246985891,291833)]),
  (10000001021881,[]),
  (10000002583441,[(22314796905271,2066521),(26154865377511,355363)]),
  (10000004625481,[(22838194219711,5530363),(28710842431141,449807)]),
  (10000005646501,[]),
  (10000006157011,[]),
  (10000008199051,[]),
  (10000008709561,[]),
  (10000009220071,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R7 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001051911,[]),
  (10000002072931,[(15114153925741,59567773),(33977335062541,559709)]),
  (10000002105271,[]),
  (10000003126291,[(35900319057781,146099)]),
  (10000003636801,[(27799041483391,179849)]),
  (10000005678841,[]),
  (10000006699861,[(23892310104841,157067227),(29901947038141,8456053)]),
  (10000007210371,[(23461411586791,13072681)]),
  (10000009252411,[]),
  (10000000063231,[(31038637372921,1859569)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R8 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000573741,[]),
  (10000002255421,[(15876433345951,10754759),(23631228804361,1388041)]),
  (10000003276441,[(34652027303071,1320607),(39987584279821,2690099)]),
  (10000003786951,[(23141628783451,385571)]),
  (10000005828991,[(12181398212161,124123)]),
  (10000006339501,[(15530885973781,184829),(28935518064631,2376097)]),
  (10000006850011,[]),
  (10000008381541,[]),
  (10000009402561,[]),
  (10000000213381,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R9 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002825991,[(22123509561331,1417439)]),
  (10000003847011,[(14132052387631,333539)]),
  (10000004357521,[]),
  (10000006399561,[(19055811577981,236329)]),
  (10000006910071,[]),
  (10000007420581,[(35976592014541,4382083)]),
  (10000008952111,[(10145184212341,4099133)]),
  (10000000273441,[]),
  (10000000783951,[]),
  (10000002345511,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R10 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002856021,[(30057565020661,9651589)]),
  (10000004387551,[]),
  (10000005408571,[(31614261121621,579353)]),
  (10000005919081,[(39706237714321,3192457)]),
  (10000007961121,[]),
  (10000008982141,[(20515472010211,717923),(28252875924451,222979),(37046207491471,446881987)]),
  (10000009492651,[(18697721515651,527237)]),
  (10000001835001,[]),
  (10000002405571,[]),
  (10000002916081,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R11 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003426591,[]),
  (10000004958121,[(25072983728971,2226937)]),
  (10000005979141,[]),
  (10000006489651,[]),
  (10000008531691,[(10928327062831,8554453),(25865034888871,164623)]),
  (10000009552711,[]),
  (10000000363531,[(21292883845411,554843)]),
  (10000003967131,[]),
  (10000004988151,[]),
  (10000005498661,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R12 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007540701,[]),
  (10000008051211,[]),
  (10000008561721,[]),
  (10000000393561,[(31044418718491,23360641)]),
  (10000001414581,[(25634582536741,1899707)]),
  (10000001925091,[]),
  (10000002976141,[(38580226858351,313307)]),
  (10000003486651,[]),
  (10000003997161,[]),
  (10000005528691,[(24484979392051,18007741)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R13 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006549711,[(21142826127601,253651)]),
  (10000007060221,[(11710508592961,184189),(27816349153771,1252903)]),
  (10000009102261,[]),
  (10000000423591,[]),
  (10000000934101,[]),
  (10000002555721,[(15415203687061,1982573),(30272315856961,150377)]),
  (10000003066231,[(35723163859561,543911)]),
  (10000005108271,[(27641752781821,2660659)]),
  (10000006129291,[]),
  (10000006639801,[(26668894805731,2463401)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R14 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008681841,[(34662003989791,27296363)]),
  (10000009192351,[]),
  (10000000003171,[(16751789317441,404389)]),
  (10000001534701,[(19953901010221,1173983),(38685205161781,4109857)]),
  (10000003158631,[]),
  (10000004179651,[(39022592124001,1987127)]),
  (10000004690161,[(24732058756891,591407),(30844240812871,138939547),(36561432092671,168869)]),
  (10000006732201,[]),
  (10000007753221,[]),
  (10000008263731,[(39975503453371,25756193)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R15 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000606081,[(21768333792691,10183307)]),
  (10000001116591,[]),
  (10000001627101,[(39653874495721,10614413)]),
  (10000002197671,[(14019146346691,124349)]),
  (10000003729201,[(29218736702641,516431),(39033038239681,2685383)]),
  (10000004750221,[]),
  (10000005260731,[]),
  (10000007302771,[]),
  (10000008323791,[(13019201731021,4281539),(39992759261941,310829)]),
  (10000008834301,[(21794977369651,104779)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R16 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001176651,[]),
  (10000001687161,[]),
  (10000002738211,[]),
  (10000003759231,[]),
  (10000004269741,[(14246353957321,237277)]),
  (10000006311781,[]),
  (10000006822291,[(22255371143491,6188797),(34577449932511,853903)]),
  (10000007332801,[(20070952967551,3700523)]),
  (10000008864331,[(14714484990691,291077),(27477986971921,2559691)]),
  (10000000185661,[(27251044346011,818011)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R17 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000696171,[]),
  (10000003308781,[(14554046562541,18774157)]),
  (10000004329801,[(34576904257381,187379)]),
  (10000004840311,[]),
  (10000006882351,[]),
  (10000007392861,[]),
  (10000007903371,[(24669440771461,3793381)]),
  (10000009434901,[(25687153177171,824039)]),
  (10000000756231,[]),
  (10000001266741,[(19970351416501,6358477),(26379023896711,46257161)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R18 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002317791,[(23239196496001,352367),(29290881585451,444287)]),
  (10000002828301,[(14102554611631,17205611),(15856685349991,42025573),(39608713940281,16838527)]),
  (10000003338811,[(22442639574841,8772031)]),
  (10000004870341,[]),
  (10000005891361,[(15655691436871,6878467)]),
  (10000006401871,[]),
  (10000008443911,[(35848033346611,2081719)]),
  (10000009464931,[]),
  (10000000275751,[(14788320142081,396073709),(22178271460831,786589)]),
  (10000003879351,[(20079155451841,7915099)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R19 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004900371,[(10272711684721,1086509),(20033073245671,10081783)]),
  (10000005410881,[(21829708536121,102967)]),
  (10000007452921,[]),
  (10000007963431,[(33915563627431,1121947)]),
  (10000008473941,[]),
  (10000000305781,[(17683338147961,487051),(23201084401981,289489)]),
  (10000001326801,[]),
  (10000001837311,[]),
  (10000003458931,[(20714193735721,2230673),(27006683329111,3637913)]),
  (10000003969441,[(11962920535051,278639)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R20 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004479951,[]),
  (10000006011481,[(14503591477861,3471311),(15739652073631,1427897)]),
  (10000007032501,[(30291710014051,100313)]),
  (10000007543011,[]),
  (10000009585051,[]),
  (10000000906381,[]),
  (10000001416891,[]),
  (10000004029501,[(28486720798021,25519687),(37781885226571,3120727)]),
  (10000004540011,[]),
  (10000005050521,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R21 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006582051,[]),
  (10000007603071,[]),
  (10000008113581,[]),
  (10000000455931,[]),
  (10000001476951,[(29992721213941,5795887)]),
  (10000001987461,[(19372715437561,6840983)]),
  (10000002109891,[(34006860955861,938387)]),
  (10000003641421,[]),
  (10000004662441,[(19577391271231,119419),(38310664459861,112327)]),
  (10000005172951,[(34247261135881,771481)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R22 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007214991,[(12154676952211,135389),(22656347021101,653197)]),
  (10000008236011,[]),
  (10000008746521,[(23256866060221,307103)]),
  (10000001088871,[]),
  (10000001599381,[]),
  (10000002169951,[(14066917292221,1291471),(18298940537671,3101971)]),
  (10000002680461,[]),
  (10000004211991,[]),
  (10000005233011,[(17055297847381,2080717),(18085996606471,937847),(36540500704501,267439)]),
  (10000005743521,[(17871992856511,1687849)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R23 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007785561,[]),
  (10000008806581,[]),
  (10000009317091,[(31454365640491,1331587),(35802532974001,5027873)]),
  (10000001659441,[(31756784617351,186107),(34865137575061,406339)]),
  (10000003221001,[]),
  (10000004242021,[]),
  (10000004752531,[(14124080147971,135059)]),
  (10000006794571,[(12755145540931,2506363),(26677285192351,254791)]),
  (10000007305081,[(24155249906581,97001017)]),
  (10000007815591,[(13686278003191,543029)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R24 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009347121,[(20142024610501,5690303),(32215277251951,6024119)]),
  (10000000668451,[]),
  (10000001178961,[]),
  (10000002230011,[]),
  (10000002740521,[(17431866419761,394363)]),
  (10000003251031,[]),
  (10000004782561,[]),
  (10000005803581,[]),
  (10000006314091,[(10698655585411,2015801)]),
  (10000008356131,[(12659469360331,586981),(29628368937961,10166777)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R25 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009377151,[]),
  (10000000187971,[]),
  (10000002320101,[]),
  (10000004362141,[(16441005909121,1171069)]),
  (10000005383161,[]),
  (10000005893671,[]),
  (10000007935711,[]),
  (10000008446221,[(18671987191651,3202687)]),
  (10000008956731,[]),
  (10000000788571,[(25354794352681,171929),(27497591669341,360461)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R26 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001809591,[]),
  (10000002380161,[(38624194957141,275393)]),
  (10000002890671,[(17092261023631,299903),(19148692300531,117841)]),
  (10000004932711,[]),
  (10000005953731,[(37434725546011,159911)]),
  (10000006464241,[(20672905160701,17618317),(24172475715181,402361)]),
  (10000008506281,[]),
  (10000009016791,[(39183553617001,481639)]),
  (10000009527301,[(14263585864321,233689),(25335588005521,175044833)]),
  (10000001359141,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R27 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002530311,[]),
  (10000003040821,[(12976634208331,142969)]),
  (10000005082861,[(10736735337121,1376161),(26387621638171,19339841)]),
  (10000005593371,[]),
  (10000006103881,[]),
  (10000007635411,[]),
  (10000008656431,[(11878576717801,1063987)]),
  (10000009166941,[]),
  (10000001509291,[(17425570089721,15450371)]),
  (10000003100881,[(10023476350681,2697973),(19930109236831,3864473)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R28 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003611391,[(32360504974591,1221469),(39406951471681,756373)]),
  (10000005653431,[(36418168634641,427073)]),
  (10000006163941,[(36919458824041,19025879)]),
  (10000006674451,[]),
  (10000008205981,[(15205007355331,5079703),(33092389978441,4348693)]),
  (10000009227001,[]),
  (10000000037821,[]),
  (10000002079861,[]),
  (10000002119131,[(11385573736561,1744621)]),
  (10000004161171,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R29 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004671681,[]),
  (10000005182191,[]),
  (10000006713721,[]),
  (10000007734741,[]),
  (10000008245251,[(26897062219051,1266079)]),
  (10000000587601,[]),
  (10000001608621,[]),
  (10000002149161,[(26750581104271,8221721)]),
  (10000003170181,[]),
  (10000003680691,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R30 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005722731,[]),
  (10000006743751,[(37710604919011,355951)]),
  (10000007254261,[]),
  (10000009296301,[]),
  (10000000107121,[(17267958424741,134351291)]),
  (10000000617631,[]),
  (10000002719731,[(29308322030011,3489463)]),
  (10000003740751,[(10281498444241,9961243)]),
  (10000004251261,[]),
  (10000006293301,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R31 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007314321,[(18652576980061,294023),(24815294420941,3552841)]),
  (10000007824831,[]),
  (10000000167181,[(19526298508741,3141659)]),
  (10000000677691,[(25357665350041,872611),(33022011199201,780823),(35432325966061,1627553)]),
  (10000001188201,[(31941456544021,203999)]),
  (10000002749761,[(24178466409121,4478161)]),
  (10000003260271,[]),
  (10000005302311,[(18715438658941,10002791)]),
  (10000005812821,[(15460795487161,1105669),(32730133262851,321221),(36663202362811,705409)]),
  (10000006323331,[(10939867485571,3402127),(37988432719261,720571)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R32 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007854861,[(17706285463891,2028179),(20483791695391,568877),(26398575360181,7606817),(37673776307191,639439)]),
  (10000008875881,[(16595516784871,178141)]),
  (10000009386391,[]),
  (10000001728741,[]),
  (10000003290301,[]),
  (10000004311321,[]),
  (10000004821831,[(14772029208961,9162001)]),
  (10000006863871,[(30262222787821,1049183),(32962577685061,312677),(35192575214821,585671),(35342309329351,2219083)]),
  (10000007884891,[(10877635836091,195639401),(30953753507701,5934949)]),
  (10000008395401,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R33 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000737751,[]),
  (10000001248261,[(24192383962771,1101967),(39065461822411,30471053)]),
  (10000001758771,[]),
  (10000002869881,[]),
  (10000003890901,[]),
  (10000004401411,[]),
  (10000006443451,[(23653425883111,714521)]),
  (10000006953961,[(31560409988131,261577),(36079330664401,14458681)]),
  (10000007464471,[(28087514091661,242533)]),
  (10000008996001,[(17675334894241,104549),(19257082741921,4452941)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R34 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000317331,[(14550939670291,344887)]),
  (10000000827841,[(24740988309061,141283)]),
  (10000003440451,[(11628988778431,14338271)]),
  (10000004461471,[(39150114230251,3759127)]),
  (10000004971981,[(35998656360691,115883)]),
  (10000007014021,[(18686477096311,158761)]),
  (10000007524531,[(34754906463301,10945903)]),
  (10000008035041,[]),
  (10000009566571,[(35999126540401,345307)]),
  (10000000887901,[(14357130734971,335473),(37338140666851,12410863)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R35 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001398411,[]),
  (10000003590601,[(35625789196021,2998291),(36049132166071,210557)]),
  (10000004101111,[(31375948130551,111781)]),
  (10000004611621,[]),
  (10000006143151,[(26323051862131,208963),(32887171574281,6553951),(37379602397161,1114733)]),
  (10000007164171,[(33139839820111,133253),(34027196560381,487819)]),
  (10000007674681,[]),
  (10000000017031,[(19099133710681,2991719),(33129647998471,355027),(39454767349021,116539)]),
  (10000001038051,[(25376240616751,4246409)]),
  (10000001548561,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R36 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002615991,[(31984398499441,156749)]),
  (10000003637011,[]),
  (10000004147521,[]),
  (10000006189561,[(11096924732281,289717)]),
  (10000007210581,[(25687083055021,803483),(36426676819921,164592833)]),
  (10000007721091,[(15648253604371,823271)]),
  (10000000063441,[(23710880466661,5227681),(27216746119951,9171263),(29990343376381,4029841)]),
  (10000000573951,[(15296429001241,4482887),(25489678027201,2218427),(38540775816931,1529389)]),
  (10000001084461,[(21539479785211,1127297),(35856862404751,169943)]),
  (10000003186561,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R37 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004207581,[]),
  (10000004718091,[(20969034950251,612137)]),
  (10000006760131,[]),
  (10000007781151,[]),
  (10000008291661,[(17732484763381,431777),(39311530601731,1376449)]),
  (10000000634011,[]),
  (10000001144521,[(28357333748131,182549),(28759356799561,8153813),(31186927314931,420073)]),
  (10000001655031,[]),
  (10000002195571,[]),
  (10000003216591,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R38 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003727101,[(18153146054431,101627),(23881268884861,2778241),(38968806890401,6843799)]),
  (10000005769141,[]),
  (10000006279651,[]),
  (10000006790161,[]),
  (10000008321691,[(12126199769071,101203),(23206892832511,372473),(23372272547011,125453),(35606772835021,230767),(37123426063111,12085873)]),
  (10000009342711,[]),
  (10000000153531,[(16390311120571,139901)]),
  (10000002766141,[]),
  (10000003787161,[]),
  (10000004297671,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R39 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006339711,[(13809142500541,10517537)]),
  (10000006850221,[(15629619629011,3589441)]),
  (10000007360731,[]),
  (10000008892261,[]),
  (10000000213591,[(36414991396171,2048749)]),
  (10000000724101,[(29806040227351,6991991),(37633922849911,268171)]),
  (10000002285661,[]),
  (10000002796171,[]),
  (10000004327701,[]),
  (10000005348721,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R40 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005859231,[(30827316022891,1550083)]),
  (10000007901271,[]),
  (10000008922291,[]),
  (10000009432801,[(30170320794001,123479),(32684790832081,171341),(38829166159171,1840123)]),
  (10000001775151,[]),
  (10000003336711,[(31658004651661,1043861657),(37448632284451,741473)]),
  (10000004357731,[(22810229745691,7838557)]),
  (10000004868241,[]),
  (10000006910281,[]),
  (10000007420791,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R41 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007931301,[]),
  (10000009462831,[(18531672492721,1792103)]),
  (10000000784161,[]),
  (10000001294671,[(25722442208851,681673)]),
  (10000002916291,[]),
  (10000003426801,[]),
  (10000003937311,[]),
  (10000005468841,[]),
  (10000006489861,[]),
  (10000007000371,[(24431322178651,6620011),(35111156153461,2403007)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R42 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009042411,[]),
  (10000000363741,[]),
  (10000000874251,[(16890350260171,5613337)]),
  (10000003486861,[]),
  (10000003997371,[]),
  (10000004507881,[(22462835498491,4811839),(28430424275641,336059)]),
  (10000006039411,[]),
  (10000007060431,[]),
  (10000007570941,[(18722667196621,9780871),(33369955672441,1260163),(38509559511811,104399)]),
  (10000009612981,[(19935799767271,16823959),(20849791856281,7123691),(26012044471801,2057729)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R43 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000934311,[]),
  (10000001444821,[]),
  (10000002119341,[]),
  (10000002629851,[]),
  (10000004671891,[]),
  (10000005182401,[(12330394503661,384827)]),
  (10000005692911,[]),
  (10000007224441,[]),
  (10000008245461,[]),
  (10000008755971,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R44 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001098321,[]),
  (10000003230451,[]),
  (10000004251471,[(10613616340561,1301893)]),
  (10000004761981,[]),
  (10000006804021,[(25975308936811,119827)]),
  (10000007825041,[(32496828631501,272039)]),
  (10000008335551,[(15296698654471,540377)]),
  (10000000677901,[]),
  (10000001188411,[]),
  (10000001698921,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R45 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002269491,[]),
  (10000003801021,[(13746654558871,127973)]),
  (10000004822041,[(14470165156681,213751)]),
  (10000005332551,[(10389748576441,179903)]),
  (10000007374591,[]),
  (10000008395611,[(27748287764431,1532117)]),
  (10000008906121,[(10024277530501,675239),(16742195527291,167173),(17635236285901,11866411)]),
  (10000001248471,[]),
  (10000001758981,[(11263240886131,3172751),(20014553396071,1349339)]),
  (10000003951171,[(30770774621821,82382491)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R46 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004972191,[(19222489623571,160483)]),
  (10000005482701,[]),
  (10000007524741,[(11390603581591,444569)]),
  (10000008035251,[(10113678702361,2527753),(32092807654141,88863409)]),
  (10000008545761,[(10430810577421,245149)]),
  (10000000377601,[]),
  (10000001398621,[]),
  (10000001909131,[(28062143846971,766487)]),
  (10000002479701,[]),
  (10000004521741,[(18162206359531,451181),(22041810768211,1201111)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R47 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005542761,[]),
  (10000006053271,[]),
  (10000008095311,[]),
  (10000008605821,[(16853634965401,455227)]),
  (10000009116331,[]),
  (10000000948171,[]),
  (10000001969191,[(17497115463061,197347)]),
  (10000003530751,[]),
  (10000004041261,[]),
  (10000004551771,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R48 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006083301,[(14914412219941,1749271),(19865958469591,5753117),(38165849509021,7336081)]),
  (10000007104321,[(12738219891631,34862957),(37265981189671,134807)]),
  (10000007614831,[]),
  (10000009656871,[(19582449804151,448597),(32865990965041,26769517)]),
  (10000000978201,[]),
  (10000001488711,[]),
  (10000004101321,[(14998322256151,438631)]),
  (10000004611831,[(39531244299781,560171)]),
  (10000005122341,[]),
  (10000006653871,[(10589999997811,4607033),(18023726017531,6584917),(33860118889831,4414087)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R49 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007674891,[(20155001123491,1987621)]),
  (10000008185401,[]),
  (10000000527751,[]),
  (10000001548771,[(21098532342121,326087),(30086410591471,799999)]),
  (10000002059281,[(23939009471611,657089),(31854480294871,1893277)]),
  (10000003110331,[(38164187889061,842477)]),
  (10000003620841,[(24463550868991,524341),(31689858717751,25340383)]),
  (10000005662881,[(30309294182401,3113861)]),
  (10000006683901,[]),
  (10000007194411,[(37814566647091,1880509)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R50 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009236451,[(12481432430701,6516701),(15262314154321,567569)]),
  (10000000047271,[(22359694234111,7649651),(37253151142441,412793)]),
  (10000000557781,[(13001298036961,7519901)]),
  (10000002089311,[(25682683974181,7026473),(38414206077481,7937701),(38752705859101,411833)]),
  (10000002151681,[]),
  (10000003172701,[(22846573299091,128813),(38291069596321,116113)]),
  (10000003683211,[(10194851055931,312779),(38921850647221,284651)]),
  (10000005725251,[]),
  (10000006235761,[]),
  (10000006746271,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R51 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008277801,[(12032374623811,1249049),(19522504340881,1370197)]),
  (10000009298821,[]),
  (10000000109641,[(27667471361071,3074171)]),
  (10000002301831,[(26543260082881,609067)]),
  (10000002812341,[(29253906861721,1996717)]),
  (10000003322851,[(20944095652021,1632751)]),
  (10000004854381,[(22450934325361,10666069)]),
  (10000005875401,[]),
  (10000006385911,[]),
  (10000008427951,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R52 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009448971,[(12489628881271,27718343),(34254743872891,134503)]),
  (10000000259791,[(23579527461031,1212773)]),
  (10000002872401,[]),
  (10000003382911,[]),
  (10000003893421,[(38375496418801,5313443)]),
  (10000005424951,[]),
  (10000006445971,[(26772002316601,611467)]),
  (10000006956481,[(12296117573281,7658831)]),
  (10000008998521,[(15988655802661,498259)]),
  (10000000319851,[(15623056108201,176777)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R53 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000830361,[]),
  (10000002391921,[]),
  (10000004433961,[(19892902559071,714487),(35610299634451,232907)]),
  (10000005454981,[]),
  (10000005965491,[]),
  (10000008007531,[(39874364529541,1172867)]),
  (10000008518041,[(14759850094531,93101329),(39927150753031,718741)]),
  (10000009028551,[]),
  (10000000860391,[]),
  (10000001881411,[(32495290136851,6178387),(33452426446981,1099391)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R54 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002451981,[(39257070702391,9081559)]),
  (10000002962491,[]),
  (10000005004531,[(29084368172401,4405253)]),
  (10000006025551,[(17454489381871,8014351)]),
  (10000006536061,[]),
  (10000008578101,[(11771715154741,127973),(22475051478421,6487667)]),
  (10000009088611,[(29343635270491,6593371)]),
  (10000009599121,[]),
  (10000001430961,[(22623895774021,2671969)]),
  (10000004013541,[(16668511789471,3116573)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R55 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004524051,[]),
  (10000005034561,[(28224277290751,12603181)]),
  (10000006566091,[]),
  (10000007587111,[(27749819506951,134597)]),
  (10000008097621,[(15870648473221,11404871)]),
  (10000000439971,[(26227397515861,676717)]),
  (10000001460991,[]),
  (10000001971501,[]),
  (10000003022551,[]),
  (10000003533061,[(21796359124081,9187537),(26845212663811,7868449),(32313286805341,269179)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R56 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005575101,[(34757106343501,902611)]),
  (10000006596121,[(30427156048831,623281)]),
  (10000007106631,[]),
  (10000009148671,[]),
  (10000009659181,[(37248698896951,127717)]),
  (10000000470001,[]),
  (10000002001531,[(16241209333891,228383)]),
  (10000002602131,[(15311164858531,4767953),(19667218040011,4950107),(31550550751261,2661779)]),
  (10000003112641,[]),
  (10000005154681,[(16393614016321,9476473)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R57 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005665191,[(26310402988411,453877)]),
  (10000006175701,[(20526555949441,4217623)]),
  (10000007707231,[(15575263423261,357353)]),
  (10000008728251,[(14074441110271,278177)]),
  (10000009238761,[]),
  (10000001581111,[]),
  (10000003205041,[(13861168503031,505429)]),
  (10000004226061,[]),
  (10000004736571,[]),
  (10000006778611,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R58 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007289121,[]),
  (10000007799631,[]),
  (10000009331161,[(30930970382161,2431333)]),
  (10000000652491,[]),
  (10000001163001,[]),
  (10000003775611,[(15304880632891,2818619)]),
  (10000004796631,[]),
  (10000005307141,[]),
  (10000007349181,[]),
  (10000007859691,[(12249608462941,8436517)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R59 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008370201,[]),
  (10000000202041,[(17121338005621,1282943)]),
  (10000001223061,[(11949037532281,1082989),(13609934850361,4965347)]),
  (10000001733571,[]),
  (10000002784621,[]),
  (10000003295131,[(24967303943431,2964383)]),
  (10000003805641,[]),
  (10000005337171,[(13414218619651,551861),(36027493904251,5020583)]),
  (10000006358191,[]),
  (10000006868701,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R60 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008910741,[]),
  (10000000232071,[(36972044611351,127873)]),
  (10000000742581,[(23127648485791,190507),(34581682617331,15711547)]),
  (10000003355191,[(27554366521531,2702897)]),
  (10000003865701,[]),
  (10000004376211,[(19124861647741,153371)]),
  (10000005907741,[(33876694913911,522959)]),
  (10000006928761,[]),
  (10000007439271,[(24357478877581,886667),(31959717611671,915451)]),
  (10000009481311,[(10521668509201,4486751)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R61 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000802641,[]),
  (10000001313151,[]),
  (10000002364201,[(17097100642471,195497)]),
  (10000002874711,[(12056278956571,2511011)]),
  (10000004916751,[]),
  (10000005937771,[]),
  (10000006448281,[(23052772584691,1165037)]),
  (10000008490321,[]),
  (10000009000831,[]),
  (10000009511341,[(34225984354411,298223)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R62 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001343181,[]),
  (10000003925761,[(18096344868451,398303)]),
  (10000004436271,[]),
  (10000004946781,[]),
  (10000006478311,[(13373296768681,180419),(18072389186701,10334503)]),
  (10000007499331,[]),
  (10000008009841,[]),
  (10000000352191,[]),
  (10000001373211,[(13878422419711,3270629),(23356872190501,141443)]),
  (10000001883721,[(31574498567461,109547)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R63 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002484321,[(18712157345731,516907)]),
  (10000003505341,[]),
  (10000004015851,[(16889121541141,329597)]),
  (10000006057891,[]),
  (10000007078911,[(16853196952441,2235869)]),
  (10000007589421,[]),
  (10000009631461,[]),
  (10000000442281,[(17644820815471,163901)]),
  (10000000952791,[(37173866781901,759103),(38654252869081,1155403)]),
  (10000003054891,[(12646912660231,913327),(13269545461021,4722631),(13344679259761,605867)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R64 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004075911,[(17365832265631,3740609),(36289015684771,375553)]),
  (10000004586421,[(10072044184051,545477),(20412670299871,533963),(23958847864801,9224933)]),
  (10000006628461,[]),
  (10000007649481,[(11245253851681,7886639),(25304779912261,233917)]),
  (10000008159991,[(22374795064471,3775859),(28088378059591,159287)]),
  (10000000502341,[]),
  (10000001012851,[(27316770272641,5938103)]),
  (10000001523361,[(29188025278261,2833247)]),
  (10000002126271,[]),
  (10000002636781,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R65 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003147291,[(24060780467881,350249)]),
  (10000004678821,[]),
  (10000005699841,[]),
  (10000006210351,[]),
  (10000008252391,[(22892186321161,307589)]),
  (10000009273411,[]),
  (10000000084231,[(16961157207151,33799693)]),
  (10000003687831,[(30096393711541,7831699),(31422700223071,7117939)]),
  (10000004708851,[]),
  (10000005219361,[(24481254401761,588163441)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R66 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007261401,[]),
  (10000007771911,[]),
  (10000008282421,[(11659062659401,74386589),(12583685608651,197063),(18442628158111,13011059),(22992384148891,220879),(34957427048701,1972967)]),
  (10000000114261,[(37394058606061,1097221)]),
  (10000001135281,[]),
  (10000001645791,[(26496215930341,776627)]),
  (10000002216361,[(19051840221571,5458811),(28812395776321,12242579)]),
  (10000004258401,[]),
  (10000005279421,[(19382602713631,1638943)]),
  (10000005789931,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R67 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007831971,[(31886737536811,1163233)]),
  (10000008342481,[(30325786335001,98615267)]),
  (10000008852991,[]),
  (10000000684831,[]),
  (10000001705851,[]),
  (10000003267411,[(24346281263461,17306843)]),
  (10000003777921,[]),
  (10000004288431,[(22723446549961,304049)]),
  (10000005819961,[(32769805002091,439349)]),
  (10000006840981,[(37961235306151,2428379)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R68 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007351491,[]),
  (10000009393531,[(15009773182561,1659527)]),
  (10000000714861,[(20021962915111,288853)]),
  (10000001225371,[]),
  (10000002276421,[]),
  (10000002786931,[]),
  (10000004828971,[(11086806595021,2686043)]),
  (10000005849991,[(11476298667991,526387)]),
  (10000006360501,[(14448449089231,520291),(21948889576771,501419),(38363238477721,7818653)]),
  (10000008402541,[(21911644809211,8199461)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R69 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008913051,[(16721719488631,3180803)]),
  (10000009423561,[]),
  (10000001255401,[]),
  (10000002366511,[(37519429351561,527123)]),
  (10000004408551,[(24748198759441,7425233)]),
  (10000004919061,[(29825909387431,3109031)]),
  (10000005429571,[]),
  (10000006961101,[(37888022166151,256031)]),
  (10000007982121,[]),
  (10000008492631,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R70 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000834981,[(39263121691951,956477)]),
  (10000001856001,[(19654665895021,635801)]),
  (10000002426571,[(25267547279131,319901)]),
  (10000002937081,[]),
  (10000004979121,[(14754967611541,669173),(17898802035271,9734059)]),
  (10000005489631,[(12845797538731,10703729),(23510606693731,824683),(30702616438651,60418823)]),
  (10000006000141,[]),
  (10000007531671,[]),
  (10000008552691,[]),
  (10000009063201,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R71 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001405551,[(38498844888661,1948747)]),
  (10000002576721,[]),
  (10000004108251,[(15914991466531,7240853)]),
  (10000005129271,[(21774769210351,4249391)]),
  (10000005639781,[(17820351603211,592793)]),
  (10000007681821,[]),
  (10000008702841,[]),
  (10000009213351,[]),
  (10000001555701,[]),
  (10000002066211,[(36302796934561,1978201)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R72 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002162307,[(13295607635467,1007299),(20852665213537,9097883)]),
  (10000002672817,[]),
  (10000004714857,[(20693224261867,171179)]),
  (10000005735877,[(11050317268147,15197947),(18756255388027,28783427),(26116147367467,361787)]),
  (10000006246387,[(36577719428407,105367)]),
  (10000008288427,[(27402716801617,1062881)]),
  (10000008798937,[(14985843452737,3728447),(23222451612517,17945281)]),
  (10000009309447,[(24549233919367,129037),(38613716521537,20873653)]),
  (10000001141287,[]),
  (10000002732877,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R73 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003243387,[(18800803571707,163061)]),
  (10000005285427,[]),
  (10000006306447,[]),
  (10000006816957,[(10452788346157,72332851),(10896597662107,246131)]),
  (10000008858997,[]),
  (10000009369507,[]),
  (10000000180327,[(16052994727927,7128193)]),
  (10000001711857,[]),
  (10000002883027,[]),
  (10000003393537,[(15258244141297,38863439)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R74 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005435577,[]),
  (10000005946087,[(27177332462437,100927)]),
  (10000006456597,[]),
  (10000007988127,[]),
  (10000009009147,[]),
  (10000009519657,[(11447911345027,3526997)]),
  (10000001862007,[]),
  (10000002432577,[(28067391902707,5748559)]),
  (10000003453597,[(30270658107847,1821481)]),
  (10000003964107,[(26022689082547,1880941),(37878183683497,585653)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R75 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006006147,[(33564588087187,61304371)]),
  (10000006516657,[]),
  (10000007027167,[(23535070849447,799817)]),
  (10000008558697,[]),
  (10000009579717,[(13949325660427,42361769),(17429923621267,203627)]),
  (10000000390537,[(20212842790297,941989)]),
  (10000002462607,[]),
  (10000003994137,[(12664237245817,791969),(30689743454527,3032453)]),
  (10000005015157,[]),
  (10000005525667,[(11753195394097,2180221)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R76 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007567707,[]),
  (10000008588727,[(19772155273027,8835221),(32889230354137,238639)]),
  (10000009099237,[(24606423081397,5308717),(34891557270727,310049)]),
  (10000001441587,[]),
  (10000001952097,[]),
  (10000002522667,[]),
  (10000003033177,[]),
  (10000004564707,[(12147418933807,1539257)]),
  (10000005585727,[]),
  (10000006096237,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R77 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008138277,[(37619186735287,115429)]),
  (10000009159297,[]),
  (10000009669807,[(22521756577477,606323)]),
  (10000002012157,[]),
  (10000003573717,[(23180272135177,8652781),(25730892917887,3927373)]),
  (10000004594737,[(11679195528157,6496333)]),
  (10000005105247,[(28955779482787,383077)]),
  (10000007147287,[(14076932349637,31978559)]),
  (10000007657797,[]),
  (10000008168307,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R78 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000000147,[]),
  (10000001021167,[]),
  (10000001531677,[(12936534180727,4302167),(23540972465167,5075827)]),
  (10000002582727,[(32998627151647,1419389)]),
  (10000003093237,[(29384658963817,9177923)]),
  (10000003603747,[]),
  (10000005135277,[]),
  (10000006156297,[]),
  (10000006666807,[]),
  (10000008708847,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R79 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000030177,[(16060026853027,444523)]),
  (10000000540687,[(25711703898037,5373791)]),
  (10000002111487,[(10826502996697,4076257),(19319532161317,10368587),(21838609552147,1047859),(26683915097227,7063543),(38122187232517,395261)]),
  (10000003643017,[]),
  (10000004664037,[(33511636137367,11701211)]),
  (10000005174547,[(19596500172637,103613),(25807182580567,6914569)]),
  (10000007216587,[]),
  (10000008237607,[]),
  (10000008748117,[(22078305228367,1130963)]),
  (10000001090467,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R80 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001600977,[]),
  (10000003222597,[]),
  (10000004243617,[]),
  (10000004754127,[(11953629016717,4885549),(26688719086417,1378231)]),
  (10000006796167,[]),
  (10000007306677,[]),
  (10000007817187,[]),
  (10000009348717,[(11892564363067,2335211)]),
  (10000000670047,[(25407958235047,6645047)]),
  (10000001180557,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R81 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003793167,[(14021698960657,4672751)]),
  (10000004814187,[]),
  (10000005324697,[]),
  (10000007366737,[]),
  (10000007877247,[]),
  (10000008387757,[(19266616928947,6317669),(29644906941037,163469),(36229376602807,48974507)]),
  (10000000219597,[(10610421110677,1108207),(12656793809047,4600753)]),
  (10000001240617,[(12471841141147,169319)]),
  (10000001751127,[]),
  (10000003943317,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R82 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004453827,[(30222383750947,655649),(30292483410577,593449)]),
  (10000004964337,[(11001701650327,43313131),(36701660785177,522337)]),
  (10000006495867,[]),
  (10000007516887,[(29636894126227,192547)]),
  (10000008027397,[(20183809555297,192889),(35471102976697,3453787)]),
  (10000000369747,[]),
  (10000001390767,[(36961220916007,126733)]),
  (10000001901277,[]),
  (10000002471847,[(39134282346547,202361)]),
  (10000004513887,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R83 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005024397,[]),
  (10000005534907,[]),
  (10000007066437,[(11114026162627,115781),(20536916109097,8818063)]),
  (10000008087457,[]),
  (10000008597967,[(29327281102507,4502873)]),
  (10000000940317,[]),
  (10000001961337,[(11111237246497,1741319)]),
  (10000002501877,[]),
  (10000003522897,[(18464544697987,137147),(22755018275377,541217),(25382072615287,5767589),(35250023137717,3957389)]),
  (10000004033407,[(38202434689807,198409)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R84 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006075447,[]),
  (10000007096467,[(12742691440867,2543249)]),
  (10000007606977,[(16890386091967,2126213)]),
  (10000009649017,[(38380584811957,8290901)]),
  (10000000459837,[(30765087112147,474619)]),
  (10000000970347,[]),
  (10000003072447,[(29970316525537,2524339)]),
  (10000004093467,[]),
  (10000004603977,[]),
  (10000006646017,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R85 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007667037,[(33582951261247,1439549)]),
  (10000008177547,[(11494943799727,19800491),(29925800053537,8529023)]),
  (10000000519897,[]),
  (10000001030407,[(16120553918857,896069)]),
  (10000001540917,[]),
  (10000003102477,[]),
  (10000003612987,[(31436056621357,13502693)]),
  (10000005655027,[(35395219929457,38401751),(35853481783507,298841)]),
  (10000006165537,[(10594383769357,897607)]),
  (10000006676047,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R86 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008207577,[(28880988275527,1986437)]),
  (10000009228597,[]),
  (10000000039417,[]),
  (10000002081457,[]),
  (10000002215437,[(29272500570547,101789),(31960575660247,190097)]),
  (10000002725947,[(23232843607207,756703)]),
  (10000004257477,[]),
  (10000005278497,[(11809220556367,2140517),(31484944724467,362357)]),
  (10000005789007,[]),
  (10000007831047,[(11580999102907,418927),(24681807803887,191677)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R87 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008852067,[]),
  (10000009362577,[]),
  (10000001704927,[]),
  (10000002275497,[]),
  (10000002786007,[]),
  (10000003296517,[(35537124035647,154949231)]),
  (10000004828047,[(13114458890767,191339),(19986718354837,304193),(35794080054967,9389251)]),
  (10000005849067,[(35370485913997,292973)]),
  (10000006359577,[(22995806216617,8665817),(39759120864697,369169)]),
  (10000008401617,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R88 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009422637,[(25087091542747,6952097)]),
  (10000000233457,[]),
  (10000003837057,[(20532237629137,247007)]),
  (10000004858077,[(32023199501527,1079077)]),
  (10000005368587,[(29491018340017,22490681)]),
  (10000007410627,[(30642645176377,394363)]),
  (10000007921137,[(23114978169517,4243903)]),
  (10000008431647,[(11117655211897,445871)]),
  (10000000263487,[(16954134810847,534607)]),
  (10000001284507,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R89 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001795017,[]),
  (10000002365587,[(35214307721827,4261333)]),
  (10000004407627,[]),
  (10000005428647,[]),
  (10000005939157,[]),
  (10000007981197,[]),
  (10000008491707,[]),
  (10000009002217,[(22026829227637,172871)]),
  (10000000834057,[]),
  (10000001855077,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R90 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003416637,[]),
  (10000003927147,[]),
  (10000004437657,[]),
  (10000005969187,[]),
  (10000006990207,[(28672870509517,21233851)]),
  (10000007500717,[]),
  (10000009542757,[]),
  (10000000864087,[]),
  (10000001374597,[]),
  (10000002425647,[(20334449838937,3754963)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R91 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002936157,[]),
  (10000004978197,[(13411288954297,1009859),(14100772018567,3297367),(18921411251977,1336031)]),
  (10000005999217,[]),
  (10000006509727,[]),
  (10000008551767,[]),
  (10000009062277,[]),
  (10000009572787,[]),
  (10000001404627,[(20100327400387,1254793)]),
  (10000002515737,[(32480489044237,292343)]),
  (10000004557777,[(12569927723587,523907),(13425808969807,102407)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R92 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005068287,[]),
  (10000005578797,[]),
  (10000007110327,[(17007916739047,138197),(27457208481937,108799)]),
  (10000008131347,[]),
  (10000008641857,[(37935329235037,798641)]),
  (10000000984207,[]),
  (10000002005227,[]),
  (10000002575797,[]),
  (10000003086307,[(27728136198997,282913)]),
  (10000005128347,[(16545423838177,7488137)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R93 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005638857,[(23934269902777,2196829)]),
  (10000006149367,[]),
  (10000007680897,[(19974480198907,826039)]),
  (10000008701917,[]),
  (10000009212427,[(13572104349037,82515023)]),
  (10000001554777,[]),
  (10000003178707,[]),
  (10000004199727,[]),
  (10000004710237,[(11077843962727,1049003953),(24076514928007,185161)]),
  (10000006752277,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R94 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007262787,[(27012497247277,416401)]),
  (10000007773297,[(15764077654867,1476089),(35981607106987,16056317)]),
  (10000009304827,[(32025172985347,1082083)]),
  (10000000626157,[(34124623408417,935827)]),
  (10000001136667,[]),
  (10000002187717,[]),
  (10000002698227,[]),
  (10000003208737,[]),
  (10000004740267,[]),
  (10000005761287,[(24925927532047,215273)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R95 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006271797,[]),
  (10000008313837,[]),
  (10000009334857,[]),
  (10000000145677,[]),
  (10000002758287,[(22047987707287,31674953),(30487949867917,7555211)]),
  (10000003268797,[(16956310546717,22218281),(20408556313687,6371129)]),
  (10000003779307,[]),
  (10000005310837,[(26185490026237,10053649)]),
  (10000006331857,[(27795717184777,1063241),(29251058672377,1189163),(29376504763147,11292797)]),
  (10000006842367,[(32674167081097,1006063)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R96 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008884407,[]),
  (10000000205737,[(17578804488787,423019)]),
  (10000000716247,[(23372827523587,946753),(38410266630277,428759)]),
  (10000002277807,[(38406650207467,871439)]),
  (10000004319847,[]),
  (10000005340867,[(11884897600117,355633),(16839489552427,1605697)]),
  (10000005851377,[]),
  (10000007893417,[]),
  (10000008403927,[(11914989101557,185327),(32790788015527,116027)]),
  (10000008914437,[(16970555337277,5545399)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R97 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000746277,[(13146909971737,12469493)]),
  (10000001767297,[(28877412349327,15697769)]),
  (10000003328857,[(20897527446337,1092107),(34073140156597,1795271),(38150783136007,653623)]),
  (10000003839367,[(10054719790657,6083071),(16613203982917,9128177),(29474750430667,360197),(35987102897287,383489),(36009693475297,798691)]),
  (10000004349877,[]),
  (10000005881407,[(26664015103267,25274671)]),
  (10000006902427,[]),
  (10000007412937,[(33518933053147,544001)]),
  (10000009454977,[(10986661921777,914219)]),
  (10000000776307,[(36242250179677,777643)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R98 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001286817,[]),
  (10000002908437,[]),
  (10000003418947,[(26915612899717,458027)]),
  (10000005460987,[]),
  (10000006482007,[]),
  (10000006992517,[]),
  (10000009034557,[]),
  (10000009545067,[]),
  (10000000355887,[]),
  (10000001887417,[(26618538962557,3383621)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R99 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002457987,[]),
  (10000003479007,[]),
  (10000003989517,[]),
  (10000006031557,[(22244826789727,467017),(28397514751147,516151)]),
  (10000007052577,[(34848857188687,6870713)]),
  (10000007563087,[]),
  (10000009605127,[]),
  (10000000415947,[]),
  (10000000926457,[]),
  (10000002608137,[(10412840813917,2970719),(11965479891907,375163)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R100 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003629157,[]),
  (10000004139667,[(24474191947747,4383461),(30441868022107,204511)]),
  (10000006181707,[]),
  (10000006692217,[]),
  (10000007202727,[(15640667928427,433399)]),
  (10000008734257,[(14058601522507,2995121)]),
  (10000000055587,[(22123273998367,40222253)]),
  (10000000566097,[(19575165945877,70711481)]),
  (10000003661497,[(39857628218257,610783)]),
  (10000004682517,[(28721250255547,2027723)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R101 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005193027,[(35381106418507,141709)]),
  (10000007235067,[]),
  (10000007745577,[]),
  (10000008256087,[(21521523130957,133403)]),
  (10000000087927,[(28220470065637,3014701)]),
  (10000001108947,[(35200542605077,2833613)]),
  (10000001619457,[(28650594650527,244781)]),
  (10000002670507,[]),
  (10000003181017,[]),
  (10000003691527,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R102 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005223057,[]),
  (10000006244077,[]),
  (10000006754587,[]),
  (10000008796627,[(24317129524537,2334301)]),
  (10000000117957,[]),
  (10000000628467,[]),
  (10000002190027,[]),
  (10000004232067,[]),
  (10000005253087,[(26923801272217,688999),(32549262583687,138283)]),
  (10000005763597,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R103 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007805637,[(14407692436987,4347737),(17406060609787,3956999),(19040497173547,120501079)]),
  (10000008316147,[(24846770916817,8432509)]),
  (10000008826657,[]),
  (10000000658497,[(34287733427797,25073549)]),
  (10000001679517,[(31785195029437,238591)]),
  (10000003811647,[]),
  (10000004322157,[]),
  (10000004832667,[]),
  (10000006364197,[]),
  (10000007385217,[(27008287704247,2840771)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R104 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007895727,[]),
  (10000000238077,[(16432834646077,194917)]),
  (10000001259097,[]),
  (10000001769607,[(39036343874377,5905187)]),
  (10000002340177,[]),
  (10000004382217,[(30355647720247,271939)]),
  (10000004892727,[(35150525087527,2869567)]),
  (10000005403237,[(31336568691277,110807)]),
  (10000006934767,[]),
  (10000007955787,[(14495251688767,3872807),(30905837109997,2708891)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R105 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008466297,[]),
  (10000000808647,[(26660013758227,26876041),(38491210635727,1437263)]),
  (10000001829667,[]),
  (10000003511347,[]),
  (10000004532367,[(39096203424127,9608021)]),
  (10000005042877,[]),
  (10000007084917,[(14126817792937,137593)]),
  (10000008105937,[(14325322969807,678383),(25983137888557,5708609)]),
  (10000008616447,[]),
  (10000000958797,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R106 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001469307,[]),
  (10000001979817,[]),
  (10000002550387,[(19422659704297,14280451)]),
  (10000004081917,[(31870030920577,6905491)]),
  (10000005102937,[]),
  (10000005613447,[]),
  (10000007655487,[]),
  (10000008676507,[(33479776668187,1093363)]),
  (10000009187017,[(13584510227137,488143),(28563324407467,25856771)]),
  (10000001529367,[(10730882870557,268207)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R107 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002039877,[]),
  (10000003090927,[]),
  (10000004111947,[(29477971000327,58082513)]),
  (10000004622457,[]),
  (10000006664497,[]),
  (10000007175007,[]),
  (10000007685517,[(12330784994377,1797773)]),
  (10000009217047,[]),
  (10000000538377,[]),
  (10000001048887,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R108 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002679537,[]),
  (10000003190047,[]),
  (10000005232087,[(18160189534357,1046579),(32786429682877,1789499)]),
  (10000005742597,[(15641617037917,776947)]),
  (10000006253107,[(13165975369417,175962607),(25840075307917,1593239)]),
  (10000007784637,[(12543247103257,143519),(25663096295707,9836821)]),
  (10000008805657,[(35481346627597,4911743)]),
  (10000009316167,[]),
  (10000001658517,[(10055920371367,277637)]),
  (10000002229087,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R109 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003250107,[]),
  (10000003760617,[]),
  (10000005802657,[(17554832452027,2296117),(22395181455517,683819),(37142531933377,252277)]),
  (10000006313167,[(12756522415507,153719)]),
  (10000006823677,[]),
  (10000008355207,[(37851785518417,4419791)]),
  (10000009376227,[]),
  (10000000187047,[(23387395928767,1145021)]),
  (10000002259117,[(36938078324017,6070373)]),
  (10000003790647,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R110 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004811667,[]),
  (10000005322177,[]),
  (10000007364217,[(23771617526527,112247)]),
  (10000008385237,[(15253360489237,265997647)]),
  (10000008895747,[]),
  (10000001238097,[]),
  (10000001748607,[]),
  (10000002319177,[]),
  (10000002829687,[]),
  (10000004361217,[(23026232145787,3955579)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R111 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005382237,[]),
  (10000005892747,[]),
  (10000007934787,[(12836400984277,962503),(17456208136237,288803)]),
  (10000008955807,[]),
  (10000009466317,[(26280842134417,16967747)]),
  (10000001808667,[(10113536680117,124199),(21396119091217,159059),(27055539017377,258319)]),
  (10000003370227,[]),
  (10000004391247,[(22337505687367,2375221)]),
  (10000004901757,[(18311601364927,190297),(23828736538477,117841)]),
  (10000006943797,[(28384227088087,705829)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R112 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007454307,[(27370512996697,5724793)]),
  (10000007964817,[(26011150452157,196853),(36991024937737,147811)]),
  (10000009496347,[(10142284549267,16329959),(29061219504187,697127),(30676644675547,38830679)]),
  (10000000817677,[(22668407038147,188927),(36579421145137,10499683)]),
  (10000001328187,[(28054364114647,5295877)]),
  (10000002379237,[(34011497677027,102259)]),
  (10000002889747,[(39181190465287,14692597)]),
  (10000003400257,[]),
  (10000004931787,[(12037211423107,45072877)]),
  (10000005952807,[(10052811065167,101741)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R113 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006463317,[(11906354436847,337511),(35527786400977,93913837)]),
  (10000008505357,[]),
  (10000009526377,[(19242921724897,486491)]),
  (10000000337197,[]),
  (10000002469327,[(19292460684367,2310481)]),
  (10000004511367,[(22985745789877,8915867)]),
  (10000005532387,[]),
  (10000006042897,[(12036582054367,16277119)]),
  (10000008084937,[(14986909704637,1678181)]),
  (10000008595447,[(20387115625747,72600809)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R114 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009105957,[(35790194757187,128879)]),
  (10000000937797,[(11594484478447,3629257),(21693006331867,5385671),(25928531165407,7005863),(30912018494227,404321)]),
  (10000001958817,[(16261539841417,280957),(37818480086257,228841)]),
  (10000002529387,[(20160970987027,231631)]),
  (10000003039897,[]),
  (10000005081937,[(13136652035377,169489)]),
  (10000006102957,[(13771720859767,7394171)]),
  (10000006613467,[]),
  (10000008655507,[(31088075585437,914777),(34736468483587,133351)]),
  (10000009166017,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R115 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009676527,[]),
  (10000001508367,[(12785500284427,955939)]),
  (10000003132297,[(29462693008927,8095963)]),
  (10000004153317,[]),
  (10000004663827,[(23136304530517,721631)]),
  (10000006705867,[]),
  (10000007726887,[(10153291927957,466637)]),
  (10000008237397,[]),
  (10000000579747,[(25104396646507,25101653)]),
  (10000001090257,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R116 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001600767,[(19388147257657,6570943)]),
  (10000002141307,[]),
  (10000003162327,[(24631364747167,6239131)]),
  (10000003672837,[]),
  (10000005714877,[]),
  (10000006225387,[(23114763080587,5126959)]),
  (10000006735897,[(19795694567827,437677),(25867962399457,5735693)]),
  (10000008267427,[(35100613857487,23474083)]),
  (10000009288447,[]),
  (10000000099267,[(36054482903617,47948083)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R117 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002711877,[(21007948100317,1979323)]),
  (10000003732897,[(34264078958287,180307)]),
  (10000004243407,[]),
  (10000006285447,[]),
  (10000006795957,[(32195506732567,3285427)]),
  (10000007306467,[(16923034947997,244589),(30244754088727,341681)]),
  (10000008837997,[(25694999629477,1367893)]),
  (10000000159327,[(33292137347647,145931)]),
  (10000000669837,[]),
  (10000002231397,[(13115804551027,2277731)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R118 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002741907,[]),
  (10000004273437,[(29085870893257,2311471),(33094335683587,52904249)]),
  (10000005294457,[]),
  (10000005804967,[]),
  (10000007847007,[(21267177450697,579499)]),
  (10000008868027,[]),
  (10000009378537,[]),
  (10000001720887,[]),
  (10000003282447,[(29583619194307,5455369)]),
  (10000004303467,[(11846243298067,1610533)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R119 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004813977,[(12166576070827,264743)]),
  (10000006856017,[(33530834015857,706547)]),
  (10000007366527,[(29480408877097,1337671)]),
  (10000007877037,[(21658501774087,774791)]),
  (10000009408567,[(32274222329527,6664417),(34096997774017,470579)]),
  (10000000729897,[]),
  (10000001240407,[]),
  (10000002862027,[]),
  (10000003372537,[]),
  (10000003883047,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R120 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005414577,[]),
  (10000006435597,[]),
  (10000006946107,[]),
  (10000008988147,[]),
  (10000000309477,[]),
  (10000000819987,[(38572775340277,12093451)]),
  (10000003432597,[(20960245745617,205319)]),
  (10000003943107,[]),
  (10000004453617,[]),
  (10000005985147,[(21244876001527,1339381)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R121 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007006167,[(13539540283447,1062203)]),
  (10000007516677,[]),
  (10000009558717,[]),
  (10000000880047,[(12404272740037,326999),(16572607820947,111119)]),
  (10000001390557,[]),
  (10000002561727,[(22623916304167,141767)]),
  (10000003582747,[]),
  (10000004093257,[(32169489461287,2104087),(38537675435437,4723361)]),
  (10000006135297,[(10891359147847,391067)]),
  (10000007156317,[(22247029744117,24386287)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R122 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007666827,[]),
  (10000000009177,[]),
  (10000000519687,[(26917433542177,115777)]),
  (10000001030197,[]),
  (10000002624097,[]),
  (10000003645117,[(29475535911307,635533)]),
  (10000004155627,[(21572035016017,369637),(31307613869017,1248017)]),
  (10000006197667,[(39610327458187,4421633)]),
  (10000006708177,[]),
  (10000007218687,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R123 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008750217,[]),
  (10000000071547,[(10365823879897,3769067),(29197500423577,2490329)]),
  (10000000582057,[]),
  (10000002143617,[]),
  (10000002654127,[(14487535133557,14136487),(22476636303607,6281711)]),
  (10000004185657,[(21012168939247,90145691)]),
  (10000005206677,[]),
  (10000005717187,[(34853172215347,275573)]),
  (10000007759227,[(12865732671277,866683),(15814399632517,57528521)]),
  (10000008780247,[(19336038002767,5437151)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R124 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009290757,[]),
  (10000001633107,[(31680564426997,170351)]),
  (10000003765237,[(12684295975837,293093)]),
  (10000004786257,[(24903384477457,165293)]),
  (10000005296767,[]),
  (10000007338807,[(29044669675507,1682251)]),
  (10000007849317,[(25527775985197,356287),(29154994460077,270167)]),
  (10000008359827,[(26849679347977,35209231)]),
  (10000000191667,[]),
  (10000001212687,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R125 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001723197,[]),
  (10000002293767,[]),
  (10000004335807,[(36051519035017,3540521)]),
  (10000005356827,[(21549600834247,2156711)]),
  (10000005867337,[(30834028216477,158647),(38715220335277,319237)]),
  (10000007909377,[(35829293010997,13206253)]),
  (10000008419887,[(22780824347767,277331),(35623495198777,961789),(39433320037597,2309123)]),
  (10000008930397,[(13793858379787,3223309),(31515250207927,149971)]),
  (10000000762237,[]),
  (10000001783257,[(37742938724977,152003)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R126 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002443917,[]),
  (10000004485957,[]),
  (10000004996467,[]),
  (10000005506977,[]),
  (10000007038507,[(36239831519377,3712459)]),
  (10000008059527,[(36824297061037,1236239)]),
  (10000008570037,[]),
  (10000000912387,[]),
  (10000001933407,[]),
  (10000002503977,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R127 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003014487,[]),
  (10000005056527,[]),
  (10000005567037,[(15640094011027,110233),(31182906366097,4098161)]),
  (10000006077547,[]),
  (10000007609077,[(10538505298807,707671)]),
  (10000008630097,[(11688627662197,897829)]),
  (10000009140607,[(25961043029407,179453),(39884957724097,18573409)]),
  (10000001482957,[(33244037908567,575009)]),
  (10000003044517,[]),
  (10000004065537,[(21214591649737,5537131)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R128 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004576047,[]),
  (10000006618087,[]),
  (10000007639107,[(11897994479857,6563507)]),
  (10000008149617,[]),
  (10000000491967,[]),
  (10000001002477,[]),
  (10000001512987,[(22997372719807,1468499)]),
  (10000003615087,[]),
  (10000004636107,[(12117689455357,939469),(34540821716887,1468391)]),
  (10000005146617,[(15441967722667,3848497)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R129 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007188657,[]),
  (10000008209677,[(14916684073777,300221)]),
  (10000008720187,[]),
  (10000001062537,[(27230365483807,365489),(31268239734217,137941483)]),
  (10000001573047,[(15683884117387,408677),(39208775066947,1423967)]),
  (10000002083557,[]),
  (10000002115897,[]),
  (10000002626407,[(34634518712587,1690933)]),
  (10000003136917,[]),
  (10000004668447,[(25256957459527,29092331)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R130 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005689467,[]),
  (10000006199977,[]),
  (10000008242017,[(13262974258327,6387259)]),
  (10000009263037,[(15119049759607,109541),(17877971385067,267587)]),
  (10000000073857,[]),
  (10000002686467,[]),
  (10000003196977,[]),
  (10000003707487,[]),
  (10000005239017,[(20758794690427,16526519)]),
  (10000006260037,[(18273385944607,1124833),(36447966688927,324217)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R131 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006770547,[]),
  (10000008812587,[]),
  (10000000133917,[(39138770965087,22439863),(39841465007137,113809)]),
  (10000000644427,[(10282785406687,112111)]),
  (10000002836617,[(27475332928837,343061)]),
  (10000003347127,[]),
  (10000005389167,[]),
  (10000006410187,[(11725125375757,3474533),(12117526334707,50874281),(13763942015617,508213),(30155700338557,876079)]),
  (10000006920697,[(14825709392287,1820431),(15419252822767,8502827)]),
  (10000008962737,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R132 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009473247,[]),
  (10000000284067,[(14536331903887,1104101),(16425540525187,605051),(30646954411867,337411)]),
  (10000001815597,[(29760423676777,4803913)]),
  (10000002386167,[(18514768556077,616243),(35472203100127,138449)]),
  (10000003407187,[]),
  (10000003917697,[]),
  (10000005959737,[]),
  (10000006980757,[]),
  (10000007491267,[(29665905873397,24326101)]),
  (10000009533307,[(10594455034957,3424397)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R133 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000344127,[(22266878197357,2447293)]),
  (10000000854637,[(21897824902747,3332383)]),
  (10000002416197,[]),
  (10000002926707,[(11247916543657,8603509)]),
  (10000004968747,[]),
  (10000005479257,[(35504651656267,8542663)]),
  (10000005989767,[(15634963297747,1526467),(17963432080387,4273427)]),
  (10000007521297,[(30646874351887,7614493)]),
  (10000008542317,[]),
  (10000009052827,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R134 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001395177,[(32125498669057,119797)]),
  (10000002986767,[]),
  (10000003497277,[(22695471852847,1143817)]),
  (10000005539317,[(11900019615277,122203)]),
  (10000006049827,[]),
  (10000006560337,[(23696676917707,968333),(30218632077427,8760247)]),
  (10000008091867,[]),
  (10000009112887,[(22567431860767,363989)]),
  (10000009623397,[]),
  (10000001965747,[(11827598156167,126257),(15783209335687,497111),(32971787492437,4538939)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R135 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003527307,[]),
  (10000004548327,[(10493825465917,842551)]),
  (10000005058837,[]),
  (10000007100877,[]),
  (10000008121897,[]),
  (10000008632407,[(17868697850797,302663)]),
  (10000000974757,[]),
  (10000001485267,[]),
  (10000001995777,[]),
  (10000002536317,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R136 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003557337,[(12289130397337,4001561)]),
  (10000004067847,[(11540023849147,5029643)]),
  (10000006109887,[]),
  (10000006620397,[]),
  (10000007130907,[(23564005128457,1721543),(36375976460617,606967),(39543672121747,2590507)]),
  (10000008662437,[(27648594617437,17970583)]),
  (10000009683457,[(25146114417217,268537)]),
  (10000000494277,[(20846387846077,18226381),(27739162154497,4868251)]),
  (10000003176187,[]),
  (10000004197207,[(18111466956607,8240741)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R137 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004707717,[(25592333980237,130817),(27708185558077,8118043),(38443977044497,130027)]),
  (10000006749757,[]),
  (10000007770777,[(30732969049807,108929)]),
  (10000008281287,[]),
  (10000000623637,[(35045686568917,12078923),(35320973470807,180337)]),
  (10000001134147,[]),
  (10000001644657,[]),
  (10000002215227,[(16458628098937,1308737),(30865034473297,254383)]),
  (10000003746757,[(10331054166457,7170671),(15041902608757,1653023)]),
  (10000004767777,[(22001673697027,1736197)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R138 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005278287,[]),
  (10000007320327,[]),
  (10000008341347,[(27201254293237,8048731),(29172076106197,478877857)]),
  (10000008851857,[]),
  (10000001194207,[]),
  (10000001704717,[(39059399972617,174631)]),
  (10000003896907,[]),
  (10000004917927,[]),
  (10000005428437,[(19200927668947,20482223),(38980322123767,8283733)]),
  (10000007470477,[(19972064765677,258677)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R139 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007980987,[]),
  (10000008491497,[]),
  (10000000323337,[]),
  (10000001344357,[]),
  (10000001854867,[(34660794401257,294223)]),
  (10000002425437,[]),
  (10000004467477,[(38844632199397,406253)]),
  (10000005488497,[(19866801747817,2408069)]),
  (10000005999007,[]),
  (10000008041047,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R140 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008551557,[]),
  (10000009062067,[]),
  (10000000893907,[]),
  (10000001914927,[]),
  (10000003476487,[]),
  (10000003986997,[]),
  (10000004497507,[]),
  (10000006029037,[(15648184014487,5863939),(28266180946027,2004833)]),
  (10000007050057,[]),
  (10000007560567,[(25091124751717,208367)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R141 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009602607,[]),
  (10000000923937,[]),
  (10000001434447,[(20824060099867,8167051)]),
  (10000004047057,[(21939847152247,2480339)]),
  (10000004557567,[(23638127586097,333679),(39065377834507,539947),(39707245120567,389579)]),
  (10000005068077,[(17312048476747,676037)]),
  (10000006599607,[]),
  (10000007620627,[(13956714865117,791257)]),
  (10000008131137,[(18880404115597,763159),(31934537908297,823451)]),
  (10000000473487,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R142 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001494507,[(29698539333487,139123)]),
  (10000002005017,[(33346845444937,115123)]),
  (10000003056067,[(19271500241017,1540073),(39833038898677,4383017)]),
  (10000003566577,[(12280914769147,12695849),(19033945643737,181193)]),
  (10000005608617,[(17515577612557,20872097)]),
  (10000006629637,[(21993498720217,2624977)]),
  (10000007140147,[]),
  (10000009182187,[]),
  (10000009692697,[(32143141002997,67729423)]),
  (10000000503517,[(37495663248067,1044187)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R143 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002035047,[(15347538128947,1399913)]),
  (10000002575587,[]),
  (10000004617627,[(29572776276067,138197)]),
  (10000005128137,[]),
  (10000005638647,[]),
  (10000007170177,[(30897397594087,280979)]),
  (10000008191197,[(11579234119477,2398633)]),
  (10000008701707,[]),
  (10000001044057,[]),
  (10000002065077,[(38602544933977,867121)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R144 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002114973,[(23351179214233,9848467),(26233781586883,1042331),(26456564066803,1795921)]),
  (10000003135993,[]),
  (10000003646503,[]),
  (10000005688543,[(11866895323153,4361263),(36848718509473,1203193)]),
  (10000006199053,[(18454663390033,760729)]),
  (10000006709563,[]),
  (10000008241093,[(16257656548003,295187)]),
  (10000009262113,[]),
  (10000000072933,[(19572818127733,353611),(33428873791183,6938731)]),
  (10000002145003,[(26387007619843,696653)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R145 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003676533,[(39816608244283,486677)]),
  (10000004697553,[]),
  (10000005208063,[]),
  (10000007250103,[]),
  (10000008271123,[]),
  (10000008781633,[(25381088505643,2348251)]),
  (10000001123983,[(20058094669483,1805381),(26439724413973,252881)]),
  (10000001634493,[]),
  (10000002685543,[(25815386029303,323647)]),
  (10000003706563,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R146 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004217073,[]),
  (10000006259113,[]),
  (10000006769623,[]),
  (10000007280133,[]),
  (10000008811663,[(12141836159323,3780017),(24495739631233,8174983),(32377329437323,613651)]),
  (10000000132993,[]),
  (10000000643503,[]),
  (10000002265123,[(39102952141123,971569)]),
  (10000002775633,[]),
  (10000003286143,[(33128283611293,396437)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R147 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004817673,[]),
  (10000005838693,[]),
  (10000006349203,[(14378756805283,5876401),(25077349980553,487651),(25729227346693,2912081),(36090358607173,430883)]),
  (10000008391243,[(31505336585593,332039)]),
  (10000009412263,[]),
  (10000000223083,[]),
  (10000002835693,[]),
  (10000003346203,[]),
  (10000003856713,[]),
  (10000005388243,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R148 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006409263,[]),
  (10000006919773,[]),
  (10000008961813,[]),
  (10000000283143,[(28667189483803,131111)]),
  (10000000793653,[]),
  (10000002985843,[]),
  (10000003496353,[]),
  (10000005538393,[(15603128463793,8309659),(17140800920113,3202777)]),
  (10000006559413,[]),
  (10000007069923,[(21503170131313,7153589)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R149 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009111963,[(22955380661083,513319)]),
  (10000009622473,[(10266372809563,154073)]),
  (10000000433293,[]),
  (10000001964823,[(30320648821333,105619)]),
  (10000002535393,[(11970785549593,587947),(17897208842383,1531847)]),
  (10000003556413,[(11172317789503,311183),(38888202295813,293639)]),
  (10000004066923,[(38861043674323,119813)]),
  (10000006108963,[]),
  (10000007129983,[]),
  (10000007640493,[(16565495008933,4260173)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R150 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009682533,[]),
  (10000000493353,[]),
  (10000001003863,[(28950295056553,472847),(34844845168003,11007977)]),
  (10000002565423,[]),
  (10000003075933,[]),
  (10000005117973,[]),
  (10000005628483,[]),
  (10000006138993,[]),
  (10000007670523,[(38878729812793,131676971)]),
  (10000008691543,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R151 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009202053,[]),
  (10000001544403,[(24843311055433,462499)]),
  (10000003168333,[(26317723757503,280547)]),
  (10000004189353,[]),
  (10000004699863,[]),
  (10000006741903,[(10657577826073,480967),(23269017767173,218591),(27099270153133,4618993),(39874935545623,201403)]),
  (10000007252413,[]),
  (10000007762923,[(11705998939813,331183),(20692635628843,146777)]),
  (10000009294453,[(17640503605903,278687)]),
  (10000000615783,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R152 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001126293,[(21374294106343,154789),(37727583458743,962267)]),
  (10000003738903,[]),
  (10000004759923,[(14960542622203,1049663)]),
  (10000005270433,[]),
  (10000007312473,[]),
  (10000007822983,[(22194836378893,299777)]),
  (10000008333493,[(30077959246513,1384247)]),
  (10000000165333,[]),
  (10000001186353,[]),
  (10000001696863,[(15139547338093,13278823)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R153 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003889053,[]),
  (10000004399563,[(29135417035903,1985471)]),
  (10000004910073,[]),
  (10000006441603,[(15296221475713,2019133),(17474412961183,434939)]),
  (10000007462623,[(34882214832643,6278579)]),
  (10000007973133,[]),
  (10000000315483,[]),
  (10000001336503,[(30936103223203,1110713)]),
  (10000001847013,[]),
  (10000002417583,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R154 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004459623,[]),
  (10000004970133,[(30687183712363,663661)]),
  (10000005480643,[]),
  (10000007012173,[]),
  (10000008033193,[(18621228300853,186727),(20006421630373,681019)]),
  (10000008543703,[(23922536182723,16388587)]),
  (10000000886053,[(28769968001953,1717993),(37525063390993,5300641)]),
  (10000001907073,[]),
  (10000002447613,[(32843082787693,1157437)]),
  (10000003468633,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R155 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003979143,[(15990522823453,2947673)]),
  (10000006021183,[]),
  (10000007042203,[(10692002326183,1065643)]),
  (10000007552713,[]),
  (10000009594753,[(18463794194023,725057),(22163440254133,7989851),(23207165696893,104173)]),
  (10000000405573,[]),
  (10000000916083,[(25136832746203,6487181)]),
  (10000003018183,[]),
  (10000004039203,[]),
  (10000004549713,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R156 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006591753,[]),
  (10000007612773,[(12095179451533,5613667)]),
  (10000008123283,[]),
  (10000000465633,[]),
  (10000000976143,[(12921712498873,9125023),(14163466812673,578371),(23381741798593,10952059),(23418270831133,137777),(33424606830793,225509)]),
  (10000001486653,[(13608916646503,1556263),(17479762235113,102253),(25972500409033,1656877)]),
  (10000003048213,[(13579809438373,12211057)]),
  (10000003558723,[(22165112264473,724733),(32108293582543,983993)]),
  (10000005600763,[]),
  (10000006111273,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R157 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006621783,[]),
  (10000008153313,[(23111476813603,11555123)]),
  (10000009174333,[]),
  (10000009684843,[(11686291091653,828127),(25039650621163,186013),(37328876560153,239831)]),
  (10000002027193,[]),
  (10000003588753,[(31863929322403,1529249),(31884754556833,183487)]),
  (10000004609773,[(19168229195293,1049281)]),
  (10000005120283,[]),
  (10000007162323,[(23199597506263,8045657)]),
  (10000008183343,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R158 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008693853,[]),
  (10000001036203,[(22318568537443,1067987)]),
  (10000001546713,[]),
  (10000002057223,[(12317267697913,681979),(28820378462053,331711)]),
  (10000002239713,[(38072466749803,4472509)]),
  (10000002750223,[]),
  (10000004792263,[(35994979998463,898873)]),
  (10000005813283,[(28380433378783,320143),(30985430623633,128981)]),
  (10000006323793,[]),
  (10000008365833,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R159 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008876343,[(20774327531443,12271073)]),
  (10000009386853,[(23219542293433,3892697)]),
  (10000001218693,[]),
  (10000002810283,[]),
  (10000003320793,[]),
  (10000005362833,[]),
  (10000006383853,[(29980388115163,128833)]),
  (10000006894363,[]),
  (10000008936403,[]),
  (10000009446913,[(34073941649233,688573)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R160 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000257733,[]),
  (10000001789263,[(29873221345453,5322271)]),
  (10000002329803,[]),
  (10000004371843,[(13263183781333,3418133),(38455228349023,33462599)]),
  (10000004882353,[]),
  (10000005392863,[(34964019948343,1764457),(36939410315293,5846293)]),
  (10000006924393,[]),
  (10000007945413,[]),
  (10000008455923,[(12000424023073,488861),(29581975420483,115603)]),
  (10000000798273,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R161 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001819293,[]),
  (10000002389863,[(30751907163463,43589011)]),
  (10000002900373,[(21362326462963,15180661)]),
  (10000004942413,[]),
  (10000005452923,[(36012653494303,1600877)]),
  (10000005963433,[]),
  (10000007494963,[(10870835963473,25651699)]),
  (10000008515983,[]),
  (10000009026493,[]),
  (10000001368843,[(25262036797483,2325529)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R162 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002930403,[]),
  (10000003951423,[]),
  (10000004461933,[(13200950660383,482501)]),
  (10000006503973,[(33202343962273,3720877),(38404889090053,237019)]),
  (10000007524993,[]),
  (10000008035503,[(18709631277823,4315063),(35587751456743,930977)]),
  (10000000377853,[(39438646825063,3951001)]),
  (10000000888363,[(28945270501633,2826413),(34199340382693,148139)]),
  (10000001398873,[]),
  (10000002960433,[(11881965913303,1599151),(22338532423693,831553),(29188889987743,34031381),(34967829494083,2817499),(36283951331113,11028679)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R163 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003470943,[(23701349078893,10684781)]),
  (10000005512983,[]),
  (10000006023493,[(14708022156313,707671),(14746161337393,146309)]),
  (10000006534003,[(38026436315353,435041)]),
  (10000008065533,[]),
  (10000009086553,[]),
  (10000009597063,[]),
  (10000001939413,[]),
  (10000002540013,[(20107302612883,7705591),(36614603643103,179118479),(36691357290073,151847)]),
  (10000004071543,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R164 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005092563,[(11908360901923,16628753)]),
  (10000005603073,[]),
  (10000007645113,[(25565982859903,149713),(35960985437863,1442743)]),
  (10000008666133,[(30504193056823,164239)]),
  (10000009176643,[]),
  (10000001518993,[]),
  (10000002029503,[(34376108674393,1642397)]),
  (10000002600073,[]),
  (10000003110583,[]),
  (10000004642113,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R165 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005663133,[(13321809998983,1790213),(16342555356613,145283),(38729992758943,8574961)]),
  (10000006173643,[]),
  (10000008215683,[]),
  (10000009236703,[(27681157051033,111973)]),
  (10000000047523,[(27867333411403,108557)]),
  (10000002089563,[(11753415050863,3659791)]),
  (10000003142923,[]),
  (10000003653433,[(19319039019073,28892933),(23335845542803,3487987)]),
  (10000004163943,[(23133559018363,15659197)]),
  (10000005695473,[(26971242898393,923591),(34009900544413,1609177),(39740574393313,187139)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R166 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006716493,[]),
  (10000007227003,[]),
  (10000009269043,[]),
  (10000000590373,[(27095083435213,6583831)]),
  (10000001100883,[(22591740971593,711973),(23612681842543,1171721)]),
  (10000003713493,[(17703167722033,7753901)]),
  (10000004224003,[(11458139222323,2758331)]),
  (10000004734513,[]),
  (10000006266043,[]),
  (10000007287063,[(20270359148833,172603),(24288038644663,2085803)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R167 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007797573,[(31517344208143,8118641)]),
  (10000000139923,[]),
  (10000001160943,[]),
  (10000001671453,[]),
  (10000002722503,[(23195383400983,347287)]),
  (10000003233013,[(26686059850243,215723)]),
  (10000005275053,[]),
  (10000006296073,[(34821241414753,1865057)]),
  (10000006806583,[]),
  (10000008848623,[(16118553901243,108193),(16251507552073,1211921)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R168 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009359133,[(35248826212393,1027931)]),
  (10000000169953,[(10826365259503,313289),(36723082606003,4139539)]),
  (10000001701483,[(39663399665683,893933)]),
  (10000002272053,[(12873777926803,212461),(29781385163323,331937)]),
  (10000003293073,[]),
  (10000003803583,[]),
  (10000005845623,[(13582411752703,253507)]),
  (10000006866643,[(26946800850763,142019),(37079843900893,115901)]),
  (10000007377153,[(33340672114543,1904087)]),
  (10000009419193,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R169 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000230013,[(13902117619183,704453)]),
  (10000000740523,[(21257111765683,259309)]),
  (10000002302083,[]),
  (10000002812593,[(12478865288683,289477),(16172914627663,469367)]),
  (10000004854633,[(17707213633903,1221907)]),
  (10000005365143,[(37152163288033,1140311)]),
  (10000005875653,[]),
  (10000007407183,[(33740697059863,4578767),(36625491562453,16160593)]),
  (10000008428203,[(10216883796913,5269463),(36778786484233,10151003)]),
  (10000008938713,[(28992719735773,1004723)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R170 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001281063,[(15596625414163,8078533),(29388013244383,1745501)]),
  (10000002842623,[(19760141310703,140177)]),
  (10000003863643,[(18377325426253,26639989)]),
  (10000004374153,[]),
  (10000006416193,[]),
  (10000007437213,[]),
  (10000007947723,[]),
  (10000000290073,[(28986095898553,2217443),(39830300820103,1533199)]),
  (10000000800583,[]),
  (10000001311093,[(15030415740133,3030229),(16876751731633,4512553),(32421377928733,4424353)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R171 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002422203,[(23877232508923,5059289),(24092963314213,243209)]),
  (10000003443223,[]),
  (10000003953733,[]),
  (10000005995773,[(37763069794243,75427883)]),
  (10000006506283,[(15136040859733,199961),(34313336757493,476041)]),
  (10000007016793,[]),
  (10000008548323,[]),
  (10000009569343,[(33003891370243,355969)]),
  (10000000380163,[]),
  (10000002992773,[(23221698930223,5331143)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R172 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004013793,[(29718804505183,9445091)]),
  (10000004524303,[]),
  (10000006566343,[]),
  (10000007076853,[(28954287702133,132947)]),
  (10000007587363,[]),
  (10000009118893,[(29825535299353,1731407)]),
  (10000000440223,[]),
  (10000000950733,[]),
  (10000002161173,[(10000089458383,135283),(14495478686713,114343)]),
  (10000002671683,[(32509665867703,7266697)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R173 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004203213,[]),
  (10000005224233,[(29878239520153,80315533)]),
  (10000005734743,[(11157760733143,1932109),(23906286393013,106321),(23951661542833,136463)]),
  (10000007776783,[]),
  (10000008797803,[]),
  (10000009308313,[]),
  (10000001650663,[(33926343369943,59533417)]),
  (10000002221233,[]),
  (10000002731743,[(31271655694303,93316637)]),
  (10000003242253,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R174 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004773783,[(26052855928123,8799781)]),
  (10000005794803,[(14488129955323,9915229),(17057684532913,14047489)]),
  (10000006305313,[]),
  (10000008347353,[(14781451133473,12307657)]),
  (10000009368373,[(22226837201593,148961)]),
  (10000000179193,[]),
  (10000003782793,[]),
  (10000004803813,[(30912740137303,7979501)]),
  (10000005314323,[(23322810820333,358681),(32762374533913,1273033)]),
  (10000007356363,[(11179926146413,62186263)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R175 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007866873,[]),
  (10000008377383,[(17021507271793,920951),(30141928745953,585799)]),
  (10000000209223,[]),
  (10000001230243,[]),
  (10000001740753,[]),
  (10000002311323,[]),
  (10000004353363,[(12208070884033,527881)]),
  (10000005374383,[]),
  (10000005884893,[(12426664629403,155521),(38439099277603,1102823)]),
  (10000007926933,[(36748076764423,1312471)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R176 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008437443,[(24269435789623,103867)]),
  (10000008947953,[]),
  (10000000779793,[]),
  (10000001800813,[]),
  (10000003362373,[(32856527472793,491429)]),
  (10000003872883,[(15425961960433,122443)]),
  (10000004383393,[(20018882082223,75085333)]),
  (10000005914923,[(38195365497313,22577939)]),
  (10000006935943,[]),
  (10000007446453,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R177 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009488493,[]),
  (10000000809823,[(25808914460353,216803),(29490276604813,1451143)]),
  (10000001320333,[(12338509282123,16830881)]),
  (10000002371383,[]),
  (10000002881893,[]),
  (10000004923933,[(28858462311703,5395427),(30379063313623,128831)]),
  (10000005944953,[(11495048263723,53468903)]),
  (10000006455463,[(23041055366353,3925013)]),
  (10000008497503,[(30138097488523,3162283)]),
  (10000009008013,[(37090137413353,103963),(38775817439383,185711)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R178 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009518523,[]),
  (10000001350363,[]),
  (10000002461473,[(14902914465463,4879829)]),
  (10000004503513,[]),
  (10000005014023,[(15084863803033,149561),(31168191383353,546103)]),
  (10000005524533,[]),
  (10000007056063,[]),
  (10000008077083,[(18811536262543,321947)]),
  (10000008587593,[(20074358813533,4991237),(36655270791163,6186049)]),
  (10000000929943,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R179 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001950963,[]),
  (10000002521533,[]),
  (10000003032043,[(29276885647033,1773997)]),
  (10000005074083,[(23732040501193,112139)]),
  (10000005584593,[(29121683459893,379826653)]),
  (10000006095103,[(16332953095483,426061)]),
  (10000007626633,[(31959708099343,4516069),(39097806967243,887177)]),
  (10000008647653,[(23089003126213,192791),(29293438933783,736051),(37807661921053,4635623)]),
  (10000009158163,[]),
  (10000001500513,[(10153149905923,871037)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R180 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003635163,[(17621418656383,1679849),(17865094268563,125201),(17924048984383,1343033)]),
  (10000004656183,[(10355769886003,2683517)]),
  (10000005166693,[(16995043306783,826037),(25146080801383,375607),(39015066151603,41513209)]),
  (10000007208733,[(26132589814873,1840073),(35402535049423,550973)]),
  (10000007719243,[(19107638341333,7547263)]),
  (10000008229753,[]),
  (10000000061593,[]),
  (10000001082613,[]),
  (10000001593123,[(25633331455273,112501)]),
  (10000003214743,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R181 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003725253,[(35917662702463,2654383)]),
  (10000004235763,[(11045562919933,1863871)]),
  (10000005767293,[(15608783611963,48137527),(16628919408643,7433527),(20057517331393,3801937),(23980828543213,29712367)]),
  (10000006788313,[]),
  (10000007298823,[(17073535330393,2036711),(36743488182943,453199)]),
  (10000009340863,[(38016749131903,101197)]),
  (10000000662193,[(24309012449263,1066931)]),
  (10000001172703,[(24124486057213,7628627),(37419036366253,272659)]),
  (10000003785313,[]),
  (10000004295823,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R182 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004806333,[]),
  (10000006337863,[]),
  (10000007358883,[(24221683137193,4248731)]),
  (10000007869393,[]),
  (10000000211743,[]),
  (10000001232763,[]),
  (10000001743273,[]),
  (10000002914443,[]),
  (10000003935463,[]),
  (10000004445973,[(38314456822183,649567),(38580189529423,10372049)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R183 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006488013,[]),
  (10000007509033,[(13786213602703,2568131),(35918132071363,2938931)]),
  (10000008019543,[]),
  (10000000361893,[]),
  (10000000872403,[(27134862145933,474541)]),
  (10000001382913,[]),
  (10000003485013,[]),
  (10000004506033,[(22063285866163,465011),(30784073451673,644107)]),
  (10000005016543,[(33803859050503,310727),(35909787845473,355027)]),
  (10000007058583,[(13077902989693,3632201)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R184 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008079603,[]),
  (10000008590113,[(15033158331733,1701121)]),
  (10000000932463,[]),
  (10000001442973,[]),
  (10000001953483,[]),
  (10000002494023,[(17310697645783,384509)]),
  (10000003515043,[(26128434653863,562297),(31884453792733,5177363)]),
  (10000004025553,[(30065587833823,181777)]),
  (10000006067593,[]),
  (10000006578103,[(23230703827873,1243579),(36756873034423,149749)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R185 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007088613,[(34345792502563,3245689)]),
  (10000008620143,[(14957646275113,3692567)]),
  (10000009641163,[(26484196310113,6686773),(36786625046713,3036731)]),
  (10000000451983,[]),
  (10000003064593,[(37334146571263,30084731)]),
  (10000004085613,[(16796644766443,8978377)]),
  (10000004596123,[(27858152353573,78981757),(37093091406913,855851)]),
  (10000006638163,[(35686182513523,2065379)]),
  (10000007148673,[]),
  (10000007659183,[(29936779584253,70262419)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R186 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009190713,[(38536021885903,2231737)]),
  (10000000512043,[]),
  (10000001022553,[]),
  (10000002584113,[]),
  (10000003094623,[]),
  (10000004626153,[(10967810595283,5621983)]),
  (10000005647173,[]),
  (10000006157683,[(11136858324133,1963277)]),
  (10000008199723,[]),
  (10000009220743,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R187 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000031563,[(25527312282013,12735157),(38044704028873,1647227)]),
  (10000002073603,[]),
  (10000002135973,[(14361584140753,1414979)]),
  (10000002646483,[]),
  (10000004688523,[(24002157082753,139393),(27959659701823,254141),(36941669638723,46357271)]),
  (10000005709543,[(17226371756443,446353),(26386118812903,6578821)]),
  (10000006220053,[(11969499175483,2602451),(26869425777043,1119473)]),
  (10000008262093,[(11307458576263,640411)]),
  (10000008772603,[]),
  (10000009283113,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R188 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001114953,[]),
  (10000002286123,[]),
  (10000002796633,[(10942056088813,5253967),(34507084355593,4099273)]),
  (10000004838673,[(31641477881863,2052157)]),
  (10000005349183,[]),
  (10000005859693,[]),
  (10000007391223,[]),
  (10000008412243,[(10520144588803,27943171)]),
  (10000008922753,[(36042939396313,157277)]),
  (10000001265103,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R189 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002856693,[(31976425594963,1018957)]),
  (10000003367203,[(39731735647453,7503833)]),
  (10000005409243,[]),
  (10000005919753,[]),
  (10000006430263,[]),
  (10000007961793,[(33270961027153,916471)]),
  (10000008982813,[]),
  (10000009493323,[(32336348928733,23393789),(34916359772143,173059)]),
  (10000001835673,[(12981182157793,1187699)]),
  (10000003397233,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R190 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004418253,[(10732806298063,570677)]),
  (10000004928763,[(11095487917363,5963569),(18342650099623,12320471)]),
  (10000006970803,[]),
  (10000007991823,[(17360772943363,1469437),(21374659860403,190288541),(30787365132373,2729819)]),
  (10000008502333,[(10364619849433,600889)]),
  (10000000844683,[]),
  (10000001355193,[]),
  (10000001865703,[]),
  (10000002436273,[(13255383295003,226123)]),
  (10000003967803,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R191 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004988823,[]),
  (10000005499333,[(14897320782193,16139293)]),
  (10000007541373,[(27018453135523,3515173),(35647142164483,4330661)]),
  (10000008562393,[(11970073799533,3510569),(29894004854563,3183953)]),
  (10000009072903,[(24715078982443,113027)]),
  (10000001415253,[(31309269775633,106543)]),
  (10000001925763,[(27808176880333,104869)]),
  (10000002976813,[(26880489880093,780383)]),
  (10000003997833,[(10438148694823,173099)]),
  (10000004508343,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R192 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006550383,[(20950044789523,309091),(27545397503473,6080597)]),
  (10000007060893,[]),
  (10000007571403,[]),
  (10000009102933,[(12760482678793,1126843),(32018693390533,903949)]),
  (10000000424263,[]),
  (10000000934773,[(21943093436113,8785697)]),
  (10000002496333,[(21467674392013,359561),(34318492982623,19996121)]),
  (10000003006843,[]),
  (10000004538373,[(31256778176473,8602157)]),
  (10000005559393,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R193 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006069903,[]),
  (10000008111943,[(19776859145893,9582761),(35770561590613,681841)]),
  (10000009132963,[(33436118819953,9100561)]),
  (10000009643473,[]),
  (10000001985823,[(12953014408183,6137633)]),
  (10000004117953,[]),
  (10000005138973,[]),
  (10000005649483,[(29080906028023,2370523),(37563614722483,2467021)]),
  (10000007691523,[]),
  (10000008202033,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R194 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008712543,[(37577061555883,116099),(37931071141813,1273729)]),
  (10000000544383,[(10679589924853,3336803),(13153389162763,573871)]),
  (10000001565403,[]),
  (10000002075913,[(23358580038643,133213)]),
  (10000002168313,[]),
  (10000003189333,[(11525793525403,120427),(14294385741793,1625123)]),
  (10000003699843,[(33440371550743,12469069)]),
  (10000005741883,[(23397993545083,3527261)]),
  (10000006762903,[]),
  (10000007273413,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R195 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009315453,[]),
  (10000000126273,[(27660002616403,1738313)]),
  (10000000636783,[(17074993321543,300187),(31022992346503,9505033)]),
  (10000002738883,[(33557989030723,946769)]),
  (10000003759903,[(17916163261153,23783491)]),
  (10000004270413,[]),
  (10000006312453,[]),
  (10000007333473,[(15081025045243,3999763),(36656608094263,1295071)]),
  (10000007843983,[(14212156424623,4767391),(24338409691753,8386439)]),
  (10000000186333,[(39104055826993,2343779)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R196 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000696843,[]),
  (10000001207353,[(19398593430373,10156247)]),
  (10000002768913,[(16910285017783,5915857),(31722594319573,3813617)]),
  (10000003279423,[(34956442377013,594103)]),
  (10000005321463,[]),
  (10000005831973,[(27419698502353,623633)]),
  (10000006342483,[]),
  (10000007874013,[]),
  (10000008895033,[(24844443570103,7445689)]),
  (10000009405543,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R197 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001747893,[]),
  (10000002318463,[(12701094392143,1857929)]),
  (10000003339483,[]),
  (10000003849993,[(21237948287713,4804781)]),
  (10000005892033,[(25213339177183,384577)]),
  (10000006402543,[]),
  (10000006913053,[]),
  (10000008444583,[]),
  (10000009465603,[(24907336930633,8347849),(38162972083393,59659021)]),
  (10000000276423,[(36516101027563,168769)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R198 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002348493,[]),
  (10000003880023,[(16190763124693,219721)]),
  (10000004901043,[(19479861126883,4564631),(37147565170873,1143143),(39161822195653,139109)]),
  (10000005411553,[(13703347053553,17331031)]),
  (10000007453593,[]),
  (10000008474613,[]),
  (10000008985123,[(23139946235563,703643)]),
  (10000001327473,[(32759547937273,18417709)]),
  (10000001837983,[(11821041037963,10469089)]),
  (10000002889033,[(11097561611293,391639),(18077109346453,1777213),(32883705530833,2281249),(35924684441803,152203)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R199 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003910053,[(22575458001253,186283)]),
  (10000004420563,[]),
  (10000006462603,[]),
  (10000006973113,[]),
  (10000007483623,[(37204058748013,9920447)]),
  (10000009015153,[(35493810938743,252101)]),
  (10000000336483,[]),
  (10000000846993,[(22352352368503,2418034973)]),
  (10000002468613,[]),
  (10000002979123,[(13191792670213,2534041),(22278501060973,393361)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R200 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003489633,[(10148563941673,651503)]),
  (10000005021163,[(17558410856143,6026749)]),
  (10000006042183,[]),
  (10000006552693,[(26620832754673,162947)]),
  (10000008594733,[(22592029756453,510683),(23399160360733,120067),(34400345065243,153353),(36091728508993,14059103)]),
  (10000009615753,[(36889267140883,1201853)]),
  (10000000426573,[(12782822088193,1030039),(22939008598663,8571929)]),
  (10000003039183,[(34977655358803,622313)]),
  (10000003549693,[(24353313820993,2182429),(25027490774443,9531397)]),
  (10000004060203,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R201 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005591733,[]),
  (10000006612753,[]),
  (10000007123263,[]),
  (10000009165303,[(39684542754013,185267)]),
  (10000000486633,[]),
  (10000000997143,[]),
  (10000002207583,[]),
  (10000004249623,[(18605016335293,7434517)]),
  (10000005270643,[(24907643125753,11125799)]),
  (10000005781153,[(19990288793863,295553)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R202 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007823193,[(20641372827463,13653379),(33984440985883,105071),(37851552193843,5511739)]),
  (10000008333703,[(14958712954573,6663431),(25671855664843,10314361),(35378393645983,463283),(38039503597483,457571)]),
  (10000008844213,[]),
  (10000000676053,[(12402507192463,831683),(23533386451963,316633)]),
  (10000001697073,[(38698144710613,368111)]),
  (10000002267643,[]),
  (10000002778153,[]),
  (10000004820193,[]),
  (10000005841213,[(35389914385213,470599)]),
  (10000006351723,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R203 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008393763,[(36790988659813,13044767)]),
  (10000008904273,[]),
  (10000009414783,[(36157861815463,8804897)]),
  (10000001246623,[(16775622699223,554431)]),
  (10000003829203,[(20093966828323,2510803)]),
  (10000004339713,[(23578299680323,210229)]),
  (10000004850223,[(14171453531623,1314479)]),
  (10000006381753,[]),
  (10000007402773,[]),
  (10000007913283,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R204 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000255633,[]),
  (10000001276653,[]),
  (10000001787163,[(16097595509383,377537),(17677209425263,125053),(29269561136203,152417)]),
  (10000002357733,[(18247124981473,16000487)]),
  (10000004399773,[]),
  (10000004910283,[(15313698785773,5102309)]),
  (10000005420793,[(30576850189273,3193469)]),
  (10000006952323,[]),
  (10000007973343,[(36788029833943,4895377)]),
  (10000008483853,[(27584479487953,895771)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R205 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000826203,[(31622433377923,2236217)]),
  (10000001847223,[]),
  (10000002387763,[]),
  (10000003408783,[(23570888186233,16449049),(27493598017273,2439167)]),
  (10000003919293,[(28736652600043,246151),(34442049056803,152567)]),
  (10000005961333,[(29740708352743,154487),(39179651286163,15701711)]),
  (10000006982353,[(34980045425713,379123)]),
  (10000007492863,[(22971596923663,1332431)]),
  (10000009534903,[]),
  (10000000345723,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R206 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000856233,[]),
  (10000002417793,[]),
  (10000002928303,[(14167193445793,11212351),(24399153934543,431429)]),
  (10000004970343,[(26918795949433,11643791),(34490403062503,1523969)]),
  (10000005480853,[(11669962309393,3972973),(32451877923853,522763)]),
  (10000005991363,[(35936317472443,323903)]),
  (10000007522893,[(19769622588103,1244471),(22039301549653,1413931),(24070193542783,4284037)]),
  (10000008543913,[(29976801389923,8262041)]),
  (10000009054423,[(22588373433013,4020631)]),
  (10000001396773,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R207 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003528903,[(10428225443023,388781),(32706386137813,347621)]),
  (10000004549923,[]),
  (10000005060433,[(17282144324833,749741)]),
  (10000007102473,[]),
  (10000008123493,[(26934056714953,12911897)]),
  (10000008634003,[]),
  (10000000976353,[]),
  (10000001486863,[]),
  (10000001997373,[]),
  (10000002567943,[(15353911358173,1982993),(35629124866723,231967)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R208 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004099473,[]),
  (10000005120493,[(24523341257803,221603),(24815146731763,253777)]),
  (10000005631003,[]),
  (10000007673043,[]),
  (10000008694063,[]),
  (10000009204573,[(18293030761393,171253),(21266994514153,1018903)]),
  (10000001546923,[(36458243647213,21641887)]),
  (10000002057433,[]),
  (10000002161383,[(13845958345453,2195911)]),
  (10000002671893,[(21545252688193,2114699),(29488299730123,4023001)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R209 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003182403,[]),
  (10000004713933,[]),
  (10000005734953,[]),
  (10000006245463,[]),
  (10000008287503,[]),
  (10000009308523,[(38751946802803,1159393)]),
  (10000000119343,[]),
  (10000003722943,[]),
  (10000004743963,[(15162431953903,10553681)]),
  (10000005254473,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R210 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007296513,[]),
  (10000007807023,[(35746535153563,274163)]),
  (10000008317533,[]),
  (10000000149373,[(21365291817103,16786687),(21397659682633,4467017),(29086982233543,278801)]),
  (10000001170393,[]),
  (10000001680903,[(22940833394713,1510763)]),
  (10000002731953,[(12907387812553,1818989),(32456152738243,15062239)]),
  (10000003242463,[]),
  (10000003752973,[(15361381304503,315949)]),
  (10000005284503,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R211 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006305523,[(14867252549383,280589),(18600546834103,6466367),(39627602713933,352579)]),
  (10000006816033,[]),
  (10000008858073,[(29370115193653,343589)]),
  (10000000179403,[(35547965171953,476803)]),
  (10000000689913,[(38478125635183,13158269)]),
  (10000002311533,[]),
  (10000002822043,[(32542431570883,997121)]),
  (10000004864083,[]),
  (10000005885103,[(18004102775893,471571)]),
  (10000006395613,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R212 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008437653,[]),
  (10000008948163,[(13217852006593,261329)]),
  (10000009458673,[(36935912793013,1876451)]),
  (10000001290513,[]),
  (10000002882103,[]),
  (10000003392613,[]),
  (10000005434653,[(31340710490323,612643)]),
  (10000006455673,[(29701240808473,1318099)]),
  (10000006966183,[(10541298166633,688277),(39919418548243,11130157)]),
  (10000009008223,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R213 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009518733,[]),
  (10000000329553,[(13137588152923,3354119),(24955030870003,12294283)]),
  (10000001861083,[]),
  (10000003032253,[(10748392313893,327479),(18695862414463,320267)]),
  (10000003542763,[(34681213936603,121607)]),
  (10000005584803,[(17702267522173,382583),(21336780163933,1632749)]),
  (10000006095313,[(24200779041673,15170941),(38439235283683,11983277)]),
  (10000006605823,[(13773593402803,653963)]),
  (10000008137353,[(12581289640153,170369),(26266009979443,1622081)]),
  (10000009158373,[(27323810693413,247007)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R214 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009668883,[]),
  (10000002011233,[]),
  (10000002581803,[]),
  (10000003602823,[(35987607044623,1363267)]),
  (10000004113333,[(14437641387403,347849),(34744146095893,2206999)]),
  (10000006155373,[]),
  (10000006665883,[(12767541616063,7545221)]),
  (10000007176393,[(32392071330853,7122859)]),
  (10000008707923,[(29298017247733,5842289),(31702783791913,2681729)]),
  (10000000029253,[(18841655451853,120293)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R215 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000539763,[(16798231969753,262819)]),
  (10000002611833,[]),
  (10000004143363,[]),
  (10000005164383,[]),
  (10000005674893,[(18944080124203,7958459)]),
  (10000007716933,[(18819926134243,201403)]),
  (10000008737953,[(18568734283333,1760849),(38343472886953,670471)]),
  (10000009248463,[(11375784178993,2040361),(30916488662293,768041),(36051456049843,8285993)]),
  (10000001590813,[]),
  (10000002101323,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R216 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002107119,[(19131629762269,333757)]),
  (10000002617629,[]),
  (10000003128139,[(39177116833879,1331821)]),
  (10000004659669,[]),
  (10000005680689,[(12763185470059,114901)]),
  (10000006191199,[(35270618247889,393919)]),
  (10000008233239,[]),
  (10000009254259,[]),
  (10000000065079,[]),
  (10000003668679,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R217 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004689699,[]),
  (10000005200209,[]),
  (10000007242249,[]),
  (10000007752759,[(11146375315099,230327)]),
  (10000008263269,[(11813850293269,12116387)]),
  (10000000095109,[(11502365679829,333721)]),
  (10000001116129,[(13904766520669,218644691),(24035093657599,3668221)]),
  (10000001626639,[(13124562766339,395273),(16616916751459,399937),(32590181949349,4086167),(39379130776009,737309)]),
  (10000002677689,[(31311472867699,2931151),(38331962994349,298399)]),
  (10000003188199,[(35966771695879,145133)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R218 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003698709,[]),
  (10000005230239,[(13978303984669,127481),(32314103276479,702497)]),
  (10000006251259,[(16601372773009,3805717),(38010412144729,651397)]),
  (10000006761769,[]),
  (10000008803809,[]),
  (10000000125139,[]),
  (10000000635649,[(13545411925069,132859034969),(14813258404969,7484041),(32120434671349,28446427)]),
  (10000002257269,[]),
  (10000002767779,[]),
  (10000004809819,[(28341701513149,13416509)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R219 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005830839,[]),
  (10000006341349,[]),
  (10000008383389,[(10399790806429,3863243),(20558635031959,819691)]),
  (10000008893899,[(10620692056999,4557521),(22203266480419,4237423),(38200868200519,2431189)]),
  (10000009404409,[(17347931966389,1491439),(22191346071919,804119)]),
  (10000001236249,[(16301404844749,5390023),(27024092049979,6929513)]),
  (10000002827839,[(25257188411479,1234063)]),
  (10000003338349,[(16186407422209,369067),(36775522298539,4909159)]),
  (10000005380389,[]),
  (10000006401409,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R220 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006911919,[(39730730424409,26444939)]),
  (10000008953959,[]),
  (10000009464469,[]),
  (10000000275289,[]),
  (10000001806819,[(19781906379259,214189)]),
  (10000002977989,[(28730909442259,2181373),(39646523481589,1797857)]),
  (10000003488499,[]),
  (10000005530539,[(16560701252119,912167),(30931926850849,5225123)]),
  (10000006041049,[]),
  (10000006551559,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R221 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008083089,[]),
  (10000009104109,[(14818873294249,871817)]),
  (10000009614619,[(16838261965549,19187411),(19979535671119,3175661)]),
  (10000001956969,[(31344839080579,3648923)]),
  (10000002527539,[(22153607400949,1840871)]),
  (10000003548559,[(39195022882039,12772283)]),
  (10000004059069,[(15180753983419,449803789),(29487728835589,1626017)]),
  (10000006101109,[]),
  (10000006611619,[]),
  (10000007122129,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R222 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008653659,[(33787334415859,25430233)]),
  (10000009674679,[]),
  (10000000485499,[(36727273187629,1578727)]),
  (10000002557569,[(11318607515239,55990747),(28350797570119,4159583),(29808544580839,1198661)]),
  (10000004089099,[(20509598804719,408971)]),
  (10000005110119,[]),
  (10000005620629,[(33121040277349,679039)]),
  (10000007662669,[]),
  (10000008683689,[(18980961354379,10893151),(35180830710049,520981)]),
  (10000009194199,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R223 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001536549,[(32319153121279,1214483)]),
  (10000002047059,[(11908212361069,363019)]),
  (10000003141999,[(33037804758829,12257887)]),
  (10000004163019,[]),
  (10000004673529,[(11732553601639,15435587)]),
  (10000006715569,[]),
  (10000007226079,[(38604043847239,1885561)]),
  (10000007736589,[]),
  (10000009268119,[]),
  (10000000589449,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R224 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001099959,[]),
  (10000003292149,[]),
  (10000003802659,[]),
  (10000004313169,[(13707381026209,197759)]),
  (10000005844699,[]),
  (10000006865719,[(28618212631879,293201)]),
  (10000007376229,[]),
  (10000009418269,[(12574084051399,360407),(23471385076009,8644091)]),
  (10000000739599,[]),
  (10000001250109,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R225 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003862719,[]),
  (10000004373229,[]),
  (10000004883739,[]),
  (10000006415269,[(39947944785619,493531)]),
  (10000007436289,[(30059965424359,8876911),(39954813187159,8745799)]),
  (10000007946799,[(15478237663759,6178399),(16306251700609,28643053)]),
  (10000000289149,[]),
  (10000001310169,[]),
  (10000001820679,[(20306213436379,1025147),(20707955196799,849767),(31952272330849,4024487),(32103092810659,379903)]),
  (10000002871729,[(20520373942939,1208561)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R226 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003382239,[(12962948287159,1063561),(22017812595649,3667031),(27176456926489,5965319),(31055168963689,207169)]),
  (10000005424279,[]),
  (10000006445299,[]),
  (10000006955809,[(12756697652569,9848291),(30221522980519,32062189)]),
  (10000008997849,[(24391254756739,1454699),(27302025029149,980423),(27887605014139,293177)]),
  (10000009508359,[]),
  (10000000319179,[(30181679717059,144566941)]),
  (10000001850709,[]),
  (10000002421279,[]),
  (10000003442299,[(20664085120549,841987),(34810413706939,5879021)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R227 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003952809,[(23667866230879,891571),(29065976508439,8813407)]),
  (10000005994849,[(21312473150839,4866649)]),
  (10000007015869,[(19709367606799,6335893)]),
  (10000007526379,[]),
  (10000009568419,[]),
  (10000000379239,[(13492364064049,1744009)]),
  (10000000889749,[(17767755133999,1347223)]),
  (10000002451309,[]),
  (10000002961819,[]),
  (10000005003859,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R228 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005514369,[(36134695055329,12443693),(39161502719209,3711563)]),
  (10000006024879,[]),
  (10000007556409,[(19174954027099,62292149),(29165770522759,158849)]),
  (10000008577429,[(28373132276359,1776023)]),
  (10000009087939,[(38614065488869,114941)]),
  (10000001430289,[]),
  (10000002991849,[]),
  (10000004012869,[(39861993430129,5445403)]),
  (10000004523379,[(24670465558609,5968049),(36810248373769,856949)]),
  (10000006565419,[(14278336130929,752431),(19794530434549,4031347),(28930076764459,3131747)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R229 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007586439,[(34798991616259,551543)]),
  (10000008096949,[(24479763527089,76898093)]),
  (10000000439299,[]),
  (10000000949809,[(15591804336979,17801909)]),
  (10000001460319,[(36031098312079,4055539)]),
  (10000002571429,[]),
  (10000003592449,[]),
  (10000004102959,[(13225248024859,3943921),(13259458831489,424867),(26215034074099,100169)]),
  (10000006144999,[(12440244455509,7132651),(21441314283259,70244437),(29085145288069,658507),(32546993748139,985463)]),
  (10000006655509,[(24520811173729,1332433)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R230 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007166019,[(24593268368539,12547009)]),
  (10000008697549,[(15050055299149,440893)]),
  (10000000018879,[]),
  (10000000529389,[]),
  (10000002153319,[(20324575282189,51794641)]),
  (10000004195359,[(31548951895639,228359)]),
  (10000005216379,[]),
  (10000005726889,[(38767346328889,263101)]),
  (10000007768929,[(36250754100739,849197)]),
  (10000008279439,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R231 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008789949,[]),
  (10000000621789,[(31922958668779,7719893)]),
  (10000001642809,[]),
  (10000002213379,[(11537994759469,137827),(13851904307419,5144917)]),
  (10000002723889,[]),
  (10000004765929,[]),
  (10000005786949,[(13443958318969,442829)]),
  (10000006297459,[]),
  (10000008339499,[]),
  (10000008850009,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R232 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009360519,[]),
  (10000001192359,[]),
  (10000003774939,[]),
  (10000004285449,[(10402948807429,2769553),(24874769891149,2699743)]),
  (10000004795959,[(21177675360019,1618777),(26025134236279,121447)]),
  (10000006327489,[(37775126840629,297613)]),
  (10000007348509,[(23837332910569,593647),(28740089719519,529241)]),
  (10000007859019,[(28957062595639,12379139)]),
  (10000000201369,[(13468560846919,1470151),(21690037490299,829789)]),
  (10000001222389,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R233 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001732899,[]),
  (10000002303469,[(18229694584279,215087),(37752105452239,4997621)]),
  (10000004345509,[(29449929430099,467743)]),
  (10000004856019,[]),
  (10000005366529,[]),
  (10000006898059,[]),
  (10000007919079,[(31312098889249,26719753)]),
  (10000008429589,[(10899615878329,486193)]),
  (10000000771939,[(30023371529329,279949),(36103088722879,2362271)]),
  (10000001792959,[(14263151343619,280871)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R234 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002333499,[]),
  (10000003354519,[]),
  (10000003865029,[]),
  (10000005907069,[]),
  (10000006928089,[]),
  (10000007438599,[]),
  (10000009480639,[(11377811646379,4102649),(21010719280729,11544593)]),
  (10000000291459,[]),
  (10000000801969,[(33571634557639,24004027)]),
  (10000002363529,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R235 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002874039,[(23298403960009,2700853)]),
  (10000004916079,[(19958754236599,2942161)]),
  (10000005426589,[(39254794249849,5374517)]),
  (10000005937099,[]),
  (10000007468629,[(21035257484419,1524689),(37656908160049,164617)]),
  (10000008489649,[]),
  (10000009000159,[]),
  (10000001342509,[]),
  (10000003474639,[]),
  (10000004495659,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R236 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005006169,[]),
  (10000007048209,[(38272789556179,3881543)]),
  (10000008069229,[(28050364883719,483167)]),
  (10000008579739,[(39930526306849,497047)]),
  (10000000922089,[(30571569059209,1239899)]),
  (10000001432599,[]),
  (10000001943109,[]),
  (10000002513679,[(32029288562449,1054993)]),
  (10000004045209,[(30847198573369,2200351)]),
  (10000005066229,[(21822976606609,545599)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R237 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005576739,[]),
  (10000007618779,[]),
  (10000008639799,[(10923622821289,557537)]),
  (10000009150309,[]),
  (10000001492659,[(21041808498889,576617),(29891737757059,3256523)]),
  (10000002003169,[(11134962730069,285559),(30263575883719,760007)]),
  (10000002125599,[]),
  (10000002636109,[]),
  (10000004678149,[(21407102009779,941737)]),
  (10000005699169,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R238 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006209679,[(16541865133279,188957),(20009649803629,994621)]),
  (10000008251719,[(29539374177799,237691),(37241752511449,4146347),(38903396705659,1245817)]),
  (10000008762229,[]),
  (10000009272739,[(36498262594279,560621)]),
  (10000001104579,[]),
  (10000002696169,[(28416532507849,355379)]),
  (10000003206679,[]),
  (10000005248719,[]),
  (10000006269739,[(14236607768869,308989)]),
  (10000006780249,[(30127600706689,17095963)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R239 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008822289,[(34554085379299,192917)]),
  (10000009332799,[]),
  (10000000143619,[]),
  (10000001675149,[]),
  (10000002215689,[(39810719071609,319061)]),
  (10000004257729,[(17984342879989,717317),(28903894993459,4261391)]),
  (10000004768239,[(16299662432539,5983283)]),
  (10000005278749,[]),
  (10000006810279,[]),
  (10000007831299,[(10131225237619,455989)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R240 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008341809,[(28600124186119,22677637)]),
  (10000000684159,[]),
  (10000001705179,[(34494735558769,478573)]),
  (10000002245719,[]),
  (10000003266739,[(20034022181659,143699),(23932570084909,1082969)]),
  (10000003777249,[(12330034209979,2888191)]),
  (10000005819289,[]),
  (10000006840309,[(14592034080109,1029113)]),
  (10000007350819,[(18212744573509,182561),(19196293139509,1280969)]),
  (10000009392859,[(10305598126309,509647),(32897388597559,371177)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R241 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000203679,[(18698255409319,9034093)]),
  (10000000714189,[]),
  (10000002846319,[(16403515091449,223621)]),
  (10000003356829,[]),
  (10000005398869,[]),
  (10000005909379,[]),
  (10000006419889,[(31734518889559,28968487)]),
  (10000007951419,[]),
  (10000008972439,[]),
  (10000009482949,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R242 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001825299,[]),
  (10000002395869,[]),
  (10000003416889,[]),
  (10000003927399,[(22322577400609,41220317)]),
  (10000005969439,[]),
  (10000006479949,[(38824070869069,8011571)]),
  (10000006990459,[]),
  (10000008521989,[]),
  (10000009543009,[(22266480009259,506743)]),
  (10000000353829,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R243 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002546019,[]),
  (10000003056529,[]),
  (10000003567039,[(25441502660059,440911)]),
  (10000005098569,[(15146602414429,312727),(29866541568349,487727)]),
  (10000006119589,[]),
  (10000006630099,[(18356687252389,1647677),(26588387369029,1794697),(32359732018099,571603),(39578018223229,7785653)]),
  (10000008672139,[]),
  (10000009693159,[]),
  (10000000503979,[]),
  (10000003116589,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R244 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003627099,[]),
  (10000004137609,[(38558015729719,2510236943)]),
  (10000005669139,[(15044203357669,14264941),(23979509287219,175663)]),
  (10000006690159,[]),
  (10000007200669,[]),
  (10000009242709,[]),
  (10000000564039,[(34999486885849,1453759)]),
  (10000001074549,[]),
  (10000002127909,[]),
  (10000004169949,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R245 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004680459,[(34124811756829,5328733)]),
  (10000005190969,[(21583433187109,121072339)]),
  (10000006722499,[]),
  (10000007743519,[(23793054220729,3380957)]),
  (10000008254029,[(26231207608399,1459111),(31601916261709,185183)]),
  (10000000596379,[(16171932742759,320329)]),
  (10000001617399,[]),
  (10000002728509,[]),
  (10000003749529,[(38728700786569,6832879)]),
  (10000004260039,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R246 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006302079,[]),
  (10000007323099,[]),
  (10000007833609,[(26612492302189,2057683),(31463006580799,276443)]),
  (10000000175959,[(21239583861289,532313)]),
  (10000000686469,[]),
  (10000001196979,[]),
  (10000003299079,[(10222068001939,3328469),(25616446000939,315067),(32034895768669,818143),(33535389313219,1799761)]),
  (10000004320099,[(35033827544509,8491337)]),
  (10000004830609,[(16885436473699,1171783)]),
  (10000006872649,[(12398264924839,552809),(23114463037459,6939923),(27008393888269,2423497),(33369217797709,2986583)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R247 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007893669,[(33992656693789,60536239)]),
  (10000008404179,[]),
  (10000000746529,[(38260328852539,267797)]),
  (10000001257039,[(13478562282979,190027)]),
  (10000001767549,[]),
  (10000003449229,[(12415633646209,3464047)]),
  (10000004470249,[]),
  (10000004980759,[(10520373949879,58397167)]),
  (10000007022799,[]),
  (10000007533309,[(10665231672889,296981)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R248 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008043819,[]),
  (10000009575349,[(15362347396189,287669)]),
  (10000000896679,[(11616415436419,1017647),(31884936158869,152429)]),
  (10000001407189,[]),
  (10000004019799,[(33411815983339,2444383)]),
  (10000005040819,[(26698554858769,5583601)]),
  (10000005551329,[]),
  (10000007593369,[(30705208359619,728921)]),
  (10000008103879,[]),
  (10000008614389,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R249 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000446229,[]),
  (10000001467249,[(33734308723909,1240699)]),
  (10000001977759,[]),
  (10000003028809,[(14695419264319,635519),(23125361645179,6621529),(36205927093129,129229)]),
  (10000003539319,[]),
  (10000004049829,[(22486434386209,149101)]),
  (10000005581359,[(16682286917089,33499777),(20026730329399,5980319)]),
  (10000006602379,[(38702543575489,277427)]),
  (10000007112889,[]),
  (10000009154929,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R250 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000476259,[(10053397269709,2550467),(22020981488299,2668591),(22852671707659,24425789),(30427295424319,570113),(38240987400409,7568741)]),
  (10000000986769,[]),
  (10000003599379,[(33532130517679,10503587)]),
  (10000004109889,[]),
  (10000004620399,[(38082159120799,106103)]),
  (10000006151929,[(34139624654929,5052503),(36640699421119,244888907),(37894229158579,3456413)]),
  (10000007172949,[]),
  (10000007683459,[]),
  (10000000025809,[(11064589501759,154351)]),
  (10000001046829,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R251 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001557339,[]),
  (10000002608389,[(38394681120589,101141)]),
  (10000003118899,[]),
  (10000005160939,[(14734976732269,1462711)]),
  (10000006181959,[(19084580640919,575893)]),
  (10000006692469,[(16967109725359,123979),(32441597464069,5990177)]),
  (10000008734509,[(32007683873959,34729361),(32403693117589,111570001),(34195633247569,3501041)]),
  (10000009245019,[]),
  (10000000055839,[]),
  (10000001587369,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R252 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002617839,[]),
  (10000003128349,[]),
  (10000003638859,[(22596855246199,8218433)]),
  (10000005170389,[]),
  (10000006191409,[(35400225505879,478427),(37028696760289,20804747)]),
  (10000006701919,[(23522936212009,4057117),(26066505320089,184687),(35587022646409,199453)]),
  (10000008743959,[]),
  (10000000065289,[(20270933908459,632459)]),
  (10000000575799,[(13445291665039,193723)]),
  (10000003188409,[(32415327199489,852101)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R253 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003698919,[(18033364554439,314513)]),
  (10000004209429,[(26314679095939,2837431),(33124879943389,3690781)]),
  (10000005740959,[(24241187595859,258613),(30959871868159,727703)]),
  (10000006761979,[(36337807811539,2879257)]),
  (10000007272489,[]),
  (10000009314529,[(36660790641709,47450917)]),
  (10000000635859,[(32566872603499,170509)]),
  (10000001146369,[]),
  (10000002317539,[]),
  (10000003338559,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R254 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003849069,[]),
  (10000005891109,[]),
  (10000006912129,[]),
  (10000007422639,[(14598863244199,169079)]),
  (10000009464679,[(17858446110739,4513933)]),
  (10000000275499,[]),
  (10000000786009,[]),
  (10000002888109,[(11451988282969,5228089),(18932447409109,1339061),(26950657348849,4704929)]),
  (10000003909129,[]),
  (10000004419639,[(26408465608759,5855581),(28282183825129,116531)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R255 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006461679,[]),
  (10000007482699,[(14883403710409,3394981)]),
  (10000007993209,[(16557008132899,2606551)]),
  (10000000335559,[(39241519982899,225961)]),
  (10000000846069,[(12164321774839,275153),(34615602536749,6180511),(35303844040699,5493421)]),
  (10000001356579,[(20693191804519,20072203),(28455572420509,261631)]),
  (10000002918139,[]),
  (10000003428649,[(39933586257799,352049)]),
  (10000005470689,[(29824260991759,7218551)]),
  (10000005981199,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R256 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006491709,[]),
  (10000008023239,[]),
  (10000009044259,[(12415842934729,10172377)]),
  (10000009554769,[(19342809160909,96852589),(20361936189829,1262143)]),
  (10000001897119,[(20851995669739,2625137),(35285541776719,127739)]),
  (10000002467689,[(11177476935859,8981233),(27282619118989,3259579)]),
  (10000003488709,[(17086276912939,347071)]),
  (10000003999219,[]),
  (10000006041259,[]),
  (10000006551769,[(16412820799609,209269)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R257 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007062279,[]),
  (10000008593809,[(28749063178069,18300001)]),
  (10000009614829,[(14537476098379,4423357),(30292925057629,7407703)]),
  (10000000425649,[(17609931013909,9810209)]),
  (10000002497719,[(35744037023929,1598327)]),
  (10000004029249,[]),
  (10000005050269,[]),
  (10000005560779,[]),
  (10000007602819,[(12105364116079,211777),(12448742841769,45058099)]),
  (10000008623839,[(32029566263929,102679)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R258 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009134349,[(30608678585719,5675401)]),
  (10000001476699,[]),
  (10000001987209,[]),
  (10000003038259,[]),
  (10000004059279,[]),
  (10000004569789,[]),
  (10000006611829,[(14914820135449,426163)]),
  (10000007122339,[(23558301702169,1569319)]),
  (10000007632849,[]),
  (10000009164379,[(22895232935809,15640649),(23943206842789,1886887)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R259 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000485709,[(12665455898329,632773)]),
  (10000000996219,[]),
  (10000002199729,[]),
  (10000004241769,[]),
  (10000004752279,[(12500196846679,254197)]),
  (10000005262789,[(10799618607319,2397277)]),
  (10000006794319,[]),
  (10000007815339,[]),
  (10000008325849,[(11571377505229,3946211),(34546606421869,1648481)]),
  (10000000668199,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R260 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001689219,[(15107751746629,460981)]),
  (10000002259789,[(30800657675329,502057)]),
  (10000002770299,[(18698199777799,1075663),(33824129156359,2837803)]),
  (10000004812339,[(12584584209739,994039),(31964380535629,1481911)]),
  (10000005322849,[]),
  (10000005833359,[]),
  (10000007364889,[]),
  (10000008385909,[(29789471118949,4707247)]),
  (10000008896419,[(30794126720899,420457)]),
  (10000001238769,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R261 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002800329,[(21122026242859,10985567),(22312701989119,3450611)]),
  (10000003821349,[(10650009147319,1344127)]),
  (10000004331859,[]),
  (10000006373899,[(15951794356039,4001611)]),
  (10000007394919,[(14789578521259,3273937),(31013997792319,9025267)]),
  (10000007905429,[(22586412946639,659531)]),
  (10000000247779,[(20076600801799,5822207)]),
  (10000000758289,[]),
  (10000001268799,[(11426524977409,10745477)]),
  (10000003370899,[(22147914526279,8490919)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R262 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004391919,[(34371872272279,131071)]),
  (10000004902429,[(16467370206829,233323)]),
  (10000006944469,[(18048101629099,2877109),(29644401113869,674501)]),
  (10000007965489,[]),
  (10000008475999,[(26222691502549,173699),(35707193879899,12519571)]),
  (10000000818349,[(37554036297319,14117573)]),
  (10000001328859,[]),
  (10000001839369,[]),
  (10000002379909,[]),
  (10000003400929,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R263 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003911439,[(39531912877999,35409089)]),
  (10000005953479,[(23289473624959,2079587)]),
  (10000006463989,[(12498840601789,281683),(31069702181059,512683),(31933042488889,430277)]),
  (10000006974499,[]),
  (10000008506029,[]),
  (10000009527049,[]),
  (10000000337869,[(16381649481739,2936639)]),
  (10000002409939,[]),
  (10000003941469,[(23972746875619,6134071),(36267181548139,705499)]),
  (10000004962489,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R264 : List (ℕ × List (ℕ × ℕ)) := [
  (10000005472999,[(19553007061129,1120547),(25325098586329,10147483)]),
  (10000007515039,[]),
  (10000008536059,[]),
  (10000009046569,[]),
  (10000001388919,[(27151410333589,108923)]),
  (10000001899429,[]),
  (10000003521049,[(35515474552099,1406161)]),
  (10000004542069,[]),
  (10000005052579,[(27956197276549,877351829)]),
  (10000007094619,[(15750633205849,1159531)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R265 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007605129,[(10325965687579,13807841),(24163436744989,7608043),(30769895603989,224699)]),
  (10000008115639,[(23563181639539,551597)]),
  (10000009647169,[]),
  (10000000968499,[]),
  (10000001479009,[(16836973470859,10456711)]),
  (10000004091619,[(37841082496759,4042097)]),
  (10000005112639,[(20872940515969,200671),(32977532855809,502543)]),
  (10000005623149,[(21808544024809,231559)]),
  (10000007665189,[(29759973640939,4375639)]),
  (10000008175699,[(10285363355809,677561)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R266 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008686209,[]),
  (10000000518049,[(15783993562879,848387),(22760951480809,624539)]),
  (10000001539069,[]),
  (10000002049579,[(24908008492909,368633)]),
  (10000002141979,[(16537922991439,132173537)]),
  (10000003162999,[(28078304784379,12264113)]),
  (10000003673509,[(19471004082379,10941527),(19494651926599,315199),(39087113955739,299653)]),
  (10000005715549,[]),
  (10000006736569,[(26670766942669,709603),(36469801167649,7145623)]),
  (10000007247079,[(33763403874049,1069543)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R267 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009289119,[(20222367084769,244109),(32948011175929,8045327)]),
  (10000000099939,[(25255488237829,4209383),(29405374508359,301751)]),
  (10000000610449,[]),
  (10000002172009,[(33128515289719,70411337)]),
  (10000002682519,[(29675591054959,247201)]),
  (10000004724559,[(10051568276599,586273)]),
  (10000005235069,[]),
  (10000005745579,[]),
  (10000007277109,[]),
  (10000008298129,[(31807879523269,1880017)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R268 : List (ℕ × List (ℕ × ℕ)) := [
  (10000008808639,[(18260759496829,11506763),(27950390918299,695791)]),
  (10000001150989,[]),
  (10000002742579,[]),
  (10000003253089,[(33692650341199,6097057)]),
  (10000005295129,[]),
  (10000005805639,[(12252099229219,48237191),(34603036698079,148721)]),
  (10000006316149,[(26903277791239,53342099)]),
  (10000007847679,[(23860292575969,163573),(28742524840879,4185361)]),
  (10000008868699,[(36987145965619,542987)]),
  (10000009379209,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R269 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001721559,[(13261270292119,6221771)]),
  (10000003283119,[]),
  (10000004304139,[]),
  (10000004814649,[(38807560331389,260539)]),
  (10000006856689,[(38184046900849,3213937)]),
  (10000007877709,[]),
  (10000008388219,[(12585276463609,2081473),(16985114045749,708823)]),
  (10000000730569,[]),
  (10000001241079,[(36448184762839,6885617)]),
  (10000001751589,[(10137194166949,44569033),(28474099223419,2005859),(28541851558069,4257529)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R270 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002292129,[]),
  (10000003313149,[]),
  (10000003823659,[(19348031562709,163307),(39406864386739,8428003)]),
  (10000005865699,[]),
  (10000006376209,[(15584699890609,175631),(19146765547759,283303),(28882548094249,150061)]),
  (10000006886719,[]),
  (10000008418249,[]),
  (10000009439269,[]),
  (10000000250089,[]),
  (10000002382219,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R271 : List (ℕ × List (ℕ × ℕ)) := [
  (10000002892729,[(38240873420599,911773)]),
  (10000004424259,[(10797086149699,2206927),(39951192190759,2978749)]),
  (10000005445279,[(21779900662369,148151)]),
  (10000005955789,[]),
  (10000007997829,[(17071460295739,15318971)]),
  (10000009018849,[(35053105527289,1585261),(35328615522049,4892057)]),
  (10000009529359,[]),
  (10000001871709,[(21956344149589,1102693)]),
  (10000002442279,[(16387316205109,1225891),(16446804403879,10415029),(18349388897689,7107703)]),
  (10000002952789,[(22600433745739,250777),(35495027037319,5338747)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R272 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003463299,[]),
  (10000004994829,[(12928806990949,619019),(36617836094689,499033)]),
  (10000006015849,[]),
  (10000006526359,[(14439215150209,16793737),(26183677399729,556823)]),
  (10000008568399,[]),
  (10000009589419,[]),
  (10000000400239,[(17617370650729,766967),(35886232381849,175642217)]),
  (10000002592429,[(17911816632559,11206939),(21164947163209,352711)]),
  (10000003102939,[]),
  (10000005144979,[(14775928807489,4863179),(36561180355549,144709)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R273 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006165999,[(27982882237159,9017443)]),
  (10000006676509,[]),
  (10000008718549,[(28385063036179,158419),(39107362253809,1426129)]),
  (10000009229059,[]),
  (10000000039879,[(31475588984689,657959)]),
  (10000001571409,[(19766755228069,2225053),(21933840568489,511033),(26587354143199,178639),(29222168235109,7048133)]),
  (10000002624769,[]),
  (10000003645789,[(15349993761259,1319191),(30912050301289,214639)]),
  (10000004156299,[(14079819866269,203383),(39634477644919,25609141)]),
  (10000006198339,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R274 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007219359,[]),
  (10000007729869,[(29401085175619,778697),(30996625982479,559571)]),
  (10000000072219,[(25603212396919,191861)]),
  (10000000582729,[]),
  (10000001093239,[]),
  (10000002654799,[(32481042065629,615493)]),
  (10000003165309,[(21716569106389,137369)]),
  (10000005207349,[(13234560831649,222760781)]),
  (10000005717859,[(16431123280729,1677329)]),
  (10000006228369,[(14075418279079,326741),(31106269776739,4213369)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R275 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007759899,[]),
  (10000008780919,[]),
  (10000009291429,[(28400466716779,10979747)]),
  (10000001633779,[]),
  (10000003195339,[]),
  (10000004216359,[]),
  (10000004726869,[]),
  (10000006768909,[(19513520919049,998419),(32253248960089,9207103),(36495524777869,9352493),(37008531682279,920729)]),
  (10000007789929,[(18463918485169,1185559),(34172013557839,149099)]),
  (10000008300439,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R276 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000642789,[(35520777404269,54727591)]),
  (10000001153299,[]),
  (10000001663809,[]),
  (10000002774919,[]),
  (10000003795939,[(15465061333879,248821)]),
  (10000004306449,[]),
  (10000006348489,[]),
  (10000006858999,[]),
  (10000007369509,[]),
  (10000008901039,[(29831393694259,149759),(37240075114399,1736437)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R277 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000222369,[(35066947888129,309121)]),
  (10000000732879,[(13851961025059,376547),(33693617789989,2842711)]),
  (10000003345489,[]),
  (10000004366509,[(13349055131569,5068517)]),
  (10000004877019,[(11553400530829,522497),(13672821594589,16229977)]),
  (10000006919059,[]),
  (10000007429569,[(25400796923659,1465663)]),
  (10000007940079,[]),
  (10000009471609,[]),
  (10000000792939,[(31265901839329,14747771),(36799390690219,1145849)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R278 : List (ℕ × List (ℕ × ℕ)) := [
  (10000001303449,[]),
  (10000003495639,[]),
  (10000004006149,[]),
  (10000004516659,[(21935676755149,468121),(29427387521689,1033693)]),
  (10000006048189,[(12489237492889,146539),(28047908841109,707191)]),
  (10000007069209,[(19794298145779,325943)]),
  (10000007579719,[(26730944662579,40716659)]),
  (10000009621759,[(12828138535369,198096581),(39467590244239,8343119)]),
  (10000000943089,[(22146495943729,357079),(22465334453719,12134653)]),
  (10000001453599,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R279 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004066209,[(17117995476739,1306339)]),
  (10000004576719,[]),
  (10000005087229,[(33641243818339,1846333)]),
  (10000006618759,[(10712051161969,12664079)]),
  (10000007639779,[(29019654475969,468667),(37469481221329,10776863)]),
  (10000008150289,[(38401961429989,208799),(39849669261559,16563133)]),
  (10000000492639,[]),
  (10000001513659,[(25344300013189,1015559)]),
  (10000002024169,[(30400254236509,2044672532471)]),
  (10000003075219,[(33242730042679,246173689)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R280 : List (ℕ × List (ℕ × ℕ)) := [
  (10000003585729,[(33274642533289,931757),(37603982768509,6939137)]),
  (10000005627769,[]),
  (10000006648789,[]),
  (10000007159299,[]),
  (10000009201339,[]),
  (10000000012159,[]),
  (10000000522669,[(22045007666839,5485499)]),
  (10000002054199,[(36197739580159,379837)]),
  (10000002153529,[]),
  (10000002664039,[(35522709663829,664613)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R281 : List (ℕ × List (ℕ × ℕ)) := [
  (10000004706079,[(26177855765449,1928219)]),
  (10000005727099,[(23513914525489,1412603)]),
  (10000006237609,[(17079586875739,17260469)]),
  (10000008279649,[(17899494013789,438409)]),
  (10000008790159,[(26712089675659,325019)]),
  (10000009300669,[]),
  (10000001132509,[(36015122594839,106086571)]),
  (10000003715089,[]),
  (10000004225599,[]),
  (10000004736109,[(11346292609039,1158307),(11923230170239,155027)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R282 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006267639,[]),
  (10000007288659,[(22927686222829,1361099)]),
  (10000007799169,[(16672531246759,789091),(25071803207839,1571329)]),
  (10000000141519,[(22597026343279,10808627)]),
  (10000001162539,[(10365039295999,11272927)]),
  (10000001673049,[(21456829315309,164291)]),
  (10000002724099,[(32058543037909,27892349)]),
  (10000003234609,[]),
  (10000005276649,[(31041426397369,7721963)]),
  (10000006297669,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R283 : List (ℕ × List (ℕ × ℕ)) := [
  (10000006808179,[]),
  (10000008850219,[(24876791991439,145661)]),
  (10000009360729,[]),
  (10000000171549,[]),
  (10000001703079,[]),
  (10000002303679,[]),
  (10000002814189,[]),
  (10000004856229,[(14705314775539,836707),(37333449985219,1043923)]),
  (10000005366739,[]),
  (10000005877249,[(31215536433469,450881)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R284 : List (ℕ × List (ℕ × ℕ)) := [
  (10000007408779,[(19681093403359,458897),(34774868309569,11529319)]),
  (10000008429799,[(26386199130679,168227),(30491728718839,128311)]),
  (10000008940309,[]),
  (10000001282659,[(38334735710659,451301)]),
  (10000002874249,[]),
  (10000003384759,[(23192639050969,2785487)]),
  (10000005426799,[(36663560865319,134873)]),
  (10000005937309,[]),
  (10000006447819,[]),
  (10000007979349,[(18601295384059,13440307)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R285 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009000369,[]),
  (10000009510879,[(27996174157339,145487),(39108769501189,3110273)]),
  (10000001853229,[]),
  (10000002513889,[]),
  (10000003024399,[(18765137592589,4599319),(38403343359769,4930309)]),
  (10000004555929,[(28624456922449,334049),(34556030750629,68076199)]),
  (10000005576949,[(14171502756799,404917537),(14483619381619,84017273)]),
  (10000006087459,[(17778750080479,19027469)]),
  (10000008129499,[]),
  (10000009150519,[(23868296123059,10884649)])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R286 : List (ℕ × List (ℕ × ℕ)) := [
  (10000009661029,[]),
  (10000002003379,[(27989182873039,4519979),(39027371894899,8334713)]),
  (10000002573949,[(36119056214629,696359)]),
  (10000003084459,[(10781235516439,2527489)]),
  (10000003594969,[]),
  (10000005126499,[(15408746264299,480367)]),
  (10000006147519,[]),
  (10000006658029,[]),
  (10000008700069,[(23615812741909,1257119),(33684760240519,13813123)]),
  (10000000021399,[])]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_R287 : List (ℕ × List (ℕ × ℕ)) := [
  (10000000531909,[(10843786264699,3070789),(34787471029699,474983)]),
  (10000004135509,[]),
  (10000005156529,[]),
  (10000005667039,[(27978681772429,1897943)]),
  (10000007709079,[(37680837535729,5527901)]),
  (10000008219589,[]),
  (10000008730099,[(33403993043809,5055023)]),
  (10000000561939,[]),
  (10000001582959,[(35636427748309,163860131)]),
  (10000002093469,[])]

theorem a088647h4a_hxs : ∀ x ∈ a088647h4a_xs, 0 < x := by simp [a088647h4a_xs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4a_hr : a088647h4a_rs.all (a088647h4a_ruleOK (10^14) 223092870) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c0 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R0.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R0 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c1 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R1.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R1 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c2 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R2.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R2 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c3 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R3.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R3 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c4 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R4.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R4 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c5 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R5.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R5 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c6 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R6.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R6 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c7 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R7.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R7 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c8 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R8.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R8 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c9 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R9.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R9 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c10 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R10.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R10 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c11 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R11.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R11 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c12 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R12.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R12 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c13 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R13.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R13 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c14 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R14.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R14 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c15 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R15.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R15 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c16 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R16.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R16 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c17 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R17.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R17 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c18 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R18.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R18 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c19 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R19.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R19 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c20 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R20.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R20 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c21 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R21.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R21 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c22 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R22.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R22 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c23 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R23.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R23 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c24 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R24.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R24 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c25 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R25.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R25 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c26 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R26.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R26 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c27 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R27.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R27 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c28 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R28.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R28 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c29 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R29.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R29 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c30 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R30.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R30 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c31 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R31.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R31 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c32 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R32.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R32 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c33 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R33.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R33 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c34 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R34.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R34 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c35 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R35.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R35 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c36 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R36.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R36 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c37 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R37.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R37 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c38 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R38.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R38 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c39 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R39.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R39 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c40 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R40.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R40 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c41 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R41.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R41 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c42 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R42.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R42 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c43 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R43.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R43 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c44 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R44.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R44 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c45 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R45.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R45 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c46 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R46.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R46 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c47 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R47.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R47 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c48 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R48.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R48 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c49 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R49.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R49 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c50 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R50.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R50 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c51 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R51.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R51 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c52 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R52.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R52 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c53 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R53.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R53 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c54 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R54.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R54 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c55 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R55.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R55 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c56 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R56.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R56 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c57 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R57.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R57 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c58 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R58.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R58 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c59 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R59.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R59 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c60 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R60.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R60 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c61 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R61.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R61 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c62 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R62.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R62 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c63 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R63.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R63 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c64 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R64.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R64 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c65 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R65.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R65 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c66 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R66.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R66 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c67 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R67.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R67 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c68 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R68.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R68 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c69 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R69.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R69 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c70 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R70.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R70 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c71 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R71.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R71 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c72 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R72.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R72 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c73 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R73.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R73 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c74 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R74.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R74 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c75 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R75.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R75 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c76 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R76.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R76 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c77 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R77.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R77 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c78 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R78.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R78 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c79 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R79.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R79 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c80 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R80.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R80 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c81 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R81.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R81 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c82 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R82.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R82 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c83 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R83.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R83 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c84 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R84.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R84 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c85 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R85.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R85 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c86 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R86.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R86 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c87 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R87.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R87 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c88 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R88.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R88 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c89 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R89.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R89 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c90 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R90.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R90 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c91 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R91.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R91 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c92 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R92.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R92 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c93 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R93.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R93 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c94 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R94.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R94 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c95 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R95.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R95 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c96 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R96.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R96 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c97 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R97.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R97 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c98 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R98.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R98 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c99 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R99.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R99 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c100 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R100.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R100 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c101 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R101.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R101 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c102 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R102.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R102 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c103 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R103.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R103 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c104 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R104.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R104 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c105 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R105.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R105 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c106 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R106.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R106 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c107 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R107.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R107 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c108 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R108.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R108 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c109 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R109.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R109 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c110 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R110.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R110 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c111 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R111.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R111 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c112 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R112.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R112 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c113 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R113.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R113 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c114 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R114.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R114 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c115 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R115.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R115 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c116 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R116.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R116 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c117 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R117.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R117 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c118 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R118.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R118 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c119 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R119.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R119 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c120 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R120.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R120 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c121 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R121.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R121 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c122 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R122.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R122 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c123 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R123.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R123 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c124 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R124.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R124 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c125 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R125.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R125 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c126 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R126.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R126 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c127 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R127.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R127 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c128 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R128.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R128 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c129 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R129.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R129 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c130 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R130.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R130 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c131 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R131.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R131 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c132 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R132.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R132 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c133 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R133.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R133 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c134 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R134.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R134 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c135 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R135.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R135 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c136 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R136.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R136 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c137 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R137.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R137 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c138 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R138.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R138 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c139 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R139.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R139 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c140 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R140.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R140 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c141 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R141.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R141 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c142 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R142.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R142 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c143 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R143.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R143 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c144 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R144.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R144 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c145 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R145.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R145 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c146 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R146.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R146 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c147 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R147.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R147 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c148 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R148.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R148 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c149 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R149.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R149 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c150 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R150.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R150 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c151 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R151.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R151 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c152 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R152.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R152 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c153 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R153.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R153 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c154 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R154.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R154 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c155 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R155.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R155 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c156 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R156.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R156 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c157 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R157.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R157 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c158 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R158.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R158 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c159 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R159.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R159 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c160 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R160.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R160 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c161 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R161.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R161 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c162 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R162.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R162 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c163 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R163.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R163 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c164 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R164.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R164 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c165 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R165.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R165 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c166 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R166.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R166 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c167 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R167.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R167 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c168 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R168.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R168 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c169 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R169.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R169 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c170 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R170.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R170 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c171 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R171.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R171 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c172 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R172.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R172 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c173 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R173.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R173 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c174 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R174.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R174 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c175 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R175.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R175 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c176 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R176.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R176 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c177 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R177.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R177 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c178 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R178.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R178 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c179 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R179.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R179 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c180 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R180.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R180 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c181 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R181.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R181 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c182 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R182.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R182 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c183 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R183.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R183 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c184 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R184.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R184 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c185 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R185.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R185 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c186 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R186.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R186 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c187 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R187.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R187 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c188 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R188.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R188 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c189 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R189.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R189 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c190 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R190.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R190 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c191 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R191.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R191 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c192 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R192.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R192 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c193 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R193.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R193 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c194 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R194.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R194 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c195 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R195.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R195 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c196 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R196.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R196 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c197 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R197.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R197 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c198 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R198.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R198 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c199 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R199.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R199 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c200 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R200.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R200 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c201 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R201.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R201 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c202 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R202.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R202 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c203 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R203.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R203 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c204 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R204.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R204 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c205 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R205.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R205 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c206 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R206.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R206 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c207 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R207.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R207 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c208 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R208.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R208 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c209 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R209.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R209 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c210 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R210.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R210 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c211 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R211.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R211 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c212 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R212.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R212 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c213 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R213.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R213 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c214 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R214.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R214 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c215 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R215.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R215 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c216 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R216.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R216 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c217 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R217.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R217 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c218 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R218.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R218 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c219 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R219.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R219 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c220 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R220.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R220 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c221 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R221.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R221 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c222 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R222.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R222 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c223 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R223.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R223 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c224 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R224.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R224 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c225 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R225.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R225 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c226 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R226.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R226 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c227 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R227.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R227 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c228 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R228.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R228 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c229 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R229.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R229 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c230 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R230.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R230 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c231 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R231.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R231 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c232 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R232.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R232 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c233 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R233.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R233 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c234 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R234.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R234 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c235 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R235.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R235 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c236 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R236.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R236 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c237 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R237.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R237 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c238 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R238.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R238 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c239 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R239.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R239 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c240 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R240.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R240 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c241 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R241.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R241 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c242 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R242.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R242 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c243 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R243.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R243 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c244 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R244.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R244 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c245 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R245.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R245 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c246 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R246.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R246 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c247 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R247.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R247 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c248 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R248.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R248 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c249 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R249.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R249 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c250 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R250.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R250 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c251 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R251.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R251 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c252 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R252.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R252 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c253 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R253.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R253 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c254 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R254.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R254 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c255 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R255.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R255 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c256 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R256.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R256 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c257 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R257.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R257 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c258 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R258.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R258 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c259 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R259.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R259 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c260 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R260.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R260 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c261 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R261.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R261 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c262 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R262.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R262 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c263 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R263.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R263 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c264 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R264.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R264 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c265 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R265.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R265 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c266 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R266.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R266 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c267 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R267.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R267 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c268 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R268.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R268 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c269 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R269.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R269 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c270 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R270.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R270 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c271 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R271.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R271 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c272 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R272.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R272 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c273 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R273.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R273 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c274 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R274.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R274 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c275 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R275.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R275 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c276 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R276.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R276 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c277 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R277.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R277 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c278 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R278.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R278 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c279 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R279.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R279 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c280 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R280.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R280 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c281 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R281.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R281 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c282 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R282.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R282 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c283 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R283.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R283 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c284 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R284.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R284 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c285 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R285.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R285 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c286 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R286.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R286 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def a088647h4a_c287 : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R287.map Prod.fst) :=
  a088647h4a_rows_sound (b := (10^14)) (P := a088647h4a_P) (M19 := 9699690) (M := 223092870) (hi := 39999999999999) (w := 134474) a088647h4a_hxs (by norm_num) (by norm_num) (by norm_num) a088647h4a_hr a088647h4a_R287 (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4a_rows : a088647h4a_RowsGood (10^14) a088647h4a_P 9699690 39999999999999 a088647h4a_xs (a088647h4a_R0.map Prod.fst ++ (a088647h4a_R1.map Prod.fst ++ (a088647h4a_R2.map Prod.fst ++ (a088647h4a_R3.map Prod.fst ++ (a088647h4a_R4.map Prod.fst ++ (a088647h4a_R5.map Prod.fst ++ (a088647h4a_R6.map Prod.fst ++ (a088647h4a_R7.map Prod.fst ++ (a088647h4a_R8.map Prod.fst ++ (a088647h4a_R9.map Prod.fst ++ (a088647h4a_R10.map Prod.fst ++ (a088647h4a_R11.map Prod.fst ++ (a088647h4a_R12.map Prod.fst ++ (a088647h4a_R13.map Prod.fst ++ (a088647h4a_R14.map Prod.fst ++ (a088647h4a_R15.map Prod.fst ++ (a088647h4a_R16.map Prod.fst ++ (a088647h4a_R17.map Prod.fst ++ (a088647h4a_R18.map Prod.fst ++ (a088647h4a_R19.map Prod.fst ++ (a088647h4a_R20.map Prod.fst ++ (a088647h4a_R21.map Prod.fst ++ (a088647h4a_R22.map Prod.fst ++ (a088647h4a_R23.map Prod.fst ++ (a088647h4a_R24.map Prod.fst ++ (a088647h4a_R25.map Prod.fst ++ (a088647h4a_R26.map Prod.fst ++ (a088647h4a_R27.map Prod.fst ++ (a088647h4a_R28.map Prod.fst ++ (a088647h4a_R29.map Prod.fst ++ (a088647h4a_R30.map Prod.fst ++ (a088647h4a_R31.map Prod.fst ++ (a088647h4a_R32.map Prod.fst ++ (a088647h4a_R33.map Prod.fst ++ (a088647h4a_R34.map Prod.fst ++ (a088647h4a_R35.map Prod.fst ++ (a088647h4a_R36.map Prod.fst ++ (a088647h4a_R37.map Prod.fst ++ (a088647h4a_R38.map Prod.fst ++ (a088647h4a_R39.map Prod.fst ++ (a088647h4a_R40.map Prod.fst ++ (a088647h4a_R41.map Prod.fst ++ (a088647h4a_R42.map Prod.fst ++ (a088647h4a_R43.map Prod.fst ++ (a088647h4a_R44.map Prod.fst ++ (a088647h4a_R45.map Prod.fst ++ (a088647h4a_R46.map Prod.fst ++ (a088647h4a_R47.map Prod.fst ++ (a088647h4a_R48.map Prod.fst ++ (a088647h4a_R49.map Prod.fst ++ (a088647h4a_R50.map Prod.fst ++ (a088647h4a_R51.map Prod.fst ++ (a088647h4a_R52.map Prod.fst ++ (a088647h4a_R53.map Prod.fst ++ (a088647h4a_R54.map Prod.fst ++ (a088647h4a_R55.map Prod.fst ++ (a088647h4a_R56.map Prod.fst ++ (a088647h4a_R57.map Prod.fst ++ (a088647h4a_R58.map Prod.fst ++ (a088647h4a_R59.map Prod.fst ++ (a088647h4a_R60.map Prod.fst ++ (a088647h4a_R61.map Prod.fst ++ (a088647h4a_R62.map Prod.fst ++ (a088647h4a_R63.map Prod.fst ++ (a088647h4a_R64.map Prod.fst ++ (a088647h4a_R65.map Prod.fst ++ (a088647h4a_R66.map Prod.fst ++ (a088647h4a_R67.map Prod.fst ++ (a088647h4a_R68.map Prod.fst ++ (a088647h4a_R69.map Prod.fst ++ (a088647h4a_R70.map Prod.fst ++ (a088647h4a_R71.map Prod.fst ++ (a088647h4a_R72.map Prod.fst ++ (a088647h4a_R73.map Prod.fst ++ (a088647h4a_R74.map Prod.fst ++ (a088647h4a_R75.map Prod.fst ++ (a088647h4a_R76.map Prod.fst ++ (a088647h4a_R77.map Prod.fst ++ (a088647h4a_R78.map Prod.fst ++ (a088647h4a_R79.map Prod.fst ++ (a088647h4a_R80.map Prod.fst ++ (a088647h4a_R81.map Prod.fst ++ (a088647h4a_R82.map Prod.fst ++ (a088647h4a_R83.map Prod.fst ++ (a088647h4a_R84.map Prod.fst ++ (a088647h4a_R85.map Prod.fst ++ (a088647h4a_R86.map Prod.fst ++ (a088647h4a_R87.map Prod.fst ++ (a088647h4a_R88.map Prod.fst ++ (a088647h4a_R89.map Prod.fst ++ (a088647h4a_R90.map Prod.fst ++ (a088647h4a_R91.map Prod.fst ++ (a088647h4a_R92.map Prod.fst ++ (a088647h4a_R93.map Prod.fst ++ (a088647h4a_R94.map Prod.fst ++ (a088647h4a_R95.map Prod.fst ++ (a088647h4a_R96.map Prod.fst ++ (a088647h4a_R97.map Prod.fst ++ (a088647h4a_R98.map Prod.fst ++ (a088647h4a_R99.map Prod.fst ++ (a088647h4a_R100.map Prod.fst ++ (a088647h4a_R101.map Prod.fst ++ (a088647h4a_R102.map Prod.fst ++ (a088647h4a_R103.map Prod.fst ++ (a088647h4a_R104.map Prod.fst ++ (a088647h4a_R105.map Prod.fst ++ (a088647h4a_R106.map Prod.fst ++ (a088647h4a_R107.map Prod.fst ++ (a088647h4a_R108.map Prod.fst ++ (a088647h4a_R109.map Prod.fst ++ (a088647h4a_R110.map Prod.fst ++ (a088647h4a_R111.map Prod.fst ++ (a088647h4a_R112.map Prod.fst ++ (a088647h4a_R113.map Prod.fst ++ (a088647h4a_R114.map Prod.fst ++ (a088647h4a_R115.map Prod.fst ++ (a088647h4a_R116.map Prod.fst ++ (a088647h4a_R117.map Prod.fst ++ (a088647h4a_R118.map Prod.fst ++ (a088647h4a_R119.map Prod.fst ++ (a088647h4a_R120.map Prod.fst ++ (a088647h4a_R121.map Prod.fst ++ (a088647h4a_R122.map Prod.fst ++ (a088647h4a_R123.map Prod.fst ++ (a088647h4a_R124.map Prod.fst ++ (a088647h4a_R125.map Prod.fst ++ (a088647h4a_R126.map Prod.fst ++ (a088647h4a_R127.map Prod.fst ++ (a088647h4a_R128.map Prod.fst ++ (a088647h4a_R129.map Prod.fst ++ (a088647h4a_R130.map Prod.fst ++ (a088647h4a_R131.map Prod.fst ++ (a088647h4a_R132.map Prod.fst ++ (a088647h4a_R133.map Prod.fst ++ (a088647h4a_R134.map Prod.fst ++ (a088647h4a_R135.map Prod.fst ++ (a088647h4a_R136.map Prod.fst ++ (a088647h4a_R137.map Prod.fst ++ (a088647h4a_R138.map Prod.fst ++ (a088647h4a_R139.map Prod.fst ++ (a088647h4a_R140.map Prod.fst ++ (a088647h4a_R141.map Prod.fst ++ (a088647h4a_R142.map Prod.fst ++ (a088647h4a_R143.map Prod.fst ++ (a088647h4a_R144.map Prod.fst ++ (a088647h4a_R145.map Prod.fst ++ (a088647h4a_R146.map Prod.fst ++ (a088647h4a_R147.map Prod.fst ++ (a088647h4a_R148.map Prod.fst ++ (a088647h4a_R149.map Prod.fst ++ (a088647h4a_R150.map Prod.fst ++ (a088647h4a_R151.map Prod.fst ++ (a088647h4a_R152.map Prod.fst ++ (a088647h4a_R153.map Prod.fst ++ (a088647h4a_R154.map Prod.fst ++ (a088647h4a_R155.map Prod.fst ++ (a088647h4a_R156.map Prod.fst ++ (a088647h4a_R157.map Prod.fst ++ (a088647h4a_R158.map Prod.fst ++ (a088647h4a_R159.map Prod.fst ++ (a088647h4a_R160.map Prod.fst ++ (a088647h4a_R161.map Prod.fst ++ (a088647h4a_R162.map Prod.fst ++ (a088647h4a_R163.map Prod.fst ++ (a088647h4a_R164.map Prod.fst ++ (a088647h4a_R165.map Prod.fst ++ (a088647h4a_R166.map Prod.fst ++ (a088647h4a_R167.map Prod.fst ++ (a088647h4a_R168.map Prod.fst ++ (a088647h4a_R169.map Prod.fst ++ (a088647h4a_R170.map Prod.fst ++ (a088647h4a_R171.map Prod.fst ++ (a088647h4a_R172.map Prod.fst ++ (a088647h4a_R173.map Prod.fst ++ (a088647h4a_R174.map Prod.fst ++ (a088647h4a_R175.map Prod.fst ++ (a088647h4a_R176.map Prod.fst ++ (a088647h4a_R177.map Prod.fst ++ (a088647h4a_R178.map Prod.fst ++ (a088647h4a_R179.map Prod.fst ++ (a088647h4a_R180.map Prod.fst ++ (a088647h4a_R181.map Prod.fst ++ (a088647h4a_R182.map Prod.fst ++ (a088647h4a_R183.map Prod.fst ++ (a088647h4a_R184.map Prod.fst ++ (a088647h4a_R185.map Prod.fst ++ (a088647h4a_R186.map Prod.fst ++ (a088647h4a_R187.map Prod.fst ++ (a088647h4a_R188.map Prod.fst ++ (a088647h4a_R189.map Prod.fst ++ (a088647h4a_R190.map Prod.fst ++ (a088647h4a_R191.map Prod.fst ++ (a088647h4a_R192.map Prod.fst ++ (a088647h4a_R193.map Prod.fst ++ (a088647h4a_R194.map Prod.fst ++ (a088647h4a_R195.map Prod.fst ++ (a088647h4a_R196.map Prod.fst ++ (a088647h4a_R197.map Prod.fst ++ (a088647h4a_R198.map Prod.fst ++ (a088647h4a_R199.map Prod.fst ++ (a088647h4a_R200.map Prod.fst ++ (a088647h4a_R201.map Prod.fst ++ (a088647h4a_R202.map Prod.fst ++ (a088647h4a_R203.map Prod.fst ++ (a088647h4a_R204.map Prod.fst ++ (a088647h4a_R205.map Prod.fst ++ (a088647h4a_R206.map Prod.fst ++ (a088647h4a_R207.map Prod.fst ++ (a088647h4a_R208.map Prod.fst ++ (a088647h4a_R209.map Prod.fst ++ (a088647h4a_R210.map Prod.fst ++ (a088647h4a_R211.map Prod.fst ++ (a088647h4a_R212.map Prod.fst ++ (a088647h4a_R213.map Prod.fst ++ (a088647h4a_R214.map Prod.fst ++ (a088647h4a_R215.map Prod.fst ++ (a088647h4a_R216.map Prod.fst ++ (a088647h4a_R217.map Prod.fst ++ (a088647h4a_R218.map Prod.fst ++ (a088647h4a_R219.map Prod.fst ++ (a088647h4a_R220.map Prod.fst ++ (a088647h4a_R221.map Prod.fst ++ (a088647h4a_R222.map Prod.fst ++ (a088647h4a_R223.map Prod.fst ++ (a088647h4a_R224.map Prod.fst ++ (a088647h4a_R225.map Prod.fst ++ (a088647h4a_R226.map Prod.fst ++ (a088647h4a_R227.map Prod.fst ++ (a088647h4a_R228.map Prod.fst ++ (a088647h4a_R229.map Prod.fst ++ (a088647h4a_R230.map Prod.fst ++ (a088647h4a_R231.map Prod.fst ++ (a088647h4a_R232.map Prod.fst ++ (a088647h4a_R233.map Prod.fst ++ (a088647h4a_R234.map Prod.fst ++ (a088647h4a_R235.map Prod.fst ++ (a088647h4a_R236.map Prod.fst ++ (a088647h4a_R237.map Prod.fst ++ (a088647h4a_R238.map Prod.fst ++ (a088647h4a_R239.map Prod.fst ++ (a088647h4a_R240.map Prod.fst ++ (a088647h4a_R241.map Prod.fst ++ (a088647h4a_R242.map Prod.fst ++ (a088647h4a_R243.map Prod.fst ++ (a088647h4a_R244.map Prod.fst ++ (a088647h4a_R245.map Prod.fst ++ (a088647h4a_R246.map Prod.fst ++ (a088647h4a_R247.map Prod.fst ++ (a088647h4a_R248.map Prod.fst ++ (a088647h4a_R249.map Prod.fst ++ (a088647h4a_R250.map Prod.fst ++ (a088647h4a_R251.map Prod.fst ++ (a088647h4a_R252.map Prod.fst ++ (a088647h4a_R253.map Prod.fst ++ (a088647h4a_R254.map Prod.fst ++ (a088647h4a_R255.map Prod.fst ++ (a088647h4a_R256.map Prod.fst ++ (a088647h4a_R257.map Prod.fst ++ (a088647h4a_R258.map Prod.fst ++ (a088647h4a_R259.map Prod.fst ++ (a088647h4a_R260.map Prod.fst ++ (a088647h4a_R261.map Prod.fst ++ (a088647h4a_R262.map Prod.fst ++ (a088647h4a_R263.map Prod.fst ++ (a088647h4a_R264.map Prod.fst ++ (a088647h4a_R265.map Prod.fst ++ (a088647h4a_R266.map Prod.fst ++ (a088647h4a_R267.map Prod.fst ++ (a088647h4a_R268.map Prod.fst ++ (a088647h4a_R269.map Prod.fst ++ (a088647h4a_R270.map Prod.fst ++ (a088647h4a_R271.map Prod.fst ++ (a088647h4a_R272.map Prod.fst ++ (a088647h4a_R273.map Prod.fst ++ (a088647h4a_R274.map Prod.fst ++ (a088647h4a_R275.map Prod.fst ++ (a088647h4a_R276.map Prod.fst ++ (a088647h4a_R277.map Prod.fst ++ (a088647h4a_R278.map Prod.fst ++ (a088647h4a_R279.map Prod.fst ++ (a088647h4a_R280.map Prod.fst ++ (a088647h4a_R281.map Prod.fst ++ (a088647h4a_R282.map Prod.fst ++ (a088647h4a_R283.map Prod.fst ++ (a088647h4a_R284.map Prod.fst ++ (a088647h4a_R285.map Prod.fst ++ (a088647h4a_R286.map Prod.fst ++ (a088647h4a_R287.map Prod.fst)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) :=
  (a088647h4a_rowsGood_append a088647h4a_c0 (a088647h4a_rowsGood_append a088647h4a_c1 (a088647h4a_rowsGood_append a088647h4a_c2 (a088647h4a_rowsGood_append a088647h4a_c3 (a088647h4a_rowsGood_append a088647h4a_c4 (a088647h4a_rowsGood_append a088647h4a_c5 (a088647h4a_rowsGood_append a088647h4a_c6 (a088647h4a_rowsGood_append a088647h4a_c7 (a088647h4a_rowsGood_append a088647h4a_c8 (a088647h4a_rowsGood_append a088647h4a_c9 (a088647h4a_rowsGood_append a088647h4a_c10 (a088647h4a_rowsGood_append a088647h4a_c11 (a088647h4a_rowsGood_append a088647h4a_c12 (a088647h4a_rowsGood_append a088647h4a_c13 (a088647h4a_rowsGood_append a088647h4a_c14 (a088647h4a_rowsGood_append a088647h4a_c15 (a088647h4a_rowsGood_append a088647h4a_c16 (a088647h4a_rowsGood_append a088647h4a_c17 (a088647h4a_rowsGood_append a088647h4a_c18 (a088647h4a_rowsGood_append a088647h4a_c19 (a088647h4a_rowsGood_append a088647h4a_c20 (a088647h4a_rowsGood_append a088647h4a_c21 (a088647h4a_rowsGood_append a088647h4a_c22 (a088647h4a_rowsGood_append a088647h4a_c23 (a088647h4a_rowsGood_append a088647h4a_c24 (a088647h4a_rowsGood_append a088647h4a_c25 (a088647h4a_rowsGood_append a088647h4a_c26 (a088647h4a_rowsGood_append a088647h4a_c27 (a088647h4a_rowsGood_append a088647h4a_c28 (a088647h4a_rowsGood_append a088647h4a_c29 (a088647h4a_rowsGood_append a088647h4a_c30 (a088647h4a_rowsGood_append a088647h4a_c31 (a088647h4a_rowsGood_append a088647h4a_c32 (a088647h4a_rowsGood_append a088647h4a_c33 (a088647h4a_rowsGood_append a088647h4a_c34 (a088647h4a_rowsGood_append a088647h4a_c35 (a088647h4a_rowsGood_append a088647h4a_c36 (a088647h4a_rowsGood_append a088647h4a_c37 (a088647h4a_rowsGood_append a088647h4a_c38 (a088647h4a_rowsGood_append a088647h4a_c39 (a088647h4a_rowsGood_append a088647h4a_c40 (a088647h4a_rowsGood_append a088647h4a_c41 (a088647h4a_rowsGood_append a088647h4a_c42 (a088647h4a_rowsGood_append a088647h4a_c43 (a088647h4a_rowsGood_append a088647h4a_c44 (a088647h4a_rowsGood_append a088647h4a_c45 (a088647h4a_rowsGood_append a088647h4a_c46 (a088647h4a_rowsGood_append a088647h4a_c47 (a088647h4a_rowsGood_append a088647h4a_c48 (a088647h4a_rowsGood_append a088647h4a_c49 (a088647h4a_rowsGood_append a088647h4a_c50 (a088647h4a_rowsGood_append a088647h4a_c51 (a088647h4a_rowsGood_append a088647h4a_c52 (a088647h4a_rowsGood_append a088647h4a_c53 (a088647h4a_rowsGood_append a088647h4a_c54 (a088647h4a_rowsGood_append a088647h4a_c55 (a088647h4a_rowsGood_append a088647h4a_c56 (a088647h4a_rowsGood_append a088647h4a_c57 (a088647h4a_rowsGood_append a088647h4a_c58 (a088647h4a_rowsGood_append a088647h4a_c59 (a088647h4a_rowsGood_append a088647h4a_c60 (a088647h4a_rowsGood_append a088647h4a_c61 (a088647h4a_rowsGood_append a088647h4a_c62 (a088647h4a_rowsGood_append a088647h4a_c63 (a088647h4a_rowsGood_append a088647h4a_c64 (a088647h4a_rowsGood_append a088647h4a_c65 (a088647h4a_rowsGood_append a088647h4a_c66 (a088647h4a_rowsGood_append a088647h4a_c67 (a088647h4a_rowsGood_append a088647h4a_c68 (a088647h4a_rowsGood_append a088647h4a_c69 (a088647h4a_rowsGood_append a088647h4a_c70 (a088647h4a_rowsGood_append a088647h4a_c71 (a088647h4a_rowsGood_append a088647h4a_c72 (a088647h4a_rowsGood_append a088647h4a_c73 (a088647h4a_rowsGood_append a088647h4a_c74 (a088647h4a_rowsGood_append a088647h4a_c75 (a088647h4a_rowsGood_append a088647h4a_c76 (a088647h4a_rowsGood_append a088647h4a_c77 (a088647h4a_rowsGood_append a088647h4a_c78 (a088647h4a_rowsGood_append a088647h4a_c79 (a088647h4a_rowsGood_append a088647h4a_c80 (a088647h4a_rowsGood_append a088647h4a_c81 (a088647h4a_rowsGood_append a088647h4a_c82 (a088647h4a_rowsGood_append a088647h4a_c83 (a088647h4a_rowsGood_append a088647h4a_c84 (a088647h4a_rowsGood_append a088647h4a_c85 (a088647h4a_rowsGood_append a088647h4a_c86 (a088647h4a_rowsGood_append a088647h4a_c87 (a088647h4a_rowsGood_append a088647h4a_c88 (a088647h4a_rowsGood_append a088647h4a_c89 (a088647h4a_rowsGood_append a088647h4a_c90 (a088647h4a_rowsGood_append a088647h4a_c91 (a088647h4a_rowsGood_append a088647h4a_c92 (a088647h4a_rowsGood_append a088647h4a_c93 (a088647h4a_rowsGood_append a088647h4a_c94 (a088647h4a_rowsGood_append a088647h4a_c95 (a088647h4a_rowsGood_append a088647h4a_c96 (a088647h4a_rowsGood_append a088647h4a_c97 (a088647h4a_rowsGood_append a088647h4a_c98 (a088647h4a_rowsGood_append a088647h4a_c99 (a088647h4a_rowsGood_append a088647h4a_c100 (a088647h4a_rowsGood_append a088647h4a_c101 (a088647h4a_rowsGood_append a088647h4a_c102 (a088647h4a_rowsGood_append a088647h4a_c103 (a088647h4a_rowsGood_append a088647h4a_c104 (a088647h4a_rowsGood_append a088647h4a_c105 (a088647h4a_rowsGood_append a088647h4a_c106 (a088647h4a_rowsGood_append a088647h4a_c107 (a088647h4a_rowsGood_append a088647h4a_c108 (a088647h4a_rowsGood_append a088647h4a_c109 (a088647h4a_rowsGood_append a088647h4a_c110 (a088647h4a_rowsGood_append a088647h4a_c111 (a088647h4a_rowsGood_append a088647h4a_c112 (a088647h4a_rowsGood_append a088647h4a_c113 (a088647h4a_rowsGood_append a088647h4a_c114 (a088647h4a_rowsGood_append a088647h4a_c115 (a088647h4a_rowsGood_append a088647h4a_c116 (a088647h4a_rowsGood_append a088647h4a_c117 (a088647h4a_rowsGood_append a088647h4a_c118 (a088647h4a_rowsGood_append a088647h4a_c119 (a088647h4a_rowsGood_append a088647h4a_c120 (a088647h4a_rowsGood_append a088647h4a_c121 (a088647h4a_rowsGood_append a088647h4a_c122 (a088647h4a_rowsGood_append a088647h4a_c123 (a088647h4a_rowsGood_append a088647h4a_c124 (a088647h4a_rowsGood_append a088647h4a_c125 (a088647h4a_rowsGood_append a088647h4a_c126 (a088647h4a_rowsGood_append a088647h4a_c127 (a088647h4a_rowsGood_append a088647h4a_c128 (a088647h4a_rowsGood_append a088647h4a_c129 (a088647h4a_rowsGood_append a088647h4a_c130 (a088647h4a_rowsGood_append a088647h4a_c131 (a088647h4a_rowsGood_append a088647h4a_c132 (a088647h4a_rowsGood_append a088647h4a_c133 (a088647h4a_rowsGood_append a088647h4a_c134 (a088647h4a_rowsGood_append a088647h4a_c135 (a088647h4a_rowsGood_append a088647h4a_c136 (a088647h4a_rowsGood_append a088647h4a_c137 (a088647h4a_rowsGood_append a088647h4a_c138 (a088647h4a_rowsGood_append a088647h4a_c139 (a088647h4a_rowsGood_append a088647h4a_c140 (a088647h4a_rowsGood_append a088647h4a_c141 (a088647h4a_rowsGood_append a088647h4a_c142 (a088647h4a_rowsGood_append a088647h4a_c143 (a088647h4a_rowsGood_append a088647h4a_c144 (a088647h4a_rowsGood_append a088647h4a_c145 (a088647h4a_rowsGood_append a088647h4a_c146 (a088647h4a_rowsGood_append a088647h4a_c147 (a088647h4a_rowsGood_append a088647h4a_c148 (a088647h4a_rowsGood_append a088647h4a_c149 (a088647h4a_rowsGood_append a088647h4a_c150 (a088647h4a_rowsGood_append a088647h4a_c151 (a088647h4a_rowsGood_append a088647h4a_c152 (a088647h4a_rowsGood_append a088647h4a_c153 (a088647h4a_rowsGood_append a088647h4a_c154 (a088647h4a_rowsGood_append a088647h4a_c155 (a088647h4a_rowsGood_append a088647h4a_c156 (a088647h4a_rowsGood_append a088647h4a_c157 (a088647h4a_rowsGood_append a088647h4a_c158 (a088647h4a_rowsGood_append a088647h4a_c159 (a088647h4a_rowsGood_append a088647h4a_c160 (a088647h4a_rowsGood_append a088647h4a_c161 (a088647h4a_rowsGood_append a088647h4a_c162 (a088647h4a_rowsGood_append a088647h4a_c163 (a088647h4a_rowsGood_append a088647h4a_c164 (a088647h4a_rowsGood_append a088647h4a_c165 (a088647h4a_rowsGood_append a088647h4a_c166 (a088647h4a_rowsGood_append a088647h4a_c167 (a088647h4a_rowsGood_append a088647h4a_c168 (a088647h4a_rowsGood_append a088647h4a_c169 (a088647h4a_rowsGood_append a088647h4a_c170 (a088647h4a_rowsGood_append a088647h4a_c171 (a088647h4a_rowsGood_append a088647h4a_c172 (a088647h4a_rowsGood_append a088647h4a_c173 (a088647h4a_rowsGood_append a088647h4a_c174 (a088647h4a_rowsGood_append a088647h4a_c175 (a088647h4a_rowsGood_append a088647h4a_c176 (a088647h4a_rowsGood_append a088647h4a_c177 (a088647h4a_rowsGood_append a088647h4a_c178 (a088647h4a_rowsGood_append a088647h4a_c179 (a088647h4a_rowsGood_append a088647h4a_c180 (a088647h4a_rowsGood_append a088647h4a_c181 (a088647h4a_rowsGood_append a088647h4a_c182 (a088647h4a_rowsGood_append a088647h4a_c183 (a088647h4a_rowsGood_append a088647h4a_c184 (a088647h4a_rowsGood_append a088647h4a_c185 (a088647h4a_rowsGood_append a088647h4a_c186 (a088647h4a_rowsGood_append a088647h4a_c187 (a088647h4a_rowsGood_append a088647h4a_c188 (a088647h4a_rowsGood_append a088647h4a_c189 (a088647h4a_rowsGood_append a088647h4a_c190 (a088647h4a_rowsGood_append a088647h4a_c191 (a088647h4a_rowsGood_append a088647h4a_c192 (a088647h4a_rowsGood_append a088647h4a_c193 (a088647h4a_rowsGood_append a088647h4a_c194 (a088647h4a_rowsGood_append a088647h4a_c195 (a088647h4a_rowsGood_append a088647h4a_c196 (a088647h4a_rowsGood_append a088647h4a_c197 (a088647h4a_rowsGood_append a088647h4a_c198 (a088647h4a_rowsGood_append a088647h4a_c199 (a088647h4a_rowsGood_append a088647h4a_c200 (a088647h4a_rowsGood_append a088647h4a_c201 (a088647h4a_rowsGood_append a088647h4a_c202 (a088647h4a_rowsGood_append a088647h4a_c203 (a088647h4a_rowsGood_append a088647h4a_c204 (a088647h4a_rowsGood_append a088647h4a_c205 (a088647h4a_rowsGood_append a088647h4a_c206 (a088647h4a_rowsGood_append a088647h4a_c207 (a088647h4a_rowsGood_append a088647h4a_c208 (a088647h4a_rowsGood_append a088647h4a_c209 (a088647h4a_rowsGood_append a088647h4a_c210 (a088647h4a_rowsGood_append a088647h4a_c211 (a088647h4a_rowsGood_append a088647h4a_c212 (a088647h4a_rowsGood_append a088647h4a_c213 (a088647h4a_rowsGood_append a088647h4a_c214 (a088647h4a_rowsGood_append a088647h4a_c215 (a088647h4a_rowsGood_append a088647h4a_c216 (a088647h4a_rowsGood_append a088647h4a_c217 (a088647h4a_rowsGood_append a088647h4a_c218 (a088647h4a_rowsGood_append a088647h4a_c219 (a088647h4a_rowsGood_append a088647h4a_c220 (a088647h4a_rowsGood_append a088647h4a_c221 (a088647h4a_rowsGood_append a088647h4a_c222 (a088647h4a_rowsGood_append a088647h4a_c223 (a088647h4a_rowsGood_append a088647h4a_c224 (a088647h4a_rowsGood_append a088647h4a_c225 (a088647h4a_rowsGood_append a088647h4a_c226 (a088647h4a_rowsGood_append a088647h4a_c227 (a088647h4a_rowsGood_append a088647h4a_c228 (a088647h4a_rowsGood_append a088647h4a_c229 (a088647h4a_rowsGood_append a088647h4a_c230 (a088647h4a_rowsGood_append a088647h4a_c231 (a088647h4a_rowsGood_append a088647h4a_c232 (a088647h4a_rowsGood_append a088647h4a_c233 (a088647h4a_rowsGood_append a088647h4a_c234 (a088647h4a_rowsGood_append a088647h4a_c235 (a088647h4a_rowsGood_append a088647h4a_c236 (a088647h4a_rowsGood_append a088647h4a_c237 (a088647h4a_rowsGood_append a088647h4a_c238 (a088647h4a_rowsGood_append a088647h4a_c239 (a088647h4a_rowsGood_append a088647h4a_c240 (a088647h4a_rowsGood_append a088647h4a_c241 (a088647h4a_rowsGood_append a088647h4a_c242 (a088647h4a_rowsGood_append a088647h4a_c243 (a088647h4a_rowsGood_append a088647h4a_c244 (a088647h4a_rowsGood_append a088647h4a_c245 (a088647h4a_rowsGood_append a088647h4a_c246 (a088647h4a_rowsGood_append a088647h4a_c247 (a088647h4a_rowsGood_append a088647h4a_c248 (a088647h4a_rowsGood_append a088647h4a_c249 (a088647h4a_rowsGood_append a088647h4a_c250 (a088647h4a_rowsGood_append a088647h4a_c251 (a088647h4a_rowsGood_append a088647h4a_c252 (a088647h4a_rowsGood_append a088647h4a_c253 (a088647h4a_rowsGood_append a088647h4a_c254 (a088647h4a_rowsGood_append a088647h4a_c255 (a088647h4a_rowsGood_append a088647h4a_c256 (a088647h4a_rowsGood_append a088647h4a_c257 (a088647h4a_rowsGood_append a088647h4a_c258 (a088647h4a_rowsGood_append a088647h4a_c259 (a088647h4a_rowsGood_append a088647h4a_c260 (a088647h4a_rowsGood_append a088647h4a_c261 (a088647h4a_rowsGood_append a088647h4a_c262 (a088647h4a_rowsGood_append a088647h4a_c263 (a088647h4a_rowsGood_append a088647h4a_c264 (a088647h4a_rowsGood_append a088647h4a_c265 (a088647h4a_rowsGood_append a088647h4a_c266 (a088647h4a_rowsGood_append a088647h4a_c267 (a088647h4a_rowsGood_append a088647h4a_c268 (a088647h4a_rowsGood_append a088647h4a_c269 (a088647h4a_rowsGood_append a088647h4a_c270 (a088647h4a_rowsGood_append a088647h4a_c271 (a088647h4a_rowsGood_append a088647h4a_c272 (a088647h4a_rowsGood_append a088647h4a_c273 (a088647h4a_rowsGood_append a088647h4a_c274 (a088647h4a_rowsGood_append a088647h4a_c275 (a088647h4a_rowsGood_append a088647h4a_c276 (a088647h4a_rowsGood_append a088647h4a_c277 (a088647h4a_rowsGood_append a088647h4a_c278 (a088647h4a_rowsGood_append a088647h4a_c279 (a088647h4a_rowsGood_append a088647h4a_c280 (a088647h4a_rowsGood_append a088647h4a_c281 (a088647h4a_rowsGood_append a088647h4a_c282 (a088647h4a_rowsGood_append a088647h4a_c283 (a088647h4a_rowsGood_append a088647h4a_c284 (a088647h4a_rowsGood_append a088647h4a_c285 (a088647h4a_rowsGood_append a088647h4a_c286 a088647h4a_c287)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4a_main (m : ℕ) (hl : 10000000000000 ≤ m) (hh : m ≤ 39999999999999) : a088647h4a_Good (10^14) a088647h4a_P a088647h4a_xs m :=
  a088647h4a_cover_sound (M := 9699690) (ps := [2, 3, 5, 7, 11, 13, 17, 19]) (by norm_num) (by decide +kernel)
    (by simp [a088647h4a_xs]) (by decide +kernel) (by decide +kernel) a088647h4a_rows m hl hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem a088647h4a_P_small (p : ℕ) (hp : p.Prime) (hd : p ∣ a088647h4a_P) : p ≤ 100000 :=
  a088647h4a_prod_small a088647h4a_gs (by decide +kernel) p hp hd

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a088647_R1_H4_R1.H1 := by
  intro m hlo hhi
  obtain ⟨x, hx, q, hq1, hq2, hmod⟩ := a088647h4a_main m hlo (by omega)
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
    · have := a088647h4a_P_small _ hp (h ▸ hq2)
      omega
