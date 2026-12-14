import OMAReductions.R_oeis_a380317_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a380317.lean (author @deetilya)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_oeis_a380317; its own header below credits the proof's origin), followed by this step's proof.

/-
SPDX-License-Identifier: Apache-2.0
Formal statement by MasonEAX1337 (upstream commit 565e8795caa5149174bad8516384a5f27c5103ed).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/lefttosolve2/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/oeis-a380317.lean
Changes: added source attribution, simplified single-goal tactic sequences, and removed an unused tactic.
-/


namespace OMA.A380
open OMA.S_oeis_a380317
abbrev runBoundary := runStart

def Good (a : ℕ → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ i,
    (∀ j, runBoundary a i ≤ j ∧ j < runBoundary a (i+1) → firstDifference a j = firstDifference a (runBoundary a i)) ∧
    firstDifference a (runBoundary a i) ≠ firstDifference a (runBoundary a (i+1))

lemma good_iff (a : ℕ → ℕ) : Good a ↔ HasOwnRunLengths a := by
  have h (i : ℕ) : runBoundary a (i+1) = runBoundary a i + a i := Finset.sum_range_succ a i
  constructor
  · intro g
    refine ⟨g.1, fun i => ⟨?_, (g.2 i).2.symm⟩⟩
    intro j hj
    exact (g.2 i).1 (runBoundary a i + j) ⟨by omega, by rw [h]; omega⟩
  · intro g
    refine ⟨g.1, fun i => ⟨?_, (g.2 i).2.symm⟩⟩
    intro j hj
    have he := (g.2 i).1 (j-runBoundary a i) (by have := h i; omega)
    change firstDifference a (runBoundary a i+(j-runBoundary a i)) = _ at he
    rwa [show runBoundary a i+(j-runBoundary a i)=j by omega] at he

abbrev State := ℕ × ℤ

def slope (s : State) (l : ℕ) : ℤ :=
  if -(↑(s.1 / l) : ℤ) = s.2 then -(↑(s.1 / l) : ℤ) + 1 else -(↑(s.1 / l) : ℤ)

def step (s : State) (l : ℕ) : State :=
  (s.1 % l + if -(↑(s.1 / l) : ℤ) = s.2 then l else 0, slope s l)

lemma step_val (s : State) (l : ℕ) : ((step s l).1 : ℤ) = s.1 + (l : ℤ) * slope s l := by
  have hd : (↑(s.1 % l) : ℤ) + (l : ℤ) * (s.1 / l : ℕ) = s.1 := by exact_mod_cast Nat.mod_add_div s.1 l
  by_cases h : -(↑(s.1 / l) : ℤ) = s.2
  · simp only [step, slope, h, if_true, Nat.cast_add]
    rw [← h]
    linarith
  · simp only [step, slope, h, if_false, add_zero]
    linarith

lemma slope_ne (s : State) (l : ℕ) : slope s l ≠ s.2 := by unfold slope; split <;> omega
lemma slope_le (s : State) (l : ℕ) : slope s l ≤ 1 := by
  have hn : (0 : ℤ) ≤ (↑(s.1 / l : ℕ) : ℤ) := Int.natCast_nonneg _
  unfold slope
  split <;> omega
lemma slope_min (s : State) {l : ℕ} (hl : 0 < l) {d : ℤ}
    (hd : 0 ≤ (s.1 : ℤ) + (l : ℤ) * d) (hne : d ≠ s.2) : slope s l ≤ d := by
  have he : (↑(s.1 % l) : ℤ) + (l : ℤ) * (s.1 / l : ℕ) = s.1 := by exact_mod_cast Nat.mod_add_div s.1 l
  have hr : (↑(s.1 % l) : ℤ) < l := by exact_mod_cast Nat.mod_lt s.1 hl
  have hmin : -(↑(s.1 / l) : ℤ) ≤ d := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show d ≤ -(↑(s.1 / l) : ℤ) - 1 by omega) (show (0 : ℤ) ≤ l by positivity)
    linarith
  unfold slope
  split <;> omega
lemma line_nonneg (s : State) {l k : ℕ} (hk : k ≤ l) : 0 ≤ (s.1 : ℤ) + (k : ℤ) * slope s l := by
  have he := step_val s l
  have he' : (0 : ℤ) ≤ (step s l).1 := by positivity
  by_cases h : 0 ≤ slope s l
  · positivity
  · have := mul_le_mul_of_nonpos_right (show (k : ℤ) ≤ l by exact_mod_cast hk) (le_of_not_ge h)
    omega
lemma slope_one (s : State) {l : ℕ} (hl : 0 < l) (h : slope s l = 1) : s.1 < l ∧ s.2 = 0 := by
  have h0 : (0 : ℤ) ≤ (↑(s.1/l : ℕ) : ℤ) := Int.natCast_nonneg _
  unfold slope at h
  split at h
  · have hd : s.1/l = 0 := by omega
    exact ⟨Nat.lt_of_div_eq_zero hl hd, by omega⟩
  · omega
lemma up_step {x l : ℕ} (h : x < l) : step (x,0) l = (x+l,1) := by
  simp [step,slope,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
lemma flat_step {x l : ℕ} {p : ℤ} (h : x < l) (hp : p ≠ 0) : step (x,p) l = (x,0) := by
  simp [step,slope,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Ne.symm hp]
lemma down_step {x l : ℕ} {p : ℤ} (h : l ≤ x) (h' : x < 2*l) (hp : p ≠ -1) :
    step (x,p) l = (x-l,-1) := by
  have hd : x/l = 1 := (Nat.div_eq_iff (by omega)).2 (by omega)
  have hm := Nat.mod_add_div x l
  rw [hd, mul_one] at hm
  simp [step,slope,hd,show x%l = x-l by omega,Ne.symm hp]

abbrev Cfg := Array ℕ × ℤ
def val (w : Array ℕ) (j : ℕ) : ℕ := w[j]?.getD 0
def next (c : Cfg) (n : ℕ) : Cfg :=
  let l := val c.1 n + 1
  let x := val c.1 (c.1.size - 1)
  let d := slope (x,c.2) l
  (c.1 ++ Array.ofFn (fun k : Fin l => ((x : ℤ) + (k.val + 1 : ℕ) * d).toNat), d)
def cfg : ℕ → Cfg
  | 0 => (#[0], 1)
  | n+1 => next (cfg n) n
def bnd (n : ℕ) := (cfg n).1.size - 1
def seq (j : ℕ) := val (cfg j).1 j + 1
lemma pos (j : ℕ) : 0 < seq j := by unfold seq; omega
lemma cfg_size (n : ℕ) : (cfg (n+1)).1.size = (cfg n).1.size + val (cfg n).1 n + 1 := by
  simp [cfg,next,Nat.add_assoc]
lemma size_pos (n : ℕ) : 0 < (cfg n).1.size := by
  cases n with
  | zero => decide
  | succ n => rw [cfg_size]; omega
lemma index_le_bnd (n : ℕ) : n ≤ bnd n := by
  induction n with
  | zero => simp [bnd,cfg]
  | succ n ih =>
    change n + 1 ≤ (cfg (n+1)).1.size - 1
    change n ≤ (cfg n).1.size - 1 at ih
    rw [cfg_size]
    have := size_pos n
    omega
lemma val_eq_get {w : Array ℕ} {j : ℕ} (hj : j < w.size) : val w j = w[j] := by
  simp [val, Array.getElem?_eq_getElem hj]
lemma cfg_extend {n j : ℕ} (hj : j ≤ bnd n) : val (cfg (n+1)).1 j = val (cfg n).1 j := by
  have hs : j < (cfg n).1.size := by have := size_pos n; unfold bnd at hj; omega
  have hs' : j < (cfg (n+1)).1.size := by rw [cfg_size]; omega
  rw [val_eq_get hs, val_eq_get hs']
  simp [cfg,next, Array.getElem_append_left hs]
lemma agree {n j : ℕ} (hj : j ≤ bnd n) : seq j = val (cfg n).1 j + 1 := by
  have grow (i : ℕ) : bnd i ≤ bnd (i+1) := by unfold bnd; rw [cfg_size]; omega
  have persist {i k : ℕ} (hik : i ≤ k) (hi : j ≤ bnd i) : val (cfg k).1 j = val (cfg i).1 j := by
    induction k, hik using Nat.le_induction with
    | base => rfl
    | succ k hik ih => rw [cfg_extend (hi.trans ((monotone_nat_of_le_succ grow) hik)), ih]
  unfold seq
  rcases le_total j n with h | h
  · rw [persist h (index_le_bnd j)]
  · rw [persist h hj]
lemma bnd_succ (n : ℕ) : bnd (n+1) = bnd n + seq n := by
  rw [agree (index_le_bnd n)]
  have hp := size_pos n
  unfold bnd
  rw [cfg_size]
  omega
lemma bnd_eq (n : ℕ) : bnd n = runBoundary seq n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bnd_succ, ih]; exact (Finset.sum_range_succ seq n).symm
def st (n : ℕ) : State := (seq (bnd n) - 1, (cfg n).2)
lemma st_start (n : ℕ) : (st n).1+1 = seq (bnd n) := by have := pos (bnd n); change seq (bnd n)-1+1 = _; omega
lemma block (n k : ℕ) (hk : k ≤ seq n) :
    (seq (bnd n + k) : ℤ) = seq (bnd n) + (k : ℤ) * slope (st n) (seq n) := by
  cases k with
  | zero => simp
  | succ k =>
    have hp := size_pos n
    have hb : bnd n + (k+1) = (cfg n).1.size + k := by unfold bnd; omega
    have hlt : bnd n + (k+1) < (cfg (n+1)).1.size := by rw [cfg_size, hb]; rw [agree (index_le_bnd n)] at hk; omega
    rw [agree (show bnd n + (k+1) ≤ bnd (n+1) by rw [bnd_succ]; omega), val_eq_get hlt]
    have hv : (cfg (n+1)).1[bnd n + (k+1)] =
        ((val (cfg n).1 (bnd n) : ℤ) + (k+1 : ℕ) * slope (val (cfg n).1 (bnd n),(cfg n).2) (val (cfg n).1 n + 1)).toNat := by
      simp only [cfg, next, Array.getElem_append, hb]
      rw [dif_neg (by omega)]
      simp [bnd]
    rw [hv, agree (index_le_bnd n), agree (le_refl (bnd n))]
    push_cast
    rw [Int.toNat_of_nonneg]
    · simp [st, agree (le_refl (bnd n))]
      ring
    · convert line_nonneg (st n) hk using 1; simp [st, agree (le_refl (bnd n)), agree (index_le_bnd n)]
lemma st_succ (n : ℕ) : st (n+1) = step (st n) (seq n) := by
  apply Prod.ext
  · have h := block n (seq n) (le_refl _)
    rw [← bnd_succ] at h
    have hp : ((st n).1 : ℤ) = ↑(seq (bnd n)) - 1 := by change (↑(seq (bnd n)-1) : ℤ) = _; rw [Nat.cast_sub (pos _)]; rfl
    have hq : ((st (n+1)).1 : ℤ) = ↑(seq (bnd (n+1))) - 1 := by change (↑(seq (bnd (n+1))-1) : ℤ) = _; rw [Nat.cast_sub (pos _)]; rfl
    apply Int.ofNat_inj.mp
    rw [hq, step_val, hp, h]
    ring
  · change (cfg (n+1)).2 = slope (st n) (seq n)
    simp only [cfg, next, st, agree (index_le_bnd n), agree (le_refl (bnd n)), Nat.add_sub_cancel]
    rfl
lemma cover (i : ℕ) : ∃ n, bnd n ≤ i ∧ i < bnd (n+1) := by
  induction i with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ i ih =>
    obtain ⟨n, h, hi⟩ := ih
    by_cases ht : i + 1 < bnd (n+1)
    · exact ⟨n, by omega, ht⟩
    · refine ⟨n+1, by omega, ?_⟩
      rw [bnd_succ]
      have := pos (n+1)
      omega
lemma diff_in (n i : ℕ) (h₁ : bnd n ≤ i) (h₂ : i < bnd (n+1)) :
    firstDifference seq i = slope (st n) (seq n) := by
  rw [bnd_succ] at h₂
  have h := block n (i-bnd n) (by omega)
  have h' := block n (i-bnd n+1) (by omega)
  rw [show bnd n + (i - bnd n) = i by omega] at h
  rw [show bnd n + (i - bnd n + 1) = i+1 by omega] at h'
  unfold firstDifference
  push_cast at h'
  linarith
lemma valid : Good seq := by
  refine ⟨pos, fun n => ?_⟩
  simp only [← bnd_eq]
  have hzero (i : ℕ) : bnd i < bnd (i+1) := by rw [bnd_succ]; have := pos i; omega
  rw [diff_in n (bnd n) (le_refl _) (hzero n), diff_in (n+1) (bnd (n+1)) (le_refl _) (hzero (n+1))]
  refine ⟨fun j hj => diff_in n j hj.1 hj.2, ?_⟩
  have h := slope_ne (st (n+1)) (seq (n+1))
  rw [st_succ] at h
  exact fun e => by rw [st_succ] at e; exact h e.symm
lemma rise (i : ℕ) : seq (i+1) ≤ seq i + 1 := by
  obtain ⟨n,h,h'⟩ := cover i
  have he := diff_in n i h h'
  have hb := slope_le (st n) (seq n)
  change (seq (i+1) : ℤ) - seq i = _ at he
  omega
lemma first : seq 0 = 1 := by decide
set_option maxRecDepth 60000 in
set_option maxHeartbeats 4000000 in
lemma hit14 : seq 504 = 14 := by
  rw [agree (n := 160) (by decide +kernel)]
  decide +kernel

lemma fixed_line (a : ℕ → ℕ) (ha : Good a) (n k : ℕ) (hk : k ≤ a n) :
    (a (runBoundary a n+k) : ℤ) = a (runBoundary a n) +
      (k : ℤ) * firstDifference a (runBoundary a n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := (ha.2 n).1 (runBoundary a n+k) ⟨by omega, by
      change runBoundary a n+k < (Finset.range (n+1)).sum a
      rw [Finset.sum_range_succ]; change runBoundary a n+k < runBoundary a n+a n; omega⟩
    change (a (runBoundary a n+k+1) : ℤ) - a (runBoundary a n+k) = _ at e
    push_cast
    have := ih (by omega)
    rw [show runBoundary a n+(k+1)=runBoundary a n+k+1 by omega]
    linarith
lemma least (a : ℕ → ℕ) (ha : Good a) (j : ℕ) (hj : ∀ k < j, a k = seq k) (hlt : a j < seq j) : False := by
  cases j with
  | zero => have h := ha.1 0; rw [first] at hlt; omega
  | succ j =>
    change a (j+1) < seq (j+1) at hlt
    have eq (k : ℕ) (hk : k ≤ j) : a k = seq k := hj k (by omega)
    obtain ⟨n,hn,hn'⟩ := cover j
    have hlen : a n = seq n := eq n ((index_le_bnd n).trans hn)
    have base (k : ℕ) (hk : k ≤ n+1) : runBoundary a k = bnd k := by
      rw [bnd_eq]
      apply Finset.sum_congr rfl
      intro x hx
      have := Finset.mem_range.mp hx
      exact eq x (by have := index_le_bnd n; omega)
    let d := firstDifference a
    have dx := (ha.2 n).1 j ⟨by rw [base n (by omega)]; exact hn, by rw [base (n+1) le_rfl]; exact hn'⟩
    change d j = d (runBoundary a n) at dx
    have hy := diff_in n j hn hn'
    have hless : d (runBoundary a n) < slope (st n) (seq n) := by
      rw [← dx, ← hy]
      change (a (j+1) : ℤ) - a j < (seq (j+1) : ℤ) - seq j
      rw [eq j le_rfl]
      omega
    cases n with
    | zero =>
      have hr : slope (st 0) (seq 0) = 0 := by decide
      rw [hr] at hless
      change (a 1 : ℤ) - a 0 < 0 at hless
      have h := eq 0 (by omega)
      rw [first] at h
      have hp := ha.1 1
      omega
    | succ n =>
      have hbl : bnd n < bnd (n+1) := by rw [bnd_succ]; have := pos n; omega
      have hx : d (bnd (n+1)-1) = d (runBoundary a n) := (ha.2 n).1 _ ⟨by rw [base n (by omega)]; omega, by rw [base (n+1) (by omega)]; omega⟩
      have hs := diff_in n (bnd (n+1)-1) (by omega) (by omega)
      have hprev : d (runBoundary a n) = (st (n+1)).2 := by
        rw [← hx, st_succ]
        change d (bnd (n+1)-1) = slope (st n) (seq n)
        rw [← hs]
        change (a (bnd (n+1)-1+1) : ℤ) - a (bnd (n+1)-1) = (seq (bnd (n+1)-1+1) : ℤ) - seq (bnd (n+1)-1)
        rw [eq _ (by omega), eq _ (by omega)]
      have hne : d (runBoundary a (n+1)) ≠ (st (n+1)).2 := by rw [← hprev]; exact (ha.2 n).2.symm
      have fe := fixed_line a ha (n+1) (a (n+1)) le_rfl
      have hp := ha.1 (runBoundary a (n+1) + a (n+1))
      change _ = _ + _ * d (runBoundary a (n+1)) at fe
      have stp := st_start (n+1)
      have hfe : 0 ≤ ((st (n+1)).1 : ℤ) + (seq (n+1) : ℤ) * d (runBoundary a (n+1)) := by
        rw [base (n+1) (by omega), hlen, eq _ hn] at fe
        rw [base (n+1) (by omega), hlen] at hp
        rw [base (n+1) (by omega)]
        omega
      exact (not_lt_of_ge (slope_min (st (n+1)) (pos (n+1)) hfe hne)) hless
lemma canonical : IsA380317 seq := by
  classical
  refine ⟨(good_iff seq).mp valid, fun a ha => ?_⟩
  by_cases e : seq = a
  · exact Or.inl e
  have ex : ∃ j, a j ≠ seq j := by
    by_contra! h
    exact e (funext fun j => (h j).symm)
  let j := Nat.find ex
  have hne : a j ≠ seq j := Nat.find_spec ex
  have hpre (k : ℕ) (hk : k < j) : a k = seq k := by
    by_contra h
    exact (not_le_of_gt hk) (Nat.find_min' ex h)
  exact Or.inr ⟨j, fun k hk => (hpre k hk).symm,
    lt_of_le_of_ne (le_of_not_gt (fun ht => least a ((good_iff a).mpr ha) j hpre ht)) hne.symm⟩

structure Orbit where
  a : ℕ → ℕ
  b : ℕ → ℕ
  s : ℕ → State
  pos : ∀ n, 0 < a n
  start : ∀ n, (s n).1+1 = a (b n)
  boundary : ∀ n, b (n+1) = b n + a n
  update : ∀ n, s (n+1) = step (s n) (a n)
  line : ∀ n k, k ≤ a n → (a (b n+k) : ℤ) = a (b n) + (k : ℤ) * slope (s n) (a n)
  cover : ∀ i, ∃ n, b n ≤ i ∧ i < b (n+1)
  first : a 0 = 1
  rise : ∀ i, a (i+1) ≤ a i+1

def orbit : Orbit := ⟨seq,bnd,st,pos,st_start,bnd_succ,st_succ,block,cover,first,rise⟩

section
variable (o : Orbit) {m : ℕ}
lemma flat_max (cap : ∀ i, o.a i ≤ m) {i : ℕ} (hi : o.a i = m) : slope (o.s i) (o.a i) = 0 := by
  have hp := o.pos (o.b i)
  have hq := o.pos (o.b i+m)
  have h := o.line i m (by omega)
  have hu := cap (o.b i+m)
  have hv := cap (o.b i)
  by_contra! hn
  rcases lt_or_gt_of_ne hn with hn|hn
  · have := mul_le_mul_of_nonneg_left (show slope (o.s i) (o.a i) ≤ -1 by omega) (show (0 : ℤ) ≤ m by positivity)
    omega
  · have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ slope (o.s i) (o.a i) by omega) (show (0 : ℤ) ≤ m by positivity)
    omega
lemma no_adj (cap : ∀ i, o.a i ≤ m) {i : ℕ} (hi : o.a i = m) : o.a (i+1) ≠ m := by
  intro he
  have h := slope_ne (o.s (i+1)) (o.a (i+1))
  rw [flat_max o cap he, o.update, show (step (o.s i) (o.a i)).2 = slope (o.s i) (o.a i) by rfl, flat_max o cap hi] at h
  exact h rfl
lemma run_output {i l x : ℕ} {d : ℤ} {t : State}
    (hl : o.a i = l) (hs : o.s i = t) (he : step t l = (x,d)) :
    o.s (i+1) = (x,d) ∧ o.b (i+1) = o.b i + l ∧
      ∀ k ≤ l, (o.a (o.b i+k) : ℤ) = (t.1 : ℤ)+1+(k : ℤ)*d := by
  refine ⟨by rw [o.update,hs,hl,he], by rw [o.boundary,hl], fun k hk => ?_⟩
  have e := o.line i k (by omega)
  have h := o.start i
  rw [hs] at h e
  rw [hl] at e
  have hd : slope t l = d := congrArg Prod.snd he
  rw [hd] at e
  omega
lemma peak_state (cap : ∀ i, o.a i ≤ m) (hm : 6 ≤ m) {i : ℕ}
    (ha : o.a i = m-2) (hb : o.a (i+1) = m-1) (hc : o.a (i+2) = m) : o.s i = (1,0) := by
  have p := flat_max o cap hc
  let q := slope (o.s (i+1)) (o.a (i+1))
  have hq : q ≠ 0 := by
    have h := slope_ne (o.s (i+2)) (o.a (i+2))
    rw [p, o.update (i+1)] at h
    exact Ne.symm h
  have he := o.line (i+1) (o.a (i+1)) le_rfl
  rw [← o.boundary] at he
  change (o.a (o.b (i+2)) : ℤ) = o.a (o.b (i+1)) + (o.a (i+1) : ℤ) * q at he
  have hbeg := o.pos (o.b (i+1))
  have hend := o.pos (o.b (i+2))
  have ubeg := cap (o.b (i+1))
  have uend := cap (o.b (i+2))
  have qneg : q < 0 := by
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ q by omega) (show (0 : ℤ) ≤ o.a (i+1) by positivity)
    have hendm : o.a (o.b (i+2)) = m := by omega
    have e := o.line (i+2) 1 (by omega)
    rw [p] at e
    exact no_adj o cap hendm (by omega)
  have e : o.a (o.b (i+1)) = m := by
    have hmul := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (show (0 : ℤ) ≤ o.a (i+1) by positivity)
    omega
  let d := slope (o.s i) (o.a i)
  have hd : 0 < d := by
    by_contra! h
    have hp := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ o.a i by positivity) h
    have hf := o.line i (o.a i) le_rfl
    rw [← o.boundary, e] at hf
    change (m : ℤ) = o.a (o.b i) + (o.a i : ℤ) * d at hf
    have hh := cap (o.b i)
    have hm' : o.a (o.b i) = m := by omega
    have hj := o.line i 1 (by omega)
    have hd' : d = 0 := by
      by_contra! h0
      have hmul := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) (show (0 : ℤ) ≤ o.a i by positivity)
      omega
    have hd'' : slope (o.s i) (o.a i) = 0 := hd'
    rw [hd''] at hj
    exact no_adj o cap hm' (by omega)
  have hd' : d = 1 := by have := slope_le (o.s i) (o.a i); change d ≤ 1 at this; omega
  have hsnd := (slope_one _ (o.pos i) hd').2
  have hf := o.line i (o.a i) le_rfl
  rw [← o.boundary, e] at hf
  change (m : ℤ) = o.a (o.b i) + (o.a i : ℤ) * d at hf
  have hs := o.start i
  exact Prod.ext (by rw [hd'] at hf; omega) hsnd
lemma initial_peak (cap : ∀ i, o.a i ≤ m) (hm : 14 ≤ m) (ex : ∃ j, o.a j = m) :
    ∃ i, o.a i = m-2 ∧ o.a (i+1) = m-1 ∧ o.a (i+2) = m := by
  obtain ⟨j,hj⟩ := ex
  have hj' : j ≠ 0 := by rintro rfl; have := o.first; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'
  change o.a (j+1) = m at hj
  have hp : o.a j = m-1 := by
    have hh := o.rise j
    have hb := cap j
    by_contra! h
    exact no_adj o cap (show o.a j=m by omega) hj
  obtain ⟨n,hn,h'n⟩ := o.cover j
  have he := o.boundary n
  have h₀ := o.line n (j-o.b n) (by omega)
  have h₁ := o.line n (j-o.b n+1) (by omega)
  rw [show o.b n+(j-o.b n)=j by omega, hp] at h₀
  rw [show o.b n+(j-o.b n+1)=j+1 by omega, hj] at h₁
  rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] at h₀
  have hd : slope (o.s n) (o.a n) = 1 := by push_cast at h₁; linarith
  have hL := o.line n (o.a n) le_rfl
  rw [hd] at hL h₁
  have hcap := cap (o.b n+o.a n)
  have hx := (slope_one _ (o.pos n) hd).1
  have hs := o.start n
  have hl : j-o.b n+1 = o.a n := by push_cast at h₁; omega
  have hh : o.b n+1 ≤ j := by push_cast at h₁; omega
  have h₂ := o.line n (j-1-o.b n) (by omega)
  rw [show o.b n+(j-1-o.b n)=j-1 by omega, hd] at h₂
  have e : o.a (j-1) = m-2 := by
    rw [hd] at h₀
    have hsub : j-1-o.b n+1 = j-o.b n := by omega
    omega
  refine ⟨j-1,e,?_,?_⟩
  · rw [show j-1+1=j by omega,hp]
  · rw [show j-1+2=j+1 by omega,hj]
lemma seed (cap : ∀ i, o.a i ≤ m) (hm : 14 ≤ m) (ex : ∃ j, o.a j = m) :
    ∃ i, o.a i = m-2 ∧ o.a (i+1) = m-1 ∧ ∀ k ≤ 4, o.a (i+2+k) = m-k := by
  obtain ⟨i,ha,hb,hc⟩ := initial_peak o cap hm ex
  have h := peak_state o cap (by omega) ha hb hc
  obtain ⟨s₁,b₁,l₀⟩ := run_output o ha h (up_step (by omega))
  rw [show 1+(m-2)=m-1 by omega] at s₁
  obtain ⟨_,_,l₁⟩ := run_output o hb s₁ (down_step (by omega) (by omega) (by norm_num))
  have e₀ := l₀ (m-4) (by omega)
  have e₁ := l₀ (m-3) (by omega)
  norm_num at e₀ e₁
  refine ⟨o.b (i+1)-2,?_,?_,?_⟩
  · rw [show o.b (i+1)-2=o.b i+(m-4) by omega]; omega
  · rw [show o.b (i+1)-2+1=o.b i+(m-3) by omega]; omega
  · intro k hk
    have e := l₁ k (by omega)
    norm_num at e
    rw [show o.b (i+1)-2+2+k=o.b (i+1)+k by omega]
    omega

structure Terrain (o : Orbit) (m : ℕ) where
  j : ℕ
  k : ℕ
  below1 : ∀ t < m-2, o.a (j+t) = m-1-t
  below2 : ∀ t < m-3, o.a (k+t) = m-1-t
  ones : ∀ t < m+1, o.a (j+(m-2)+t) = 1
  twos : ∀ t < m-2, o.a (k+(m-3)+t) = 2
  asc1 : ∀ t, 2 ≤ t → t ≤ m → o.a (j+(m-2)+(m+1)+(t-2)) = t
  asc2 : ∀ t, 3 ≤ t → t ≤ m-2 → o.a (k+(m-3)+(m-2)+(t-3)) = t
  triple1 : o.a (j-3)=m-2 ∧ o.a (j-2)=m-1 ∧ o.a (j-1)=m
  jge : 3 ≤ j
  kform : k = j+(m-2)+(m+1)+(m-2)+1

def terrain (hm : 14 ≤ m) {i : ℕ} (h₀ : o.a i = m-2) (h₁ : o.a (i+1) = m-1)
    (hdesc : ∀ k ≤ 4, o.a (i+2+k) = m-k) (hs : o.s i = (1,0)) : Terrain o m := by
  have h₂ : o.a (i+2) = m := by simpa using hdesc 0 (by omega)
  have h₃ : o.a (i+3) = m-1 := hdesc 1 (by omega)
  have h₄ : o.a (i+4) = m-2 := hdesc 2 (by omega)
  have h₅ : o.a (i+5) = m-3 := hdesc 3 (by omega)
  have h₆ : o.a (i+6) = m-4 := hdesc 4 (by omega)
  obtain ⟨s₁,b₁,l₀⟩ := run_output o h₀ hs (up_step (by omega))
  rw [show 1+(m-2)=m-1 by omega] at s₁
  obtain ⟨s₂,b₂,l₁⟩ := run_output o h₁ s₁ (down_step (by omega) (by omega) (by norm_num))
  change o.b (i+2)=o.b (i+1)+(m-1) at b₂
  rw [Nat.sub_self] at s₂
  obtain ⟨s₃,b₃,l₂⟩ := run_output o h₂ s₂ (flat_step (by omega) (by norm_num))
  change o.b (i+3)=o.b (i+2)+m at b₃
  obtain ⟨s₄,b₄,l₃⟩ := run_output o h₃ s₃ (up_step (by omega))
  change o.b (i+4)=o.b (i+3)+(m-1) at b₄
  rw [Nat.zero_add] at s₄
  obtain ⟨s₅,b₅,l₄⟩ := run_output o h₄ s₄ (down_step (by omega) (by omega) (by norm_num))
  change o.b (i+5)=o.b (i+4)+(m-2) at b₅
  rw [show m-1-(m-2)=1 by omega] at s₅
  obtain ⟨s₆,b₆,l₅⟩ := run_output o h₅ s₅ (flat_step (by omega) (by norm_num))
  change o.b (i+6)=o.b (i+5)+(m-3) at b₆
  obtain ⟨_,_,l₆⟩ := run_output o h₆ s₆ (up_step (by omega))
  refine ⟨o.b (i+1)+1,o.b (i+4)+1,?_,?_,?_,?_,?_,?_,?_,by omega,by omega⟩
  · intro t ht
    have e := l₁ (t+1) (by omega)
    rw [show o.b (i+1)+1+t = o.b (i+1)+(t+1) by omega]
    norm_num at e
    omega
  · intro t ht
    have e := l₄ (t+1) (by omega)
    rw [show o.b (i+4)+1+t = o.b (i+4)+(t+1) by omega]
    norm_num at e
    omega
  · intro t ht
    rw [show o.b (i+1)+1+(m-2)+t = o.b (i+2)+t by omega]
    have e := l₂ t (by omega)
    norm_num at e
    omega
  · intro t ht
    rw [show o.b (i+4)+1+(m-3)+t = o.b (i+5)+t by omega]
    have e := l₅ t (by omega)
    norm_num at e
    omega
  · intro t ht htm
    rw [show o.b (i+1)+1+(m-2)+(m+1)+(t-2)=o.b (i+3)+(t-1) by omega]
    have e := l₃ (t-1) (by omega)
    norm_num at e
    omega
  · intro t ht htm
    rw [show o.b (i+4)+1+(m-3)+(m-2)+(t-3)=o.b (i+6)+(t-2) by omega]
    have e := l₆ (t-2) (by omega)
    norm_num at e
    omega
  · have e₀ := l₀ (m-4) (by omega)
    have e₁ := l₀ (m-3) (by omega)
    have e₂ := l₀ (m-2) (by omega)
    norm_num at e₀ e₁ e₂
    refine ⟨?_,?_,?_⟩
    · rw [show o.b (i+1)+1-3 = o.b i+(m-4) by omega]; omega
    · rw [show o.b (i+1)+1-2 = o.b i+(m-3) by omega]; omega
    · rw [show o.b (i+1)+1-1 = o.b i+(m-2) by omega]; omega

lemma after_peak (cap : ∀ i, o.a i ≤ m) (hm : 6 ≤ m) {i : ℕ}
    (ha : o.a i = m-2) (hb : o.a (i+1) = m-1) (hc : o.a (i+2) = m) : o.s (i+3) = (0,0) := by
  rw [show i+3=(i+2)+1 by omega, o.update, hc, show i+2=(i+1)+1 by omega, o.update, hb, o.update, ha,
    peak_state o cap hm ha hb hc, up_step (by omega : 1 < m-2), show 1+(m-2)=m-1 by omega,
    down_step (x := m-1) (l := m-1) (p := 1) le_rfl (by omega) (by norm_num), Nat.sub_self,
    flat_step (p := -1) (by omega : 0 < m) (by norm_num)]
end

def walk (g : ℕ → ℕ) : ℕ → ℕ → State → State
  | 0, _, s => s
  | n+1, j, s => walk g n (g j) (step s j)
abbrev descend := walk (fun j => j-1)
abbrev repeatStep (l n : ℕ) (s : State) := walk id n l s
def D (m : ℕ) : State := descend (m-3) (m-1) (0,0)
lemma down_cycle (j x n : ℕ) (hx : x+4 ≤ j) : descend (n+3) j (x,0) = descend n (j-3) (x+1,0) := by
  change descend n (j-1-1-1) (step (step (step (x,0) j) (j-1)) (j-1-1)) = _
  rw [up_step (by omega : x < j),
    down_step (x := x+j) (l := j-1) (p := 1) (by omega) (by omega) (by norm_num),
    show x+j-(j-1) = x+1 by omega,
    flat_step (x := x+1) (l := j-1-1) (p := -1) (by omega) (by norm_num),
    show j-1-1-1 = j-3 by omega]
lemma D_jump (m : ℕ) (hm : 3 ≤ m) : D (4*m+5) = D m := by
  have hd (k : ℕ) (hk : k ≤ m+1) : D (4*m+5) = descend (4*m+2-3*k) (4*m+4-3*k) (k,0) := by
    induction k with
    | zero => simp only [D, Nat.mul_zero, Nat.sub_zero]; rw [show 4*m+5-3 = 4*m+2 by omega, show 4*m+5-1 = 4*m+4 by omega]
    | succ k ih =>
      rw [ih (by omega), show 4*m+2-3*k = (4*m+2-3*(k+1))+3 by omega, down_cycle _ _ _ (by omega),
        show 4*m+4-3*k-3 = 4*m+4-3*(k+1) by omega]
  rw [hd (m+1) le_rfl, show 4*m+2-3*(m+1) = (m-3)+2 by omega, show 4*m+4-3*(m+1) = m+1 by omega]
  change descend (m-3) (m+1-1-1) (step (step (m+1,0) (m+1)) (m+1-1)) = D m
  rw [down_step (x := m+1) (l := m+1) (p := 0) le_rfl (by omega) (by norm_num), Nat.sub_self,
    flat_step (x := 0) (p := -1) (by omega : 0 < m+1-1) (by norm_num)]
  rfl

def phase (x l n : ℕ) : State := if n % 3 = 0 then (x,-1) else if n % 3 = 1 then (x,0) else (x+l,1)
lemma phase_succ {x l : ℕ} (hx : x < l) (n : ℕ) : step (phase x l n) l = phase x l (n+1) := by
  rcases show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega with h|h|h
  · simp [phase,h,show (n+1)%3=1 by omega,flat_step hx (p := -1) (by norm_num)]
  · simp [phase,h,show (n+1)%3=2 by omega,up_step hx]
  · simp [phase,h,show (n+1)%3=0 by omega,down_step (p := 1) (by omega : l ≤ x+l) (by omega) (by norm_num)]
lemma repeatPhase {x l : ℕ} (hx : x < l) (n k : ℕ) : repeatStep l n (phase x l k) = phase x l (k+n) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change repeatStep l n (step (phase x l k) l) = phase x l (k+(n+1))
    rw [phase_succ hx,ih,show k+1+n = k+(n+1) by omega]
lemma repeat_add (l m n : ℕ) (s : State) : repeatStep l (m+n) s = repeatStep l n (repeatStep l m s) := by
  induction m generalizing s with
  | zero => simp [walk]
  | succ m ih =>
    rw [show m+1+n = (m+n)+1 by omega]
    change repeatStep l (m+n) (step s l) = repeatStep l n (repeatStep l m (step s l))
    exact ih _
lemma one_cycle (s : State) : ∃ k, repeatStep 1 3 s = phase 0 1 k := by
  obtain ⟨x,p⟩ := s
  change ∃ k, step (step (step (x,p) 1) 1) 1 = phase 0 1 k
  by_cases hd : -(x : ℤ) = p
  · have he : step (x,p) 1 = (1, -(x : ℤ)+1) := by simp [step,slope,hd,Nat.mod_one]
    rw [he]
    by_cases h : -(x : ℤ)+1 = -1
    · rw [h]; exact ⟨0, by decide⟩
    · rw [down_step (x := 1) (l := 1) (by decide) (by decide) h]; exact ⟨1, by decide⟩
  · have he : step (x,p) 1 = (0, -(x : ℤ)) := by simp [step,slope,hd,Nat.mod_one]
    rw [he]
    by_cases h : x = 0
    · subst x; exact ⟨0, by decide⟩
    · rw [flat_step (x := 0) (l := 1) (by decide) (show -(x : ℤ) ≠ 0 by omega)]; exact ⟨2, by decide⟩
lemma phases_contra (m : ℕ) (hm : 14 ≤ m)
    (h : (D m = (0,-1) ∧ repeatStep 1 (m+1) (step (D m) 2) = (0,-1) ∧ repeatStep 2 (m-2) (D m) = (0,0)) ∨
         (D m = (1,-1) ∧ repeatStep 1 (m+1) (step (D m) 2) = (1,1) ∧ repeatStep 2 (m-2) (D m) = (1,0)) ∨
         (D m = (2,0) ∧ repeatStep 1 (m+1) (step (D m) 2) = (0,0) ∧ repeatStep 2 (m-2) (D m) = (2,1))) : False := by
  rcases h with ⟨e,a,b⟩|⟨e,a,b⟩|⟨e,a,b⟩
  · rw [e, show step (0,-1) 2 = phase 0 1 1 by decide, repeatPhase (by decide)] at a
    rw [e, show ((0,-1) : State) = phase 0 2 0 by decide, repeatPhase (by decide)] at b
    simp only [phase] at a b
    repeat' first | split at a | split at b
    all_goals simp only [Prod.mk.injEq] at a b; omega
  · rw [e, show step (1,-1) 2 = (1,0) by decide] at a
    change repeatStep 1 m (step (1,0) 1) = _ at a
    rw [show step (1,0) 1 = phase 0 1 0 by decide, repeatPhase (by decide)] at a
    rw [e, show ((1,-1) : State) = phase 1 2 0 by decide, repeatPhase (by decide)] at b
    simp only [phase] at a b
    repeat' first | split at a | split at b
    all_goals simp only [Prod.mk.injEq] at a b; omega
  · rw [e, show step (2,0) 2 = phase 0 1 0 by decide, repeatPhase (by decide)] at a
    rw [e, show m-2 = (m-3)+1 by omega] at b
    change repeatStep 2 (m-3) (step (2,0) 2) = _ at b
    rw [show step (2,0) 2 = phase 0 2 0 by decide, repeatPhase (by decide)] at b
    simp only [phase] at a b
    repeat' first | split at a | split at b
    all_goals simp only [Prod.mk.injEq] at a b; omega

def jump (r : ℕ) : ℕ → ℕ
  | 0 => r
  | k+1 => 4*jump r k+2
lemma jump_ge (r k : ℕ) : r ≤ jump r k := by induction k <;> simp only [jump] at * <;> omega
lemma jump_shift (r k : ℕ) : jump r (k+1) = jump (4*r+2) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [jump] at ih ⊢; omega
lemma jump_inj {r t n m : ℕ} (hr : 3 ≤ r) (hr' : r ≤ 10) (ht : 3 ≤ t) (ht' : t ≤ 10)
    (he : jump r n = jump t m) : r = t := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact he
    | succ m => have := jump_ge t m; simp only [jump] at he; omega
  | succ n ih =>
    cases m with
    | zero => have := jump_ge r n; simp only [jump] at he; omega
    | succ m => simp only [jump] at he; exact ih (m := m) (by omega)
lemma up_cycle {s : ℕ → State} {h r : ℕ} (hr : 3 ≤ r) (h0 : s r = (0,0))
    (rec : ∀ j, r ≤ j → j ≤ h → s (j+1) = step (s j) j) :
    ∀ k, k ≤ r → r+2+3*k ≤ h+1 → s (r+2+3*k) = (r-k,0) := by
  intro k
  induction k with
  | zero =>
    intro _ hlt
    simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    rw [show r+2 = (r+1)+1 by omega, rec (r+1) (by omega) (by omega), rec r le_rfl (by omega),
      h0, up_step (show 0<r by omega), Nat.zero_add, flat_step (by omega) (by norm_num)]
  | succ k ih =>
    intro hk hlt
    let j := r+2+3*k
    have hj : s j = (r-k,0) := ih (by omega) (by omega)
    have e₁ : s (j+1) = (r-k+j,1) := by
      rw [rec j (by dsimp [j]; omega) (by dsimp [j] at *; omega), hj, up_step (by dsimp [j]; omega)]
    have e₂ : s (j+2) = (r-k-1,-1) := by
      rw [show j+2 = (j+1)+1 by omega, rec (j+1) (by dsimp [j]; omega) (by dsimp [j] at *; omega), e₁,
        down_step (by omega) (by dsimp [j]; omega) (by norm_num)]
      congr 1; omega
    have e₃ : s (j+3) = (r-k-1,0) := by
      rw [show j+3 = (j+2)+1 by omega, rec (j+2) (by dsimp [j]; omega) (by dsimp [j] at *; omega), e₂,
        flat_step (by dsimp [j]; omega) (by norm_num)]
    convert e₃ using 2 <;> (try dsimp [j]) <;> omega
lemma jump_cross (r h : ℕ) (hr : 3 ≤ r) (hh : r ≤ h) : ∃ k, jump r k ≤ h ∧ h < jump r (k+1) := by
  have gt (k : ℕ) : k+r ≤ jump r k := by
    induction k with
    | zero => simp [jump]
    | succ k ih => simp only [jump]; omega
  have ex : ∃ k, h < jump r k := ⟨h+1, by have := gt (h+1); omega⟩
  have hs := Nat.find_spec ex
  cases he : Nat.find ex with
  | zero => rw [he] at hs; simp [jump] at hs; omega
  | succ k =>
    refine ⟨k, ?_, he ▸ hs⟩
    by_contra! hc
    have := Nat.find_min' ex hc
    omega
lemma near_jump {s : ℕ → State} {h r : ℕ} (hr : 3 ≤ r) (hh : r ≤ h) (h0 : s r = (0,0))
    (rec : ∀ j, r ≤ j → j ≤ h → s (j+1) = step (s j) j)
    (cap : ∀ j ≤ h+1, (s j).1 < h+2) :
    ∃ k, h-2 ≤ jump r k ∧ jump r k ≤ h+7 ∧ (s h = (1,0) → jump r k = h+3) := by
  obtain ⟨i, hil, hiu⟩ := jump_cross r h hr hh
  have hz (k : ℕ) (hk : jump r k ≤ h) : s (jump r k) = (0,0) := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      simp only [jump] at hk ⊢
      have hge := jump_ge r k
      have e := up_cycle (hr.trans hge) (ih (by omega)) (fun j hj hj' => rec j (hge.trans hj) hj') (jump r k) le_rfl (by omega)
      rwa [Nat.sub_self, show jump r k+2+3*jump r k = 4*jump r k+2 by omega] at e
  let R := jump r i
  have hg : r ≤ R := jump_ge r i
  change R ≤ h at hil
  change h < 4*R+2 at hiu
  have hR : s R = (0,0) := hz i hil
  have h1 : s (R+1) = (R,1) := by rw [rec R hg hil,hR,up_step (by omega),Nat.zero_add]
  by_cases small : h < R+2
  · refine ⟨i, by change h-2 ≤ R; omega, by change R ≤ h+7; omega, ?_⟩
    intro hs
    rcases show h = R ∨ h = R+1 by omega with he|he <;> rw [he] at hs
    · rw [hR] at hs; simp at hs
    · rw [h1] at hs; simp at hs
  · let k := (h-(R+2))/3
    let j := R+2+3*k
    have hkl : k < R := by dsimp [k]; omega
    have hj : j ≤ h ∧ h ≤ j+2 := by dsimp [j,k]; omega
    have hrec (v : ℕ) (hv : R ≤ v) (hv' : v ≤ h) := rec v (hg.trans hv) hv'
    have e := up_cycle (hr.trans hg) hR hrec k (by omega) (by dsimp [j] at hj; omega)
    change s j = (R-k,0) at e
    have e₁ : s (j+1) = (R-k+j,1) := by rw [hrec j (by dsimp [j]; omega) hj.1, e, up_step (by dsimp [j]; omega)]
    have ht := cap (j+1) (by omega)
    rw [e₁] at ht
    change R-k+j < h+2 at ht
    refine ⟨i+1, ?_, ?_, ?_⟩
    · change h-2 ≤ 4*R+2; omega
    · change 4*R+2 ≤ h+7; dsimp [j] at hj ht; omega
    · change s h = (1,0) → 4*R+2 = h+3
      intro he
      rcases show h = j ∨ h = j+1 ∨ h = j+2 by omega with hh'|hh'|hh'
      · rw [hh',e] at he
        have : R-k=1 := congrArg Prod.fst he
        dsimp [j] at hh'; omega
      · rw [hh',e₁] at he; simp at he
      · have e₂ : s (j+2) = (R-k-1,-1) := by
          rw [show j+2=(j+1)+1 by omega, hrec (j+1) (by dsimp [j]; omega) (by omega), e₁,
            down_step (by omega) (by dsimp [j]; omega) (by norm_num)]
          congr 1; omega
        rw [hh',e₂] at he; simp at he
lemma near_match {m r t n k : ℕ} (hr : 3 ≤ r) (ht' : t ≤ 10)
    (hn : 2 ≤ n) (e : jump r n = m+1) (el : m-4 ≤ jump t k) (eu : jump t k ≤ m+5) : jump r n = jump t k := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hn
  have hu' : n=u+2 := by omega
  rw [hu'] at e
  simp only [jump] at e
  have hl := jump_ge r u
  have hk : 2 ≤ k := by by_contra! hc; interval_cases k <;> simp only [jump] at el <;> omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hk
  have hv' : k=v+2 := by omega
  rw [hv'] at el eu
  rw [hu', hv']
  simp only [jump] at el eu ⊢
  omega
lemma D_family (r n : ℕ) (hr : 4 ≤ r) : D (jump r n-1) = D (r-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [jump]
    have h := jump_ge r n
    rw [show 4*jump r n+2-1=4*(jump r n-1)+5 by omega, D_jump _ (by omega), ih]

lemma walk_eq {g : ℕ → ℕ} {a : ℕ → ℕ} {s : ℕ → State}
    (rec : ∀ j, s (j+1) = step (s j) (a j)) {l n b : ℕ}
    (h : ∀ k<n, a (b+k) = (g^[k]) l) : s (b+n) = walk g n l (s b) := by
  induction n generalizing b l with
  | zero => rfl
  | succ n ih =>
    have e : a b = l := by simpa using h 0 (by omega)
    rw [show b+(n+1)=b+1+n by omega, ih (b := b+1) (l := g l), rec, e]
    · rfl
    · intro k hk
      rw [show b+1+k=b+(k+1) by omega, h (k+1) (by omega), Function.iterate_succ_apply]
lemma asc_exact {s : ℕ → State} {l r : ℕ} (hl : l ≤ r)
    (h : ∀ j, l ≤ j → j < r → s (j+1)=step (s j) j) : s r = walk Nat.succ (r-l) l (s l) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_sub_cancel_left]
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [show l+(n+1)=l+1+n by omega, ih (l := l+1) (by omega), h l le_rfl (by omega)]
    · rfl
    · intro j hj hj'; exact h j (by omega) (by omega)
lemma iter_dec (l k : ℕ) : ((fun j : ℕ => j-1)^[k]) l = l-k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih]; omega

def tableA : List (State × ℕ) := [((0,-1),3),((1,1),6),((0,0),10)]
def tableB : List (State × ℕ) := [((0,-1),4),((0,0),3),((2,1),10),((1,-1),7),((1,0),6),((3,1),5)]
lemma tableA_phase (k : ℕ) : ∃ r, (phase 0 1 k,r) ∈ tableA := by
  rcases show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega with h|h|h
  · exact ⟨3, by simp [phase,h,tableA]⟩
  · exact ⟨10, by simp [phase,h,tableA]⟩
  · exact ⟨6, by simp [phase,h,tableA]⟩
lemma tableB_phase {x : ℕ} (hx : x ≤ 1) (k : ℕ) : ∃ r, (phase x 2 k,r) ∈ tableB := by
  rcases show x=0 ∨ x=1 by omega with rfl|rfl <;>
    rcases show k%3=0 ∨ k%3=1 ∨ k%3=2 by omega with h|h|h
  · exact ⟨4, by simp [phase,h,tableB]⟩
  · exact ⟨3, by simp [phase,h,tableB]⟩
  · exact ⟨10, by simp [phase,h,tableB]⟩
  · exact ⟨7, by simp [phase,h,tableB]⟩
  · exact ⟨6, by simp [phase,h,tableB]⟩
  · exact ⟨5, by simp [phase,h,tableB]⟩
lemma tableA_check {p : State × ℕ} (hp : p ∈ tableA) :
    3 ≤ p.2 ∧ p.2 ≤ 10 ∧ walk Nat.succ (p.2-2) 2 p.1 = (0,0) := by
  simp only [tableA,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;> decide
lemma tableB_check {p : State × ℕ} (hp : p ∈ tableB) :
    3 ≤ p.2 ∧ p.2 ≤ 10 ∧ walk Nat.succ (p.2-3) 3 p.1 = (0,0) := by
  simp only [tableB,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
set_option maxRecDepth 20000 in
lemma family_props {m r n : ℕ} {v : State} (hm : 14 ≤ m) (ha : (v,r) ∈ tableA)
    (hr : jump r n = m+1) (hphase : repeatStep 1 (m+1) (step (D m) 2) = v) :
    2 ≤ n ∧ ((r=3 ∧ D m=(0,-1)) ∨ (r=6 ∧ D m=(1,-1)) ∨ (r=10 ∧ D m=(2,0))) := by
  simp only [tableA,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ha
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hn : 2 ≤ n := by by_contra! nh; interval_cases n <;> norm_num [jump] at hr <;> omega
    refine ⟨hn, Or.inl ⟨rfl,?_⟩⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [jump_shift] at hr
    have e := D_family 14 k (by decide)
    rw [show 4*3+2=14 by decide] at hr
    rw [hr] at e
    simpa using e.trans (show D 13=(0,-1) by decide)
  · have hn : 2 ≤ n := by
      by_contra! nh
      interval_cases n <;> norm_num [jump] at hr
      · omega
      · obtain rfl : m=25 := by omega
        exact (show repeatStep 1 26 (step (D 25) 2) ≠ (1,1) by decide +kernel) hphase
    refine ⟨hn, Or.inr (Or.inl ⟨rfl,?_⟩)⟩
    have e := D_family 6 n (by decide)
    rw [hr] at e
    simpa using e.trans (show D 5=(1,-1) by decide)
  · have hn : 2 ≤ n := by
      by_contra! nh
      interval_cases n <;> norm_num [jump] at hr
      · omega
      · obtain rfl : m=41 := by omega
        exact (show repeatStep 1 42 (step (D 41) 2) ≠ (0,0) by decide +kernel) hphase
    refine ⟨hn, Or.inr (Or.inr ⟨rfl,?_⟩)⟩
    have e := D_family 10 n (by decide)
    rw [hr] at e
    simpa using e.trans (show D 9=(2,0) by decide)

lemma impossible_cap (o : Orbit) {m : ℕ} (hm : 14 ≤ m) (cap : ∀ j, o.a j ≤ m) (ex : ∃ j, o.a j = m) : False := by
  obtain ⟨i,hi,hi',hi''⟩ := seed o cap hm ex
  have his := peak_state o cap (by omega) hi hi' (by simpa using hi'' 0 (by omega))
  let T := terrain o hm hi hi' hi'' his
  let A := T.j+(m-2)+(m+1)
  let B := T.k+(m-3)+(m-2)
  let u : ℕ → State := fun j => o.s (A+(j-2))
  let v : ℕ → State := fun j => o.s (B+(j-3))
  have ure (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ m) : u (j+1) = step (u j) j := by
    dsimp [u]
    rw [show A+(j+1-2)=A+(j-2)+1 by omega, o.update, T.asc1 j hj hj']
  have vre (j : ℕ) (hj : 3 ≤ j) (hj' : j ≤ m-2) : v (j+1) = step (v j) j := by
    dsimp [v]
    rw [show B+(j+1-3)=B+(j-3)+1 by omega, o.update, T.asc2 j hj hj']
  have bound (j : ℕ) : (o.s j).1 < m := by have := o.start j; have := cap (o.b j); omega
  have uj : o.s T.j = (0,0) := by
    have ge := T.jge
    have ⟨e,f,g⟩ := T.triple1
    have h := after_peak o cap (by omega) e (by rwa [show T.j-3+1=T.j-2 by omega]) (by rwa [show T.j-3+2=T.j-1 by omega])
    rwa [show T.j-3+3=T.j by omega] at h
  have vk : o.s T.k = (0,0) := by
    have h := after_peak o cap (by omega) (T.asc1 (m-2) (by omega) (by omega))
      (by change o.a (A+(m-2-2)+1)=m-1; rw [show A+(m-2-2)+1=A+(m-1-2) by omega]; exact T.asc1 _ (by omega) (by omega))
      (by change o.a (A+(m-2-2)+2)=m; rw [show A+(m-2-2)+2=A+(m-2) by omega]; exact T.asc1 _ (by omega) (by omega))
    change o.s (A+(m-2-2)+3) = (0,0) at h
    rw [T.kform]
    convert h using 2; dsimp [A]; omega
  have dj : o.s (T.j+(m-3)) = D m := by
    rw [D, ← uj]
    apply walk_eq o.update
    intro k hk
    rw [iter_dec]
    exact T.below1 k (by omega)
  have dk : o.s (T.k+(m-3)) = D m := by
    rw [D, ← vk]
    apply walk_eq o.update
    intro k hk
    rw [iter_dec]
    exact T.below2 k hk
  have dv : v 3 = repeatStep 2 (m-2) (D m) := by
    change o.s (T.k+(m-3)+(m-2)) = _
    rw [← dk]
    apply walk_eq o.update
    intro k hk
    simpa using T.twos k hk
  have du : u 2 = repeatStep 1 (m+1) (step (D m) 2) := by
    have e : o.s (T.j+(m-2)) = step (D m) 2 := by
      rw [show T.j+(m-2)=T.j+(m-3)+1 by omega, o.update, dj, T.below1 (m-3) (by omega), show m-1-(m-3)=2 by omega]
    change o.s (T.j+(m-2)+(m+1)) = _
    rw [← e]
    apply walk_eq o.update
    intro k hk
    simpa using T.ones k hk
  have forced : u (m-2) = (1,0) := by
    apply peak_state o cap (by omega) (T.asc1 (m-2) (by omega) (by omega))
    · change o.a (A+(m-2-2)+1)=m-1
      rw [show A+(m-2-2)+1=A+(m-1-2) by omega]
      exact T.asc1 _ (by omega) (by omega)
    · change o.a (A+(m-2-2)+2)=m
      rw [show A+(m-2-2)+2=A+(m-2) by omega]
      exact T.asc1 _ (by omega) (by omega)
  obtain ⟨ka,hka⟩ := one_cycle (step (D m) 2)
  have uph : u 2 = phase 0 1 (ka+(m-2)) := by
    rw [du, show m+1=3+(m-2) by omega, repeat_add, hka, repeatPhase (by decide)]
  obtain ⟨r,hr⟩ := tableA_phase (ka+(m-2))
  rw [← uph] at hr
  obtain ⟨hrl,hru,hru'⟩ := tableA_check hr
  change 3 ≤ r at hrl
  change r ≤ 10 at hru
  have ur : u r = (0,0) := (asc_exact (by omega : 2 ≤ r) (fun j hj hj' => ure j hj (by omega))).trans hru'
  have ucap : ∀ j ≤ m-2+1, (u j).1 < m-2+2 := by intro j _; have h := bound (A+(j-2)); change (u j).1 < m at h; omega
  obtain ⟨n,_,_,hjn⟩ := near_jump hrl (by omega : r ≤ m-2) ur (fun j hj hj' => ure j (by omega) (by omega)) ucap
  have e : jump r n = m+1 := by have h := hjn forced; change jump r n = m-2+3 at h; omega
  obtain ⟨hn,ds⟩ := family_props hm hr e du.symm
  have vph : ∃ x ≤ 1, ∃ k, v 3 = phase x 2 k := by
    rcases ds with ⟨_,h⟩|⟨_,h⟩|⟨_,h⟩
    · refine ⟨0,by omega,m-2,?_⟩
      rw [dv, h, show ((0,-1) : State)=phase 0 2 0 by decide, repeatPhase (by decide), Nat.zero_add]
    · refine ⟨1,by omega,m-2,?_⟩
      rw [dv, h, show ((1,-1) : State)=phase 1 2 0 by decide, repeatPhase (by decide), Nat.zero_add]
    · refine ⟨0,by omega,m-3,?_⟩
      rw [dv, h, show m-2=(m-3)+1 by omega]
      change repeatStep 2 (m-3) (step (2,0) 2) = _
      rw [show step (2,0) 2=phase 0 2 0 by decide, repeatPhase (by decide), Nat.zero_add]
  obtain ⟨x,hx,k,hk⟩ := vph
  obtain ⟨t,ht⟩ := tableB_phase hx k
  rw [← hk] at ht
  obtain ⟨htl,htu,htu'⟩ := tableB_check ht
  change 3 ≤ t at htl
  change t ≤ 10 at htu
  have vr : v t = (0,0) := (asc_exact htl (fun j hj hj' => vre j hj (by omega))).trans htu'
  have vcap : ∀ j ≤ m-2+1, (v j).1 < m-2+2 := by intro j _; have h := bound (B+(j-3)); change (v j).1 < m at h; omega
  obtain ⟨k,kl,ku,_⟩ := near_jump htl (by omega : t ≤ m-2) vr (fun j hj hj' => vre j (by omega) hj') vcap
  have el : m-4 ≤ jump t k := by omega
  have eu : jump t k ≤ m+5 := by omega
  have ht' : r = t := jump_inj hrl hru htl htu (near_match hrl htu hn e el eu)
  subst t
  apply phases_contra m hm
  rcases ds with ⟨rfl,dd⟩|⟨rfl,dd⟩|⟨rfl,dd⟩
  · have ha : u 2 = (0,-1) := by simpa [tableA] using hr
    have hb : v 3 = (0,0) := by simpa [tableB] using ht
    exact Or.inl ⟨dd, du.symm.trans ha, dv.symm.trans hb⟩
  · have ha : u 2 = (1,1) := by simpa [tableA] using hr
    have hb : v 3 = (1,0) := by simpa [tableB] using ht
    exact Or.inr (Or.inl ⟨dd, du.symm.trans ha, dv.symm.trans hb⟩)
  · have ha : u 2 = (0,0) := by simpa [tableA] using hr
    have hb : v 3 = (2,1) := by simpa [tableB] using ht
    exact Or.inr (Or.inr ⟨dd, du.symm.trans ha, dv.symm.trans hb⟩)

lemma no_bound {m : ℕ} (h : ∀ j, seq j ≤ m) : False := by
  classical
  have hx : ∃ k, ∀ j, seq j ≤ k := ⟨m,h⟩
  let k := Nat.find hx
  have hc : ∀ j, seq j ≤ k := Nat.find_spec hx
  have hk : 14 ≤ k := by have := hc 504; rw [hit14] at this; exact this
  have ex : ∃ j, seq j = k := by
    by_contra! hne
    have hlt : ∀ j, seq j ≤ k-1 := fun j => by have := hc j; have := hne j; omega
    have hl := Nat.find_min' hx hlt
    change k ≤ k-1 at hl
    omega
  exact impossible_cap orbit hk hc ex

end OMA.A380

theorem OMA.rootSolution_oeis_a380317 : type_of% @OMA.S_oeis_a380317.main := by
  open OMA.A380 in
  refine ⟨seq,canonical,?_⟩
  intro m hm
  by_contra! h
  have low (j : ℕ) : seq j < m := by
    induction j with
    | zero => rw [first]; have := h 0; rw [first] at this; omega
    | succ j ih => have := rise j; have := h (j+1); omega
  exact no_bound (fun j => (low j).le)

namespace F2rA380317

open OMA.S_oeis_a380317

/-- The lexicographically least sequence with its own run lengths is unique. -/
theorem unique {a b : ℕ → ℕ} (ha : IsA380317 a) (hb : IsA380317 b) : a = b := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  rcases ha2 b hb1 with h | ⟨i, hi, hlt⟩
  · exact h
  rcases hb2 a ha1 with h' | ⟨i', hi', hlt'⟩
  · exact h'.symm
  exfalso
  rcases lt_trichotomy i i' with h | h | h
  · have := hi' i h
    omega
  · subst h
    omega
  · have := hi i' h
    omega

end F2rA380317

-- Step proof (proverF2r for @YevhenDiachenko0): by the copied root result the sequence
-- takes every positive value, so no bound `cap` exists and the step holds vacuously.
theorem OMA.solution : OMA.R_oeis_a380317_R2.H2 := by
  intro seq cap hseq hcap _
  exfalso
  obtain ⟨a, ha, hall⟩ := OMA.rootSolution_oeis_a380317
  obtain ⟨i, hi⟩ := hall (cap + 1) (Nat.succ_pos cap)
  have hle := hcap i
  rw [F2rA380317.unique hseq ha, hi] at hle
  omega
