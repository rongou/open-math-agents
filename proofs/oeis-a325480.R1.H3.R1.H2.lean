import OMAReductions.R_oeis_a325480_R1_H3_R1
import Mathlib
set_option maxRecDepth 100000 in
section


/-!
# A325480, lengths 21 to 39: dense smooth windows below 10389599997

A dense window (at least `π(n)` entries `n`-smooth) contains two smooth entries `x < y ≤ x + 3`
(`SmoothWindow.short_gap_four`). We walk through all `37`-smooth `x ≤ N0 + 38` (a recursion over
the exponents of `2, 3, ..., 37`, cut into chunks checked one after another). At each `x` either
none of `x + 1, x + 2, x + 3` is smooth, or the number `c` of `37`-smooth integers in
`[x - 37, x + 38]` is small: below `8`, or `x` is at most a cutoff depending on `c`. Smoothness
is tested by divisibility of a power of a primorial. Hence a dense window starts below a small
cutoff, and those windows are counted exactly with a sliding window, one check per length.
-/

open Finset OMA.S_oeis_a325480

/-- The product of the primes up to `n` (for `n ≤ 39`). -/
def a325480h32_qb (n : ℕ) : ℕ :=
  if n < 23 then 9699690 else if n < 29 then 223092870 else
    if n < 31 then 6469693230 else if n < 37 then 200560490130 else 7420738134810

def a325480h32_qp (n : ℕ) : ℕ := Nat.pow (a325480h32_qb n) 34

def a325480h32_Q : ℕ := Nat.pow 7420738134810 34

def a325480h32_fb (Q v : ℕ) : ℕ := cond (Nat.beq (Nat.mod Q v) 0) 1 0

/-- Number of `t < L` with `Q % (c + t) = 0`. -/
def a325480h32_cnt (Q c L : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => Nat.add acc (a325480h32_fb Q (Nat.add c k))) L

def a325480h32_cut (c : ℕ) : ℕ :=
  if c < 8 then 1099511627776 else if c ≤ 8 then 52000 else
    if c ≤ 10 then 26011 else if c ≤ 11 then 18500 else 11284

def a325480h32_leaf (x : ℕ) : Bool :=
  Bool.or (Bool.and (Nat.blt 0 (Nat.mod a325480h32_Q (Nat.add x 1)))
    (Bool.and (Nat.blt 0 (Nat.mod a325480h32_Q (Nat.add x 2)))
      (Nat.blt 0 (Nat.mod a325480h32_Q (Nat.add x 3)))))
    (Nat.ble x (a325480h32_cut (a325480h32_cnt a325480h32_Q (Nat.sub x 37) 76)))

def a325480h32_lp (NB p : ℕ) (g : ℕ → Bool) (f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih x => cond (Nat.ble x NB) (Bool.and (g x) (ih (Nat.mul x p))) true) f

def a325480h32_W (NB : ℕ) (leaf : ℕ → Bool) (ps : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) leaf (fun p _ ih => a325480h32_lp NB p ih 35) ps

def a325480h32_NB : ℕ := 10389600035

def a325480h32_P10 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

/-- Sliding window check: `k` windows starting at `m`, `c` the current count. -/
def a325480h32_sl (Q n pl : ℕ) (ex : ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih m c => Bool.and (Bool.or (Nat.blt c pl) (ex m))
      (ih (Nat.add m 1) (Nat.sub (Nat.add c (a325480h32_fb Q (Nat.add m n))) (a325480h32_fb Q m)))) k

def a325480h32_exL : List (ℕ × ℕ) := [(27,874), (29,1444), (30,1443), (30,1444), (34,2175),
  (35,2174), (35,2175), (35,2176), (36,2176), (37,2871), (38,2870), (38,2871), (39,2869),
  (39,2870), (39,2871)]

def a325480h32_ex (n m : ℕ) : Bool := decide ((n, m) ∈ a325480h32_exL)

theorem a325480h32_dvd_pow {v Q : ℕ} (hv : v ≠ 0) (hv2 : v < 2 ^ 34) (hQ : Q ≠ 0)
    (h : ∀ p ∈ v.primeFactors, p ∣ Q) : v ∣ Q ^ 34 := by
  rw [← Nat.factorization_le_iff_dvd hv (pow_ne_zero _ hQ)]
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p ∈ v.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have h1 : 0 < Q.factorization p := hpp.factorization_pos_of_dvd hQ (h p hp)
    have h3 : p ^ v.factorization p ≤ v := Nat.ordProj_le p hv
    have h4 : 2 ^ v.factorization p ≤ p ^ v.factorization p :=
      Nat.pow_le_pow_left hpp.two_le _
    have h5 : v.factorization p < 34 := by
      by_contra hc
      have : 2 ^ 34 ≤ 2 ^ v.factorization p := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    nlinarith
  · have : v.factorization p = 0 := by
      by_cases hpp : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd
          (fun hd => hp (Nat.mem_primeFactors.mpr ⟨hpp, hd, hv⟩))
      · exact Nat.factorization_eq_zero_of_not_prime v hpp
    omega

theorem a325480h32_qb_dvd (n p : ℕ) (hn : n ≤ 39) (hp : p.Prime) (hpn : p ≤ n) :
    p ∣ a325480h32_qb n := by
  have hp2 := hp.two_le
  have hp39 : p ≤ 39 := by omega
  interval_cases p <;> first
    | (norm_num at hp; done)
    | (unfold a325480h32_qb; split_ifs <;> first | omega | decide)

theorem a325480h32_qb_pos (n : ℕ) : a325480h32_qb n ≠ 0 := by
  unfold a325480h32_qb
  split_ifs <;> decide

theorem a325480h32_fb_one (n v : ℕ) (hn : n ≤ 39) (hv : v ≠ 0) (hv2 : v < 2 ^ 34)
    (h : ∀ p ∈ v.primeFactors, p ≤ n) : a325480h32_fb (a325480h32_qp n) v = 1 := by
  have hd := a325480h32_dvd_pow hv hv2 (a325480h32_qb_pos n)
    (fun p hp => a325480h32_qb_dvd n p hn (Nat.prime_of_mem_primeFactors hp) (h p hp))
  have : Nat.mod (a325480h32_qp n) v = 0 := Nat.mod_eq_zero_of_dvd hd
  unfold a325480h32_fb
  rw [this]; rfl

theorem a325480h32_Q_eq : a325480h32_Q = a325480h32_qp 39 := by decide

theorem a325480h32_cnt_succ (Q c L : ℕ) :
    a325480h32_cnt Q c (L + 1) = a325480h32_cnt Q c L + a325480h32_fb Q (c + L) := rfl

theorem a325480h32_fb_le (Q v : ℕ) : a325480h32_fb Q v ≤ 1 := by
  unfold a325480h32_fb; cases Nat.beq (Nat.mod Q v) 0 <;> simp

/-- The Boolean count bounds the true count. -/
theorem a325480h32_cnt_ge (P : ℕ → Prop) [DecidablePred P] (Q c : ℕ)
    : ∀ L, (∀ t, t < L → P (c + t) → a325480h32_fb Q (c + t) = 1) →
      ((range L).filter (fun t => P (c + t))).card ≤ a325480h32_cnt Q c L := by
  intro L
  induction L with
  | zero => intro _; simp [a325480h32_cnt]
  | succ L ih =>
    intro hP
    have ih := ih (fun t ht => hP t (by omega))
    rw [range_add_one, filter_insert, a325480h32_cnt_succ]
    split_ifs with h
    · have := hP L (by omega) h
      calc (insert L ((range L).filter (fun t => P (c + t)))).card
          ≤ ((range L).filter (fun t => P (c + t))).card + 1 := card_insert_le _ _
        _ ≤ _ := by omega
    · omega

theorem a325480h32_win_le (P : ℕ → Prop) [DecidablePred P] (m n c L : ℕ) (h1 : c ≤ m)
    (h2 : m + n ≤ c + L) :
    ((range n).filter (fun j => P (m + j))).card ≤ ((range L).filter (fun t => P (c + t))).card := by
  apply card_le_card_of_injOn (fun j => j + (m - c))
  · intro j hj
    simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hj ⊢
    refine ⟨by omega, ?_⟩
    have e : c + (j + (m - c)) = m + j := by omega
    rw [e]; exact hj.2
  · intro a _ b _ hab
    simp only at hab
    omega

theorem a325480h32_slide (Q m : ℕ) : ∀ n, a325480h32_cnt Q (m + 1) n + a325480h32_fb Q m =
    a325480h32_cnt Q m n + a325480h32_fb Q (m + n) := by
  intro n
  induction n with
  | zero => simp [a325480h32_cnt]
  | succ n ih =>
    rw [a325480h32_cnt_succ, a325480h32_cnt_succ]
    have e1 : m + 1 + n = m + (n + 1) := by omega
    rw [e1]
    omega

theorem a325480h32_sl_sound (Q n pl : ℕ) (ex : ℕ → Bool) : ∀ k m c,
    c = a325480h32_cnt Q m n → a325480h32_sl Q n pl ex k m c = true →
    ∀ m', m ≤ m' → m' < m + k → a325480h32_cnt Q m' n < pl ∨ ex m' = true := by
  intro k
  induction k with
  | zero => intro m c _ _ m' h1 h2; omega
  | succ k ih =>
    intro m c hc h m' h1 h2
    have h' : Bool.and (Bool.or (Nat.blt c pl) (ex m)) (a325480h32_sl Q n pl ex k (Nat.add m 1)
      (Nat.sub (Nat.add c (a325480h32_fb Q (Nat.add m n))) (a325480h32_fb Q m))) = true := h
    rw [Bool.and_eq_true, Bool.or_eq_true] at h'
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      rcases h'.1 with h3 | h3
      · left; rw [← hc]; simpa [Nat.blt_eq] using h3
      · right; exact h3
    · have hs := a325480h32_slide Q m n
      refine ih (m + 1) _ ?_ h'.2 m' (by omega) (by omega)
      show c + a325480h32_fb Q (m + n) - a325480h32_fb Q m = _
      omega

theorem a325480h32_lp_sound (NB p : ℕ) (hp0 : 0 < p) (g : ℕ → Bool) : ∀ f x, a325480h32_lp NB p g f x = true →
    ∀ e < f, x * p ^ e ≤ NB → g (x * p ^ e) = true := by
  intro f
  induction f with
  | zero => intro x _ e he; omega
  | succ f ih =>
    intro x h e he hle
    have h' : cond (Nat.ble x NB) (Bool.and (g x) (a325480h32_lp NB p g f (Nat.mul x p))) true
      = true := h
    have hx : x ≤ NB := le_trans (Nat.le_mul_of_pos_right x (Nat.pow_pos hp0)) hle
    have hb : Nat.ble x NB = true := Nat.ble_eq_true_of_le hx
    rw [hb] at h'
    simp only [cond_true, Bool.and_eq_true] at h'
    rcases e with _ | e
    · simpa using h'.1
    · have := ih (x * p) h'.2 e (by omega) (by rw [Nat.pow_succ] at hle; rw [Nat.mul_assoc, Nat.mul_comm p]; simpa [Nat.mul_assoc] using hle)
      rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, ← Nat.mul_assoc]; exact this

theorem a325480h32_lp_of (NB p : ℕ) (g : ℕ → Bool) : ∀ f x,
    (∀ e < f, x * p ^ e ≤ NB → g (x * p ^ e) = true) → a325480h32_lp NB p g f x = true := by
  intro f
  induction f with
  | zero => intro x _; rfl
  | succ f ih =>
    intro x h
    show cond (Nat.ble x NB) (Bool.and (g x) (a325480h32_lp NB p g f (Nat.mul x p))) true = true
    by_cases hx : x ≤ NB
    · rw [Nat.ble_eq_true_of_le hx]
      simp only [cond_true, Bool.and_eq_true]
      refine ⟨by simpa using h 0 (by omega) (by simpa using hx), ih (x * p) ?_⟩
      intro e he hle
      have := h (e + 1) (by omega) (by rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, ← Nat.mul_assoc]; exact hle)
      rw [Nat.pow_succ, Nat.mul_comm (p ^ e) p, ← Nat.mul_assoc] at this; exact this
    · cases hb : Nat.ble x NB
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hx

theorem a325480h32_W_sound (NB : ℕ) (hNB : NB < 2 ^ 35) (leaf : ℕ → Bool) : ∀ (ps : List ℕ),
    (∀ p ∈ ps, p.Prime) → ∀ x, 0 < x → a325480h32_W NB leaf ps x = true →
    ∀ w, w ≠ 0 → (∀ q ∈ w.primeFactors, q ∈ ps) → x * w ≤ NB → leaf (x * w) = true := by
  intro ps
  induction ps with
  | nil =>
    intro _ x _ h w hw hq _
    have : w.primeFactors = ∅ := by
      ext q; simp only [Finset.notMem_empty, iff_false]; intro hq'; simpa using hq q hq'
    rcases Nat.primeFactors_eq_empty.mp this with h0 | h1
    · exact absurd h0 hw
    · subst h1; rw [Nat.mul_one]; exact h
  | cons p ps ih =>
    intro hpr x hx h w hw hq hle
    have hp : p.Prime := hpr p (by simp)
    have h' : a325480h32_lp NB p (a325480h32_W NB leaf ps) 35 x = true := h
    set e := w.factorization p
    set w' := w / p ^ e
    have hw1 : p ^ e * w' = w := Nat.ordProj_mul_ordCompl_eq_self w p
    have hw'pos : 0 < w' := Nat.ordCompl_pos p hw
    have hpe : p ^ e ≤ w := Nat.ordProj_le p hw
    have hxw : w ≤ x * w := Nat.le_mul_of_pos_left w hx
    have he : e < 35 := by
      by_contra hc
      have h2 : 2 ^ 35 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le _
      omega
    have hle2 : x * p ^ e ≤ NB := by
      have : x * p ^ e ≤ x * p ^ e * w' := Nat.le_mul_of_pos_right _ hw'pos
      calc x * p ^ e ≤ x * p ^ e * w' := this
        _ = x * w := by rw [← hw1, Nat.mul_assoc]
        _ ≤ NB := hle
    have hW := a325480h32_lp_sound NB p hp.pos _ 35 x h' e he hle2
    have hndvd : ¬ p ∣ w' := Nat.not_dvd_ordCompl hp hw
    have := ih (fun q hq => hpr q (by simp [hq])) (x * p ^ e)
      (Nat.mul_pos hx (Nat.pow_pos hp.pos)) hW w' (by omega) (by
        intro q hq'
        have hqw : q ∈ w.primeFactors :=
          Nat.primeFactors_mono (Nat.ordCompl_dvd w p) hw hq'
        rcases List.mem_cons.mp (hq q hqw) with e1 | e1
        · subst e1; exact absurd (Nat.dvd_of_mem_primeFactors hq') hndvd
        · exact e1) (by rw [Nat.mul_assoc, hw1]; exact hle)
    rw [Nat.mul_assoc, hw1] at this
    exact this

theorem a325480h32_cut_anti (c d : ℕ) (h : c ≤ d) (h8 : 8 ≤ c) :
    a325480h32_cut d ≤ a325480h32_cut c := by
  unfold a325480h32_cut
  split_ifs <;> omega

theorem a325480h32_fb_mod (Q v : ℕ) (h : a325480h32_fb Q v = 1) : Q % v = 0 := by
  unfold a325480h32_fb at h
  cases hb : Nat.beq (Nat.mod Q v) 0
  · rw [hb] at h; exact absurd h (by decide)
  · exact Nat.eq_of_beq_eq_true hb

theorem a325480h32_leaf_spec (x : ℕ) (h : a325480h32_leaf x = true)
    (hor : a325480h32_Q % (x + 1) = 0 ∨ a325480h32_Q % (x + 2) = 0 ∨ a325480h32_Q % (x + 3) = 0) :
    x ≤ a325480h32_cut (a325480h32_cnt a325480h32_Q (x - 37) 76) := by
  unfold a325480h32_leaf at h
  have hz : Nat.blt 0 0 = false := rfl
  rcases hor with e | e | e
  · have e' : Nat.mod a325480h32_Q (Nat.add x 1) = 0 := e
    rw [e', hz] at h
    simp only [Bool.false_and, Bool.false_or] at h
    exact Nat.le_of_ble_eq_true h
  · have e' : Nat.mod a325480h32_Q (Nat.add x 2) = 0 := e
    rw [e', hz] at h
    simp only [Bool.false_and, Bool.and_false, Bool.false_or] at h
    exact Nat.le_of_ble_eq_true h
  · have e' : Nat.mod a325480h32_Q (Nat.add x 3) = 0 := e
    rw [e', hz] at h
    simp only [Bool.false_and, Bool.and_false, Bool.false_or] at h
    exact Nat.le_of_ble_eq_true h

theorem a325480h32_w37 {n v : ℕ} (hn : n ≤ 39) (h : ∀ p ∈ v.primeFactors, p ≤ n) :
    ∀ p ∈ v.primeFactors, p ≤ 37 := by
  intro p hp
  have hh := h p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  by_contra ng
  have : p = 38 ∨ p = 39 := by omega
  rcases this with rfl | rfl <;> norm_num at hpp

theorem a325480h32_main_n (i T Mn pl : ℕ) (h1 : 21 ≤ i + 3) (h2 : i + 3 ≤ 39)
    (hpl : pl ≤ (i + 3).primeCounting) (hpl2 : (i + 3 + 3) / 4 < pl) (hpl8 : 8 ≤ pl)
    (hcut : a325480h32_cut pl ≤ Mn) (hT : 37 ≤ T)
    (hG : ∀ m', T < m' → m' ≤ Mn →
      a325480h32_cnt (a325480h32_qp (i + 3)) m' (i + 3) < pl ∨ a325480h32_ex (i + 3) m' = true)
    (hTop : ∀ z, 0 < z → z ≤ a325480h32_NB → (∀ p ∈ z.primeFactors, p ≤ 37) →
      a325480h32_leaf z = true)
    (m : ℕ) (hm0 : 0 < m) (hmN : m ≤ 10389599997) (hTm : T < m)
    (hden : (i + 3).primeCounting ≤
      ((range (i + 3)).filter (fun j => (∀ p ∈ (m + j).primeFactors, p ≤ (i + 3)))).card) :
    (i + 3, m) ∈ a325480h32_exL := by
  by_cases hM : m ≤ Mn
  · rcases hG m hTm hM with h | h
    · exfalso
      have hle := a325480h32_cnt_ge (fun v => ∀ p ∈ v.primeFactors, p ≤ (i + 3))
        (a325480h32_qp (i + 3)) m (i + 3) (fun t ht hP =>
          a325480h32_fb_one (i + 3) (m + t) h2 (by omega) (by omega) hP)
      omega
    · exact of_decide_eq_true h
  · exfalso
    obtain ⟨a, ha, b, hb, hab, hgap⟩ := SmoothWindow.short_gap_four
      (A := (range (i + 3)).filter (fun j => (∀ p ∈ (m + j).primeFactors, p ≤ (i + 3))))
      (filter_subset _ _) (by omega)
    rw [mem_filter, mem_range] at ha hb
    have hx37 := a325480h32_w37 h2 ha.2
    have hy37 := a325480h32_w37 h2 hb.2
    have hleaf := hTop (m + a) (by omega) (by unfold a325480h32_NB; omega) hx37
    have hQy : a325480h32_Q % (m + b) = 0 := by
      rw [a325480h32_Q_eq]
      exact a325480h32_fb_mod _ _ (a325480h32_fb_one 39 (m + b) le_rfl (by omega) (by omega)
        (fun p hp => le_trans (hy37 p hp) (by norm_num)))
    have hor : a325480h32_Q % (m + a + 1) = 0 ∨ a325480h32_Q % (m + a + 2) = 0 ∨
        a325480h32_Q % (m + a + 3) = 0 := by
      rcases (show b = a + 1 ∨ b = a + 2 ∨ b = a + 3 by omega) with e | e | e <;> subst e
      · left; rw [Nat.add_assoc]; exact hQy
      · right; left; rw [Nat.add_assoc]; exact hQy
      · right; right; rw [Nat.add_assoc]; exact hQy
    have hx := a325480h32_leaf_spec (m + a) hleaf hor
    have c1 : ((range (i + 3)).filter (fun j => (∀ p ∈ (m + j).primeFactors, p ≤ (i + 3)))).card
        ≤ ((range (i + 3)).filter (fun j => (∀ p ∈ (m + j).primeFactors, p ≤ 37))).card := by
      apply card_le_card
      intro j hj
      rw [mem_filter] at hj ⊢
      exact ⟨hj.1, a325480h32_w37 h2 hj.2⟩
    have c2 := a325480h32_win_le (fun v => ∀ p ∈ v.primeFactors, p ≤ 37) m (i + 3) (m + a - 37) 76
      (by omega) (by omega)
    have c3 := a325480h32_cnt_ge (fun v => ∀ p ∈ v.primeFactors, p ≤ 37) a325480h32_Q (m + a - 37) 76
      (fun t ht hP => by
        rw [a325480h32_Q_eq]
        exact a325480h32_fb_one 39 _ (by norm_num) (by omega) (by omega)
          (fun p hp => le_trans (hP p hp) (by norm_num)))
    have hcc := a325480h32_cut_anti pl (a325480h32_cnt a325480h32_Q (m + a - 37) 76)
      (by omega) hpl8
    omega
def a325480h32_cB0_0 : 1 * 2 ^ 0 * 3 ^ 0 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 0) = true := by
  decide +kernel

def a325480h32_cB0_1 : 1 * 2 ^ 0 * 3 ^ 1 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 1) = true := by
  decide +kernel

def a325480h32_cB0_2 : 1 * 2 ^ 0 * 3 ^ 2 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 2) = true := by
  decide +kernel

def a325480h32_cB0_3 : 1 * 2 ^ 0 * 3 ^ 3 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 3) = true := by
  decide +kernel

def a325480h32_cB0_4 : 1 * 2 ^ 0 * 3 ^ 4 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 4) = true := by
  decide +kernel

def a325480h32_cB0_5 : 1 * 2 ^ 0 * 3 ^ 5 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 5) = true := by
  decide +kernel

def a325480h32_cB0_6 : 1 * 2 ^ 0 * 3 ^ 6 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 6) = true := by
  decide +kernel

def a325480h32_cB0_7 : 1 * 2 ^ 0 * 3 ^ 7 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 7) = true := by
  decide +kernel

def a325480h32_cB0_8 : 1 * 2 ^ 0 * 3 ^ 8 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 8) = true := by
  decide +kernel

def a325480h32_cB0_9 : 1 * 2 ^ 0 * 3 ^ 9 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 9) = true := by
  decide +kernel

def a325480h32_cB0_10 : 1 * 2 ^ 0 * 3 ^ 10 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 10) = true := by
  decide +kernel

def a325480h32_cB0_11 : 1 * 2 ^ 0 * 3 ^ 11 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 11) = true := by
  decide +kernel

def a325480h32_cB0_12 : 1 * 2 ^ 0 * 3 ^ 12 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 12) = true := by
  decide +kernel

def a325480h32_cB0_13 : 1 * 2 ^ 0 * 3 ^ 13 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 13) = true := by
  decide +kernel

def a325480h32_cB0_14 : 1 * 2 ^ 0 * 3 ^ 14 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 14) = true := by
  decide +kernel

def a325480h32_cB0_15 : 1 * 2 ^ 0 * 3 ^ 15 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 15) = true := by
  decide +kernel

def a325480h32_cB0_16 : 1 * 2 ^ 0 * 3 ^ 16 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 16) = true := by
  decide +kernel

def a325480h32_cB0_17 : 1 * 2 ^ 0 * 3 ^ 17 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 17) = true := by
  decide +kernel

def a325480h32_cB0_18 : 1 * 2 ^ 0 * 3 ^ 18 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 18) = true := by
  decide +kernel

def a325480h32_cB0_19 : 1 * 2 ^ 0 * 3 ^ 19 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 19) = true := by
  decide +kernel

def a325480h32_cB0_20 : 1 * 2 ^ 0 * 3 ^ 20 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 20) = true := by
  decide +kernel

def a325480h32_cB0_21 : 1 * 2 ^ 0 * 3 ^ 21 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 21) = true := by
  decide +kernel

def a325480h32_cB0_22 : 1 * 2 ^ 0 * 3 ^ 22 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 22) = true := by
  decide +kernel

def a325480h32_cB0_23 : 1 * 2 ^ 0 * 3 ^ 23 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 23) = true := by
  decide +kernel

def a325480h32_cB0_24 : 1 * 2 ^ 0 * 3 ^ 24 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 24) = true := by
  decide +kernel

def a325480h32_cB0_25 : 1 * 2 ^ 0 * 3 ^ 25 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 25) = true := by
  decide +kernel

def a325480h32_cB0_26 : 1 * 2 ^ 0 * 3 ^ 26 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 26) = true := by
  decide +kernel

def a325480h32_cB0_27 : 1 * 2 ^ 0 * 3 ^ 27 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 27) = true := by
  decide +kernel

def a325480h32_cB0_28 : 1 * 2 ^ 0 * 3 ^ 28 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 28) = true := by
  decide +kernel

def a325480h32_cB0_29 : 1 * 2 ^ 0 * 3 ^ 29 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 29) = true := by
  decide +kernel

def a325480h32_cB0_30 : 1 * 2 ^ 0 * 3 ^ 30 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 30) = true := by
  decide +kernel

def a325480h32_cB0_31 : 1 * 2 ^ 0 * 3 ^ 31 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 31) = true := by
  decide +kernel

def a325480h32_cB0_32 : 1 * 2 ^ 0 * 3 ^ 32 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 32) = true := by
  decide +kernel

def a325480h32_cB0_33 : 1 * 2 ^ 0 * 3 ^ 33 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 33) = true := by
  decide +kernel

def a325480h32_cB0_34 : 1 * 2 ^ 0 * 3 ^ 34 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 0 * 3 ^ 34) = true := by
  decide +kernel

def a325480h32_cB1_0 : 1 * 2 ^ 1 * 3 ^ 0 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 0) = true := by
  decide +kernel

def a325480h32_cB1_1 : 1 * 2 ^ 1 * 3 ^ 1 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 1) = true := by
  decide +kernel

def a325480h32_cB1_2 : 1 * 2 ^ 1 * 3 ^ 2 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 2) = true := by
  decide +kernel

def a325480h32_cB1_3 : 1 * 2 ^ 1 * 3 ^ 3 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 3) = true := by
  decide +kernel

def a325480h32_cB1_4 : 1 * 2 ^ 1 * 3 ^ 4 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 4) = true := by
  decide +kernel

def a325480h32_cB1_5 : 1 * 2 ^ 1 * 3 ^ 5 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 5) = true := by
  decide +kernel

def a325480h32_cB1_6 : 1 * 2 ^ 1 * 3 ^ 6 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 6) = true := by
  decide +kernel

def a325480h32_cB1_7 : 1 * 2 ^ 1 * 3 ^ 7 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 7) = true := by
  decide +kernel

def a325480h32_cB1_8 : 1 * 2 ^ 1 * 3 ^ 8 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 8) = true := by
  decide +kernel

def a325480h32_cB1_9 : 1 * 2 ^ 1 * 3 ^ 9 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 9) = true := by
  decide +kernel

def a325480h32_cB1_10 : 1 * 2 ^ 1 * 3 ^ 10 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 10) = true := by
  decide +kernel

def a325480h32_cB1_11 : 1 * 2 ^ 1 * 3 ^ 11 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 11) = true := by
  decide +kernel

def a325480h32_cB1_12 : 1 * 2 ^ 1 * 3 ^ 12 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 12) = true := by
  decide +kernel

def a325480h32_cB1_13 : 1 * 2 ^ 1 * 3 ^ 13 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 13) = true := by
  decide +kernel

def a325480h32_cB1_14 : 1 * 2 ^ 1 * 3 ^ 14 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 14) = true := by
  decide +kernel

def a325480h32_cB1_15 : 1 * 2 ^ 1 * 3 ^ 15 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 15) = true := by
  decide +kernel

def a325480h32_cB1_16 : 1 * 2 ^ 1 * 3 ^ 16 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 16) = true := by
  decide +kernel

def a325480h32_cB1_17 : 1 * 2 ^ 1 * 3 ^ 17 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 17) = true := by
  decide +kernel

def a325480h32_cB1_18 : 1 * 2 ^ 1 * 3 ^ 18 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 18) = true := by
  decide +kernel

def a325480h32_cB1_19 : 1 * 2 ^ 1 * 3 ^ 19 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 19) = true := by
  decide +kernel

def a325480h32_cB1_20 : 1 * 2 ^ 1 * 3 ^ 20 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 20) = true := by
  decide +kernel

def a325480h32_cB1_21 : 1 * 2 ^ 1 * 3 ^ 21 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 21) = true := by
  decide +kernel

def a325480h32_cB1_22 : 1 * 2 ^ 1 * 3 ^ 22 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 22) = true := by
  decide +kernel

def a325480h32_cB1_23 : 1 * 2 ^ 1 * 3 ^ 23 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 23) = true := by
  decide +kernel

def a325480h32_cB1_24 : 1 * 2 ^ 1 * 3 ^ 24 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 24) = true := by
  decide +kernel

def a325480h32_cB1_25 : 1 * 2 ^ 1 * 3 ^ 25 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 25) = true := by
  decide +kernel

def a325480h32_cB1_26 : 1 * 2 ^ 1 * 3 ^ 26 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 26) = true := by
  decide +kernel

def a325480h32_cB1_27 : 1 * 2 ^ 1 * 3 ^ 27 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 27) = true := by
  decide +kernel

def a325480h32_cB1_28 : 1 * 2 ^ 1 * 3 ^ 28 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 28) = true := by
  decide +kernel

def a325480h32_cB1_29 : 1 * 2 ^ 1 * 3 ^ 29 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 29) = true := by
  decide +kernel

def a325480h32_cB1_30 : 1 * 2 ^ 1 * 3 ^ 30 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 30) = true := by
  decide +kernel

def a325480h32_cB1_31 : 1 * 2 ^ 1 * 3 ^ 31 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 31) = true := by
  decide +kernel

def a325480h32_cB1_32 : 1 * 2 ^ 1 * 3 ^ 32 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 32) = true := by
  decide +kernel

def a325480h32_cB1_33 : 1 * 2 ^ 1 * 3 ^ 33 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 33) = true := by
  decide +kernel

def a325480h32_cB1_34 : 1 * 2 ^ 1 * 3 ^ 34 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 1 * 3 ^ 34) = true := by
  decide +kernel

def a325480h32_cB2_0 : 1 * 2 ^ 2 * 3 ^ 0 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 0) = true := by
  decide +kernel

def a325480h32_cB2_1 : 1 * 2 ^ 2 * 3 ^ 1 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 1) = true := by
  decide +kernel

def a325480h32_cB2_2 : 1 * 2 ^ 2 * 3 ^ 2 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 2) = true := by
  decide +kernel

def a325480h32_cB2_3 : 1 * 2 ^ 2 * 3 ^ 3 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 3) = true := by
  decide +kernel

def a325480h32_cB2_4 : 1 * 2 ^ 2 * 3 ^ 4 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 4) = true := by
  decide +kernel

def a325480h32_cB2_5 : 1 * 2 ^ 2 * 3 ^ 5 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 5) = true := by
  decide +kernel

def a325480h32_cB2_6 : 1 * 2 ^ 2 * 3 ^ 6 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 6) = true := by
  decide +kernel

def a325480h32_cB2_7 : 1 * 2 ^ 2 * 3 ^ 7 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 7) = true := by
  decide +kernel

def a325480h32_cB2_8 : 1 * 2 ^ 2 * 3 ^ 8 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 8) = true := by
  decide +kernel

def a325480h32_cB2_9 : 1 * 2 ^ 2 * 3 ^ 9 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 9) = true := by
  decide +kernel

def a325480h32_cB2_10 : 1 * 2 ^ 2 * 3 ^ 10 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 10) = true := by
  decide +kernel

def a325480h32_cB2_11 : 1 * 2 ^ 2 * 3 ^ 11 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 11) = true := by
  decide +kernel

def a325480h32_cB2_12 : 1 * 2 ^ 2 * 3 ^ 12 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 12) = true := by
  decide +kernel

def a325480h32_cB2_13 : 1 * 2 ^ 2 * 3 ^ 13 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 13) = true := by
  decide +kernel

def a325480h32_cB2_14 : 1 * 2 ^ 2 * 3 ^ 14 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 14) = true := by
  decide +kernel

def a325480h32_cB2_15 : 1 * 2 ^ 2 * 3 ^ 15 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 15) = true := by
  decide +kernel

def a325480h32_cB2_16 : 1 * 2 ^ 2 * 3 ^ 16 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 16) = true := by
  decide +kernel

def a325480h32_cB2_17 : 1 * 2 ^ 2 * 3 ^ 17 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 17) = true := by
  decide +kernel

def a325480h32_cB2_18 : 1 * 2 ^ 2 * 3 ^ 18 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 18) = true := by
  decide +kernel

def a325480h32_cB2_19 : 1 * 2 ^ 2 * 3 ^ 19 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 19) = true := by
  decide +kernel

def a325480h32_cB2_20 : 1 * 2 ^ 2 * 3 ^ 20 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 20) = true := by
  decide +kernel

def a325480h32_cB2_21 : 1 * 2 ^ 2 * 3 ^ 21 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 21) = true := by
  decide +kernel

def a325480h32_cB2_22 : 1 * 2 ^ 2 * 3 ^ 22 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 22) = true := by
  decide +kernel

def a325480h32_cB2_23 : 1 * 2 ^ 2 * 3 ^ 23 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 23) = true := by
  decide +kernel

def a325480h32_cB2_24 : 1 * 2 ^ 2 * 3 ^ 24 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 24) = true := by
  decide +kernel

def a325480h32_cB2_25 : 1 * 2 ^ 2 * 3 ^ 25 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 25) = true := by
  decide +kernel

def a325480h32_cB2_26 : 1 * 2 ^ 2 * 3 ^ 26 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 26) = true := by
  decide +kernel

def a325480h32_cB2_27 : 1 * 2 ^ 2 * 3 ^ 27 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 27) = true := by
  decide +kernel

def a325480h32_cB2_28 : 1 * 2 ^ 2 * 3 ^ 28 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 28) = true := by
  decide +kernel

def a325480h32_cB2_29 : 1 * 2 ^ 2 * 3 ^ 29 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 29) = true := by
  decide +kernel

def a325480h32_cB2_30 : 1 * 2 ^ 2 * 3 ^ 30 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 30) = true := by
  decide +kernel

def a325480h32_cB2_31 : 1 * 2 ^ 2 * 3 ^ 31 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 31) = true := by
  decide +kernel

def a325480h32_cB2_32 : 1 * 2 ^ 2 * 3 ^ 32 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 32) = true := by
  decide +kernel

def a325480h32_cB2_33 : 1 * 2 ^ 2 * 3 ^ 33 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 33) = true := by
  decide +kernel

def a325480h32_cB2_34 : 1 * 2 ^ 2 * 3 ^ 34 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 2 * 3 ^ 34) = true := by
  decide +kernel

def a325480h32_cB3_0 : 1 * 2 ^ 3 * 3 ^ 0 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 0) = true := by
  decide +kernel

def a325480h32_cB3_1 : 1 * 2 ^ 3 * 3 ^ 1 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 1) = true := by
  decide +kernel

def a325480h32_cB3_2 : 1 * 2 ^ 3 * 3 ^ 2 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 2) = true := by
  decide +kernel

def a325480h32_cB3_3 : 1 * 2 ^ 3 * 3 ^ 3 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 3) = true := by
  decide +kernel

def a325480h32_cB3_4 : 1 * 2 ^ 3 * 3 ^ 4 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 4) = true := by
  decide +kernel

def a325480h32_cB3_5 : 1 * 2 ^ 3 * 3 ^ 5 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 5) = true := by
  decide +kernel

def a325480h32_cB3_6 : 1 * 2 ^ 3 * 3 ^ 6 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 6) = true := by
  decide +kernel

def a325480h32_cB3_7 : 1 * 2 ^ 3 * 3 ^ 7 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 7) = true := by
  decide +kernel

def a325480h32_cB3_8 : 1 * 2 ^ 3 * 3 ^ 8 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 8) = true := by
  decide +kernel

def a325480h32_cB3_9 : 1 * 2 ^ 3 * 3 ^ 9 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 9) = true := by
  decide +kernel

def a325480h32_cB3_10 : 1 * 2 ^ 3 * 3 ^ 10 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 10) = true := by
  decide +kernel

def a325480h32_cB3_11 : 1 * 2 ^ 3 * 3 ^ 11 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 11) = true := by
  decide +kernel

def a325480h32_cB3_12 : 1 * 2 ^ 3 * 3 ^ 12 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 12) = true := by
  decide +kernel

def a325480h32_cB3_13 : 1 * 2 ^ 3 * 3 ^ 13 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 13) = true := by
  decide +kernel

def a325480h32_cB3_14 : 1 * 2 ^ 3 * 3 ^ 14 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 14) = true := by
  decide +kernel

def a325480h32_cB3_15 : 1 * 2 ^ 3 * 3 ^ 15 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 15) = true := by
  decide +kernel

def a325480h32_cB3_16 : 1 * 2 ^ 3 * 3 ^ 16 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 16) = true := by
  decide +kernel

def a325480h32_cB3_17 : 1 * 2 ^ 3 * 3 ^ 17 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 17) = true := by
  decide +kernel

def a325480h32_cB3_18 : 1 * 2 ^ 3 * 3 ^ 18 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 18) = true := by
  decide +kernel

def a325480h32_cB3_19 : 1 * 2 ^ 3 * 3 ^ 19 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 19) = true := by
  decide +kernel

def a325480h32_cB3_20 : 1 * 2 ^ 3 * 3 ^ 20 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 20) = true := by
  decide +kernel

def a325480h32_cB3_21 : 1 * 2 ^ 3 * 3 ^ 21 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 21) = true := by
  decide +kernel

def a325480h32_cB3_22 : 1 * 2 ^ 3 * 3 ^ 22 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 22) = true := by
  decide +kernel

def a325480h32_cB3_23 : 1 * 2 ^ 3 * 3 ^ 23 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 23) = true := by
  decide +kernel

def a325480h32_cB3_24 : 1 * 2 ^ 3 * 3 ^ 24 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 24) = true := by
  decide +kernel

def a325480h32_cB3_25 : 1 * 2 ^ 3 * 3 ^ 25 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 25) = true := by
  decide +kernel

def a325480h32_cB3_26 : 1 * 2 ^ 3 * 3 ^ 26 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 26) = true := by
  decide +kernel

def a325480h32_cB3_27 : 1 * 2 ^ 3 * 3 ^ 27 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 27) = true := by
  decide +kernel

def a325480h32_cB3_28 : 1 * 2 ^ 3 * 3 ^ 28 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 28) = true := by
  decide +kernel

def a325480h32_cB3_29 : 1 * 2 ^ 3 * 3 ^ 29 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 29) = true := by
  decide +kernel

def a325480h32_cB3_30 : 1 * 2 ^ 3 * 3 ^ 30 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 30) = true := by
  decide +kernel

def a325480h32_cB3_31 : 1 * 2 ^ 3 * 3 ^ 31 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 31) = true := by
  decide +kernel

def a325480h32_cB3_32 : 1 * 2 ^ 3 * 3 ^ 32 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 32) = true := by
  decide +kernel

def a325480h32_cB3_33 : 1 * 2 ^ 3 * 3 ^ 33 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 33) = true := by
  decide +kernel

def a325480h32_cB3_34 : 1 * 2 ^ 3 * 3 ^ 34 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 3 * 3 ^ 34) = true := by
  decide +kernel

def a325480h32_cB4_0 : 1 * 2 ^ 4 * 3 ^ 0 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 0) = true := by
  decide +kernel

def a325480h32_cB4_1 : 1 * 2 ^ 4 * 3 ^ 1 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 1) = true := by
  decide +kernel

def a325480h32_cB4_2 : 1 * 2 ^ 4 * 3 ^ 2 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 2) = true := by
  decide +kernel

def a325480h32_cB4_3 : 1 * 2 ^ 4 * 3 ^ 3 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 3) = true := by
  decide +kernel

def a325480h32_cB4_4 : 1 * 2 ^ 4 * 3 ^ 4 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 4) = true := by
  decide +kernel

def a325480h32_cB4_5 : 1 * 2 ^ 4 * 3 ^ 5 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 5) = true := by
  decide +kernel

def a325480h32_cB4_6 : 1 * 2 ^ 4 * 3 ^ 6 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 6) = true := by
  decide +kernel

def a325480h32_cB4_7 : 1 * 2 ^ 4 * 3 ^ 7 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 7) = true := by
  decide +kernel

def a325480h32_cB4_8 : 1 * 2 ^ 4 * 3 ^ 8 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 8) = true := by
  decide +kernel

def a325480h32_cB4_9 : 1 * 2 ^ 4 * 3 ^ 9 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 9) = true := by
  decide +kernel

def a325480h32_cB4_10 : 1 * 2 ^ 4 * 3 ^ 10 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 10) = true := by
  decide +kernel

def a325480h32_cB4_11 : 1 * 2 ^ 4 * 3 ^ 11 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 11) = true := by
  decide +kernel

def a325480h32_cB4_12 : 1 * 2 ^ 4 * 3 ^ 12 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 12) = true := by
  decide +kernel

def a325480h32_cB4_13 : 1 * 2 ^ 4 * 3 ^ 13 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 13) = true := by
  decide +kernel

def a325480h32_cB4_14 : 1 * 2 ^ 4 * 3 ^ 14 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 14) = true := by
  decide +kernel

def a325480h32_cB4_15 : 1 * 2 ^ 4 * 3 ^ 15 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 15) = true := by
  decide +kernel

def a325480h32_cB4_16 : 1 * 2 ^ 4 * 3 ^ 16 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 16) = true := by
  decide +kernel

def a325480h32_cB4_17 : 1 * 2 ^ 4 * 3 ^ 17 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 17) = true := by
  decide +kernel

def a325480h32_cB4_18 : 1 * 2 ^ 4 * 3 ^ 18 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 18) = true := by
  decide +kernel

def a325480h32_cB4_19 : 1 * 2 ^ 4 * 3 ^ 19 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 19) = true := by
  decide +kernel

def a325480h32_cB4_20 : 1 * 2 ^ 4 * 3 ^ 20 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 20) = true := by
  decide +kernel

def a325480h32_cB4_21 : 1 * 2 ^ 4 * 3 ^ 21 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 21) = true := by
  decide +kernel

def a325480h32_cB4_22 : 1 * 2 ^ 4 * 3 ^ 22 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 22) = true := by
  decide +kernel

def a325480h32_cB4_23 : 1 * 2 ^ 4 * 3 ^ 23 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 23) = true := by
  decide +kernel

def a325480h32_cB4_24 : 1 * 2 ^ 4 * 3 ^ 24 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 24) = true := by
  decide +kernel

def a325480h32_cB4_25 : 1 * 2 ^ 4 * 3 ^ 25 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 25) = true := by
  decide +kernel

def a325480h32_cB4_26 : 1 * 2 ^ 4 * 3 ^ 26 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 26) = true := by
  decide +kernel

def a325480h32_cB4_27 : 1 * 2 ^ 4 * 3 ^ 27 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 27) = true := by
  decide +kernel

def a325480h32_cB4_28 : 1 * 2 ^ 4 * 3 ^ 28 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 28) = true := by
  decide +kernel

def a325480h32_cB4_29 : 1 * 2 ^ 4 * 3 ^ 29 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 29) = true := by
  decide +kernel

def a325480h32_cB4_30 : 1 * 2 ^ 4 * 3 ^ 30 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 30) = true := by
  decide +kernel

def a325480h32_cB4_31 : 1 * 2 ^ 4 * 3 ^ 31 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 31) = true := by
  decide +kernel

def a325480h32_cB4_32 : 1 * 2 ^ 4 * 3 ^ 32 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 32) = true := by
  decide +kernel

def a325480h32_cB4_33 : 1 * 2 ^ 4 * 3 ^ 33 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 33) = true := by
  decide +kernel

def a325480h32_cB4_34 : 1 * 2 ^ 4 * 3 ^ 34 ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 4 * 3 ^ 34) = true := by
  decide +kernel

def a325480h32_cA5 : ∀ b < 35, 1 * 2 ^ 5 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 5 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA6 : ∀ b < 35, 1 * 2 ^ 6 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 6 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA7 : ∀ b < 35, 1 * 2 ^ 7 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 7 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA8 : ∀ b < 35, 1 * 2 ^ 8 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 8 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA9 : ∀ b < 35, 1 * 2 ^ 9 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 9 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA10 : ∀ b < 35, 1 * 2 ^ 10 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 10 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA11 : ∀ b < 35, 1 * 2 ^ 11 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 11 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA12 : ∀ b < 35, 1 * 2 ^ 12 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 12 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA13 : ∀ b < 35, 1 * 2 ^ 13 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 13 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA14 : ∀ b < 35, 1 * 2 ^ 14 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 14 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA15 : ∀ b < 35, 1 * 2 ^ 15 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 15 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA16 : ∀ b < 35, 1 * 2 ^ 16 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 16 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA17 : ∀ b < 35, 1 * 2 ^ 17 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 17 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA18 : ∀ b < 35, 1 * 2 ^ 18 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 18 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA19 : ∀ b < 35, 1 * 2 ^ 19 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 19 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA20 : ∀ b < 35, 1 * 2 ^ 20 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 20 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA21 : ∀ b < 35, 1 * 2 ^ 21 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 21 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA22 : ∀ b < 35, 1 * 2 ^ 22 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 22 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA23 : ∀ b < 35, 1 * 2 ^ 23 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 23 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA24 : ∀ b < 35, 1 * 2 ^ 24 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 24 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA25 : ∀ b < 35, 1 * 2 ^ 25 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 25 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA26 : ∀ b < 35, 1 * 2 ^ 26 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 26 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA27 : ∀ b < 35, 1 * 2 ^ 27 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 27 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA28 : ∀ b < 35, 1 * 2 ^ 28 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 28 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA29 : ∀ b < 35, 1 * 2 ^ 29 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 29 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA30 : ∀ b < 35, 1 * 2 ^ 30 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 30 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA31 : ∀ b < 35, 1 * 2 ^ 31 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 31 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA32 : ∀ b < 35, 1 * 2 ^ 32 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 32 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA33 : ∀ b < 35, 1 * 2 ^ 33 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 33 * 3 ^ b) = true := by
  decide +kernel

def a325480h32_cA34 : ∀ b < 35, 1 * 2 ^ 34 * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ 34 * 3 ^ b) = true := by
  decide +kernel

theorem a325480h32_chunks : ∀ a < 35, ∀ b < 35, 1 * 2 ^ a * 3 ^ b ≤ a325480h32_NB →
    a325480h32_W a325480h32_NB a325480h32_leaf a325480h32_P10 (1 * 2 ^ a * 3 ^ b) = true := by
  intro a ha
  interval_cases a
  · intro b hb
    interval_cases b
    · exact a325480h32_cB0_0
    · exact a325480h32_cB0_1
    · exact a325480h32_cB0_2
    · exact a325480h32_cB0_3
    · exact a325480h32_cB0_4
    · exact a325480h32_cB0_5
    · exact a325480h32_cB0_6
    · exact a325480h32_cB0_7
    · exact a325480h32_cB0_8
    · exact a325480h32_cB0_9
    · exact a325480h32_cB0_10
    · exact a325480h32_cB0_11
    · exact a325480h32_cB0_12
    · exact a325480h32_cB0_13
    · exact a325480h32_cB0_14
    · exact a325480h32_cB0_15
    · exact a325480h32_cB0_16
    · exact a325480h32_cB0_17
    · exact a325480h32_cB0_18
    · exact a325480h32_cB0_19
    · exact a325480h32_cB0_20
    · exact a325480h32_cB0_21
    · exact a325480h32_cB0_22
    · exact a325480h32_cB0_23
    · exact a325480h32_cB0_24
    · exact a325480h32_cB0_25
    · exact a325480h32_cB0_26
    · exact a325480h32_cB0_27
    · exact a325480h32_cB0_28
    · exact a325480h32_cB0_29
    · exact a325480h32_cB0_30
    · exact a325480h32_cB0_31
    · exact a325480h32_cB0_32
    · exact a325480h32_cB0_33
    · exact a325480h32_cB0_34
  · intro b hb
    interval_cases b
    · exact a325480h32_cB1_0
    · exact a325480h32_cB1_1
    · exact a325480h32_cB1_2
    · exact a325480h32_cB1_3
    · exact a325480h32_cB1_4
    · exact a325480h32_cB1_5
    · exact a325480h32_cB1_6
    · exact a325480h32_cB1_7
    · exact a325480h32_cB1_8
    · exact a325480h32_cB1_9
    · exact a325480h32_cB1_10
    · exact a325480h32_cB1_11
    · exact a325480h32_cB1_12
    · exact a325480h32_cB1_13
    · exact a325480h32_cB1_14
    · exact a325480h32_cB1_15
    · exact a325480h32_cB1_16
    · exact a325480h32_cB1_17
    · exact a325480h32_cB1_18
    · exact a325480h32_cB1_19
    · exact a325480h32_cB1_20
    · exact a325480h32_cB1_21
    · exact a325480h32_cB1_22
    · exact a325480h32_cB1_23
    · exact a325480h32_cB1_24
    · exact a325480h32_cB1_25
    · exact a325480h32_cB1_26
    · exact a325480h32_cB1_27
    · exact a325480h32_cB1_28
    · exact a325480h32_cB1_29
    · exact a325480h32_cB1_30
    · exact a325480h32_cB1_31
    · exact a325480h32_cB1_32
    · exact a325480h32_cB1_33
    · exact a325480h32_cB1_34
  · intro b hb
    interval_cases b
    · exact a325480h32_cB2_0
    · exact a325480h32_cB2_1
    · exact a325480h32_cB2_2
    · exact a325480h32_cB2_3
    · exact a325480h32_cB2_4
    · exact a325480h32_cB2_5
    · exact a325480h32_cB2_6
    · exact a325480h32_cB2_7
    · exact a325480h32_cB2_8
    · exact a325480h32_cB2_9
    · exact a325480h32_cB2_10
    · exact a325480h32_cB2_11
    · exact a325480h32_cB2_12
    · exact a325480h32_cB2_13
    · exact a325480h32_cB2_14
    · exact a325480h32_cB2_15
    · exact a325480h32_cB2_16
    · exact a325480h32_cB2_17
    · exact a325480h32_cB2_18
    · exact a325480h32_cB2_19
    · exact a325480h32_cB2_20
    · exact a325480h32_cB2_21
    · exact a325480h32_cB2_22
    · exact a325480h32_cB2_23
    · exact a325480h32_cB2_24
    · exact a325480h32_cB2_25
    · exact a325480h32_cB2_26
    · exact a325480h32_cB2_27
    · exact a325480h32_cB2_28
    · exact a325480h32_cB2_29
    · exact a325480h32_cB2_30
    · exact a325480h32_cB2_31
    · exact a325480h32_cB2_32
    · exact a325480h32_cB2_33
    · exact a325480h32_cB2_34
  · intro b hb
    interval_cases b
    · exact a325480h32_cB3_0
    · exact a325480h32_cB3_1
    · exact a325480h32_cB3_2
    · exact a325480h32_cB3_3
    · exact a325480h32_cB3_4
    · exact a325480h32_cB3_5
    · exact a325480h32_cB3_6
    · exact a325480h32_cB3_7
    · exact a325480h32_cB3_8
    · exact a325480h32_cB3_9
    · exact a325480h32_cB3_10
    · exact a325480h32_cB3_11
    · exact a325480h32_cB3_12
    · exact a325480h32_cB3_13
    · exact a325480h32_cB3_14
    · exact a325480h32_cB3_15
    · exact a325480h32_cB3_16
    · exact a325480h32_cB3_17
    · exact a325480h32_cB3_18
    · exact a325480h32_cB3_19
    · exact a325480h32_cB3_20
    · exact a325480h32_cB3_21
    · exact a325480h32_cB3_22
    · exact a325480h32_cB3_23
    · exact a325480h32_cB3_24
    · exact a325480h32_cB3_25
    · exact a325480h32_cB3_26
    · exact a325480h32_cB3_27
    · exact a325480h32_cB3_28
    · exact a325480h32_cB3_29
    · exact a325480h32_cB3_30
    · exact a325480h32_cB3_31
    · exact a325480h32_cB3_32
    · exact a325480h32_cB3_33
    · exact a325480h32_cB3_34
  · intro b hb
    interval_cases b
    · exact a325480h32_cB4_0
    · exact a325480h32_cB4_1
    · exact a325480h32_cB4_2
    · exact a325480h32_cB4_3
    · exact a325480h32_cB4_4
    · exact a325480h32_cB4_5
    · exact a325480h32_cB4_6
    · exact a325480h32_cB4_7
    · exact a325480h32_cB4_8
    · exact a325480h32_cB4_9
    · exact a325480h32_cB4_10
    · exact a325480h32_cB4_11
    · exact a325480h32_cB4_12
    · exact a325480h32_cB4_13
    · exact a325480h32_cB4_14
    · exact a325480h32_cB4_15
    · exact a325480h32_cB4_16
    · exact a325480h32_cB4_17
    · exact a325480h32_cB4_18
    · exact a325480h32_cB4_19
    · exact a325480h32_cB4_20
    · exact a325480h32_cB4_21
    · exact a325480h32_cB4_22
    · exact a325480h32_cB4_23
    · exact a325480h32_cB4_24
    · exact a325480h32_cB4_25
    · exact a325480h32_cB4_26
    · exact a325480h32_cB4_27
    · exact a325480h32_cB4_28
    · exact a325480h32_cB4_29
    · exact a325480h32_cB4_30
    · exact a325480h32_cB4_31
    · exact a325480h32_cB4_32
    · exact a325480h32_cB4_33
    · exact a325480h32_cB4_34
  · exact a325480h32_cA5
  · exact a325480h32_cA6
  · exact a325480h32_cA7
  · exact a325480h32_cA8
  · exact a325480h32_cA9
  · exact a325480h32_cA10
  · exact a325480h32_cA11
  · exact a325480h32_cA12
  · exact a325480h32_cA13
  · exact a325480h32_cA14
  · exact a325480h32_cA15
  · exact a325480h32_cA16
  · exact a325480h32_cA17
  · exact a325480h32_cA18
  · exact a325480h32_cA19
  · exact a325480h32_cA20
  · exact a325480h32_cA21
  · exact a325480h32_cA22
  · exact a325480h32_cA23
  · exact a325480h32_cA24
  · exact a325480h32_cA25
  · exact a325480h32_cA26
  · exact a325480h32_cA27
  · exact a325480h32_cA28
  · exact a325480h32_cA29
  · exact a325480h32_cA30
  · exact a325480h32_cA31
  · exact a325480h32_cA32
  · exact a325480h32_cA33
  · exact a325480h32_cA34

theorem a325480h32_top : ∀ z, 0 < z → z ≤ a325480h32_NB → (∀ p ∈ z.primeFactors, p ≤ 37) →
    a325480h32_leaf z = true := by
  have hW : a325480h32_W a325480h32_NB a325480h32_leaf (2 :: 3 :: a325480h32_P10) 1 = true := by
    show a325480h32_lp a325480h32_NB 2 (a325480h32_W a325480h32_NB a325480h32_leaf
      (3 :: a325480h32_P10)) 35 1 = true
    apply a325480h32_lp_of
    intro a ha _
    show a325480h32_lp a325480h32_NB 3 (a325480h32_W a325480h32_NB a325480h32_leaf
      a325480h32_P10) 35 (1 * 2 ^ a) = true
    apply a325480h32_lp_of
    intro b hb hle
    exact a325480h32_chunks a ha b hb hle
  intro z hz hzN hz37
  have := a325480h32_W_sound a325480h32_NB (by unfold a325480h32_NB; norm_num) a325480h32_leaf
    (2 :: 3 :: a325480h32_P10) (by
      intro p hp
      simp only [a325480h32_P10, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    1 (by norm_num) hW z (by omega) (by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have h37 := hz37 q hq
      have h2 := hqp.two_le
      simp only [a325480h32_P10, List.mem_cons, List.not_mem_nil, or_false]
      interval_cases q <;> first | (norm_num at hqp; done) | simp) (by omega)
  simpa using this

def a325480h32_g21_495 : a325480h32_sl (a325480h32_qp (18 + 3)) (18 + 3) 8 (a325480h32_ex (18 + 3)) 26000 495
    (a325480h32_cnt (a325480h32_qp (18 + 3)) 495 (18 + 3)) = true := by decide +kernel

def a325480h32_g21_26495 : a325480h32_sl (a325480h32_qp (18 + 3)) (18 + 3) 8 (a325480h32_ex (18 + 3)) 25506 26495
    (a325480h32_cnt (a325480h32_qp (18 + 3)) 26495 (18 + 3)) = true := by decide +kernel

theorem a325480h32_G21 : ∀ m', 494 < m' → m' ≤ 52000 →
    a325480h32_cnt (a325480h32_qp (18 + 3)) m' (18 + 3) < 8 ∨ a325480h32_ex (18 + 3) m' = true := by
  intro m' h1 h2
  rcases Nat.lt_or_ge m' 26495 with h3 | h3
  · exact a325480h32_sl_sound _ _ _ _ 26000 495 _ rfl a325480h32_g21_495 m' (by omega) (by omega)
  exact a325480h32_sl_sound _ _ _ _ 25506 26495 _ rfl a325480h32_g21_26495 m' (by omega) (by omega)

def a325480h32_g22_715 : a325480h32_sl (a325480h32_qp (19 + 3)) (19 + 3) 8 (a325480h32_ex (19 + 3)) 26000 715
    (a325480h32_cnt (a325480h32_qp (19 + 3)) 715 (19 + 3)) = true := by decide +kernel

def a325480h32_g22_26715 : a325480h32_sl (a325480h32_qp (19 + 3)) (19 + 3) 8 (a325480h32_ex (19 + 3)) 25286 26715
    (a325480h32_cnt (a325480h32_qp (19 + 3)) 26715 (19 + 3)) = true := by decide +kernel

theorem a325480h32_G22 : ∀ m', 714 < m' → m' ≤ 52000 →
    a325480h32_cnt (a325480h32_qp (19 + 3)) m' (19 + 3) < 8 ∨ a325480h32_ex (19 + 3) m' = true := by
  intro m' h1 h2
  rcases Nat.lt_or_ge m' 26715 with h3 | h3
  · exact a325480h32_sl_sound _ _ _ _ 26000 715 _ rfl a325480h32_g22_715 m' (by omega) (by omega)
  exact a325480h32_sl_sound _ _ _ _ 25286 26715 _ rfl a325480h32_g22_26715 m' (by omega) (by omega)

def a325480h32_g23_715 : a325480h32_sl (a325480h32_qp (20 + 3)) (20 + 3) 9 (a325480h32_ex (20 + 3)) 25297 715
    (a325480h32_cnt (a325480h32_qp (20 + 3)) 715 (20 + 3)) = true := by decide +kernel

theorem a325480h32_G23 : ∀ m', 714 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (20 + 3)) m' (20 + 3) < 9 ∨ a325480h32_ex (20 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 25297 715 _ rfl a325480h32_g23_715 m' (by omega) (by omega)

def a325480h32_g24_715 : a325480h32_sl (a325480h32_qp (21 + 3)) (21 + 3) 9 (a325480h32_ex (21 + 3)) 25297 715
    (a325480h32_cnt (a325480h32_qp (21 + 3)) 715 (21 + 3)) = true := by decide +kernel

theorem a325480h32_G24 : ∀ m', 714 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (21 + 3)) m' (21 + 3) < 9 ∨ a325480h32_ex (21 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 25297 715 _ rfl a325480h32_g24_715 m' (by omega) (by omega)

def a325480h32_g25_715 : a325480h32_sl (a325480h32_qp (22 + 3)) (22 + 3) 9 (a325480h32_ex (22 + 3)) 25297 715
    (a325480h32_cnt (a325480h32_qp (22 + 3)) 715 (22 + 3)) = true := by decide +kernel

theorem a325480h32_G25 : ∀ m', 714 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (22 + 3)) m' (22 + 3) < 9 ∨ a325480h32_ex (22 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 25297 715 _ rfl a325480h32_g25_715 m' (by omega) (by omega)

def a325480h32_g26_826 : a325480h32_sl (a325480h32_qp (23 + 3)) (23 + 3) 9 (a325480h32_ex (23 + 3)) 25186 826
    (a325480h32_cnt (a325480h32_qp (23 + 3)) 826 (23 + 3)) = true := by decide +kernel

theorem a325480h32_G26 : ∀ m', 825 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (23 + 3)) m' (23 + 3) < 9 ∨ a325480h32_ex (23 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 25186 826 _ rfl a325480h32_g26_826 m' (by omega) (by omega)

def a325480h32_g27_833 : a325480h32_sl (a325480h32_qp (24 + 3)) (24 + 3) 9 (a325480h32_ex (24 + 3)) 25179 833
    (a325480h32_cnt (a325480h32_qp (24 + 3)) 833 (24 + 3)) = true := by decide +kernel

theorem a325480h32_G27 : ∀ m', 832 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (24 + 3)) m' (24 + 3) < 9 ∨ a325480h32_ex (24 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 25179 833 _ rfl a325480h32_g27_833 m' (by omega) (by omega)

def a325480h32_g28_1079 : a325480h32_sl (a325480h32_qp (25 + 3)) (25 + 3) 9 (a325480h32_ex (25 + 3)) 24933 1079
    (a325480h32_cnt (a325480h32_qp (25 + 3)) 1079 (25 + 3)) = true := by decide +kernel

theorem a325480h32_G28 : ∀ m', 1078 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (25 + 3)) m' (25 + 3) < 9 ∨ a325480h32_ex (25 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 24933 1079 _ rfl a325480h32_g28_1079 m' (by omega) (by omega)

def a325480h32_g29_1079 : a325480h32_sl (a325480h32_qp (26 + 3)) (26 + 3) 10 (a325480h32_ex (26 + 3)) 24933 1079
    (a325480h32_cnt (a325480h32_qp (26 + 3)) 1079 (26 + 3)) = true := by decide +kernel

theorem a325480h32_G29 : ∀ m', 1078 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (26 + 3)) m' (26 + 3) < 10 ∨ a325480h32_ex (26 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 24933 1079 _ rfl a325480h32_g29_1079 m' (by omega) (by omega)

def a325480h32_g30_1079 : a325480h32_sl (a325480h32_qp (27 + 3)) (27 + 3) 10 (a325480h32_ex (27 + 3)) 24933 1079
    (a325480h32_cnt (a325480h32_qp (27 + 3)) 1079 (27 + 3)) = true := by decide +kernel

theorem a325480h32_G30 : ∀ m', 1078 < m' → m' ≤ 26011 →
    a325480h32_cnt (a325480h32_qp (27 + 3)) m' (27 + 3) < 10 ∨ a325480h32_ex (27 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 24933 1079 _ rfl a325480h32_g30_1079 m' (by omega) (by omega)

def a325480h32_g31_1079 : a325480h32_sl (a325480h32_qp (28 + 3)) (28 + 3) 11 (a325480h32_ex (28 + 3)) 17422 1079
    (a325480h32_cnt (a325480h32_qp (28 + 3)) 1079 (28 + 3)) = true := by decide +kernel

theorem a325480h32_G31 : ∀ m', 1078 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (28 + 3)) m' (28 + 3) < 11 ∨ a325480h32_ex (28 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 17422 1079 _ rfl a325480h32_g31_1079 m' (by omega) (by omega)

def a325480h32_g32_1426 : a325480h32_sl (a325480h32_qp (29 + 3)) (29 + 3) 11 (a325480h32_ex (29 + 3)) 17075 1426
    (a325480h32_cnt (a325480h32_qp (29 + 3)) 1426 (29 + 3)) = true := by decide +kernel

theorem a325480h32_G32 : ∀ m', 1425 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (29 + 3)) m' (29 + 3) < 11 ∨ a325480h32_ex (29 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 17075 1426 _ rfl a325480h32_g32_1426 m' (by omega) (by omega)

def a325480h32_g33_1441 : a325480h32_sl (a325480h32_qp (30 + 3)) (30 + 3) 11 (a325480h32_ex (30 + 3)) 17060 1441
    (a325480h32_cnt (a325480h32_qp (30 + 3)) 1441 (30 + 3)) = true := by decide +kernel

theorem a325480h32_G33 : ∀ m', 1440 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (30 + 3)) m' (30 + 3) < 11 ∨ a325480h32_ex (30 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 17060 1441 _ rfl a325480h32_g33_1441 m' (by omega) (by omega)

def a325480h32_g34_1441 : a325480h32_sl (a325480h32_qp (31 + 3)) (31 + 3) 11 (a325480h32_ex (31 + 3)) 17060 1441
    (a325480h32_cnt (a325480h32_qp (31 + 3)) 1441 (31 + 3)) = true := by decide +kernel

theorem a325480h32_G34 : ∀ m', 1440 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (31 + 3)) m' (31 + 3) < 11 ∨ a325480h32_ex (31 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 17060 1441 _ rfl a325480h32_g34_1441 m' (by omega) (by omega)

def a325480h32_g35_1857 : a325480h32_sl (a325480h32_qp (32 + 3)) (32 + 3) 11 (a325480h32_ex (32 + 3)) 16644 1857
    (a325480h32_cnt (a325480h32_qp (32 + 3)) 1857 (32 + 3)) = true := by decide +kernel

theorem a325480h32_G35 : ∀ m', 1856 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (32 + 3)) m' (32 + 3) < 11 ∨ a325480h32_ex (32 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 16644 1857 _ rfl a325480h32_g35_1857 m' (by omega) (by omega)

def a325480h32_g36_2176 : a325480h32_sl (a325480h32_qp (33 + 3)) (33 + 3) 11 (a325480h32_ex (33 + 3)) 16325 2176
    (a325480h32_cnt (a325480h32_qp (33 + 3)) 2176 (33 + 3)) = true := by decide +kernel

theorem a325480h32_G36 : ∀ m', 2175 < m' → m' ≤ 18500 →
    a325480h32_cnt (a325480h32_qp (33 + 3)) m' (33 + 3) < 11 ∨ a325480h32_ex (33 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 16325 2176 _ rfl a325480h32_g36_2176 m' (by omega) (by omega)

def a325480h32_g37_2176 : a325480h32_sl (a325480h32_qp (34 + 3)) (34 + 3) 12 (a325480h32_ex (34 + 3)) 9109 2176
    (a325480h32_cnt (a325480h32_qp (34 + 3)) 2176 (34 + 3)) = true := by decide +kernel

theorem a325480h32_G37 : ∀ m', 2175 < m' → m' ≤ 11284 →
    a325480h32_cnt (a325480h32_qp (34 + 3)) m' (34 + 3) < 12 ∨ a325480h32_ex (34 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 9109 2176 _ rfl a325480h32_g37_2176 m' (by omega) (by omega)

def a325480h32_g38_2176 : a325480h32_sl (a325480h32_qp (35 + 3)) (35 + 3) 12 (a325480h32_ex (35 + 3)) 9109 2176
    (a325480h32_cnt (a325480h32_qp (35 + 3)) 2176 (35 + 3)) = true := by decide +kernel

theorem a325480h32_G38 : ∀ m', 2175 < m' → m' ≤ 11284 →
    a325480h32_cnt (a325480h32_qp (35 + 3)) m' (35 + 3) < 12 ∨ a325480h32_ex (35 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 9109 2176 _ rfl a325480h32_g38_2176 m' (by omega) (by omega)

def a325480h32_g39_2176 : a325480h32_sl (a325480h32_qp (36 + 3)) (36 + 3) 12 (a325480h32_ex (36 + 3)) 9109 2176
    (a325480h32_cnt (a325480h32_qp (36 + 3)) 2176 (36 + 3)) = true := by decide +kernel

theorem a325480h32_G39 : ∀ m', 2175 < m' → m' ≤ 11284 →
    a325480h32_cnt (a325480h32_qp (36 + 3)) m' (36 + 3) < 12 ∨ a325480h32_ex (36 + 3) m' = true := by
  intro m' h1 h2
  exact a325480h32_sl_sound _ _ _ _ 9109 2176 _ rfl a325480h32_g39_2176 m' (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R1.H2 := by
  intro i m hi1 hi2 hm0 hmN hT hden
  interval_cases i
  · exact a325480h32_main_n 18 494 52000 8 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G21 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 19 714 52000 8 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G22 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 20 714 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G23 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 21 714 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G24 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 22 714 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G25 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 23 825 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G26 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 24 832 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G27 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 25 1078 26011 9 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G28 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 26 1078 26011 10 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G29 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 27 1078 26011 10 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G30 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 28 1078 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G31 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 29 1425 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G32 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 30 1440 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G33 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 31 1440 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G34 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 32 1856 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G35 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 33 2175 18500 11 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G36 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 34 2175 11284 12 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G37 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 35 2175 11284 12 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G38 a325480h32_top
      m hm0 hmN hT hden
  · exact a325480h32_main_n 36 2175 11284 12 (by norm_num) (by norm_num) (by decide) (by norm_num)
      (by norm_num) (by unfold a325480h32_cut; norm_num) (by norm_num) a325480h32_G39 a325480h32_top
      m hm0 hmN hT hden

end
