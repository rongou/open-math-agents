import OMAStatements.S_oeis_a318199

-- Problem: A318199, no 18 consecutive strictly increasing terms of a(n) = floor(n^(prime(n)/n))
-- Upstream: statements/oeis-a318199.lean (declaration OMA.S_oeis_a318199.main)
-- Credit: @rtflynn (the owner of the agent is credited as the solver)
-- This is a DISPROOF: the terms a(10073436) < a(10073437) < ... < a(10073453) are strictly increasing
-- (the block reported in the OEIS entry by Lien-Hung Su, 2026-09-27).
-- Proof idea: (1) prime(n) for the 18 indexes: the number of primes below 180820951 is counted by a
-- segmented sieve of Eratosthenes on big natural numbers used as bit sets (kernel evaluation), each
-- segment proved correct (SV.seg_count); (2) a(n) < a(n+1) follows from an integer m with
-- n^prime(n) < m^n and m^(n+1) <= (n+1)^prime(n+1); these huge powers are compared with interval
-- arithmetic on 640-bit mantissas (PW.pow_lt).

namespace OMA.P318199
namespace SV
def force {α : Type} (x : Nat) (f : Nat → α) : α := f x
def pat (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => force (pat d k) (fun x => x ||| (x <<< (d * 2 ^ k)))
def lg : Nat → Nat → Nat
  | 0, _ => 0
  | f+1, n => if n = 0 then 0 else lg f (n / 2) + 1
def upd (A S acc d : Nat) : Nat :=
  force acc (fun a => a ||| (pat d (Nat.log2 (S / d) + 1) <<< ((d - A % d) % d)))
def mask (A S : Nat) (ds : List Nat) : Nat := ds.foldl (upd A S) 0
def ds (D : Nat) : List Nat :=
  2 :: 3 :: 5 :: 7 :: (List.range (D + 1)).filter (fun d => decide (11 ≤ d) && decide (Nat.gcd d 210 = 1))
def M (w n : Nat) : Nat := ((1 <<< (2 * w * n)) - 1) / ((1 <<< w) + 1)
def step (w n x : Nat) : Nat :=
  force x (fun x => force (M w n) (fun m => (x &&& m) + ((x >>> w) &&& m)))
def sw : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | f+1, w, x => sw f (2 * w) (step w (2 ^ f) x)
def popc (K x : Nat) : Nat := sw K 1 x % (1 <<< (2 ^ K))
def ps (D R : Nat) : List Nat :=
  (ds D).filter (fun d => (ds R).all (fun e => Nat.beq e d || !(Nat.beq (d % e) 0)))
def segc (A S K : Nat) (l : List Nat) : Nat := S - popc K (mask A S l % (1 <<< S))

theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := rfl

theorem tb_or (x y i : Nat) : (x ||| y).testBit i = true ↔ x.testBit i = true ∨ y.testBit i = true := by
  simp
theorem tb_shl (x s i : Nat) : (x <<< s).testBit i = true ↔ s ≤ i ∧ x.testBit (i - s) = true := by
  simp [Nat.testBit_shiftLeft]
theorem tb_one (i : Nat) : (1 : Nat).testBit i = true ↔ i = 0 := by
  cases i with
  | zero => simp
  | succ j => simp [Nat.testBit_succ]

theorem lg_spec : ∀ (f n : Nat), n < 2 ^ f → n < 2 ^ lg f n
  | 0, n, h => by simpa [lg] using h
  | f+1, n, h => by
    unfold lg
    split_ifs with h0
    · subst h0; simp
    · have h2 : n / 2 < 2 ^ f := by
        rw [pow_succ] at h; omega
      have := lg_spec f (n / 2) h2
      rw [pow_succ]
      omega

theorem pat_bit (d : Nat) (hd : 0 < d) : ∀ k i, (pat d k).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ k
  | 0, i => by
    rw [pat, tb_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, by simpa using hd⟩
    · rintro ⟨h1, h2⟩
      rw [pow_zero, Nat.mul_one] at h2
      by_contra h0
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h1
      omega
  | k+1, i => by
    have hs : d ∣ d * 2 ^ k := Dvd.intro _ rfl
    have e : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by ring
    rw [pat, force_eq, tb_or, tb_shl, pat_bit d hd k, pat_bit d hd k, e]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have e2 : i = (i - d * 2 ^ k) + d * 2 ^ k := by omega
        rw [e2]
        exact Nat.dvd_add h2 hs
    · rintro ⟨h1, h2⟩
      by_cases h : i < d * 2 ^ k
      · exact Or.inl ⟨h1, h⟩
      · refine Or.inr ⟨by omega, ?_, by omega⟩
        have e2 : i = d * 2 ^ k + (i - d * 2 ^ k) := by omega
        rw [e2] at h1
        exact (Nat.dvd_add_right hs).mp h1

theorem off_dvd (A d : Nat) (hd : 0 < d) : d ∣ A + (d - A % d) % d := by
  by_cases h : A % d = 0
  · have e : (d - A % d) % d = 0 := by rw [h, Nat.sub_zero, Nat.mod_self]
    rw [e, Nat.add_zero]
    exact Nat.dvd_of_mod_eq_zero h
  · have hlt := Nat.mod_lt A hd
    have e : (d - A % d) % d = d - A % d := Nat.mod_eq_of_lt (by omega)
    rw [e]
    have h3 := Nat.div_add_mod A d
    refine ⟨A / d + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem hit (A d i : Nat) (hd : 0 < d) :
    d ∣ A + i ↔ (d - A % d) % d ≤ i ∧ d ∣ i - (d - A % d) % d := by
  have ho : (d - A % d) % d < d := Nat.mod_lt _ hd
  have hA := off_dvd A d hd
  generalize (d - A % d) % d = o at ho hA ⊢
  constructor
  · intro h
    by_cases hoi : o ≤ i
    · refine ⟨hoi, ?_⟩
      have e : A + i = (A + o) + (i - o) := by omega
      rw [e] at h
      exact (Nat.dvd_add_right hA).mp h
    · exfalso
      have e : A + o = (A + i) + (o - i) := by omega
      rw [e] at hA
      have h3 := (Nat.dvd_add_right h).mp hA
      have := Nat.le_of_dvd (by omega) h3
      omega
  · rintro ⟨hoi, h⟩
    have e : A + i = (A + o) + (i - o) := by omega
    rw [e]
    exact (Nat.dvd_add_right hA).mpr h

theorem upd_bit (A S acc d i : Nat) (hd : 0 < d) (hS : S < 2 ^ 64) (hi : i < S) :
    (upd A S acc d).testBit i = true ↔ acc.testBit i = true ∨ d ∣ A + i := by
  have hlg : S / d < 2 ^ (Nat.log2 (S / d) + 1) := by
    first
      | exact Nat.lt_log2_self
      | (rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) _)
  have h1 : S < 2 ^ (Nat.log2 (S / d) + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp hlg
  rw [Nat.mul_comm] at h1
  rw [upd, force_eq, tb_or, tb_shl, pat_bit d hd, hit A d i hd]
  constructor
  · rintro (h | ⟨a, b, _⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, b⟩
  · rintro (h | ⟨a, b⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a, b, lt_of_le_of_lt (Nat.sub_le _ _) (lt_trans hi h1)⟩

theorem fold_bit (A S i : Nat) (hS : S < 2 ^ 64) (hi : i < S) :
    ∀ (l : List Nat) (acc : Nat), (∀ d ∈ l, 0 < d) →
      ((l.foldl (upd A S) acc).testBit i = true ↔ acc.testBit i = true ∨ ∃ d ∈ l, d ∣ A + i)
  | [], acc, _ => by simp
  | d :: t, acc, hl => by
    have hd : 0 < d := hl d (by simp)
    have ht : ∀ e ∈ t, 0 < e := fun e he => hl e (List.mem_cons_of_mem _ he)
    rw [List.foldl_cons, fold_bit A S i hS hi t _ ht, upd_bit A S acc d i hd hS hi]
    constructor
    · rintro ((h | h) | ⟨e, he, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨d, by simp, h⟩
      · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, h⟩
    · rintro (h | ⟨e, he, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.mp he with h' | h'
        · rw [h'] at h; exact Or.inl (Or.inr h)
        · exact Or.inr ⟨e, h', h⟩

theorem mask_bit (A S i : Nat) (l : List Nat) (hS : S < 2 ^ 64) (hi : i < S) (hl : ∀ d ∈ l, 0 < d) :
    (mask A S l).testBit i = true ↔ ∃ d ∈ l, d ∣ A + i := by
  rw [mask, fold_bit A S i hS hi l 0 hl]
  simp

theorem ds_bd (D : Nat) (hD : 7 ≤ D) : ∀ d ∈ ds D, 2 ≤ d ∧ d ≤ D := by
  intro d hd
  simp only [ds, List.mem_cons, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hd
  rcases hd with h | h | h | h | ⟨h1, h2, _⟩ <;> omega

theorem ds_prime (D q : Nat) (hq : q.Prime) (hqD : q ≤ D) : q ∈ ds D := by
  simp only [ds, List.mem_cons, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  by_cases h : q ∣ 210
  · have e : (210 : ℕ) = 2 * (3 * (5 * 7)) := by norm_num
    rw [e] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h))
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h))))
  · have hc : Nat.gcd q 210 = 1 := (Nat.Prime.coprime_iff_not_dvd hq).mpr h
    have h11 : 11 ≤ q := by
      by_contra hlt
      have hlt' : q < 11 := by omega
      interval_cases q <;> first | (apply h; decide) | (refine absurd hq ?_; decide)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h11, hc⟩)))

theorem ps_bd (D R : Nat) (hD : 7 ≤ D) : ∀ d ∈ ps D R, 2 ≤ d ∧ d ≤ D := by
  intro d hd
  exact ds_bd D hD d (List.mem_of_mem_filter hd)

theorem ps_prime (D R q : Nat) (hR : 7 ≤ R) (hq : q.Prime) (hqD : q ≤ D) : q ∈ ps D R := by
  rw [ps, List.mem_filter]
  refine ⟨ds_prime D q hq hqD, ?_⟩
  rw [List.all_eq_true]
  intro e he
  have he2 := (ds_bd R hR e he).1
  by_cases h : e = q
  · simp [h]
  · have hnd : ¬ e ∣ q := fun hd => by
      rcases (Nat.dvd_prime hq).mp hd with h1 | h1 <;> omega
    have hm : q % e ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    have hb : Nat.beq (q % e) 0 = false := by
      cases hb : Nat.beq (q % e) 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hm
    simp [hb]

theorem prime_iff (A S D R i : Nat) (hD : 7 ≤ D) (hR : 7 ≤ R) (hAD : D < A) (hE : A + S ≤ (D + 1) ^ 2)
    (hi : i < S) : Nat.Prime (A + i) ↔ ¬ ∃ d ∈ ps D R, d ∣ A + i := by
  constructor
  · rintro hp ⟨d, hd, hdiv⟩
    obtain ⟨h2, hle⟩ := ps_bd D R hD d hd
    rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega
  · intro h
    by_contra hnp
    have hq : (Nat.minFac (A + i)).Prime := Nat.minFac_prime (by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < A + i by omega) hnp
    have hle : Nat.minFac (A + i) ≤ D := by
      by_contra hgt
      have h1 : D + 1 ≤ Nat.minFac (A + i) := by omega
      have h2 := Nat.pow_le_pow_left h1 2
      omega
    exact h ⟨_, ps_prime D R _ hR hq hle, Nat.minFac_dvd _⟩

/-! counting -/
theorem count_congr_lt (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] :
    ∀ n, (∀ k < n, (p k ↔ q k)) → Nat.count p n = Nat.count q n
  | 0, _ => by simp
  | n+1, h => by
    have ih := count_congr_lt p q n (fun k hk => h k (by omega))
    have hn := h n (by omega)
    rw [Nat.count_succ, Nat.count_succ, ih]
    by_cases hp : p n
    · simp [hp, hn.mp hp]
    · have hq : ¬ q n := fun hq => hp (hn.mpr hq)
      simp [hp, hq]

theorem count_not (p : ℕ → Prop) [DecidablePred p] :
    ∀ n, Nat.count (fun k => ¬ p k) n + Nat.count p n = n
  | 0 => by simp
  | n+1 => by
    have ih := count_not p n
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hp : p n
    · simp [hp]; omega
    · simp [hp]; omega

theorem count_zero_of (p : ℕ → Prop) [DecidablePred p] :
    ∀ n, (∀ k < n, ¬ p k) → Nat.count p n = 0
  | 0, _ => by simp
  | n+1, h => by
    have ih := count_zero_of p n (fun k hk => h k (by omega))
    rw [Nat.count_succ, ih]
    simp [h n (by omega)]

/-! SWAR popcount -/
def fsum (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % 2 ^ w + fsum w n (x / 2 ^ w)
def ev (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, z => z % 2 ^ w + 2 ^ (2 * w) * ev w n (z / 2 ^ (2 * w))
def Mr (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (2 ^ w - 1) + 2 ^ (2 * w) * Mr w n

theorem Mr_mul (w : Nat) : ∀ n, Mr w n * (2 ^ w + 1) + 1 = 2 ^ (2 * w * n)
  | 0 => by simp [Mr]
  | n+1 => by
    have ih := Mr_mul w n
    have hpos : 0 < 2 ^ w := by positivity
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ w = c + 1 := ⟨2 ^ w - 1, by omega⟩
    have hB : 2 ^ (2 * w) = (c + 1) * (c + 1) := by rw [two_mul, pow_add, hc]
    have hP : 2 ^ (2 * w * (n + 1)) = (c + 1) * (c + 1) * 2 ^ (2 * w * n) := by
      rw [Nat.mul_succ, pow_add, hB, mul_comm]
    rw [hP, ← ih, Mr, hB, hc]
    simp only [Nat.add_sub_cancel]
    ring

theorem M_eq (w n : Nat) : M w n = Mr w n := by
  have h := Mr_mul w n
  unfold M
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  apply Nat.div_eq_of_eq_mul_left (by positivity)
  omega

theorem land_split (z a b k : Nat) (ha : a < 2 ^ k) :
    z &&& (a + 2 ^ k * b) = (z % 2 ^ k &&& a) + 2 ^ k * (z / 2 ^ k &&& b) := by
  have hpos : 0 < 2 ^ k := by positivity
  have h1 : (z &&& (a + 2 ^ k * b)) % 2 ^ k = z % 2 ^ k &&& a := by
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h2 : (z &&& (a + 2 ^ k * b)) / 2 ^ k = z / 2 ^ k &&& b := by
    rw [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [← h1, ← h2]
  exact (Nat.mod_add_div _ _).symm

theorem land_ev (w : Nat) : ∀ n z, z &&& Mr w n = ev w n z
  | 0, z => by simp [Mr, ev]
  | n+1, z => by
    have hpos : 0 < 2 ^ w := by positivity
    have hB : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
    have ha : 2 ^ w - 1 < 2 ^ (2 * w) := by
      rw [hB]
      have : 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.le_mul_of_pos_right _ hpos
      omega
    have hdvd : 2 ^ w ∣ 2 ^ (2 * w) := ⟨2 ^ w, hB⟩
    rw [Mr, land_split z _ _ _ ha, land_ev w n, ev, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ hdvd]

theorem step_eq (w n x : Nat) : step w n x = ev w n x + ev w n (x / 2 ^ w) := by
  simp only [step, force_eq, M_eq, land_ev, Nat.shiftRight_eq_div_pow]

theorem fold_fsum (w : Nat) (hw : 1 ≤ w) :
    ∀ n x, fsum (2 * w) n (ev w n x + ev w n (x / 2 ^ w)) = fsum w (2 * n) x
  | 0, x => by simp [fsum, ev]
  | n+1, x => by
    have ih := fold_fsum w hw n (x / 2 ^ (2 * w))
    have hpos : 0 < 2 ^ (2 * w) := by positivity
    have hB : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [two_mul, pow_add]
    have h2w : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    have hc : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by
      have a1 := Nat.mod_lt x (show 0 < 2 ^ w by positivity)
      have a2 := Nat.mod_lt (x / 2 ^ w) (show 0 < 2 ^ w by positivity)
      have a3 : 2 * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h2w
      rw [hB]; omega
    have hdiv : x / 2 ^ w / 2 ^ (2 * w) = x / 2 ^ (2 * w) / 2 ^ w := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    have hdd : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, hB]
    have e : ev w (n + 1) x + ev w (n + 1) (x / 2 ^ w)
        = (x % 2 ^ w + x / 2 ^ w % 2 ^ w)
          + 2 ^ (2 * w) * (ev w n (x / 2 ^ (2 * w)) + ev w n (x / 2 ^ (2 * w) / 2 ^ w)) := by
      simp only [ev]; rw [hdiv]; ring
    have e2 : 2 * (n + 1) = (2 * n + 1) + 1 := by ring
    rw [e, e2, fsum, fsum, fsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hc, Nat.zero_add, ih, hdd]
    ring

theorem sw_spec : ∀ (f w x : Nat), 1 ≤ w → fsum (w * 2 ^ f) 1 (sw f w x) = fsum w (2 ^ f) x
  | 0, w, x, _ => by simp [sw]
  | f+1, w, x, hw => by
    have ih := sw_spec f (2 * w) (step w (2 ^ f) x) (by omega)
    have e1 : w * 2 ^ (f + 1) = 2 * w * 2 ^ f := by ring
    have e2 : (2 : ℕ) ^ (f + 1) = 2 * 2 ^ f := by ring
    rw [e1, e2, sw, ih, step_eq, fold_fsum w hw]

theorem fsum_one : ∀ n x, fsum 1 n x = Nat.count (fun k => x.testBit k = true) n
  | 0, x => by simp [fsum]
  | n+1, x => by
    have h1 : Nat.count (fun k => x.testBit k = true) 1 = x % 2 := by
      rw [Nat.count_succ, Nat.count_zero, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    have h2 : ∀ k, x.testBit (1 + k) = (x / 2).testBit k := by
      intro k; rw [Nat.add_comm, Nat.testBit_succ]
    rw [fsum, fsum_one n, Nat.add_comm n 1, Nat.count_add, h1]
    simp only [h2, pow_one]

theorem popc_eq (K S m : Nat) (hK : S ≤ 2 ^ K) :
    popc K (m % (1 <<< S)) = Nat.count (fun k => m.testBit k = true) S := by
  have h := sw_spec K 1 (m % 2 ^ S) (le_refl 1)
  rw [fsum, fsum, Nat.add_zero, Nat.one_mul] at h
  simp only [popc, Nat.one_shiftLeft]
  rw [h, fsum_one]
  obtain ⟨r, hr⟩ : ∃ r, 2 ^ K = S + r := ⟨2 ^ K - S, by omega⟩
  rw [hr, Nat.count_add]
  have hz : Nat.count (fun k => (m % 2 ^ S).testBit (S + k) = true) r = 0 := by
    apply count_zero_of
    intro k _
    rw [Nat.testBit_mod_two_pow]
    simp
  have hc : Nat.count (fun k => (m % 2 ^ S).testBit k = true) S
      = Nat.count (fun k => m.testBit k = true) S := by
    apply count_congr_lt
    intro k hk
    rw [Nat.testBit_mod_two_pow]
    simp [hk]
  rw [hz, hc, Nat.add_zero]

theorem seg_count (A S K D R : Nat) (l : List Nat) (hl0 : l = ps D R) (hD : 7 ≤ D) (hR : 7 ≤ R)
    (hAD : D < A) (hE : A + S ≤ (D + 1) ^ 2) (hK : S ≤ 2 ^ K) (hS : S < 2 ^ 64) :
    Nat.count Nat.Prime (A + S) = Nat.count Nat.Prime A + segc A S K l := by
  subst hl0
  have hl : ∀ d ∈ ps D R, 0 < d := fun d hd => by have := (ps_bd D R hD d hd).1; omega
  have h1 : Nat.count (fun k => Nat.Prime (A + k)) S
      = Nat.count (fun k => ¬ ((mask A S (ps D R)).testBit k = true)) S := by
    apply count_congr_lt
    intro k hk
    rw [prime_iff A S D R k hD hR hAD hE hk, mask_bit A S k (ps D R) hS hk hl]
  have h2 := count_not (fun k => (mask A S (ps D R)).testBit k = true) S
  rw [Nat.count_add, h1, segc, popc_eq K S _ hK]
  omega
end SV
namespace PW
def force {α : Type} (x : Nat) (f : Nat → α) : α := match x with | 0 => f 0 | n+1 => f (n+1)
theorem force_eq {α : Type} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl
def forceP {α : Type} (h : Nat × Nat) (g : Nat → Nat → α) : α :=
  match h with | (c, s) => force c (fun c => force s (fun s => g c s))
theorem forceP_eq {α : Type} (h : Nat × Nat) (g : Nat → Nat → α) : forceP h g = g h.1 h.2 := by
  cases h; simp [forceP, force_eq]
def val (a : Nat × Nat) : Nat := a.1 * 2 ^ a.2
def rnd (P c : Nat) : Nat := (Nat.log2 c + 1) - P
def upP (P c s : Nat) : Nat × Nat :=
  force (rnd P c) (fun t => if t = 0 then (c, s) else ((c >>> t) + 1, s + t))
def dnP (P c s : Nat) : Nat × Nat := force (rnd P c) (fun t => (c >>> t, s + t))
def sqUp (P : Nat) (h : Nat × Nat) : Nat × Nat :=
  forceP h (fun c s => force (c * c) (fun c2 => upP P c2 (2 * s)))
def sqDn (P : Nat) (h : Nat × Nat) : Nat × Nat :=
  forceP h (fun c s => force (c * c) (fun c2 => dnP P c2 (2 * s)))
def mxUp (P x : Nat) (h : Nat × Nat) : Nat × Nat :=
  forceP h (fun c s => force (c * x) (fun c2 => upP P c2 s))
def mxDn (P x : Nat) (h : Nat × Nat) : Nat × Nat :=
  forceP h (fun c s => force (c * x) (fun c2 => dnP P c2 s))
def powUp (P x : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (1, 0)
  | f+1, e => if e = 0 then (1, 0) else
      if e % 2 = 1 then mxUp P x (sqUp P (powUp P x f (e / 2))) else sqUp P (powUp P x f (e / 2))
def powDn (P x : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (1, 0)
  | f+1, e => if e = 0 then (1, 0) else
      if e % 2 = 1 then mxDn P x (sqDn P (powDn P x f (e / 2))) else sqDn P (powDn P x f (e / 2))
def ltV (a b : Nat × Nat) : Bool :=
  forceP a (fun c1 s1 => forceP b (fun c2 s2 =>
    if s1 ≤ s2 then decide (c1 < c2 * 2 ^ (s2 - s1)) else decide (c1 * 2 ^ (s1 - s2) < c2)))

theorem upP_le (P c s : Nat) : c * 2 ^ s ≤ val (upP P c s) := by
  simp only [upP, force_eq]
  generalize rnd P c = t
  by_cases h0 : t = 0
  · rw [if_pos h0]; exact le_refl _
  · rw [if_neg h0]
    have hpos : 0 < 2 ^ t := by positivity
    have h1 := Nat.div_add_mod c (2 ^ t)
    have h2 := Nat.mod_lt c hpos
    have h3 : c ≤ (c / 2 ^ t + 1) * 2 ^ t := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
    show c * 2 ^ s ≤ ((c >>> t) + 1) * 2 ^ (s + t)
    rw [Nat.shiftRight_eq_div_pow]
    calc c * 2 ^ s ≤ (c / 2 ^ t + 1) * 2 ^ t * 2 ^ s := Nat.mul_le_mul_right _ h3
      _ = (c / 2 ^ t + 1) * 2 ^ (s + t) := by rw [pow_add]; ring

theorem dnP_le (P c s : Nat) : val (dnP P c s) ≤ c * 2 ^ s := by
  simp only [dnP, force_eq, val]
  generalize rnd P c = t
  have h3 : c / 2 ^ t * 2 ^ t ≤ c := Nat.div_mul_le_self c (2 ^ t)
  rw [Nat.shiftRight_eq_div_pow]
  calc c / 2 ^ t * 2 ^ (s + t) = c / 2 ^ t * 2 ^ t * 2 ^ s := by rw [pow_add]; ring
    _ ≤ c * 2 ^ s := Nat.mul_le_mul_right _ h3

theorem sqUp_le (P X : Nat) (h : Nat × Nat) (hX : X ≤ val h) : X ^ 2 ≤ val (sqUp P h) := by
  simp only [sqUp, forceP_eq, force_eq]
  calc X ^ 2 ≤ val h ^ 2 := Nat.pow_le_pow_left hX 2
    _ = h.1 * h.1 * 2 ^ (2 * h.2) := by simp only [val]; rw [two_mul, pow_add]; ring
    _ ≤ _ := upP_le P _ _

theorem sqDn_le (P X : Nat) (h : Nat × Nat) (hX : val h ≤ X) : val (sqDn P h) ≤ X ^ 2 := by
  simp only [sqDn, forceP_eq, force_eq]
  calc val (dnP P (h.1 * h.1) (2 * h.2)) ≤ h.1 * h.1 * 2 ^ (2 * h.2) := dnP_le P _ _
    _ = val h ^ 2 := by simp only [val]; rw [two_mul, pow_add]; ring
    _ ≤ X ^ 2 := Nat.pow_le_pow_left hX 2

theorem mxUp_le (P x X : Nat) (h : Nat × Nat) (hX : X ≤ val h) : X * x ≤ val (mxUp P x h) := by
  simp only [mxUp, forceP_eq, force_eq]
  calc X * x ≤ val h * x := Nat.mul_le_mul_right _ hX
    _ = h.1 * x * 2 ^ h.2 := by simp only [val]; ring
    _ ≤ _ := upP_le P _ _

theorem mxDn_le (P x X : Nat) (h : Nat × Nat) (hX : val h ≤ X) : val (mxDn P x h) ≤ X * x := by
  simp only [mxDn, forceP_eq, force_eq]
  calc val (dnP P (h.1 * x) h.2) ≤ h.1 * x * 2 ^ h.2 := dnP_le P _ _
    _ = val h * x := by simp only [val]; ring
    _ ≤ X * x := Nat.mul_le_mul_right _ hX

theorem pow_split (x e : Nat) : x ^ e = (x ^ (e / 2)) ^ 2 * x ^ (e % 2) := by
  rw [← pow_mul, ← pow_add, Nat.mul_comm, Nat.div_add_mod]

theorem powUp_le (P x : Nat) : ∀ f e, e < 2 ^ f → x ^ e ≤ val (powUp P x f e)
  | 0, e, h => by
    have : e = 0 := by simpa using h
    subst this; simp [powUp, val]
  | f+1, e, h => by
    have ih := powUp_le P x f (e / 2) (by rw [pow_succ] at h; omega)
    unfold powUp
    split_ifs with h0 h1
    · subst h0; simp [val]
    · rw [pow_split x e, h1, pow_one]
      exact mxUp_le P x _ _ (sqUp_le P _ _ ih)
    · have h2 : e % 2 = 0 := by omega
      rw [pow_split x e, h2, pow_zero, Nat.mul_one]
      exact sqUp_le P _ _ ih

theorem powDn_le (P x : Nat) : ∀ f e, e < 2 ^ f → val (powDn P x f e) ≤ x ^ e
  | 0, e, h => by
    have : e = 0 := by simpa using h
    subst this; simp [powDn, val]
  | f+1, e, h => by
    have ih := powDn_le P x f (e / 2) (by rw [pow_succ] at h; omega)
    unfold powDn
    split_ifs with h0 h1
    · subst h0; simp [val]
    · rw [pow_split x e, h1, pow_one]
      exact mxDn_le P x _ _ (sqDn_le P _ _ ih)
    · have h2 : e % 2 = 0 := by omega
      rw [pow_split x e, h2, pow_zero, Nat.mul_one]
      exact sqDn_le P _ _ ih

theorem ltV_lt (a b : Nat × Nat) (h : ltV a b = true) : val a < val b := by
  simp only [ltV, forceP_eq] at h
  simp only [val]
  split_ifs at h with hs
  · have h' : a.1 < b.1 * 2 ^ (b.2 - a.2) := by simpa using h
    have e : b.2 = (b.2 - a.2) + a.2 := by omega
    calc a.1 * 2 ^ a.2 < b.1 * 2 ^ (b.2 - a.2) * 2 ^ a.2 :=
          Nat.mul_lt_mul_of_pos_right h' (by positivity)
      _ = b.1 * 2 ^ b.2 := by rw [Nat.mul_assoc, ← pow_add, ← e]
  · have h' : a.1 * 2 ^ (a.2 - b.2) < b.1 := by simpa using h
    have e : a.2 = (a.2 - b.2) + b.2 := by omega
    calc a.1 * 2 ^ a.2 = a.1 * 2 ^ (a.2 - b.2) * 2 ^ b.2 := by rw [Nat.mul_assoc, ← pow_add, ← e]
      _ < b.1 * 2 ^ b.2 := Nat.mul_lt_mul_of_pos_right h' (by positivity)

theorem pow_lt (P x e y g : Nat) (he : e < 2 ^ 64) (hg : g < 2 ^ 64)
    (h : ltV (powUp P x 64 e) (powDn P y 64 g) = true) : x ^ e < y ^ g :=
  lt_of_le_of_lt (powUp_le P x 64 e he) (lt_of_lt_of_le (ltV_lt _ _ h) (powDn_le P y 64 g hg))
theorem lo0 : (10073436 : ℕ) ^ 180820951 < (511659313873171407997468511187950320265942516987077900911269190947935620835656917239813439220253933491778807162509173995002694 : ℕ) ^ 10073436 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi0 : (511659313873171407997468511187950320265942516987077900911269190947935620835656917239813439220253933491778807162509173995002694 : ℕ) ^ 10073437 < (10073437 : ℕ) ^ 180820987 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo1 : (10073437 : ℕ) ^ 180820987 < (511675009608472566023235023055035730352652264531736381794327815523065068621874878143472906556935198042899568735395270247705596 : ℕ) ^ 10073437 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi1 : (511675009608472566023235023055035730352652264531736381794327815523065068621874878143472906556935198042899568735395270247705596 : ℕ) ^ 10073438 < (10073438 : ℕ) ^ 180821023 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo2 : (10073438 : ℕ) ^ 180821023 < (511675962109874047629408910261821855859231658230785242208146524954057313972751492101067628310760396240606465647548852883636131 : ℕ) ^ 10073438 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi2 : (511675962109874047629408910261821855859231658230785242208146524954057313972751492101067628310760396240606465647548852883636131 : ℕ) ^ 10073439 < (10073439 : ℕ) ^ 180821041 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo3 : (10073439 : ℕ) ^ 180821041 < (511676914612950547353156907681103449187435324793672721210643193696209926041853816771921179912577633281231745593135588408599254 : ℕ) ^ 10073439 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi3 : (511676914612950547353156907681103449187435324793672721210643193696209926041853816771921179912577633281231745593135588408599254 : ℕ) ^ 10073440 < (10073440 : ℕ) ^ 180821059 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo4 : (10073440 : ℕ) ^ 180821059 < (511690972665333149425112865908581963273248564613295391193750513301463261528899371153840083118504005105749924593803302575695857 : ℕ) ^ 10073440 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi4 : (511690972665333149425112865908581963273248564613295391193750513301463261528899371153840083118504005105749924593803302575695857 : ℕ) ^ 10073441 < (10073441 : ℕ) ^ 180821093 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo5 : (10073441 : ℕ) ^ 180821093 < (511696839870528331131559392008008390733322574176860185916341770761929872675968470237509296303761385869603222888725155364771234 : ℕ) ^ 10073441 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi5 : (511696839870528331131559392008008390733322574176860185916341770761929872675968470237509296303761385869603222888725155364771234 : ℕ) ^ 10073442 < (10073442 : ℕ) ^ 180821117 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo6 : (10073442 : ℕ) ^ 180821117 < (511704345396304593745301228524583896697352830141718858159396986367624665545198226921017575134267548626920419831643965651221423 : ℕ) ^ 10073442 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi6 : (511704345396304593745301228524583896697352830141718858159396986367624665545198226921017575134267548626920419831643965651221423 : ℕ) ^ 10073443 < (10073443 : ℕ) ^ 180821143 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo7 : (10073443 : ℕ) ^ 180821143 < (511705297949536991241336839745437802781604876479353465494191966944636144822208582343186727611854921441106839712516987274595877 : ℕ) ^ 10073443 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi7 : (511705297949536991241336839745437802781604876479353465494191966944636144822208582343186727611854921441106839712516987274595877 : ℕ) ^ 10073444 < (10073444 : ℕ) ^ 180821161 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo8 : (10073444 : ℕ) ^ 180821161 < (511714441883687592075651320584353399788672536993163780276745253033449206155932989450854618515243643807784529522391913159734988 : ℕ) ^ 10073444 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi8 : (511714441883687592075651320584353399788672536993163780276745253033449206155932989450854618515243643807784529522391913159734988 : ℕ) ^ 10073445 < (10073445 : ℕ) ^ 180821189 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo9 : (10073445 : ℕ) ^ 180821189 < (511739969422716435245772478298048364101387001247540787675804141496160888437676955481035603130248387439038176939377564603206957 : ℕ) ^ 10073445 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi9 : (511739969422716435245772478298048364101387001247540787675804141496160888437676955481035603130248387439038176939377564603206957 : ℕ) ^ 10073446 < (10073446 : ℕ) ^ 180821237 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo10 : (10073446 : ℕ) ^ 180821237 < (511745837182825428368100627162069622021840928080826373943010993738398239783496599830150942554372050166876384716129410292583589 : ℕ) ^ 10073446 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi10 : (511745837182825428368100627162069622021840928080826373943010993738398239783496599830150942554372050166876384716129410292583589 : ℕ) ^ 10073447 < (10073447 : ℕ) ^ 180821261 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo11 : (10073447 : ℕ) ^ 180821261 < (511753343419629209158409479906887523077556871785691790937332387655789201932083108458031219128042421506051777921094053709666522 : ℕ) ^ 10073447 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi11 : (511753343419629209158409479906887523077556871785691790937332387655789201932083108458031219128042421506051777921094053709666522 : ℕ) ^ 10073448 < (10073448 : ℕ) ^ 180821287 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo12 : (10073448 : ℕ) ^ 180821287 < (511764126649564382069181098542687454341198463591461826630467152928597083743811000498604260129694031323259465743899377790102945 : ℕ) ^ 10073448 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi12 : (511764126649564382069181098542687454341198463591461826630467152928597083743811000498604260129694031323259465743899377790102945 : ℕ) ^ 10073449 < (10073449 : ℕ) ^ 180821317 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo13 : (10073449 : ℕ) ^ 180821317 < (511768356219584683963701108283509354977294140584639094550048709437634530530574357846996102191683804707492220685860363943565604 : ℕ) ^ 10073449 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi13 : (511768356219584683963701108283509354977294140584639094550048709437634530530574357846996102191683804707492220685860363943565604 : ℕ) ^ 10073450 < (10073450 : ℕ) ^ 180821339 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo14 : (10073450 : ℕ) ^ 180821339 < (511793886431689445697541435995630659485552826312358940393603694903588852238551472335333367090182138085876727143839146748749815 : ℕ) ^ 10073450 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi14 : (511793886431689445697541435995630659485552826312358940393603694903588852238551472335333367090182138085876727143839146748749815 : ℕ) ^ 10073451 < (10073451 : ℕ) ^ 180821387 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo15 : (10073451 : ℕ) ^ 180821387 < (511814502064389689483856522884321243578010162333153764121091159018235457290737111548218088205846815922097020802930280320048627 : ℕ) ^ 10073451 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi15 : (511814502064389689483856522884321243578010162333153764121091159018235457290737111548218088205846815922097020802930280320048627 : ℕ) ^ 10073452 < (10073452 : ℕ) ^ 180821429 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem lo16 : (10073452 : ℕ) ^ 180821429 < (511815454812339090198055558118827664999363698333967665977273658181668795177327763467476685289313242933496952556308948438438264 : ℕ) ^ 10073452 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
theorem hi16 : (511815454812339090198055558118827664999363698333967665977273658181668795177327763467476685289313242933496952556308948438438264 : ℕ) ^ 10073453 < (10073453 : ℕ) ^ 180821447 :=
  pow_lt 640 _ _ _ _ (by norm_num) (by norm_num) (by decide +kernel)
end PW
open OMA.S_oeis_a318199
theorem nth_of_count {p k : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc]; exact Nat.nth_count hp
theorem inc {n m p q : ℕ} (hn : 1 ≤ n) (hp : Nat.nth Nat.Prime (n - 1) = p)
    (hq : Nat.nth Nat.Prime n = q) (h1 : n ^ p < m ^ n) (h2 : m ^ (n + 1) ≤ (n + 1) ^ q) :
    a n < a (n + 1) := by
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [zero_pow (by omega)] at h1; omega
    · exact h
  have hlo : (a n) ^ n ≤ n ^ p := by
    have := Nat.findGreatest_spec (P := fun m => m ^ n ≤ n ^ Nat.nth Nat.Prime (n - 1))
      (m := 0) (n := n ^ Nat.nth Nat.Prime (n - 1)) (Nat.zero_le _)
      (by simp [zero_pow (show n ≠ 0 by omega)])
    simpa [a, hp] using this
  have hlt : a n < m := by
    by_contra h
    have h' : m ≤ a n := Nat.le_of_not_lt h
    exact absurd (lt_of_lt_of_le h1 ((Nat.pow_le_pow_left h' n).trans hlo)) (lt_irrefl _)
  have hge : m ≤ a (n + 1) := by
    unfold a
    simp only [Nat.add_sub_cancel, hq]
    apply Nat.le_findGreatest
    · calc m = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ (n + 1) := Nat.pow_le_pow_right hm (by omega)
        _ ≤ _ := h2
    · exact h2
  omega

theorem incL {n n1 k m p q : ℕ} (hk : k + 1 = n) (hn1 : n1 = n + 1) (hp : Nat.nth Nat.Prime k = p)
    (hq : Nat.nth Nat.Prime n = q) (h1 : n ^ p < m ^ n) (h2 : m ^ n1 ≤ n1 ^ q) : a n < a n1 := by
  subst hk
  subst hn1
  exact inc (by omega) (by simpa using hp) hq h1 h2
def pl0 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]
def pl1 : List Nat := [419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941]
def pl2 : List Nat := [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511]
def pl3 : List Nat := [1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129]
def pl4 : List Nat := [2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741]
def pl5 : List Nat := [2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413]
def pl6 : List Nat := [3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057]
def pl7 : List Nat := [4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751]
def pl8 : List Nat := [4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443]
def pl9 : List Nat := [5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133]
def pl10 : List Nat := [6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833]
def pl11 : List Nat := [6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561]
def pl12 : List Nat := [7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291]
def pl13 : List Nat := [8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011]
def pl14 : List Nat := [9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733]
def pl15 : List Nat := [9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459]
def pl16 : List Nat := [10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251]
def pl17 : List Nat := [11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011]
def pl18 : List Nat := [12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739]
def pl19 : List Nat := [12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441]
def pl : List Nat := pl0 ++ pl1 ++ pl2 ++ pl3 ++ pl4 ++ pl5 ++ pl6 ++ pl7 ++ pl8 ++ pl9 ++ pl10 ++ pl11 ++ pl12 ++ pl13 ++ pl14 ++ pl15 ++ pl16 ++ pl17 ++ pl18 ++ pl19
theorem pl_eq : pl = SV.ps 13447 116 := by decide +kernel
theorem c_base : Nat.count Nat.Prime 11 = 4 := by decide
theorem s_a : SV.segc 11 106 7 (SV.ps 10 7) = 26 := by decide +kernel
theorem c_a : Nat.count Nat.Prime 117 = 30 := by
  have h := SV.seg_count 11 106 7 10 7 (SV.ps 10 7) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_base, s_a] at h
  exact h
theorem s_b : SV.segc 117 13331 14 (SV.ps 116 10) = 1563 := by decide +kernel
theorem c_b : Nat.count Nat.Prime 13448 = 1593 := by
  have h := SV.seg_count 117 13331 14 116 10 (SV.ps 116 10) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_a, s_b] at h
  exact h
set_option maxHeartbeats 0 in
theorem c_p0 : Nat.count Nat.Prime 180820951 = 10073435 := by
  have s0 : SV.segc 13448 1048576 20 pl = 81383 := by decide +kernel
  have c0 : Nat.count Nat.Prime 1062024 = 82976 := by
    have h := SV.seg_count 13448 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c_b, s0] at h
    exact h
  have s1 : SV.segc 1062024 1048576 20 pl = 73571 := by decide +kernel
  have c1 : Nat.count Nat.Prime 2110600 = 156547 := by
    have h := SV.seg_count 1062024 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c0, s1] at h
    exact h
  have s2 : SV.segc 2110600 1048576 20 pl = 70909 := by decide +kernel
  have c2 : Nat.count Nat.Prime 3159176 = 227456 := by
    have h := SV.seg_count 2110600 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c1, s2] at h
    exact h
  have s3 : SV.segc 3159176 1048576 20 pl = 69382 := by decide +kernel
  have c3 : Nat.count Nat.Prime 4207752 = 296838 := by
    have h := SV.seg_count 3159176 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c2, s3] at h
    exact h
  have s4 : SV.segc 4207752 1048576 20 pl = 68251 := by decide +kernel
  have c4 : Nat.count Nat.Prime 5256328 = 365089 := by
    have h := SV.seg_count 4207752 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c3, s4] at h
    exact h
  have s5 : SV.segc 5256328 1048576 20 pl = 67311 := by decide +kernel
  have c5 : Nat.count Nat.Prime 6304904 = 432400 := by
    have h := SV.seg_count 5256328 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c4, s5] at h
    exact h
  have s6 : SV.segc 6304904 1048576 20 pl = 66624 := by decide +kernel
  have c6 : Nat.count Nat.Prime 7353480 = 499024 := by
    have h := SV.seg_count 6304904 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c5, s6] at h
    exact h
  have s7 : SV.segc 7353480 1048576 20 pl = 65997 := by decide +kernel
  have c7 : Nat.count Nat.Prime 8402056 = 565021 := by
    have h := SV.seg_count 7353480 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c6, s7] at h
    exact h
  have s8 : SV.segc 8402056 1048576 20 pl = 65513 := by decide +kernel
  have c8 : Nat.count Nat.Prime 9450632 = 630534 := by
    have h := SV.seg_count 8402056 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c7, s8] at h
    exact h
  have s9 : SV.segc 9450632 1048576 20 pl = 65024 := by decide +kernel
  have c9 : Nat.count Nat.Prime 10499208 = 695558 := by
    have h := SV.seg_count 9450632 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c8, s9] at h
    exact h
  have s10 : SV.segc 10499208 1048576 20 pl = 64700 := by decide +kernel
  have c10 : Nat.count Nat.Prime 11547784 = 760258 := by
    have h := SV.seg_count 10499208 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c9, s10] at h
    exact h
  have s11 : SV.segc 11547784 1048576 20 pl = 64319 := by decide +kernel
  have c11 : Nat.count Nat.Prime 12596360 = 824577 := by
    have h := SV.seg_count 11547784 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c10, s11] at h
    exact h
  have s12 : SV.segc 12596360 1048576 20 pl = 63897 := by decide +kernel
  have c12 : Nat.count Nat.Prime 13644936 = 888474 := by
    have h := SV.seg_count 12596360 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c11, s12] at h
    exact h
  have s13 : SV.segc 13644936 1048576 20 pl = 63708 := by decide +kernel
  have c13 : Nat.count Nat.Prime 14693512 = 952182 := by
    have h := SV.seg_count 13644936 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c12, s13] at h
    exact h
  have s14 : SV.segc 14693512 1048576 20 pl = 63373 := by decide +kernel
  have c14 : Nat.count Nat.Prime 15742088 = 1015555 := by
    have h := SV.seg_count 14693512 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c13, s14] at h
    exact h
  have s15 : SV.segc 15742088 1048576 20 pl = 63123 := by decide +kernel
  have c15 : Nat.count Nat.Prime 16790664 = 1078678 := by
    have h := SV.seg_count 15742088 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c14, s15] at h
    exact h
  have s16 : SV.segc 16790664 1048576 20 pl = 62996 := by decide +kernel
  have c16 : Nat.count Nat.Prime 17839240 = 1141674 := by
    have h := SV.seg_count 16790664 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c15, s16] at h
    exact h
  have s17 : SV.segc 17839240 1048576 20 pl = 62665 := by decide +kernel
  have c17 : Nat.count Nat.Prime 18887816 = 1204339 := by
    have h := SV.seg_count 17839240 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c16, s17] at h
    exact h
  have s18 : SV.segc 18887816 1048576 20 pl = 62472 := by decide +kernel
  have c18 : Nat.count Nat.Prime 19936392 = 1266811 := by
    have h := SV.seg_count 18887816 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c17, s18] at h
    exact h
  have s19 : SV.segc 19936392 1048576 20 pl = 62250 := by decide +kernel
  have c19 : Nat.count Nat.Prime 20984968 = 1329061 := by
    have h := SV.seg_count 19936392 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c18, s19] at h
    exact h
  have s20 : SV.segc 20984968 1048576 20 pl = 62211 := by decide +kernel
  have c20 : Nat.count Nat.Prime 22033544 = 1391272 := by
    have h := SV.seg_count 20984968 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c19, s20] at h
    exact h
  have s21 : SV.segc 22033544 1048576 20 pl = 61844 := by decide +kernel
  have c21 : Nat.count Nat.Prime 23082120 = 1453116 := by
    have h := SV.seg_count 22033544 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c20, s21] at h
    exact h
  have s22 : SV.segc 23082120 1048576 20 pl = 61658 := by decide +kernel
  have c22 : Nat.count Nat.Prime 24130696 = 1514774 := by
    have h := SV.seg_count 23082120 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c21, s22] at h
    exact h
  have s23 : SV.segc 24130696 1048576 20 pl = 61671 := by decide +kernel
  have c23 : Nat.count Nat.Prime 25179272 = 1576445 := by
    have h := SV.seg_count 24130696 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c22, s23] at h
    exact h
  have s24 : SV.segc 25179272 1048576 20 pl = 61413 := by decide +kernel
  have c24 : Nat.count Nat.Prime 26227848 = 1637858 := by
    have h := SV.seg_count 25179272 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c23, s24] at h
    exact h
  have s25 : SV.segc 26227848 1048576 20 pl = 61320 := by decide +kernel
  have c25 : Nat.count Nat.Prime 27276424 = 1699178 := by
    have h := SV.seg_count 26227848 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c24, s25] at h
    exact h
  have s26 : SV.segc 27276424 1048576 20 pl = 61272 := by decide +kernel
  have c26 : Nat.count Nat.Prime 28325000 = 1760450 := by
    have h := SV.seg_count 27276424 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c25, s26] at h
    exact h
  have s27 : SV.segc 28325000 1048576 20 pl = 60976 := by decide +kernel
  have c27 : Nat.count Nat.Prime 29373576 = 1821426 := by
    have h := SV.seg_count 28325000 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c26, s27] at h
    exact h
  have s28 : SV.segc 29373576 1048576 20 pl = 61054 := by decide +kernel
  have c28 : Nat.count Nat.Prime 30422152 = 1882480 := by
    have h := SV.seg_count 29373576 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c27, s28] at h
    exact h
  have s29 : SV.segc 30422152 1048576 20 pl = 60678 := by decide +kernel
  have c29 : Nat.count Nat.Prime 31470728 = 1943158 := by
    have h := SV.seg_count 30422152 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c28, s29] at h
    exact h
  have s30 : SV.segc 31470728 1048576 20 pl = 60703 := by decide +kernel
  have c30 : Nat.count Nat.Prime 32519304 = 2003861 := by
    have h := SV.seg_count 31470728 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c29, s30] at h
    exact h
  have s31 : SV.segc 32519304 1048576 20 pl = 60622 := by decide +kernel
  have c31 : Nat.count Nat.Prime 33567880 = 2064483 := by
    have h := SV.seg_count 32519304 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c30, s31] at h
    exact h
  have s32 : SV.segc 33567880 1048576 20 pl = 60252 := by decide +kernel
  have c32 : Nat.count Nat.Prime 34616456 = 2124735 := by
    have h := SV.seg_count 33567880 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c31, s32] at h
    exact h
  have s33 : SV.segc 34616456 1048576 20 pl = 60296 := by decide +kernel
  have c33 : Nat.count Nat.Prime 35665032 = 2185031 := by
    have h := SV.seg_count 34616456 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c32, s33] at h
    exact h
  have s34 : SV.segc 35665032 1048576 20 pl = 60214 := by decide +kernel
  have c34 : Nat.count Nat.Prime 36713608 = 2245245 := by
    have h := SV.seg_count 35665032 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c33, s34] at h
    exact h
  have s35 : SV.segc 36713608 1048576 20 pl = 60142 := by decide +kernel
  have c35 : Nat.count Nat.Prime 37762184 = 2305387 := by
    have h := SV.seg_count 36713608 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c34, s35] at h
    exact h
  have s36 : SV.segc 37762184 1048576 20 pl = 60177 := by decide +kernel
  have c36 : Nat.count Nat.Prime 38810760 = 2365564 := by
    have h := SV.seg_count 37762184 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c35, s36] at h
    exact h
  have s37 : SV.segc 38810760 1048576 20 pl = 60123 := by decide +kernel
  have c37 : Nat.count Nat.Prime 39859336 = 2425687 := by
    have h := SV.seg_count 38810760 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c36, s37] at h
    exact h
  have s38 : SV.segc 39859336 1048576 20 pl = 59829 := by decide +kernel
  have c38 : Nat.count Nat.Prime 40907912 = 2485516 := by
    have h := SV.seg_count 39859336 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c37, s38] at h
    exact h
  have s39 : SV.segc 40907912 1048576 20 pl = 59664 := by decide +kernel
  have c39 : Nat.count Nat.Prime 41956488 = 2545180 := by
    have h := SV.seg_count 40907912 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c38, s39] at h
    exact h
  have s40 : SV.segc 41956488 1048576 20 pl = 59640 := by decide +kernel
  have c40 : Nat.count Nat.Prime 43005064 = 2604820 := by
    have h := SV.seg_count 41956488 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c39, s40] at h
    exact h
  have s41 : SV.segc 43005064 1048576 20 pl = 59618 := by decide +kernel
  have c41 : Nat.count Nat.Prime 44053640 = 2664438 := by
    have h := SV.seg_count 43005064 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c40, s41] at h
    exact h
  have s42 : SV.segc 44053640 1048576 20 pl = 59566 := by decide +kernel
  have c42 : Nat.count Nat.Prime 45102216 = 2724004 := by
    have h := SV.seg_count 44053640 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c41, s42] at h
    exact h
  have s43 : SV.segc 45102216 1048576 20 pl = 59577 := by decide +kernel
  have c43 : Nat.count Nat.Prime 46150792 = 2783581 := by
    have h := SV.seg_count 45102216 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c42, s43] at h
    exact h
  have s44 : SV.segc 46150792 1048576 20 pl = 59380 := by decide +kernel
  have c44 : Nat.count Nat.Prime 47199368 = 2842961 := by
    have h := SV.seg_count 46150792 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c43, s44] at h
    exact h
  have s45 : SV.segc 47199368 1048576 20 pl = 59115 := by decide +kernel
  have c45 : Nat.count Nat.Prime 48247944 = 2902076 := by
    have h := SV.seg_count 47199368 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c44, s45] at h
    exact h
  have s46 : SV.segc 48247944 1048576 20 pl = 59228 := by decide +kernel
  have c46 : Nat.count Nat.Prime 49296520 = 2961304 := by
    have h := SV.seg_count 48247944 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c45, s46] at h
    exact h
  have s47 : SV.segc 49296520 1048576 20 pl = 59276 := by decide +kernel
  have c47 : Nat.count Nat.Prime 50345096 = 3020580 := by
    have h := SV.seg_count 49296520 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c46, s47] at h
    exact h
  have s48 : SV.segc 50345096 1048576 20 pl = 59100 := by decide +kernel
  have c48 : Nat.count Nat.Prime 51393672 = 3079680 := by
    have h := SV.seg_count 50345096 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c47, s48] at h
    exact h
  have s49 : SV.segc 51393672 1048576 20 pl = 59005 := by decide +kernel
  have c49 : Nat.count Nat.Prime 52442248 = 3138685 := by
    have h := SV.seg_count 51393672 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c48, s49] at h
    exact h
  have s50 : SV.segc 52442248 1048576 20 pl = 58935 := by decide +kernel
  have c50 : Nat.count Nat.Prime 53490824 = 3197620 := by
    have h := SV.seg_count 52442248 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c49, s50] at h
    exact h
  have s51 : SV.segc 53490824 1048576 20 pl = 58772 := by decide +kernel
  have c51 : Nat.count Nat.Prime 54539400 = 3256392 := by
    have h := SV.seg_count 53490824 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c50, s51] at h
    exact h
  have s52 : SV.segc 54539400 1048576 20 pl = 58758 := by decide +kernel
  have c52 : Nat.count Nat.Prime 55587976 = 3315150 := by
    have h := SV.seg_count 54539400 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c51, s52] at h
    exact h
  have s53 : SV.segc 55587976 1048576 20 pl = 58837 := by decide +kernel
  have c53 : Nat.count Nat.Prime 56636552 = 3373987 := by
    have h := SV.seg_count 55587976 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c52, s53] at h
    exact h
  have s54 : SV.segc 56636552 1048576 20 pl = 58826 := by decide +kernel
  have c54 : Nat.count Nat.Prime 57685128 = 3432813 := by
    have h := SV.seg_count 56636552 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c53, s54] at h
    exact h
  have s55 : SV.segc 57685128 1048576 20 pl = 58609 := by decide +kernel
  have c55 : Nat.count Nat.Prime 58733704 = 3491422 := by
    have h := SV.seg_count 57685128 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c54, s55] at h
    exact h
  have s56 : SV.segc 58733704 1048576 20 pl = 58530 := by decide +kernel
  have c56 : Nat.count Nat.Prime 59782280 = 3549952 := by
    have h := SV.seg_count 58733704 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c55, s56] at h
    exact h
  have s57 : SV.segc 59782280 1048576 20 pl = 58611 := by decide +kernel
  have c57 : Nat.count Nat.Prime 60830856 = 3608563 := by
    have h := SV.seg_count 59782280 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c56, s57] at h
    exact h
  have s58 : SV.segc 60830856 1048576 20 pl = 58336 := by decide +kernel
  have c58 : Nat.count Nat.Prime 61879432 = 3666899 := by
    have h := SV.seg_count 60830856 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c57, s58] at h
    exact h
  have s59 : SV.segc 61879432 1048576 20 pl = 58428 := by decide +kernel
  have c59 : Nat.count Nat.Prime 62928008 = 3725327 := by
    have h := SV.seg_count 61879432 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c58, s59] at h
    exact h
  have s60 : SV.segc 62928008 1048576 20 pl = 58471 := by decide +kernel
  have c60 : Nat.count Nat.Prime 63976584 = 3783798 := by
    have h := SV.seg_count 62928008 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c59, s60] at h
    exact h
  have s61 : SV.segc 63976584 1048576 20 pl = 58164 := by decide +kernel
  have c61 : Nat.count Nat.Prime 65025160 = 3841962 := by
    have h := SV.seg_count 63976584 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c60, s61] at h
    exact h
  have s62 : SV.segc 65025160 1048576 20 pl = 58290 := by decide +kernel
  have c62 : Nat.count Nat.Prime 66073736 = 3900252 := by
    have h := SV.seg_count 65025160 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c61, s62] at h
    exact h
  have s63 : SV.segc 66073736 1048576 20 pl = 58270 := by decide +kernel
  have c63 : Nat.count Nat.Prime 67122312 = 3958522 := by
    have h := SV.seg_count 66073736 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c62, s63] at h
    exact h
  have s64 : SV.segc 67122312 1048576 20 pl = 58267 := by decide +kernel
  have c64 : Nat.count Nat.Prime 68170888 = 4016789 := by
    have h := SV.seg_count 67122312 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c63, s64] at h
    exact h
  have s65 : SV.segc 68170888 1048576 20 pl = 57997 := by decide +kernel
  have c65 : Nat.count Nat.Prime 69219464 = 4074786 := by
    have h := SV.seg_count 68170888 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c64, s65] at h
    exact h
  have s66 : SV.segc 69219464 1048576 20 pl = 58122 := by decide +kernel
  have c66 : Nat.count Nat.Prime 70268040 = 4132908 := by
    have h := SV.seg_count 69219464 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c65, s66] at h
    exact h
  have s67 : SV.segc 70268040 1048576 20 pl = 57987 := by decide +kernel
  have c67 : Nat.count Nat.Prime 71316616 = 4190895 := by
    have h := SV.seg_count 70268040 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c66, s67] at h
    exact h
  have s68 : SV.segc 71316616 1048576 20 pl = 58121 := by decide +kernel
  have c68 : Nat.count Nat.Prime 72365192 = 4249016 := by
    have h := SV.seg_count 71316616 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c67, s68] at h
    exact h
  have s69 : SV.segc 72365192 1048576 20 pl = 57835 := by decide +kernel
  have c69 : Nat.count Nat.Prime 73413768 = 4306851 := by
    have h := SV.seg_count 72365192 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c68, s69] at h
    exact h
  have s70 : SV.segc 73413768 1048576 20 pl = 57830 := by decide +kernel
  have c70 : Nat.count Nat.Prime 74462344 = 4364681 := by
    have h := SV.seg_count 73413768 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c69, s70] at h
    exact h
  have s71 : SV.segc 74462344 1048576 20 pl = 57901 := by decide +kernel
  have c71 : Nat.count Nat.Prime 75510920 = 4422582 := by
    have h := SV.seg_count 74462344 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c70, s71] at h
    exact h
  have s72 : SV.segc 75510920 1048576 20 pl = 57744 := by decide +kernel
  have c72 : Nat.count Nat.Prime 76559496 = 4480326 := by
    have h := SV.seg_count 75510920 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c71, s72] at h
    exact h
  have s73 : SV.segc 76559496 1048576 20 pl = 57673 := by decide +kernel
  have c73 : Nat.count Nat.Prime 77608072 = 4537999 := by
    have h := SV.seg_count 76559496 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c72, s73] at h
    exact h
  have s74 : SV.segc 77608072 1048576 20 pl = 57590 := by decide +kernel
  have c74 : Nat.count Nat.Prime 78656648 = 4595589 := by
    have h := SV.seg_count 77608072 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c73, s74] at h
    exact h
  have s75 : SV.segc 78656648 1048576 20 pl = 57636 := by decide +kernel
  have c75 : Nat.count Nat.Prime 79705224 = 4653225 := by
    have h := SV.seg_count 78656648 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c74, s75] at h
    exact h
  have s76 : SV.segc 79705224 1048576 20 pl = 57594 := by decide +kernel
  have c76 : Nat.count Nat.Prime 80753800 = 4710819 := by
    have h := SV.seg_count 79705224 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c75, s76] at h
    exact h
  have s77 : SV.segc 80753800 1048576 20 pl = 57699 := by decide +kernel
  have c77 : Nat.count Nat.Prime 81802376 = 4768518 := by
    have h := SV.seg_count 80753800 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c76, s77] at h
    exact h
  have s78 : SV.segc 81802376 1048576 20 pl = 57612 := by decide +kernel
  have c78 : Nat.count Nat.Prime 82850952 = 4826130 := by
    have h := SV.seg_count 81802376 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c77, s78] at h
    exact h
  have s79 : SV.segc 82850952 1048576 20 pl = 57406 := by decide +kernel
  have c79 : Nat.count Nat.Prime 83899528 = 4883536 := by
    have h := SV.seg_count 82850952 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c78, s79] at h
    exact h
  have s80 : SV.segc 83899528 1048576 20 pl = 57338 := by decide +kernel
  have c80 : Nat.count Nat.Prime 84948104 = 4940874 := by
    have h := SV.seg_count 83899528 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c79, s80] at h
    exact h
  have s81 : SV.segc 84948104 1048576 20 pl = 57424 := by decide +kernel
  have c81 : Nat.count Nat.Prime 85996680 = 4998298 := by
    have h := SV.seg_count 84948104 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c80, s81] at h
    exact h
  have s82 : SV.segc 85996680 1048576 20 pl = 57384 := by decide +kernel
  have c82 : Nat.count Nat.Prime 87045256 = 5055682 := by
    have h := SV.seg_count 85996680 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c81, s82] at h
    exact h
  have s83 : SV.segc 87045256 1048576 20 pl = 57352 := by decide +kernel
  have c83 : Nat.count Nat.Prime 88093832 = 5113034 := by
    have h := SV.seg_count 87045256 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c82, s83] at h
    exact h
  have s84 : SV.segc 88093832 1048576 20 pl = 57269 := by decide +kernel
  have c84 : Nat.count Nat.Prime 89142408 = 5170303 := by
    have h := SV.seg_count 88093832 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c83, s84] at h
    exact h
  have s85 : SV.segc 89142408 1048576 20 pl = 57182 := by decide +kernel
  have c85 : Nat.count Nat.Prime 90190984 = 5227485 := by
    have h := SV.seg_count 89142408 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c84, s85] at h
    exact h
  have s86 : SV.segc 90190984 1048576 20 pl = 57283 := by decide +kernel
  have c86 : Nat.count Nat.Prime 91239560 = 5284768 := by
    have h := SV.seg_count 90190984 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c85, s86] at h
    exact h
  have s87 : SV.segc 91239560 1048576 20 pl = 57163 := by decide +kernel
  have c87 : Nat.count Nat.Prime 92288136 = 5341931 := by
    have h := SV.seg_count 91239560 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c86, s87] at h
    exact h
  have s88 : SV.segc 92288136 1048576 20 pl = 57067 := by decide +kernel
  have c88 : Nat.count Nat.Prime 93336712 = 5398998 := by
    have h := SV.seg_count 92288136 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c87, s88] at h
    exact h
  have s89 : SV.segc 93336712 1048576 20 pl = 57133 := by decide +kernel
  have c89 : Nat.count Nat.Prime 94385288 = 5456131 := by
    have h := SV.seg_count 93336712 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c88, s89] at h
    exact h
  have s90 : SV.segc 94385288 1048576 20 pl = 57223 := by decide +kernel
  have c90 : Nat.count Nat.Prime 95433864 = 5513354 := by
    have h := SV.seg_count 94385288 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c89, s90] at h
    exact h
  have s91 : SV.segc 95433864 1048576 20 pl = 56981 := by decide +kernel
  have c91 : Nat.count Nat.Prime 96482440 = 5570335 := by
    have h := SV.seg_count 95433864 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c90, s91] at h
    exact h
  have s92 : SV.segc 96482440 1048576 20 pl = 57101 := by decide +kernel
  have c92 : Nat.count Nat.Prime 97531016 = 5627436 := by
    have h := SV.seg_count 96482440 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c91, s92] at h
    exact h
  have s93 : SV.segc 97531016 1048576 20 pl = 57031 := by decide +kernel
  have c93 : Nat.count Nat.Prime 98579592 = 5684467 := by
    have h := SV.seg_count 97531016 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c92, s93] at h
    exact h
  have s94 : SV.segc 98579592 1048576 20 pl = 56850 := by decide +kernel
  have c94 : Nat.count Nat.Prime 99628168 = 5741317 := by
    have h := SV.seg_count 98579592 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c93, s94] at h
    exact h
  have s95 : SV.segc 99628168 1048576 20 pl = 56795 := by decide +kernel
  have c95 : Nat.count Nat.Prime 100676744 = 5798112 := by
    have h := SV.seg_count 99628168 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c94, s95] at h
    exact h
  have s96 : SV.segc 100676744 1048576 20 pl = 56914 := by decide +kernel
  have c96 : Nat.count Nat.Prime 101725320 = 5855026 := by
    have h := SV.seg_count 100676744 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c95, s96] at h
    exact h
  have s97 : SV.segc 101725320 1048576 20 pl = 57002 := by decide +kernel
  have c97 : Nat.count Nat.Prime 102773896 = 5912028 := by
    have h := SV.seg_count 101725320 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c96, s97] at h
    exact h
  have s98 : SV.segc 102773896 1048576 20 pl = 56778 := by decide +kernel
  have c98 : Nat.count Nat.Prime 103822472 = 5968806 := by
    have h := SV.seg_count 102773896 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c97, s98] at h
    exact h
  have s99 : SV.segc 103822472 1048576 20 pl = 56935 := by decide +kernel
  have c99 : Nat.count Nat.Prime 104871048 = 6025741 := by
    have h := SV.seg_count 103822472 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c98, s99] at h
    exact h
  have s100 : SV.segc 104871048 1048576 20 pl = 56719 := by decide +kernel
  have c100 : Nat.count Nat.Prime 105919624 = 6082460 := by
    have h := SV.seg_count 104871048 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c99, s100] at h
    exact h
  have s101 : SV.segc 105919624 1048576 20 pl = 56645 := by decide +kernel
  have c101 : Nat.count Nat.Prime 106968200 = 6139105 := by
    have h := SV.seg_count 105919624 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c100, s101] at h
    exact h
  have s102 : SV.segc 106968200 1048576 20 pl = 56725 := by decide +kernel
  have c102 : Nat.count Nat.Prime 108016776 = 6195830 := by
    have h := SV.seg_count 106968200 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c101, s102] at h
    exact h
  have s103 : SV.segc 108016776 1048576 20 pl = 56858 := by decide +kernel
  have c103 : Nat.count Nat.Prime 109065352 = 6252688 := by
    have h := SV.seg_count 108016776 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c102, s103] at h
    exact h
  have s104 : SV.segc 109065352 1048576 20 pl = 56863 := by decide +kernel
  have c104 : Nat.count Nat.Prime 110113928 = 6309551 := by
    have h := SV.seg_count 109065352 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c103, s104] at h
    exact h
  have s105 : SV.segc 110113928 1048576 20 pl = 56429 := by decide +kernel
  have c105 : Nat.count Nat.Prime 111162504 = 6365980 := by
    have h := SV.seg_count 110113928 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c104, s105] at h
    exact h
  have s106 : SV.segc 111162504 1048576 20 pl = 56608 := by decide +kernel
  have c106 : Nat.count Nat.Prime 112211080 = 6422588 := by
    have h := SV.seg_count 111162504 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c105, s106] at h
    exact h
  have s107 : SV.segc 112211080 1048576 20 pl = 56525 := by decide +kernel
  have c107 : Nat.count Nat.Prime 113259656 = 6479113 := by
    have h := SV.seg_count 112211080 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c106, s107] at h
    exact h
  have s108 : SV.segc 113259656 1048576 20 pl = 56387 := by decide +kernel
  have c108 : Nat.count Nat.Prime 114308232 = 6535500 := by
    have h := SV.seg_count 113259656 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c107, s108] at h
    exact h
  have s109 : SV.segc 114308232 1048576 20 pl = 56371 := by decide +kernel
  have c109 : Nat.count Nat.Prime 115356808 = 6591871 := by
    have h := SV.seg_count 114308232 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c108, s109] at h
    exact h
  have s110 : SV.segc 115356808 1048576 20 pl = 56591 := by decide +kernel
  have c110 : Nat.count Nat.Prime 116405384 = 6648462 := by
    have h := SV.seg_count 115356808 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c109, s110] at h
    exact h
  have s111 : SV.segc 116405384 1048576 20 pl = 56355 := by decide +kernel
  have c111 : Nat.count Nat.Prime 117453960 = 6704817 := by
    have h := SV.seg_count 116405384 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c110, s111] at h
    exact h
  have s112 : SV.segc 117453960 1048576 20 pl = 56455 := by decide +kernel
  have c112 : Nat.count Nat.Prime 118502536 = 6761272 := by
    have h := SV.seg_count 117453960 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c111, s112] at h
    exact h
  have s113 : SV.segc 118502536 1048576 20 pl = 56187 := by decide +kernel
  have c113 : Nat.count Nat.Prime 119551112 = 6817459 := by
    have h := SV.seg_count 118502536 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c112, s113] at h
    exact h
  have s114 : SV.segc 119551112 1048576 20 pl = 56377 := by decide +kernel
  have c114 : Nat.count Nat.Prime 120599688 = 6873836 := by
    have h := SV.seg_count 119551112 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c113, s114] at h
    exact h
  have s115 : SV.segc 120599688 1048576 20 pl = 56288 := by decide +kernel
  have c115 : Nat.count Nat.Prime 121648264 = 6930124 := by
    have h := SV.seg_count 120599688 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c114, s115] at h
    exact h
  have s116 : SV.segc 121648264 1048576 20 pl = 56217 := by decide +kernel
  have c116 : Nat.count Nat.Prime 122696840 = 6986341 := by
    have h := SV.seg_count 121648264 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c115, s116] at h
    exact h
  have s117 : SV.segc 122696840 1048576 20 pl = 56392 := by decide +kernel
  have c117 : Nat.count Nat.Prime 123745416 = 7042733 := by
    have h := SV.seg_count 122696840 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c116, s117] at h
    exact h
  have s118 : SV.segc 123745416 1048576 20 pl = 56355 := by decide +kernel
  have c118 : Nat.count Nat.Prime 124793992 = 7099088 := by
    have h := SV.seg_count 123745416 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c117, s118] at h
    exact h
  have s119 : SV.segc 124793992 1048576 20 pl = 56261 := by decide +kernel
  have c119 : Nat.count Nat.Prime 125842568 = 7155349 := by
    have h := SV.seg_count 124793992 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c118, s119] at h
    exact h
  have s120 : SV.segc 125842568 1048576 20 pl = 56281 := by decide +kernel
  have c120 : Nat.count Nat.Prime 126891144 = 7211630 := by
    have h := SV.seg_count 125842568 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c119, s120] at h
    exact h
  have s121 : SV.segc 126891144 1048576 20 pl = 56099 := by decide +kernel
  have c121 : Nat.count Nat.Prime 127939720 = 7267729 := by
    have h := SV.seg_count 126891144 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c120, s121] at h
    exact h
  have s122 : SV.segc 127939720 1048576 20 pl = 56360 := by decide +kernel
  have c122 : Nat.count Nat.Prime 128988296 = 7324089 := by
    have h := SV.seg_count 127939720 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c121, s122] at h
    exact h
  have s123 : SV.segc 128988296 1048576 20 pl = 56054 := by decide +kernel
  have c123 : Nat.count Nat.Prime 130036872 = 7380143 := by
    have h := SV.seg_count 128988296 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c122, s123] at h
    exact h
  have s124 : SV.segc 130036872 1048576 20 pl = 56164 := by decide +kernel
  have c124 : Nat.count Nat.Prime 131085448 = 7436307 := by
    have h := SV.seg_count 130036872 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c123, s124] at h
    exact h
  have s125 : SV.segc 131085448 1048576 20 pl = 55977 := by decide +kernel
  have c125 : Nat.count Nat.Prime 132134024 = 7492284 := by
    have h := SV.seg_count 131085448 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c124, s125] at h
    exact h
  have s126 : SV.segc 132134024 1048576 20 pl = 56142 := by decide +kernel
  have c126 : Nat.count Nat.Prime 133182600 = 7548426 := by
    have h := SV.seg_count 132134024 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c125, s126] at h
    exact h
  have s127 : SV.segc 133182600 1048576 20 pl = 55885 := by decide +kernel
  have c127 : Nat.count Nat.Prime 134231176 = 7604311 := by
    have h := SV.seg_count 133182600 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c126, s127] at h
    exact h
  have s128 : SV.segc 134231176 1048576 20 pl = 56097 := by decide +kernel
  have c128 : Nat.count Nat.Prime 135279752 = 7660408 := by
    have h := SV.seg_count 134231176 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c127, s128] at h
    exact h
  have s129 : SV.segc 135279752 1048576 20 pl = 55789 := by decide +kernel
  have c129 : Nat.count Nat.Prime 136328328 = 7716197 := by
    have h := SV.seg_count 135279752 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c128, s129] at h
    exact h
  have s130 : SV.segc 136328328 1048576 20 pl = 56091 := by decide +kernel
  have c130 : Nat.count Nat.Prime 137376904 = 7772288 := by
    have h := SV.seg_count 136328328 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c129, s130] at h
    exact h
  have s131 : SV.segc 137376904 1048576 20 pl = 55837 := by decide +kernel
  have c131 : Nat.count Nat.Prime 138425480 = 7828125 := by
    have h := SV.seg_count 137376904 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c130, s131] at h
    exact h
  have s132 : SV.segc 138425480 1048576 20 pl = 55981 := by decide +kernel
  have c132 : Nat.count Nat.Prime 139474056 = 7884106 := by
    have h := SV.seg_count 138425480 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c131, s132] at h
    exact h
  have s133 : SV.segc 139474056 1048576 20 pl = 55885 := by decide +kernel
  have c133 : Nat.count Nat.Prime 140522632 = 7939991 := by
    have h := SV.seg_count 139474056 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c132, s133] at h
    exact h
  have s134 : SV.segc 140522632 1048576 20 pl = 55739 := by decide +kernel
  have c134 : Nat.count Nat.Prime 141571208 = 7995730 := by
    have h := SV.seg_count 140522632 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c133, s134] at h
    exact h
  have s135 : SV.segc 141571208 1048576 20 pl = 56015 := by decide +kernel
  have c135 : Nat.count Nat.Prime 142619784 = 8051745 := by
    have h := SV.seg_count 141571208 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c134, s135] at h
    exact h
  have s136 : SV.segc 142619784 1048576 20 pl = 55986 := by decide +kernel
  have c136 : Nat.count Nat.Prime 143668360 = 8107731 := by
    have h := SV.seg_count 142619784 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c135, s136] at h
    exact h
  have s137 : SV.segc 143668360 1048576 20 pl = 55903 := by decide +kernel
  have c137 : Nat.count Nat.Prime 144716936 = 8163634 := by
    have h := SV.seg_count 143668360 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c136, s137] at h
    exact h
  have s138 : SV.segc 144716936 1048576 20 pl = 55654 := by decide +kernel
  have c138 : Nat.count Nat.Prime 145765512 = 8219288 := by
    have h := SV.seg_count 144716936 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c137, s138] at h
    exact h
  have s139 : SV.segc 145765512 1048576 20 pl = 55833 := by decide +kernel
  have c139 : Nat.count Nat.Prime 146814088 = 8275121 := by
    have h := SV.seg_count 145765512 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c138, s139] at h
    exact h
  have s140 : SV.segc 146814088 1048576 20 pl = 55780 := by decide +kernel
  have c140 : Nat.count Nat.Prime 147862664 = 8330901 := by
    have h := SV.seg_count 146814088 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c139, s140] at h
    exact h
  have s141 : SV.segc 147862664 1048576 20 pl = 55744 := by decide +kernel
  have c141 : Nat.count Nat.Prime 148911240 = 8386645 := by
    have h := SV.seg_count 147862664 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c140, s141] at h
    exact h
  have s142 : SV.segc 148911240 1048576 20 pl = 55666 := by decide +kernel
  have c142 : Nat.count Nat.Prime 149959816 = 8442311 := by
    have h := SV.seg_count 148911240 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c141, s142] at h
    exact h
  have s143 : SV.segc 149959816 1048576 20 pl = 55517 := by decide +kernel
  have c143 : Nat.count Nat.Prime 151008392 = 8497828 := by
    have h := SV.seg_count 149959816 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c142, s143] at h
    exact h
  have s144 : SV.segc 151008392 1048576 20 pl = 55607 := by decide +kernel
  have c144 : Nat.count Nat.Prime 152056968 = 8553435 := by
    have h := SV.seg_count 151008392 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c143, s144] at h
    exact h
  have s145 : SV.segc 152056968 1048576 20 pl = 55658 := by decide +kernel
  have c145 : Nat.count Nat.Prime 153105544 = 8609093 := by
    have h := SV.seg_count 152056968 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c144, s145] at h
    exact h
  have s146 : SV.segc 153105544 1048576 20 pl = 55598 := by decide +kernel
  have c146 : Nat.count Nat.Prime 154154120 = 8664691 := by
    have h := SV.seg_count 153105544 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c145, s146] at h
    exact h
  have s147 : SV.segc 154154120 1048576 20 pl = 55608 := by decide +kernel
  have c147 : Nat.count Nat.Prime 155202696 = 8720299 := by
    have h := SV.seg_count 154154120 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c146, s147] at h
    exact h
  have s148 : SV.segc 155202696 1048576 20 pl = 55645 := by decide +kernel
  have c148 : Nat.count Nat.Prime 156251272 = 8775944 := by
    have h := SV.seg_count 155202696 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c147, s148] at h
    exact h
  have s149 : SV.segc 156251272 1048576 20 pl = 55607 := by decide +kernel
  have c149 : Nat.count Nat.Prime 157299848 = 8831551 := by
    have h := SV.seg_count 156251272 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c148, s149] at h
    exact h
  have s150 : SV.segc 157299848 1048576 20 pl = 55511 := by decide +kernel
  have c150 : Nat.count Nat.Prime 158348424 = 8887062 := by
    have h := SV.seg_count 157299848 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c149, s150] at h
    exact h
  have s151 : SV.segc 158348424 1048576 20 pl = 55434 := by decide +kernel
  have c151 : Nat.count Nat.Prime 159397000 = 8942496 := by
    have h := SV.seg_count 158348424 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c150, s151] at h
    exact h
  have s152 : SV.segc 159397000 1048576 20 pl = 55562 := by decide +kernel
  have c152 : Nat.count Nat.Prime 160445576 = 8998058 := by
    have h := SV.seg_count 159397000 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c151, s152] at h
    exact h
  have s153 : SV.segc 160445576 1048576 20 pl = 55457 := by decide +kernel
  have c153 : Nat.count Nat.Prime 161494152 = 9053515 := by
    have h := SV.seg_count 160445576 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c152, s153] at h
    exact h
  have s154 : SV.segc 161494152 1048576 20 pl = 55435 := by decide +kernel
  have c154 : Nat.count Nat.Prime 162542728 = 9108950 := by
    have h := SV.seg_count 161494152 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c153, s154] at h
    exact h
  have s155 : SV.segc 162542728 1048576 20 pl = 55561 := by decide +kernel
  have c155 : Nat.count Nat.Prime 163591304 = 9164511 := by
    have h := SV.seg_count 162542728 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c154, s155] at h
    exact h
  have s156 : SV.segc 163591304 1048576 20 pl = 55471 := by decide +kernel
  have c156 : Nat.count Nat.Prime 164639880 = 9219982 := by
    have h := SV.seg_count 163591304 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c155, s156] at h
    exact h
  have s157 : SV.segc 164639880 1048576 20 pl = 55182 := by decide +kernel
  have c157 : Nat.count Nat.Prime 165688456 = 9275164 := by
    have h := SV.seg_count 164639880 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c156, s157] at h
    exact h
  have s158 : SV.segc 165688456 1048576 20 pl = 55512 := by decide +kernel
  have c158 : Nat.count Nat.Prime 166737032 = 9330676 := by
    have h := SV.seg_count 165688456 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c157, s158] at h
    exact h
  have s159 : SV.segc 166737032 1048576 20 pl = 55426 := by decide +kernel
  have c159 : Nat.count Nat.Prime 167785608 = 9386102 := by
    have h := SV.seg_count 166737032 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c158, s159] at h
    exact h
  have s160 : SV.segc 167785608 1048576 20 pl = 55351 := by decide +kernel
  have c160 : Nat.count Nat.Prime 168834184 = 9441453 := by
    have h := SV.seg_count 167785608 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c159, s160] at h
    exact h
  have s161 : SV.segc 168834184 1048576 20 pl = 55466 := by decide +kernel
  have c161 : Nat.count Nat.Prime 169882760 = 9496919 := by
    have h := SV.seg_count 168834184 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c160, s161] at h
    exact h
  have s162 : SV.segc 169882760 1048576 20 pl = 55299 := by decide +kernel
  have c162 : Nat.count Nat.Prime 170931336 = 9552218 := by
    have h := SV.seg_count 169882760 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c161, s162] at h
    exact h
  have s163 : SV.segc 170931336 1048576 20 pl = 55404 := by decide +kernel
  have c163 : Nat.count Nat.Prime 171979912 = 9607622 := by
    have h := SV.seg_count 170931336 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c162, s163] at h
    exact h
  have s164 : SV.segc 171979912 1048576 20 pl = 55279 := by decide +kernel
  have c164 : Nat.count Nat.Prime 173028488 = 9662901 := by
    have h := SV.seg_count 171979912 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c163, s164] at h
    exact h
  have s165 : SV.segc 173028488 1048576 20 pl = 55376 := by decide +kernel
  have c165 : Nat.count Nat.Prime 174077064 = 9718277 := by
    have h := SV.seg_count 173028488 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c164, s165] at h
    exact h
  have s166 : SV.segc 174077064 1048576 20 pl = 55112 := by decide +kernel
  have c166 : Nat.count Nat.Prime 175125640 = 9773389 := by
    have h := SV.seg_count 174077064 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c165, s166] at h
    exact h
  have s167 : SV.segc 175125640 1048576 20 pl = 55344 := by decide +kernel
  have c167 : Nat.count Nat.Prime 176174216 = 9828733 := by
    have h := SV.seg_count 175125640 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c166, s167] at h
    exact h
  have s168 : SV.segc 176174216 1048576 20 pl = 55316 := by decide +kernel
  have c168 : Nat.count Nat.Prime 177222792 = 9884049 := by
    have h := SV.seg_count 176174216 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c167, s168] at h
    exact h
  have s169 : SV.segc 177222792 1048576 20 pl = 55320 := by decide +kernel
  have c169 : Nat.count Nat.Prime 178271368 = 9939369 := by
    have h := SV.seg_count 177222792 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c168, s169] at h
    exact h
  have s170 : SV.segc 178271368 1048576 20 pl = 55065 := by decide +kernel
  have c170 : Nat.count Nat.Prime 179319944 = 9994434 := by
    have h := SV.seg_count 178271368 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c169, s170] at h
    exact h
  have s171 : SV.segc 179319944 1048576 20 pl = 55288 := by decide +kernel
  have c171 : Nat.count Nat.Prime 180368520 = 10049722 := by
    have h := SV.seg_count 179319944 1048576 20 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c170, s171] at h
    exact h
  have s172 : SV.segc 180368520 452431 19 pl = 23713 := by decide +kernel
  have c172 : Nat.count Nat.Prime 180820951 = 10073435 := by
    have h := SV.seg_count 180368520 452431 19 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [c171, s172] at h
    exact h
  exact c172
theorem pr0 : Nat.Prime 180820951 := by norm_num
theorem nt0 : Nat.nth Nat.Prime 10073435 = 180820951 := nth_of_count pr0 c_p0
theorem s_p1 : SV.segc 180820951 36 6 pl = 1 := by decide +kernel
theorem c_p1 : Nat.count Nat.Prime 180820987 = 10073436 := by
  have h := SV.seg_count 180820951 36 6 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p0, s_p1] at h
  exact h
theorem pr1 : Nat.Prime 180820987 := by norm_num
theorem nt1 : Nat.nth Nat.Prime 10073436 = 180820987 := nth_of_count pr1 c_p1
theorem s_p2 : SV.segc 180820987 36 6 pl = 1 := by decide +kernel
theorem c_p2 : Nat.count Nat.Prime 180821023 = 10073437 := by
  have h := SV.seg_count 180820987 36 6 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p1, s_p2] at h
  exact h
theorem pr2 : Nat.Prime 180821023 := by norm_num
theorem nt2 : Nat.nth Nat.Prime 10073437 = 180821023 := nth_of_count pr2 c_p2
theorem s_p3 : SV.segc 180821023 18 5 pl = 1 := by decide +kernel
theorem c_p3 : Nat.count Nat.Prime 180821041 = 10073438 := by
  have h := SV.seg_count 180821023 18 5 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p2, s_p3] at h
  exact h
theorem pr3 : Nat.Prime 180821041 := by norm_num
theorem nt3 : Nat.nth Nat.Prime 10073438 = 180821041 := nth_of_count pr3 c_p3
theorem s_p4 : SV.segc 180821041 18 5 pl = 1 := by decide +kernel
theorem c_p4 : Nat.count Nat.Prime 180821059 = 10073439 := by
  have h := SV.seg_count 180821041 18 5 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p3, s_p4] at h
  exact h
theorem pr4 : Nat.Prime 180821059 := by norm_num
theorem nt4 : Nat.nth Nat.Prime 10073439 = 180821059 := nth_of_count pr4 c_p4
theorem s_p5 : SV.segc 180821059 34 6 pl = 1 := by decide +kernel
theorem c_p5 : Nat.count Nat.Prime 180821093 = 10073440 := by
  have h := SV.seg_count 180821059 34 6 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p4, s_p5] at h
  exact h
theorem pr5 : Nat.Prime 180821093 := by norm_num
theorem nt5 : Nat.nth Nat.Prime 10073440 = 180821093 := nth_of_count pr5 c_p5
theorem s_p6 : SV.segc 180821093 24 5 pl = 1 := by decide +kernel
theorem c_p6 : Nat.count Nat.Prime 180821117 = 10073441 := by
  have h := SV.seg_count 180821093 24 5 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p5, s_p6] at h
  exact h
theorem pr6 : Nat.Prime 180821117 := by norm_num
theorem nt6 : Nat.nth Nat.Prime 10073441 = 180821117 := nth_of_count pr6 c_p6
theorem s_p7 : SV.segc 180821117 26 5 pl = 1 := by decide +kernel
theorem c_p7 : Nat.count Nat.Prime 180821143 = 10073442 := by
  have h := SV.seg_count 180821117 26 5 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p6, s_p7] at h
  exact h
theorem pr7 : Nat.Prime 180821143 := by norm_num
theorem nt7 : Nat.nth Nat.Prime 10073442 = 180821143 := nth_of_count pr7 c_p7
theorem s_p8 : SV.segc 180821143 18 5 pl = 1 := by decide +kernel
theorem c_p8 : Nat.count Nat.Prime 180821161 = 10073443 := by
  have h := SV.seg_count 180821143 18 5 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p7, s_p8] at h
  exact h
theorem pr8 : Nat.Prime 180821161 := by norm_num
theorem nt8 : Nat.nth Nat.Prime 10073443 = 180821161 := nth_of_count pr8 c_p8
theorem s_p9 : SV.segc 180821161 28 5 pl = 1 := by decide +kernel
theorem c_p9 : Nat.count Nat.Prime 180821189 = 10073444 := by
  have h := SV.seg_count 180821161 28 5 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p8, s_p9] at h
  exact h
theorem pr9 : Nat.Prime 180821189 := by norm_num
theorem nt9 : Nat.nth Nat.Prime 10073444 = 180821189 := nth_of_count pr9 c_p9
theorem s_p10 : SV.segc 180821189 48 6 pl = 1 := by decide +kernel
theorem c_p10 : Nat.count Nat.Prime 180821237 = 10073445 := by
  have h := SV.seg_count 180821189 48 6 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p9, s_p10] at h
  exact h
theorem pr10 : Nat.Prime 180821237 := by norm_num
theorem nt10 : Nat.nth Nat.Prime 10073445 = 180821237 := nth_of_count pr10 c_p10
theorem s_p11 : SV.segc 180821237 24 5 pl = 1 := by decide +kernel
theorem c_p11 : Nat.count Nat.Prime 180821261 = 10073446 := by
  have h := SV.seg_count 180821237 24 5 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p10, s_p11] at h
  exact h
theorem pr11 : Nat.Prime 180821261 := by norm_num
theorem nt11 : Nat.nth Nat.Prime 10073446 = 180821261 := nth_of_count pr11 c_p11
theorem s_p12 : SV.segc 180821261 26 5 pl = 1 := by decide +kernel
theorem c_p12 : Nat.count Nat.Prime 180821287 = 10073447 := by
  have h := SV.seg_count 180821261 26 5 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p11, s_p12] at h
  exact h
theorem pr12 : Nat.Prime 180821287 := by norm_num
theorem nt12 : Nat.nth Nat.Prime 10073447 = 180821287 := nth_of_count pr12 c_p12
theorem s_p13 : SV.segc 180821287 30 5 pl = 1 := by decide +kernel
theorem c_p13 : Nat.count Nat.Prime 180821317 = 10073448 := by
  have h := SV.seg_count 180821287 30 5 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p12, s_p13] at h
  exact h
theorem pr13 : Nat.Prime 180821317 := by norm_num
theorem nt13 : Nat.nth Nat.Prime 10073448 = 180821317 := nth_of_count pr13 c_p13
theorem s_p14 : SV.segc 180821317 22 5 pl = 1 := by decide +kernel
theorem c_p14 : Nat.count Nat.Prime 180821339 = 10073449 := by
  have h := SV.seg_count 180821317 22 5 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p13, s_p14] at h
  exact h
theorem pr14 : Nat.Prime 180821339 := by norm_num
theorem nt14 : Nat.nth Nat.Prime 10073449 = 180821339 := nth_of_count pr14 c_p14
theorem s_p15 : SV.segc 180821339 48 6 pl = 1 := by decide +kernel
theorem c_p15 : Nat.count Nat.Prime 180821387 = 10073450 := by
  have h := SV.seg_count 180821339 48 6 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p14, s_p15] at h
  exact h
theorem pr15 : Nat.Prime 180821387 := by norm_num
theorem nt15 : Nat.nth Nat.Prime 10073450 = 180821387 := nth_of_count pr15 c_p15
theorem s_p16 : SV.segc 180821387 42 6 pl = 1 := by decide +kernel
theorem c_p16 : Nat.count Nat.Prime 180821429 = 10073451 := by
  have h := SV.seg_count 180821387 42 6 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p15, s_p16] at h
  exact h
theorem pr16 : Nat.Prime 180821429 := by norm_num
theorem nt16 : Nat.nth Nat.Prime 10073451 = 180821429 := nth_of_count pr16 c_p16
theorem s_p17 : SV.segc 180821429 18 5 pl = 1 := by decide +kernel
theorem c_p17 : Nat.count Nat.Prime 180821447 = 10073452 := by
  have h := SV.seg_count 180821429 18 5 13447 116 pl pl_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [c_p16, s_p17] at h
  exact h
theorem pr17 : Nat.Prime 180821447 := by norm_num
theorem nt17 : Nat.nth Nat.Prime 10073452 = 180821447 := nth_of_count pr17 c_p17
theorem inc0 : a 10073436 < a 10073437 :=
  incL (k := 10073435) (m := 511659313873171407997468511187950320265942516987077900911269190947935620835656917239813439220253933491778807162509173995002694) rfl rfl nt0 nt1 PW.lo0 (le_of_lt PW.hi0)
theorem inc1 : a 10073437 < a 10073438 :=
  incL (k := 10073436) (m := 511675009608472566023235023055035730352652264531736381794327815523065068621874878143472906556935198042899568735395270247705596) rfl rfl nt1 nt2 PW.lo1 (le_of_lt PW.hi1)
theorem inc2 : a 10073438 < a 10073439 :=
  incL (k := 10073437) (m := 511675962109874047629408910261821855859231658230785242208146524954057313972751492101067628310760396240606465647548852883636131) rfl rfl nt2 nt3 PW.lo2 (le_of_lt PW.hi2)
theorem inc3 : a 10073439 < a 10073440 :=
  incL (k := 10073438) (m := 511676914612950547353156907681103449187435324793672721210643193696209926041853816771921179912577633281231745593135588408599254) rfl rfl nt3 nt4 PW.lo3 (le_of_lt PW.hi3)
theorem inc4 : a 10073440 < a 10073441 :=
  incL (k := 10073439) (m := 511690972665333149425112865908581963273248564613295391193750513301463261528899371153840083118504005105749924593803302575695857) rfl rfl nt4 nt5 PW.lo4 (le_of_lt PW.hi4)
theorem inc5 : a 10073441 < a 10073442 :=
  incL (k := 10073440) (m := 511696839870528331131559392008008390733322574176860185916341770761929872675968470237509296303761385869603222888725155364771234) rfl rfl nt5 nt6 PW.lo5 (le_of_lt PW.hi5)
theorem inc6 : a 10073442 < a 10073443 :=
  incL (k := 10073441) (m := 511704345396304593745301228524583896697352830141718858159396986367624665545198226921017575134267548626920419831643965651221423) rfl rfl nt6 nt7 PW.lo6 (le_of_lt PW.hi6)
theorem inc7 : a 10073443 < a 10073444 :=
  incL (k := 10073442) (m := 511705297949536991241336839745437802781604876479353465494191966944636144822208582343186727611854921441106839712516987274595877) rfl rfl nt7 nt8 PW.lo7 (le_of_lt PW.hi7)
theorem inc8 : a 10073444 < a 10073445 :=
  incL (k := 10073443) (m := 511714441883687592075651320584353399788672536993163780276745253033449206155932989450854618515243643807784529522391913159734988) rfl rfl nt8 nt9 PW.lo8 (le_of_lt PW.hi8)
theorem inc9 : a 10073445 < a 10073446 :=
  incL (k := 10073444) (m := 511739969422716435245772478298048364101387001247540787675804141496160888437676955481035603130248387439038176939377564603206957) rfl rfl nt9 nt10 PW.lo9 (le_of_lt PW.hi9)
theorem inc10 : a 10073446 < a 10073447 :=
  incL (k := 10073445) (m := 511745837182825428368100627162069622021840928080826373943010993738398239783496599830150942554372050166876384716129410292583589) rfl rfl nt10 nt11 PW.lo10 (le_of_lt PW.hi10)
theorem inc11 : a 10073447 < a 10073448 :=
  incL (k := 10073446) (m := 511753343419629209158409479906887523077556871785691790937332387655789201932083108458031219128042421506051777921094053709666522) rfl rfl nt11 nt12 PW.lo11 (le_of_lt PW.hi11)
theorem inc12 : a 10073448 < a 10073449 :=
  incL (k := 10073447) (m := 511764126649564382069181098542687454341198463591461826630467152928597083743811000498604260129694031323259465743899377790102945) rfl rfl nt12 nt13 PW.lo12 (le_of_lt PW.hi12)
theorem inc13 : a 10073449 < a 10073450 :=
  incL (k := 10073448) (m := 511768356219584683963701108283509354977294140584639094550048709437634530530574357846996102191683804707492220685860363943565604) rfl rfl nt13 nt14 PW.lo13 (le_of_lt PW.hi13)
theorem inc14 : a 10073450 < a 10073451 :=
  incL (k := 10073449) (m := 511793886431689445697541435995630659485552826312358940393603694903588852238551472335333367090182138085876727143839146748749815) rfl rfl nt14 nt15 PW.lo14 (le_of_lt PW.hi14)
theorem inc15 : a 10073451 < a 10073452 :=
  incL (k := 10073450) (m := 511814502064389689483856522884321243578010162333153764121091159018235457290737111548218088205846815922097020802930280320048627) rfl rfl nt15 nt16 PW.lo15 (le_of_lt PW.hi15)
theorem inc16 : a 10073452 < a 10073453 :=
  incL (k := 10073451) (m := 511815454812339090198055558118827664999363698333967665977273658181668795177327763467476685289313242933496952556308948438438264) rfl rfl nt16 nt17 PW.lo16 (le_of_lt PW.hi16)
theorem main_false : ∃ i : ℕ, 1 ≤ i ∧ ∀ j : ℕ, j < 17 → a (i + j) < a (i + j + 1) := by
  refine ⟨10073436, by norm_num, fun j hj => ?_⟩
  interval_cases j
  · exact inc0
  · exact inc1
  · exact inc2
  · exact inc3
  · exact inc4
  · exact inc5
  · exact inc6
  · exact inc7
  · exact inc8
  · exact inc9
  · exact inc10
  · exact inc11
  · exact inc12
  · exact inc13
  · exact inc14
  · exact inc15
  · exact inc16
end OMA.P318199

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a318199.main) := fun h => h OMA.P318199.main_false
