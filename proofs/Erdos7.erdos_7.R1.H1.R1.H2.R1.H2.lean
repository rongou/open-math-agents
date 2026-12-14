import OMAReductions.R_Erdos7_erdos_7_R1_H1_R1_H2_R1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

-- Step Erdos7.erdos_7.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos7.erdos_7.R1.H1.R1.H2.R1
-- Credit: @prathameshnium

/-!
# The distortion budget stays below `1` for every increasing list of primes `≥ 5`

* **Monotonicity.** The fold only grows when primes are inserted (every factor is `≥ 1` and every
  increment `≥ 0`), so any admissible list can be replaced by the superlist
  `P ++ T 8 K`: all primes in `[5, 18480)`, then all integers coprime to `2310` in `[18480, 2310 (8 + K))`.
* **Prefix.** The primes below `18480 < 137²` are found by trial division up to `136`; a fixed-point
  upper-bound fold (scale `2⁴⁸`, rounded up at every step) is run in the kernel with `decide +kernel`,
  giving `S₂ ≤ 879` and `η ≤ 0.8129` after the prefix.
* **Tail.** On the wheel block `[2310 k, 2310 (k+1))` (480 entries) the second-moment term bounds the
  `min`, and `(1 + a(2310 k))^480 ≤ exp(0.8314 / k)` (via `Real.add_one_le_exp` and `Real.exp_bound`).
  This makes the potential `η + S₂ · C / k` (with `C = 1.23 · 10⁻³`) non-increasing for all `k ≥ 8`.
* **Total.** `η ≤ 0.8129 + 879 · C / 8 < 0.948 < 1`.
-/

namespace E7H2

/-- The fold step of the reduction (verbatim). -/
def f (s : ℚ × ℚ × ℚ) (p : ℕ) : ℚ × ℚ × ℚ :=
  (s.1 * (1 + 4 / (3 * ((p : ℚ) - 1))),
   s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)),
   s.2.2 + min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2)))

def NN (s : ℚ × ℚ × ℚ) : Prop := 0 ≤ s.1 ∧ 0 ≤ s.2.1 ∧ 0 ≤ s.2.2
def Le3 (s t : ℚ × ℚ × ℚ) : Prop := s.1 ≤ t.1 ∧ s.2.1 ≤ t.2.1 ∧ s.2.2 ≤ t.2.2

/-- The growth factor of the second moment. -/
def A (c : ℕ) : ℚ := 4 * (3 * (c : ℚ) - 1) / (3 * ((c : ℚ) - 1) ^ 2)

lemma pm1_pos {p : ℕ} (hp : 2 ≤ p) : (0 : ℚ) < (p : ℚ) - 1 := by
  have : (2 : ℚ) ≤ p := by exact_mod_cast hp
  linarith

lemma c1_ge {p : ℕ} (hp : 2 ≤ p) : 1 ≤ 1 + 4 / (3 * ((p : ℚ) - 1)) := by
  have h := pm1_pos hp
  have : 0 ≤ 4 / (3 * ((p : ℚ) - 1)) := by positivity
  linarith

lemma A_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ A p := by
  have h := pm1_pos hp
  have : (0 : ℚ) ≤ 3 * (p : ℚ) - 1 := by linarith
  unfold A; positivity

lemma c2_ge {p : ℕ} (hp : 2 ≤ p) : 1 ≤ 1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2) := by
  have := A_nonneg hp; unfold A at this; linarith

lemma f_mono {s t : ℚ × ℚ × ℚ} {p : ℕ} (hp : 2 ≤ p) (h : Le3 s t) : Le3 (f s p) (f t p) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hq := pm1_pos hp
  have hq2 : (0 : ℚ) < 3 * ((p : ℚ) - 1) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right h1 (by linarith [c1_ge hp])
  · exact mul_le_mul_of_nonneg_right h2 (by linarith [c2_ge hp])
  · simp only [f]
    gcongr

lemma f_nn {s : ℚ × ℚ × ℚ} {p : ℕ} (hp : 2 ≤ p) (h : NN s) : NN (f s p) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hq := pm1_pos hp
  have hq2 : (0 : ℚ) < 3 * ((p : ℚ) - 1) ^ 2 := by positivity
  have e1 := c1_ge hp
  have e2 := c2_ge hp
  refine ⟨?_, ?_, ?_⟩
  · simp only [f]; positivity
  · simp only [f]; positivity
  · simp only [f]
    have : 0 ≤ min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2)) :=
      le_min (div_nonneg h1 hq.le) (div_nonneg (by linarith) hq2.le)
    linarith

lemma f_infl {s : ℚ × ℚ × ℚ} {p : ℕ} (hp : 2 ≤ p) (h : NN s) : Le3 s (f s p) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hq := pm1_pos hp
  have hq2 : (0 : ℚ) < 3 * ((p : ℚ) - 1) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp only [f]; exact le_mul_of_one_le_right h1 (c1_ge hp)
  · simp only [f]; exact le_mul_of_one_le_right h2 (c2_ge hp)
  · simp only [f]
    have : 0 ≤ min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2)) :=
      le_min (div_nonneg h1 hq.le) (div_nonneg (by linarith) hq2.le)
    linarith

lemma le3_trans {s t u : ℚ × ℚ × ℚ} (h : Le3 s t) (h' : Le3 t u) : Le3 s u :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

lemma nn_of_le3 {s t : ℚ × ℚ × ℚ} (hs : NN s) (h : Le3 s t) : NN t :=
  ⟨hs.1.trans h.1, hs.2.1.trans h.2.1, hs.2.2.trans h.2.2⟩

lemma fold_nn : ∀ (l : List ℕ) (s : ℚ × ℚ × ℚ), (∀ p ∈ l, 2 ≤ p) → NN s → NN (l.foldl f s)
  | [], _, _, hs => hs
  | p :: l, s, hl, hs => by
    simp only [List.foldl_cons]
    exact fold_nn l (f s p) (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (f_nn (hl p List.mem_cons_self) hs)

lemma fold_mono_state : ∀ (l : List ℕ) (s t : ℚ × ℚ × ℚ), (∀ p ∈ l, 2 ≤ p) → Le3 s t →
    Le3 (l.foldl f s) (l.foldl f t)
  | [], _, _, _, h => h
  | p :: l, s, t, hl, h => by
    simp only [List.foldl_cons]
    exact fold_mono_state l _ _ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (f_mono (hl p List.mem_cons_self) h)

/-- Deleting entries can only lower the fold. -/
theorem fold_sublist {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) :
    (∀ p ∈ l₂, 2 ≤ p) → ∀ s t : ℚ × ℚ × ℚ, NN s → Le3 s t → Le3 (l₁.foldl f s) (l₂.foldl f t) := by
  induction h with
  | slnil => intro _ s t _ h; exact h
  | cons a _ ih =>
    intro hl s t hs hst
    simp only [List.foldl_cons]
    have ha : 2 ≤ a := hl a List.mem_cons_self
    exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) s (f t a) hs
      (le3_trans hst (f_infl ha (nn_of_le3 hs hst)))
  | cons_cons a _ ih =>
    intro hl s t hs hst
    simp only [List.foldl_cons]
    have ha : 2 ≤ a := hl a List.mem_cons_self
    exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (f s a) (f t a) (f_nn ha hs)
      (f_mono ha hst)

/- ### The prefix: primes below `18480`, found by trial division up to `136`. -/

/-- `noDiv p f d`: no `m` with `d ≤ m < d + f` and `m * m ≤ p` divides `p`. -/
def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => Nat.blt p (d * d) || (!(Nat.beq (p % d) 0) && noDiv p f (d + 1))

def isP (n : ℕ) : Bool := noDiv n 135 2

theorem noDiv_of_prime {p : ℕ} (hp : p.Prime) : ∀ f d, 2 ≤ d → noDiv p f d = true
  | 0, _, _ => rfl
  | f + 1, d, hd => by
    simp only [noDiv, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    by_cases h : p % d = 0
    · left
      have hdv : d ∣ p := Nat.dvd_of_mod_eq_zero h
      rcases hp.eq_one_or_self_of_dvd d hdv with h1 | h1
      · omega
      · rw [Nat.blt_eq]
        subst h1
        nlinarith [hp.two_le]
    · right
      refine ⟨?_, noDiv_of_prime hp f (d + 1) (by omega)⟩
      rw [Bool.eq_false_iff]
      intro hc
      exact h (Nat.eq_of_beq_eq_true hc)

theorem isP_of_prime {p : ℕ} (hp : p.Prime) : isP p = true := noDiv_of_prime hp 135 2 le_rfl

def P : List ℕ := (List.range' 5 18475).filter isP

/- ### Fixed-point upper bounds for `(S₂, η)`, scaled by `2^48`, rounded up at each step. -/

def gA (a p : ℕ) : ℕ := a * (3 * (p - 1) ^ 2 + 4 * (3 * p - 1)) / (3 * (p - 1) ^ 2) + 1
def gB (a b p : ℕ) : ℕ := b + 4 * a / (3 * (p - 1) ^ 2) + 1

def gstep (u : ℕ × ℕ) (p : ℕ) : ℕ × ℕ := (gA u.1 p, gB u.1 u.2 p)

/-- A kernel-friendly version of the fold of `gstep` over `P`. -/
def run : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, a, b => (a, b)
  | f + 1, n, a, b =>
    match isP n with
    | true => run f (n + 1) (gA a n) (gB a b n)
    | false => run f (n + 1) a b

theorem run_eq : ∀ m n a b, run m n a b = ((List.range' n m).filter isP).foldl gstep (a, b)
  | 0, _, _, _ => rfl
  | m + 1, n, a, b => by
    rw [List.range'_succ, List.filter_cons]
    cases h : isP n
    · simp only [run, h]
      exact run_eq m (n + 1) a b
    · simp only [run, h, if_true, List.foldl_cons]
      exact run_eq m (n + 1) _ _

lemma natdiv_bound (a b : ℕ) (hb : 0 < b) : (a : ℚ) / b ≤ ((a / b + 1 : ℕ) : ℚ) := by
  have h := Nat.lt_div_mul_add (a := a) hb
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have : (a : ℚ) < ((a / b : ℕ) : ℚ) * b + b := by exact_mod_cast h
  push_cast
  linarith

lemma gstep_ok {s : ℚ × ℚ × ℚ} {u : ℕ × ℕ} {p : ℕ} (hp : 2 ≤ p) (hs : NN s)
    (h1 : s.2.1 ≤ (u.1 : ℚ) / 2 ^ 48) (h2 : s.2.2 ≤ (u.2 : ℚ) / 2 ^ 48) :
    (f s p).2.1 ≤ ((gstep u p).1 : ℚ) / 2 ^ 48 ∧ (f s p).2.2 ≤ ((gstep u p).2 : ℚ) / 2 ^ 48 := by
  have hq := pm1_pos hp
  have hM : 0 < 3 * (p - 1) ^ 2 := by
    have : 0 < p - 1 := by omega
    positivity
  have hM' : (0 : ℚ) < ((3 * (p - 1) ^ 2 : ℕ) : ℚ) := by exact_mod_cast hM
  have cM : ((3 * (p - 1) ^ 2 : ℕ) : ℚ) = 3 * ((p : ℚ) - 1) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]; push_cast; ring
  have cN : ((3 * (p - 1) ^ 2 + 4 * (3 * p - 1) : ℕ) : ℚ) =
      3 * ((p : ℚ) - 1) ^ 2 + 4 * (3 * (p : ℚ) - 1) := by
    rw [Nat.cast_add, cM, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hX := hs.2.1
  constructor
  · simp only [f, gstep, gA, gB]
    have e := natdiv_bound (u.1 * (3 * (p - 1) ^ 2 + 4 * (3 * p - 1))) (3 * (p - 1) ^ 2) hM
    rw [Nat.cast_mul, cN, cM] at e
    have fac : 1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2) =
        (3 * ((p : ℚ) - 1) ^ 2 + 4 * (3 * (p : ℚ) - 1)) / (3 * ((p : ℚ) - 1) ^ 2) := by
      field_simp
    rw [fac]
    have hfac0 : 0 ≤ (3 * ((p : ℚ) - 1) ^ 2 + 4 * (3 * (p : ℚ) - 1)) / (3 * ((p : ℚ) - 1) ^ 2) := by
      apply div_nonneg _ (by positivity); nlinarith
    calc s.2.1 * ((3 * ((p : ℚ) - 1) ^ 2 + 4 * (3 * (p : ℚ) - 1)) / (3 * ((p : ℚ) - 1) ^ 2))
        ≤ (u.1 : ℚ) / 2 ^ 48 * ((3 * ((p : ℚ) - 1) ^ 2 + 4 * (3 * (p : ℚ) - 1)) /
            (3 * ((p : ℚ) - 1) ^ 2)) := mul_le_mul_of_nonneg_right h1 hfac0
      _ = ((u.1 : ℚ) * (3 * ((p : ℚ) - 1) ^ 2 + 4 * (3 * (p : ℚ) - 1)) /
            (3 * ((p : ℚ) - 1) ^ 2)) / 2 ^ 48 := by ring
      _ ≤ _ := by gcongr
  · simp only [f, gstep, gA, gB]
    have e := natdiv_bound (4 * u.1) (3 * (p - 1) ^ 2) hM
    rw [Nat.cast_mul, cM] at e
    push_cast at e
    have hmin : min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2)) ≤
        4 * ((u.1 : ℚ) / 2 ^ 48) / (3 * ((p : ℚ) - 1) ^ 2) := by
      refine (min_le_right _ _).trans ?_
      gcongr
    have : 4 * ((u.1 : ℚ) / 2 ^ 48) / (3 * ((p : ℚ) - 1) ^ 2) =
        (4 * (u.1 : ℚ) / (3 * ((p : ℚ) - 1) ^ 2)) / 2 ^ 48 := by ring
    push_cast
    have e2 : (4 * (u.1 : ℚ) / (3 * ((p : ℚ) - 1) ^ 2)) / 2 ^ 48 ≤
        (((4 * u.1 / (3 * (p - 1) ^ 2) : ℕ) : ℚ) + 1) / 2 ^ 48 := by gcongr
    rw [add_div, add_div]
    rw [add_div] at e2
    linarith

theorem fold_track : ∀ (l : List ℕ) (s : ℚ × ℚ × ℚ) (u : ℕ × ℕ), (∀ p ∈ l, 2 ≤ p) → NN s →
    s.2.1 ≤ (u.1 : ℚ) / 2 ^ 48 → s.2.2 ≤ (u.2 : ℚ) / 2 ^ 48 →
    (l.foldl f s).2.1 ≤ ((l.foldl gstep u).1 : ℚ) / 2 ^ 48 ∧
    (l.foldl f s).2.2 ≤ ((l.foldl gstep u).2 : ℚ) / 2 ^ 48
  | [], _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | p :: l, s, u, hl, hs, h1, h2 => by
    simp only [List.foldl_cons]
    have hp : 2 ≤ p := hl p List.mem_cons_self
    obtain ⟨g1, g2⟩ := gstep_ok hp hs h1 h2
    exact fold_track l (f s p) (gstep u p) (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (f_nn hp hs) g1 g2

theorem uP_check : (Nat.ble (run 18475 5 (2 ^ 48) 0).1 (879 * 2 ^ 48) &&
    Nat.ble (run 18475 5 (2 ^ 48) 0).2 (8129 * 2 ^ 48 / 10000)) = true := by
  decide +kernel

def uP : ℕ × ℕ := P.foldl gstep (2 ^ 48, 0)

lemma ble_and {x y z w : ℕ} (h : (Nat.ble x y && Nat.ble z w) = true) : x ≤ y ∧ z ≤ w := by
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact h

theorem uP_bound : uP.1 ≤ 879 * 2 ^ 48 ∧ uP.2 ≤ 8129 * 2 ^ 48 / 10000 := by
  have h := ble_and uP_check
  rw [run_eq] at h
  exact h

theorem sP_bound : (P.foldl f (1, 1, 0)).2.1 ≤ 879 ∧ (P.foldl f (1, 1, 0)).2.2 ≤ 8129 / 10000 := by
  have hP : ∀ p ∈ P, 2 ≤ p := by
    intro p hp
    unfold P at hp
    rw [List.mem_filter, List.mem_range'_1] at hp
    omega
  obtain ⟨g1, g2⟩ := fold_track P (1, 1, 0) (2 ^ 48, 0) hP ⟨by norm_num, by norm_num, by norm_num⟩
    (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := uP_bound
  have b1' : ((P.foldl gstep (2 ^ 48, 0)).1 : ℚ) ≤ 879 * 2 ^ 48 := by
    have := b1; unfold uP at this; exact_mod_cast this
  have b2' : ((P.foldl gstep (2 ^ 48, 0)).2 : ℚ) ≤ 8129 * 2 ^ 48 / 10000 := by
    have := b2; unfold uP at this
    have h3 : ((P.foldl gstep (2 ^ 48, 0)).2 : ℚ) ≤ ((8129 * 2 ^ 48 / 10000 : ℕ) : ℚ) := by
      exact_mod_cast this
    refine h3.trans ?_
    norm_num
  constructor
  · refine g1.trans ?_
    rw [div_le_iff₀ (by positivity)]; linarith
  · refine g2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith


/-- `A` is antitone. -/
lemma A_anti {c n : ℕ} (hc : 2 ≤ c) (hn : c ≤ n) : A n ≤ A c := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hn' : (c : ℚ) ≤ n := by exact_mod_cast hn
  have h1 : (0 : ℚ) < (c : ℚ) - 1 := by linarith
  have h2 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  unfold A
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hu : (0 : ℚ) ≤ (c : ℚ) - 1 := h1.le
  have hvu : (0 : ℚ) ≤ (n : ℚ) - c := by linarith
  nlinarith [mul_nonneg (mul_nonneg hu h2.le) hvu, mul_nonneg hvu (add_nonneg hu h2.le)]

/-- One block: entries at least `c`. -/
theorem fold_block (c : ℕ) (hc : 2 ≤ c) : ∀ (l : List ℕ) (s : ℚ × ℚ × ℚ), NN s → (∀ n ∈ l, c ≤ n) →
    (l.foldl f s).2.1 ≤ s.2.1 * (1 + A c) ^ l.length ∧
    (l.foldl f s).2.2 ≤ s.2.2 + l.length * (4 * (s.2.1 * (1 + A c) ^ l.length) / (3 * ((c : ℚ) - 1) ^ 2))
  | [], s, _, _ => by simp
  | n :: l, s, hs, hl => by
    have hn : c ≤ n := hl n List.mem_cons_self
    have hn2 : 2 ≤ n := hc.trans hn
    obtain ⟨ih1, ih2⟩ := fold_block c hc l (f s n) (f_nn hn2 hs)
      (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    simp only [List.foldl_cons, List.length_cons]
    set q := 1 + A c with hqdef
    set m := l.length
    have hq1 : 1 ≤ q := by have := A_nonneg hc; linarith
    have hX := hs.2.1
    have hcq := pm1_pos hc
    have hnq := pm1_pos hn2
    have hD : (0 : ℚ) < 3 * ((c : ℚ) - 1) ^ 2 := by positivity
    have hcn : (c : ℚ) - 1 ≤ (n : ℚ) - 1 := by
      have : (c : ℚ) ≤ n := by exact_mod_cast hn
      linarith
    have s1 : (f s n).2.1 ≤ s.2.1 * q := by
      have := A_anti hc hn
      simp only [f]
      rw [hqdef]
      unfold A at this ⊢
      exact mul_le_mul_of_nonneg_left (by linarith) hX
    have s2 : (f s n).2.2 ≤ s.2.2 + 4 * s.2.1 / (3 * ((c : ℚ) - 1) ^ 2) := by
      simp only [f]
      have : min (s.1 / ((n : ℚ) - 1)) (4 * s.2.1 / (3 * ((n : ℚ) - 1) ^ 2)) ≤
          4 * s.2.1 / (3 * ((c : ℚ) - 1) ^ 2) := by
        refine (min_le_right _ _).trans ?_
        apply div_le_div_of_nonneg_left (by linarith) hD
        gcongr
      linarith
    have hqm : 1 ≤ q ^ m := one_le_pow₀ hq1
    have hYn : 0 ≤ (f s n).2.1 := (f_nn hn2 hs).2.1
    have s1' : (f s n).2.1 * q ^ m ≤ s.2.1 * q ^ (m + 1) := by
      calc (f s n).2.1 * q ^ m ≤ s.2.1 * q * q ^ m :=
            mul_le_mul_of_nonneg_right s1 (by positivity)
        _ = s.2.1 * q ^ (m + 1) := by ring
    constructor
    · exact ih1.trans s1'
    · have hm0 : (0 : ℚ) ≤ m := by positivity
      have t1 : (m : ℚ) * (4 * ((f s n).2.1 * q ^ m) / (3 * ((c : ℚ) - 1) ^ 2)) ≤
          (m : ℚ) * (4 * (s.2.1 * q ^ (m + 1)) / (3 * ((c : ℚ) - 1) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hm0
        apply div_le_div_of_nonneg_right _ hD.le
        linarith
      have t2 : 4 * s.2.1 / (3 * ((c : ℚ) - 1) ^ 2) ≤
          4 * (s.2.1 * q ^ (m + 1)) / (3 * ((c : ℚ) - 1) ^ 2) := by
        apply div_le_div_of_nonneg_right _ hD.le
        have : s.2.1 ≤ s.2.1 * q ^ (m + 1) := le_mul_of_one_le_right hX (one_le_pow₀ hq1)
        linarith
      push_cast
      calc (l.foldl f (f s n)).2.2
          ≤ (f s n).2.2 + m * (4 * ((f s n).2.1 * q ^ m) / (3 * ((c : ℚ) - 1) ^ 2)) := ih2
        _ ≤ s.2.2 + 4 * (s.2.1 * q ^ (m + 1)) / (3 * ((c : ℚ) - 1) ^ 2) +
            m * (4 * (s.2.1 * q ^ (m + 1)) / (3 * ((c : ℚ) - 1) ^ 2)) := by linarith
        _ = s.2.2 + (m + 1) * (4 * (s.2.1 * q ^ (m + 1)) / (3 * ((c : ℚ) - 1) ^ 2)) := by ring

/- ### Blocks of the wheel `2310`. -/

def blk (k : ℕ) : List ℕ := (List.range' (k * 2310) 2310).filter (fun n => Nat.gcd n 2310 == 1)
def T (k K : ℕ) : List ℕ :=
  (List.range' (k * 2310) (K * 2310)).filter (fun n => Nat.gcd n 2310 == 1)

theorem blk_base : ((List.range 2310).filter (fun n => Nat.gcd n 2310 == 1)).length = 480 := by
  decide +kernel

theorem blk_length (k : ℕ) : (blk k).length = 480 := by
  have key : ∀ l : List ℕ, l.filter ((fun n => Nat.gcd n 2310 == 1) ∘ (k * 2310 + ·)) =
      l.filter (fun n => Nat.gcd n 2310 == 1) := fun l =>
    List.filter_congr (fun i _ => by simp)
  unfold blk
  rw [List.range'_eq_map_range, List.filter_map, List.length_map, key]
  exact blk_base

theorem T_succ (k K : ℕ) : T k (K + 1) = blk k ++ T (k + 1) K := by
  unfold T blk
  rw [← List.filter_append]
  congr 1
  rw [show (K + 1) * 2310 = 2310 + K * 2310 by ring, show (k + 1) * 2310 = k * 2310 + 2310 by ring,
    List.range'_append_1]

lemma mem_blk {k n : ℕ} (h : n ∈ blk k) : k * 2310 ≤ n := by
  unfold blk at h
  rw [List.mem_filter, List.mem_range'_1] at h
  omega

/-- The exponential estimate `(1+y)^480 ≤ 1 + t + t²/2 + 2t³/9` when `480 y ≤ t ≤ 1`. -/
lemma pow480_le (y t : ℚ) (hy : 0 ≤ y) (hyt : 480 * y ≤ t) (ht : t ≤ 1) :
    (1 + y) ^ 480 ≤ 1 + t + t ^ 2 / 2 + 2 * t ^ 3 / 9 := by
  have ht0 : 0 ≤ t := by linarith
  have key : ((1 + y : ℚ) : ℝ) ^ 480 ≤ ((1 + t + t ^ 2 / 2 + 2 * t ^ 3 / 9 : ℚ) : ℝ) := by
    push_cast
    have hy' : (0 : ℝ) ≤ y := by exact_mod_cast hy
    have ht0' : (0 : ℝ) ≤ t := by exact_mod_cast ht0
    have ht1' : (t : ℝ) ≤ 1 := by exact_mod_cast ht
    have hyt' : 480 * (y : ℝ) ≤ t := by exact_mod_cast hyt
    have e1 : 1 + (y : ℝ) ≤ Real.exp y := by linarith [Real.add_one_le_exp (y : ℝ)]
    have e2 : (1 + (y : ℝ)) ^ 480 ≤ Real.exp y ^ 480 := pow_le_pow_left₀ (by positivity) e1 480
    have e3 : Real.exp (y : ℝ) ^ 480 = Real.exp (480 * (y : ℝ)) := by
      rw [← Real.exp_nat_mul]; norm_num
    have e4 : Real.exp (480 * (y : ℝ)) ≤ Real.exp t := Real.exp_le_exp.mpr hyt'
    have e5 := Real.exp_bound (x := (t : ℝ)) (by rw [abs_of_nonneg ht0']; exact ht1') (n := 3)
      (by norm_num)
    rw [abs_of_nonneg ht0'] at e5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at e5
    norm_num at e5
    have e6 := (abs_le.mp e5).2
    calc (1 + (y : ℝ)) ^ 480 ≤ Real.exp y ^ 480 := e2
      _ = Real.exp (480 * (y : ℝ)) := e3
      _ ≤ Real.exp t := e4
      _ ≤ 1 + t + t ^ 2 / 2 + 2 * t ^ 3 / 9 := by linarith
  exact_mod_cast key

def CC : ℚ := 123 / 100000

/-- The polynomial behind the block inequality. -/
lemma blockPoly (k : ℚ) (hk : 8 ≤ k) :
    (k ^ 3 + 8314 / 10000 * k ^ 2 + (8314 / 10000) ^ 2 / 2 * k + 2 * (8314 / 10000) ^ 3 / 9) *
      (3 / 25000 * (k + 1) + 123 / 100000 * k ^ 2) ≤ 123 / 100000 * k ^ 4 * (k + 1) := by
  have hk0 : (0 : ℚ) < k := by linarith
  have h3 : 8 * k ≤ k ^ 2 := by nlinarith
  have h2 : 8 * k ^ 2 ≤ k ^ 3 := by nlinarith [pow_pos hk0 2]
  have h1 : 8 * k ^ 3 ≤ k ^ 4 := by nlinarith [pow_pos hk0 3]
  linarith

/-- The block inequality, for every `k ≥ 8`. -/
theorem blockQ (k : ℕ) (hk : 8 ≤ k) :
    480 * (4 * (1 + A (k * 2310)) ^ 480 / (3 * (((k * 2310 : ℕ) : ℚ) - 1) ^ 2)) +
      (1 + A (k * 2310)) ^ 480 * CC / ((k : ℚ) + 1) ≤ CC / k := by
  have hk' : (8 : ℚ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℚ) < k := by linarith
  have hk2 : 8 * (k : ℚ) ≤ k ^ 2 := by nlinarith
  have hc : (((k * 2310 : ℕ) : ℚ)) = 2310 * k := by push_cast; ring
  have hy0 : 0 ≤ A (k * 2310) := A_nonneg (by omega)
  have hyc : A (k * 2310) = 4 * (3 * (2310 * (k : ℚ)) - 1) / (3 * (2310 * (k : ℚ) - 1) ^ 2) := by
    unfold A; rw [hc]
  have hc1 : (0 : ℚ) < 2310 * (k : ℚ) - 1 := by linarith
  have hy : 480 * A (k * 2310) ≤ (8314 / 10000 : ℚ) / k := by
    rw [hyc, mul_div_assoc', div_le_div_iff₀ (by positivity) hkpos]
    nlinarith [hk2]
  have hαk : (8314 / 10000 : ℚ) / k ≤ 1 := by rw [div_le_one hkpos]; linarith
  have hE := pow480_le _ _ hy0 hy hαk
  rw [hc]
  generalize hEdef : (1 + A (k * 2310)) ^ 480 = E at hE ⊢
  have hE0 : 0 ≤ E := by rw [← hEdef]; positivity
  clear hEdef
  have hβ : 480 * (4 / (3 * (2310 * (k : ℚ) - 1) ^ 2)) ≤ (3 / 25000 : ℚ) / k ^ 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hk2]
  have step1 : 480 * (4 * E / (3 * (2310 * (k : ℚ) - 1) ^ 2)) + E * CC / ((k : ℚ) + 1) =
      E * (480 * (4 / (3 * (2310 * (k : ℚ) - 1) ^ 2)) + CC / ((k : ℚ) + 1)) := by ring
  rw [step1]
  have hCC : (0 : ℚ) ≤ CC := by unfold CC; norm_num
  have hk1 : (0 : ℚ) < k + 1 := by linarith
  calc E * (480 * (4 / (3 * (2310 * (k : ℚ) - 1) ^ 2)) + CC / ((k : ℚ) + 1))
      ≤ (1 + (8314 / 10000 : ℚ) / k + ((8314 / 10000 : ℚ) / k) ^ 2 / 2 +
          2 * ((8314 / 10000 : ℚ) / k) ^ 3 / 9) * ((3 / 25000 : ℚ) / k ^ 2 + CC / ((k : ℚ) + 1)) := by
        apply mul_le_mul hE (by linarith) (by positivity) (by positivity)
    _ = ((k : ℚ) ^ 3 + 8314 / 10000 * k ^ 2 + (8314 / 10000) ^ 2 / 2 * k + 2 * (8314 / 10000) ^ 3 / 9) *
          (3 / 25000 * (k + 1) + 123 / 100000 * k ^ 2) / (k ^ 5 * (k + 1)) := by
        unfold CC
        field_simp
    _ ≤ CC / k := by
        unfold CC
        rw [div_le_div_iff₀ (by positivity) hkpos]
        have := mul_le_mul_of_nonneg_right (blockPoly k hk') hkpos.le
        linarith

/- ### The tail: the potential `η + S₂ · C / k` does not increase across blocks. -/

theorem tail : ∀ (K k : ℕ) (s : ℚ × ℚ × ℚ) (B : ℚ), 8 ≤ k → NN s →
    s.2.2 + s.2.1 * CC / k ≤ B → ((T k K).foldl f s).2.2 ≤ B
  | 0, k, s, B, _, hs, h => by
    have h0 : T k 0 = [] := by simp [T]
    rw [h0, List.foldl_nil]
    have hX := hs.2.1
    have : 0 ≤ s.2.1 * CC / k := by unfold CC; positivity
    linarith
  | K + 1, k, s, B, hk, hs, h => by
    rw [T_succ, List.foldl_append]
    have hc : 2 ≤ k * 2310 := by omega
    have hl : ∀ n ∈ blk k, k * 2310 ≤ n := fun n hn => mem_blk hn
    have hl2 : ∀ n ∈ blk k, 2 ≤ n := fun n hn => le_trans hc (mem_blk hn)
    obtain ⟨b1, b2⟩ := fold_block (k * 2310) hc (blk k) s hs hl
    rw [blk_length] at b1 b2
    simp only [Nat.cast_ofNat] at b2
    have hs' : NN ((blk k).foldl f s) := fold_nn _ _ hl2 hs
    apply tail K (k + 1) _ B (by omega) hs'
    have Q := blockQ k hk
    have hX := hs.2.1
    have hCC : (0 : ℚ) ≤ CC := by unfold CC; norm_num
    have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    rw [show (((k + 1 : ℕ)) : ℚ) = (k : ℚ) + 1 by push_cast; ring]
    generalize hEd : (1 + A (k * 2310)) ^ 480 = E at b1 b2 Q
    generalize hDd : (3 * (((k * 2310 : ℕ) : ℚ) - 1) ^ 2) = D at b2 Q
    clear hEd hDd
    have e1 : ((blk k).foldl f s).2.1 * CC / ((k : ℚ) + 1) ≤ s.2.1 * E * CC / ((k : ℚ) + 1) := by
      apply div_le_div_of_nonneg_right _ hk1.le
      exact mul_le_mul_of_nonneg_right b1 hCC
    have e2 := mul_le_mul_of_nonneg_left Q hX
    have e3 : (480 : ℚ) * (4 * (s.2.1 * E) / D) + s.2.1 * E * CC / ((k : ℚ) + 1) =
        s.2.1 * (480 * (4 * E / D) + E * CC / ((k : ℚ) + 1)) := by ring
    have e4 : s.2.1 * (CC / k) = s.2.1 * CC / k := by ring
    linarith

theorem P_pairwise : P.Pairwise (· < ·) := (List.pairwise_lt_range' (s := 5) (n := 18475)).filter _

theorem T_pairwise (k K : ℕ) : (T k K).Pairwise (· < ·) :=
  (List.pairwise_lt_range' (s := k * 2310) (n := K * 2310)).filter _

theorem H2_main (ps : List ℕ) (hs : ps.Pairwise (· < ·)) (hp : ∀ p ∈ ps, p.Prime ∧ 5 ≤ p) :
    (ps.foldl f (1, 1, 0)).2.2 < 1 := by
  have hsub : ps.Sublist (P ++ T 8 (ps.sum + 1)) := by
    have hnd : ps.Nodup := hs.imp ne_of_lt
    have hsubset : ps ⊆ P ++ T 8 (ps.sum + 1) := by
      intro p hpm
      obtain ⟨hpr, h5⟩ := hp p hpm
      have hle : p ≤ ps.sum := List.le_sum_of_mem hpm
      rw [List.mem_append]
      by_cases hlt : p < 18480
      · left
        unfold P
        rw [List.mem_filter, List.mem_range'_1]
        exact ⟨⟨h5, by omega⟩, isP_of_prime hpr⟩
      · right
        unfold T
        rw [List.mem_filter, List.mem_range'_1]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hcop : Nat.Coprime p 2310 := by
          rw [Nat.Prime.coprime_iff_not_dvd hpr]
          intro hd
          have := Nat.le_of_dvd (by norm_num) hd
          omega
        simpa [Nat.Coprime] using hcop
    have hsp : ps.Subperm (P ++ T 8 (ps.sum + 1)) := List.subperm_of_subset hnd hsubset
    have hL : (P ++ T 8 (ps.sum + 1)).Pairwise (· < ·) := by
      rw [List.pairwise_append]
      refine ⟨P_pairwise, T_pairwise 8 _, ?_⟩
      intro a ha b hb
      unfold P at ha
      unfold T at hb
      rw [List.mem_filter, List.mem_range'_1] at ha hb
      omega
    exact List.sublist_of_subperm_of_pairwise hsp hs hL
  have hL2 : ∀ p ∈ P ++ T 8 (ps.sum + 1), 2 ≤ p := by
    intro p hpm
    rw [List.mem_append] at hpm
    rcases hpm with hpm | hpm
    · unfold P at hpm
      rw [List.mem_filter, List.mem_range'_1] at hpm
      omega
    · unfold T at hpm
      rw [List.mem_filter, List.mem_range'_1] at hpm
      omega
  have hnn0 : NN ((1, 1, 0) : ℚ × ℚ × ℚ) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hmono := fold_sublist hsub hL2 (1, 1, 0) (1, 1, 0) hnn0 ⟨le_rfl, le_rfl, le_rfl⟩
  rw [List.foldl_append] at hmono
  have hP2 : ∀ p ∈ P, 2 ≤ p := fun p hpm => hL2 p (List.mem_append_left _ hpm)
  have hnnP : NN (P.foldl f (1, 1, 0)) := fold_nn _ _ hP2 hnn0
  obtain ⟨hb1, hb2⟩ := sP_bound
  have hCC : (0 : ℚ) ≤ CC := by unfold CC; norm_num
  have ht := tail (ps.sum + 1) 8 (P.foldl f (1, 1, 0)) (8129 / 10000 + 879 * CC / 8) le_rfl hnnP (by
    have : (P.foldl f (1, 1, 0)).2.1 * CC / ((8 : ℕ) : ℚ) ≤ 879 * CC / 8 := by
      push_cast
      gcongr
    linarith)
  calc (ps.foldl f (1, 1, 0)).2.2 ≤ _ := hmono.2.2
    _ ≤ 8129 / 10000 + 879 * CC / 8 := ht
    _ < 1 := by unfold CC; norm_num

end E7H2

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R1_H1_R1_H2_R1.H2 :=
  fun ps hs hp => E7H2.H2_main ps hs hp
