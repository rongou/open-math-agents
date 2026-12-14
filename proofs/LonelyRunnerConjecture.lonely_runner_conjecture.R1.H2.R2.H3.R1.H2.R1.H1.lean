import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1_H2_R1.H1 states the same proposition as OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H1_R1.H1,
-- solved in proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H1.lean (LTS 948a6e5). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/948a6e5bd7c76449aa13ed92ceacd71ab1ff1084/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H1.lean (via LTS Wiki)

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H1.R1.H1:
-- Six and seven lonely runners (k = 5 and k = 6) on the bounded prime-filtered regime.
-- Credit: @OjusSinghal (k = 6 Barajas-Serra 2008 formalization & integration)
--         @Pampasgras (k = 5 prime-sieve proof from R1.H2.R1.H1)

/-!
# Six and Seven Lonely Runners (`k = 5` and `k = 6`)

- Part 1 (`LRC5`): `k = 5` (six runners) via the 11-prime bitmask sieve and AM-GM bound
  (from `proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H1.lean` by `@Pampasgras`).
- Part 2 (`BarajasSerra7`): `k = 6` (seven runners) via Barajas and Serra (2008),
  *The lonely runner with seven runners*, Electron. J. Combin. 15, #R48:
  1. Core `7`-adic prime-filtering engine modulo `N = 7^(m + 1)`.
  2. Section 5: `|D_7(0)| <= 4` (`m >= 1`) using `Lambda` and `Lambda_0`.
  3. Section 7: `|D_7(0)| = 5, m = 1` via finite verification modulo `49` and `98`.
  4. Section 6: `|D_7(0)| = 5, m >= 2` via `7`-adic compression and prime filtering.
-/

namespace LRC5

/-- `x mod N` lies in `[N/6, 5N/6]`. -/
def g (N x : ℕ) : Bool := Nat.ble N (6 * (x % N)) && Nat.ble (6 * (x % N)) (5 * N)

/-- Evaluate `x` before continuing (keeps the kernel computation shared). -/
def ε0 {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | m + 1 => f (m + 1)

theorem κ6 {α : Type} (x : ℕ) (f : ℕ → α) : ε0 x f = f x := by
  cases x <;> rfl

/-- Bitmask of `{j < n | f j}`. -/
def mk (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => mk f n ||| (bif f n then 2 ^ n else 0)

theorem ψ8 (f : ℕ → Bool) (n s : ℕ) (h : (mk f n).testBit s = true) : s < n ∧ f s = true := by
  induction n with
  | zero => simp [mk] at h
  | succ n ih =>
    rw [mk, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨Nat.lt_succ_of_lt (ih h).1, (ih h).2⟩
    · cases hf : f n with
      | false => simp [hf] at h
      | true =>
        simp only [hf, cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
        subst h
        exact ⟨Nat.lt_succ_self _, hf⟩

/-- Table with one `W`-bit row per residue `r < n`: bit `s` of row `r` says `g N (s * r)`. -/
def ψ0 (N W : ℕ) (need : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc =>
    ε0 (bif need n then acc ||| (mk (fun s => g N (s * n)) W <<< (W * n)) else acc)
      (ψ0 N W need n)

def η3 (T W r : ℕ) : ℕ := (T >>> (W * r)) % 2 ^ W

def ψ1 (N W T : ℕ) : Prop := ∀ i, T.testBit i = true → g N ((i % W) * (i / W)) = true

theorem ρ8 (N W : ℕ) : ψ1 N W 0 := by
  intro i hi
  simp at hi

theorem υ0 (N W : ℕ) (need : ℕ → Bool) (hW : 0 < W) (n acc : ℕ) (h : ψ1 N W acc) :
    ψ1 N W (ψ0 N W need n acc) := by
  induction n generalizing acc with
  | zero => simpa [ψ0] using h
  | succ n ih =>
    rw [ψ0, κ6]
    apply ih
    cases need n with
    | false => simpa using h
    | true =>
      intro i hi
      simp only [cond_true, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at hi
      rcases hi with hi | ⟨hge, hi⟩
      · exact h i hi
      · obtain ⟨hlt, hg⟩ := ψ8 _ _ _ hi
        obtain ⟨s, rfl⟩ : ∃ s, i = W * n + s := ⟨i - W * n, by omega⟩
        rw [Nat.add_sub_cancel_left] at hlt hg
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_add_div hW, Nat.div_eq_of_lt hlt,
          Nat.add_zero]
        exact hg

theorem ν9 {N W T : ℕ} (hT : ψ1 N W T) (hW : 0 < W) {r s : ℕ}
    (h : (η3 T W r).testBit s = true) : g N (s * r) = true := by
  rw [η3, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight] at h
  have := hT _ h.2
  rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt h.1, Nat.mul_add_div hW, Nat.div_eq_of_lt h.1,
    Nat.add_zero] at this

def G (N s a b c d e : ℕ) : Prop :=
  g N (s * a) = true ∧ g N (s * b) = true ∧ g N (s * c) = true ∧ g N (s * d) = true ∧
    g N (s * e) = true

theorem Γ8 {N W T : ℕ} (hT : ψ1 N W T) (hW : 0 < W) {a b c d e : ℕ}
    (h : Nat.ble 1 (η3 T W a &&& η3 T W b &&& η3 T W c &&& η3 T W d &&& η3 T W e) = true) :
    ∃ s, G N s a b c d e := by
  have hne : η3 T W a &&& η3 T W b &&& η3 T W c &&& η3 T W d &&& η3 T W e ≠ 0 := by
    have := Nat.le_of_ble_eq_true h
    omega
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  simp only [Nat.testBit_and, Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, he⟩ := hs
  exact ⟨s, ν9 hT hW ha, ν9 hT hW hb, ν9 hT hW hc, ν9 hT hW hd,
    ν9 hT hW he⟩

def κ7 : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && κ7 n f

theorem ε6 {n : ℕ} {f : ℕ → Bool} (h : κ7 n f = true) (x : ℕ) (hx : x < n) :
    f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [κ7, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h1 | h1
    · exact ih h.2 h1
    · rw [h1]
      exact h.1

def κ1 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _ => true
  | n + 1, lo, f => Nat.blt n lo || (f n && κ1 n lo f)

theorem η0 {n lo : ℕ} {f : ℕ → Bool} (h : κ1 n lo f = true) (x : ℕ) (hlo : lo ≤ x)
    (hx : x < n) : f x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [κ1, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · rw [Nat.blt_eq] at h
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h1 | h1
      · exact ih h.2 h1
      · rw [h1]
        exact h.1

def c2 (a b c d e : ℕ) : Bool := Nat.ble 2 (a % 2 + b % 2 + c % 2 + d % 2 + e % 2)

def c3 (a b c d e : ℕ) : Bool :=
  Nat.ble 2 ((a % 3 + 1) / 2 + (b % 3 + 1) / 2 + (c % 3 + 1) / 2 + (d % 3 + 1) / 2 + (e % 3 + 1) / 2)

def υ9 (p W T a b c d e : ℕ) : Bool :=
  κ7 3 fun i => ε0 (η3 T W (a + 2 * (p * i))) fun m0 =>
  κ7 3 fun j => ε0 (m0 &&& η3 T W (b + 2 * (p * j))) fun m1 =>
  κ7 3 fun k => ε0 (m1 &&& η3 T W (c + 2 * (p * k))) fun m2 =>
  κ7 3 fun l => ε0 (m2 &&& η3 T W (d + 2 * (p * l))) fun m3 =>
  κ7 3 fun m => Nat.ble 1 (m3 &&& η3 T W (e + 2 * (p * m)))
    || !(c3 (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l)) (e + 2 * (p * m)))

def Γ0 (p W2 T2 W6 T6 a b c d e : ℕ) : Bool :=
  κ7 2 fun i => ε0 (η3 T2 W2 (a + p * i)) fun m0 =>
  κ7 2 fun j => ε0 (m0 &&& η3 T2 W2 (b + p * j)) fun m1 =>
  κ7 2 fun k => ε0 (m1 &&& η3 T2 W2 (c + p * k)) fun m2 =>
  κ7 2 fun l => ε0 (m2 &&& η3 T2 W2 (d + p * l)) fun m3 =>
  κ7 2 fun m => Nat.ble 1 (m3 &&& η3 T2 W2 (e + p * m))
    || !(c2 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m))
    || υ9 p W6 T6 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m)

def ν3 (p h : ℕ) : Bool :=
  ε0 (ψ0 p (h + 1) (fun _ => true) (h + 1) 0) fun T1 =>
  ε0 (ψ0 (2 * p) (p + 1) (fun _ => true) (2 * p) 0) fun T2 =>
  ε0 (ψ0 (6 * p) (3 * p + 1) (fun r => Nat.ble (r % p) h) (6 * p) 0) fun T6 =>
  ε0 (η3 T1 (h + 1) 1) fun m0 =>
  κ1 (h + 1) 1 fun a1 => ε0 (m0 &&& η3 T1 (h + 1) a1) fun m1 =>
  κ1 (h + 1) a1 fun a2 => ε0 (m1 &&& η3 T1 (h + 1) a2) fun m2 =>
  κ1 (h + 1) a2 fun a3 => ε0 (m2 &&& η3 T1 (h + 1) a3) fun m3 =>
  κ1 (h + 1) a3 fun a4 => Nat.ble 1 (m3 &&& η3 T1 (h + 1) a4)
    || Γ0 p (p + 1) T2 (3 * p + 1) T6 1 a1 a2 a3 a4

theorem ψ6 {p W T a b c d e : ℕ} (hT : ψ1 (6 * p) W T) (hW : 0 < W)
    (h : υ9 p W T a b c d e = true) (i j k l m : ℕ) (hi : i < 3) (hj : j < 3) (hk : k < 3)
    (hl : l < 3) (hm : m < 3)
    (hc : c3 (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l))
      (e + 2 * (p * m)) = true) :
    ∃ s, G (6 * p) s (a + 2 * (p * i)) (b + 2 * (p * j)) (c + 2 * (p * k)) (d + 2 * (p * l))
      (e + 2 * (p * m)) := by
  simp only [υ9, κ6] at h
  have h1 := ε6 (ε6 (ε6 (ε6 (ε6 h i hi) j hj) k hk) l hl) m hm
  simp only [hc, Bool.not_true, Bool.or_false] at h1
  exact Γ8 hT hW h1

theorem ψ7 {p W2 T2 W6 T6 a b c d e : ℕ} (h2 : ψ1 (2 * p) W2 T2) (hW2 : 0 < W2)
    (h : Γ0 p W2 T2 W6 T6 a b c d e = true) (i j k l m : ℕ) (hi : i < 2) (hj : j < 2)
    (hk : k < 2) (hl : l < 2) (hm : m < 2)
    (hc : c2 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m) = true) :
    (∃ s, G (2 * p) s (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m)) ∨
      υ9 p W6 T6 (a + p * i) (b + p * j) (c + p * k) (d + p * l) (e + p * m) = true := by
  simp only [Γ0, κ6] at h
  have h1 := ε6 (ε6 (ε6 (ε6 (ε6 h i hi) j hj) k hk) l hl) m hm
  simp only [hc, Bool.not_true, Bool.or_false, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact Or.inl (Γ8 h2 hW2 h1)
  · exact Or.inr h1

theorem Δ3 {p h : ℕ} (hc : ν3 p h = true) (hp : 0 < p) (a1 a2 a3 a4 : ℕ) (h1 : 1 ≤ a1)
    (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) (h4 : a4 ≤ h)
    (e0 e1 e2 e3 e4 : ℕ) (he0 : e0 < 2) (he1 : e1 < 2) (he2 : e2 < 2) (he3 : e3 < 2) (he4 : e4 < 2)
    (c0 c1 c2' c3' c4 : ℕ) (hc0 : c0 < 3) (hc1 : c1 < 3) (hc2 : c2' < 3) (hc3 : c3' < 3)
    (hc4 : c4 < 3)
    (hpar : c2 (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4) = true)
    (htri : c3 (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1)) (a2 + p * e2 + 2 * (p * c2'))
      (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4)) = true) :
    (∃ s, G p s 1 a1 a2 a3 a4) ∨
    (∃ s, G (2 * p) s (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4)) ∨
    (∃ s, G (6 * p) s (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1))
      (a2 + p * e2 + 2 * (p * c2')) (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4))) := by
  simp only [ν3, κ6] at hc
  have h5 := η0 (η0 (η0 (η0 hc a1 h1 (by omega)) a2 h12 (by omega))
    a3 h23 (by omega)) a4 h34 (by omega)
  rw [Bool.or_eq_true] at h5
  rcases h5 with h5 | h5
  · exact Or.inl (Γ8 (υ0 _ _ _ (by omega) _ _ (ρ8 _ _)) (by omega) h5)
  · rcases ψ7 (υ0 _ _ _ (by omega) _ _ (ρ8 _ _)) (by omega) h5 e0 e1 e2 e3 e4
      he0 he1 he2 he3 he4 hpar with h6 | h6
    · exact Or.inr (Or.inl h6)
    · exact Or.inr (Or.inr (ψ6 (υ0 _ _ _ (by omega) _ _ (ρ8 _ _)) (by omega) h6
        c0 c1 c2' c3' c4 hc0 hc1 hc2 hc3 hc4 htri))

/-- The runner with speed `z` is at distance at least `1/6` from the origin at time `t`. -/
def ξ4 (t : ℝ) (z : ℤ) : Prop := (1 : ℝ) / 6 ≤ dist ((t * (z : ℝ) : ℝ) : UnitAddCircle) 0

theorem Δ4 (x : ℝ) (n : ℤ) (f : ℝ) (hx : x = n + f) (h1 : 1 / 6 ≤ f) (h2 : f ≤ 5 / 6) :
    (1 : ℝ) / 6 ≤ dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq, hx]
  generalize round ((n : ℝ) + f) = m
  rcases le_or_gt (m - n) 0 with h | h
  · have h' : ((m : ℝ) - n) ≤ 0 := by exact_mod_cast h
    rw [le_abs]
    left
    linarith
  · have h0 : (1 : ℤ) ≤ m - n := h
    have h' : (1 : ℝ) ≤ (m : ℝ) - n := by exact_mod_cast h0
    rw [le_abs]
    right
    linarith

theorem δ8 {N s r : ℕ} {z k : ℤ} (hN : 0 < N) (hz : z = (r : ℤ) + (N : ℤ) * k)
    (hg : g N (s * r) = true) : ξ4 ((s : ℝ) / N) z := by
  rw [g, Bool.and_eq_true] at hg
  have h1 : N ≤ 6 * (s * r % N) := Nat.le_of_ble_eq_true hg.1
  have h2 : 6 * (s * r % N) ≤ 5 * N := Nat.le_of_ble_eq_true hg.2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hdm : ((s : ℝ) * r) = (N : ℝ) * ((s * r / N : ℕ) : ℝ) + ((s * r % N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (s * r) N).symm
  have h1' : (N : ℝ) ≤ 6 * ((s * r % N : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : 6 * ((s * r % N : ℕ) : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast h2
  unfold ξ4
  refine Δ4 _ (((s * r / N : ℕ) : ℤ) + s * k) (((s * r % N : ℕ) : ℝ) / N) ?_ ?_ ?_
  · rw [hz]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    field_simp
    linear_combination hdm
  · rw [le_div_iff₀ hN']
    linarith
  · rw [div_le_iff₀ hN']
    linarith

theorem ο6 (p : ℕ) (hp : 0 < p) (y : ℤ) :
    ∃ (a e c : ℕ) (k1 k2 k3 : ℤ), (a : ℤ) = y % p ∧ e < 2 ∧ c < 3 ∧
      y = (a : ℤ) + (p : ℤ) * k1 ∧
      y = ((a + p * e : ℕ) : ℤ) + 2 * ((p : ℤ) * k2) ∧
      y = ((a + p * e + 2 * (p * c) : ℕ) : ℤ) + 6 * ((p : ℤ) * k3) := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hy : y = y % p + p * (y / p) := (Int.emod_add_mul_ediv y p).symm
  have hm2 : y / p = y / p % 2 + 2 * (y / p / 2) := (Int.emod_add_mul_ediv _ 2).symm
  have hm3 : y / p / 2 = y / p / 2 % 3 + 3 * (y / p / 2 / 3) := (Int.emod_add_mul_ediv _ 3).symm
  have ha : ((y % p).toNat : ℤ) = y % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp')
  have he : ((y / p % 2).toNat : ℤ) = y / p % 2 := Int.toNat_of_nonneg (by omega)
  have hc : ((y / p / 2 % 3).toNat : ℤ) = y / p / 2 % 3 := Int.toNat_of_nonneg (by omega)
  refine ⟨(y % p).toNat, (y / p % 2).toNat, (y / p / 2 % 3).toNat, y / p, y / p / 2, y / p / 2 / 3,
    ha, by omega, by omega, ?_, ?_, ?_⟩
  · rw [ha]
    exact hy
  · push_cast
    rw [ha, he]
    linear_combination hy + (p : ℤ) * hm2
  · push_cast
    rw [ha, he, hc]
    linear_combination hy + (p : ℤ) * hm2 + 2 * (p : ℤ) * hm3

theorem Θ8 {p h : ℕ} (hc : ν3 p h = true) (hp : 0 < p) (y0 y1 y2 y3 y4 : ℤ)
    (h0 : y0 % p = 1) (h1 : 1 ≤ y1 % p) (h12 : y1 % p ≤ y2 % p) (h23 : y2 % p ≤ y3 % p)
    (h34 : y3 % p ≤ y4 % p) (h4 : y4 % p ≤ h)
    (hE : 2 ≤ y0 % 2 + y1 % 2 + y2 % 2 + y3 % 2 + y4 % 2)
    (hT : 2 ≤ (y0 % 3 + 1) / 2 + (y1 % 3 + 1) / 2 + (y2 % 3 + 1) / 2 + (y3 % 3 + 1) / 2
      + (y4 % 3 + 1) / 2) :
    ∃ t : ℝ, 0 ≤ t ∧ ξ4 t y0 ∧ ξ4 t y1 ∧ ξ4 t y2 ∧ ξ4 t y3 ∧ ξ4 t y4 := by
  obtain ⟨a0, e0, c0, k0, l0, n0, ha0, he0, hc0, hA0, hB0, hC0⟩ := ο6 p hp y0
  obtain ⟨a1, e1, c1, k1, l1, n1, ha1, he1, hc1, hA1, hB1, hC1⟩ := ο6 p hp y1
  obtain ⟨a2, e2, c2', k2, l2, n2, ha2, he2, hc2, hA2, hB2, hC2⟩ := ο6 p hp y2
  obtain ⟨a3, e3, c3', k3, l3, n3, ha3, he3, hc3, hA3, hB3, hC3⟩ := ο6 p hp y3
  obtain ⟨a4, e4, c4, k4, l4, n4, ha4, he4, hc4, hA4, hB4, hC4⟩ := ο6 p hp y4
  have ha0' : a0 = 1 := by omega
  subst ha0'
  have hpar : c2 (1 + p * e0) (a1 + p * e1) (a2 + p * e2) (a3 + p * e3) (a4 + p * e4) = true := by
    apply Nat.ble_eq_true_of_le
    omega
  have htri : c3 (1 + p * e0 + 2 * (p * c0)) (a1 + p * e1 + 2 * (p * c1))
      (a2 + p * e2 + 2 * (p * c2')) (a3 + p * e3 + 2 * (p * c3')) (a4 + p * e4 + 2 * (p * c4))
      = true := by
    apply Nat.ble_eq_true_of_le
    omega
  have hp2 : 0 < 2 * p := by omega
  have hp6 : 0 < 6 * p := by omega
  rcases Δ3 hc hp a1 a2 a3 a4 (by omega) (by omega) (by omega) (by omega) (by omega)
      e0 e1 e2 e3 e4 he0 he1 he2 he3 he4 c0 c1 c2' c3' c4 hc0 hc1 hc2 hc3 hc4 hpar htri with
    ⟨s, g0, g1, g2, g3, g4⟩ | ⟨s, g0, g1, g2, g3, g4⟩ | ⟨s, g0, g1, g2, g3, g4⟩
  · exact ⟨(s : ℝ) / p, by positivity, δ8 hp hA0 g0, δ8 hp hA1 g1, δ8 hp hA2 g2,
      δ8 hp hA3 g3, δ8 hp hA4 g4⟩
  · exact ⟨(s : ℝ) / (2 * p : ℕ), by positivity,
      δ8 (k := l0) hp2 (by rw [hB0]; push_cast; ring) g0, δ8 (k := l1) hp2 (by rw [hB1]; push_cast; ring) g1,
      δ8 (k := l2) hp2 (by rw [hB2]; push_cast; ring) g2, δ8 (k := l3) hp2 (by rw [hB3]; push_cast; ring) g3,
      δ8 (k := l4) hp2 (by rw [hB4]; push_cast; ring) g4⟩
  · exact ⟨(s : ℝ) / (6 * p : ℕ), by positivity,
      δ8 (k := n0) hp6 (by rw [hC0]; push_cast; ring) g0, δ8 (k := n1) hp6 (by rw [hC1]; push_cast; ring) g1,
      δ8 (k := n2) hp6 (by rw [hC2]; push_cast; ring) g2, δ8 (k := n3) hp6 (by rw [hC3]; push_cast; ring) g3,
      δ8 (k := n4) hp6 (by rw [hC4]; push_cast; ring) g4⟩

theorem Γ1 {p h : ℕ} (hc : ν3 p h = true) (hp : p.Prime) (hh : p = 2 * h + 1) (h5 : 5 ≤ p)
    (w : Fin 5 → ℕ) (hE : 2 ≤ ∑ i, (w i : ℤ) % 2) (hT : 2 ≤ ∑ i, ((w i : ℤ) % 3 + 1) / 2)
    (hnd : ∀ i, ¬ p ∣ w i) : ∃ t : ℝ, 0 ≤ t ∧ ∀ i, ξ4 t (w i) := by
  have hp0 : 0 < p := hp.pos
  have hco6 : Nat.Coprime 6 p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p <;> omega
  have hcow : Nat.Coprime (w 0) p :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 (hnd 0))
  obtain ⟨v, -, hv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcow hp.one_lt
  obtain ⟨u, hu6, hup⟩ := Nat.chineseRemainder hco6 1 v
  have hu6' : u % 6 = 1 := hu6
  have hu0 : u * w 0 % p = 1 := by
    have h1 := hup.mul_right (w 0)
    rw [Nat.ModEq] at h1
    rw [h1, Nat.mul_comm]
    exact hv
  have hpu : ¬ p ∣ u := by
    intro hd
    have h1 : p ∣ u * w 0 := Dvd.dvd.mul_right hd _
    rw [Nat.dvd_iff_mod_eq_zero] at h1
    omega
  have hpuw : ∀ i, ¬ p ∣ u * w i := fun i hd => (hp.dvd_mul.1 hd).elim hpu (hnd i)
  obtain ⟨u', hu'⟩ : ∃ u', u = 6 * u' + 1 := ⟨u / 6, by omega⟩
  let z : Fin 5 → ℤ := fun i =>
    if u * w i % p ≤ h then ((u * w i : ℕ) : ℤ) else -((u * w i : ℕ) : ℤ)
  have hz : ∀ i, 1 ≤ z i % p ∧ z i % p ≤ h ∧ z i % 2 = (w i : ℤ) % 2 ∧
      (z i % 3 + 1) / 2 = ((w i : ℤ) % 3 + 1) / 2 ∧ ∀ t : ℝ, ξ4 t (z i) → ξ4 (t * u) (w i) := by
    intro i
    have hr0 : u * w i % p ≠ 0 := fun h0 => hpuw i (Nat.dvd_of_mod_eq_zero h0)
    have hrlt : u * w i % p < p := Nat.mod_lt _ hp0
    have hx : u * w i = 6 * (u' * w i) + w i := by
      rw [hu']
      ring
    have hdm : ((u * w i : ℕ) : ℤ) = (p : ℤ) * ((u * w i / p : ℕ) : ℤ) + ((u * w i % p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (u * w i) p).symm
    obtain ⟨r, hr⟩ : ∃ r, r = u * w i % p := ⟨_, rfl⟩
    rw [← hr] at hr0 hrlt hdm
    by_cases hle : u * w i % p ≤ h
    · have hzi : z i = ((u * w i : ℕ) : ℤ) := if_pos hle
      rw [← hr] at hle
      have hmod : z i % p = (r : ℤ) := by
        rw [hzi, hdm, Int.add_comm, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      intro t ht
      unfold ξ4 at ht ⊢
      have h1 : t * ((z i : ℤ) : ℝ) = t * u * (((w i : ℕ) : ℤ) : ℝ) := by
        rw [hzi]
        push_cast
        ring
      rwa [h1] at ht
    · have hzi : z i = -((u * w i : ℕ) : ℤ) := if_neg hle
      rw [← hr] at hle
      have hmod : z i % p = (p : ℤ) - (r : ℤ) := by
        have h1 : z i = ((p : ℤ) - (r : ℤ)) + (p : ℤ) * (-((u * w i / p : ℕ) : ℤ) - 1) := by
          rw [hzi, hdm]
          ring
        rw [h1, Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      have h3 : (z i % 3 + 1) / 2 = ((w i : ℤ) % 3 + 1) / 2 := by
        rcases (by omega : (w i : ℤ) % 3 = 0 ∨ (w i : ℤ) % 3 = 1 ∨ (w i : ℤ) % 3 = 2) with
          h3 | h3 | h3 <;> omega
      refine ⟨by omega, by omega, by omega, h3, ?_⟩
      intro t ht
      unfold ξ4 at ht ⊢
      have h1 : t * ((z i : ℤ) : ℝ) = -(t * u * (((w i : ℕ) : ℤ) : ℝ)) := by
        rw [hzi]
        push_cast
        ring
      rw [h1, AddCircle.coe_neg, dist_zero_right, norm_neg, ← dist_zero_right] at ht
      exact ht
  let σ := Tuple.sort (fun i => z i % (p : ℤ))
  have hmono : Monotone ((fun i => z i % (p : ℤ)) ∘ σ) := Tuple.monotone_sort _
  have hle0 : u * w 0 % p ≤ h := by omega
  have hz0 : z 0 % p = 1 := by
    have hzi : z 0 = ((u * w 0 : ℕ) : ℤ) := if_pos hle0
    rw [hzi, ← Int.natCast_mod, hu0]
    rfl
  have hy0 : z (σ 0) % p = 1 := by
    have h1 := (hz (σ 0)).1
    have h2 : z (σ 0) % p ≤ z (σ (σ.symm 0)) % p := hmono (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, hz0] at h2
    omega
  have hE' : 2 ≤ z (σ 0) % 2 + z (σ 1) % 2 + z (σ 2) % 2 + z (σ 3) % 2 + z (σ 4) % 2 := by
    have h1 : ∑ i, z (σ i) % 2 = ∑ i, (w i : ℤ) % 2 := by
      rw [Equiv.sum_comp σ (fun i => z i % 2)]
      exact Finset.sum_congr rfl (fun i _ => (hz i).2.2.1)
    rw [Fin.sum_univ_five] at h1
    omega
  have hT' : 2 ≤ (z (σ 0) % 3 + 1) / 2 + (z (σ 1) % 3 + 1) / 2 + (z (σ 2) % 3 + 1) / 2
      + (z (σ 3) % 3 + 1) / 2 + (z (σ 4) % 3 + 1) / 2 := by
    have h1 : ∑ i, (z (σ i) % 3 + 1) / 2 = ∑ i, ((w i : ℤ) % 3 + 1) / 2 := by
      rw [Equiv.sum_comp σ (fun i => (z i % 3 + 1) / 2)]
      exact Finset.sum_congr rfl (fun i _ => (hz i).2.2.2.1)
    rw [Fin.sum_univ_five] at h1
    omega
  obtain ⟨t, ht, f0, f1, f2, f3, f4⟩ := Θ8 hc hp0 (z (σ 0)) (z (σ 1)) (z (σ 2)) (z (σ 3))
    (z (σ 4)) hy0 (hz _).1 (hmono (by decide : (1 : Fin 5) ≤ 2)) (hmono (by decide : (2 : Fin 5) ≤ 3))
    (hmono (by decide : (3 : Fin 5) ≤ 4)) (hz _).2.1 hE' hT'
  have hall : ∀ k : Fin 5, ξ4 t (z (σ k)) := by
    intro k
    fin_cases k <;> assumption
  refine ⟨t * u, by positivity, fun i => ?_⟩
  have h1 := hall (σ.symm i)
  rw [Equiv.apply_symm_apply] at h1
  exact (hz i).2.2.2.2 t h1

theorem Δ6 (x : Fin 5 → ℝ) (hx : ∀ i, 0 ≤ x i) : ∏ i, x i ≤ ((∑ i, x i) / 5) ^ 5 := by
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ : Fin 5 => (1 : ℝ) / 5) x
    (fun _ _ => by norm_num) (by simp) (fun i _ => hx i)
  have h2 : ∑ i : Fin 5, (1 : ℝ) / 5 * x i = (∑ i, x i) / 5 := by
    rw [← Finset.mul_sum]
    ring
  rw [h2] at h
  have h3 : (∏ i, x i ^ ((1 : ℝ) / 5)) ^ 5 = ∏ i, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx i)]
    norm_num
  rw [← h3]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hx i) _)) h 5

theorem Δ7 : ν3 29 14 = true := by decide +kernel

theorem Δ8 : ν3 31 15 = true := by decide +kernel

theorem Δ9 : ν3 37 18 = true := by decide +kernel

theorem Θ0 : ν3 41 20 = true := by decide +kernel

theorem Θ1 : ν3 43 21 = true := by decide +kernel

theorem Θ2 : ν3 47 23 = true := by decide +kernel

theorem Θ3 : ν3 53 26 = true := by decide +kernel

theorem Θ4 : ν3 59 29 = true := by decide +kernel

theorem Θ5 : ν3 61 30 = true := by decide +kernel

theorem Θ6 : ν3 67 33 = true := by decide +kernel

theorem Θ7 : ν3 71 35 = true := by decide +kernel

end LRC5

theorem LRC5.solve_k5 :
    ∀ (w : Fin 5 → ℕ),
      (∀ i : Fin 5, 0 < w i) →
      StrictMono w →
      Finset.univ.gcd w = 1 →
      (∀ i₀ : Fin 5, (Finset.univ.erase i₀).gcd w = 1) →
      (∀ j : ℕ, 2 ≤ j → j ≤ 6 → ∃ i : Fin 5, j ∣ w i) →
      (∀ q : ℕ, Nat.Prime q → 3 ≤ q → (Finset.univ.filter (fun i : Fin 5 => q ∣ w i)).card ≤ 2) →
      (∃ i j : Fin 5, i.val + 1 = j.val ∧ j.val + 1 < 5 ∧ (5 - 1) * w j < 2 * 5 * w i) →
      (∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset.erase ∅, S.gcd w) ≤ (Nat.choose 6 2) ^ 4 →
      ∃ t : ℝ, t ≥ 0 ∧
        ∀ i : Fin 5, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((5 + 1 : ℕ) : ℝ) := by
  intro w hpos _ _ herase hsieve _ _ hsum
  have hunit : ∀ q : ℕ, 1 < q → ∃ i j : Fin 5, i ≠ j ∧ ¬ q ∣ w i ∧ ¬ q ∣ w j := by
    intro q hq
    have key : ∀ i₀ : Fin 5, ∃ j, j ≠ i₀ ∧ ¬ q ∣ w j := by
      intro i₀
      by_contra hcon
      push Not at hcon
      have h1 : q ∣ (Finset.univ.erase i₀).gcd w :=
        Finset.dvd_gcd (fun j hj => hcon j (Finset.ne_of_mem_erase hj))
      rw [herase i₀] at h1
      have := Nat.le_of_dvd one_pos h1
      omega
    obtain ⟨j, _, hj⟩ := key 0
    obtain ⟨k, hk, hk'⟩ := key j
    exact ⟨j, k, hk.symm, hj, hk'⟩
  have hE : 2 ≤ ∑ i, (w i : ℤ) % 2 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hunit 2 (by norm_num)
    have h1 := Finset.add_le_sum (f := fun i => (w i : ℤ) % 2) (s := Finset.univ)
      (fun i _ => by omega) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have h2 : (w i : ℤ) % 2 = 1 := by omega
    have h3 : (w j : ℤ) % 2 = 1 := by omega
    simp only [h2, h3] at h1
    omega
  have hT : 2 ≤ ∑ i, ((w i : ℤ) % 3 + 1) / 2 := by
    obtain ⟨i, j, hij, hi, hj⟩ := hunit 3 (by norm_num)
    have h1 := Finset.add_le_sum (f := fun i => ((w i : ℤ) % 3 + 1) / 2) (s := Finset.univ)
      (fun i _ => by omega) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have h2 : ((w i : ℤ) % 3 + 1) / 2 = 1 := by omega
    have h3 : ((w j : ℤ) % 3 + 1) / 2 = 1 := by omega
    simp only [h2, h3] at h1
    omega
  by_contra hcon
  have key : ∀ p h : ℕ, LRC5.ν3 p h = true → p.Prime → p = 2 * h + 1 → 5 ≤ p → ∃ i, p ∣ w i := by
    intro p h hc hp hh h5
    by_contra hnd
    push Not at hnd
    obtain ⟨t, ht, hfar⟩ := LRC5.Γ1 hc hp hh h5 w hE hT hnd
    refine hcon ⟨t, ht, fun i => ?_⟩
    have h6 : (1 : ℝ) / ((5 + 1 : ℕ) : ℝ) = 1 / 6 := by norm_num
    have h7 := hfar i
    unfold LRC5.ξ4 at h7
    rw [Int.cast_natCast] at h7
    rw [ge_iff_le, h6]
    exact h7
  have hd : ∀ i, w i ∣ ∏ i, w i := fun i => Finset.dvd_prod_of_mem w (Finset.mem_univ i)
  obtain ⟨_, q4⟩ := hsieve 4 (by norm_num) (by norm_num)
  obtain ⟨_, q3⟩ := hsieve 3 (by norm_num) (by norm_num)
  obtain ⟨_, q5⟩ := hsieve 5 (by norm_num) (by norm_num)
  obtain ⟨_, q29⟩ := key 29 14 LRC5.Δ7 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q31⟩ := key 31 15 LRC5.Δ8 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q37⟩ := key 37 18 LRC5.Δ9 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q41⟩ := key 41 20 LRC5.Θ0 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q43⟩ := key 43 21 LRC5.Θ1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q47⟩ := key 47 23 LRC5.Θ2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q53⟩ := key 53 26 LRC5.Θ3 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q59⟩ := key 59 29 LRC5.Θ4 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q61⟩ := key 61 30 LRC5.Θ5 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q67⟩ := key 67 33 LRC5.Θ6 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, q71⟩ := key 71 35 LRC5.Θ7 (by norm_num) (by norm_num) (by norm_num)
  have d1 : 4 * 3 ∣ ∏ i, w i :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) (q4.trans (hd _)) (q3.trans (hd _))
  have d2 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d1 (q5.trans (hd _))
  have d3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d2 (q29.trans (hd _))
  have d4 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d3 (q31.trans (hd _))
  have d5 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d4 (q37.trans (hd _))
  have d6 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d5 (q41.trans (hd _))
  have d7 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d6 (q43.trans (hd _))
  have d8 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d7 (q47.trans (hd _))
  have d9 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d8 (q53.trans (hd _))
  have d10 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d9 (q59.trans (hd _))
  have d11 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d10 (q61.trans (hd _))
  have d12 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d11 (q67.trans (hd _))
  have d13 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d12 (q71.trans (hd _))
  have hPpos : 0 < ∏ i, w i := Finset.prod_pos (fun i _ => hpos i)
  have hQ : 150056117022484571820 ≤ ∏ i, w i := by
    have h1 := Nat.le_of_dvd hPpos d13
    norm_num at h1
    exact h1
  have hS : ∑ i, w i ≤ 50625 := by
    have h1 : ∑ i : Fin 5, w i ≤ ∑ S ∈ (Finset.univ : Finset (Fin 5)).powerset.erase ∅, S.gcd w := by
      calc ∑ i : Fin 5, w i
          = ∑ S ∈ Finset.univ.image (fun i : Fin 5 => ({i} : Finset (Fin 5))), S.gcd w := by
            rw [Finset.sum_image (fun a _ b _ hab => Finset.singleton_injective hab)]
            exact Finset.sum_congr rfl (fun i _ => by simp)
        _ ≤ _ := Finset.sum_le_sum_of_subset (by
            intro S hS
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hS
            simp)
    have h2 : (Nat.choose 6 2) ^ 4 = 50625 := by decide
    omega
  have hA := LRC5.Δ6 (fun i => (w i : ℝ)) (fun i => by positivity)
  have hQ' : (150056117022484571820 : ℝ) ≤ ∏ i, (w i : ℝ) := by exact_mod_cast hQ
  have hS' : ∑ i, (w i : ℝ) ≤ 50625 := by exact_mod_cast hS
  have hS0 : (0 : ℝ) ≤ ∑ i, (w i : ℝ) := Finset.sum_nonneg (fun i _ => by positivity)
  have hB : ((∑ i, (w i : ℝ)) / 5) ^ 5 ≤ ((50625 : ℝ) / 5) ^ 5 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 5
  norm_num at hB
  linarith

/-! ## Part 2: Seven Lonely Runners (`k = 6`, Barajas and Serra 2008) -/

namespace BarajasSerra7

/-! ### Section 2A: Core 7-adic Arithmetic Modulo `N = 7 ^ (m + 1)` -/

def M (m : ℕ) : ℤ := (7 : ℤ) ^ m
def N (m : ℕ) : ℤ := (7 : ℤ) ^ (m + 1)

lemma α8 (m : ℕ) : 0 < M m := by unfold M; positivity
lemma κ2 (m : ℕ) : 0 < N m := by unfold N; positivity
lemma κ9 (m : ℕ) : M m ≠ 0 := (α8 m).ne'
lemma γ2 (m : ℕ) : N m ≠ 0 := (κ2 m).ne'

lemma η1 (m : ℕ) : N m = 7 * M m := by
  unfold N M
  rw [pow_succ']

def β3 (m : ℕ) (x : ℤ) : ℕ := ((x % N m) / M m).toNat
def q (m : ℕ) (x : ℤ) : ZMod 7 := (β3 m x : ZMod 7)
def ρ (m : ℕ) (x : ℤ) : ℤ := x % M m

lemma ψ9 (m : ℕ) (x : ℤ) : β3 m x < 7 := by
  unfold β3
  have hM : 0 < M m := α8 m
  have h0 : 0 ≤ x % N m := Int.emod_nonneg x (γ2 m)
  have hlt : x % N m < 7 * M m := by rw [← η1]; exact Int.emod_lt_of_pos x (κ2 m)
  have hd0 : 0 ≤ (x % N m) / M m := Int.ediv_nonneg h0 hM.le
  have hd7 : (x % N m) / M m < 7 := by
    rw [Int.ediv_lt_iff_lt_mul hM]
    linarith
  omega

lemma ο7 (m : ℕ) (x : ℤ) : (β3 m x : ℤ) = (x % N m) / M m := by
  unfold β3
  have hM : 0 < M m := α8 m
  have h0 : 0 ≤ x % N m := Int.emod_nonneg x (γ2 m)
  exact Int.toNat_of_nonneg (Int.ediv_nonneg h0 hM.le)

lemma γ7 (m : ℕ) (x : ℤ) : (q m x).val = β3 m x :=
  ZMod.val_natCast_of_lt (ψ9 m x)

lemma β9 (m : ℕ) (x : ℤ) : 0 ≤ ρ m x :=
  Int.emod_nonneg x (κ9 m)

lemma ε3 (m : ℕ) (x : ℤ) : ρ m x < M m :=
  Int.emod_lt_of_pos x (α8 m)

lemma γ3 (m : ℕ) (x : ℤ) : x % N m = (β3 m x : ℤ) * M m + ρ m x := by
  rw [ο7]
  have hdiv : (x % N m) % M m + M m * ((x % N m) / M m) = x % N m :=
    Int.emod_add_mul_ediv (x % N m) (M m)
  have hmod : (x % N m) % M m = ρ m x := by
    unfold ρ
    rw [Int.emod_emod_of_dvd x (by rw [η1]; exact dvd_mul_left _ _)]
  rw [hmod] at hdiv
  linarith

lemma Γ (m : ℕ) (x : ℤ) : q m (x % N m) = q m x := by
  unfold q β3
  rw [Int.emod_emod]

lemma γ9 {m : ℕ} {x a r : ℤ} (hr0 : 0 ≤ r) (hr : r < M m) (hx : x = a * M m + r) :
    q m x = (a : ZMod 7) ∧ ρ m x = r := by
  have hM : 0 < M m := α8 m
  have hN : N m = 7 * M m := η1 m
  have ha : a = 7 * (a / 7) + a % 7 := by linarith [Int.emod_add_mul_ediv a 7]
  have ha0 : 0 ≤ a % 7 := Int.emod_nonneg a (by norm_num)
  have ha7 : a % 7 < 7 := Int.emod_lt_of_pos a (by norm_num)
  have hxN : x = (a % 7 * M m + r) + N m * (a / 7) := by
    rw [hx, hN]
    conv_lhs => rw [ha]
    ring
  have hlo : 0 ≤ a % 7 * M m + r := by nlinarith
  have hhi : a % 7 * M m + r < N m := by rw [hN]; nlinarith
  have hmodN : x % N m = a % 7 * M m + r := by
    rw [hxN, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]
  have hdiv : (x % N m) / M m = a % 7 := by
    rw [hmodN, Int.add_comm, Int.mul_comm, Int.add_mul_ediv_left _ _ (κ9 m),
      Int.ediv_eq_zero_of_lt hr0 hr, zero_add]
  have hfrac : ρ m x = r := by
    unfold ρ
    rw [hx, Int.add_comm, Int.mul_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hr]
  have hqNat : (β3 m x : ℤ) = a % 7 := by rw [ο7, hdiv]
  refine ⟨?_, hfrac⟩
  unfold q
  have hcast : ((β3 m x : ℤ) : ZMod 7) = ((a % 7 : ℤ) : ZMod 7) := congrArg Int.cast hqNat
  simp only [Int.cast_natCast] at hcast
  rw [hcast]
  have h7 : ((a % 7 : ℤ) : ZMod 7) = (a : ZMod 7) := by
    have := congrArg (Int.cast (R := ZMod 7)) ha
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at this
    have h70 : (7 : ZMod 7) = 0 := by decide
    rw [h70, zero_mul, zero_add] at this
    exact this.symm
  exact h7

lemma ε1 (m : ℕ) (x : ℤ) : q m x = ((x / M m : ℤ) : ZMod 7) := by
  have hx : x = (x / M m) * M m + ρ m x := by
    unfold ρ
    linarith [Int.emod_add_mul_ediv x (M m)]
  exact (γ9 (β9 m x) (ε3 m x) hx).1

lemma ν6 (m : ℕ) (x y : ℤ) :
    q m (x + y) = q m x + q m y + (if ρ m x + ρ m y < M m then 0 else 1) := by
  have hM : 0 < M m := α8 m
  have hx : x = (x / M m) * M m + ρ m x := by unfold ρ; linarith [Int.emod_add_mul_ediv x (M m)]
  have hy : y = (y / M m) * M m + ρ m y := by unfold ρ; linarith [Int.emod_add_mul_ediv y (M m)]
  have hfx0 := β9 m x
  have hfy0 := β9 m y
  have hfx := ε3 m x
  have hfy := ε3 m y
  by_cases hc : ρ m x + ρ m y < M m
  · have hxy : x + y = (x / M m + y / M m) * M m + (ρ m x + ρ m y) := by
      conv_lhs => rw [hx, hy]
      ring
    have hq := (γ9 (by linarith) hc hxy).1
    rw [if_pos hc, add_zero, hq, Int.cast_add, ← ε1, ← ε1]
  · have hxy : x + y = (x / M m + y / M m + 1) * M m + (ρ m x + ρ m y - M m) := by
      conv_lhs => rw [hx, hy]
      ring
    have hq := (γ9 (by linarith) (by linarith) hxy).1
    rw [if_neg hc, hq, Int.cast_add, Int.cast_add, Int.cast_one, ← ε1, ← ε1]

lemma ρ5 (m : ℕ) (x y : ℤ) :
    q m (x - y) = q m x - q m y - (if ρ m y ≤ ρ m x then 0 else 1) := by
  have hx : x = (x / M m) * M m + ρ m x := by unfold ρ; linarith [Int.emod_add_mul_ediv x (M m)]
  have hy : y = (y / M m) * M m + ρ m y := by unfold ρ; linarith [Int.emod_add_mul_ediv y (M m)]
  have hfx0 := β9 m x
  have hfy0 := β9 m y
  have hfx := ε3 m x
  have hfy := ε3 m y
  by_cases hc : ρ m y ≤ ρ m x
  · have hxy : x - y = (x / M m - y / M m) * M m + (ρ m x - ρ m y) := by
      conv_lhs => rw [hx, hy]
      ring
    have hq := (γ9 (by linarith) (by linarith) hxy).1
    rw [if_pos hc, sub_zero, hq, Int.cast_sub, ← ε1, ← ε1]
  · have hxy : x - y = (x / M m - y / M m - 1) * M m + (ρ m x - ρ m y + M m) := by
      conv_lhs => rw [hx, hy]
      ring
    have hq := (γ9 (by linarith) (by linarith) hxy).1
    rw [if_neg hc, hq, Int.cast_sub, Int.cast_sub, Int.cast_one, ← ε1, ← ε1]

lemma α9 (m : ℕ) (x : ℤ) : ρ m x = 0 ↔ M m ∣ x :=
  Int.dvd_iff_emod_eq_zero.symm

lemma ξ7 (m : ℕ) {x y : ℤ} (hy : M m ∣ y) :
    q m (x + y) = q m x + q m y ∧ ρ m (x + y) = ρ m x := by
  have hfy : ρ m y = 0 := (α9 m y).mpr hy
  have h1 := ν6 m x y
  rw [hfy, add_zero, if_pos (ε3 m x), add_zero] at h1
  refine ⟨h1, ?_⟩
  unfold ρ
  obtain ⟨k, rfl⟩ := hy
  rw [Int.add_mul_emod_self_left]

lemma ρ7 (m : ℕ) {x y : ℤ} (hy : M m ∣ y) :
    q m (x - y) = q m x - q m y ∧ ρ m (x - y) = ρ m x := by
  have hfy : ρ m y = 0 := (α9 m y).mpr hy
  have h1 := ρ5 m x y
  rw [hfy, if_pos (β9 m x), sub_zero] at h1
  refine ⟨h1, ?_⟩
  unfold ρ
  obtain ⟨k, rfl⟩ := hy
  have : x - M m * k = x + M m * (-k) := by ring
  rw [this, Int.add_mul_emod_self_left]

lemma η5 (m : ℕ) {x : ℤ} (hx : ¬ M m ∣ x) : q m (-x) = -q m x - 1 := by
  have hfx0 : 0 < ρ m x := lt_of_le_of_ne (β9 m x)
    (fun h => hx ((α9 m x).mp h.symm))
  have hfx := ε3 m x
  have hxd : x = (x / M m) * M m + ρ m x := by unfold ρ; linarith [Int.emod_add_mul_ediv x (M m)]
  have hnx : -x = (-(x / M m) - 1) * M m + (M m - ρ m x) := by
    conv_lhs => rw [hxd]
    ring
  have hq := (γ9 (by linarith) (by linarith) hnx).1
  rw [hq, Int.cast_sub, Int.cast_neg, Int.cast_one, ← ε1]

lemma ψ2 (m : ℕ) {x : ℤ} (hx : M m ∣ x) : q m (-x) = -q m x := by
  obtain ⟨k, rfl⟩ := hx
  have h1 : (M m * k) = k * M m + 0 := by ring
  have h2 : -(M m * k) = (-k) * M m + 0 := by ring
  rw [(γ9 le_rfl (α8 m) h1).1, (γ9 le_rfl (α8 m) h2).1, Int.cast_neg]

lemma η2 (m : ℕ) (u : ℤ) {x : ℤ} (hx : M m ∣ x) : q m (u * x) = (u : ZMod 7) * q m x := by
  obtain ⟨k, rfl⟩ := hx
  have h1 : M m * k = k * M m + 0 := by ring
  have h2 : u * (M m * k) = (u * k) * M m + 0 := by ring
  rw [(γ9 le_rfl (α8 m) h1).1, (γ9 le_rfl (α8 m) h2).1, Int.cast_mul]

lemma Γ6 (m : ℕ) (j : ℕ) (x : ℤ) :
    q m ((j : ℤ) * x) = (j : ZMod 7) * q m x + ((((j : ℤ) * ρ m x) / M m : ℤ) : ZMod 7) := by
  have hx : x = (x / M m) * M m + ρ m x := by unfold ρ; linarith [Int.emod_add_mul_ediv x (M m)]
  have hrem : (j : ℤ) * ρ m x = (((j : ℤ) * ρ m x) / M m) * M m + ((j : ℤ) * ρ m x) % M m := by
    linarith [Int.emod_add_mul_ediv ((j : ℤ) * ρ m x) (M m)]
  have hjx : (j : ℤ) * x = ((j : ℤ) * (x / M m) + ((j : ℤ) * ρ m x) / M m) * M m +
      ((j : ℤ) * ρ m x) % M m := by
    conv_lhs => rw [hx]
    linear_combination hrem
  have hq := (γ9 (Int.emod_nonneg _ (κ9 m)) (Int.emod_lt_of_pos _ (α8 m)) hjx).1
  rw [hq, Int.cast_add, Int.cast_mul, Int.cast_natCast, ← ε1]

lemma ο0 (m : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : ℤ) :
    0 ≤ ((j : ℤ) * ρ m x) / M m ∧ ((j : ℤ) * ρ m x) / M m < (j : ℤ) := by
  have hM := α8 m
  have hfx0 := β9 m x
  have hfx := ε3 m x
  refine ⟨Int.ediv_nonneg (by positivity) hM.le, ?_⟩
  rw [Int.ediv_lt_iff_lt_mul hM]
  have hj' : (0 : ℤ) < j := by omega
  nlinarith

lemma ε4 (m : ℕ) (a b : ℤ) (x : ℤ) :
    q m ((a + b) * x) = q m (a * x) + q m (b * x) +
      (if ρ m (a * x) + ρ m (b * x) < M m then 0 else 1) := by
  rw [add_mul, ν6]

/-- Good distance condition at time `lam / 7^(m+1)`: residue of `lam * x` mod `N m` lies in
`[M m, 6 * M m]`. -/
def δ4 (m : ℕ) (lam x : ℤ) : Prop :=
  M m ≤ (lam * x) % N m ∧ (lam * x) % N m ≤ 6 * M m

lemma κ8 {m : ℕ} {lam x : ℤ} (h0 : q m (lam * x) ≠ 0) (h6 : q m (lam * x) ≠ 6) :
    δ4 m lam x := by
  have hlt := ψ9 m (lam * x)
  have hv0 : β3 m (lam * x) ≠ 0 := by
    intro h
    apply h0
    unfold q
    rw [h]; rfl
  have hv6 : β3 m (lam * x) ≠ 6 := by
    intro h
    apply h6
    unfold q
    rw [h]; rfl
  have h15 : 1 ≤ β3 m (lam * x) ∧ β3 m (lam * x) ≤ 5 := by omega
  have hmod := γ3 m (lam * x)
  have hfx0 := β9 m (lam * x)
  have hfx := ε3 m (lam * x)
  have hM := α8 m
  have hq1 : (1 : ℤ) ≤ (β3 m (lam * x) : ℤ) := by exact_mod_cast h15.1
  have hq5 : (β3 m (lam * x) : ℤ) ≤ 5 := by exact_mod_cast h15.2
  refine ⟨by nlinarith, by nlinarith⟩

lemma τ1 {m : ℕ} {lam x : ℤ} : δ4 m lam (-x) ↔ δ4 m lam x := by
  have hN : N m = 7 * M m := η1 m
  have hM := α8 m
  have haux : ∀ y : ℤ, δ4 m lam y → δ4 m lam (-y) := by
    intro y ⟨h1, h2⟩
    have hy : lam * (-y) = -(lam * y) := by ring
    rw [δ4, hy]
    have hpos : 0 < (lam * y) % N m := by linarith
    have hlt : (lam * y) % N m < N m := Int.emod_lt_of_pos _ (κ2 m)
    have hneg : (-(lam * y)) % N m = N m - (lam * y) % N m := by
      have hd : -(lam * y) = (N m - (lam * y) % N m) + N m * (-((lam * y) / N m) - 1) := by
        linarith [Int.emod_add_mul_ediv (lam * y) (N m)]
      rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    rw [hneg]
    exact ⟨by linarith, by linarith⟩
  exact ⟨fun h => by simpa using haux (-x) h, haux x⟩

lemma δ3 {m : ℕ} {lam x : ℤ} (hM : M m ∣ x) (hN : ¬ N m ∣ x)
    (hlam : ¬ (7 : ℤ) ∣ lam) : δ4 m lam x := by
  have hN_eq := η1 m
  have hMpos := α8 m
  obtain ⟨k, rfl⟩ := hM
  have hk7 : ¬ (7 : ℤ) ∣ k := by
    intro h
    obtain ⟨t, rfl⟩ := h
    apply hN
    refine ⟨t, ?_⟩
    rw [hN_eq]; ring
  have hlk7 : ¬ (7 : ℤ) ∣ lam * k := by
    intro h
    have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact (hp.dvd_or_dvd h).elim hlam hk7
  have hmod : (lam * (M m * k)) % N m = ((lam * k) % 7) * M m := by
    have hd : lam * (M m * k) = ((lam * k) % 7) * M m + N m * ((lam * k) / 7) := by
      rw [hN_eq]
      have := (Int.emod_add_mul_ediv (lam * k) 7).symm
      linear_combination M m * this
    have hr0 : 0 ≤ (lam * k) % 7 := Int.emod_nonneg _ (by norm_num)
    have hr7 : (lam * k) % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
    rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by nlinarith) (by rw [hN_eq]; nlinarith)]
  have hr_ne : (lam * k) % 7 ≠ 0 := fun h => hlk7 (Int.dvd_of_emod_eq_zero h)
  have hr0 : 0 ≤ (lam * k) % 7 := Int.emod_nonneg _ (by norm_num)
  have hr7 : (lam * k) % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
  have hr1 : 1 ≤ (lam * k) % 7 := by omega
  have hr6 : (lam * k) % 7 ≤ 6 := by omega
  rw [δ4, hmod]
  exact ⟨by nlinarith, by nlinarith⟩

lemma ν7 {m : ℕ} {lam : ℤ} {w : ℕ} (hg : δ4 m lam (w : ℤ)) :
    dist (((((lam % N m : ℤ) : ℝ) / (N m : ℝ)) * (w : ℝ) : ℝ) : UnitAddCircle) 0 ≥
      1 / ((6 + 1 : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast κ2 m
  have hNeq : (N m : ℝ) = 7 * (M m : ℝ) := by exact_mod_cast η1 m
  set lam' := lam % N m
  have hmod_eq : (lam' * (w : ℤ)) % N m = (lam * (w : ℤ)) % N m := by
    simp [lam', Int.mul_emod]
  unfold δ4 at hg
  rw [← hmod_eq] at hg
  set qz := (lam' * (w : ℤ)) / N m
  set rz := (lam' * (w : ℤ)) % N m
  have hdm : ((lam' : ℝ) * (w : ℝ)) = (N m : ℝ) * (qz : ℝ) + (rz : ℝ) := by
    have h : lam' * (w : ℤ) = N m * qz + rz := by linarith [Int.emod_add_mul_ediv (lam' * (w : ℤ)) (N m)]
    exact_mod_cast h
  have hr1 : (M m : ℝ) ≤ (rz : ℝ) := by exact_mod_cast hg.1
  have hr2 : (rz : ℝ) ≤ 6 * (M m : ℝ) := by exact_mod_cast hg.2
  have hy : ((lam' : ℝ) / (N m : ℝ)) * (w : ℝ) = (qz : ℝ) + (rz : ℝ) / (N m : ℝ) := by
    field_simp
    linear_combination hdm
  have hf1 : (1 : ℝ) / 7 ≤ (rz : ℝ) / (N m : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hNpos, hNeq]
    linarith
  have hf2 : (rz : ℝ) / (N m : ℝ) ≤ 6 / 7 := by
    rw [div_le_div_iff₀ hNpos (by norm_num), hNeq]
    linarith
  rw [dist_zero_right, UnitAddCircle.norm_eq, hy]
  have h7 : ((6 + 1 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7, ge_iff_le]
  generalize round ((qz : ℝ) + (rz : ℝ) / (N m : ℝ)) = rint
  rcases le_or_gt (rint - qz) 0 with h | h
  · have h' : ((rint : ℝ) - (qz : ℝ)) ≤ 0 := by exact_mod_cast h
    rw [le_abs]; left; linarith
  · have h0 : (1 : ℤ) ≤ rint - qz := h
    have h' : (1 : ℝ) ≤ (rint : ℝ) - (qz : ℝ) := by exact_mod_cast h0
    rw [le_abs]; right; linarith

lemma δ9 {m : ℕ} {w : Fin 6 → ℕ} {lam : ℤ}
    (hg : ∀ i : Fin 6, δ4 m lam (w i : ℤ)) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 6, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  have hlam0 : 0 ≤ lam % N m := Int.emod_nonneg lam (γ2 m)
  have hNpos : (0 : ℝ) < (N m : ℝ) := by exact_mod_cast κ2 m
  refine ⟨((lam % N m : ℤ) : ℝ) / (N m : ℝ), div_nonneg (by exact_mod_cast hlam0) hNpos.le,
    fun i => ν7 (hg i)⟩

/-! #### 7-adic valuation and `Lambda_j` multipliers -/

def ψ (m : ℕ) (x : ℤ) : ℕ :=
  if N m ∣ x then m + 1 else x.natAbs.factorization 7

def r7 (m : ℕ) (x : ℤ) : ZMod 7 :=
  ((x / (7 : ℤ) ^ (ψ m x) : ℤ) : ZMod 7)

lemma γ6 (j : ℕ) (x : ℤ) :
    (7 : ℤ) ^ j ∣ x ↔ 7 ^ j ∣ x.natAbs := by
  rw [← Int.natAbs_dvd_natAbs]
  simp

lemma β6 (m : ℕ) (x : ℤ) : ψ m x ≤ m ↔ ¬ N m ∣ x := by
  unfold ψ
  by_cases hN : N m ∣ x
  · simp [hN]
  · simp only [hN, ↓reduceIte, not_false_eq_true, iff_true]
    have hx0 : x.natAbs ≠ 0 := by
      intro h0
      apply hN
      have : x = 0 := Int.natAbs_eq_zero.mp h0
      rw [this]; exact dvd_zero _
    by_contra hgt
    have hge : m + 1 ≤ x.natAbs.factorization 7 := by omega
    have hdvd : 7 ^ (m + 1) ∣ x.natAbs :=
      ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hx0).mpr hge)
    exact hN ((γ6 (m + 1) x).mpr hdvd)

lemma γ {m j : ℕ} {x : ℤ} (h : j ≤ ψ m x) : (7 : ℤ) ^ j ∣ x := by
  by_cases hN : N m ∣ x
  · by_cases hjm : j ≤ m + 1
    · exact dvd_trans (pow_dvd_pow (7 : ℤ) hjm) hN
    · unfold ψ at h; simp [hN] at h; omega
  · have hx0 : x.natAbs ≠ 0 := by
      intro h0; exact hN (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    unfold ψ at h; simp [hN] at h
    exact (γ6 j x).mpr
      ((Nat.Prime.pow_dvd_iff_le_factorization (by decide) hx0).mpr h)

lemma α1 {m j : ℕ} {x : ℤ} (hm : ψ m x ≤ m) (h : ψ m x < j) :
    ¬ (7 : ℤ) ^ j ∣ x := by
  intro hd
  have hN : ¬ N m ∣ x := (β6 m x).mp hm
  have hx0 : x.natAbs ≠ 0 := by
    intro h0; exact hN (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
  have hd' : 7 ^ j ∣ x.natAbs := (γ6 j x).mp hd
  have hle' := (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hx0).mp hd'
  unfold ψ at h; simp [hN] at h; omega

lemma δ6 {m : ℕ} {x : ℤ} (hx : ψ m x ≤ m) : r7 m x ≠ 0 := by
  intro h0
  have hdvd : (7 : ℤ) ∣ x / (7 : ℤ) ^ (ψ m x) := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x / (7 : ℤ) ^ (ψ m x)) 7).mp h0
  have hpow : (7 : ℤ) ^ (ψ m x) ∣ x := γ le_rfl
  obtain ⟨t, ht⟩ := hdvd
  have h1 : (7 : ℤ) ^ (ψ m x + 1) ∣ x := by
    refine ⟨t, ?_⟩
    rw [pow_succ, mul_assoc, ← ht]
    exact (Int.mul_ediv_cancel' hpow).symm
  exact α1 hx (Nat.lt_succ_self _) h1

lemma Δ {m : ℕ} {u x : ℤ} (hu : ¬ (7 : ℤ) ∣ u) : ψ m (u * x) = ψ m x := by
  have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hdvd_iff : ∀ k : ℕ, ∀ y : ℤ, (7 : ℤ) ^ k ∣ u * y ↔ (7 : ℤ) ^ k ∣ y := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      constructor
      · intro h
        have h7 : (7 : ℤ) ∣ u * y := dvd_trans (dvd_pow_self (7 : ℤ) (Nat.succ_ne_zero k)) h
        have hy7 : (7 : ℤ) ∣ y := (hp7.dvd_or_dvd h7).resolve_left hu
        obtain ⟨y', rfl⟩ := hy7
        rw [pow_succ'] at h ⊢
        have h' : (7 : ℤ) ^ k ∣ u * y' := by
          obtain ⟨t, ht⟩ := h
          refine ⟨t, ?_⟩
          have : (7 : ℤ) * (u * y') = 7 * ((7 : ℤ) ^ k * t) := by linear_combination ht
          exact mul_left_cancel₀ (by norm_num) this
        exact mul_dvd_mul_left 7 ((ih y').mp h')
      · intro h; exact dvd_mul_of_dvd_right h u
  by_cases hN : N m ∣ x
  · have hNu : N m ∣ u * x := (hdvd_iff (m + 1) x).mpr hN
    unfold ψ; simp [hN, hNu]
  · have hNu : ¬ N m ∣ u * x := fun h => hN ((hdvd_iff (m + 1) x).mp h)
    unfold ψ; simp only [hN, hNu, ↓reduceIte]
    have hu0 : u.natAbs ≠ 0 := fun h0 => hu (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    have hx0 : x.natAbs ≠ 0 := fun h0 => hN (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    have hu7 : u.natAbs.factorization 7 = 0 := by
      by_contra hne
      have h1 : 7 ∣ u.natAbs := by
        simpa using (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hu0).mpr (by omega : 1 ≤ _)
      exact hu ((γ6 1 u).mpr (by simpa using h1))
    rw [Int.natAbs_mul, Nat.factorization_mul hu0 hx0, Finsupp.add_apply, hu7, zero_add]

lemma Ψ {m : ℕ} {u x : ℤ} (hu : ¬ (7 : ℤ) ∣ u) :
    r7 m (u * x) = (u : ZMod 7) * r7 m x := by
  unfold r7
  rw [Δ hu]
  have hpow : (7 : ℤ) ^ (ψ m x) ∣ x := γ le_rfl
  rw [Int.mul_ediv_assoc u hpow, Int.cast_mul]

/-- Multiplier `1 + k * 7^(m - j) ∈ Lambda_j` (`0 ≤ j < m`). -/
def ε (m j : ℕ) (k : ℤ) : ℤ := 1 + k * (7 : ℤ) ^ (m - j)

lemma θ {m j : ℕ} (hj : j < m) (k : ℤ) :
    ¬ (7 : ℤ) ∣ ε m j k := by
  intro h
  have h1 : (7 : ℤ) ∣ k * (7 : ℤ) ^ (m - j) :=
    dvd_mul_of_dvd_right (dvd_pow_self (7 : ℤ) (by omega)) k
  have h2 : (7 : ℤ) ∣ 1 := by
    have : (1 : ℤ) = ε m j k - k * (7 : ℤ) ^ (m - j) := by unfold ε; ring
    rw [this]
    exact dvd_sub h h1
  omega

lemma α4 {m j : ℕ} (hj : j < m) (k : ℤ) {x : ℤ} (hx : (7 : ℤ) ^ j ∣ x) :
    q m (ε m j k * x) = q m x + (k : ZMod 7) * ((x / (7 : ℤ) ^ j : ℤ) : ZMod 7) ∧
      ρ m (ε m j k * x) = ρ m x := by
  obtain ⟨t, rfl⟩ := hx
  have hpow : (7 : ℤ) ^ (m - j) * (7 : ℤ) ^ j = M m := by
    unfold M
    rw [← pow_add, Nat.sub_add_cancel hj.le]
  have hmul : ε m j k * ((7 : ℤ) ^ j * t) = (7 : ℤ) ^ j * t + M m * (k * t) := by
    unfold ε
    linear_combination k * t * hpow
  have hdiv : ((7 : ℤ) ^ j * t) / (7 : ℤ) ^ j = t :=
    Int.mul_ediv_cancel_left t (by positivity)
  rw [hmul, hdiv]
  have hadd := ξ7 m (x := (7 : ℤ) ^ j * t) (y := M m * (k * t)) (dvd_mul_right _ _)
  refine ⟨?_, hadd.2⟩
  rw [hadd.1]
  have hkt : M m * (k * t) = (k * t) * M m + 0 := by ring
  rw [(γ9 le_rfl (α8 m) hkt).1, Int.cast_mul]

lemma ξ {m j : ℕ} (hj : j < m) (k : ℤ) {x : ℤ}
    (hx : (7 : ℤ) ^ (j + 1) ∣ x) : (ε m j k * x) % N m = x % N m := by
  obtain ⟨t, rfl⟩ := hx
  have hpow : (7 : ℤ) ^ (m - j) * (7 : ℤ) ^ (j + 1) = N m := by
    unfold N
    rw [← pow_add]
    congr 1; omega
  have hmul : ε m j k * ((7 : ℤ) ^ (j + 1) * t) = (7 : ℤ) ^ (j + 1) * t + N m * (k * t) := by
    unfold ε
    linear_combination k * t * hpow
  rw [hmul, Int.add_mul_emod_self_left]

lemma Θ {m j : ℕ} (hj : j < m) {x : ℤ} (hx : ψ m x = j) (c : ZMod 7) :
    ∃ k : ℤ, q m (ε m j k * x) = c := by
  have hr : r7 m x ≠ 0 := δ6 (by omega)
  have hpow : (7 : ℤ) ^ j ∣ x := γ (m := m) (by omega)
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let kZ : ZMod 7 := (c - q m x) * (r7 m x)⁻¹
  refine ⟨(kZ.val : ℤ), ?_⟩
  have h := (α4 hj (kZ.val : ℤ) hpow).1
  rw [h]
  have hr_eq : ((x / (7 : ℤ) ^ j : ℤ) : ZMod 7) = r7 m x := by
    unfold r7; rw [hx]
  rw [hr_eq, Int.cast_natCast, ZMod.natCast_zmod_val]
  simp [kZ, mul_assoc, inv_mul_cancel₀ hr]

lemma α5 {m : ℕ} {x : ℤ} (hx : ψ m x = m) {c : ZMod 7} (hc : c ≠ 0) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧ q m (u * x) = c := by
  have hM : M m ∣ x := γ (m := m) (by omega)
  have hN : ¬ N m ∣ x := (β6 m x).mp (by omega)
  have hqx_ne : q m x ≠ 0 := by
    have hr := δ6 (m := m) (x := x) (by omega)
    unfold r7 at hr
    rw [hx] at hr
    rwa [ε1, M]
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let uZ : ZMod 7 := c * (q m x)⁻¹
  have huZ : uZ ≠ 0 := mul_ne_zero hc (inv_ne_zero hqx_ne)
  refine ⟨(uZ.val : ℤ), ?_, ?_⟩
  · intro hd
    have h0 : ((uZ.val : ℤ) : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
    exact huZ h0
  · rw [η2 m _ hM, Int.cast_natCast, ZMod.natCast_zmod_val]
    simp [uZ, mul_assoc, inv_mul_cancel₀ hqx_ne]

lemma ν8 {m : ℕ} (k : ℤ) {x : ℤ} :
    q m (ε m 0 k * x) = q m x + (k : ZMod 7) * (x : ZMod 7) := by
  by_cases hm : 0 < m
  · have h := (α4 hm k (show (7 : ℤ) ^ 0 ∣ x by simp)).1
    simpa using h
  · have hm0 : m = 0 := by omega
    subst hm0
    unfold ε q β3 M N
    simp only [Nat.sub_zero, pow_zero, mul_one, zero_add, pow_one, Int.ediv_one]
    have hcast : ∀ y : ℤ, ((y % 7).toNat : ZMod 7) = (y : ZMod 7) := by
      intro y
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg y (by norm_num))]
      have h := (Int.emod_add_mul_ediv y 7).symm
      have hc := congrArg (Int.cast (R := ZMod 7)) h
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hc
      have h70 : (7 : ZMod 7) = 0 := by decide
      rw [h70, zero_mul, add_zero] at hc
      exact hc.symm
    rw [hcast ((1 + k) * x), hcast x, Int.cast_mul, Int.cast_add, Int.cast_one]
    ring

/-! ### Section 2B: Barajas-Serra Section 5 (`|D_7(0)| ≤ 4`, `m ≥ 1`) -/

/-- A subset of `ZMod 7` is contained in a cyclic arc of length `L`. -/
abbrev γ5 (S : Finset (ZMod 7)) (L : ℕ) : Prop :=
  ∃ s : ZMod 7, ∀ x ∈ S, (x - s).val < L

lemma γ8 (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (z : ℤ) :
    ∃ c : ℕ, c < k ∧ q m ((k : ℤ) * z) = (k : ZMod 7) * q m z + (c : ZMod 7) := by
  have hb := ο0 m hk z
  set c := (((k : ℤ) * ρ m z) / M m).toNat
  have hce : (c : ℤ) = ((k : ℤ) * ρ m z) / M m := Int.toNat_of_nonneg hb.1
  refine ⟨c, ?_, ?_⟩
  · have h1 := hb.1; have h2 := hb.2; omega
  · rw [Γ6 m k z, ← hce, Int.cast_natCast]

private lemma ο8 (S : Finset (ZMod 7)) (t : ZMod 7) (L : ℕ) :
    γ5 (S.image (· - t)) L ↔ γ5 S L := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s + t, fun x hx => ?_⟩
    have := hs (x - t) (Finset.mem_image_of_mem _ hx)
    rwa [show x - (s + t) = x - t - s by ring]
  · rintro ⟨s, hs⟩
    refine ⟨s - t, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [show x - t - (s - t) = x - s by ring]
    exact hs x hx

private lemma ρ9 (a1 a2 a3 : ZMod 7) (h : ¬ γ5 {0, a1, a2, a3} 5) :
    ∃ s : ZMod 7, ({0, a1, a2, a3} : Finset (ZMod 7)) = {s, s + 2, s + 4, s + 6} := by
  revert a1 a2 a3 h; decide

private lemma τ0 (a1 a2 : ZMod 7) (h : ¬ γ5 {0, a1, a2} 4) :
    ∃ s : ZMod 7, ({0, a1, a2} : Finset (ZMod 7)) = {s, s + 1, s + 4} ∨
      ({0, a1, a2} : Finset (ZMod 7)) = {s, s + 2, s + 4} := by
  revert a1 a2 h; decide

lemma υ1 (m : ℕ) (d : Fin 4 → ℤ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ γ5 (Finset.univ.image fun i => q m ((j : ℤ) * d i)) 5 := by
  by_cases h1 : γ5 (Finset.univ.image fun i => q m ((1 : ℤ) * d i)) 5
  · exact ⟨1, by decide, by decide, h1⟩
  have himg : (Finset.univ.image fun i : Fin 4 => q m ((1 : ℤ) * d i)) =
      {q m (d 0), q m (d 1), q m (d 2), q m (d 3)} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, one_mul]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  rw [himg] at h1
  set a0 := q m (d 0)
  have h1' : ¬ γ5 {0, q m (d 1) - a0, q m (d 2) - a0, q m (d 3) - a0} 5 := by
    intro h
    apply h1
    rw [← ο8 _ a0 5]
    convert h using 1
    ext x; simp [a0]
  obtain ⟨s0, hs0⟩ := ρ9 _ _ _ h1'
  set s := s0 + a0
  have hall_mem : ∀ i : Fin 4,
      q m (d i) = s ∨ q m (d i) = s + 2 ∨ q m (d i) = s + 4 ∨ q m (d i) = s + 6 := by
    intro i
    have hmem : q m (d i) - a0 ∈ ({0, q m (d 1) - a0, q m (d 2) - a0, q m (d 3) - a0} : Finset (ZMod 7)) := by
      fin_cases i <;> simp [a0]
    rw [hs0] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · left; linear_combination h
    · right; left; linear_combination h
    · right; right; left; linear_combination h
    · right; right; right; linear_combination h
  have hinj : ∀ i j : Fin 4, q m (d i) = q m (d j) → i = j := by
    intro i j hij
    by_contra hne
    have hcard : ({q m (d 0), q m (d 1), q m (d 2), q m (d 3)} : Finset (ZMod 7)).card ≤ 3 := by
      have heq : ({q m (d 0), q m (d 1), q m (d 2), q m (d 3)} : Finset (ZMod 7)) =
          (Finset.univ.erase j).image (fun k => q m (d k)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true]
        constructor
        · intro hx
          have : ∃ k : Fin 4, q m (d k) = x := by
            rcases hx with rfl | rfl | rfl | rfl
            exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
          obtain ⟨k, rfl⟩ := this
          by_cases hkj : k = j
          · exact ⟨i, hne, by rw [hkj, hij]⟩
          · exact ⟨k, hkj, rfl⟩
        · rintro ⟨k, _, rfl⟩; fin_cases k <;> simp
      rw [heq]
      exact (Finset.card_image_le).trans (by simp)
    have hcard4 : ({q m (d 0), q m (d 1), q m (d 2), q m (d 3)} : Finset (ZMod 7)).card = 4 := by
      have : ({0, q m (d 1) - a0, q m (d 2) - a0, q m (d 3) - a0} : Finset (ZMod 7)).card = 4 := by
        rw [hs0]
        have hfin : ∀ u : ZMod 7, ({u, u + 2, u + 4, u + 6} : Finset (ZMod 7)).card = 4 := by decide
        exact hfin s0
      have himg' : ({0, q m (d 1) - a0, q m (d 2) - a0, q m (d 3) - a0} : Finset (ZMod 7)) =
          ({q m (d 0), q m (d 1), q m (d 2), q m (d 3)} : Finset (ZMod 7)).image (· - a0) := by
        ext x; simp [a0]
      rw [himg', Finset.card_image_of_injective _ (fun x y hxy => sub_left_inj.mp hxy)] at this
      exact this
    omega
  choose c hc h3 using fun i : Fin 4 => γ8 m (k := 3) (by decide) (d i)
  have h3' : ∀ i, q m ((3 : ℤ) * d i) = 3 * q m (d i) + (c i : ZMod 7) := fun i => by simpa using h3 i
  by_cases hA : ∀ i : Fin 4, q m (d i) = s → c i ≠ 2
  · refine ⟨3, by decide, by decide, 3 * s + 4, ?_⟩
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [h3' i]
    have hci := hc i
    rcases hall_mem i with hi | hi | hi | hi
    · have hne2 := hA i hi
      rw [hi]; ring_nf
      generalize c i = ci at hci hne2 ⊢; interval_cases ci <;> first | exact absurd rfl hne2 | decide
    · rw [hi]; ring_nf
      generalize c i = ci at hci ⊢; interval_cases ci <;> decide
    · rw [hi]; ring_nf
      generalize c i = ci at hci ⊢; interval_cases ci <;> decide
    · rw [hi]; ring_nf
      generalize c i = ci at hci ⊢; interval_cases ci <;> decide
  push_neg at hA
  obtain ⟨iA, hiA_q, hiA_c⟩ := hA
  by_cases hB : ∀ i : Fin 4, q m (d i) = s + 6 → c i ≠ 0
  · refine ⟨3, by decide, by decide, 3 * s + 5, ?_⟩
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [h3' i]
    have hci := hc i
    rcases hall_mem i with hi | hi | hi | hi
    · have heq : i = iA := hinj i iA (hi.trans hiA_q.symm)
      rw [hi, heq, hiA_c]; simp only [Nat.cast_ofNat]; ring_nf; decide
    · rw [hi]; ring_nf
      generalize c i = ci at hci ⊢; interval_cases ci <;> decide
    · rw [hi]; ring_nf
      generalize c i = ci at hci ⊢; interval_cases ci <;> decide
    · have hne0 := hB i hi
      rw [hi]; ring_nf
      generalize c i = ci at hci hne0 ⊢; interval_cases ci <;> first | exact absurd rfl hne0 | decide
  push_neg at hB
  obtain ⟨iB, hiB_q, hiB_c⟩ := hB
  refine ⟨4, by decide, by decide, 4 * s + 1, ?_⟩
  intro x hx
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
  obtain ⟨i, rfl⟩ := hx
  have h4 := ε4 m 3 1 (d i)
  rw [show (3 + 1 : ℤ) = 4 by norm_num, one_mul, h3' i] at h4
  rw [h4]
  have hci := hc i
  rcases hall_mem i with hi | hi | hi | hi
  · have heq : i = iA := hinj i iA (hi.trans hiA_q.symm)
    rw [hi, heq, hiA_c]; simp only [Nat.cast_ofNat]; split_ifs <;> (ring_nf; decide)
  · rw [hi]; split_ifs <;> (ring_nf; generalize c i = ci at hci ⊢; interval_cases ci <;> decide)
  · rw [hi]; split_ifs <;> (ring_nf; generalize c i = ci at hci ⊢; interval_cases ci <;> decide)
  · have heq : i = iB := hinj i iB (hi.trans hiB_q.symm)
    rw [hi, heq, hiB_c]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)

lemma υ2 (m : ℕ) (d : Fin 3 → ℤ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ γ5 (Finset.univ.image fun i => q m ((j : ℤ) * d i)) 4 := by
  by_cases h1 : γ5 (Finset.univ.image fun i => q m ((1 : ℤ) * d i)) 4
  · exact ⟨1, by decide, by decide, h1⟩
  have himg : (Finset.univ.image fun i : Fin 3 => q m ((1 : ℤ) * d i)) =
      {q m (d 0), q m (d 1), q m (d 2)} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, one_mul]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [himg] at h1
  set a0 := q m (d 0)
  have h1' : ¬ γ5 {0, q m (d 1) - a0, q m (d 2) - a0} 4 := by
    intro h
    apply h1
    rw [← ο8 _ a0 4]
    convert h using 1
    ext x; simp [a0]
  obtain ⟨s0, hs0⟩ := τ0 _ _ h1'
  set s := s0 + a0
  rcases hs0 with hs0 | hs0
  · refine ⟨2, by decide, by decide, 2 * s, ?_⟩
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨c, hc, hq2⟩ := γ8 m (k := 2) (by decide) (d i)
    simp only [Nat.cast_ofNat] at hq2
    rw [hq2]
    have hmem : q m (d i) - a0 ∈ ({0, q m (d 1) - a0, q m (d 2) - a0} : Finset (ZMod 7)) := by
      fin_cases i <;> simp [a0]
    rw [hs0] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · have hi : q m (d i) = s := by linear_combination h
      rw [hi]; ring_nf; interval_cases c <;> decide
    · have hi : q m (d i) = s + 1 := by linear_combination h
      rw [hi]; ring_nf; interval_cases c <;> decide
    · have hi : q m (d i) = s + 4 := by linear_combination h
      rw [hi]; ring_nf; interval_cases c <;> decide
  · have hall_mem : ∀ i : Fin 3, q m (d i) = s ∨ q m (d i) = s + 2 ∨ q m (d i) = s + 4 := by
      intro i
      have hmem : q m (d i) - a0 ∈ ({0, q m (d 1) - a0, q m (d 2) - a0} : Finset (ZMod 7)) := by
        fin_cases i <;> simp [a0]
      rw [hs0] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; linear_combination h
    have hinj : ∀ i j : Fin 3, q m (d i) = q m (d j) → i = j := by
      intro i j hij
      by_contra hne
      have hcard : ({q m (d 0), q m (d 1), q m (d 2)} : Finset (ZMod 7)).card ≤ 2 := by
        have heq : ({q m (d 0), q m (d 1), q m (d 2)} : Finset (ZMod 7)) =
            (Finset.univ.erase j).image (fun k => q m (d k)) := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true]
          constructor
          · intro hx
            have : ∃ k : Fin 3, q m (d k) = x := by
              rcases hx with rfl | rfl | rfl
              exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
            obtain ⟨k, rfl⟩ := this
            by_cases hkj : k = j
            · exact ⟨i, hne, by rw [hkj, hij]⟩
            · exact ⟨k, hkj, rfl⟩
          · rintro ⟨k, _, rfl⟩; fin_cases k <;> simp
        rw [heq]; exact (Finset.card_image_le).trans (by simp)
      have hcard3 : ({q m (d 0), q m (d 1), q m (d 2)} : Finset (ZMod 7)).card = 3 := by
        have : ({0, q m (d 1) - a0, q m (d 2) - a0} : Finset (ZMod 7)).card = 3 := by
          rw [hs0]
          have hfin : ∀ u : ZMod 7, ({u, u + 2, u + 4} : Finset (ZMod 7)).card = 3 := by decide
          exact hfin s0
        have himg' : ({0, q m (d 1) - a0, q m (d 2) - a0} : Finset (ZMod 7)) =
            ({q m (d 0), q m (d 1), q m (d 2)} : Finset (ZMod 7)).image (· - a0) := by
          ext x; simp [a0]
        rw [himg', Finset.card_image_of_injective _ (fun x y hxy => sub_left_inj.mp hxy)] at this
        exact this
      omega
    choose c hc h3 using fun i : Fin 3 => γ8 m (k := 3) (by decide) (d i)
    have h3' : ∀ i, q m ((3 : ℤ) * d i) = 3 * q m (d i) + (c i : ZMod 7) := fun i => by simpa using h3 i
    by_cases hA : ∀ i : Fin 3, q m (d i) = s → c i ≠ 2
    · refine ⟨3, by decide, by decide, 3 * s + 5, ?_⟩
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [h3' i]
      have hci := hc i
      rcases hall_mem i with hi | hi | hi
      · have hne2 := hA i hi
        rw [hi]; ring_nf
        generalize c i = ci at hci hne2 ⊢; interval_cases ci <;> first | exact absurd rfl hne2 | decide
      · rw [hi]; ring_nf
        generalize c i = ci at hci ⊢; interval_cases ci <;> decide
      · rw [hi]; ring_nf
        generalize c i = ci at hci ⊢; interval_cases ci <;> decide
    push_neg at hA
    obtain ⟨iA, hiA_q, hiA_c⟩ := hA
    by_cases hB : ∀ i : Fin 3, q m (d i) = s + 4 → c i ≠ 0
    · refine ⟨3, by decide, by decide, 3 * s + 6, ?_⟩
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [h3' i]
      have hci := hc i
      rcases hall_mem i with hi | hi | hi
      · have heq : i = iA := hinj i iA (hi.trans hiA_q.symm)
        rw [hi, heq, hiA_c]; simp only [Nat.cast_ofNat]; ring_nf; decide
      · rw [hi]; ring_nf
        generalize c i = ci at hci ⊢; interval_cases ci <;> decide
      · have hne0 := hB i hi
        rw [hi]; ring_nf
        generalize c i = ci at hci hne0 ⊢; interval_cases ci <;> first | exact absurd rfl hne0 | decide
    push_neg at hB
    obtain ⟨iB, hiB_q, hiB_c⟩ := hB
    refine ⟨4, by decide, by decide, 4 * s + 1, ?_⟩
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Nat.cast_ofNat] at hx
    obtain ⟨i, rfl⟩ := hx
    have h4 := ε4 m 3 1 (d i)
    rw [show (3 + 1 : ℤ) = 4 by norm_num, one_mul, h3' i] at h4
    rw [h4]
    have hci := hc i
    rcases hall_mem i with hi | hi | hi
    · have heq : i = iA := hinj i iA (hi.trans hiA_q.symm)
      rw [hi, heq, hiA_c]; simp only [Nat.cast_ofNat]; split_ifs <;> (ring_nf; decide)
    · rw [hi]; split_ifs <;> (ring_nf; generalize c i = ci at hci ⊢; interval_cases ci <;> decide)
    · have heq : i = iB := hinj i iB (hi.trans hiB_q.symm)
      rw [hi, heq, hiB_c]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)

lemma υ3 (m : ℕ) (x y : ℤ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ γ5 {q m ((j : ℤ) * x), q m ((j : ℤ) * y)} 2 := by
  by_cases h1 : γ5 {q m ((1 : ℤ) * x), q m ((1 : ℤ) * y)} 2
  · exact ⟨1, by decide, by decide, h1⟩
  have hstep : ∀ a b : ZMod 7, ¬ γ5 {a, b} 2 →
      (b = a + 2 ∨ b = a + 3) ∨ (a = b + 2 ∨ a = b + 3) := by decide
  have hsymm : ∀ u v : ℤ, q m v = q m u + 2 ∨ q m v = q m u + 3 →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ γ5 {q m ((j : ℤ) * u), q m ((j : ℤ) * v)} 2 := by
    intro u v huv
    set s := q m u with hs_def
    rcases huv with huv | huv
    · obtain ⟨c0, hc0, h3u⟩ := γ8 m (k := 3) (by decide) u
      obtain ⟨c1, hc1, h3v⟩ := γ8 m (k := 3) (by decide) v
      simp only [Nat.cast_ofNat] at h3u h3v
      rw [← hs_def] at h3u
      rw [huv] at h3v
      by_cases h3ok : γ5 {q m ((3 : ℤ) * u), q m ((3 : ℤ) * v)} 2
      · exact ⟨3, by decide, by decide, h3ok⟩
      have hbad3 : (c0 = 1 ∧ c1 = 0) ∨ (c0 = 2 ∧ c1 = 1) ∨ (c0 = 2 ∧ c1 = 0) := by
        by_contra hnot
        apply h3ok
        have hfin : ∀ (a b : Fin 3),
            ¬ ((a.val = 1 ∧ b.val = 0) ∨ (a.val = 2 ∧ b.val = 1) ∨ (a.val = 2 ∧ b.val = 0)) →
            ∃ t : ZMod 7, ((a.val : ZMod 7) - t).val < 2 ∧ ((6 + (b.val : ZMod 7)) - t).val < 2 := by
          decide
        obtain ⟨t, ht0, ht1⟩ := hfin ⟨c0, hc0⟩ ⟨c1, hc1⟩ hnot
        refine ⟨3 * s + t, ?_⟩
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h3u, show 3 * s + (c0 : ZMod 7) - (3 * s + t) = (c0 : ZMod 7) - t by ring]; exact ht0
        · rw [h3v, show 3 * (s + 2) + (c1 : ZMod 7) - (3 * s + t) = (6 + (c1 : ZMod 7)) - t by ring]; exact ht1
      by_cases h4ok : γ5 {q m ((4 : ℤ) * u), q m ((4 : ℤ) * v)} 2
      · exact ⟨4, by decide, by decide, h4ok⟩
      have h4u := ε4 m 3 1 u
      have h4v := ε4 m 3 1 v
      rw [show (3 + 1 : ℤ) = 4 by norm_num, one_mul, ← hs_def] at h4u
      rw [show (3 + 1 : ℤ) = 4 by norm_num, one_mul, huv] at h4v
      rcases hbad3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso; apply h4ok; refine ⟨4 * s + 1, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h4u, h3u]; simp only [Nat.cast_one]; split_ifs <;> (ring_nf; decide)
        · rw [h4v, h3v]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)
      · exfalso; apply h4ok; refine ⟨4 * s + 2, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h4u, h3u]; simp only [Nat.cast_ofNat]; split_ifs <;> (ring_nf; decide)
        · rw [h4v, h3v]; simp only [Nat.cast_one]; split_ifs <;> (ring_nf; decide)
      · have h4u_eq : q m (4 * u) = 4 * s + 3 := by
          by_contra hne
          apply h4ok; refine ⟨4 * s + 1, ?_⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rw [h4u, h3u] at hne ⊢; simp only [Nat.cast_ofNat] at hne ⊢; split_ifs at hne ⊢
            · ring_nf; decide
            · exfalso; apply hne; ring
          · rw [h4v, h3v]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)
        have h4v_eq : q m (4 * v) = 4 * s + 1 := by
          by_contra hne
          apply h4ok; refine ⟨4 * s + 2, ?_⟩
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · rw [h4u_eq]; ring_nf; decide
          · rw [h4v, h3v] at hne ⊢; simp only [Nat.cast_zero] at hne ⊢; split_ifs at hne ⊢
            · exfalso; apply hne; ring_nf; rw [show (8 : ZMod 7) = 1 from rfl]
            · ring_nf; decide
        refine ⟨5, by decide, by decide, 5 * s + 3, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat] at hz
        rcases hz with rfl | rfl
        · have h5u := ε4 m 4 1 u
          rw [show (4 + 1 : ℤ) = 5 by norm_num, one_mul, h4u_eq, ← hs_def] at h5u
          rw [h5u]; split_ifs <;> (ring_nf; decide)
        · have h5v := ε4 m 4 1 v
          rw [show (4 + 1 : ℤ) = 5 by norm_num, one_mul, h4v_eq, huv] at h5v
          rw [h5v]; split_ifs <;> (ring_nf; decide)
    · by_cases h2ok : γ5 {q m ((2 : ℤ) * u), q m ((2 : ℤ) * v)} 2
      · exact ⟨2, by decide, by decide, h2ok⟩
      obtain ⟨c0, hc0, h2u⟩ := γ8 m (k := 2) (by decide) u
      obtain ⟨c1, hc1, h2v⟩ := γ8 m (k := 2) (by decide) v
      simp only [Nat.cast_ofNat] at h2u h2v
      rw [← hs_def] at h2u
      rw [huv] at h2v
      have hc01 : c0 = 1 ∧ c1 = 0 := by
        by_contra hnot
        apply h2ok
        have hfin : ∀ a b : Fin 2, ¬ (a.val = 1 ∧ b.val = 0) →
            ∃ t : ZMod 7, ((a.val : ZMod 7) - t).val < 2 ∧ ((6 + (b.val : ZMod 7)) - t).val < 2 := by
          decide
        obtain ⟨t, ht0, ht1⟩ := hfin ⟨c0, hc0⟩ ⟨c1, hc1⟩ hnot
        refine ⟨2 * s + t, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h2u, show 2 * s + (c0 : ZMod 7) - (2 * s + t) = (c0 : ZMod 7) - t by ring]; exact ht0
        · rw [h2v, show 2 * (s + 3) + (c1 : ZMod 7) - (2 * s + t) = (6 + (c1 : ZMod 7)) - t by ring]; exact ht1
      rcases hc01 with ⟨rfl, rfl⟩
      by_cases h3ok : γ5 {q m ((3 : ℤ) * u), q m ((3 : ℤ) * v)} 2
      · exact ⟨3, by decide, by decide, h3ok⟩
      have h3u := ε4 m 2 1 u
      have h3v := ε4 m 2 1 v
      rw [show (2 + 1 : ℤ) = 3 by norm_num, one_mul, h2u, ← hs_def] at h3u
      rw [show (2 + 1 : ℤ) = 3 by norm_num, one_mul, h2v, huv] at h3v
      have h3u_eq : q m (3 * u) = 3 * s + 1 := by
        by_contra hne
        apply h3ok; refine ⟨3 * s + 2, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h3u] at hne ⊢; simp only [Nat.cast_one] at hne ⊢; split_ifs at hne ⊢
          · exfalso; apply hne; ring
          · ring_nf; decide
        · rw [h3v]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)
      have h3v_eq : q m (3 * v) = 3 * s + 3 := by
        by_contra hne
        apply h3ok; refine ⟨3 * s + 1, ?_⟩
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · rw [h3u_eq]; ring_nf; decide
        · rw [h3v] at hne ⊢; simp only [Nat.cast_zero] at hne ⊢; split_ifs at hne ⊢
          · ring_nf; decide
          · exfalso; apply hne; ring_nf; rw [show (10 : ZMod 7) = 3 from rfl]
      refine ⟨5, by decide, by decide, 5 * s + 2, ?_⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton, Nat.cast_ofNat] at hz
      rcases hz with rfl | rfl
      · have h5u := ε4 m 2 3 u
        rw [show (2 + 3 : ℤ) = 5 by norm_num, h2u, h3u_eq] at h5u
        rw [h5u]; simp only [Nat.cast_one]; split_ifs <;> (ring_nf; decide)
      · have h5v := ε4 m 2 3 v
        rw [show (2 + 3 : ℤ) = 5 by norm_num, h2v, h3v_eq] at h5v
        rw [h5v]; simp only [Nat.cast_zero]; split_ifs <;> (ring_nf; decide)
  rw [one_mul, one_mul] at h1
  rcases hstep (q m x) (q m y) h1 with h | h
  · exact hsymm x y h
  · obtain ⟨j, hj1, hj5, hj⟩ := hsymm y x h
    refine ⟨j, hj1, hj5, ?_⟩
    simpa [Finset.pair_comm] using hj

/-- Finite `ZMod 7` rotation lemma for Section 5 (Cases 1, 2, 3). -/
lemma υ4 (s : ZMod 7) (hs : s ≠ 0) (a : Fin 4 → ZMod 7)
    (harc : γ5 (Finset.univ.image a) 5) :
    ∃ k : ZMod 7, ∀ i : Fin 4, a i + k * s ≠ 0 ∧ a i + k * s ≠ 6 := by
  have hfin : ∀ z : ZMod 7, z.val < 5 → z + 1 ≠ 0 ∧ z + 1 ≠ 6 := by decide
  obtain ⟨t, ht⟩ := harc
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨(1 - t) * s⁻¹, fun i => ?_⟩
  have hi : (a i - t).val < 5 := ht (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
  have heq : a i + (1 - t) * s⁻¹ * s = (a i - t) + 1 := by
    rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]; ring
  rw [heq]
  exact hfin (a i - t) hi

lemma υ5 (s r : ZMod 7) (hs : s ≠ 0) (hr : r = 2 * s ∨ r = 4 * s)
    (a : Fin 3 → ZMod 7) (b : ZMod 7) (harc : γ5 (Finset.univ.image a) 4) :
    ∃ k : ZMod 7, (∀ i : Fin 3, a i + k * s ≠ 0 ∧ a i + k * s ≠ 6) ∧
      (b + k * r ≠ 0 ∧ b + k * r ≠ 6) := by
  have hfin : ∀ (u : ZMod 7) (c : ZMod 7), (u = 2 ∨ u = 4) →
      ∃ d : ZMod 7, (d = 0 ∨ d = 1) ∧ c + d * u ≠ 0 ∧ c + d * u ≠ 6 := by decide
  have hfin2 : ∀ (z d : ZMod 7), z.val < 4 → (d = 0 ∨ d = 1) →
      z + 1 + d ≠ 0 ∧ z + 1 + d ≠ 6 := by decide
  obtain ⟨t, ht⟩ := harc
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let u : ZMod 7 := r * s⁻¹
  have hu : u = 2 ∨ u = 4 := by
    rcases hr with rfl | rfl
    · left; simp [u, mul_assoc, mul_inv_cancel₀ hs]
    · right; simp [u, mul_assoc, mul_inv_cancel₀ hs]
  obtain ⟨d, hd, hb0, hb6⟩ := hfin u (b + (1 - t) * s⁻¹ * r) hu
  refine ⟨(1 - t + d) * s⁻¹, fun i => ?_, ?_⟩
  · have hi : (a i - t).val < 4 := ht (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
    have heq : a i + (1 - t + d) * s⁻¹ * s = (a i - t) + 1 + d := by
      rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]; ring
    rw [heq]
    exact hfin2 (a i - t) d hi hd
  · have heq : b + (1 - t + d) * s⁻¹ * r = (b + (1 - t) * s⁻¹ * r) + d * u := by
      simp only [u]; ring
    rw [heq]
    exact ⟨hb0, hb6⟩

lemma υ6 (s r1 r2 : ZMod 7) (hs : s ≠ 0)
    (hr : (r1 = 2 * s ∧ r2 = 2 * s) ∨ (r1 = 2 * s ∧ r2 = 4 * s))
    (a0 a1 b1 b2 : ZMod 7) (harc : γ5 {a0, a1} 2) :
    ∃ k : ZMod 7,
      (a0 + k * s ≠ 0 ∧ a0 + k * s ≠ 6) ∧
      (a1 + k * s ≠ 0 ∧ a1 + k * s ≠ 6) ∧
      (b1 + k * r1 ≠ 0 ∧ b1 + k * r1 ≠ 6) ∧
      (b2 + k * r2 ≠ 0 ∧ b2 + k * r2 ≠ 6) := by
  have hfin : ∀ (u1 u2 c1 c2 : ZMod 7), ((u1 = 2 ∧ u2 = 2) ∨ (u1 = 2 ∧ u2 = 4)) →
      ∃ d : ZMod 7, (d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) ∧
        c1 + d * u1 ≠ 0 ∧ c1 + d * u1 ≠ 6 ∧ c2 + d * u2 ≠ 0 ∧ c2 + d * u2 ≠ 6 := by decide
  have hfin2 : ∀ (z d : ZMod 7), z.val < 2 → (d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3) →
      z + 1 + d ≠ 0 ∧ z + 1 + d ≠ 6 := by decide
  obtain ⟨t, ht⟩ := harc
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  let u1 : ZMod 7 := r1 * s⁻¹
  let u2 : ZMod 7 := r2 * s⁻¹
  have hu : (u1 = 2 ∧ u2 = 2) ∨ (u1 = 2 ∧ u2 = 4) := by
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; exact ⟨by simp [u1, mul_assoc, mul_inv_cancel₀ hs], by simp [u2, mul_assoc, mul_inv_cancel₀ hs]⟩
    · right; exact ⟨by simp [u1, mul_assoc, mul_inv_cancel₀ hs], by simp [u2, mul_assoc, mul_inv_cancel₀ hs]⟩
  obtain ⟨d, hd, h10, h16, h20, h26⟩ :=
    hfin u1 u2 (b1 + (1 - t) * s⁻¹ * r1) (b2 + (1 - t) * s⁻¹ * r2) hu
  refine ⟨(1 - t + d) * s⁻¹, ?_, ?_, ?_, ?_⟩
  · have hi : (a0 - t).val < 2 := ht a0 (by simp)
    have heq : a0 + (1 - t + d) * s⁻¹ * s = (a0 - t) + 1 + d := by
      rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]; ring
    rw [heq]; exact hfin2 (a0 - t) d hi hd
  · have hi : (a1 - t).val < 2 := ht a1 (by simp)
    have heq : a1 + (1 - t + d) * s⁻¹ * s = (a1 - t) + 1 + d := by
      rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]; ring
    rw [heq]; exact hfin2 (a1 - t) d hi hd
  · have heq : b1 + (1 - t + d) * s⁻¹ * r1 = (b1 + (1 - t) * s⁻¹ * r1) + d * u1 := by
      simp only [u1]; ring
    rw [heq]; exact ⟨h10, h16⟩
  · have heq : b2 + (1 - t + d) * s⁻¹ * r2 = (b2 + (1 - t) * s⁻¹ * r2) + d * u2 := by
      simp only [u2]; ring
    rw [heq]; exact ⟨h20, h26⟩

/-- Core theorem of Barajas-Serra Section 5: any 4 integers coprime to 7 can be placed outside
`{0, 6}` using `j ∈ {1..5}` and `lamLevel m 0 k`. -/
theorem ο9 {m : ℕ} (hm : 1 ≤ m) (d : Fin 4 → ℤ) (hd : ∀ i : Fin 4, ¬ (7 : ℤ) ∣ d i) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ ∃ k : ℤ,
      ∀ i : Fin 4, q m (ε m 0 k * ((j : ℤ) * d i)) ≠ 0 ∧
        q m (ε m 0 k * ((j : ℤ) * d i)) ≠ 6 := by
  -- Fold signs so every `(e i : ZMod 7) ∈ {1, 2, 4}`
  let e : Fin 4 → ℤ := fun i =>
    if (d i : ZMod 7) = 1 ∨ (d i : ZMod 7) = 2 ∨ (d i : ZMod 7) = 4 then d i else -d i
  have he_class : ∀ i, (e i : ZMod 7) = 1 ∨ (e i : ZMod 7) = 2 ∨ (e i : ZMod 7) = 4 := by
    intro i
    dsimp only [e]
    have hne : (d i : ZMod 7) ≠ 0 := fun h => hd i ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    split_ifs with h
    · exact h
    · rw [Int.cast_neg]
      generalize (d i : ZMod 7) = z at hne h ⊢
      revert z hne h; decide
  have he_dvd : ∀ i, ¬ (7 : ℤ) ∣ e i := by
    intro i h
    have h0 : (e i : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    rcases he_class i with h1 | h1 | h1 <;> rw [h1] at h0 <;> exact absurd h0 (by decide)
  -- Recover `d i` from `e i` via `q_neg_of_not_dvd`
  suffices hsuff : ∃ j : ℕ, 1 ≤ j ∧ j ≤ 5 ∧ ∃ k : ℤ,
      ∀ i : Fin 4, q m (ε m 0 k * ((j : ℤ) * e i)) ≠ 0 ∧
        q m (ε m 0 k * ((j : ℤ) * e i)) ≠ 6 by
    obtain ⟨j, hj1, hj5, k, hk⟩ := hsuff
    refine ⟨j, hj1, hj5, k, fun i => ?_⟩
    have hi := hk i
    dsimp only [e] at hi
    split_ifs at hi with hc
    · exact hi
    · have hnd : ¬ M m ∣ ε m 0 k * ((j : ℤ) * d i) := by
        intro hdiv
        have h7 : (7 : ℤ) ∣ ε m 0 k * ((j : ℤ) * d i) :=
          dvd_trans (dvd_pow_self (7 : ℤ) (by omega)) hdiv
        have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
        rcases hp7.dvd_or_dvd h7 with h7l | h7jd
        · exact θ (by omega) k h7l
        · rcases hp7.dvd_or_dvd h7jd with h7j | h7d
          · have : (7 : ℤ) ∣ (j : ℤ) := h7j
            omega
          · exact hd i h7d
      have hneg : ε m 0 k * ((j : ℤ) * -d i) = -(ε m 0 k * ((j : ℤ) * d i)) := by ring
      rw [hneg, η5 m hnd] at hi
      generalize q m (ε m 0 k * ((j : ℤ) * d i)) = z at hi ⊢
      revert z hi; decide
  -- Partition Fin 4 by residue class in `{1, 2, 4}` via `Finset.card`
  have hpart : ∀ c : Fin 4 → ZMod 7, (∀ i, c i = 1 ∨ c i = 2 ∨ c i = 4) →
      (∃ s : ZMod 7, s ≠ 0 ∧ ∀ i, c i = s) ∨
      (∃ s : ZMod 7, ∃ p : Fin 4 ≃ Fin 4, s ≠ 0 ∧ c (p 0) = s ∧ c (p 1) = s ∧ c (p 2) = s ∧
        (c (p 3) = 2 * s ∨ c (p 3) = 4 * s)) ∨
      (∃ s : ZMod 7, ∃ p : Fin 4 ≃ Fin 4, s ≠ 0 ∧ c (p 0) = s ∧ c (p 1) = s ∧
        ((c (p 2) = 2 * s ∧ c (p 3) = 2 * s) ∨ (c (p 2) = 2 * s ∧ c (p 3) = 4 * s))) := by
    intro c hc
    let cnt : ZMod 7 → ℕ := fun s => (Finset.univ.filter fun i : Fin 4 => c i = s).card
    have hsum : cnt 1 + cnt 2 + cnt 4 = 4 := by
      have h12 : Disjoint (Finset.univ.filter fun i : Fin 4 => c i = 1)
          (Finset.univ.filter fun i : Fin 4 => c i = 2) :=
        Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
      have h124 : Disjoint ((Finset.univ.filter fun i : Fin 4 => c i = 1) ∪
          (Finset.univ.filter fun i : Fin 4 => c i = 2))
          (Finset.univ.filter fun i : Fin 4 => c i = 4) := by
        rw [Finset.disjoint_union_left]
        exact ⟨Finset.disjoint_filter.mpr fun i _ h1 h4 => by rw [h1] at h4; exact absurd h4 (by decide),
               Finset.disjoint_filter.mpr fun i _ h2 h4 => by rw [h2] at h4; exact absurd h4 (by decide)⟩
      have hunion : ((Finset.univ.filter fun i : Fin 4 => c i = 1) ∪
          (Finset.univ.filter fun i : Fin 4 => c i = 2)) ∪
          (Finset.univ.filter fun i : Fin 4 => c i = 4) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases hc i with h | h | h
        · left; left; exact h
        · left; right; exact h
        · right; exact h
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint h124, Finset.card_union_of_disjoint h12] at hcard
      simpa [cnt] using hcard
    have h4_of_cnt : ∀ s : ZMod 7, s ≠ 0 → cnt s = 4 → ∃ s' : ZMod 7, s' ≠ 0 ∧ ∀ i, c i = s' := by
      intro s hs hcs
      refine ⟨s, hs, fun i => ?_⟩
      have heq : (Finset.univ.filter fun j : Fin 4 => c j = s) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [cnt] using hcs.ge)
      have hi : i ∈ (Finset.univ.filter fun j : Fin 4 => c j = s) := by rw [heq]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have h3_of_cnt : ∀ s : ZMod 7, (s = 1 ∨ s = 2 ∨ s = 4) → cnt s = 3 →
        ∃ s' : ZMod 7, ∃ p : Fin 4 ≃ Fin 4, s' ≠ 0 ∧ c (p 0) = s' ∧ c (p 1) = s' ∧ c (p 2) = s' ∧
          (c (p 3) = 2 * s' ∨ c (p 3) = 4 * s') := by
      intro s hs hcs
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl | rfl <;> decide
      obtain ⟨a, b, d', hab, had', hbd', hS⟩ := Finset.card_eq_three.mp hcs
      have hcomp_card : (Finset.univ \ ({a, b, d'} : Finset (Fin 4))).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ]
        have : ({a, b, d'} : Finset (Fin 4)).card = 3 := by rw [← hS]; exact hcs
        simp [this]
      obtain ⟨e', he'⟩ := Finset.card_eq_one.mp hcomp_card
      have he'_mem : e' ∈ Finset.univ \ ({a, b, d'} : Finset (Fin 4)) := by rw [he']; simp
      have hae : a ≠ e' := fun h => by subst h; simp at he'_mem
      have hbe : b ≠ e' := fun h => by subst h; simp at he'_mem
      have hde : d' ≠ e' := fun h => by subst h; simp at he'_mem
      let f : Fin 4 → Fin 4 := ![a, b, d', e']
      have hfinj : Function.Injective f := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢ <;>
          first | rfl | exact absurd hxy hab | exact absurd hxy.symm hab |
                  exact absurd hxy had' | exact absurd hxy.symm had' |
                  exact absurd hxy hbd' | exact absurd hxy.symm hbd' |
                  exact absurd hxy hae | exact absurd hxy.symm hae |
                  exact absurd hxy hbe | exact absurd hxy.symm hbe |
                  exact absurd hxy hde | exact absurd hxy.symm hde
      let p : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      have hmemS : ∀ x, x ∈ ({a, b, d'} : Finset (Fin 4)) → c x = s := fun x hx => by
        rw [← hS] at hx; exact (Finset.mem_filter.mp hx).2
      have hneS : c e' ≠ s := by
        intro h
        have : e' ∈ ({a, b, d'} : Finset (Fin 4)) := by rw [← hS]; simp [h]
        simp [this] at he'_mem
      refine ⟨s, p, hs0, hmemS a (by simp), hmemS b (by simp), hmemS d' (by simp), ?_⟩
      change c e' = 2 * s ∨ c e' = 4 * s
      rcases hs with rfl | rfl | rfl <;> rcases hc e' with hec | hec | hec <;>
        rw [hec] at hneS ⊢ <;> first | exact absurd rfl hneS | (left; decide) | (right; decide)
    have h2_of_cnt : ∀ s : ZMod 7, (s = 1 ∨ s = 2 ∨ s = 4) → cnt s = 2 → 1 ≤ cnt (2 * s) →
        ∃ s' : ZMod 7, ∃ p : Fin 4 ≃ Fin 4, s' ≠ 0 ∧ c (p 0) = s' ∧ c (p 1) = s' ∧
          ((c (p 2) = 2 * s' ∧ c (p 3) = 2 * s') ∨ (c (p 2) = 2 * s' ∧ c (p 3) = 4 * s')) := by
      intro s hs hcs hc2s
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl | rfl <;> decide
      obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.mp hcs
      have hcomp_card : (Finset.univ \ ({a, b} : Finset (Fin 4))).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_univ]
        have : ({a, b} : Finset (Fin 4)).card = 2 := by rw [← hS]; exact hcs
        simp [this]
      obtain ⟨u, v, huv, hC⟩ := Finset.card_eq_two.mp hcomp_card
      have hu_mem : u ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hC]; simp
      have hv_mem : v ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hC]; simp
      have hmemS : ∀ x, x ∈ ({a, b} : Finset (Fin 4)) → c x = s := fun x hx => by
        rw [← hS] at hx; exact (Finset.mem_filter.mp hx).2
      have hneS : ∀ x, x ∈ ({u, v} : Finset (Fin 4)) → c x ≠ s := fun x hx h => by
        have h1 : x ∈ ({a, b} : Finset (Fin 4)) := by rw [← hS]; simp [h]
        have h2 : x ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hC]; exact hx
        simp [h1] at h2
      have h2_or_4 : ∀ x, x ∈ ({u, v} : Finset (Fin 4)) → c x = 2 * s ∨ c x = 4 * s := fun x hx => by
        have hne := hneS x hx
        rcases hs with rfl | rfl | rfl <;> rcases hc x with hcx | hcx | hcx <;>
          rw [hcx] at hne ⊢ <;> first | exact absurd rfl hne | (left; decide) | (right; decide)
      -- At least one of `u, v` has `c = 2 * s`
      have hex2 : c u = 2 * s ∨ c v = 2 * s := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < cnt (2 * s))
        have hcx : c x = 2 * s := (Finset.mem_filter.mp hx).2
        have hxne : x ∉ ({a, b} : Finset (Fin 4)) := fun h => by
          have h1 := hmemS x h; rw [hcx] at h1
          rcases hs with rfl | rfl | rfl <;> exact absurd h1 (by decide)
        have hxin : x ∈ ({u, v} : Finset (Fin 4)) := by rw [← hC]; simp [hxne]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxin
        rcases hxin with rfl | rfl
        · left; exact hcx
        · right; exact hcx
      have hbuild : ∀ d' e' : Fin 4, d' ≠ e' → d' ∈ ({u, v} : Finset (Fin 4)) →
          e' ∈ ({u, v} : Finset (Fin 4)) → c d' = 2 * s →
          ∃ p : Fin 4 ≃ Fin 4, c (p 0) = s ∧ c (p 1) = s ∧
            ((c (p 2) = 2 * s ∧ c (p 3) = 2 * s) ∨ (c (p 2) = 2 * s ∧ c (p 3) = 4 * s)) := by
        intro d' e' hde hd_in he_in hcd
        have hd_diff : d' ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hC]; exact hd_in
        have he_diff : e' ∈ Finset.univ \ ({a, b} : Finset (Fin 4)) := by rw [hC]; exact he_in
        have had' : a ≠ d' := fun h => by subst h; simp at hd_diff
        have hbd' : b ≠ d' := fun h => by subst h; simp at hd_diff
        have hae' : a ≠ e' := fun h => by subst h; simp at he_diff
        have hbe' : b ≠ e' := fun h => by subst h; simp at he_diff
        let f : Fin 4 → Fin 4 := ![a, b, d', e']
        have hfinj : Function.Injective f := by
          intro x y hxy
          fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢ <;>
            first | rfl | exact absurd hxy hab | exact absurd hxy.symm hab |
                    exact absurd hxy had' | exact absurd hxy.symm had' |
                    exact absurd hxy hbd' | exact absurd hxy.symm hbd' |
                    exact absurd hxy hae' | exact absurd hxy.symm hae' |
                    exact absurd hxy hbe' | exact absurd hxy.symm hbe' |
                    exact absurd hxy hde | exact absurd hxy.symm hde
        let p : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        refine ⟨p, hmemS a (by simp), hmemS b (by simp), ?_⟩
        change (c d' = 2 * s ∧ c e' = 2 * s) ∨ (c d' = 2 * s ∧ c e' = 4 * s)
        rcases h2_or_4 e' he_in with hce | hce
        · left; exact ⟨hcd, hce⟩
        · right; exact ⟨hcd, hce⟩
      rcases hex2 with hcu | hcv
      · obtain ⟨p, hp⟩ := hbuild u v huv (by simp) (by simp) hcu
        exact ⟨s, p, hs0, hp⟩
      · obtain ⟨p, hp⟩ := hbuild v u huv.symm (by simp) (by simp) hcv
        exact ⟨s, p, hs0, hp⟩
    by_cases h14 : cnt 1 = 4
    · exact Or.inl (h4_of_cnt 1 (by decide) h14)
    by_cases h24 : cnt 2 = 4
    · exact Or.inl (h4_of_cnt 2 (by decide) h24)
    by_cases h44 : cnt 4 = 4
    · exact Or.inl (h4_of_cnt 4 (by decide) h44)
    by_cases h13 : cnt 1 = 3
    · exact Or.inr (Or.inl (h3_of_cnt 1 (Or.inl rfl) h13))
    by_cases h23 : cnt 2 = 3
    · exact Or.inr (Or.inl (h3_of_cnt 2 (Or.inr (Or.inl rfl)) h23))
    by_cases h43 : cnt 4 = 3
    · exact Or.inr (Or.inl (h3_of_cnt 4 (Or.inr (Or.inr rfl)) h43))
    -- Now every count is `≤ 2` and sums to `4`, so at least one is `2` with `2*s` count `≥ 1`!
    right; right
    by_cases h12 : cnt 1 = 2 ∧ 1 ≤ cnt 2
    · exact h2_of_cnt 1 (Or.inl rfl) h12.1 (by simpa using h12.2)
    by_cases h22 : cnt 2 = 2 ∧ 1 ≤ cnt 4
    · exact h2_of_cnt 2 (Or.inr (Or.inl rfl)) h22.1 (by simpa [show (2 : ZMod 7) * 2 = 4 by decide] using h22.2)
    have h42 : cnt 4 = 2 ∧ 1 ≤ cnt 1 := by omega
    exact h2_of_cnt 4 (Or.inr (Or.inr rfl)) h42.1 (by simpa [show (2 : ZMod 7) * 4 = 1 by decide] using h42.2)
  have hzmul : ∀ a b : ZMod 7, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
  have hznat : ∀ j : ℕ, 1 ≤ j → j ≤ 5 → (j : ZMod 7) ≠ 0 := fun j h1 h5 => by
    interval_cases j <;> decide
  rcases hpart (fun i => (e i : ZMod 7)) he_class with
    ⟨s, hs, hall⟩ | ⟨s, p, hs, h0, h1, h2, h3⟩ | ⟨s, p, hs, h0, h1, h23⟩
  · -- Case 1: `|A_s| = 4`
    obtain ⟨j, hj1, hj5, harc⟩ := υ1 m e
    have hjs : ((j : ZMod 7) * s) ≠ 0 := hzmul _ _ (hznat j hj1 hj5) hs
    obtain ⟨kZ, hkZ⟩ := υ4 ((j : ZMod 7) * s) hjs (fun i => q m ((j : ℤ) * e i)) harc
    refine ⟨j, hj1, hj5, (kZ.val : ℤ), fun i => ?_⟩
    rw [ν8, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast, hall i]
    exact hkZ i
  · -- Case 2: `|A_s| = 3`
    let e3 : Fin 3 → ℤ := ![e (p 0), e (p 1), e (p 2)]
    obtain ⟨j, hj1, hj5, harc⟩ := υ2 m e3
    have hjs : ((j : ZMod 7) * s) ≠ 0 := hzmul _ _ (hznat j hj1 hj5) hs
    have hr : (j : ZMod 7) * (e (p 3) : ZMod 7) = 2 * ((j : ZMod 7) * s) ∨
        (j : ZMod 7) * (e (p 3) : ZMod 7) = 4 * ((j : ZMod 7) * s) := by
      rcases h3 with h3 | h3
      · left; rw [h3]; ring
      · right; rw [h3]; ring
    obtain ⟨kZ, hk3, hk4⟩ := υ5 ((j : ZMod 7) * s) ((j : ZMod 7) * (e (p 3) : ZMod 7))
      hjs hr (fun i => q m ((j : ℤ) * e3 i)) (q m ((j : ℤ) * e (p 3))) harc
    refine ⟨j, hj1, hj5, (kZ.val : ℤ), fun i => ?_⟩
    obtain ⟨idx, rfl⟩ := p.surjective i
    rw [ν8, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast]
    fin_cases idx
    · simpa [h0, e3] using hk3 0
    · simpa [h1, e3] using hk3 1
    · simpa [h2, e3] using hk3 2
    · exact hk4
  · -- Case 3: `|A_s| = 2`
    obtain ⟨j, hj1, hj5, harc⟩ := υ3 m (e (p 0)) (e (p 1))
    have hjs : ((j : ZMod 7) * s) ≠ 0 := hzmul _ _ (hznat j hj1 hj5) hs
    have hr : ((j : ZMod 7) * (e (p 2) : ZMod 7) = 2 * ((j : ZMod 7) * s) ∧
        (j : ZMod 7) * (e (p 3) : ZMod 7) = 2 * ((j : ZMod 7) * s)) ∨
        ((j : ZMod 7) * (e (p 2) : ZMod 7) = 2 * ((j : ZMod 7) * s) ∧
        (j : ZMod 7) * (e (p 3) : ZMod 7) = 4 * ((j : ZMod 7) * s)) := by
      rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · left; exact ⟨by rw [h2]; ring, by rw [h3]; ring⟩
      · right; exact ⟨by rw [h2]; ring, by rw [h3]; ring⟩
    obtain ⟨kZ, hk0, hk1, hk2, hk3⟩ := υ6 ((j : ZMod 7) * s)
      ((j : ZMod 7) * (e (p 2) : ZMod 7)) ((j : ZMod 7) * (e (p 3) : ZMod 7)) hjs hr
      (q m ((j : ℤ) * e (p 0))) (q m ((j : ℤ) * e (p 1)))
      (q m ((j : ℤ) * e (p 2))) (q m ((j : ℤ) * e (p 3))) harc
    refine ⟨j, hj1, hj5, (kZ.val : ℤ), fun i => ?_⟩
    obtain ⟨idx, rfl⟩ := p.surjective i
    rw [ν8, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast]
    fin_cases idx
    · simpa [h0] using hk0
    · simpa [h1] using hk1
    · exact hk2
    · exact hk3

/-! ### Section 2C: Barajas-Serra Section 7 (`|D_7(0)| = 5`, `m = 1`, `N = 49` and `N = 98`) -/

def ξ8 (lam a : ℕ) : Bool :=
  Nat.ble 7 (lam * a % 49) && Nat.ble (lam * a % 49) 42

def η6 (lam a : ℕ) : Bool :=
  Nat.ble 14 (lam * a % 98) && Nat.ble (lam * a % 98) 84

def Θ9 (a : ℕ) : ℕ :=
  LRC5.mk (fun lam => ξ8 lam a && decide (lam % 7 != 0)) 25

def ψ3 (x0 x1 x2 x3 x4 x5 : ℕ) : Bool :=
  (List.range 48).any fun j =>
    let lam := j + 1
    η6 lam x0 && η6 lam x1 && η6 lam x2 && η6 lam x3 &&
      η6 lam x4 && η6 lam x5

def ξ0 (x0 x1 x2 x3 x4 x5 : ℕ) : Bool :=
  x0 % 2 == 0 && x1 % 2 == 0 && x2 % 2 == 0 && x3 % 2 == 0 && x4 % 2 == 0 && x5 % 2 == 0

def ρ0 (a0 a1 a2 a3 a4 : ℕ) : Bool :=
  [a0, 49 - a0].all fun x0 =>
  [a1, 49 - a1].all fun x1 =>
  [a2, 49 - a2].all fun x2 =>
  [a3, 49 - a3].all fun x3 =>
  [a4, 49 - a4].all fun x4 =>
  [7, 14, 21, 28, 35, 42].all fun x5 =>
    ξ0 x0 x1 x2 x3 x4 x5 || ψ3 x0 x1 x2 x3 x4 x5

def θ8 (mTable a : ℕ) : ℕ := (mTable >>> (25 * a)) % 2 ^ 25

def δ5 : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => LRC5.ε0 (acc ||| (Θ9 n <<< (25 * n))) (δ5 n)

def ο2 : Bool :=
  LRC5.ε0 (δ5 25 0) fun T =>
  LRC5.ε0 (θ8 T 1) fun m0 =>
  LRC5.κ1 25 1 fun a1 =>
    if a1 % 7 == 0 then true else
    LRC5.ε0 (m0 &&& θ8 T a1) fun m1 =>
    LRC5.κ1 25 a1 fun a2 =>
      if a2 % 7 == 0 then true else
      LRC5.ε0 (m1 &&& θ8 T a2) fun m2 =>
      LRC5.κ1 25 a2 fun a3 =>
        if a3 % 7 == 0 then true else
        LRC5.ε0 (m2 &&& θ8 T a3) fun m3 =>
        LRC5.κ1 25 a3 fun a4 =>
          if a4 % 7 == 0 then true else
          Nat.ble 1 (m3 &&& θ8 T a4) || ρ0 1 a1 a2 a3 a4

lemma ρ1 : ο2 = true := by decide +kernel

lemma ο4 (n acc : ℕ) (hacc : ∀ i, acc.testBit i = true →
    ξ8 (i % 25) (i / 25) = true ∧ (i % 25) % 7 ≠ 0) :
    ∀ i, (δ5 n acc).testBit i = true →
      ξ8 (i % 25) (i / 25) = true ∧ (i % 25) % 7 ≠ 0 := by
  induction n generalizing acc with
  | zero => simpa [δ5] using hacc
  | succ n ih =>
    rw [δ5, LRC5.κ6]
    apply ih
    intro i hi
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at hi
    rcases hi with hi | ⟨hge, hi⟩
    · exact hacc i hi
    · obtain ⟨hlt, hmk⟩ := LRC5.ψ8 _ _ _ hi
      obtain ⟨lam, rfl⟩ : ∃ lam, i = 25 * n + lam := ⟨i - 25 * n, by omega⟩
      rw [Nat.add_sub_cancel_left] at hlt hmk
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hmk
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt, Nat.mul_add_div (by decide),
        Nat.div_eq_of_lt hlt, Nat.add_zero]
      exact hmk

lemma θ3 {a lam : ℕ}
    (h : (θ8 (δ5 25 0) a).testBit lam = true) :
    ξ8 lam a = true ∧ lam % 7 ≠ 0 := by
  rw [θ8, Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_shiftRight] at h
  have hinv := ο4 25 0 (by intro i hi; simp at hi) (25 * a + lam) h.2
  rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt h.1, Nat.mul_add_div (by decide),
    Nat.div_eq_of_lt h.1, Nat.add_zero] at hinv

lemma η7 {lam : ℕ} {x : ℕ} (hg : η6 lam (x % 98) = true) :
    dist ((((lam : ℝ) / 98) * (x : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  rw [η6, Bool.and_eq_true] at hg
  have h1 : 14 ≤ lam * (x % 98) % 98 := Nat.le_of_ble_eq_true hg.1
  have h2 : lam * (x % 98) % 98 ≤ 84 := Nat.le_of_ble_eq_true hg.2
  have hmod : lam * x % 98 = lam * (x % 98) % 98 := by simp [Nat.mul_mod]
  rw [← hmod] at h1 h2
  set qn := lam * x / 98
  set rn := lam * x % 98
  have hdm : ((lam : ℝ) * (x : ℝ)) = 98 * (qn : ℝ) + (rn : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (lam * x) 98).symm
  have hr1 : (14 : ℝ) ≤ (rn : ℝ) := by exact_mod_cast h1
  have hr2 : (rn : ℝ) ≤ 84 := by exact_mod_cast h2
  have hy : ((lam : ℝ) / 98) * (x : ℝ) = ((qn : ℤ) : ℝ) + (rn : ℝ) / 98 := by
    rw [Int.cast_natCast]; field_simp; linear_combination hdm
  rw [dist_zero_right, UnitAddCircle.norm_eq, hy]
  have h7 : ((6 + 1 : ℕ) : ℝ) = 7 := by norm_num
  rw [h7, ge_iff_le]
  generalize round (((qn : ℤ) : ℝ) + (rn : ℝ) / 98) = rint
  rcases le_or_gt (rint - (qn : ℤ)) 0 with h | h
  · have h' : ((rint : ℝ) - ((qn : ℤ) : ℝ)) ≤ 0 := by exact_mod_cast h
    rw [le_abs]; left; linarith
  · have h0 : (1 : ℤ) ≤ rint - (qn : ℤ) := h
    have h' : (1 : ℝ) ≤ (rint : ℝ) - ((qn : ℤ) : ℝ) := by exact_mod_cast h0
    rw [le_abs]; right; linarith

/-- Barajas-Serra Section 7 (`m = 1`, `|D_7(0)| = 5`, `|D_7(1)| = 1`). -/
theorem Γ9 (w : Fin 6 → ℕ) (hgcd : Finset.univ.gcd w = 1)
    (i6 : Fin 6) (hi6_7 : 7 ∣ w i6) (hi6_49 : ¬ 49 ∣ w i6)
    (hother : ∀ i : Fin 6, i ≠ i6 → ¬ 7 ∣ w i) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 6, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  -- Reindex `Fin 6` so index 5 is `i6` and indices 0..4 are coprime to 7
  let eIdx : Fin 6 ≃ Fin 6 := Equiv.swap 5 i6
  let v : Fin 6 → ℕ := fun i => w (eIdx i)
  have hv5_7 : 7 ∣ v 5 := by simp [v, eIdx, hi6_7]
  have hv5_49 : ¬ 49 ∣ v 5 := by simp [v, eIdx, hi6_49]
  have hv_nd : ∀ i : Fin 5, ¬ 7 ∣ v i.castSucc := by
    intro i
    apply hother
    intro h
    have h1 : eIdx i.castSucc = eIdx 5 := by simp [eIdx, h]
    have h2 : i.castSucc = 5 := eIdx.injective h1
    have hval : i.val = 5 := congrArg Fin.val h2
    have := i.isLt
    omega
  -- Scale by an odd unit `u` with `u * v 0 ≡ 1 (mod 49)` and `u ≡ 1 (mod 2)`
  have hco49 : Nat.Coprime (v 0) 49 := by
    have h7 : Nat.Coprime (v 0) 7 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (hv_nd 0)).symm
    exact h7.pow_right 2
  obtain ⟨u0, -, hu0⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco49 (by decide)
  obtain ⟨u, hu49, hu2⟩ := Nat.chineseRemainder (by decide : Nat.Coprime 49 2) u0 1
  have hu2' : u % 2 = 1 := hu2
  have hu_v0 : u * v 0 % 49 = 1 := by
    have h1 := hu49.mul_right (v 0)
    rw [Nat.ModEq] at h1
    rw [h1, Nat.mul_comm]
    exact hu0
  have hu7 : ¬ 7 ∣ u := by
    intro hd
    have h1 : 7 ∣ u * v 0 := dvd_mul_of_dvd_left hd _
    have h2 : u * v 0 % 7 = 0 := Nat.mod_eq_zero_of_dvd h1
    have h3 : (u * v 0 % 49) % 7 = u * v 0 % 7 := Nat.mod_mod_of_dvd _ (by decide)
    omega
  -- Folded residues mod 49 and mod 98
  let a : Fin 5 → ℕ := fun i =>
    let r := u * v i.castSucc % 49
    if r ≤ 24 then r else 49 - r
  let b : Fin 5 → ℕ := fun i =>
    let r := u * v i.castSucc % 98
    if r ≤ 48 then r else 98 - r
  have ha_bounds : ∀ i : Fin 5, 1 ≤ a i ∧ a i ≤ 24 ∧ a i % 7 ≠ 0 := by
    intro i
    have hnd : ¬ 7 ∣ u * v i.castSucc := fun hd =>
      ((Nat.Prime.dvd_mul (by decide)).mp hd).elim hu7 (hv_nd i)
    have hmod7 : (u * v i.castSucc % 49) % 7 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide)]
      exact fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hlt := Nat.mod_lt (u * v i.castSucc) (by decide : 0 < 49)
    dsimp only [a]; split_ifs <;> omega
  have ha0 : a 0 = 1 := by
    dsimp only [a]; rw [show (0 : Fin 5).castSucc = (0 : Fin 6) from rfl, hu_v0]; decide
  have hb_lift : ∀ i : Fin 5, (b i = a i ∨ b i = 49 - a i) ∧ b i % 2 = v i.castSucc % 2 := by
    intro i
    have hrlt := Nat.mod_lt (u * v i.castSucc) (by decide : 0 < 98)
    have h49 : (u * v i.castSucc % 98) % 49 = u * v i.castSucc % 49 :=
      Nat.mod_mod_of_dvd _ (by decide)
    have hpar : (u * v i.castSucc) % 2 = v i.castSucc % 2 := by
      rw [Nat.mul_mod, hu2', Nat.one_mul, Nat.mod_mod]
    have hpar98 : (u * v i.castSucc % 98) % 2 = v i.castSucc % 2 := by
      rw [Nat.mod_mod_of_dvd _ (by decide), hpar]
    have ha_ne0 : u * v i.castSucc % 49 ≠ 0 := by
      have := (ha_bounds i).1; dsimp only [a] at this; split_ifs at this <;> omega
    dsimp only [b, a]
    split_ifs <;> omega
  -- Fold `u * v 5` mod 98
  let b5 : ℕ :=
    let r := u * v 5 % 98
    if r ≤ 48 then r else 98 - r
  have hb5_mem : b5 ∈ ([7, 14, 21, 28, 35, 42] : List ℕ) ∧ b5 % 2 = v 5 % 2 := by
    have h7 : 7 ∣ u * v 5 := dvd_mul_of_dvd_right hv5_7 u
    have h49 : ¬ 49 ∣ u * v 5 := by
      intro hd
      have hco : Nat.Coprime 49 u :=
        (((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hu7).symm.pow_right 2).symm
      exact hv5_49 (hco.dvd_of_dvd_mul_left hd)
    have hmod7 : (u * v 5 % 98) % 7 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide)]
      exact Nat.mod_eq_zero_of_dvd h7
    have hmod49 : (u * v 5 % 98) % 49 ≠ 0 := by
      rw [Nat.mod_mod_of_dvd _ (by decide)]
      exact fun h => h49 (Nat.dvd_of_mod_eq_zero h)
    have hlt := Nat.mod_lt (u * v 5) (by decide : 0 < 98)
    have hpar : (u * v 5 % 98) % 2 = v 5 % 2 := by
      rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod, hu2', Nat.one_mul, Nat.mod_mod]
    dsimp only [b5]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      split_ifs <;> omega
    · split_ifs <;> omega
  -- Sort `a`
  let σ : Fin 5 ≃ Fin 5 := Tuple.sort a
  have hmono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  have hs0 : a (σ 0) = 1 := by
    have h1 := (ha_bounds (σ 0)).1
    have h2 : a (σ 0) ≤ a (σ (σ.symm 0)) := hmono (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, ha0] at h2
    omega
  -- Instantiate `checkAll49_98_true` at `(a(σ 1), a(σ 2), a(σ 3), a(σ 4))`
  have hchk := ρ1
  simp only [ο2, LRC5.κ6] at hchk
  have h1 := LRC5.η0 hchk (a (σ 1)) (by have := (ha_bounds (σ 1)).1; omega)
    (by have := (ha_bounds (σ 1)).2.1; omega)
  simp only [(ha_bounds (σ 1)).2.2, beq_iff_eq, ↓reduceIte] at h1
  have h2 := LRC5.η0 h1 (a (σ 2)) (hmono (by decide : (1 : Fin 5) ≤ 2))
    (by have := (ha_bounds (σ 2)).2.1; omega)
  simp only [(ha_bounds (σ 2)).2.2, beq_iff_eq, ↓reduceIte] at h2
  have h3 := LRC5.η0 h2 (a (σ 3)) (hmono (by decide : (2 : Fin 5) ≤ 3))
    (by have := (ha_bounds (σ 3)).2.1; omega)
  simp only [(ha_bounds (σ 3)).2.2, beq_iff_eq, ↓reduceIte] at h3
  have h4 := LRC5.η0 h3 (a (σ 4)) (hmono (by decide : (3 : Fin 5) ≤ 4))
    (by have := (ha_bounds (σ 4)).2.1; omega)
  simp only [(ha_bounds (σ 4)).2.2, beq_iff_eq, ↓reduceIte, Bool.or_eq_true] at h4
  rcases h4 with h49ok | h98ok
  · -- Case 1: solved modulo 49!
    have hne : θ8 (δ5 25 0) 1 &&& θ8 (δ5 25 0) (a (σ 1)) &&&
        θ8 (δ5 25 0) (a (σ 2)) &&& θ8 (δ5 25 0) (a (σ 3)) &&&
        θ8 (δ5 25 0) (a (σ 4)) ≠ 0 := by
      have := Nat.le_of_ble_eq_true h49ok; omega
    obtain ⟨lam, hlam⟩ := Nat.exists_testBit_of_ne_zero hne
    simp only [Nat.testBit_and, Bool.and_eq_true] at hlam
    obtain ⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, hl4⟩ := hlam
    have hlam7 : ¬ (7 : ℤ) ∣ (lam : ℤ) := by
      have := (θ3 hl0).2
      intro hd; exact this (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp hd))
    have hu7Z : ¬ (7 : ℤ) ∣ (u : ℤ) := fun hd => hu7 (Int.ofNat_dvd.mp hd)
    have hlu7 : ¬ (7 : ℤ) ∣ ((lam : ℤ) * (u : ℤ)) := by
      have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact fun h => (hp7.dvd_or_dvd h).elim hlam7 hu7Z
    have hgood_a : ∀ k : Fin 5, ξ8 lam (a (σ k)) = true := by
      intro k
      fin_cases k
      · simpa [hs0] using (θ3 hl0).1
      · exact (θ3 hl1).1
      · exact (θ3 hl2).1
      · exact (θ3 hl3).1
      · exact (θ3 hl4).1
    refine δ9 (m := 1) (lam := (lam : ℤ) * (u : ℤ)) fun i => ?_
    obtain ⟨idx, rfl⟩ := eIdx.surjective i
    change δ4 1 ((lam : ℤ) * (u : ℤ)) (v idx : ℤ)
    refine Fin.lastCases ?_ ?_ idx
    · -- `idx = 5`
      apply δ3 (m := 1)
      · unfold M; rw [pow_one]; exact Int.ofNat_dvd.mpr hv5_7
      · unfold N; norm_num; exact fun hd => hv5_49 (Int.ofNat_dvd.mp hd)
      · exact hlu7
    · -- `idx = j.castSucc`
      intro j
      have hg := hgood_a (σ.symm j)
      rw [Equiv.apply_symm_apply] at hg
      rw [ξ8, Bool.and_eq_true] at hg
      have hlo : 7 ≤ lam * a j % 49 := Nat.le_of_ble_eq_true hg.1
      have hhi : lam * a j % 49 ≤ 42 := Nat.le_of_ble_eq_true hg.2
      have hGood_of_nat : ∀ x : ℕ, 7 ≤ x % 49 → x % 49 ≤ 42 →
          7 ≤ ((x : ℤ) % 49) ∧ ((x : ℤ) % 49) ≤ 42 := by
        intro x h1 h2
        rw [show (49 : ℤ) = ((49 : ℕ) : ℤ) from rfl, ← Int.natCast_mod]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      dsimp only [a] at hlo hhi
      by_cases hle : u * v j.castSucc % 49 ≤ 24
      · rw [if_pos hle] at hlo hhi
        have hm : lam * (u * v j.castSucc) % 49 = lam * (u * v j.castSucc % 49) % 49 := by
          simp [Nat.mul_mod]
        rw [← hm] at hlo hhi
        unfold δ4 M N; norm_num
        have := hGood_of_nat (lam * (u * v j.castSucc)) hlo hhi
        simpa [mul_assoc] using this
      · rw [if_neg hle] at hlo hhi
        have hlt := Nat.mod_lt (u * v j.castSucc) (by decide : 0 < 49)
        have hmodneg : (-((lam : ℤ) * (u : ℤ) * (v j.castSucc : ℤ))) % 49 =
            ((lam * (49 - u * v j.castSucc % 49) % 49 : ℕ) : ℤ) := by
          rw [Int.natCast_mod, Nat.cast_mul, Nat.cast_sub hlt.le, Int.natCast_mod, Nat.cast_mul]
          change (-((lam : ℤ) * (u : ℤ) * (v j.castSucc : ℤ))) % 49 =
            ((lam : ℤ) * (49 - (u : ℤ) * (v j.castSucc : ℤ) % 49)) % 49
          have h1 : -((lam : ℤ) * (u : ℤ) * (v j.castSucc : ℤ)) =
              (lam : ℤ) * (49 - (u : ℤ) * (v j.castSucc : ℤ) % 49) +
              49 * (-(lam : ℤ) * ((u : ℤ) * (v j.castSucc : ℤ) / 49 + 1)) := by
            have hdm := Int.emod_add_mul_ediv ((u : ℤ) * (v j.castSucc : ℤ)) 49
            linear_combination (lam : ℤ) * hdm
          rw [h1, Int.add_mul_emod_self_left]
        rw [← τ1]
        unfold δ4 M N; norm_num
        rw [hmodneg]
        exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  · -- Case 2: solved modulo 98 using `hgcd` (not all 6 speeds are even)!
    simp only [ρ0, List.all_eq_true] at h98ok
    have hmem : ∀ k : Fin 5, b (σ k) ∈ [a (σ k), 49 - a (σ k)] := by
      intro k; rcases (hb_lift (σ k)).1 with h | h <;> simp [h]
    have hres := h98ok (b (σ 0)) (by rw [← hs0]; exact hmem 0)
      (b (σ 1)) (hmem 1) (b (σ 2)) (hmem 2) (b (σ 3)) (hmem 3) (b (σ 4)) (hmem 4)
      b5 hb5_mem.1
    rw [Bool.or_eq_true] at hres
    have hnot_even : ξ0 (b (σ 0)) (b (σ 1)) (b (σ 2)) (b (σ 3)) (b (σ 4)) b5 = false := by
      by_contra htr
      have hev : ξ0 (b (σ 0)) (b (σ 1)) (b (σ 2)) (b (σ 3)) (b (σ 4)) b5 = true := by
        cases h : ξ0 (b (σ 0)) (b (σ 1)) (b (σ 2)) (b (σ 3)) (b (σ 4)) b5 <;> simp_all
      simp only [ξ0, Bool.and_eq_true, beq_iff_eq] at hev
      obtain ⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩ := hev
      have hall2 : ∀ i : Fin 6, 2 ∣ w i := by
        intro i
        obtain ⟨idx, rfl⟩ := eIdx.surjective i
        change 2 ∣ v idx
        refine Fin.lastCases ?_ ?_ idx
        · change 2 ∣ v 5; exact Nat.dvd_of_mod_eq_zero (by have := hb5_mem.2; omega)
        · intro j
          have hbj := (hb_lift j).2
          have hσ : b j % 2 = 0 := by
            have := σ.apply_symm_apply j
            rw [← this]
            generalize σ.symm j = k
            fin_cases k <;> assumption
          exact Nat.dvd_of_mod_eq_zero (by omega)
      have h2gcd : 2 ∣ Finset.univ.gcd w := Finset.dvd_gcd fun i _ => hall2 i
      rw [hgcd] at h2gcd
      omega
    rw [hnot_even] at hres
    simp only [Bool.false_eq_true, false_or] at hres
    simp only [ψ3, List.any_eq_true, List.mem_range] at hres
    obtain ⟨j, hj, hgood⟩ := hres
    simp only [Bool.and_eq_true] at hgood
    obtain ⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := hgood
    set lam := j + 1
    have hdist_fold : ∀ x : ℕ, η6 lam (if x % 98 ≤ 48 then x % 98 else 98 - x % 98) = true →
        dist ((((lam : ℝ) / 98) * (x : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
      intro x hg
      by_cases hle : x % 98 ≤ 48
      · rw [if_pos hle] at hg
        exact η7 hg
      · rw [if_neg hle] at hg
        have hlt := Nat.mod_lt x (by decide : 0 < 98)
        have hneg : η6 lam (x % 98) = true := by
          rw [η6, Bool.and_eq_true] at hg ⊢
          have h1 := Nat.le_of_ble_eq_true hg.1
          have h2 := Nat.le_of_ble_eq_true hg.2
          have hsum : (lam * (98 - x % 98) + lam * (x % 98)) % 98 = 0 := by
            have : lam * (98 - x % 98) + lam * (x % 98) = 98 * lam := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le, Nat.mul_comm]
            rw [this, Nat.mul_mod_right]
          have h1lt := Nat.mod_lt (lam * (98 - x % 98)) (by decide : 0 < 98)
          have h2lt := Nat.mod_lt (lam * (x % 98)) (by decide : 0 < 98)
          rw [Nat.add_mod] at hsum
          exact ⟨Nat.ble_eq_true_of_le (by omega), Nat.ble_eq_true_of_le (by omega)⟩
        exact η7 hneg
    refine ⟨((lam : ℝ) / 98) * (u : ℝ), by positivity, fun i => ?_⟩
    obtain ⟨idx, rfl⟩ := eIdx.surjective i
    have heq : ((lam : ℝ) / 98) * (u : ℝ) * (w (eIdx idx) : ℝ) =
        ((lam : ℝ) / 98) * ((u * v idx : ℕ) : ℝ) := by
      dsimp only [v]; push_cast; ring
    rw [heq]
    refine Fin.lastCases ?_ ?_ idx
    · exact hdist_fold (u * v 5) g5
    · intro k
      have hgk : η6 lam (b k) = true := by
        rw [← σ.apply_symm_apply k]
        generalize σ.symm k = r
        fin_cases r <;> assumption
      exact hdist_fold (u * v k.castSucc) hgk

/- ### Section 2D: Barajas-Serra Section 6 (`|D_7(0)| = 5`, `m >= 2`) -/

/-- Goal for Section 6: a 7-coprime multiplier placing all 5 elements outside `{0, 6}`. -/
def γ1 (m : ℕ) (d : Fin 5 → ℤ) : Prop :=
  ∃ lam : ℤ, ¬ (7 : ℤ) ∣ lam ∧ ∀ i : Fin 5, q m (lam * d i) ≠ 0 ∧ q m (lam * d i) ≠ 6

lemma ν {a b : ℤ} (ha : ¬ (7 : ℤ) ∣ a) (hb : ¬ (7 : ℤ) ∣ b) :
    ¬ (7 : ℤ) ∣ a * b := by
  have hp7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  exact fun h => (hp7.dvd_or_dvd h).elim ha hb

lemma τ {m : ℕ} {d : Fin 5 → ℤ} {u : ℤ} (hu : ¬ (7 : ℤ) ∣ u)
    (h : γ1 m (fun i => u * d i)) : γ1 m d := by
  obtain ⟨lam, hlam, hq⟩ := h
  refine ⟨lam * u, ν hlam hu, fun i => ?_⟩
  simpa [mul_assoc] using hq i

lemma α6 {m : ℕ} {d : Fin 5 → ℤ} (p : Fin 5 ≃ Fin 5)
    (h : γ1 m (d ∘ p)) : γ1 m d := by
  obtain ⟨lam, hlam, hq⟩ := h
  refine ⟨lam, hlam, fun i => ?_⟩
  simpa using hq (p.symm i)

lemma τ2 {m : ℕ} (hm : 1 ≤ m) {d : Fin 5 → ℤ}
    (h : ∃ k : ZMod 7, ∀ i : Fin 5,
      q m (d i) + k * (d i : ZMod 7) ≠ 0 ∧ q m (d i) + k * (d i : ZMod 7) ≠ 6) :
    γ1 m d := by
  obtain ⟨kZ, hk⟩ := h
  refine ⟨ε m 0 (kZ.val : ℤ), θ (by omega) _, fun i => ?_⟩
  rw [ν8, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact hk i

/- #### Finite `ZMod 7` Rotation Lemmas (Lemmas 5, 6, 9 of Barajas-Serra) -/

lemma κ3 (s1 : ZMod 7) :
    ∃ k : ZMod 7, ∀ x : ZMod 7, (x - s1).val < 5 → x + k ≠ 0 ∧ x + k ≠ 6 := by
  revert s1; decide

lemma ν2 (s1 y r : ZMod 7) (hr : r = 2 ∨ r = 4) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 4 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y + k * r ≠ 0 ∧ y + k * r ≠ 6) := by
  revert s1 y r hr; decide

lemma τ3 (s1 y2 y4 : ZMod 7) (hbad : 2 * y2 - y4 ≠ 2 ∧ 2 * y2 - y4 ≠ 4) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 3 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y2 + k * 2 ≠ 0 ∧ y2 + k * 2 ≠ 6) ∧ (y4 + k * 4 ≠ 0 ∧ y4 + k * 4 ≠ 6) := by
  revert s1 y2 y4 hbad; decide

lemma τ4 (s1 y2 y4 : ZMod 7) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 2 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y2 + k * 2 ≠ 0 ∧ y2 + k * 2 ≠ 6) ∧ (y4 + k * 4 ≠ 0 ∧ y4 + k * 4 ≠ 6) := by
  revert s1 y2 y4; decide

lemma ρ6 (s1 y1 y2 : ZMod 7) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 3 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y1 + k * 2 ≠ 0 ∧ y1 + k * 2 ≠ 6) ∧ (y2 + k * 2 ≠ 0 ∧ y2 + k * 2 ≠ 6) := by
  revert s1 y1 y2; decide

lemma ν0 (s1 y1 y2 : ZMod 7)
    (hy1 : 2 * s1 - y1 = 0 ∨ 2 * s1 - y1 = 1 ∨ 2 * s1 - y1 = 6) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 4 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y1 + k * 2 ≠ 0 ∧ y1 + k * 2 ≠ 6) ∧ (y2 + k * 2 ≠ 0 ∧ y2 + k * 2 ≠ 6) := by
  revert s1 y1 y2 hy1; decide

lemma τ5 (s1 y4 : ZMod 7) (h : 2 * y4 - s1 ≠ 4 ∧ 2 * y4 - s1 ≠ 6) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 5 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y4 + k * 4 ≠ 0 ∧ y4 + k * 4 ≠ 6) := by
  revert s1 y4 h; decide

lemma ξ5 (s1 y2 : ZMod 7) (h : 2 * s1 - y2 ≠ 2 ∧ 2 * s1 - y2 ≠ 3) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 5 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (y2 + k * 2 ≠ 0 ∧ y2 + k * 2 ≠ 6) := by
  revert s1 y2 h; decide

lemma τ6 (s1 s4 : ZMod 7) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 4 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (∀ x : ZMod 7, (x - s4).val < 2 → x + k * 4 ≠ 0 ∧ x + k * 4 ≠ 6) := by
  revert s1 s4; decide

lemma τ7 (s1 s2 : ZMod 7) (h : 2 * s1 - s2 ≠ 4) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 4 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (∀ x : ZMod 7, (x - s2).val < 2 → x + k * 2 ≠ 0 ∧ x + k * 2 ≠ 6) := by
  revert s1 s2 h; decide

lemma κ4 (s1 s4 : ZMod 7) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 3 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (∀ x : ZMod 7, (x - s4).val < 3 → x + k * 4 ≠ 0 ∧ x + k * 4 ≠ 6) := by
  revert s1 s4; decide

lemma ξ6 (s1 s2 y4 : ZMod 7) :
    ∃ k : ZMod 7, (∀ x : ZMod 7, (x - s1).val < 2 → x + k ≠ 0 ∧ x + k ≠ 6) ∧
      (∀ x : ZMod 7, (x - s2).val < 2 → x + k * 2 ≠ 0 ∧ x + k * 2 ≠ 6) ∧
      (y4 + k * 4 ≠ 0 ∧ y4 + k * 4 ≠ 6) := by
  have h : ∀ a b c : ZMod 7, ∃ k : ZMod 7,
      (a + k ≠ 0 ∧ a + k ≠ 6 ∧ (a + 1) + k ≠ 0 ∧ (a + 1) + k ≠ 6) ∧
      (b + k * 2 ≠ 0 ∧ b + k * 2 ≠ 6 ∧ (b + 1) + k * 2 ≠ 0 ∧ (b + 1) + k * 2 ≠ 6) ∧
      (c + k * 4 ≠ 0 ∧ c + k * 4 ≠ 6) := by decide
  have h2 : ∀ s x : ZMod 7, (x - s).val < 2 → x = s ∨ x = s + 1 := by decide
  obtain ⟨k, ⟨h1a, h1b, h1c, h1d⟩, ⟨h2a, h2b, h2c, h2d⟩, h3⟩ := h s1 s2 y4
  refine ⟨k, fun x hx => ?_, fun x hx => ?_, h3⟩
  · rcases h2 s1 x hx with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
  · rcases h2 s2 x hx with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩

/- #### Lemmas 4, 7 (`lem:he`, `lem:m2`, and 4-carry lemma for `m >= 2`) -/

lemma κ5 (m : ℕ) (x y : ℤ) :
    2 * q m x - q m y = q m (2 * x - y) - 1 ∨
    2 * q m x - q m y = q m (2 * x - y) ∨
    2 * q m x - q m y = q m (2 * x - y) + 1 := by
  have h2x : q m (2 * x) = 2 * q m x + (if ρ m x + ρ m x < M m then 0 else 1) := by
    rw [show (2 : ℤ) * x = x + x by ring, ν6]; ring
  have hsub := ρ5 m (2 * x) y
  rw [h2x] at hsub
  split_ifs at hsub
  · right; left; linear_combination -hsub
  · right; right; linear_combination -hsub
  · left; linear_combination -hsub
  · right; left; linear_combination -hsub

lemma γ4 {m : ℕ} {x y : ℤ} (hM : M m ∣ 2 * x - y) :
    2 * q m x - q m y = q m (2 * x - y) - (if ρ m x + ρ m x < M m then 0 else 1) := by
  have h2x : q m (2 * x) = 2 * q m x + (if ρ m x + ρ m x < M m then 0 else 1) := by
    rw [show (2 : ℤ) * x = x + x by ring, ν6]; ring
  have hy : y = 2 * x - (2 * x - y) := by ring
  have hq := (ρ7 m (x := 2 * x) (y := 2 * x - y) hM).1
  rw [← hy, h2x] at hq
  linear_combination -hq

lemma κ0 {m : ℕ} {x y : ℤ} (hM : M m ∣ 2 * x - y) :
    ρ m y = (2 * ρ m x) % M m := by
  have hy : y = 2 * x - (2 * x - y) := by ring
  have hf := (ρ7 m (x := 2 * x) (y := 2 * x - y) hM).2
  rw [← hy] at hf
  rw [hf]
  unfold ρ
  rw [Int.mul_emod, Int.mul_emod 2 (x % M m), Int.emod_emod]

/-- Lemma 7(i) (`lem:m2`): if `v7 m (2*x - y) < m` (with `1 <= v7`) and `X` fits in an arc of
length 4, some `lamLevel m h k` (`1 <= h < m`) places `2*q(lam*x) - q(lam*y)` outside `X`,
while fixing every multiple of `M m` modulo `N m`. -/
lemma θ0 {m : ℕ} {x y : ℤ} (hpos : 1 ≤ ψ m (2 * x - y)) (hlt : ψ m (2 * x - y) < m)
    (X : Finset (ZMod 7)) (hX : γ5 X 4) :
    ∃ h : ℕ, 1 ≤ h ∧ h < m ∧ ∃ k : ℤ,
      2 * q m (ε m h k * x) - q m (ε m h k * y) ∉ X := by
  obtain ⟨s, hs⟩ := hX
  set h := ψ m (2 * x - y)
  obtain ⟨k, hk⟩ := Θ hlt (rfl : ψ m (2 * x - y) = h) (s + 5)
  refine ⟨h, hpos, hlt, k, fun hmem => ?_⟩
  have hval : (2 * q m (ε m h k * x) - q m (ε m h k * y) - s).val < 4 := hs _ hmem
  have hring : 2 * (ε m h k * x) - ε m h k * y = ε m h k * (2 * x - y) := by ring
  have hrange := κ5 m (ε m h k * x) (ε m h k * y)
  rw [hring, hk] at hrange
  rcases hrange with heq | heq | heq <;> rw [heq] at hval <;>
    (ring_nf at hval; exact absurd hval (by decide))

/-- Helper for `m >= 2`: setting `q m (lamLevel m 1 k * (7 * x)) = c` determines `frac (lam * x)`
inside `[c * M m / 7, (c + 1) * M m / 7)`. -/
lemma ε5 {m : ℕ} (hm : 1 ≤ m) {x : ℤ} :
    (β3 m (7 * x) : ℤ) * M m ≤ 7 * ρ m x ∧ 7 * ρ m x < ((β3 m (7 * x) : ℤ) + 1) * M m := by
  have hM := α8 m
  have hfx0 := β9 m x
  have hfx := ε3 m x
  have hx : x = (x / M m) * M m + ρ m x := by unfold ρ; linarith [Int.emod_add_mul_ediv x (M m)]
  have h7x : 7 * x = N m * (x / M m) + 7 * ρ m x := by
    rw [η1]; linear_combination 7 * hx
  have h7mod : (7 * x) % N m = 7 * ρ m x := by
    rw [h7x, Int.add_comm, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by linarith) (by rw [η1]; linarith)]
  have hdiv : (β3 m (7 * x) : ℤ) = (7 * ρ m x) / M m := by rw [ο7, h7mod]
  have hrem := Int.emod_add_mul_ediv (7 * ρ m x) (M m)
  have hr0 := Int.emod_nonneg (7 * ρ m x) (κ9 m)
  have hrlt := Int.emod_lt_of_pos (7 * ρ m x) hM
  rw [hdiv]
  exact ⟨by linarith, by linarith⟩

/-- Lemma 7(ii) (`lem:m2`, generalized to all `M m ∣ (2 * x - y)`, including `N m ∣ (2 * x - y)`). -/
lemma θ4 {m : ℕ} (hm : 2 ≤ m) {x y : ℤ} (hx7 : ¬ (7 : ℤ) ∣ x)
    (hM : M m ∣ 2 * x - y) (c : ZMod 7) (hc : c = 0 ∨ c = 1) :
    ∃ k : ℤ,
      2 * q m (ε m 1 k * x) - q m (ε m 1 k * y) = q m (2 * x - y) - c := by
  have hv7x : ψ m (7 * x) = 1 := by
    have hN : ¬ N m ∣ 7 * x := by
      intro hd
      have h7m : M m ∣ x := by
        obtain ⟨t, ht⟩ := hd
        refine ⟨t, ?_⟩
        rw [η1] at ht
        exact mul_left_cancel₀ (by norm_num : (7 : ℤ) ≠ 0) (by linear_combination ht)
      exact hx7 (dvd_trans (dvd_pow_self (7 : ℤ) (by omega)) h7m)
    unfold ψ; simp only [hN, ↓reduceIte]
    have hx0 : x.natAbs ≠ 0 := fun h0 => hx7 (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    have hx7' : x.natAbs.factorization 7 = 0 := by
      by_contra hne
      have h1 : 7 ∣ x.natAbs := by
        simpa using (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hx0).mpr (by omega : 1 ≤ _)
      exact hx7 ((γ6 1 x).mpr (by simpa using h1))
    rw [Int.natAbs_mul, Nat.factorization_mul (by decide) hx0, Finsupp.add_apply, hx7', add_zero]
    have h7abs : (7 : ℤ).natAbs = 7 := rfl
    rw [h7abs, Nat.Prime.factorization_self (by decide)]
  rcases hc with rfl | rfl
  · obtain ⟨k, hk⟩ := Θ (by omega : 1 < m) hv7x 0
    refine ⟨k, ?_⟩
    have hM' : M m ∣ 2 * (ε m 1 k * x) - ε m 1 k * y := by
      have : 2 * (ε m 1 k * x) - ε m 1 k * y = ε m 1 k * (2 * x - y) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hM _
    have hinv : q m (2 * (ε m 1 k * x) - ε m 1 k * y) = q m (2 * x - y) := by
      have h2 : (7 : ℤ) ^ 2 ∣ 2 * x - y := dvd_trans (pow_dvd_pow (7 : ℤ) hm) hM
      have heq := ξ (by omega : 1 < m) k h2
      have : 2 * (ε m 1 k * x) - ε m 1 k * y = ε m 1 k * (2 * x - y) := by ring
      rw [this, ← Γ, heq, Γ]
    rw [γ4 hM', hinv]
    have hq0 : β3 m (7 * (ε m 1 k * x)) = 0 := by
      have h1 : 7 * (ε m 1 k * x) = ε m 1 k * (7 * x) := by ring
      rw [h1, ← γ7, hk]; rfl
    have hb := ε5 (by omega : 1 ≤ m) (x := ε m 1 k * x)
    rw [hq0] at hb; norm_num at hb
    have hMpos := α8 m
    rw [if_pos (by linarith : ρ m (ε m 1 k * x) + ρ m (ε m 1 k * x) < M m)]
  · obtain ⟨k, hk⟩ := Θ (by omega : 1 < m) hv7x 6
    refine ⟨k, ?_⟩
    have hM' : M m ∣ 2 * (ε m 1 k * x) - ε m 1 k * y := by
      have : 2 * (ε m 1 k * x) - ε m 1 k * y = ε m 1 k * (2 * x - y) := by ring
      rw [this]; exact dvd_mul_of_dvd_right hM _
    have hinv : q m (2 * (ε m 1 k * x) - ε m 1 k * y) = q m (2 * x - y) := by
      have h2 : (7 : ℤ) ^ 2 ∣ 2 * x - y := dvd_trans (pow_dvd_pow (7 : ℤ) hm) hM
      have heq := ξ (by omega : 1 < m) k h2
      have : 2 * (ε m 1 k * x) - ε m 1 k * y = ε m 1 k * (2 * x - y) := by ring
      rw [this, ← Γ, heq, Γ]
    rw [γ4 hM', hinv]
    have hq6 : β3 m (7 * (ε m 1 k * x)) = 6 := by
      have h1 : 7 * (ε m 1 k * x) = ε m 1 k * (7 * x) := by ring
      rw [h1, ← γ7, hk]; rfl
    have hb := ε5 (by omega : 1 ≤ m) (x := ε m 1 k * x)
    rw [hq6] at hb; norm_num at hb
    have hMpos := α8 m
    rw [if_neg (by linarith : ¬ ρ m (ε m 1 k * x) + ρ m (ε m 1 k * x) < M m)]

/-- Combined Lemma 7 (`lem:m2`): avoids `X` unless `M m ∣ (2 * x - y)` and `q(2*x-y) ∈ X ∩ (X + 1)`.
Every returned multiplier `u` has `¬ 7 ∣ u` and fixes every multiple of `M m` modulo `N m`. -/
lemma η4 {m : ℕ} (hm : 2 ≤ m) {x y : ℤ} (hx7 : ¬ (7 : ℤ) ∣ x)
    (h1 : 1 ≤ ψ m (2 * x - y)) (X : Finset (ZMod 7)) (hX : γ5 X 4)
    (hnot : M m ∣ 2 * x - y → q m (2 * x - y) ∉ X ∨ q m (2 * x - y) - 1 ∉ X) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧ (∀ z : ℤ, M m ∣ z → (u * z) % N m = z % N m) ∧
      2 * q m (u * x) - q m (u * y) ∉ X := by
  by_cases hlt : ψ m (2 * x - y) < m
  · obtain ⟨h, hh1, hhm, k, hk⟩ := θ0 h1 hlt X hX
    refine ⟨ε m h k, θ hhm k, fun z hz => ?_, hk⟩
    exact ξ hhm k (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
  · have hM : M m ∣ 2 * x - y := γ (m := m) (by omega)
    rcases hnot hM with h0 | h1'
    · obtain ⟨k, hk⟩ := θ4 hm hx7 hM 0 (Or.inl rfl)
      refine ⟨ε m 1 k, θ (by omega) k, fun z hz => ?_, ?_⟩
      · exact ξ (by omega) k (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)
      · rw [hk, sub_zero]; exact h0
    · obtain ⟨k, hk⟩ := θ4 hm hx7 hM 1 (Or.inr rfl)
      refine ⟨ε m 1 k, θ (by omega) k, fun z hz => ?_, ?_⟩
      · exact ξ (by omega) k (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)
      · rw [hk]; exact h1'

/-- Four-carry lemma for `m >= 2`: when `M m ∣ (2 * x - y)` and `M m ∣ (2 * y - z)`,
all 4 carry pairs `(ε₁, ε₂) ∈ {0, 1}²` are achievable by `lamLevel m 1 k` (fixing all multiples of `M m`). -/
lemma ξ1 {m : ℕ} (hm : 2 ≤ m) {x y z : ℤ} (hx7 : ¬ (7 : ℤ) ∣ x)
    (hxy : M m ∣ 2 * x - y) (hyz : M m ∣ 2 * y - z)
    (e1 e2 : ZMod 7) (he1 : e1 = 0 ∨ e1 = 1) (he2 : e2 = 0 ∨ e2 = 1) :
    ∃ k : ℤ,
      2 * q m (ε m 1 k * x) - q m (ε m 1 k * y) = q m (2 * x - y) - e1 ∧
      2 * q m (ε m 1 k * y) - q m (ε m 1 k * z) = q m (2 * y - z) - e2 := by
  have hv7x : ψ m (7 * x) = 1 := by
    have hN : ¬ N m ∣ 7 * x := by
      intro hd
      have h7m : M m ∣ x := by
        obtain ⟨t, ht⟩ := hd; refine ⟨t, ?_⟩
        rw [η1] at ht; exact mul_left_cancel₀ (by norm_num : (7 : ℤ) ≠ 0) (by linear_combination ht)
      exact hx7 (dvd_trans (dvd_pow_self (7 : ℤ) (by omega)) h7m)
    unfold ψ; simp only [hN, ↓reduceIte]
    have hx0 : x.natAbs ≠ 0 := fun h0 => hx7 (by rw [Int.natAbs_eq_zero.mp h0]; exact dvd_zero _)
    have hx7' : x.natAbs.factorization 7 = 0 := by
      by_contra hne
      have h1 : 7 ∣ x.natAbs := by
        simpa using (Nat.Prime.pow_dvd_iff_le_factorization (by decide) hx0).mpr (by omega : 1 ≤ _)
      exact hx7 ((γ6 1 x).mpr (by simpa using h1))
    rw [Int.natAbs_mul, Nat.factorization_mul (by decide) hx0, Finsupp.add_apply, hx7', add_zero]
    have h7abs : (7 : ℤ).natAbs = 7 := rfl
    rw [h7abs, Nat.Prime.factorization_self (by decide)]
  obtain ⟨k, hk⟩ := Θ (by omega : 1 < m) hv7x (4 * e1 + 2 * e2)
  refine ⟨k, ?_⟩
  set u := ε m 1 k
  have hxy' : M m ∣ 2 * (u * x) - u * y := by
    have : 2 * (u * x) - u * y = u * (2 * x - y) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hxy _
  have hyz' : M m ∣ 2 * (u * y) - u * z := by
    have : 2 * (u * y) - u * z = u * (2 * y - z) := by ring
    rw [this]; exact dvd_mul_of_dvd_right hyz _
  have hinv_xy : q m (2 * (u * x) - u * y) = q m (2 * x - y) := by
    have h2 : (7 : ℤ) ^ 2 ∣ 2 * x - y := dvd_trans (pow_dvd_pow (7 : ℤ) hm) hxy
    have heq := ξ (by omega : 1 < m) k h2
    have : 2 * (u * x) - u * y = u * (2 * x - y) := by ring
    rw [this, ← Γ, heq, Γ]
  have hinv_yz : q m (2 * (u * y) - u * z) = q m (2 * y - z) := by
    have h2 : (7 : ℤ) ^ 2 ∣ 2 * y - z := dvd_trans (pow_dvd_pow (7 : ℤ) hm) hyz
    have heq := ξ (by omega : 1 < m) k h2
    have : 2 * (u * y) - u * z = u * (2 * y - z) := by ring
    rw [this, ← Γ, heq, Γ]
  rw [γ4 hxy', hinv_xy, γ4 hyz', hinv_yz]
  have hfy : ρ m (u * y) = (2 * ρ m (u * x)) % M m := κ0 hxy'
  have hq7 : q m (7 * (u * x)) = 4 * e1 + 2 * e2 := by
    have : 7 * (u * x) = u * (7 * x) := by ring
    rw [this]; exact hk
  have hb := ε5 (by omega : 1 ≤ m) (x := u * x)
  have hMpos := α8 m
  have hfx0 := β9 m (u * x)
  have hfx := ε3 m (u * x)
  rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
  · have hqn : β3 m (7 * (u * x)) = 0 := by rw [← γ7, hq7]; decide
    rw [hqn] at hb; norm_num at hb
    have h1 : ρ m (u * x) + ρ m (u * x) < M m := by linarith
    have hfy_eq : ρ m (u * y) = 2 * ρ m (u * x) := by
      rw [hfy, Int.emod_eq_of_lt (by linarith) (by linarith)]
    have h2 : ρ m (u * y) + ρ m (u * y) < M m := by linarith
    rw [if_pos h1, if_pos h2]; exact ⟨rfl, rfl⟩
  · have hqn : β3 m (7 * (u * x)) = 2 := by rw [← γ7, hq7]; decide
    rw [hqn] at hb; norm_num at hb
    have h1 : ρ m (u * x) + ρ m (u * x) < M m := by linarith
    have hfy_eq : ρ m (u * y) = 2 * ρ m (u * x) := by
      rw [hfy, Int.emod_eq_of_lt (by linarith) (by linarith)]
    have h2 : ¬ ρ m (u * y) + ρ m (u * y) < M m := by linarith
    rw [if_pos h1, if_neg h2]; exact ⟨rfl, rfl⟩
  · have hqn : β3 m (7 * (u * x)) = 4 := by rw [← γ7, hq7]; decide
    rw [hqn] at hb; norm_num at hb
    have h1 : ¬ ρ m (u * x) + ρ m (u * x) < M m := by linarith
    have hfy_eq : ρ m (u * y) = 2 * ρ m (u * x) - M m := by
      rw [hfy]
      have hd : 2 * ρ m (u * x) = (2 * ρ m (u * x) - M m) + M m * 1 := by ring
      conv_lhs => rw [hd]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    have h2 : ρ m (u * y) + ρ m (u * y) < M m := by linarith
    rw [if_neg h1, if_pos h2]; exact ⟨rfl, rfl⟩
  · have hqn : β3 m (7 * (u * x)) = 6 := by rw [← γ7, hq7]; decide
    rw [hqn] at hb; norm_num at hb
    have h1 : ¬ ρ m (u * x) + ρ m (u * x) < M m := by linarith
    have hfy_eq : ρ m (u * y) = 2 * ρ m (u * x) - M m := by
      rw [hfy]
      have hd : 2 * ρ m (u * x) = (2 * ρ m (u * x) - M m) + M m * 1 := by ring
      conv_lhs => rw [hd]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    have h2 : ¬ ρ m (u * y) + ρ m (u * y) < M m := by linarith
    rw [if_neg h1, if_neg h2]; exact ⟨rfl, rfl⟩

/- #### Closed Arcs, Remark 7 (`rem:length`), and Lemma 8 (`lem:b3`) -/

/-- A point `x` lies in the closed cyclic arc `[t, t + L * M m]` modulo `N m`. -/
def β (m : ℕ) (t x : ℤ) (L : ℕ) : Prop :=
  (x - t) % N m ≤ (L : ℤ) * M m

lemma η {m : ℕ} {t x : ℤ} {L : ℕ} (hL : L ≤ 6)
    (h : β m t x L) : (q m x - q m t).val < L + 1 := by
  unfold β at h
  have hM := α8 m
  have hN := η1 m
  set δ := (x - t) % N m
  have hδ0 : 0 ≤ δ := Int.emod_nonneg _ (γ2 m)
  have hδlt : δ < N m := Int.emod_lt_of_pos _ (κ2 m)
  have hx_eq : x % N m = (t + δ) % N m := by
    have h1 : t + (x - t) = x := by ring
    conv_lhs => rw [← h1]
    rw [Int.add_emod, Int.add_emod t δ, Int.emod_emod]
  have hqx : q m x = q m (t + δ) := by rw [← Γ, hx_eq, Γ]
  rw [hqx, ν6]
  have hδ_decomp := γ3 m δ
  rw [Int.emod_eq_of_lt hδ0 hδlt] at hδ_decomp
  have hqδ_le : (β3 m δ : ℤ) * M m ≤ (L : ℤ) * M m := by
    have := β9 m δ; linarith
  have hqδ_nat : β3 m δ ≤ L := by
    have : (β3 m δ : ℤ) ≤ (L : ℤ) := le_of_mul_le_mul_right hqδ_le hM
    exact_mod_cast this
  by_cases hlt : β3 m δ < L
  · split_ifs
    · have : q m t + q m δ + 0 - q m t = q m δ := by ring
      rw [this, γ7]; omega
    · have : q m t + q m δ + 1 - q m t = ((β3 m δ + 1 : ℕ) : ZMod 7) := by
        unfold q; push_cast; ring
      rw [this, ZMod.val_natCast_of_lt (by omega)]; omega
  · have heq : β3 m δ = L := by omega
    have hfr0 : ρ m δ = 0 := by
      have hf0 := β9 m δ
      rw [heq] at hδ_decomp
      linarith
    have hltM : ρ m t + ρ m δ < M m := by rw [hfr0, add_zero]; exact ε3 m t
    rw [if_pos hltM]
    have : q m t + q m δ + 0 - q m t = q m δ := by ring
    rw [this, γ7, heq]; omega

lemma β5 {m : ℕ} {t x : ℤ} {L k : ℕ} (hkL : k * L ≤ 6)
    (h : β m t x L) : β m ((k : ℤ) * t) ((k : ℤ) * x) (k * L) := by
  unfold β at h ⊢
  have hM := α8 m
  have hN := η1 m
  set δ := (x - t) % N m
  have hδ0 : 0 ≤ δ := Int.emod_nonneg _ (γ2 m)
  have hkx : ((k : ℤ) * x - (k : ℤ) * t) % N m = ((k : ℤ) * δ) % N m := by
    rw [← mul_sub, Int.mul_emod, Int.mul_emod (k : ℤ) δ, Int.emod_emod]
  rw [hkx]
  have hkδ0 : 0 ≤ (k : ℤ) * δ := by positivity
  have hkδ_le : (k : ℤ) * δ ≤ ((k * L : ℕ) : ℤ) * M m := by
    push_cast
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
    nlinarith
  have hkδ_lt : (k : ℤ) * δ < N m := by
    have hkL' : ((k * L : ℕ) : ℤ) ≤ 6 := by exact_mod_cast hkL
    rw [hN]; nlinarith
  rw [Int.emod_eq_of_lt hkδ0 hkδ_lt]
  exact hkδ_le

lemma β7 {m : ℕ} {x y : ℤ}
    (h : q m (x - y) = 0 ∨ q m (x - y) = 6) :
    β m y x 1 ∨ β m x y 1 := by
  have hM := α8 m
  have hN := η1 m
  have hmod := γ3 m (x - y)
  have hfr0 := β9 m (x - y)
  have hfr := ε3 m (x - y)
  rcases h with h0 | h6
  · left
    have hqn : β3 m (x - y) = 0 := by rw [← γ7, h0]; rfl
    rw [hqn] at hmod; norm_num at hmod
    unfold β; simp only [Nat.cast_one, one_mul]; linarith
  · right
    have hqn : β3 m (x - y) = 6 := by rw [← γ7, h6]; rfl
    rw [hqn] at hmod; norm_num at hmod
    have hpos : 0 < (x - y) % N m := by linarith
    have hlt : (x - y) % N m < N m := Int.emod_lt_of_pos _ (κ2 m)
    have hneg : (y - x) % N m = N m - (x - y) % N m := by
      have hyx : y - x = -(x - y) := by ring
      rw [hyx]
      have hd : -(x - y) = (N m - (x - y) % N m) + N m * (-((x - y) / N m) - 1) := by
        linarith [Int.emod_add_mul_ediv (x - y) (N m)]
      rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    unfold β; rw [hneg]; simp only [Nat.cast_one, one_mul]; linarith

lemma γ0 {m : ℕ} {b0 b1 b2 : ℤ} {L : ℕ} (h3L : 3 * L ≤ 6)
    (h01 : β m b0 b1 L ∨ β m b1 b0 L)
    (h02 : β m b0 b2 L ∨ β m b2 b0 L)
    (h12 : β m b1 b2 L ∨ β m b2 b1 L) :
    ∃ t : ℤ, (t = b0 ∨ t = b1 ∨ t = b2) ∧
      β m t b0 L ∧ β m t b1 L ∧ β m t b2 L := by
  -- Map `b0, b1, b2` to `x0, x1, x2 ∈ [0, N m)` and check the 3 circular gaps!
  have hM := α8 m
  have hN := η1 m
  have hNpos := κ2 m
  have hdist : ∀ a b : ℤ, β m a b L ∨ β m b a L →
      let da := a % N m; let db := b % N m
      |da - db| ≤ (L : ℤ) * M m ∨ N m - |da - db| ≤ (L : ℤ) * M m := by
    intro a b hab
    dsimp only
    have ha0 := Int.emod_nonneg a (γ2 m)
    have haN := Int.emod_lt_of_pos a hNpos
    have hb0 := Int.emod_nonneg b (γ2 m)
    have hbN := Int.emod_lt_of_pos b hNpos
    have hdiff_mod : ∀ u v : ℤ, (u - v) % N m = (u % N m - v % N m) % N m := by
      intro u v; exact Int.sub_emod u v (N m)
    rcases hab with h | h
    · unfold β at h
      rw [hdiff_mod] at h
      by_cases hle : a % N m ≤ b % N m
      · rw [Int.emod_eq_of_lt (by linarith) (by linarith)] at h
        left; rw [abs_of_nonpos (by linarith)]; linarith
      · have hd : b % N m - a % N m = (b % N m - a % N m + N m) + N m * (-1) := by ring
        rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)] at h
        right; rw [abs_of_pos (by linarith)]; linarith
    · unfold β at h
      rw [hdiff_mod] at h
      by_cases hle : b % N m ≤ a % N m
      · rw [Int.emod_eq_of_lt (by linarith) (by linarith)] at h
        left; rw [abs_of_nonneg (by linarith)]; linarith
      · have hd : a % N m - b % N m = (a % N m - b % N m + N m) + N m * (-1) := by ring
        rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)] at h
        right; rw [abs_of_neg (by linarith)]; linarith
  -- Helper: if 3 sorted values `u ≤ v ≤ w` in `[0, N m)` have pairwise circular distance `≤ L * M m`
  -- with `3 * L ≤ 6`, then one of the 3 gaps is `≥ N m - L * M m`, so one of `{u, v, w}` starts an arc of length `≤ L * M m`!
  have hsorted : ∀ u v w : ℤ,
      u % N m ≤ v % N m → v % N m ≤ w % N m →
      (β m u v L ∨ β m v u L) →
      (β m u w L ∨ β m w u L) →
      (β m v w L ∨ β m w v L) →
      ∃ t : ℤ, (t = u ∨ t = v ∨ t = w) ∧
        β m t u L ∧ β m t v L ∧ β m t w L := by
    intro u v w huv hvw d_uv d_uw d_vw
    have hu0 := Int.emod_nonneg u (γ2 m)
    have huN := Int.emod_lt_of_pos u hNpos
    have hv0 := Int.emod_nonneg v (γ2 m)
    have hvN := Int.emod_lt_of_pos v hNpos
    have hw0 := Int.emod_nonneg w (γ2 m)
    have hwN := Int.emod_lt_of_pos w hNpos
    have huv' := hdist u v d_uv; dsimp only at huv'
    have huw' := hdist u w d_uw; dsimp only at huw'
    have hvw' := hdist v w d_vw; dsimp only at hvw'
    rw [abs_of_nonpos (by linarith)] at huv' huw' hvw'
    have h3L' : 3 * ((L : ℤ) * M m) < N m := by
      have : (3 * L : ℤ) ≤ 6 := by exact_mod_cast h3L
      rw [hN]; nlinarith
    have hmod_le : ∀ a b : ℤ, a % N m ≤ b % N m → (b - a) % N m = b % N m - a % N m := by
      intro a b hab
      have ha0 := Int.emod_nonneg a (γ2 m)
      have hbN := Int.emod_lt_of_pos b hNpos
      rw [Int.sub_emod, Int.emod_eq_of_lt (by linarith) (by linarith)]
    have hmod_gt : ∀ a b : ℤ, b % N m < a % N m → (b - a) % N m = N m + b % N m - a % N m := by
      intro a b hab
      have haN := Int.emod_lt_of_pos a hNpos
      have hb0 := Int.emod_nonneg b (γ2 m)
      rw [Int.sub_emod]
      have hd : b % N m - a % N m = (N m + b % N m - a % N m) + N m * (-1) := by ring
      rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    by_cases h1 : w % N m - u % N m ≤ (L : ℤ) * M m
    · refine ⟨u, Or.inl rfl, ?_, ?_, ?_⟩
      · unfold β; simp; positivity
      · unfold β; rw [hmod_le u v huv]; linarith
      · unfold β; rw [hmod_le u w (huv.trans hvw)]; linarith
    by_cases h2 : N m - (v % N m - u % N m) ≤ (L : ℤ) * M m
    · refine ⟨v, Or.inr (Or.inl rfl), ?_, ?_, ?_⟩
      · unfold β
        by_cases hlt : u % N m < v % N m
        · rw [hmod_gt v u hlt]; linarith
        · rw [hmod_le v u (by linarith)]; linarith
      · unfold β; simp; positivity
      · unfold β; rw [hmod_le v w hvw]; linarith
    by_cases h3 : N m - (w % N m - v % N m) ≤ (L : ℤ) * M m
    · refine ⟨w, Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
      · unfold β
        by_cases hlt : u % N m < w % N m
        · rw [hmod_gt w u hlt]; linarith
        · rw [hmod_le w u (by linarith)]; linarith
      · unfold β
        by_cases hlt : v % N m < w % N m
        · rw [hmod_gt w v hlt]; linarith
        · rw [hmod_le w v (by linarith)]; linarith
      · unfold β; simp; positivity
    -- Otherwise all three gaps `(v - u), (w - v), (N - (w - u))` are `≤ L * M m`, contradiction!
    exfalso
    have g1 : v % N m - u % N m ≤ (L : ℤ) * M m := by rcases huv' with h | h <;> linarith
    have g2 : w % N m - v % N m ≤ (L : ℤ) * M m := by rcases hvw' with h | h <;> linarith
    have g3 : N m - (w % N m - u % N m) ≤ (L : ℤ) * M m := by rcases huw' with h | h <;> linarith
    linarith
  -- Sort `b0, b1, b2` by `% N m`
  rcases le_total (b0 % N m) (b1 % N m) with h01' | h10'
  · rcases le_total (b1 % N m) (b2 % N m) with h12' | h21'
    · exact hsorted b0 b1 b2 h01' h12' h01 h02 h12
    · rcases le_total (b0 % N m) (b2 % N m) with h02' | h20'
      · obtain ⟨t, htm, ht0, ht2, ht1⟩ := hsorted b0 b2 b1 h02' h21' h02 h01 h12.symm
        exact ⟨t, by tauto, ht0, ht1, ht2⟩
      · obtain ⟨t, htm, ht2, ht0, ht1⟩ := hsorted b2 b0 b1 h20' h01' h02.symm h12.symm h01
        exact ⟨t, by tauto, ht0, ht1, ht2⟩
  · rcases le_total (b0 % N m) (b2 % N m) with h02' | h20'
    · obtain ⟨t, htm, ht1, ht0, ht2⟩ := hsorted b1 b0 b2 h10' h02' h01.symm h12 h02
      exact ⟨t, by tauto, ht0, ht1, ht2⟩
    · rcases le_total (b1 % N m) (b2 % N m) with h12' | h21'
      · obtain ⟨t, htm, ht1, ht2, ht0⟩ := hsorted b1 b2 b0 h12' h20' h12 h01.symm h02.symm
        exact ⟨t, by tauto, ht0, ht1, ht2⟩
      · obtain ⟨t, htm, ht2, ht1, ht0⟩ := hsorted b2 b1 b0 h21' h10' h12.symm h02.symm h01.symm
        exact ⟨t, by tauto, ht0, ht1, ht2⟩

lemma β2 {m : ℕ} {x y : ℤ}
    (h : q m (x - y) = 0 ∨ q m (x - y) = 1 ∨ q m (x - y) = 5 ∨ q m (x - y) = 6) :
    β m y x 2 ∨ β m x y 2 := by
  have hM := α8 m
  have hN := η1 m
  have hmod := γ3 m (x - y)
  have hfr0 := β9 m (x - y)
  have hfr := ε3 m (x - y)
  rcases h with h0 | h1 | h5 | h6
  · left; have hqn : β3 m (x - y) = 0 := by rw [← γ7, h0]; rfl
    rw [hqn] at hmod; norm_num at hmod; unfold β; simp only [Nat.cast_ofNat]; linarith
  · left; have hqn : β3 m (x - y) = 1 := by rw [← γ7, h1]; rfl
    rw [hqn] at hmod; norm_num at hmod; unfold β; simp only [Nat.cast_ofNat]; linarith
  · right; have hqn : β3 m (x - y) = 5 := by rw [← γ7, h5]; rfl
    rw [hqn] at hmod; norm_num at hmod
    have hpos : 0 < (x - y) % N m := by linarith
    have hlt : (x - y) % N m < N m := Int.emod_lt_of_pos _ (κ2 m)
    have hneg : (y - x) % N m = N m - (x - y) % N m := by
      have hyx : y - x = -(x - y) := by ring
      rw [hyx]
      have hd : -(x - y) = (N m - (x - y) % N m) + N m * (-((x - y) / N m) - 1) := by
        linarith [Int.emod_add_mul_ediv (x - y) (N m)]
      rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    unfold β; rw [hneg]; simp only [Nat.cast_ofNat]; linarith
  · right; have hqn : β3 m (x - y) = 6 := by rw [← γ7, h6]; rfl
    rw [hqn] at hmod; norm_num at hmod
    have hpos : 0 < (x - y) % N m := by linarith
    have hlt : (x - y) % N m < N m := Int.emod_lt_of_pos _ (κ2 m)
    have hneg : (y - x) % N m = N m - (x - y) % N m := by
      have hyx : y - x = -(x - y) := by ring
      rw [hyx]
      have hd : -(x - y) = (N m - (x - y) % N m) + N m * (-((x - y) / N m) - 1) := by
        linarith [Int.emod_add_mul_ediv (x - y) (N m)]
      rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by linarith) (by linarith)]
    unfold β; rw [hneg]; simp only [Nat.cast_ofNat]; linarith

/-- Lemma 8(i) (`lem:b3`): if `v7(b0 - b2) > v7(b1 - b2)` (with `v7(b0 - b2) <= m`),
some 7-coprime multiplier puts `{b0, b1, b2}` in a closed arc of length `M m`. -/
lemma η8 {m : ℕ} {b0 b1 b2 : ℤ}
    (hx_le : ψ m (b0 - b2) ≤ m) (hgt : ψ m (b1 - b2) < ψ m (b0 - b2)) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧
      ∃ t : ℤ, (t = u * b0 ∨ t = u * b1 ∨ t = u * b2) ∧
        β m t (u * b0) 1 ∧ β m t (u * b1) 1 ∧ β m t (u * b2) 1 := by
  set x := b0 - b2
  set y := b1 - b2
  have hy_lt : ψ m y < m := by omega
  -- Step 1: set `x` to have `q(u1 * x) = 0` (if `v7 x < m`) or `(u1 * x) % N m = M m` (if `v7 x = m`)
  have hstep1 : ∃ u1 : ℤ, ¬ (7 : ℤ) ∣ u1 ∧ β m (u1 * b2) (u1 * b0) 1 := by
    by_cases hxm : ψ m x < m
    · obtain ⟨k1, hk1⟩ := Θ hxm rfl 0
      refine ⟨ε m (ψ m x) k1, θ hxm k1, ?_⟩
      have hmul : ε m (ψ m x) k1 * b0 - ε m (ψ m x) k1 * b2 =
          ε m (ψ m x) k1 * x := by ring
      unfold β; rw [hmul]
      have hqn : β3 m (ε m (ψ m x) k1 * x) = 0 := by rw [← γ7, hk1]; rfl
      have hmod := γ3 m (ε m (ψ m x) k1 * x)
      rw [hqn] at hmod; norm_num at hmod
      have hfr := ε3 m (ε m (ψ m x) k1 * x)
      simp only [Nat.cast_one, one_mul]; linarith
    · have hxeq : ψ m x = m := by omega
      obtain ⟨u1, hu1, hqu1⟩ := α5 hxeq (by decide : (1 : ZMod 7) ≠ 0)
      refine ⟨u1, hu1, ?_⟩
      have hmul : u1 * b0 - u1 * b2 = u1 * x := by ring
      unfold β; rw [hmul]
      have hM : M m ∣ u1 * x := dvd_mul_of_dvd_right (γ (m := m) (by omega)) u1
      have hfr0 : ρ m (u1 * x) = 0 := (α9 m _).mpr hM
      have hqn : β3 m (u1 * x) = 1 := by rw [← γ7, hqu1]; rfl
      have hmod := γ3 m (u1 * x)
      rw [hqn, hfr0] at hmod; norm_num at hmod
      simp only [Nat.cast_one, one_mul]; linarith
  obtain ⟨u1, hu1, hx_arc⟩ := hstep1
  -- Step 2: apply `lamLevel m (v7 y) k2` to set `q(u2 * u1 * y) = 0` while fixing `u1 * x` mod `N m`!
  have hvy' : ψ m (u1 * y) = ψ m y := Δ hu1
  obtain ⟨k2, hk2⟩ := Θ hy_lt hvy' 0
  set u2 := ε m (ψ m y) k2
  have hu2 : ¬ (7 : ℤ) ∣ u2 := θ hy_lt k2
  have hx_fixed : (u2 * (u1 * b0) - u2 * (u1 * b2)) % N m = (u1 * b0 - u1 * b2) % N m := by
    have hmul : u2 * (u1 * b0) - u2 * (u1 * b2) = u2 * (u1 * x) := by ring
    have hmul' : u1 * b0 - u1 * b2 = u1 * x := by ring
    rw [hmul, hmul']
    have hdvd : (7 : ℤ) ^ (ψ m y + 1) ∣ u1 * x :=
      dvd_mul_of_dvd_right (γ (m := m) (by omega)) u1
    exact ξ hy_lt k2 hdvd
  refine ⟨u2 * u1, ν hu2 hu1, u2 * u1 * b2, Or.inr (Or.inr rfl), ?_, ?_, ?_⟩
  · unfold β
    have h1 : u2 * u1 * b0 - u2 * u1 * b2 = u2 * (u1 * b0) - u2 * (u1 * b2) := by ring
    rw [h1, hx_fixed]; exact hx_arc
  · unfold β
    have h1 : u2 * u1 * b1 - u2 * u1 * b2 = u2 * (u1 * y) := by ring
    rw [h1]
    have hqn : β3 m (u2 * (u1 * y)) = 0 := by rw [← γ7, hk2]; rfl
    have hmod := γ3 m (u2 * (u1 * y))
    rw [hqn] at hmod; norm_num at hmod
    have hfr := ε3 m (u2 * (u1 * y))
    simp only [Nat.cast_one, one_mul]; linarith
  · unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [α8 m]

/-- Lemma 8(ii) (`j = 2`): if `v7(x) = v7(y) = h < m` and `r7(y) = 2 * r7(x)` (for ANY two
integers `x, y`), some 7-coprime multiplier puts BOTH `q(u * x)` and `q(u * y)` in `{0, 6}`
(and if `x = b0 - b2, y = b1 - b2`, `{b0, b1, b2}` in a closed arc of length `M m`). -/
lemma θ1 {m h : ℕ} (hh : h < m) {x y : ℤ}
    (hx : ψ m x = h) (hy : ψ m y = h) (hr : r7 m y = 2 * r7 m x) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧
      (q m (u * x) = 0 ∨ q m (u * x) = 6) ∧ (q m (u * y) = 0 ∨ q m (u * y) = 6) ∧
      (q m (u * (y - x)) = 0 ∨ q m (u * (y - x)) = 6) := by
  set e := 2 * x - y
  have he_gt : h < ψ m e := by
    have hpowx : (7 : ℤ) ^ h ∣ x := γ (m := m) (by omega)
    have hpowy : (7 : ℤ) ^ h ∣ y := γ (m := m) (by omega)
    have h7div : (7 : ℤ) ∣ 2 * (x / (7 : ℤ) ^ h) - y / (7 : ℤ) ^ h := by
      have hcast : ((2 * (x / (7 : ℤ) ^ h) - y / (7 : ℤ) ^ h : ℤ) : ZMod 7) = 0 := by
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
        have hrx : ((x / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m x := by unfold r7; rw [hx]
        have hry : ((y / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m y := by unfold r7; rw [hy]
        rw [hrx, hry, hr]; ring
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hcast
    obtain ⟨t, ht⟩ := h7div
    have hpowe : (7 : ℤ) ^ (h + 1) ∣ e := by
      refine ⟨t, ?_⟩
      have hxe := (Int.mul_ediv_cancel' hpowx).symm
      have hye := (Int.mul_ediv_cancel' hpowy).symm
      rw [pow_succ, mul_assoc, ← ht]
      linear_combination 2 * hxe - hye
    by_contra hle
    exact α1 (by omega : ψ m e ≤ m) (by omega : ψ m e < h + 1) hpowe
  -- Step 1: set `e` to have `q(u1 * e) = 0` (if `v7 e < m`), `q(u1 * e) = 1` with `M m ∣ u1 * e` (if `v7 e = m`), or `N m ∣ e` (if `v7 e > m`).
  -- In ALL three cases, `2 * q(u1 * x) - q(u1 * y) ∈ {0, 1, 6}`!
  have hstep1 : ∃ u1 : ℤ, ¬ (7 : ℤ) ∣ u1 ∧
      (2 * q m (u1 * x) - q m (u1 * y) = 0 ∨
       (2 * q m (u1 * x) - q m (u1 * y) = 1 ∧ ρ m (u1 * x) ≤ ρ m (u1 * y)) ∨
       2 * q m (u1 * x) - q m (u1 * y) = 6) := by
    by_cases hem : ψ m e < m
    · obtain ⟨k1, hk1⟩ := Θ hem rfl 0
      set u1 := ε m (ψ m e) k1
      refine ⟨u1, θ hem k1, ?_⟩
      have hqe0 : q m (2 * (u1 * x) - u1 * y) = 0 := by
        rw [show 2 * (u1 * x) - u1 * y = u1 * e by ring]; exact hk1
      have h2x := ν6 m (u1 * x) (u1 * x)
      rw [show u1 * x + u1 * x = 2 * (u1 * x) by ring] at h2x
      have hsub := ρ5 m (2 * (u1 * x)) (u1 * y)
      rw [hqe0, h2x] at hsub
      have hfx0 : 0 ≤ ρ m (u1 * x) := β9 m (u1 * x)
      by_cases hc1 : ρ m (u1 * x) + ρ m (u1 * x) < M m
      · by_cases hc2 : ρ m (u1 * y) ≤ ρ m (2 * (u1 * x))
        · rw [if_pos hc1, if_pos hc2] at hsub
          left; linear_combination -hsub
        · rw [if_pos hc1, if_neg hc2] at hsub
          right; left
          refine ⟨by linear_combination -hsub, ?_⟩
          have hf2x : ρ m (2 * (u1 * x)) = 2 * ρ m (u1 * x) := by
            unfold ρ at hc1 hfx0 ⊢
            rw [show 2 * (u1 * x) = u1 * x + u1 * x by ring, Int.add_emod]
            rw [Int.emod_eq_of_lt (by omega) (by omega)]
            omega
          omega
      · by_cases hc2 : ρ m (u1 * y) ≤ ρ m (2 * (u1 * x))
        · rw [if_neg hc1, if_pos hc2] at hsub
          right; right
          have h6 : 2 * q m (u1 * x) - q m (u1 * y) = -1 := by linear_combination -hsub
          rw [h6]; decide
        · rw [if_neg hc1, if_neg hc2] at hsub
          left; linear_combination -hsub
    · by_cases heeq : ψ m e = m
      · obtain ⟨u1, hu1, hqu1⟩ := α5 heeq (by decide : (1 : ZMod 7) ≠ 0)
        refine ⟨u1, hu1, ?_⟩
        have hM : M m ∣ 2 * (u1 * x) - u1 * y := by
          have : 2 * (u1 * x) - u1 * y = u1 * e := by ring
          rw [this]; exact dvd_mul_of_dvd_right (γ (m := m) (by omega)) u1
        have h2 := γ4 hM
        rw [show 2 * (u1 * x) - u1 * y = u1 * e by ring, hqu1] at h2
        have hfb := κ0 hM
        have hfx0 : 0 ≤ ρ m (u1 * x) := β9 m (u1 * x)
        by_cases hlt : ρ m (u1 * x) + ρ m (u1 * x) < M m
        · rw [if_pos hlt] at h2
          right; left
          refine ⟨by linear_combination h2, ?_⟩
          rw [hfb, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        · rw [if_neg hlt] at h2
          left; linear_combination h2
      · -- `v7 m e = m + 1`, so `N m ∣ e`, hence `M m ∣ e` and `q m e = 0`!
        refine ⟨1, by decide, ?_⟩
        simp only [one_mul]
        have hM : M m ∣ 2 * x - y := γ (m := m) (x := e) (by omega)
        have hN : N m ∣ 2 * x - y := by
          by_contra h
          have : ψ m e ≤ m := (β6 m e).mpr h
          omega
        have hqe : q m (2 * x - y) = 0 := by
          unfold q β3
          rw [Int.emod_eq_zero_of_dvd hN]; simp
        have h2 := γ4 hM
        rw [hqe] at h2
        split_ifs at h2
        · left; linear_combination h2
        · right; right
          have h6 : 2 * q m x - q m y = -1 := by linear_combination h2
          rw [h6]; decide
  obtain ⟨u1, hu1, h2xy⟩ := hstep1
  have hvx1 : ψ m (u1 * x) = h := by rw [Δ hu1, hx]
  have hvy1 : ψ m (u1 * y) = h := by rw [Δ hu1, hy]
  have hrx1 : r7 m (u1 * y) = 2 * r7 m (u1 * x) := by
    rw [Ψ hu1, Ψ hu1, hr]; ring
  have hpx1 : (7 : ℤ) ^ h ∣ u1 * x := γ (m := m) (by omega)
  have hpy1 : (7 : ℤ) ^ h ∣ u1 * y := γ (m := m) (by omega)
  have hinv : ∀ k2 : ℤ,
      2 * q m (ε m h k2 * (u1 * x)) - q m (ε m h k2 * (u1 * y)) =
        2 * q m (u1 * x) - q m (u1 * y) := by
    intro k2
    rw [(α4 hh k2 hpx1).1, (α4 hh k2 hpy1).1]
    have hrx' : (((u1 * x) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (u1 * x) := by unfold r7; rw [hvx1]
    have hry' : (((u1 * y) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (u1 * y) := by unfold r7; rw [hvy1]
    rw [hrx', hry', hrx1]; ring
  let target : ZMod 7 := if 2 * q m (u1 * x) - q m (u1 * y) = 6 then 6 else 0
  obtain ⟨k2, hk2⟩ := Θ hh hvx1 target
  set u2 := ε m h k2
  have hu2 : ¬ (7 : ℤ) ∣ u2 := θ hh k2
  have hqx2 : q m (u2 * (u1 * x)) = target := hk2
  have hqy2 : q m (u2 * (u1 * y)) = 0 ∨ q m (u2 * (u1 * y)) = 6 := by
    have hi := hinv k2
    rw [hqx2] at hi
    rcases h2xy with h0 | ⟨h1, _⟩ | h6
    · have ht : target = 0 := by simp only [target, h0]; decide
      rw [h0, ht] at hi; left; linear_combination -hi
    · have ht : target = 0 := by simp only [target, h1]; decide
      rw [h1, ht] at hi; right
      have : q m (u2 * (u1 * y)) = -1 := by linear_combination -hi
      rw [this]; decide
    · have ht : target = 6 := by simp only [target, h6]; decide
      rw [h6, ht] at hi; right
      have : q m (u2 * (u1 * y)) = 2 * 6 - 6 := by linear_combination -hi
      rw [this]; decide
  have hqyx : q m (u2 * (u1 * y) - u2 * (u1 * x)) = 0 ∨
      q m (u2 * (u1 * y) - u2 * (u1 * x)) = 6 := by
    have hsub := ρ5 m (u2 * (u1 * y)) (u2 * (u1 * x))
    rcases h2xy with h0 | ⟨h1, hfle1⟩ | h6
    · have ht : target = 0 := by simp only [target, h0]; decide
      have hy0 : q m (u2 * (u1 * y)) = 0 := by
        have hi := hinv k2; rw [hqx2, ht, h0] at hi; linear_combination -hi
      rw [hqx2, ht, hy0] at hsub; split_ifs at hsub
      · left; rw [hsub]; decide
      · right; rw [hsub]; decide
    · have ht : target = 0 := by simp only [target, h1]; decide
      have hy6 : q m (u2 * (u1 * y)) = 6 := by
        have hi := hinv k2; rw [hqx2, ht, h1] at hi
        have : q m (u2 * (u1 * y)) = -1 := by linear_combination -hi
        rw [this]; decide
      have hfle : ρ m (u2 * (u1 * x)) ≤ ρ m (u2 * (u1 * y)) := by
        rw [(α4 hh k2 hpx1).2, (α4 hh k2 hpy1).2]
        exact hfle1
      rw [hqx2, ht, hy6, if_pos hfle] at hsub
      right; rw [hsub]; decide
    · have ht : target = 6 := by simp only [target, h6]; decide
      have hy6 : q m (u2 * (u1 * y)) = 6 := by
        have hi := hinv k2; rw [hqx2, ht, h6] at hi
        have : q m (u2 * (u1 * y)) = 2 * 6 - 6 := by linear_combination -hi
        rw [this]; decide
      rw [hqx2, ht, hy6] at hsub; split_ifs at hsub
      · left; rw [hsub]; decide
      · right; rw [hsub]; decide
  refine ⟨u2 * u1, ν hu2 hu1, ?_, ?_, ?_⟩
  · rw [mul_assoc, hqx2]; dsimp only [target]; split_ifs <;> simp
  · rw [mul_assoc]; exact hqy2
  · have : u2 * u1 * (y - x) = u2 * (u1 * y) - u2 * (u1 * x) := by ring
    rw [this]; exact hqyx

/-- Wrapper of `lem_b3_ratio2_pair` giving a closed arc of length `M m` for `{b0, b1, b2}`. -/
lemma θ9 {m h : ℕ} (hh : h < m) {b0 b1 b2 : ℤ}
    (hx : ψ m (b0 - b2) = h) (hy : ψ m (b1 - b2) = h)
    (hr : r7 m (b1 - b2) = 2 * r7 m (b0 - b2)) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧
      ∃ t : ℤ, (t = u * b0 ∨ t = u * b1 ∨ t = u * b2) ∧
        β m t (u * b0) 1 ∧ β m t (u * b1) 1 ∧ β m t (u * b2) 1 := by
  obtain ⟨u, hu, hqx, hqy, hqyx⟩ := θ1 hh hx hy hr
  have h02 : q m (u * b0 - u * b2) = 0 ∨ q m (u * b0 - u * b2) = 6 := by
    rwa [show u * b0 - u * b2 = u * (b0 - b2) by ring]
  have h12 : q m (u * b1 - u * b2) = 0 ∨ q m (u * b1 - u * b2) = 6 := by
    rwa [show u * b1 - u * b2 = u * (b1 - b2) by ring]
  have h10 : q m (u * b1 - u * b0) = 0 ∨ q m (u * b1 - u * b0) = 6 := by
    rwa [show u * b1 - u * b0 = u * ((b1 - b2) - (b0 - b2)) by ring]
  obtain ⟨t, htm, ht0, ht1, ht2⟩ := γ0 (L := 1) (by decide)
    (β7 h10) (β7 h02).symm (β7 h12).symm
  exact ⟨u, hu, t, htm, ht0, ht1, ht2⟩

/-- Lemma 8(ii) (`j = 3`) using ONLY `lamLevel m h k` (preserving all multiples of `7^(h+1)`!). -/
lemma ε9 {m h : ℕ} (hh : h < m) {b0 b1 b2 : ℤ}
    (hx : ψ m (b0 - b2) = h) (hy : ψ m (b1 - b2) = h)
    (hr : r7 m (b1 - b2) = 3 * r7 m (b0 - b2)) :
    ∃ k : ℤ,
      (q m (ε m h k * (b1 - b2)) = 0 ∨
       q m (ε m h k * (b1 - b2)) = 5 ∨
       q m (ε m h k * (b1 - b2)) = 6) ∧
      ∃ t : ℤ, β m t (ε m h k * b0) 2 ∧
        β m t (ε m h k * b1) 2 ∧
        β m t (ε m h k * b2) 2 := by
  set x := b0 - b2
  set y := b1 - b2
  have hpx : (7 : ℤ) ^ h ∣ x := γ (m := m) (by omega)
  have hpy : (7 : ℤ) ^ h ∣ y := γ (m := m) (by omega)
  have hchoice : ∀ u0 δ : ZMod 7, (δ = 0 ∨ δ = 1) →
      ∃ a : ZMod 7,
        (a = 0 ∨ a = 1 ∨ a = 5 ∨ a = 6) ∧
        (3 * a + u0 = 0 ∨ 3 * a + u0 = 5 ∨ 3 * a + u0 = 6) ∧
        (2 * a + u0 - δ = 0 ∨ 2 * a + u0 - δ = 1 ∨ 2 * a + u0 - δ = 5 ∨ 2 * a + u0 - δ = 6) := by
    decide
  set u0 : ZMod 7 := q m y - 3 * q m x
  set δ : ZMod 7 := if ρ m x ≤ ρ m y then 0 else 1
  have hδ : δ = 0 ∨ δ = 1 := by dsimp only [δ]; split_ifs <;> simp
  obtain ⟨a, ha, hb, hc⟩ := hchoice u0 δ hδ
  obtain ⟨k, hk⟩ := Θ hh hx a
  set u := ε m h k
  have hqx : q m (u * x) = a := hk
  have hqy : q m (u * y) = 3 * a + u0 := by
    have h1 := (α4 hh k hpx).1
    have h2 := (α4 hh k hpy).1
    have hrx' : ((x / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m x := by unfold r7; rw [hx]
    have hry' : ((y / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m y := by unfold r7; rw [hy]
    rw [hrx'] at h1; rw [hry', hr] at h2
    rw [hqx] at h1
    dsimp only [u0]; linear_combination h2 - 3 * h1
  have hqyx : q m (u * y - u * x) = 2 * a + u0 - δ := by
    rw [ρ5, (α4 hh k hpx).2, (α4 hh k hpy).2, hqx, hqy]
    dsimp only [δ]; ring
  have h02 : q m (u * b0 - u * b2) = 0 ∨ q m (u * b0 - u * b2) = 1 ∨
      q m (u * b0 - u * b2) = 5 ∨ q m (u * b0 - u * b2) = 6 := by
    rw [show u * b0 - u * b2 = u * x by ring, hqx]; exact ha
  have h12 : q m (u * b1 - u * b2) = 0 ∨ q m (u * b1 - u * b2) = 1 ∨
      q m (u * b1 - u * b2) = 5 ∨ q m (u * b1 - u * b2) = 6 := by
    rw [show u * b1 - u * b2 = u * y by ring, hqy]
    rcases hb with h | h | h
    · left; exact h
    · right; right; left; exact h
    · right; right; right; exact h
  have h10 : q m (u * b1 - u * b0) = 0 ∨ q m (u * b1 - u * b0) = 1 ∨
      q m (u * b1 - u * b0) = 5 ∨ q m (u * b1 - u * b0) = 6 := by
    rw [show u * b1 - u * b0 = u * y - u * x by ring, hqyx]; exact hc
  obtain ⟨t, _, ht0, ht1, ht2⟩ := γ0 (L := 2) (by decide)
    (β2 h10) (β2 h02).symm (β2 h12).symm
  exact ⟨k, by rw [hqy]; exact hb, t, ht0, ht1, ht2⟩

/-- Helper: `r7 m (-x) = -r7 m x` and `v7 m (-x) = v7 m x`. -/
lemma ξ2 (m : ℕ) (x : ℤ) : ψ m (-x) = ψ m x := by
  have h := Δ (m := m) (u := -1) (x := x) (by decide)
  simpa using h

lemma θ7 (m : ℕ) (x : ℤ) : r7 m (-x) = -r7 m x := by
  have h := Ψ (m := m) (u := -1) (x := x) (by decide)
  simpa using h

lemma τ8 {m h : ℕ} {x y : ℤ}
    (hx : ψ m x = h) (hy : ψ m y = h) (hxy : ψ m (x + y) = h) :
    r7 m (x + y) = r7 m x + r7 m y := by
  unfold r7; rw [hx, hy, hxy]
  have hpx : (7 : ℤ) ^ h ∣ x := γ (m := m) (by omega)
  have hpy : (7 : ℤ) ^ h ∣ y := γ (m := m) (by omega)
  rw [Int.add_ediv_of_dvd_left hpx, Int.cast_add]

lemma ρ2 {m : ℕ} (x y : ℤ) : min (ψ m x) (ψ m y) ≤ ψ m (x + y) := by
  set h := min (ψ m x) (ψ m y)
  by_cases hhm : h ≤ m
  · have hpx : (7 : ℤ) ^ h ∣ x := γ (m := m) (Nat.min_le_left _ _)
    have hpy : (7 : ℤ) ^ h ∣ y := γ (m := m) (Nat.min_le_right _ _)
    have hpxy : (7 : ℤ) ^ h ∣ x + y := dvd_add hpx hpy
    by_contra hlt
    exact α1 (by omega : ψ m (x + y) ≤ m) (by omega) hpxy
  · have hNx : N m ∣ x := by
      by_contra hnd; have := (β6 m x).mpr hnd; omega
    have hNy : N m ∣ y := by
      by_contra hnd; have := (β6 m y).mpr hnd; omega
    have hNxy : N m ∣ x + y := dvd_add hNx hNy
    have hx_le : ψ m x ≤ m + 1 := by unfold ψ; split_ifs <;> omega
    have hy_le : ψ m y ≤ m + 1 := by unfold ψ; split_ifs <;> omega
    unfold ψ; simp [hNxy]; omega

lemma δ0 (m : ℕ) (x y : ℤ) : ψ m (x - y) = ψ m (y - x) := by
  rw [show x - y = -(y - x) by ring, ξ2]

/-- Lemma 3 (`lem:n3`): any 3 elements pairwise distinct mod `N m` can be ordered as `(b0, b1, b2)`
(with `b0, b1, b2` a permutation of `b`) so that either `v7(b1 - b2) < v7(b0 - b2)`, or
`v7(b0 - b2) = v7(b1 - b2)` with `r7(b0 - b2) = 2 * r7(b1 - b2)`, or `v7(b0 - b2) = v7(b1 - b2)`
with `r7(b0 - b2) = 3 * r7(b1 - b2)` and `r7(b0 - b2) = ±s` for any given `s ≠ 0`! -/
lemma ψ4 {m : ℕ} {b : Fin 3 → ℤ} (hdist : ∀ i j : Fin 3, i ≠ j → ¬ N m ∣ b i - b j)
    (s : ZMod 7) (hs : s ≠ 0) :
    ∃ p : Fin 3 ≃ Fin 3,
      ψ m (b (p 1) - b (p 2)) < ψ m (b (p 0) - b (p 2)) ∨
      (ψ m (b (p 0) - b (p 2)) = ψ m (b (p 1) - b (p 2)) ∧
        r7 m (b (p 0) - b (p 2)) = 2 * r7 m (b (p 1) - b (p 2))) ∨
      (ψ m (b (p 0) - b (p 2)) = ψ m (b (p 1) - b (p 2)) ∧
        r7 m (b (p 0) - b (p 2)) = 3 * r7 m (b (p 1) - b (p 2)) ∧
        (r7 m (b (p 0) - b (p 2)) = s ∨ r7 m (b (p 0) - b (p 2)) = -s)) := by
  set v01 := ψ m (b 0 - b 1)
  set v02 := ψ m (b 0 - b 2)
  set v12 := ψ m (b 1 - b 2)
  have hsum : b 0 - b 2 = (b 0 - b 1) + (b 1 - b 2) := by ring
  -- Helper: if one of `v01, v02, v12` is strictly larger than the other two
  by_cases h02_gt : v12 < v02
  · exact ⟨Equiv.refl (Fin 3), Or.inl h02_gt⟩
  by_cases h02_gt' : v01 < v02
  · refine ⟨Equiv.swap (0 : Fin 3) 2, Or.inl ?_⟩
    have hp0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have hp1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have hp2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
    rw [hp0, hp1, hp2, δ0 m (b 1) (b 0), δ0 m (b 2) (b 0)]
    exact h02_gt'
  by_cases h01_gt : v12 < v01
  · refine ⟨Equiv.swap (1 : Fin 3) 2, Or.inl ?_⟩
    have hp0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hp1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    have hp2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    rw [hp0, hp1, hp2, δ0 m (b 2) (b 1)]
    exact h01_gt
  by_cases h12_gt : v02 < v12
  · refine ⟨Equiv.swap (0 : Fin 3) 1, Or.inl ?_⟩
    have hp0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
    have hp1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    have hp2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    rw [hp0, hp1, hp2]
    exact h12_gt
  -- Now `v01 = v02 = v12`!
  have heq1 : v01 = v02 := by omega
  have heq2 : v12 = v02 := by omega
  set h := v02
  have hh_le : h ≤ m := (β6 m (b 0 - b 2)).mpr (hdist 0 2 (by decide))
  set r01 := r7 m (b 0 - b 1)
  set r02 := r7 m (b 0 - b 2)
  set r12 := r7 m (b 1 - b 2)
  have hr01_ne : r01 ≠ 0 := δ6 (by omega)
  have hr02_ne : r02 ≠ 0 := δ6 hh_le
  have hr12_ne : r12 ≠ 0 := δ6 (by omega)
  have hrsum : r02 = r01 + r12 := by
    have := τ8 (m := m) (h := h) heq1 heq2 (by rw [← hsum])
    rwa [← hsum] at this
  -- Finite ZMod 7 case split over `(r01, r12, s)`!
  -- Permutations of `Fin 3` represented by `(p 0, p 1, p 2)`:
  -- 0: (0, 1, 2) -> (r02, r12)
  -- 1: (1, 0, 2) -> (r12, r02)
  -- 2: (0, 2, 1) -> (r01, -r12)
  -- 3: (2, 0, 1) -> (-r12, r01)
  -- 4: (1, 2, 0) -> (-r01, -r02)
  -- 5: (2, 1, 0) -> (-r02, -r01)
  have hfin : ∀ x y s0 : ZMod 7, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → s0 ≠ 0 →
      let z := x + y
      (z = 2 * y ∨ (z = 3 * y ∧ (z = s0 ∨ z = -s0))) ∨
      (y = 2 * z ∨ (y = 3 * z ∧ (y = s0 ∨ y = -s0))) ∨
      (x = 2 * (-y) ∨ (x = 3 * (-y) ∧ (x = s0 ∨ x = -s0))) ∨
      ((-y) = 2 * x ∨ ((-y) = 3 * x ∧ ((-y) = s0 ∨ (-y) = -s0))) ∨
      ((-x) = 2 * (-z) ∨ ((-x) = 3 * (-z) ∧ ((-x) = s0 ∨ (-x) = -s0))) ∨
      ((-z) = 2 * (-x) ∨ ((-z) = 3 * (-x) ∧ ((-z) = s0 ∨ (-z) = -s0))) := by
    decide
  have hcase := hfin r01 r12 s hr01_ne hr12_ne (by rwa [← hrsum]) hs
  dsimp only at hcase; rw [← hrsum] at hcase
  rcases hcase with c0 | c1 | c2 | c3 | c4 | c5
  · refine ⟨Equiv.refl (Fin 3), ?_⟩
    rcases c0 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨heq2.symm, h2⟩)
    · exact Or.inr (Or.inr ⟨heq2.symm, h3, hs'⟩)
  · refine ⟨Equiv.swap (0 : Fin 3) 1, ?_⟩
    rcases c1 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨heq2, h2⟩)
    · exact Or.inr (Or.inr ⟨heq2, h3, hs'⟩)
  · refine ⟨Equiv.swap (1 : Fin 3) 2, ?_⟩
    have hp0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hp1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    have hp2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
    have hv1 : ψ m (b 2 - b 1) = ψ m (b 1 - b 2) := δ0 m (b 2) (b 1)
    have hr1 : r7 m (b 2 - b 1) = -r12 := by rw [show b 2 - b 1 = -(b 1 - b 2) by ring, θ7]
    rcases c2 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨by rw [hp0, hp1, hp2, hv1]; exact heq1.trans heq2.symm,
        by rw [hp0, hp1, hp2, hr1]; exact h2⟩)
    · exact Or.inr (Or.inr ⟨by rw [hp0, hp1, hp2, hv1]; exact heq1.trans heq2.symm,
        by rw [hp0, hp1, hp2, hr1]; exact h3, by rw [hp0, hp2]; exact hs'⟩)
  · refine ⟨(Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2), ?_⟩
    -- p 0 = 2, p 1 = 0, p 2 = 1
    have hp0 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 0 = 2 := by decide
    have hp1 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 1 = 0 := by decide
    have hp2 : ((Equiv.swap (0 : Fin 3) 1).trans (Equiv.swap 1 2)) 2 = 1 := by decide
    have hv1 : ψ m (b 2 - b 1) = ψ m (b 1 - b 2) := δ0 m (b 2) (b 1)
    have hr1 : r7 m (b 2 - b 1) = -r12 := by rw [show b 2 - b 1 = -(b 1 - b 2) by ring, θ7]
    rcases c3 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨by rw [hp0, hp1, hp2, hv1]; exact heq2.trans heq1.symm,
        by rw [hp0, hp1, hp2, hr1]; exact h2⟩)
    · exact Or.inr (Or.inr ⟨by rw [hp0, hp1, hp2, hv1]; exact heq2.trans heq1.symm,
        by rw [hp0, hp1, hp2, hr1]; exact h3, by rw [hp0, hp2, hr1]; exact hs'⟩)
  · refine ⟨(Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2), ?_⟩
    have hp0 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)) 0 = 1 := by decide
    have hp1 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)) 1 = 2 := by decide
    have hp2 : ((Equiv.swap (0 : Fin 3) 2).trans (Equiv.swap 1 2)) 2 = 0 := by decide
    have hv1 : ψ m (b 1 - b 0) = ψ m (b 0 - b 1) := δ0 m (b 1) (b 0)
    have hv2 : ψ m (b 2 - b 0) = ψ m (b 0 - b 2) := δ0 m (b 2) (b 0)
    have hr1 : r7 m (b 1 - b 0) = -r01 := by rw [show b 1 - b 0 = -(b 0 - b 1) by ring, θ7]
    have hr2 : r7 m (b 2 - b 0) = -r02 := by rw [show b 2 - b 0 = -(b 0 - b 2) by ring, θ7]
    rcases c4 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨by rw [hp0, hp1, hp2, hv1, hv2]; exact heq1,
        by rw [hp0, hp1, hp2, hr1, hr2]; exact h2⟩)
    · exact Or.inr (Or.inr ⟨by rw [hp0, hp1, hp2, hv1, hv2]; exact heq1,
        by rw [hp0, hp1, hp2, hr1, hr2]; exact h3, by rw [hp0, hp2, hr1]; exact hs'⟩)
  · refine ⟨Equiv.swap (0 : Fin 3) 2, ?_⟩
    have hp0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have hp1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have hp2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
    have hv1 : ψ m (b 2 - b 0) = ψ m (b 0 - b 2) := δ0 m (b 2) (b 0)
    have hv2 : ψ m (b 1 - b 0) = ψ m (b 0 - b 1) := δ0 m (b 1) (b 0)
    have hr1 : r7 m (b 2 - b 0) = -r02 := by rw [show b 2 - b 0 = -(b 0 - b 2) by ring, θ7]
    have hr2 : r7 m (b 1 - b 0) = -r01 := by rw [show b 1 - b 0 = -(b 0 - b 1) by ring, θ7]
    rcases c5 with h2 | ⟨h3, hs'⟩
    · exact Or.inr (Or.inl ⟨by rw [hp0, hp1, hp2, hv1, hv2]; exact heq1.symm,
        by rw [hp0, hp1, hp2, hr1, hr2]; exact h2⟩)
    · exact Or.inr (Or.inr ⟨by rw [hp0, hp1, hp2, hv1, hv2]; exact heq1.symm,
        by rw [hp0, hp1, hp2, hr1, hr2]; exact h3, by rw [hp0, hp2, hr1]; exact hs'⟩)

/-- Master lemma for 4 elements with not all pairwise valuations equal to `m`:
produces 3 of them in a closed arc of length `M m` after a 7-coprime multiplier! -/
lemma ξ3 {m : ℕ} {c : Fin 4 → ℤ}
    (hdist : ∀ i j : Fin 4, i ≠ j → ¬ N m ∣ c i - c j)
    (hlt : ∃ i j : Fin 4, i ≠ j ∧ ψ m (c i - c j) < m) :
    ∃ p : Fin 4 ≃ Fin 4, ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧
      ∃ t : ℤ, (t = u * c (p 0) ∨ t = u * c (p 1) ∨ t = u * c (p 2)) ∧
        β m t (u * c (p 0)) 1 ∧ β m t (u * c (p 1)) 1 ∧
        β m t (u * c (p 2)) 1 := by
  -- Find a pair `(a, b)` achieving the minimum `v7 m (c a - c b)` over all `a ≠ b`!
  let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun pq => pq.1 ≠ pq.2)
  have hSne : S.Nonempty := ⟨(0, 1), by simp [S]⟩
  obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ := S.exists_min_image (fun pq => ψ m (c pq.1 - c pq.2)) hSne
  have hab_ne : a ≠ b := (Finset.mem_filter.mp hab_mem).2
  set h := ψ m (c a - c b)
  have hh_lt : h < m := by
    obtain ⟨i, j, hij, hv⟩ := hlt
    have hle : h ≤ ψ m (c i - c j) := hab_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    omega
  have hall_ge : ∀ i j : Fin 4, i ≠ j → h ≤ ψ m (c i - c j) := fun i j hij =>
    hab_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  -- Check if ANY pair `(i, j)` with `i ≠ j` has `h < v7 m (c i - c j)`!
  by_cases hgt : ∃ i j : Fin 4, i ≠ j ∧ h < ψ m (c i - c j)
  · obtain ⟨i, j, hij, hv_gt⟩ := hgt
    -- One of `a, b` must have `v7 m (c k - c j) = h`, because if both had `> h`, then
    -- `v7 m (c a - c b) = v7 m ((c a - c j) + (c j - c b)) > h`, contradiction!
    have hex_k : ∃ k : Fin 4, k ≠ i ∧ k ≠ j ∧ ψ m (c k - c j) = h := by
      by_cases ha : ψ m (c a - c j) = h
      · have hne1 : a ≠ i := by
          intro h1; subst h1; omega
        have hne2 : a ≠ j := by
          intro h2; subst h2; unfold ψ at ha; simp at ha; omega
        exact ⟨a, hne1, hne2, ha⟩
      · have ha_gt : h < ψ m (c a - c j) := by
          by_cases haj : a = j
          · subst haj; unfold ψ; simp; omega
          · have := hall_ge a j haj; omega
        have hb_eq : ψ m (c b - c j) = h := by
          by_contra hb_ne
          have hb_gt : h < ψ m (c b - c j) := by
            by_cases hbj : b = j
            · subst hbj; unfold ψ; simp; omega
            · have := hall_ge b j hbj; omega
          have hsum : c a - c b = (c a - c j) + (-(c b - c j)) := by ring
          have hmin := ρ2 (m := m) (c a - c j) (-(c b - c j))
          rw [← hsum, ξ2] at hmin
          omega
        have hne1 : b ≠ i := by intro h1; subst h1; omega
        have hne2 : b ≠ j := by intro h2; subst h2; unfold ψ at hb_eq; simp at hb_eq; omega
        exact ⟨b, hne1, hne2, hb_eq⟩
    obtain ⟨k, hki, hkj, hvk⟩ := hex_k
    -- Build a perm `p` mapping `0 ↦ i, 1 ↦ k, 2 ↦ j`!
    have hex_p : ∃ p : Fin 4 ≃ Fin 4, p 0 = i ∧ p 1 = k ∧ p 2 = j := by
      have hcard : ({i, k, j} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hkj]
        · simp [hki.symm, hij]
      have hcompl : (Finset.univ \ ({i, k, j} : Finset (Fin 4))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {i, k, j} := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        simp [hcard] at hle
      obtain ⟨l, hl⟩ := hcompl
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
        not_or] at hl
      let f : Fin 4 → Fin 4 := fun x => match x.val with | 0 => i | 1 => k | 2 => j | _ => l
      have hf_inj : Function.Injective f := by
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢ <;>
          first | exact absurd hxy hij | exact absurd hxy hij.symm
                | exact absurd hxy hki | exact absurd hxy hki.symm
                | exact absurd hxy hkj | exact absurd hxy hkj.symm
                | exact absurd hxy hl.1 | exact absurd hxy.symm hl.1
                | exact absurd hxy hl.2.1 | exact absurd hxy.symm hl.2.1
                | exact absurd hxy hl.2.2 | exact absurd hxy.symm hl.2.2
      exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), rfl, rfl, rfl⟩
    obtain ⟨p, hp0, hp1, hp2⟩ := hex_p
    have hv_le : ψ m (c i - c j) ≤ m := (β6 m (c i - c j)).mpr (hdist i j hij)
    obtain ⟨u, hu, t, htm, ht0, ht1, ht2⟩ := η8 hv_le (by omega : ψ m (c k - c j) < ψ m (c i - c j))
    exact ⟨p, u, hu, t, by rw [hp0, hp1, hp2]; exact htm,
      by rw [hp0]; exact ht0, by rw [hp1]; exact ht1, by rw [hp2]; exact ht2⟩
  · -- ALL 6 pairwise differences have `v7 = h < m`!
    have hall_eq : ∀ i j : Fin 4, i ≠ j → ψ m (c i - c j) = h := by
      intro i j hij
      have hge := hall_ge i j hij
      have hle : ¬ h < ψ m (c i - c j) := fun hlt' => hgt ⟨i, j, hij, hlt'⟩
      omega
    -- Map `c i` to `x i := ((c i - c 0) / 7^h : ZMod 7)`: pairwise distinct in `ZMod 7`!
    let x : Fin 4 → ZMod 7 := fun i => (((c i - c 0) / (7 : ℤ) ^ h : ℤ) : ZMod 7)
    have hx_sub : ∀ i j : Fin 4, i ≠ j → x i - x j = r7 m (c i - c j) := by
      intro i j hij
      have hpi : (7 : ℤ) ^ h ∣ c i - c 0 := by
        by_cases hi : i = 0
        · subst hi; simp
        · exact γ (m := m) (by rw [hall_eq i 0 hi])
      have hpj : (7 : ℤ) ^ h ∣ c j - c 0 := by
        by_cases hj : j = 0
        · subst hj; simp
        · exact γ (m := m) (by rw [hall_eq j 0 hj])
      unfold r7; rw [hall_eq i j hij]
      dsimp only [x]
      rw [show c i - c j = (c i - c 0) - (c j - c 0) by ring,
        Int.sub_ediv_of_dvd_sub (dvd_sub hpi hpj), Int.cast_sub]
    have hx_inj : ∀ i j : Fin 4, i ≠ j → x i ≠ x j := by
      intro i j hij hEq
      have hr0 : r7 m (c i - c j) = 0 := by rw [← hx_sub i j hij, hEq, sub_self]
      exact δ6 (by rw [hall_eq i j hij]; omega) hr0
    -- Every 4 distinct elements of `ZMod 7` contain a 3-term arithmetic progression `x i1 - x i2 = 2 * (x i0 - x i2)`!
    have hAP : ∀ x0 x1 x2 x3 : ZMod 7,
        x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
        ∃ i0 i1 i2 : Fin 4, i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
          let f : Fin 4 → ZMod 7 := ![x0, x1, x2, x3]
          f i1 - f i2 = 2 * (f i0 - f i2) := by
      decide
    obtain ⟨i0, i1, i2, h01, h02, h12, hratio⟩ := hAP (x 0) (x 1) (x 2) (x 3)
      (hx_inj 0 1 (by decide)) (hx_inj 0 2 (by decide)) (hx_inj 0 3 (by decide))
      (hx_inj 1 2 (by decide)) (hx_inj 1 3 (by decide)) (hx_inj 2 3 (by decide))
    have hfx : ∀ i : Fin 4, (![x 0, x 1, x 2, x 3] : Fin 4 → ZMod 7) i = x i := by
      intro i; fin_cases i <;> rfl
    dsimp only at hratio; rw [hfx, hfx, hfx, hx_sub i1 i2 h12, hx_sub i0 i2 h02] at hratio
    -- Build perm `p` with `p 0 = i0, p 1 = i1, p 2 = i2`!
    have hex_p : ∃ p : Fin 4 ≃ Fin 4, p 0 = i0 ∧ p 1 = i1 ∧ p 2 = i2 := by
      have hcard : ({i0, i1, i2} : Finset (Fin 4)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h12]
        · simp [h01, h02]
      have hcompl : (Finset.univ \ ({i0, i1, i2} : Finset (Fin 4))).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        simp [hcard] at hle
      obtain ⟨l, hl⟩ := hcompl
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
        not_or] at hl
      let f : Fin 4 → Fin 4 := fun y => match y.val with | 0 => i0 | 1 => i1 | 2 => i2 | _ => l
      have hf_inj : Function.Injective f := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp [f] at huv ⊢ <;>
          first | exact absurd huv h01 | exact absurd huv h01.symm
                | exact absurd huv h02 | exact absurd huv h02.symm
                | exact absurd huv h12 | exact absurd huv h12.symm
                | exact absurd huv hl.1 | exact absurd huv.symm hl.1
                | exact absurd huv hl.2.1 | exact absurd huv.symm hl.2.1
                | exact absurd huv hl.2.2 | exact absurd huv.symm hl.2.2
      exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj), rfl, rfl, rfl⟩
    obtain ⟨p, hp0, hp1, hp2⟩ := hex_p
    obtain ⟨u, hu, t, htm, ht0, ht1, ht2⟩ := θ9 hh_lt (hall_eq i0 i2 h02) (hall_eq i1 i2 h12) hratio
    exact ⟨p, u, hu, t, by rw [hp0, hp1, hp2]; exact htm,
      by rw [hp0]; exact ht0, by rw [hp1]; exact ht1, by rw [hp2]; exact ht2⟩

/- #### Section 6 Subcases (`|A_1| >= |A_2|, |A_4|`) -/

lemma υ {m : ℕ} (hm : 1 ≤ m) {d : Fin 5 → ℤ} {r : ZMod 7} (hr : r ≠ 0)
    (c : Fin 5 → ZMod 7) (hc : ∀ i, (d i : ZMod 7) = r * c i)
    (h : ∃ k : ZMod 7, ∀ i : Fin 5,
      q m (d i) + k * c i ≠ 0 ∧ q m (d i) + k * c i ≠ 6) :
    γ1 m d := by
  obtain ⟨k, hk⟩ := h
  have hinv_ex : ∀ r0 : ZMod 7, r0 ≠ 0 → ∃ r' : ZMod 7, r' * r0 = 1 := by decide
  obtain ⟨r', hinv⟩ := hinv_ex r hr
  apply τ2 hm
  refine ⟨k * r', fun i => ?_⟩
  have h1 : k * r' * (d i : ZMod 7) = k * c i := by
    rw [hc i]; linear_combination k * c i * hinv
  rw [h1]; exact hk i

lemma κ {u : ℤ} (hu : ¬ (7 : ℤ) ∣ u) : (u : ZMod 7) ≠ 0 :=
  fun h => hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp h)

lemma α3 {a b : ZMod 7} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  revert a b ha hb; decide

lemma Ξ {m : ℕ} {z : ℤ} (hvz : ψ m z = m) : q m z = r7 m z := by
  have hMz : M m ∣ z := γ (m := m) (by omega)
  obtain ⟨t, ht⟩ := hMz
  unfold q β3 r7; rw [hvz, ht]
  have hMpos := α8 m; have hMne := κ9 m
  rw [show M m = (7 : ℤ) ^ m by rfl] at *
  rw [Int.mul_ediv_cancel_left t hMne]
  have hmod : (7 ^ m * t) % (7 * 7 ^ m) = 7 ^ m * (t % 7) := by
    rw [mul_comm 7 ((7 : ℤ) ^ m), Int.mul_emod_mul_of_pos _ _ hMpos]
  rw [η1, show M m = (7 : ℤ) ^ m by rfl, hmod, Int.mul_ediv_cancel_left _ hMne]
  have ht0 : 0 ≤ t % 7 := Int.emod_nonneg t (by decide)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg ht0]
  exact ZMod.intCast_mod t 7

lemma ε8 {u : ZMod 7} (hu : u ≠ 0) : ¬ (7 : ℤ) ∣ (u.val : ℤ) := by
  intro hd
  have h0 : ((u.val : ℤ) : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h0
  exact hu h0

lemma β1 {m : ℕ} (hm : 1 ≤ m) {x : ℤ} (hx : (x : ZMod 7) = 0) :
    1 ≤ ψ m x := by
  have h7 : (7 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 7).mp hx
  by_contra hlt
  have h0 : ψ m x = 0 := by omega
  exact α1 (by omega : ψ m x ≤ m) (by omega : ψ m x < 1) (by simpa using h7)

lemma η9 (m : ℕ) (x : ℤ) :
    q m (2 * x) = 2 * q m x ∨ q m (2 * x) = 2 * q m x + 1 := by
  obtain ⟨c, hc, hq⟩ := γ8 m (k := 2) (by decide) x
  have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
  rw [h2] at hq
  interval_cases c
  · left; simpa using hq
  · right; simpa using hq

lemma ν4 (m : ℕ) (x : ℤ) :
    q m (3 * x) = 3 * q m x ∨ q m (3 * x) = 3 * q m x + 1 ∨ q m (3 * x) = 3 * q m x + 2 := by
  obtain ⟨c, hc, hq⟩ := γ8 m (k := 3) (by decide) x
  have h3 : ((3 : ℕ) : ℤ) = 3 := rfl
  rw [h3] at hq
  interval_cases c
  · left; simpa using hq
  · right; left; simpa using hq
  · right; right; simpa using hq

lemma β0 {m : ℕ} {x y : ℤ} (hM : M m ∣ x - y) :
    q m x - q m y = q m (x - y) := by
  have hx : x = y + (x - y) := by ring
  have hq := (ξ7 m (x := y) (y := x - y) hM).1
  rw [← hx] at hq
  linear_combination hq

lemma ν1 {m : ℕ} {u x y : ℤ} (hM : M m ∣ x - y) :
    q m (u * x) - q m (u * y) = (u : ZMod 7) * (q m x - q m y) := by
  have hM' : M m ∣ u * x - u * y := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right hM u
  rw [β0 hM', ← mul_sub, η2 m u hM, β0 hM]

lemma ξ9 {m : ℕ} {x y : ℤ} (hM : M m ∣ x - y) (hN : ¬ N m ∣ x - y) :
    q m x ≠ q m y := by
  intro heq
  have hq0 : q m (x - y) = 0 := by rw [← β0 hM, heq, sub_self]
  have hqn : β3 m (x - y) = 0 := by rw [← γ7, hq0]; rfl
  have hfr : ρ m (x - y) = 0 := (α9 m _).mpr hM
  have hmod := γ3 m (x - y)
  rw [hqn, hfr] at hmod
  simp only [Nat.cast_zero, zero_mul, add_zero] at hmod
  exact hN (Int.dvd_of_emod_eq_zero hmod)

def β4 (p4 : Fin 4 ≃ Fin 4) : Fin 5 ≃ Fin 5 where
  toFun i := if hi : i.val < 4 then (p4 ⟨i.val, hi⟩).castSucc else 4
  invFun i := if hi : i.val < 4 then (p4.symm ⟨i.val, hi⟩).castSucc else 4
  left_inv i := by
    by_cases hi : i.val < 4
    · simp [hi]
    · have hi4 : i = 4 := Fin.ext (by omega)
      subst hi4; simp
  right_inv i := by
    by_cases hi : i.val < 4
    · simp [hi]
    · have hi4 : i = 4 := Fin.ext (by omega)
      subst hi4; simp

lemma Ω (p4 : Fin 4 ≃ Fin 4) (a : Fin 4) :
    β4 p4 a.castSucc = (p4 a).castSucc := by
  simp [β4, a.isLt]

lemma ο3 (p4 : Fin 4 ≃ Fin 4) : β4 p4 4 = 4 := by
  simp [β4]

def α0 (p3 : Fin 3 ≃ Fin 3) : Fin 5 ≃ Fin 5 where
  toFun i := if hi : i.val < 3 then ⟨(p3 ⟨i.val, hi⟩).val, by omega⟩ else i
  invFun i := if hi : i.val < 3 then ⟨(p3.symm ⟨i.val, hi⟩).val, by omega⟩ else i
  left_inv i := by
    by_cases hi : i.val < 3
    · simp [hi]
    · simp [hi]
  right_inv i := by
    by_cases hi : i.val < 3
    · simp [hi]
    · simp [hi]

lemma β8 (p3 : Fin 3 ≃ Fin 3) (a : Fin 3) :
    α0 p3 (a.castLE (by decide)) = (p3 a).castLE (by decide) := by
  apply Fin.ext; simp [α0, a.isLt]

lemma θ5 (p3 : Fin 3 ≃ Fin 3) : α0 p3 3 = 3 := by simp [α0]
lemma θ6 (p3 : Fin 3 ≃ Fin 3) : α0 p3 4 = 4 := by simp [α0]

lemma θ2 {m : ℕ} {x y : ℤ}
    (h : q m y = 0 ∨ (M m ∣ y ∧ q m y = 1)) :
    q m (x + y) = q m x ∨ q m (x + y) = q m x + 1 := by
  rcases h with h0 | ⟨hM, h1⟩
  · rw [ν6, h0]; split_ifs
    · left; ring
    · right; ring
  · rw [(ξ7 m hM).1, h1]; right; rfl

lemma ε2 {m : ℕ} (e : ℤ) :
    ∃ u : ℤ, ¬ (7 : ℤ) ∣ u ∧ (q m (u * e) = 0 ∨ (M m ∣ u * e ∧ q m (u * e) = 1)) := by
  by_cases hlt : ψ m e < m
  · obtain ⟨k, hk⟩ := Θ hlt rfl 0
    exact ⟨ε m (ψ m e) k, θ hlt k, Or.inl hk⟩
  · by_cases heq : ψ m e = m
    · obtain ⟨u, hu, hqu⟩ := α5 heq (by decide : (1 : ZMod 7) ≠ 0)
      have hM : M m ∣ u * e := dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      exact ⟨u, hu, Or.inr ⟨hM, hqu⟩⟩
    · refine ⟨1, by decide, Or.inl ?_⟩
      simp only [one_mul]
      have hN : N m ∣ e := by
        by_contra hnd; have := (β6 m e).mpr hnd; omega
      unfold q β3; rw [Int.emod_eq_zero_of_dvd hN]; simp

/-- Helper: `InClosedArc m t x L` preserved by `lamLevel m 0 k` when `7 ∣ x - t`. -/
lemma ε7 {m : ℕ} (hm : 1 ≤ m) {t x : ℤ} {L : ℕ} (k : ℤ)
    (h7 : (7 : ℤ) ∣ x - t) (h : β m t x L) :
    β m (ε m 0 k * t) (ε m 0 k * x) L := by
  unfold β at h ⊢
  rw [← mul_sub, ξ (by omega : 0 < m) k (by simpa using h7)]
  exact h

/-- Helper: shift `t` (with `¬ 7 ∣ t`) to have `q(u0 * t) = target` via `lamLevel m 0 k`. -/
lemma ν5 {m : ℕ} (hm : 1 ≤ m) {t : ℤ} (ht : ¬ (7 : ℤ) ∣ t) (target : ZMod 7) :
    ∃ k : ℤ, q m (ε m 0 k * t) = target := by
  have hv0 : ψ m t = 0 := by
    by_contra hne
    have h7 : (7 : ℤ) ∣ t := by
      simpa using γ (m := m) (x := t) (by omega : 1 ≤ ψ m t)
    exact ht h7
  exact Θ (by omega : 0 < m) hv0 target

/-- Section 6.1: `|A_1| = 5` (all 5 elements congruent to `1` mod 7). -/
lemma Γ2 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod : ∀ i : Fin 5, (d i : ZMod 7) = 1)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    γ1 m d := by
  by_cases hlt : ∃ i j : Fin 5, i ≠ j ∧ ψ m (d i - d j) < m
  · obtain ⟨i0, j0, hij0, hvlt⟩ := hlt
    -- Pick a permutation `p0 : Fin 5 ≃ Fin 5` sending `0 ↦ i0, 1 ↦ j0`
    have hex_p0 : ∃ p0 : Fin 5 ≃ Fin 5, p0 0 = i0 ∧ p0 1 = j0 := by
      let s1 := Equiv.swap (0 : Fin 5) i0
      let j1 := s1.symm j0
      have hj1_ne : j1 ≠ 0 := by
        intro h0; apply hij0
        have : s1 j1 = s1 0 := congrArg s1 h0
        simpa [s1, j1] using this.symm
      let s2 := Equiv.swap (1 : Fin 5) j1
      refine ⟨s2.trans s1, ?_, ?_⟩
      · simp [s2, s1, Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 5) ≠ 1) hj1_ne.symm]
      · simp [s2, j1]
    obtain ⟨p0, hp00, hp01⟩ := hex_p0
    apply α6 p0
    set d1 : Fin 5 → ℤ := d ∘ p0
    have hmod1 : ∀ i, (d1 i : ZMod 7) = 1 := fun i => hmod (p0 i)
    have hdist1 : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d1 i - d1 j :=
      fun i j hij => hdist (p0 i) (p0 j) (fun h => hij (p0.injective h))
    have hvlt1 : ψ m (d1 0 - d1 1) < m := by simpa [d1, hp00, hp01] using hvlt
    -- Apply `lem_arc1_of_four` to `d1 0..3`
    let c4 : Fin 4 → ℤ := fun a => d1 a.castSucc
    have hc4_dist : ∀ a b : Fin 4, a ≠ b → ¬ N m ∣ c4 a - c4 b :=
      fun a b hab => hdist1 a.castSucc b.castSucc (fun h => hab (Fin.castSucc_injective 4 h))
    obtain ⟨p4, u, hu, t, htm, ht0, ht1, ht2⟩ := ξ3 hc4_dist
      ⟨0, 1, by decide, hvlt1⟩
    -- Lift `p4 : Fin 4 ≃ Fin 4` to `p5 : Fin 5 ≃ Fin 5` fixing `4`
    let p5 : Fin 5 ≃ Fin 5 := β4 p4
    apply α6 p5
    apply τ hu
    set d2 : Fin 5 → ℤ := fun i => u * (d1 ∘ p5) i
    have ht0' : β m t (d2 0) 1 := by
      change β m t (u * d1 (β4 p4 (0 : Fin 4).castSucc)) 1
      rw [Ω]; exact ht0
    have ht1' : β m t (d2 1) 1 := by
      change β m t (u * d1 (β4 p4 (1 : Fin 4).castSucc)) 1
      rw [Ω]; exact ht1
    have ht2' : β m t (d2 2) 1 := by
      change β m t (u * d1 (β4 p4 (2 : Fin 4).castSucc)) 1
      rw [Ω]; exact ht2
    have htm' : t = d2 0 ∨ t = d2 1 ∨ t = d2 2 := by
      have e0 : d2 0 = u * c4 (p4 0) := by
        change u * d1 (β4 p4 (0 : Fin 4).castSucc) = _; rw [Ω]
      have e1 : d2 1 = u * c4 (p4 1) := by
        change u * d1 (β4 p4 (1 : Fin 4).castSucc) = _; rw [Ω]
      have e2 : d2 2 = u * c4 (p4 2) := by
        change u * d1 (β4 p4 (2 : Fin 4).castSucc) = _; rw [Ω]
      rw [e0, e1, e2]; exact htm
    have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) := by
      intro i; dsimp only [d2, Function.comp]; push_cast; rw [hmod1, mul_one]
    have htmod : (t : ZMod 7) = (u : ZMod 7) := by
      rcases htm' with rfl | rfl | rfl <;> exact hmod2 _
    have ht7 : ¬ (7 : ℤ) ∣ t := fun hd =>
      κ hu (by rw [← htmod]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd)
    -- Shift `t` to `q(u0 * t) = 6` via `lamLevel m 0 k0`!
    obtain ⟨k0, hk0⟩ := ν5 (by omega : 1 ≤ m) ht7 6
    set u0 := ε m 0 k0
    have hu0 : ¬ (7 : ℤ) ∣ u0 := θ (by omega) k0
    apply τ hu0
    set d3 : Fin 5 → ℤ := fun i => u0 * d2 i
    set t3 := u0 * t
    have h7sub : ∀ i : Fin 5, (7 : ℤ) ∣ d2 i - t := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp (by push_cast; rw [hmod2 i, htmod, sub_self])
    have ha0 : β m t3 (d3 0) 1 := ε7 (by omega) k0 (h7sub 0) ht0'
    have ha1 : β m t3 (d3 1) 1 := ε7 (by omega) k0 (h7sub 1) ht1'
    have ha2 : β m t3 (d3 2) 1 := ε7 (by omega) k0 (h7sub 2) ht2'
    have hqt3 : q m t3 = 6 := hk0
    have hq_012 : ∀ a : Fin 3, q m (d3 (a.castLE (by decide))) = 6 ∨ q m (d3 (a.castLE (by decide))) = 0 := by
      intro a
      have harc : (q m (d3 (a.castLE (by decide))) - 6).val < 2 := by
        rw [← hqt3]
        fin_cases a
        · exact η (by decide) ha0
        · exact η (by decide) ha1
        · exact η (by decide) ha2
      have hfin : ∀ x : ZMod 7, (x - 6).val < 2 → x = 6 ∨ x = 0 := by decide
      exact hfin _ harc
    have hmod3 : ∀ i : Fin 5, (d3 i : ZMod 7) = (u0 * u : ZMod 7) * 1 := by
      intro i; dsimp only [d3]; push_cast; rw [hmod2 i]; ring
    have hu0u : (u0 * u : ZMod 7) ≠ 0 := by
      have := ν hu0 hu
      exact_mod_cast κ this
    by_cases h24 : (q m (d3 3) = 2 ∧ q m (d3 4) = 4) ∨ (q m (d3 3) = 4 ∧ q m (d3 4) = 2)
    · -- Multiply all 5 by `3`!
      apply τ (u := 3) (by decide)
      have hb0 : β m (3 * t3) (3 * d3 0) 3 := β5 (k := 3) (L := 1) (by decide) ha0
      have hb1 : β m (3 * t3) (3 * d3 1) 3 := β5 (k := 3) (L := 1) (by decide) ha1
      have hb2 : β m (3 * t3) (3 * d3 2) 3 := β5 (k := 3) (L := 1) (by decide) ha2
      have hq3t : q m (3 * t3) = 4 ∨ q m (3 * t3) = 5 ∨ q m (3 * t3) = 6 := by
        rcases ν4 m t3 with h | h | h <;> rw [hqt3] at h
        · left; rw [h]; decide
        · right; left; rw [h]; decide
        · right; right; rw [h]; decide
      have hq3_24 : ∀ x : ℤ, (q m x = 2 ∨ q m x = 4) →
          q m (3 * x) = 5 ∨ q m (3 * x) = 6 ∨ q m (3 * x) = 0 ∨ q m (3 * x) = 1 := by
        intro x hx
        rcases hx with h2 | h4 <;> rcases ν4 m x with h | h | h
        · rw [h2] at h; right; left; rw [h]; decide
        · rw [h2] at h; right; right; left; rw [h]; decide
        · rw [h2] at h; right; right; right; rw [h]; decide
        · rw [h4] at h; left; rw [h]; decide
        · rw [h4] at h; right; left; rw [h]; decide
        · rw [h4] at h; right; right; left; rw [h]; decide
      have hq33 := hq3_24 (d3 3) (h24.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      have hq34 := hq3_24 (d3 4) (h24.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
      have hfin5 : ∀ tq : ZMod 7, (tq = 4 ∨ tq = 5 ∨ tq = 6) →
          ∃ s : ZMod 7, (∀ x : ZMod 7, (x - tq).val < 4 → (x - s).val < 5) ∧
            (∀ x : ZMod 7, (x = 5 ∨ x = 6 ∨ x = 0 ∨ x = 1) → (x - s).val < 5) := by decide
      obtain ⟨s, hs1, hs2⟩ := hfin5 (q m (3 * t3)) hq3t
      obtain ⟨k, hk⟩ := κ3 s
      apply υ (by omega : 1 ≤ m) (r := ((3 * (u0 * u) : ℤ) : ZMod 7))
        (κ (ν (by decide) (ν hu0 hu)))
        (fun _ => 1) (fun i => by push_cast; rw [hmod3 i]; ring)
      refine ⟨k, fun i => ?_⟩
      rw [mul_one]
      fin_cases i
      · exact hk _ (hs1 _ (η (by decide) hb0))
      · exact hk _ (hs1 _ (η (by decide) hb1))
      · exact hk _ (hs1 _ (η (by decide) hb2))
      · exact hk _ (hs2 _ hq33)
      · exact hk _ (hs2 _ hq34)
    · have hfin5 : ∀ a b : ZMod 7, ¬ ((a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2)) →
          ∃ s : ZMod 7, (6 - s).val < 5 ∧ (0 - s).val < 5 ∧ (a - s).val < 5 ∧ (b - s).val < 5 := by
        decide
      obtain ⟨s, hs6, hs0, hsa, hsb⟩ := hfin5 (q m (d3 3)) (q m (d3 4)) h24
      obtain ⟨k, hk⟩ := κ3 s
      apply υ (by omega : 1 ≤ m) hu0u (fun _ => 1) hmod3
      refine ⟨k, fun i => ?_⟩
      rw [mul_one]
      fin_cases i
      · have h0 : q m (d3 0) = 6 ∨ q m (d3 0) = 0 := hq_012 0
        rcases h0 with h | h
        · change q m (d3 0) + k ≠ 0 ∧ q m (d3 0) + k ≠ 6; rw [h]; exact hk _ hs6
        · change q m (d3 0) + k ≠ 0 ∧ q m (d3 0) + k ≠ 6; rw [h]; exact hk _ hs0
      · have h1 : q m (d3 1) = 6 ∨ q m (d3 1) = 0 := hq_012 1
        rcases h1 with h | h
        · change q m (d3 1) + k ≠ 0 ∧ q m (d3 1) + k ≠ 6; rw [h]; exact hk _ hs6
        · change q m (d3 1) + k ≠ 0 ∧ q m (d3 1) + k ≠ 6; rw [h]; exact hk _ hs0
      · have h2 : q m (d3 2) = 6 ∨ q m (d3 2) = 0 := hq_012 2
        rcases h2 with h | h
        · change q m (d3 2) + k ≠ 0 ∧ q m (d3 2) + k ≠ 6; rw [h]; exact hk _ hs6
        · change q m (d3 2) + k ≠ 0 ∧ q m (d3 2) + k ≠ 6; rw [h]; exact hk _ hs0
      · exact hk _ hsa
      · exact hk _ hsb
  · -- Subcase B: all pairwise valuations equal `m`, so `M m ∣ d i - d 0` for all `i`!
    have hM_all : ∀ i : Fin 5, M m ∣ d i - d 0 := by
      intro i
      by_cases hi : i = 0
      · subst hi; simp
      · have hge : m ≤ ψ m (d i - d 0) := by
          by_contra hlt'; exact hlt ⟨i, 0, hi, by omega⟩
        exact γ (m := m) hge
    have hq_inj : ∀ i j : Fin 5, i ≠ j → q m (d i) ≠ q m (d j) := by
      intro i j hij
      have hMij : M m ∣ d i - d j := by
        have : d i - d j = (d i - d 0) - (d j - d 0) := by ring
        rw [this]; exact dvd_sub (hM_all i) (hM_all j)
      exact ξ9 hMij (hdist i j hij)
    have hfin : ∀ x0 x1 x2 x3 x4 : ZMod 7,
        x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x0 ≠ x4 → x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 →
        x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
        ∃ u : ZMod 7, u ≠ 0 ∧ ∃ s : ZMod 7,
          (u * (x0 - x0) - s).val < 5 ∧ (u * (x1 - x0) - s).val < 5 ∧
          (u * (x2 - x0) - s).val < 5 ∧ (u * (x3 - x0) - s).val < 5 ∧
          (u * (x4 - x0) - s).val < 5 := by
      -- Only check `x0 = 0` by subtracting `x0`! Wait: `x0 - x0 = 0`, set `y1..y4` nonzero distinct!
      intro x0 x1 x2 x3 x4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      have h4 : ∀ y1 y2 y3 y4 : ZMod 7,
          y1 ≠ 0 → y2 ≠ 0 → y3 ≠ 0 → y4 ≠ 0 →
          y1 ≠ y2 → y1 ≠ y3 → y1 ≠ y4 → y2 ≠ y3 → y2 ≠ y4 → y3 ≠ y4 →
          ∃ u : ZMod 7, u ≠ 0 ∧ ∃ s : ZMod 7,
            (0 - s).val < 5 ∧ (u * y1 - s).val < 5 ∧ (u * y2 - s).val < 5 ∧
            (u * y3 - s).val < 5 ∧ (u * y4 - s).val < 5 := by decide
      obtain ⟨u, hu, s, h0, h1, h2, h3, h4'⟩ := h4 (x1 - x0) (x2 - x0) (x3 - x0) (x4 - x0)
        (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h02.symm)
        (sub_ne_zero.mpr h03.symm) (sub_ne_zero.mpr h04.symm)
        (fun h => h12 (by linear_combination h)) (fun h => h13 (by linear_combination h))
        (fun h => h14 (by linear_combination h)) (fun h => h23 (by linear_combination h))
        (fun h => h24 (by linear_combination h)) (fun h => h34 (by linear_combination h))
      exact ⟨u, hu, s, by simpa using h0, h1, h2, h3, h4'⟩
    obtain ⟨u, hu, s, hs0, hs1, hs2, hs3, hs4⟩ := hfin (q m (d 0)) (q m (d 1)) (q m (d 2))
      (q m (d 3)) (q m (d 4))
      (hq_inj 0 1 (by decide)) (hq_inj 0 2 (by decide)) (hq_inj 0 3 (by decide))
      (hq_inj 0 4 (by decide)) (hq_inj 1 2 (by decide)) (hq_inj 1 3 (by decide))
      (hq_inj 1 4 (by decide)) (hq_inj 2 3 (by decide)) (hq_inj 2 4 (by decide))
      (hq_inj 3 4 (by decide))
    set uZ : ℤ := (u.val : ℤ)
    have huZ : ¬ (7 : ℤ) ∣ uZ := ε8 hu
    have hu_cast : (uZ : ZMod 7) = u := by dsimp only [uZ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    apply τ huZ
    obtain ⟨k, hk⟩ := κ3 (s + q m (uZ * d 0))
    apply υ (by omega : 1 ≤ m) (r := u) hu (fun _ => 1)
      (fun i => by push_cast; rw [hu_cast, hmod i])
    refine ⟨k, fun i => ?_⟩
    rw [mul_one]
    have hqi : q m (uZ * d i) - (s + q m (uZ * d 0)) = u * (q m (d i) - q m (d 0)) - s := by
      have hdiff := ν1 (u := uZ) (hM_all i)
      rw [hu_cast] at hdiff
      linear_combination hdiff
    apply hk
    rw [hqi]
    fin_cases i <;> assumption

/-- Section 6.2: `|A_1| = 4` (`d 0..3` ≡ 1 mod 7, `d 4` ≡ `r4 ∈ {2, 4}` mod 7). -/
lemma ψ5 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ} {r4 : ZMod 7}
    (hr4 : r4 = 2 ∨ r4 = 4)
    (hmod1 : ∀ i : Fin 4, (d i.castSucc : ZMod 7) = 1)
    (hmod4 : (d 4 : ZMod 7) = r4)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    γ1 m d := by
  let c4 : Fin 4 → ℤ := fun a => d a.castSucc
  have hc4_dist : ∀ a b : Fin 4, a ≠ b → ¬ N m ∣ c4 a - c4 b :=
    fun a b hab => hdist a.castSucc b.castSucc (fun h => hab (Fin.castSucc_injective 4 h))
  let c_vec : Fin 5 → ZMod 7 := ![1, 1, 1, 1, r4]
  have hc_cast : ∀ a : Fin 4, c_vec a.castSucc = 1 := fun a => by fin_cases a <;> rfl
  have hc_last : c_vec 4 = r4 := rfl
  by_cases hlt : ∃ a b : Fin 4, a ≠ b ∧ ψ m (c4 a - c4 b) < m
  · obtain ⟨p4, u, hu, t, htm, ht0, ht1, ht2⟩ := ξ3 hc4_dist hlt
    let p5 : Fin 5 ≃ Fin 5 := β4 p4
    apply α6 p5
    apply τ hu
    set d2 : Fin 5 → ℤ := fun i => u * (d ∘ p5) i
    have ht0' : β m t (d2 0) 1 := by
      change β m t (u * d (β4 p4 (0 : Fin 4).castSucc)) 1
      rw [Ω]; exact ht0
    have ht1' : β m t (d2 1) 1 := by
      change β m t (u * d (β4 p4 (1 : Fin 4).castSucc)) 1
      rw [Ω]; exact ht1
    have ht2' : β m t (d2 2) 1 := by
      change β m t (u * d (β4 p4 (2 : Fin 4).castSucc)) 1
      rw [Ω]; exact ht2
    have htm' : t = d2 0 ∨ t = d2 1 ∨ t = d2 2 := by
      have e0 : d2 0 = u * c4 (p4 0) := by
        change u * d (β4 p4 (0 : Fin 4).castSucc) = _; rw [Ω]
      have e1 : d2 1 = u * c4 (p4 1) := by
        change u * d (β4 p4 (1 : Fin 4).castSucc) = _; rw [Ω]
      have e2 : d2 2 = u * c4 (p4 2) := by
        change u * d (β4 p4 (2 : Fin 4).castSucc) = _; rw [Ω]
      rw [e0, e1, e2]; exact htm
    have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
      intro i
      refine Fin.lastCases ?_ (fun a => ?_) i
      · change ((u * d (β4 p4 4) : ℤ) : ZMod 7) = (u : ZMod 7) * c_vec 4
        rw [ο3, hc_last]; push_cast; rw [hmod4]
      · change ((u * d (β4 p4 a.castSucc) : ℤ) : ZMod 7) = (u : ZMod 7) * c_vec a.castSucc
        rw [Ω, hc_cast]; push_cast; rw [hmod1 (p4 a)]
    have htmod : (t : ZMod 7) = (u : ZMod 7) := by
      rcases htm' with rfl | rfl | rfl
      · simpa [c_vec] using hmod2 0
      · simpa [c_vec] using hmod2 1
      · simpa [c_vec] using hmod2 2
    have ht7 : ¬ (7 : ℤ) ∣ t := fun hd =>
      κ hu (by rw [← htmod]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd)
    obtain ⟨k0, hk0⟩ := ν5 (by omega : 1 ≤ m) ht7 6
    set u0 := ε m 0 k0
    have hu0 : ¬ (7 : ℤ) ∣ u0 := θ (by omega) k0
    apply τ hu0
    set d3 : Fin 5 → ℤ := fun i => u0 * d2 i
    set t3 := u0 * t
    have h7sub : ∀ a : Fin 3, (7 : ℤ) ∣ d2 (a.castLE (by decide)) - t := fun a =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp (by
        push_cast; rw [htmod]
        have hm' : (d2 (a.castLE (by decide)) : ZMod 7) = (u : ZMod 7) := by
          fin_cases a
          · simpa [c_vec] using hmod2 0
          · simpa [c_vec] using hmod2 1
          · simpa [c_vec] using hmod2 2
        rw [hm', sub_self])
    have ha0 : β m t3 (d3 0) 1 := ε7 (by omega) k0 (h7sub 0) ht0'
    have ha1 : β m t3 (d3 1) 1 := ε7 (by omega) k0 (h7sub 1) ht1'
    have ha2 : β m t3 (d3 2) 1 := ε7 (by omega) k0 (h7sub 2) ht2'
    have hqt3 : q m t3 = 6 := hk0
    have hq_012 : ∀ a : Fin 3, q m (d3 (a.castLE (by decide))) = 6 ∨ q m (d3 (a.castLE (by decide))) = 0 := by
      intro a
      have harc : (q m (d3 (a.castLE (by decide))) - 6).val < 2 := by
        rw [← hqt3]
        fin_cases a
        · exact η (by decide) ha0
        · exact η (by decide) ha1
        · exact η (by decide) ha2
      have hfin : ∀ x : ZMod 7, (x - 6).val < 2 → x = 6 ∨ x = 0 := by decide
      exact hfin _ harc
    have hmod3 : ∀ i : Fin 5, (d3 i : ZMod 7) = ((u0 * u : ℤ) : ZMod 7) * c_vec i := by
      intro i; dsimp only [d3]; push_cast; rw [hmod2 i]; ring
    have hu0u : ((u0 * u : ℤ) : ZMod 7) ≠ 0 := κ (ν hu0 hu)
    by_cases h3 : q m (d3 3) = 3
    · -- Multiply all 5 by `2`!
      apply τ (u := 2) (by decide)
      have hb0 : β m (2 * t3) (2 * d3 0) 2 := β5 (k := 2) (L := 1) (by decide) ha0
      have hb1 : β m (2 * t3) (2 * d3 1) 2 := β5 (k := 2) (L := 1) (by decide) ha1
      have hb2 : β m (2 * t3) (2 * d3 2) 2 := β5 (k := 2) (L := 1) (by decide) ha2
      have hq2t : q m (2 * t3) = 5 ∨ q m (2 * t3) = 6 := by
        rcases η9 m t3 with h | h <;> rw [hqt3] at h
        · left; rw [h]; decide
        · right; rw [h]; decide
      have hq23 : q m (2 * d3 3) = 6 ∨ q m (2 * d3 3) = 0 := by
        rcases η9 m (d3 3) with h | h <;> rw [h3] at h
        · left; rw [h]; decide
        · right; rw [h]; decide
      have hfin4 : ∀ tq : ZMod 7, (tq = 5 ∨ tq = 6) →
          ∃ s : ZMod 7, (∀ x : ZMod 7, (x - tq).val < 3 → (x - s).val < 4) ∧
            (6 - s).val < 4 ∧ (0 - s).val < 4 := by decide
      obtain ⟨s, hs1, hs6, hs0⟩ := hfin4 (q m (2 * t3)) hq2t
      obtain ⟨k, hk1, hk4⟩ := ν2 s (q m (2 * d3 4)) r4 hr4
      apply υ (by omega : 1 ≤ m) (r := ((2 * (u0 * u) : ℤ) : ZMod 7))
        (κ (ν (by decide) (ν hu0 hu)))
        c_vec (fun i => by
          change ((2 * d3 i : ℤ) : ZMod 7) = _
          rw [Int.cast_mul, hmod3 i]; push_cast; ring)
      refine ⟨k, fun i => ?_⟩
      fin_cases i
      · simpa [c_vec] using hk1 _ (hs1 _ (η (by decide) hb0))
      · simpa [c_vec] using hk1 _ (hs1 _ (η (by decide) hb1))
      · simpa [c_vec] using hk1 _ (hs1 _ (η (by decide) hb2))
      · rcases hq23 with h | h
        · change q m (2 * d3 3) + k * c_vec 3 ≠ 0 ∧ q m (2 * d3 3) + k * c_vec 3 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs6
        · change q m (2 * d3 3) + k * c_vec 3 ≠ 0 ∧ q m (2 * d3 3) + k * c_vec 3 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs0
      · simpa [c_vec] using hk4
    · have hfin4 : ∀ a : ZMod 7, a ≠ 3 →
          ∃ s : ZMod 7, (6 - s).val < 4 ∧ (0 - s).val < 4 ∧ (a - s).val < 4 := by decide
      obtain ⟨s, hs6, hs0, hsa⟩ := hfin4 (q m (d3 3)) h3
      obtain ⟨k, hk1, hk4⟩ := ν2 s (q m (d3 4)) r4 hr4
      apply υ (by omega : 1 ≤ m) hu0u c_vec hmod3
      refine ⟨k, fun i => ?_⟩
      fin_cases i
      · have h0 : q m (d3 0) = 6 ∨ q m (d3 0) = 0 := hq_012 0
        rcases h0 with h | h
        · change q m (d3 0) + k * c_vec 0 ≠ 0 ∧ q m (d3 0) + k * c_vec 0 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs6
        · change q m (d3 0) + k * c_vec 0 ≠ 0 ∧ q m (d3 0) + k * c_vec 0 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs0
      · have h1 : q m (d3 1) = 6 ∨ q m (d3 1) = 0 := hq_012 1
        rcases h1 with h | h
        · change q m (d3 1) + k * c_vec 1 ≠ 0 ∧ q m (d3 1) + k * c_vec 1 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs6
        · change q m (d3 1) + k * c_vec 1 ≠ 0 ∧ q m (d3 1) + k * c_vec 1 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs0
      · have h2 : q m (d3 2) = 6 ∨ q m (d3 2) = 0 := hq_012 2
        rcases h2 with h | h
        · change q m (d3 2) + k * c_vec 2 ≠ 0 ∧ q m (d3 2) + k * c_vec 2 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs6
        · change q m (d3 2) + k * c_vec 2 ≠ 0 ∧ q m (d3 2) + k * c_vec 2 ≠ 6
          rw [h]; simpa [c_vec] using hk1 _ hs0
      · simpa [c_vec] using hk1 _ hsa
      · simpa [c_vec] using hk4
  · -- Subcase B: all pairwise valuations in `A_1` equal `m` (`M m ∣ c4 a - c4 0`)!
    have hM_all : ∀ a : Fin 4, M m ∣ c4 a - c4 0 := by
      intro a
      by_cases ha : a = 0
      · subst ha; simp
      · have hge : m ≤ ψ m (c4 a - c4 0) := by
          by_contra hlt'; exact hlt ⟨a, 0, ha, by omega⟩
        exact γ (m := m) hge
    have hq_inj : ∀ a b : Fin 4, a ≠ b → q m (c4 a) ≠ q m (c4 b) := by
      intro a b hab
      have hMab : M m ∣ c4 a - c4 b := by
        have : c4 a - c4 b = (c4 a - c4 0) - (c4 b - c4 0) := by ring
        rw [this]; exact dvd_sub (hM_all a) (hM_all b)
      exact ξ9 hMab (hc4_dist a b hab)
    -- Every 4 distinct residues in `ZMod 7` are affinely `{0,1,2,3}` (arc len 4) OR `{0,1,2,4}`!
    have hfin4 : ∀ y1 y2 y3 : ZMod 7,
        y1 ≠ 0 → y2 ≠ 0 → y3 ≠ 0 → y1 ≠ y2 → y1 ≠ y3 → y2 ≠ y3 →
        (∃ u : ZMod 7, u ≠ 0 ∧ ∃ s : ZMod 7,
          (0 - s).val < 4 ∧ (u * y1 - s).val < 4 ∧ (u * y2 - s).val < 4 ∧ (u * y3 - s).val < 4) ∨
        (∃ u : ZMod 7, u ≠ 0 ∧ ∃ j0 : Fin 4,
          let f : Fin 4 → ZMod 7 := ![0, y1, y2, y3]
          ∀ a : Fin 4, (u * (f a - f j0)) = 0 ∨ (u * (f a - f j0)) = 1 ∨
            (u * (f a - f j0)) = 2 ∨ (u * (f a - f j0)) = 4) := by decide
    have h4res := hfin4 (q m (c4 1) - q m (c4 0)) (q m (c4 2) - q m (c4 0))
      (q m (c4 3) - q m (c4 0))
      (sub_ne_zero.mpr (hq_inj 1 0 (by decide))) (sub_ne_zero.mpr (hq_inj 2 0 (by decide)))
      (sub_ne_zero.mpr (hq_inj 3 0 (by decide)))
      (fun h => hq_inj 1 2 (by decide) (by linear_combination h))
      (fun h => hq_inj 1 3 (by decide) (by linear_combination h))
      (fun h => hq_inj 2 3 (by decide) (by linear_combination h))
    rcases h4res with ⟨u, hu, s, hs0, hs1, hs2, hs3⟩ | ⟨u, hu, j0, h0124⟩
    · set uZ : ℤ := (u.val : ℤ)
      have huZ : ¬ (7 : ℤ) ∣ uZ := ε8 hu
      have hu_cast : (uZ : ZMod 7) = u := by dsimp only [uZ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      apply τ huZ
      obtain ⟨k, hk1, hk4⟩ := ν2 (s + q m (uZ * c4 0)) (q m (uZ * d 4)) r4 hr4
      apply υ (by omega : 1 ≤ m) hu c_vec (fun i => by
        refine Fin.lastCases ?_ (fun a => ?_) i
        · change ((uZ * d 4 : ℤ) : ZMod 7) = u * c_vec 4; rw [hc_last]; push_cast; rw [hu_cast, hmod4]
        · change ((uZ * d a.castSucc : ℤ) : ZMod 7) = u * c_vec a.castSucc; rw [hc_cast]; push_cast; rw [hu_cast, hmod1 a])
      refine ⟨k, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun a => ?_) i
      · change q m (uZ * d 4) + k * c_vec 4 ≠ 0 ∧ _; rw [hc_last]; exact hk4
      · rw [hc_cast, mul_one]
        apply hk1
        have hqi : q m (uZ * c4 a) - (s + q m (uZ * c4 0)) = u * (q m (c4 a) - q m (c4 0)) - s := by
          have hdiff := ν1 (u := uZ) (hM_all a)
          rw [hu_cast] at hdiff; linear_combination hdiff
        change (q m (uZ * c4 a) - (s + q m (uZ * c4 0))).val < 4
        rw [hqi]
        fin_cases a
        · simpa using hs0
        · exact hs1
        · exact hs2
        · exact hs3
    · -- `{0, 1, 2, 4}` orbit! Scale by `uZ` and swap `j0` to `0`!
      set uZ : ℤ := (u.val : ℤ)
      have huZ : ¬ (7 : ℤ) ∣ uZ := ε8 hu
      have hu_cast : (uZ : ZMod 7) = u := by dsimp only [uZ]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      let p4 : Fin 4 ≃ Fin 4 := Equiv.swap 0 j0
      let p5 : Fin 5 ≃ Fin 5 := β4 p4
      apply α6 p5
      apply τ huZ
      set d2 : Fin 5 → ℤ := fun i => uZ * (d ∘ p5) i
      have hM2 : ∀ a : Fin 4, M m ∣ d2 a.castSucc - d2 0 := by
        intro a
        change M m ∣ uZ * d (β4 p4 a.castSucc) - uZ * d (β4 p4 (0 : Fin 4).castSucc)
        rw [Ω, Ω, ← mul_sub]
        have : c4 (p4 a) - c4 (p4 0) = (c4 (p4 a) - c4 0) - (c4 (p4 0) - c4 0) := by ring
        change M m ∣ uZ * (c4 (p4 a) - c4 (p4 0))
        rw [this]; exact dvd_mul_of_dvd_right (dvd_sub (hM_all _) (hM_all _)) _
      have hq2_0124 : ∀ a : Fin 4,
          q m (d2 a.castSucc - d2 0) = 0 ∨ q m (d2 a.castSucc - d2 0) = 1 ∨
          q m (d2 a.castSucc - d2 0) = 2 ∨ q m (d2 a.castSucc - d2 0) = 4 := by
        intro a
        have hMsub : M m ∣ c4 (p4 a) - c4 j0 := by
          have : c4 (p4 a) - c4 j0 = (c4 (p4 a) - c4 0) - (c4 j0 - c4 0) := by ring
          rw [this]; exact dvd_sub (hM_all _) (hM_all _)
        have hqeq : q m (d2 a.castSucc - d2 0) = u * (q m (c4 (p4 a)) - q m (c4 j0)) := by
          have hp0 : p4 0 = j0 := by simp [p4]
          change q m (uZ * d (β4 p4 a.castSucc) - uZ * d (β4 p4 (0 : Fin 4).castSucc)) = _
          rw [Ω, Ω, hp0, ← mul_sub]
          change q m (uZ * (c4 (p4 a) - c4 j0)) = _
          rw [η2 m uZ hMsub, hu_cast, β0 hMsub]
        rw [hqeq]
        have hfa := h0124 (p4 a)
        have hf_eq : ∀ b : Fin 4,
            (![0, q m (c4 1) - q m (c4 0), q m (c4 2) - q m (c4 0), q m (c4 3) - q m (c4 0)] : Fin 4 → ZMod 7) b =
            q m (c4 b) - q m (c4 0) := by intro b; fin_cases b <;> simp
        rw [hf_eq (p4 a), hf_eq j0] at hfa
        have hsub : (q m (c4 (p4 a)) - q m (c4 0)) - (q m (c4 j0) - q m (c4 0)) =
            q m (c4 (p4 a)) - q m (c4 j0) := by ring
        rwa [hsub] at hfa
      have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = u * c_vec i := by
        intro i
        refine Fin.lastCases ?_ (fun a => ?_) i
        · change ((uZ * d (β4 p4 4) : ℤ) : ZMod 7) = u * c_vec 4
          rw [ο3, hc_last]; push_cast; rw [hu_cast, hmod4]
        · change ((uZ * d (β4 p4 a.castSucc) : ℤ) : ZMod 7) = u * c_vec a.castSucc
          rw [Ω, hc_cast]; push_cast; rw [hu_cast, hmod1 (p4 a)]
      have hnd0 : ¬ (7 : ℤ) ∣ d2 0 := fun hd =>
        hu (by have := hmod2 0; simp [c_vec] at this; rw [← this]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd)
      have hnd4 : ¬ (7 : ℤ) ∣ d2 4 := fun hd => by
        have h0 : (d2 4 : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
        rw [hmod2 4, hc_last] at h0
        have hmul0 : ∀ a b : ZMod 7, a * b = 0 → a = 0 ∨ b = 0 := by decide
        rcases hmul0 u r4 h0 with h | h
        · exact hu h
        · rcases hr4 with h2 | h4
          · rw [h2] at h; exact absurd h (by decide)
          · rw [h4] at h; exact absurd h (by decide)
      -- Split on `r4 = 4` vs `r4 = 2`!
      rcases hr4 with rfl | rfl
      · -- `r4 = 2`: `2 * d2 0 - d2 4 ≡ 0 (mod 7)`
        have hv1 : 1 ≤ ψ m (2 * d2 0 - d2 4) := β1 (by omega) (by
          push_cast; rw [hmod2 0, hmod2 4]; simp [c_vec]; ring)
        by_cases hbad : M m ∣ 2 * d2 0 - d2 4 ∧ q m (2 * d2 0 - d2 4) = 3
        · -- Multiply all 5 by `2`! `2 * {0, 1, 2, 4} = {0, 1, 2, 4}` and `q = 2 * 3 = 6`!
          apply τ (u := 2) (by decide)
          have hMbad2 : M m ∣ 2 * (2 * d2 0) - 2 * d2 4 := by
            rw [show 2 * (2 * d2 0) - 2 * d2 4 = 2 * (2 * d2 0 - d2 4) by ring]
            exact dvd_mul_of_dvd_right hbad.1 2
          have hqbad2 : q m (2 * (2 * d2 0) - 2 * d2 4) = 6 := by
            rw [show 2 * (2 * d2 0) - 2 * d2 4 = 2 * (2 * d2 0 - d2 4) by ring,
              η2 m 2 hbad.1, hbad.2]; decide
          obtain ⟨k1, hk1⟩ := θ4 hm (ν (by decide) hnd0) hMbad2 0 (Or.inl rfl)
          set v := ε m 1 k1
          have hv : ¬ (7 : ℤ) ∣ v := θ (by omega) k1
          apply τ hv
          have hq_204 : 2 * q m (v * (2 * d2 0)) - q m (v * (2 * d2 4)) = 6 := by
            rw [hk1, hqbad2, sub_zero]
          obtain ⟨k, hk_a1, hk_a2⟩ := ξ5 (q m (v * (2 * d2 0))) (q m (v * (2 * d2 4)))
            ⟨by rw [hq_204]; decide, by rw [hq_204]; decide⟩
          apply υ (by omega : 1 ≤ m)
            (r := (v : ZMod 7) * 2 * u) (by
              have h1 : (v : ZMod 7) ≠ 0 := κ hv
              have h2 : (2 : ZMod 7) ≠ 0 := by decide
              exact α3 (α3 h1 h2) hu)
            c_vec (fun i => by push_cast; rw [hmod2 i]; ring)
          refine ⟨k, fun i => ?_⟩
          refine Fin.lastCases ?_ (fun a => ?_) i
          · change q m (v * (2 * d2 4)) + k * c_vec 4 ≠ 0 ∧ _; rw [hc_last]; exact hk_a2
          · rw [hc_cast, mul_one]
            apply hk_a1
            have hMva : M m ∣ v * (2 * d2 a.castSucc) - v * (2 * d2 0) := by
              rw [show v * (2 * d2 a.castSucc) - v * (2 * d2 0) = v * (2 * (d2 a.castSucc - d2 0)) by ring]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hM2 a) 2) v
            have hfix : (v * (2 * (d2 a.castSucc - d2 0))) % N m = (2 * (d2 a.castSucc - d2 0)) % N m :=
              ξ (by omega) k1
                (dvd_trans (pow_dvd_pow (7 : ℤ) hm) (dvd_mul_of_dvd_right (hM2 a) 2))
            have hqd : q m (v * (2 * d2 a.castSucc)) - q m (v * (2 * d2 0)) =
                2 * q m (d2 a.castSucc - d2 0) := by
              rw [β0 hMva,
                show v * (2 * d2 a.castSucc) - v * (2 * d2 0) = v * (2 * (d2 a.castSucc - d2 0)) by ring,
                ← Γ, hfix, Γ, η2 m 2 (hM2 a)]; norm_num
            rw [hqd]
            rcases hq2_0124 a with h | h | h | h <;> (rw [h]; decide)
        · -- `lem_m2_avoid` avoids `{2, 3}`!
          have hX : γ5 ({2, 3} : Finset (ZMod 7)) 4 := ⟨2, by decide⟩
          have hnot : M m ∣ 2 * d2 0 - d2 4 →
              q m (2 * d2 0 - d2 4) ∉ ({2, 3} : Finset (ZMod 7)) ∨
              q m (2 * d2 0 - d2 4) - 1 ∉ ({2, 3} : Finset (ZMod 7)) := by
            intro hM; have hne : q m (2 * d2 0 - d2 4) ≠ 3 := fun h3 => hbad ⟨hM, h3⟩
            have hfin : ∀ z : ZMod 7, z ≠ 3 →
                z ∉ ({2, 3} : Finset (ZMod 7)) ∨ z - 1 ∉ ({2, 3} : Finset (ZMod 7)) := by decide
            exact hfin _ hne
          obtain ⟨v, hv, hvfix, hv_ok⟩ := η4 hm hnd0 hv1 {2, 3} hX hnot
          apply τ hv
          have hne2 : 2 * q m (v * d2 0) - q m (v * d2 4) ≠ 2 := fun h => hv_ok (by simp [h])
          have hne3 : 2 * q m (v * d2 0) - q m (v * d2 4) ≠ 3 := fun h => hv_ok (by simp [h])
          obtain ⟨k, hk_a1, hk_a2⟩ := ξ5 (q m (v * d2 0)) (q m (v * d2 4)) ⟨hne2, hne3⟩
          apply υ (by omega : 1 ≤ m)
            (α3 (κ hv) hu) c_vec
            (fun i => by push_cast; rw [hmod2 i]; ring)
          refine ⟨k, fun i => ?_⟩
          refine Fin.lastCases ?_ (fun a => ?_) i
          · change q m (v * d2 4) + k * c_vec 4 ≠ 0 ∧ _; rw [hc_last]; exact hk_a2
          · rw [hc_cast, mul_one]
            apply hk_a1
            have hMva : M m ∣ v * d2 a.castSucc - v * d2 0 := by
              rw [← mul_sub]; exact dvd_mul_of_dvd_right (hM2 a) v
            have hqd : q m (v * d2 a.castSucc) - q m (v * d2 0) = q m (d2 a.castSucc - d2 0) := by
              rw [β0 hMva, ← mul_sub, ← Γ, hvfix _ (hM2 a), Γ]
            rw [hqd]
            rcases hq2_0124 a with h | h | h | h <;> (rw [h]; decide)
      · -- `r4 = 4`: `2 * d2 4 - d2 0 ≡ 0 (mod 7)`, `lem_m2_avoid` avoids `{4, 6}` with 0 exceptions!
        have hv1 : 1 ≤ ψ m (2 * d2 4 - d2 0) := β1 (by omega) (by
          push_cast; rw [hmod2 4, hmod2 0]; simp [c_vec]; ring_nf
          have h7 : (7 : ZMod 7) = 0 := by decide
          rw [h7, mul_zero])
        have hX : γ5 ({4, 6} : Finset (ZMod 7)) 4 := ⟨4, by decide⟩
        have hnot : M m ∣ 2 * d2 4 - d2 0 →
            q m (2 * d2 4 - d2 0) ∉ ({4, 6} : Finset (ZMod 7)) ∨
            q m (2 * d2 4 - d2 0) - 1 ∉ ({4, 6} : Finset (ZMod 7)) := by
          intro _
          have hfin : ∀ z : ZMod 7,
              z ∉ ({4, 6} : Finset (ZMod 7)) ∨ z - 1 ∉ ({4, 6} : Finset (ZMod 7)) := by decide
          exact hfin _
        obtain ⟨v, hv, hvfix, hv_ok⟩ := η4 hm hnd4 hv1 {4, 6} hX hnot
        apply τ hv
        have hne4 : 2 * q m (v * d2 4) - q m (v * d2 0) ≠ 4 := fun h => hv_ok (by simp [h])
        have hne6 : 2 * q m (v * d2 4) - q m (v * d2 0) ≠ 6 := fun h => hv_ok (by simp [h])
        obtain ⟨k, hk_a1, hk_a4⟩ := τ5 (q m (v * d2 0)) (q m (v * d2 4)) ⟨hne4, hne6⟩
        apply υ (by omega : 1 ≤ m)
          (α3 (κ hv) hu) c_vec
          (fun i => by push_cast; rw [hmod2 i]; ring)
        refine ⟨k, fun i => ?_⟩
        refine Fin.lastCases ?_ (fun a => ?_) i
        · change q m (v * d2 4) + k * c_vec 4 ≠ 0 ∧ _; rw [hc_last]; exact hk_a4
        · rw [hc_cast, mul_one]
          apply hk_a1
          have hMva : M m ∣ v * d2 a.castSucc - v * d2 0 := by
            rw [← mul_sub]; exact dvd_mul_of_dvd_right (hM2 a) v
          have hqd : q m (v * d2 a.castSucc) - q m (v * d2 0) = q m (d2 a.castSucc - d2 0) := by
            rw [β0 hMva, ← mul_sub, ← Γ, hvfix _ (hM2 a), Γ]
          rw [hqd]
          rcases hq2_0124 a with h | h | h | h <;> (rw [h]; decide)

private lemma ρ3 (u0' d1' d2' : ZMod 7)
    (hd : (d1' = 0 ∨ d1' = 1) ∧ (d2' = 0 ∨ d2' = 1)) :
    (∃ a : ZMod 7,
      let b := 3 * a + u0'; let c := 2 * a + u0' - d1'
      (a = 0 ∨ a = 6) ∧ (b = 0 ∨ b = 6) ∧ (c = 0 ∨ c = 6)) ∨
    (∃ a : ZMod 7,
      let b := 3 * a + u0'; let c := 2 * a + u0' - d1'; let e := b + d2'
      (a = 0 ∨ a = 1 ∨ a = 5 ∨ a = 6) ∧ (b = 0 ∨ b = 1 ∨ b = 5 ∨ b = 6) ∧
      (c = 0 ∨ c = 1 ∨ c = 5 ∨ c = 6) ∧ (e = 0 ∨ e = 6)) ∨
    (∃ a : ZMod 7,
      let b := 3 * a + u0'; let c := 2 * a + u0' - d1'; let e := b + d2'
      (a = 0 ∨ a = 3 ∨ a = 6) ∧ (b = 0 ∨ b = 3 ∨ b = 6) ∧
      (c = 0 ∨ c = 3 ∨ c = 6) ∧ e = 3) := by
  rcases hd with ⟨rfl | rfl, rfl | rfl⟩ <;> fin_cases u0' <;> decide

/-- Section 6.3: `|A_1| = 3, |A_2| = 1, |A_4| = 1` (`d 0..2` ≡ 1, `d 3` ≡ 2, `d 4` ≡ 4 mod 7). -/
lemma Γ3 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod1 : ∀ i : Fin 3, (d (i.castLE (by decide)) : ZMod 7) = 1)
    (hmod3 : (d 3 : ZMod 7) = 2)
    (hmod4 : (d 4 : ZMod 7) = 4)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    γ1 m d := by
  let c_vec : Fin 5 → ZMod 7 := ![1, 1, 1, 2, 4]
  set e45 := 2 * d 3 - d 4
  have he45_pos : 1 ≤ ψ m e45 := β1 (by omega) (by
    dsimp only [e45]; push_cast; rw [hmod3, hmod4]; decide)
  let s : ZMod 7 := if ψ m e45 ≤ m then r7 m e45 else 1
  have hs : s ≠ 0 := by
    dsimp only [s]; split_ifs with h
    · exact δ6 h
    · decide
  let b3 : Fin 3 → ℤ := fun a => d (a.castLE (by decide))
  have hb3_dist : ∀ a b : Fin 3, a ≠ b → ¬ N m ∣ b3 a - b3 b := by
    intro a b hab
    exact hdist _ _ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
  obtain ⟨p3, hcase⟩ := ψ4 hb3_dist s hs
  let p5 : Fin 5 ≃ Fin 5 := α0 p3
  apply α6 p5
  set d1 : Fin 5 → ℤ := d ∘ p5
  have hmod1' : ∀ i : Fin 5, (d1 i : ZMod 7) = c_vec i := by
    intro i; fin_cases i
    · change (d (α0 p3 ((0 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [β8]; exact hmod1 (p3 0)
    · change (d (α0 p3 ((1 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [β8]; exact hmod1 (p3 1)
    · change (d (α0 p3 ((2 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [β8]; exact hmod1 (p3 2)
    · change (d (α0 p3 3) : ZMod 7) = 2; rw [θ5]; exact hmod3
    · change (d (α0 p3 4) : ZMod 7) = 4; rw [θ6]; exact hmod4
  have hdist1 : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d1 i - d1 j :=
    fun i j hij => hdist (p5 i) (p5 j) (fun h => hij (p5.injective h))
  have hd10 : d1 0 = b3 (p3 0) := by
    change d (α0 p3 ((0 : Fin 3).castLE (by decide))) = _; rw [β8]
  have hd11 : d1 1 = b3 (p3 1) := by
    change d (α0 p3 ((1 : Fin 3).castLE (by decide))) = _; rw [β8]
  have hd12 : d1 2 = b3 (p3 2) := by
    change d (α0 p3 ((2 : Fin 3).castLE (by decide))) = _; rw [β8]
  have hd13 : d1 3 = d 3 := by change d (α0 p3 3) = _; rw [θ5]
  have hd14 : d1 4 = d 4 := by change d (α0 p3 4) = _; rw [θ6]
  have he45_eq : 2 * d1 3 - d1 4 = e45 := by rw [hd13, hd14]
  have hv13_le : ψ m (d1 0 - d1 2) ≤ m := (β6 m _).mpr (hdist1 0 2 (by decide))
  have hv23_le : ψ m (d1 1 - d1 2) ≤ m := (β6 m _).mpr (hdist1 1 2 (by decide))
  have hnd2 : ¬ (7 : ℤ) ∣ d1 2 := fun hd => by
    have := hmod1' 2; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd] at this; exact absurd this (by decide)
  have hnd3 : ¬ (7 : ℤ) ∣ d1 3 := fun hd => by
    have := hmod1' 3; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd] at this; exact absurd this (by decide)
  -- Helper: given `InClosedArc m t (u * d1 a) 1` for `a = 0, 1, 2`, close via `zmod7_rot_2_1_1`!
  have hclose_arc1 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t : ℤ,
      β m t (u * d1 0) 1 → β m t (u * d1 1) 1 → β m t (u * d1 2) 1 →
      γ1 m d1 := by
    intro u hu t h0 h1 h2
    apply τ hu
    obtain ⟨k, hk1, hk3, hk4⟩ := τ4 (q m t) (q m (u * d1 3)) (q m (u * d1 4))
    apply υ (by omega : 1 ≤ m) (κ hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (η (by decide) h0)
    · simpa [c_vec] using hk1 _ (η (by decide) h1)
    · simpa [c_vec] using hk1 _ (η (by decide) h2)
    · simpa [c_vec] using hk3
    · simpa [c_vec] using hk4
  -- Helper: given `InClosedArc m t (u * d1 a) 2` for `a = 0, 1, 2` AND `2*q(u*d1 3) - q(u*d1 4) ∉ {2, 4}`, close via `zmod7_rot_3_1_1`!
  have hclose_arc2 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t : ℤ,
      β m t (u * d1 0) 2 → β m t (u * d1 1) 2 → β m t (u * d1 2) 2 →
      2 * q m (u * d1 3) - q m (u * d1 4) ≠ 2 → 2 * q m (u * d1 3) - q m (u * d1 4) ≠ 4 →
      γ1 m d1 := by
    intro u hu t h0 h1 h2 hne2 hne4
    apply τ hu
    obtain ⟨k, hk1, hk3, hk4⟩ := τ3 (q m t) (q m (u * d1 3)) (q m (u * d1 4)) ⟨hne2, hne4⟩
    apply υ (by omega : 1 ≤ m) (κ hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (η (by decide) h0)
    · simpa [c_vec] using hk1 _ (η (by decide) h1)
    · simpa [c_vec] using hk1 _ (η (by decide) h2)
    · simpa [c_vec] using hk3
    · simpa [c_vec] using hk4
  -- Helper: `q m (u * e45) ∈ {0, 6}` or `(M m ∣ u * e45 ∧ q m (u * e45) = 1)` implies `2*q3 - q4 ∉ {2, 4}`!
  have hbad24_of_q : ∀ u : ℤ,
      (q m (u * e45) = 0 ∨ q m (u * e45) = 6 ∨ (M m ∣ u * e45 ∧ q m (u * e45) = 1)) →
      2 * q m (u * d1 3) - q m (u * d1 4) ≠ 2 ∧ 2 * q m (u * d1 3) - q m (u * d1 4) ≠ 4 := by
    intro u hq
    have hmul : 2 * (u * d1 3) - u * d1 4 = u * e45 := by rw [← he45_eq]; ring
    rcases hq with h0 | h6 | ⟨hM, h1⟩
    · have hr := κ5 m (u * d1 3) (u * d1 4)
      rw [hmul, h0] at hr
      rcases hr with h | h | h <;> (rw [h]; decide)
    · have hr := κ5 m (u * d1 3) (u * d1 4)
      rw [hmul, h6] at hr
      rcases hr with h | h | h <;> (rw [h]; decide)
    · have hM' : M m ∣ 2 * (u * d1 3) - u * d1 4 := by rwa [hmul]
      have h2 := γ4 hM'
      rw [hmul, h1] at h2
      split_ifs at h2 <;> (rw [h2]; decide)
  rw [← hd10, ← hd11, ← hd12] at hcase
  rcases hcase with hdiff | ⟨hveq, hr2⟩ | ⟨hveq, hr3, hrs⟩
  · -- Branch 1: `v7(d1 1 - d1 2) < v7(d1 0 - d1 2)`
    obtain ⟨u, hu, t, _, h0, h1, h2⟩ := η8 hv13_le hdiff
    exact hclose_arc1 u hu t h0 h1 h2
  · -- Branch 2: `v7(d1 0 - d1 2) = v7(d1 1 - d1 2) = h`, `r7(d1 0 - d1 2) = 2 * r7(d1 1 - d1 2)`
    set h := ψ m (d1 1 - d1 2)
    by_cases hlt : h < m
    · obtain ⟨u, hu, t, _, h0, h1, h2⟩ := θ9 hlt rfl hveq hr2
      exact hclose_arc1 u hu t h1 h0 h2
    · -- `h = m`: scale so `e23 = M m, e13 = 2 * M m`, then `lem_m2_avoid` avoids `{2, 4}`!
      have heq_m : h = m := by omega
      obtain ⟨u, hu, hqu⟩ := α5 heq_m (by decide : (1 : ZMod 7) ≠ 0)
      have hM1 : M m ∣ u * (d1 1 - d1 2) := dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hM0 : M m ∣ u * (d1 0 - d1 2) := dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hq0 : q m (u * (d1 0 - d1 2)) = 2 := by
        have hv0 : ψ m (u * (d1 0 - d1 2)) = m := by rw [Δ hu]; omega
        have hv1 : ψ m (u * (d1 1 - d1 2)) = m := by rw [Δ hu]; omega
        have hreq : r7 m (u * (d1 0 - d1 2)) = 2 * r7 m (u * (d1 1 - d1 2)) := by
          rw [Ψ hu, Ψ hu, hr2]; ring
        rw [Ξ hv0, hreq, ← Ξ hv1, hqu]; decide
      have hv45' : 1 ≤ ψ m (2 * (u * d1 3) - u * d1 4) := by
        rw [show 2 * (u * d1 3) - u * d1 4 = u * e45 by rw [← he45_eq]; ring, Δ hu]
        exact he45_pos
      have hX : γ5 ({2, 4} : Finset (ZMod 7)) 4 := ⟨2, by decide⟩
      have hnot : M m ∣ 2 * (u * d1 3) - u * d1 4 →
          q m (2 * (u * d1 3) - u * d1 4) ∉ ({2, 4} : Finset (ZMod 7)) ∨
          q m (2 * (u * d1 3) - u * d1 4) - 1 ∉ ({2, 4} : Finset (ZMod 7)) := by
        intro _
        have hfin : ∀ z : ZMod 7, z ∉ ({2, 4} : Finset (ZMod 7)) ∨ z - 1 ∉ ({2, 4} : Finset (ZMod 7)) := by decide
        exact hfin _
      obtain ⟨v, hv, hvfix, hv_ok⟩ := η4 hm (ν hu hnd3) hv45' {2, 4} hX hnot
      have hne2 : 2 * q m ((v * u) * d1 3) - q m ((v * u) * d1 4) ≠ 2 := by
        simpa [mul_assoc] using fun h => hv_ok (by simp [h])
      have hne4 : 2 * q m ((v * u) * d1 3) - q m ((v * u) * d1 4) ≠ 4 := by
        simpa [mul_assoc] using fun h => hv_ok (by simp [h])
      -- `InClosedArc m (v * u * d1 2) (v * u * d1 a) 2` for `a = 0, 1, 2`!
      have hMvu1 : (v * u * d1 1 - v * u * d1 2) % N m = M m := by
        rw [show v * u * d1 1 - v * u * d1 2 = v * (u * (d1 1 - d1 2)) by ring, hvfix _ hM1]
        have hmod := γ3 m (u * (d1 1 - d1 2))
        have hqn : β3 m (u * (d1 1 - d1 2)) = 1 := by rw [← γ7, hqu]; rfl
        have hfr : ρ m (u * (d1 1 - d1 2)) = 0 := (α9 m _).mpr hM1
        rw [hqn, hfr] at hmod; norm_num at hmod; exact hmod
      have hMvu0 : (v * u * d1 0 - v * u * d1 2) % N m = 2 * M m := by
        rw [show v * u * d1 0 - v * u * d1 2 = v * (u * (d1 0 - d1 2)) by ring, hvfix _ hM0]
        have hmod := γ3 m (u * (d1 0 - d1 2))
        have hqn : β3 m (u * (d1 0 - d1 2)) = 2 := by rw [← γ7, hq0]; rfl
        have hfr : ρ m (u * (d1 0 - d1 2)) = 0 := (α9 m _).mpr hM0
        rw [hqn, hfr] at hmod; norm_num at hmod; exact hmod
      apply hclose_arc2 (v * u) (ν hv hu) (v * u * d1 2)
      · unfold β; rw [hMvu0]; simp
      · unfold β; rw [hMvu1]; simp only [Nat.cast_ofNat]; linarith [α8 m]
      · unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [α8 m]
      · exact hne2
      · exact hne4
  · -- Branch 3: `v7(d1 0 - d1 2) = v7(d1 1 - d1 2) = h`, `r7(d1 0 - d1 2) = 3 * r7(d1 1 - d1 2)`, `r7(d1 0 - d1 2) = ±s`
    set h := ψ m (d1 1 - d1 2)
    by_cases hlt : h < m
    · -- Subbranch 3a: `h < m`! Compare `v7 m e45` with `h`!
      by_cases hlt_e : ψ m e45 < h
      · -- `v7 e45 < h < m`: first `lem_b3_ratio3` (at `h`), then `lamLevel m (v7 e45)` sets `q(e45) = 0`!
        obtain ⟨k1, _, t1, ha1, ha0, ha2⟩ := ε9 hlt rfl hveq hr3
        set u1 := ε m h k1
        have hu1 : ¬ (7 : ℤ) ∣ u1 := θ hlt k1
        have hve1 : ψ m (u1 * e45) = ψ m e45 := Δ hu1
        obtain ⟨k2, hk2⟩ := Θ (by omega : ψ m e45 < m) hve1 0
        set u2 := ε m (ψ m e45) k2
        have hu2 : ¬ (7 : ℤ) ∣ u2 := θ (by omega) k2
        -- Notice `u2` fixes `u1 * (d1 a - d1 b)` mod `N m` since `7^(v7 e45 + 1) ∣ 7^h ∣ (d1 a - d1 b)`!
        have hfix_sub : ∀ x y : ℤ, (7 : ℤ) ^ h ∣ x - y →
            β m y x 2 → β m (u2 * y) (u2 * x) 2 := by
          intro x y hd harc
          unfold β at harc ⊢
          rw [← mul_sub, ξ (by omega : ψ m e45 < m) k2
            (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega : ψ m e45 + 1 ≤ h)) hd)]
          exact harc
        -- Also `t1` satisfies `7^h ∣ u1 * d1 a - t1`? Actually we know `t1 ∈ {u1*d1 1, u1*d1 0, u1*d1 2}`?
        -- Wait: we only need `q(u2*u1*(d1 a - d1 b)) = q(u1*(d1 a - d1 b))`! Even easier: `closedArc` directly via `u2` preserving pairwise diffs!
        have hpd : ∀ a b : Fin 3, (7 : ℤ) ^ h ∣ u1 * d1 (a.castLE (by decide)) - u1 * d1 (b.castLE (by decide)) := by
          intro a b
          rw [← mul_sub]; apply dvd_mul_of_dvd_right
          have h02 : (7 : ℤ) ^ h ∣ d1 0 - d1 2 := γ (m := m) (by omega)
          have h12 : (7 : ℤ) ^ h ∣ d1 1 - d1 2 := γ (m := m) (by omega)
          have h01 : (7 : ℤ) ^ h ∣ d1 0 - d1 1 := by
            have : d1 0 - d1 1 = (d1 0 - d1 2) - (d1 1 - d1 2) := by ring
            rw [this]; exact dvd_sub h02 h12
          fin_cases a <;> fin_cases b
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 0; simp
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 1; exact h01
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 2; exact h02
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 0; rw [show d1 1 - d1 0 = -(d1 0 - d1 1) by ring]; exact dvd_neg.mpr h01
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 1; simp
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 2; exact h12
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 0; rw [show d1 2 - d1 0 = -(d1 0 - d1 2) by ring]; exact dvd_neg.mpr h02
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 1; rw [show d1 2 - d1 1 = -(d1 1 - d1 2) by ring]; exact dvd_neg.mpr h12
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 2; simp
        -- Wait: `u2` fixes `u1 * d1 a - u1 * d1 b` mod `N m`, so `t1`'s role is preserved by shifting `t2`!
        -- Actually let's just check: for any `x, y` in `InClosedArc m t1 _ 2`, `InClosedArc m y x 2 ∨ InClosedArc m x y 2`!
        have hpair : ∀ x y : ℤ, β m t1 x 2 → β m t1 y 2 →
            β m y x 2 ∨ β m x y 2 := by
          intro x y hx hy
          unfold β at hx hy ⊢
          simp only [Nat.cast_ofNat] at hx hy ⊢
          set dx := (x - t1) % N m; set dy := (y - t1) % N m
          have hdx0 : 0 ≤ dx := Int.emod_nonneg _ (γ2 m)
          have hdy0 : 0 ≤ dy := Int.emod_nonneg _ (γ2 m)
          have hN := η1 m; have hM := α8 m
          by_cases hle : dy ≤ dx
          · left
            have h1 : (x - y) % N m = (dx - dy) % N m := by
              rw [show x - y = (x - t1) - (y - t1) by ring, Int.sub_emod]
            rw [h1, Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
          · right
            have h1 : (y - x) % N m = (dy - dx) % N m := by
              rw [show y - x = (y - t1) - (x - t1) by ring, Int.sub_emod]
            rw [h1, Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
        have h01 := (hpair _ _ ha0 ha1).imp (hfix_sub _ _ (hpd 0 1)) (hfix_sub _ _ (hpd 1 0))
        have h02 := (hpair _ _ ha0 ha2).imp (hfix_sub _ _ (hpd 0 2)) (hfix_sub _ _ (hpd 2 0))
        have h12 := (hpair _ _ ha1 ha2).imp (hfix_sub _ _ (hpd 1 2)) (hfix_sub _ _ (hpd 2 1))
        obtain ⟨t2, _, hb0, hb1, hb2⟩ := γ0 (L := 2) (by decide) h01.symm h02.symm h12.symm
        have ⟨hne2, hne4⟩ := hbad24_of_q (u2 * u1) (Or.inl (by rw [mul_assoc]; exact hk2))
        exact hclose_arc2 (u2 * u1) (ν hu2 hu1) t2
          (by simpa [mul_assoc] using hb0) (by simpa [mul_assoc] using hb1)
          (by simpa [mul_assoc] using hb2) hne2 hne4
      · by_cases hgt_e : h < ψ m e45
        · -- `h < v7 e45`: first `set_e_zero_or_M e45`, then `lem_b3_ratio3` (at `h`, fixing `u1 * e45` mod `N m`!)
          obtain ⟨u1, hu1, hqu1⟩ := ε2 (m := m) e45
          have hv1' : ψ m (u1 * d1 1 - u1 * d1 2) = h := by rw [← mul_sub, Δ hu1]
          have hv0' : ψ m (u1 * d1 0 - u1 * d1 2) = h := by rw [← mul_sub, Δ hu1]; exact hveq
          have hr3' : r7 m (u1 * d1 0 - u1 * d1 2) = 3 * r7 m (u1 * d1 1 - u1 * d1 2) := by
            rw [← mul_sub, ← mul_sub, Ψ hu1, Ψ hu1, hr3]; ring
          obtain ⟨k2, _, t2, hb1, hb0, hb2⟩ := ε9 hlt hv1' hv0' hr3'
          set u2 := ε m h k2
          have hu2 : ¬ (7 : ℤ) ∣ u2 := θ hlt k2
          have he45_fix : (u2 * (u1 * e45)) % N m = (u1 * e45) % N m :=
            ξ hlt k2
              (dvd_mul_of_dvd_right (γ (m := m) (by omega)) u1)
          have hqu2 : q m ((u2 * u1) * e45) = 0 ∨ (M m ∣ (u2 * u1) * e45 ∧ q m ((u2 * u1) * e45) = 1) := by
            rcases hqu1 with h0 | ⟨hM, h1⟩
            · left; rw [mul_assoc, ← Γ, he45_fix, Γ]; exact h0
            · right; refine ⟨by rw [mul_assoc]; exact dvd_mul_of_dvd_right hM u2, ?_⟩
              rw [mul_assoc, ← Γ, he45_fix, Γ]; exact h1
          have ⟨hne2, hne4⟩ := hbad24_of_q (u2 * u1) (hqu2.elim Or.inl (fun h => Or.inr (Or.inr h)))
          exact hclose_arc2 (u2 * u1) (ν hu2 hu1) t2
            (by simpa [mul_assoc] using hb0) (by simpa [mul_assoc] using hb1)
            (by simpa [mul_assoc] using hb2) hne2 hne4
        · -- `v7 m e45 = h < m`! `r7(d1 0 - d1 2) = ±r7(e45)`!
          have hve_eq : ψ m e45 = h := by omega
          have hs_eq : s = r7 m e45 := by dsimp only [s]; rw [if_pos (by omega)]
          rw [hs_eq] at hrs
          set σ : ℤ := if r7 m (d1 0 - d1 2) = r7 m e45 then 1 else -1
          have hσ_r : r7 m (σ * e45) = r7 m (d1 0 - d1 2) := by
            dsimp only [σ]; split_ifs with h1
            · rw [one_mul, h1]
            · rw [neg_one_mul, θ7]
              rcases hrs with h | h
              · exact absurd h h1
              · exact h.symm
          set f := σ * e45 - (d1 0 - d1 2)
          have hf_gt : h < ψ m f := by
            have hp1 : (7 : ℤ) ^ h ∣ σ * e45 :=
              dvd_mul_of_dvd_right (γ (m := m) (by omega)) σ
            have hp2 : (7 : ℤ) ^ h ∣ d1 0 - d1 2 := γ (m := m) (by omega)
            have h7div : (7 : ℤ) ∣ (σ * e45) / (7 : ℤ) ^ h - (d1 0 - d1 2) / (7 : ℤ) ^ h := by
              have hcast : (((σ * e45) / (7 : ℤ) ^ h - (d1 0 - d1 2) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = 0 := by
                push_cast
                have hvσ : ψ m (σ * e45) = h := by
                  dsimp only [σ]; split_ifs <;> simp [ξ2, hve_eq]
                have h1 : (((σ * e45) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (σ * e45) := by
                  unfold r7; rw [hvσ]
                have h2 : (((d1 0 - d1 2) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (d1 0 - d1 2) := by
                  unfold r7; rw [hveq]
                rw [h1, h2, hσ_r, sub_self]
              exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hcast
            obtain ⟨t, ht⟩ := h7div
            have hpf : (7 : ℤ) ^ (h + 1) ∣ f := by
              refine ⟨t, ?_⟩
              have he1 := (Int.mul_ediv_cancel' hp1).symm
              have he2 := (Int.mul_ediv_cancel' hp2).symm
              rw [pow_succ, mul_assoc, ← ht]
              dsimp only [f]; linear_combination he1 - he2
            by_contra hle
            exact α1 (by omega : ψ m f ≤ m) (by omega : ψ m f < h + 1) hpf
          -- Step 1: set `f` to `q(u1 * f) = 0` or `(M m ∣ u1 * f ∧ q(u1 * f) = 1)`
          obtain ⟨u1, hu1, hqu1⟩ := ε2 (m := m) f
          set x := u1 * (d1 1 - d1 2)
          set y := u1 * (d1 0 - d1 2)
          set z := u1 * (σ * e45)
          have hvx : ψ m x = h := Δ hu1
          have hvy : ψ m y = h := by rw [Δ hu1]; exact hveq
          have hrx : r7 m y = 3 * r7 m x := by rw [Ψ hu1, Ψ hu1, hr3]; ring
          have hpx : (7 : ℤ) ^ h ∣ x := γ (m := m) (by omega)
          have hpy : (7 : ℤ) ^ h ∣ y := γ (m := m) (by omega)
          have hpf1 : (7 : ℤ) ^ (h + 1) ∣ u1 * f :=
            dvd_mul_of_dvd_right (γ (m := m) (by omega)) u1
          have hz_eq : z = y + u1 * f := by dsimp only [z, y, f]; ring
          -- Compute constant shifts `u0, δ1, δ2`!
          set u0 : ZMod 7 := q m y - 3 * q m x
          set δ1 : ZMod 7 := if ρ m x ≤ ρ m y then 0 else 1
          set δ2 : ZMod 7 := q m z - q m y
          have hδ1 : δ1 = 0 ∨ δ1 = 1 := by dsimp only [δ1]; split_ifs <;> simp
          have hδ2 : δ2 = 0 ∨ δ2 = 1 := by
            dsimp only [δ2]; rw [hz_eq]
            rcases θ2 (x := y) hqu1 with h0 | h1
            · left; rw [h0, sub_self]
            · right; rw [h1]; ring
          -- Helper: for any `k2`, `lamLevel m h k2` preserves `u0, δ1, δ2`!
          have hshift : ∀ k2 : ℤ,
              let u2 := ε m h k2
              q m (u2 * y) = 3 * q m (u2 * x) + u0 ∧
              q m (u2 * y - u2 * x) = 2 * q m (u2 * x) + u0 - δ1 ∧
              q m (u2 * z) = q m (u2 * y) + δ2 := by
            intro k2
            dsimp only
            set u2 := ε m h k2
            have h1 := (α4 hlt k2 hpx).1
            have h2 := (α4 hlt k2 hpy).1
            have hrx' : ((x / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m x := by unfold r7; rw [hvx]
            have hry' : ((y / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m y := by unfold r7; rw [hvy]
            rw [hrx'] at h1; rw [hry', hrx] at h2
            have hqy : q m (u2 * y) = 3 * q m (u2 * x) + u0 := by
              dsimp only [u0]; linear_combination h2 - 3 * h1
            have hqyx : q m (u2 * y - u2 * x) = 2 * q m (u2 * x) + u0 - δ1 := by
              rw [ρ5, (α4 hlt k2 hpx).2, (α4 hlt k2 hpy).2, hqy]
              dsimp only [δ1]; ring
            have hqz : q m (u2 * z) = q m (u2 * y) + δ2 := by
              have hfixf : (u2 * (u1 * f)) % N m = (u1 * f) % N m :=
                ξ hlt k2 hpf1
              have hfrf : ρ m (u2 * (u1 * f)) = ρ m (u1 * f) := by
                unfold ρ
                have hd : M m ∣ N m := by rw [η1]; exact dvd_mul_left _ _
                rw [← Int.emod_emod_of_dvd _ hd, hfixf, Int.emod_emod_of_dvd _ hd]
              have hqf : q m (u2 * (u1 * f)) = q m (u1 * f) := by
                rw [← Γ, hfixf, Γ]
              have hfr_y : ρ m (u2 * y) = ρ m y := (α4 hlt k2 hpy).2
              have hu2z : u2 * z = u2 * y + u2 * (u1 * f) := by rw [hz_eq]; ring
              rw [hu2z, ν6, hqf, hfr_y, hfrf]
              have hδ2_eq : δ2 = q m (y + u1 * f) - q m y := by dsimp only [δ2]; rw [hz_eq]
              rw [hδ2_eq, ν6]; ring
            exact ⟨hqy, hqyx, hqz⟩
          -- Helper: `q m (w * (σ * e45)) ∈ {0, 6}` implies `q m (w * e45) ∈ {0, 6}` (since `v7 e45 = h < m`, `¬ M m ∣ w * e45`)!
          have hσ_back : ∀ w : ℤ, ¬ (7 : ℤ) ∣ w →
              (q m (w * (σ * e45)) = 0 ∨ q m (w * (σ * e45)) = 6) →
              q m (w * e45) = 0 ∨ q m (w * e45) = 6 := by
            intro w hw hqσ
            dsimp only [σ] at hqσ; split_ifs at hqσ
            · simpa using hqσ
            · have hndM : ¬ M m ∣ w * e45 := by
                intro hM
                have hvw : ψ m (w * e45) = h := by rw [Δ hw, hve_eq]
                exact α1 (by omega : ψ m (w * e45) ≤ m) (by omega) hM
              have hneg := η5 m hndM
              rw [show w * (-1 * e45) = -(w * e45) by ring, hneg] at hqσ
              rcases hqσ with h0 | h6
              · right; have : q m (w * e45) = -1 := by linear_combination -h0
                rw [this]; decide
              · left; have : q m (w * e45) = -7 := by linear_combination -h6
                rw [this]; decide
          rcases ρ3 u0 δ1 δ2 ⟨hδ1, hδ2⟩ with ⟨a, ha, hb, hc⟩ | ⟨a, ha, hb, hc, he⟩ | ⟨a, ha, hb, hc, he⟩
          · -- Win 1: `InClosedArc ... 1`!
            obtain ⟨k2, hk2⟩ := Θ hlt hvx a
            set u2 := ε m h k2
            have hu2 : ¬ (7 : ℤ) ∣ u2 := θ hlt k2
            obtain ⟨hqy, hqyx, _⟩ := hshift k2
            rw [hk2] at hqy hqyx
            have h12 : q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 0 ∨
                q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 6 := by
              rw [show (u2 * u1) * d1 1 - (u2 * u1) * d1 2 = u2 * x by dsimp only [x]; ring, hk2]; exact ha
            have h02 : q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 0 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 6 := by
              rw [show (u2 * u1) * d1 0 - (u2 * u1) * d1 2 = u2 * y by dsimp only [y]; ring, hqy]; exact hb
            have h01 : q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 0 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 6 := by
              rw [show (u2 * u1) * d1 0 - (u2 * u1) * d1 1 = u2 * y - u2 * x by dsimp only [x, y]; ring, hqyx]
              exact hc
            obtain ⟨t, _, ht0, ht1, ht2⟩ := γ0 (L := 1) (by decide)
              (β7 h01).symm (β7 h02).symm (β7 h12).symm
            exact hclose_arc1 (u2 * u1) (ν hu2 hu1) t ht0 ht1 ht2
          · -- Win 2: `InClosedArc ... 2` AND `q(u2*u1*e45) ∈ {0, 6}`!
            obtain ⟨k2, hk2⟩ := Θ hlt hvx a
            set u2 := ε m h k2
            have hu2 : ¬ (7 : ℤ) ∣ u2 := θ hlt k2
            obtain ⟨hqy, hqyx, hqz⟩ := hshift k2
            rw [hk2] at hqy hqyx; rw [hqy] at hqz
            have h12 : q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 0 ∨
                q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 1 ∨
                q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 5 ∨
                q m ((u2 * u1) * d1 1 - (u2 * u1) * d1 2) = 6 := by
              rw [show (u2 * u1) * d1 1 - (u2 * u1) * d1 2 = u2 * x by dsimp only [x]; ring, hk2]; exact ha
            have h02 : q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 0 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 1 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 5 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 2) = 6 := by
              rw [show (u2 * u1) * d1 0 - (u2 * u1) * d1 2 = u2 * y by dsimp only [y]; ring, hqy]; exact hb
            have h01 : q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 0 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 1 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 5 ∨
                q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 6 := by
              rw [show (u2 * u1) * d1 0 - (u2 * u1) * d1 1 = u2 * y - u2 * x by dsimp only [x, y]; ring, hqyx]
              exact hc
            obtain ⟨t, _, ht0, ht1, ht2⟩ := γ0 (L := 2) (by decide)
              (β2 h01).symm (β2 h02).symm (β2 h12).symm
            have hqe45 := hσ_back (u2 * u1) (ν hu2 hu1)
              (by rwa [show (u2 * u1) * (σ * e45) = u2 * z by dsimp only [z]; ring, hqz])
            have ⟨hne2, hne4⟩ := hbad24_of_q (u2 * u1) (hqe45.elim Or.inl (fun h => Or.inr (Or.inl h)))
            exact hclose_arc2 (u2 * u1) (ν hu2 hu1) t ht0 ht1 ht2 hne2 hne4
          · -- Win 3: multiply by `2`! `q ∈ {0, 3, 6}` -> `q(2*_) ∈ {0, 1, 5, 6}`, and `q(σ*e45) = 3` -> `q(2*e45) ∈ {0, 6}`!
            obtain ⟨k2, hk2⟩ := Θ hlt hvx a
            set u2 := ε m h k2
            have hu2 : ¬ (7 : ℤ) ∣ u2 := θ hlt k2
            obtain ⟨hqy, hqyx, hqz⟩ := hshift k2
            rw [hk2] at hqy hqyx; rw [hqy] at hqz
            have h2_036 : ∀ w : ℤ, (q m w = 0 ∨ q m w = 3 ∨ q m w = 6) →
                q m (2 * w) = 0 ∨ q m (2 * w) = 1 ∨ q m (2 * w) = 5 ∨ q m (2 * w) = 6 := by
              intro w hw
              rcases hw with h0 | h3 | h6 <;> rcases η9 m w with h | h
              · rw [h0] at h; left; rw [h]; decide
              · rw [h0] at h; right; left; rw [h]; decide
              · rw [h3] at h; right; right; right; rw [h]; decide
              · rw [h3] at h; left; rw [h]; decide
              · rw [h6] at h; right; right; left; rw [h]; decide
              · rw [h6] at h; right; right; right; rw [h]; decide
            set w := 2 * (u2 * u1)
            have hw : ¬ (7 : ℤ) ∣ w := ν (by decide) (ν hu2 hu1)
            have h12 := h2_036 (u2 * x) (by rw [hk2]; exact ha)
            have h02 := h2_036 (u2 * y) (by rw [hqy]; exact hb)
            have h01 := h2_036 (u2 * y - u2 * x) (by rw [hqyx]; exact hc)
            rw [show 2 * (u2 * x) = w * d1 1 - w * d1 2 by dsimp only [w, x]; ring] at h12
            rw [show 2 * (u2 * y) = w * d1 0 - w * d1 2 by dsimp only [w, y]; ring] at h02
            rw [show 2 * (u2 * y - u2 * x) = w * d1 0 - w * d1 1 by dsimp only [w, x, y]; ring] at h01
            obtain ⟨t, _, ht0, ht1, ht2⟩ := γ0 (L := 2) (by decide)
              (β2 h01).symm (β2 h02).symm (β2 h12).symm
            -- `q m (u2 * u1 * e45) = 3` (since `6 - 3 = 3` whether `σ = 1` or `-1`!)
            have hqe3 : q m ((u2 * u1) * e45) = 3 := by
              have hqσ3 : q m ((u2 * u1) * (σ * e45)) = 3 := by
                rw [show (u2 * u1) * (σ * e45) = u2 * z by dsimp only [z]; ring, hqz]; exact he
              dsimp only [σ] at hqσ3; split_ifs at hqσ3
              · simpa using hqσ3
              · have hndM : ¬ M m ∣ (u2 * u1) * e45 := by
                  intro hM
                  have hvw : ψ m ((u2 * u1) * e45) = h := by rw [Δ (ν hu2 hu1), hve_eq]
                  exact α1 (by omega : ψ m ((u2 * u1) * e45) ≤ m) (by omega) hM
                have hneg := η5 m hndM
                rw [show (u2 * u1) * (-1 * e45) = -((u2 * u1) * e45) by ring, hneg] at hqσ3
                have : q m ((u2 * u1) * e45) = -4 := by linear_combination -hqσ3
                rw [this]; decide
            have hq2e : q m (w * e45) = 0 ∨ q m (w * e45) = 6 := by
              rw [show w * e45 = 2 * ((u2 * u1) * e45) by dsimp only [w]; ring]
              rcases η9 m ((u2 * u1) * e45) with h | h <;> rw [hqe3] at h
              · right; rw [h]; decide
              · left; rw [h]; decide
            have ⟨hne2, hne4⟩ := hbad24_of_q w (hq2e.elim Or.inl (fun h => Or.inr (Or.inl h)))
            exact hclose_arc2 w hw t ht0 ht1 ht2 hne2 hne4
    · -- Subbranch 3b: `h = m`, scale so `e23 = M m, e13 = 3 * M m`!
      have heq_m : h = m := by omega
      obtain ⟨u, hu, hqu⟩ := α5 heq_m (by decide : (1 : ZMod 7) ≠ 0)
      apply τ hu
      set d2 : Fin 5 → ℤ := fun i => u * d1 i
      have hM1 : M m ∣ d2 1 - d2 2 := by
        rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hM0 : M m ∣ d2 0 - d2 2 := by
        rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hq12 : q m (d2 1 - d2 2) = 1 := by
        simpa [d2, mul_sub] using hqu
      have hq02 : q m (d2 0 - d2 2) = 3 := by
        have hv0 : ψ m (d2 0 - d2 2) = m := by rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, Δ hu]; omega
        have hv1 : ψ m (d2 1 - d2 2) = m := by rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring, Δ hu]; omega
        rw [Ξ hv0, show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, Ψ hu, hr3,
          mul_left_comm, ← Ψ hu, show u * (d1 1 - d1 2) = d2 1 - d2 2 by ring,
          ← Ξ hv1, hq12]
        decide
      have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
        intro i; dsimp only [d2]; push_cast; rw [hmod1' i]
      have hnd2' : ¬ (7 : ℤ) ∣ d2 2 := ν hu hnd2
      have hnd3' : ¬ (7 : ℤ) ∣ d2 3 := ν hu hnd3
      -- Rotation table for `A_1 = {q2, q2 + 1, q2 + 3}`!
      let Bad : Finset (ZMod 7 × ZMod 7) :=
        {(2, 4), (2, 5), (3, 2), (3, 3), (4, 3), (4, 4), (5, 1), (5, 2)}
      have hrot_3b : ∀ q2 q3 q4 : ZMod 7, (2 * q2 - q3, 2 * q3 - q4) ∉ Bad →
          ∃ k : ZMod 7,
            (q2 + k ≠ 0 ∧ q2 + k ≠ 6) ∧ (q2 + 1 + k ≠ 0 ∧ q2 + 1 + k ≠ 6) ∧
            (q2 + 3 + k ≠ 0 ∧ q2 + 3 + k ≠ 6) ∧
            (q3 + k * 2 ≠ 0 ∧ q3 + k * 2 ≠ 6) ∧ (q4 + k * 4 ≠ 0 ∧ q4 + k * 4 ≠ 6) := by
        intro q2 q3 q4 hnb
        have hfin : ∀ a b : ZMod 7, (a, b) ∉ Bad →
            ∃ k : ZMod 7,
              (k ≠ 0 ∧ k ≠ 6) ∧ (1 + k ≠ 0 ∧ 1 + k ≠ 6) ∧ (3 + k ≠ 0 ∧ 3 + k ≠ 6) ∧
              (-a + k * 2 ≠ 0 ∧ -a + k * 2 ≠ 6) ∧ (-2 * a - b + k * 4 ≠ 0 ∧ -2 * a - b + k * 4 ≠ 6) := by
          decide
        obtain ⟨k0, h0, h1, h3, h3', h4'⟩ := hfin (2 * q2 - q3) (2 * q3 - q4) hnb
        refine ⟨k0 - q2, ?_, ?_, ?_, ?_, ?_⟩
        · simpa using h0
        · convert h1 using 2 <;> ring
        · convert h3 using 2 <;> ring
        · convert h3' using 2 <;> ring
        · convert h4' using 2 <;> ring
      have hclose_3b : ∀ v : ℤ, ¬ (7 : ℤ) ∣ v →
          (∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m) →
          (2 * q m (v * d2 2) - q m (v * d2 3), 2 * q m (v * d2 3) - q m (v * d2 4)) ∉ Bad →
          γ1 m d2 := by
        intro v hv hvfix hnb
        apply τ hv
        obtain ⟨k, h2, h1, h0, h3, h4⟩ := hrot_3b (q m (v * d2 2)) (q m (v * d2 3)) (q m (v * d2 4)) hnb
        apply υ (by omega : 1 ≤ m)
          (α3 (κ hv) (κ hu)) c_vec
          (fun i => by push_cast; rw [hmod2 i]; ring)
        have hq0v : q m (v * d2 0) = q m (v * d2 2) + 3 := by
          have hMv : M m ∣ v * d2 0 - v * d2 2 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM0 v
          have hsub := β0 hMv
          rw [← mul_sub, ← Γ m (v * (d2 0 - d2 2)), hvfix _ hM0, Γ, hq02] at hsub
          linear_combination hsub
        have hq1v : q m (v * d2 1) = q m (v * d2 2) + 1 := by
          have hMv : M m ∣ v * d2 1 - v * d2 2 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM1 v
          have hsub := β0 hMv
          rw [← mul_sub, ← Γ m (v * (d2 1 - d2 2)), hvfix _ hM1, Γ, hq12] at hsub
          linear_combination hsub
        refine ⟨k, fun i => ?_⟩
        fin_cases i
        · simpa [c_vec, hq0v] using h0
        · simpa [c_vec, hq1v] using h1
        · simpa [c_vec] using h2
        · simpa [c_vec] using h3
        · simpa [c_vec] using h4
      have hv34_pos : 1 ≤ ψ m (2 * d2 2 - d2 3) := β1 (by omega) (by
        push_cast; rw [hmod2 2, hmod2 3]; simp [c_vec]; ring)
      have hv45_pos : 1 ≤ ψ m (2 * d2 3 - d2 4) := β1 (by omega) (by
        push_cast; rw [hmod2 3, hmod2 4]; simp [c_vec]; ring)
      by_cases hlt34 : ψ m (2 * d2 2 - d2 3) < m
      · obtain ⟨h', hh1, hhm, k', hk'⟩ := θ0 hv34_pos hlt34 ({2, 3, 4, 5} : Finset (ZMod 7)) ⟨2, by decide⟩
        refine hclose_3b (ε m h' k') (θ hhm k')
          (fun z hz => ξ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)) ?_
        intro hmem
        have hfst : ∀ p : ZMod 7 × ZMod 7, p ∈ Bad → p.1 ∈ ({2, 3, 4, 5} : Finset (ZMod 7)) := by decide
        exact hk' (hfst _ hmem)
      · have hM34 : M m ∣ 2 * d2 2 - d2 3 := γ (m := m) (by omega)
        by_cases hlt45 : ψ m (2 * d2 3 - d2 4) < m
        · -- `M ∣ 2*d2 2 - d2 3` and `v7(2*d2 3 - d2 4) < m`
          by_cases hq_safe : q m (2 * d2 2 - d2 3) = 0 ∨ q m (2 * d2 2 - d2 3) = 1 ∨
              q m (2 * d2 2 - d2 3) = 2 ∨ q m (2 * d2 2 - d2 3) = 6
          · let c0 : ZMod 7 := if q m (2 * d2 2 - d2 3) = 2 then 1 else 0
            obtain ⟨k1, hk1⟩ := θ4 hm hnd2' hM34 c0 (by dsimp only [c0]; split_ifs <;> simp)
            refine hclose_3b (ε m 1 k1) (θ (by omega) k1)
              (fun z hz => ξ (by omega) k1 (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)) ?_
            rw [hk1]
            intro hmem
            have hfst : ∀ p : ZMod 7 × ZMod 7, p ∈ Bad → p.1 ∈ ({2, 3, 4, 5} : Finset (ZMod 7)) := by decide
            have h1 := hfst _ hmem
            dsimp only [c0] at h1
            rcases hq_safe with h | h | h | h <;> (rw [h] at h1; exact absurd h1 (by decide))
          · -- `q(2*d2 2 - d2 3) ∈ {3, 4, 5}`: avoid `X = {2,3,4,5}` (if 3 or 4) or `{1,2,3,4}` (if 5)!
            let X : Finset (ZMod 7) := if q m (2 * d2 2 - d2 3) = 5 then {1, 2, 3, 4} else {2, 3, 4, 5}
            have hX : γ5 X 4 := by
              dsimp only [X]; split_ifs
              · exact ⟨1, by decide⟩
              · exact ⟨2, by decide⟩
            obtain ⟨h', hh1, hhm, k', hk'⟩ := θ0 hv45_pos hlt45 X hX
            set v := ε m h' k'
            have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
              ξ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
            refine hclose_3b v (θ hhm k') hvfix ?_
            have hM34' : M m ∣ 2 * (v * d2 2) - v * d2 3 := by
              rw [show 2 * (v * d2 2) - v * d2 3 = v * (2 * d2 2 - d2 3) by ring]
              exact dvd_mul_of_dvd_right hM34 v
            have hq34' : q m (2 * (v * d2 2) - v * d2 3) = q m (2 * d2 2 - d2 3) := by
              rw [show 2 * (v * d2 2) - v * d2 3 = v * (2 * d2 2 - d2 3) by ring,
                ← Γ, hvfix _ hM34, Γ]
            have hx_val : 2 * q m (v * d2 2) - q m (v * d2 3) = q m (2 * d2 2 - d2 3) ∨
                2 * q m (v * d2 2) - q m (v * d2 3) = q m (2 * d2 2 - d2 3) - 1 := by
              have h2 := γ4 hM34'; rw [hq34'] at h2
              split_ifs at h2
              · left; rw [h2, sub_zero]
              · right; exact h2
            intro hmem
            have hfin : ∀ a y : ZMod 7,
                ¬ (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 6) →
                ((a, y) ∈ Bad ∨ (a - 1, y) ∈ Bad) →
                y ∈ (if a = 5 then ({1, 2, 3, 4} : Finset (ZMod 7)) else {2, 3, 4, 5}) := by decide
            apply hk'
            exact hfin (q m (2 * d2 2 - d2 3)) (2 * q m (v * d2 3) - q m (v * d2 4)) hq_safe
              (hx_val.elim (fun h => Or.inl (h ▸ hmem)) (fun h => Or.inr (h ▸ hmem)))
        · -- Both `M ∣ 2*d2 2 - d2 3` and `M ∣ 2*d2 3 - d2 4`: `lem_four_carries`!
          have hM45 : M m ∣ 2 * d2 3 - d2 4 := γ (m := m) (by omega)
          have hfc : ∀ a b : ZMod 7, ∃ e1 e2 : ZMod 7, (e1 = 0 ∨ e1 = 1) ∧ (e2 = 0 ∨ e2 = 1) ∧
              (a - e1, b - e2) ∉ Bad := by decide
          obtain ⟨e1, e2, he1, he2, hnb⟩ := hfc (q m (2 * d2 2 - d2 3)) (q m (2 * d2 3 - d2 4))
          obtain ⟨k1, hk1, hk2⟩ := ξ1 hm hnd2' hM34 hM45 e1 e2 he1 he2
          refine hclose_3b (ε m 1 k1) (θ (by omega) k1)
            (fun z hz => ξ (by omega) k1 (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)) ?_
          rw [hk1, hk2]; exact hnb

/-- Section 6.4: `|A_1| = 3, |A_2| = 2` (`d 0..2` ≡ 1, `d 3..4` ≡ 2 mod 7). -/
lemma Γ4 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod1 : ∀ i : Fin 3, (d (i.castLE (by decide)) : ZMod 7) = 1)
    (hmod3 : (d 3 : ZMod 7) = 2)
    (hmod4 : (d 4 : ZMod 7) = 2)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    γ1 m d := by
  let c_vec : Fin 5 → ZMod 7 := ![1, 1, 1, 2, 2]
  set e34 := d 3 - d 4
  have he34_le : ψ m e34 ≤ m := (β6 m e34).mpr (hdist 3 4 (by decide))
  have hs : (3 : ZMod 7) * r7 m e34 ≠ 0 :=
    α3 (by decide) (δ6 he34_le)
  let b3 : Fin 3 → ℤ := fun a => d (a.castLE (by decide))
  have hb3_dist : ∀ a b : Fin 3, a ≠ b → ¬ N m ∣ b3 a - b3 b := fun a b hab =>
    hdist _ _ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
  obtain ⟨p3, hcase⟩ := ψ4 hb3_dist (3 * r7 m e34) hs
  let p5 : Fin 5 ≃ Fin 5 := α0 p3
  apply α6 p5
  set d1 : Fin 5 → ℤ := d ∘ p5
  have hmod1' : ∀ i : Fin 5, (d1 i : ZMod 7) = c_vec i := by
    intro i; fin_cases i
    · change (d (α0 p3 ((0 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [β8]; exact hmod1 (p3 0)
    · change (d (α0 p3 ((1 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [β8]; exact hmod1 (p3 1)
    · change (d (α0 p3 ((2 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [β8]; exact hmod1 (p3 2)
    · change (d (α0 p3 3) : ZMod 7) = 2; rw [θ5]; exact hmod3
    · change (d (α0 p3 4) : ZMod 7) = 2; rw [θ6]; exact hmod4
  have hdist1 : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d1 i - d1 j :=
    fun i j hij => hdist (p5 i) (p5 j) (fun h => hij (p5.injective h))
  have hd10 : d1 0 = b3 (p3 0) := by
    change d (α0 p3 ((0 : Fin 3).castLE (by decide))) = _; rw [β8]
  have hd11 : d1 1 = b3 (p3 1) := by
    change d (α0 p3 ((1 : Fin 3).castLE (by decide))) = _; rw [β8]
  have hd12 : d1 2 = b3 (p3 2) := by
    change d (α0 p3 ((2 : Fin 3).castLE (by decide))) = _; rw [β8]
  have hd13 : d1 3 = d 3 := by change d (α0 p3 3) = _; rw [θ5]
  have hd14 : d1 4 = d 4 := by change d (α0 p3 4) = _; rw [θ6]
  have hv13_le : ψ m (d1 0 - d1 2) ≤ m := (β6 m _).mpr (hdist1 0 2 (by decide))
  have hv23_le : ψ m (d1 1 - d1 2) ≤ m := (β6 m _).mpr (hdist1 1 2 (by decide))
  have hnd2 : ¬ (7 : ℤ) ∣ d1 2 := fun hd => by
    have := hmod1' 2; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd] at this; exact absurd this (by decide)
  -- Helper: `InClosedArc m t (u * d1 a) 2` for `a = 0, 1, 2` closes via `zmod7_rot_3_2_any`!
  have hclose_arc2 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t : ℤ,
      β m t (u * d1 0) 2 → β m t (u * d1 1) 2 → β m t (u * d1 2) 2 →
      γ1 m d1 := by
    intro u hu t h0 h1 h2
    apply τ hu
    obtain ⟨k, hk1, hk3, hk4⟩ := ρ6 (q m t) (q m (u * d1 3)) (q m (u * d1 4))
    apply υ (by omega : 1 ≤ m) (κ hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (η (by decide) h0)
    · simpa [c_vec] using hk1 _ (η (by decide) h1)
    · simpa [c_vec] using hk1 _ (η (by decide) h2)
    · simpa [c_vec] using hk3
    · simpa [c_vec] using hk4
  have harc1_to_2 : ∀ t x : ℤ, β m t x 1 → β m t x 2 := by
    intro t x hx; unfold β at hx ⊢; simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hx ⊢
    linarith [α8 m]
  rw [← hd10, ← hd11, ← hd12] at hcase
  rcases hcase with hdiff | ⟨hveq, hr2⟩ | ⟨hveq, hr3, hrs⟩
  · obtain ⟨u, hu, t, _, h0, h1, h2⟩ := η8 hv13_le hdiff
    exact hclose_arc2 u hu t (harc1_to_2 _ _ h0) (harc1_to_2 _ _ h1) (harc1_to_2 _ _ h2)
  · set h := ψ m (d1 1 - d1 2)
    by_cases hlt : h < m
    · obtain ⟨u, hu, t, _, h1, h0, h2⟩ := θ9 hlt rfl hveq hr2
      exact hclose_arc2 u hu t (harc1_to_2 _ _ h0) (harc1_to_2 _ _ h1) (harc1_to_2 _ _ h2)
    · have heq_m : h = m := by omega
      obtain ⟨u, hu, hqu⟩ := α5 heq_m (by decide : (1 : ZMod 7) ≠ 0)
      have hM1 : M m ∣ u * (d1 1 - d1 2) := dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hM0 : M m ∣ u * (d1 0 - d1 2) := dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hv0 : ψ m (u * (d1 0 - d1 2)) = m := by rw [Δ hu]; omega
      have hv1 : ψ m (u * (d1 1 - d1 2)) = m := by rw [Δ hu]; omega
      have hq0 : q m (u * (d1 0 - d1 2)) = 2 := by
        rw [Ξ hv0, Ψ hu, hr2, mul_left_comm, ← Ψ hu, ← Ξ hv1, hqu]
        decide
      apply hclose_arc2 u hu (u * d1 2)
      · unfold β; rw [← mul_sub]
        have hmod := γ3 m (u * (d1 0 - d1 2))
        have hqn : β3 m (u * (d1 0 - d1 2)) = 2 := by rw [← γ7, hq0]; rfl
        have hfr : ρ m (u * (d1 0 - d1 2)) = 0 := (α9 m _).mpr hM0
        rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
      · unfold β; rw [← mul_sub]
        have hmod := γ3 m (u * (d1 1 - d1 2))
        have hqn : β3 m (u * (d1 1 - d1 2)) = 1 := by rw [← γ7, hqu]; rfl
        have hfr : ρ m (u * (d1 1 - d1 2)) = 0 := (α9 m _).mpr hM1
        rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp only [Nat.cast_ofNat]; linarith [α8 m]
      · unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [α8 m]
  · set h := ψ m (d1 1 - d1 2)
    by_cases hlt : h < m
    · obtain ⟨k1, _, t1, h1, h0, h2⟩ := ε9 hlt rfl hveq hr3
      exact hclose_arc2 (ε m h k1) (θ hlt k1) t1 h0 h1 h2
    · -- `h = m`, ratio 3, `r7(d1 0 - d1 2) = ±(3 * r7 e34)` ⇒ `r7(d1 1 - d1 2) = ±r7 e34`!
      have heq_m : h = m := by omega
      have hre23 : r7 m (d1 1 - d1 2) = r7 m e34 ∨ r7 m (d1 1 - d1 2) = -r7 m e34 := by
        rw [hr3] at hrs
        have hfin : ∀ a b : ZMod 7, (3 * a = 3 * b ∨ 3 * a = -(3 * b)) → a = b ∨ a = -b := by decide
        exact hfin _ _ hrs
      obtain ⟨u, hu, hqu⟩ := α5 heq_m (by decide : (1 : ZMod 7) ≠ 0)
      apply τ hu
      set d2 : Fin 5 → ℤ := fun i => u * d1 i
      have hM1 : M m ∣ d2 1 - d2 2 := by
        rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hM0 : M m ∣ d2 0 - d2 2 := by
        rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hq12 : q m (d2 1 - d2 2) = 1 := by simpa [d2, mul_sub] using hqu
      have hq02 : q m (d2 0 - d2 2) = 3 := by
        have hv0 : ψ m (d2 0 - d2 2) = m := by rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, Δ hu]; omega
        have hv1 : ψ m (d2 1 - d2 2) = m := by rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring, Δ hu]; omega
        rw [Ξ hv0, show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, Ψ hu, hr3,
          mul_left_comm, ← Ψ hu, show u * (d1 1 - d1 2) = d2 1 - d2 2 by ring,
          ← Ξ hv1, hq12]
        decide
      have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
        intro i; dsimp only [d2]; push_cast; rw [hmod1' i]
      have hnd2' : ¬ (7 : ℤ) ∣ d2 2 := ν hu hnd2
      have hA1_arc4 : ∀ v : ℤ, (∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m) →
          ∀ a : Fin 3, (q m (v * d2 (a.castLE (by decide))) - q m (v * d2 2)).val < 4 := by
        intro v hvfix a
        fin_cases a
        · have hMv : M m ∣ v * d2 0 - v * d2 2 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM0 v
          have hsub := β0 hMv
          rw [← mul_sub, ← Γ m (v * (d2 0 - d2 2)), hvfix _ hM0, Γ, hq02] at hsub
          change (q m (v * d2 0) - q m (v * d2 2)).val < 4; rw [hsub]; decide
        · have hMv : M m ∣ v * d2 1 - v * d2 2 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM1 v
          have hsub := β0 hMv
          rw [← mul_sub, ← Γ m (v * (d2 1 - d2 2)), hvfix _ hM1, Γ, hq12] at hsub
          change (q m (v * d2 1) - q m (v * d2 2)).val < 4; rw [hsub]; decide
        · change (q m (v * d2 2) - q m (v * d2 2)).val < 4; rw [sub_self]; decide
      have hv23_pos : 1 ≤ ψ m (2 * d2 2 - d2 3) := β1 (by omega) (by
        push_cast; rw [hmod2 2, hmod2 3]; simp [c_vec]; ring)
      have hv24_pos : 1 ≤ ψ m (2 * d2 2 - d2 4) := β1 (by omega) (by
        push_cast; rw [hmod2 2, hmod2 4]; simp [c_vec]; ring)
      by_cases hlt23 : ψ m (2 * d2 2 - d2 3) < m
      · obtain ⟨h', hh1, hhm, k', hk'⟩ := θ0 hv23_pos hlt23 ({2, 3, 4, 5} : Finset (ZMod 7)) ⟨2, by decide⟩
        set v := ε m h' k'
        have hv : ¬ (7 : ℤ) ∣ v := θ hhm k'
        have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
          ξ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
        have h016 : 2 * q m (v * d2 2) - q m (v * d2 3) = 0 ∨
            2 * q m (v * d2 2) - q m (v * d2 3) = 1 ∨ 2 * q m (v * d2 2) - q m (v * d2 3) = 6 := by
          have hfin : ∀ z : ZMod 7, z ∉ ({2, 3, 4, 5} : Finset (ZMod 7)) → z = 0 ∨ z = 1 ∨ z = 6 := by decide
          exact hfin _ hk'
        apply τ hv
        obtain ⟨k, hk1, hk3, hk4⟩ := ν0 (q m (v * d2 2)) (q m (v * d2 3)) (q m (v * d2 4)) h016
        apply υ (by omega : 1 ≤ m)
          (α3 (κ hv) (κ hu)) c_vec
          (fun i => by push_cast; rw [hmod2 i]; ring)
        refine ⟨k, fun i => ?_⟩
        fin_cases i
        · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 0)
        · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 1)
        · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 2)
        · simpa [c_vec] using hk3
        · simpa [c_vec] using hk4
      · by_cases hlt24 : ψ m (2 * d2 2 - d2 4) < m
        · obtain ⟨h', hh1, hhm, k', hk'⟩ := θ0 hv24_pos hlt24 ({2, 3, 4, 5} : Finset (ZMod 7)) ⟨2, by decide⟩
          set v := ε m h' k'
          have hv : ¬ (7 : ℤ) ∣ v := θ hhm k'
          have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
            ξ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
          have h016 : 2 * q m (v * d2 2) - q m (v * d2 4) = 0 ∨
              2 * q m (v * d2 2) - q m (v * d2 4) = 1 ∨ 2 * q m (v * d2 2) - q m (v * d2 4) = 6 := by
            have hfin : ∀ z : ZMod 7, z ∉ ({2, 3, 4, 5} : Finset (ZMod 7)) → z = 0 ∨ z = 1 ∨ z = 6 := by decide
            exact hfin _ hk'
          apply τ hv
          obtain ⟨k, hk1, hk4, hk3⟩ := ν0 (q m (v * d2 2)) (q m (v * d2 4)) (q m (v * d2 3)) h016
          apply υ (by omega : 1 ≤ m)
            (α3 (κ hv) (κ hu)) c_vec
            (fun i => by push_cast; rw [hmod2 i]; ring)
          refine ⟨k, fun i => ?_⟩
          fin_cases i
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 0)
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 1)
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 2)
          · simpa [c_vec] using hk3
          · simpa [c_vec] using hk4
        · -- Both `M ∣ 2*d2 2 - d2 3` and `M ∣ 2*d2 2 - d2 4` ⇒ `M ∣ d2 3 - d2 4`, `v7(d2 3 - d2 4) = m`, `q(d2 3 - d2 4) ∈ {1, 6}`!
          have hM23 : M m ∣ 2 * d2 2 - d2 3 := γ (m := m) (by omega)
          have hM24 : M m ∣ 2 * d2 2 - d2 4 := γ (m := m) (by omega)
          have hM34 : M m ∣ d2 3 - d2 4 := by
            rw [show d2 3 - d2 4 = (2 * d2 2 - d2 4) - (2 * d2 2 - d2 3) by ring]
            exact dvd_sub hM24 hM23
          have hv34_m : ψ m (d2 3 - d2 4) = m := by
            have hle : ψ m (d2 3 - d2 4) ≤ m := by
              rw [show d2 3 - d2 4 = u * e34 by dsimp only [d2, e34]; rw [hd13, hd14]; ring, Δ hu]
              exact he34_le
            by_contra hne
            exact α1 hle (by omega) hM34
          have hq34 : q m (d2 3 - d2 4) = 1 ∨ q m (d2 3 - d2 4) = 6 := by
            have hv1 : ψ m (d2 1 - d2 2) = m := by rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring, Δ hu]; omega
            rw [Ξ hv34_m, show d2 3 - d2 4 = u * e34 by dsimp only [d2, e34]; rw [hd13, hd14]; ring,
              Ψ hu]
            have h1 : (u : ZMod 7) * r7 m (d1 1 - d1 2) = 1 := by
              rw [← Ψ hu, show u * (d1 1 - d1 2) = d2 1 - d2 2 by ring,
                ← Ξ hv1, hq12]
            rcases hre23 with h | h
            · left; rw [← h, h1]
            · right; have hneg : (u : ZMod 7) * r7 m e34 = -1 := by
                have : r7 m e34 = -r7 m (d1 1 - d1 2) := by rw [h, neg_neg]
                rw [this, mul_neg, h1]
              rw [hneg]; decide
          set s2 : ℤ := if q m (d2 3 - d2 4) = 1 then d2 4 else d2 3
          have hvs2 : 1 ≤ ψ m (2 * d2 2 - s2) := by
            dsimp only [s2]; split_ifs
            · exact hv24_pos
            · exact hv23_pos
          have hnot4 : M m ∣ 2 * d2 2 - s2 →
              q m (2 * d2 2 - s2) ∉ ({4} : Finset (ZMod 7)) ∨
              q m (2 * d2 2 - s2) - 1 ∉ ({4} : Finset (ZMod 7)) := by
            intro _
            have hfin : ∀ z : ZMod 7, z ∉ ({4} : Finset (ZMod 7)) ∨ z - 1 ∉ ({4} : Finset (ZMod 7)) := by decide
            exact hfin _
          obtain ⟨v, hv, hvfix, hv_ok⟩ := η4 hm hnd2' hvs2 {4} ⟨4, by decide⟩ hnot4
          apply τ hv
          have hne4 : 2 * q m (v * d2 2) - q m (v * s2) ≠ 4 := fun h => hv_ok (by simp [h])
          obtain ⟨k, hk1, hk2⟩ := τ7 (q m (v * d2 2)) (q m (v * s2)) hne4
          apply υ (by omega : 1 ≤ m)
            (α3 (κ hv) (κ hu)) c_vec
            (fun i => by push_cast; rw [hmod2 i]; ring)
          have hq34v : q m (v * d2 3) - q m (v * d2 4) = q m (d2 3 - d2 4) := by
            have hMv : M m ∣ v * d2 3 - v * d2 4 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM34 v
            rw [β0 hMv, ← mul_sub, ← Γ, hvfix _ hM34, Γ]
          have h3_in : (q m (v * d2 3) - q m (v * s2)).val < 2 := by
            dsimp only [s2]; split_ifs with h1
            · rw [hq34v, h1]; decide
            · rw [sub_self]; decide
          have h4_in : (q m (v * d2 4) - q m (v * s2)).val < 2 := by
            dsimp only [s2]; split_ifs with h1
            · rw [sub_self]; decide
            · have h6 : q m (d2 3 - d2 4) = 6 := hq34.resolve_left h1
              have : q m (v * d2 4) - q m (v * d2 3) = -6 := by linear_combination -hq34v - h6
              rw [this]; decide
          refine ⟨k, fun i => ?_⟩
          fin_cases i
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 0)
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 1)
          · simpa [c_vec] using hk1 _ (hA1_arc4 v hvfix 2)
          · simpa [c_vec] using hk2 _ h3_in
          · simpa [c_vec] using hk2 _ h4_in

private lemma ρ4 (q2 q4 : ZMod 7) (h34 : 2 * q4 - q2 ≠ 3 ∧ 2 * q4 - q2 ≠ 4) :
    ∃ k : ZMod 7,
      (q2 + k ≠ 0 ∧ q2 + k ≠ 6) ∧ (q2 + 1 + k ≠ 0 ∧ q2 + 1 + k ≠ 6) ∧
      (q2 + 2 + k ≠ 0 ∧ q2 + 2 + k ≠ 6) ∧
      (q4 + k * 4 ≠ 0 ∧ q4 + k * 4 ≠ 6) ∧ (q4 + 4 + k * 4 ≠ 0 ∧ q4 + 4 + k * 4 ≠ 6) := by
  revert h34; fin_cases q2 <;> fin_cases q4 <;> decide

private lemma ο1 (q2 q4 : ZMod 7) (h1 : 2 * q4 - q2 = 1) :
    ∃ k : ZMod 7,
      (q2 + k ≠ 0 ∧ q2 + k ≠ 6) ∧ (q2 + 2 + k ≠ 0 ∧ q2 + 2 + k ≠ 6) ∧
      (q2 + 4 + k ≠ 0 ∧ q2 + 4 + k ≠ 6) ∧
      (q4 + k * 4 ≠ 0 ∧ q4 + k * 4 ≠ 6) ∧ (q4 + 1 + k * 4 ≠ 0 ∧ q4 + 1 + k * 4 ≠ 6) := by
  revert q2 q4 h1; decide

/-- Section 6.5: `|A_1| = 3, |A_4| = 2` (`d 0..2` ≡ 1, `d 3..4` ≡ 4 mod 7). -/
lemma Γ5 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod1 : ∀ i : Fin 3, (d (i.castLE (by decide)) : ZMod 7) = 1)
    (hmod3 : (d 3 : ZMod 7) = 4)
    (hmod4 : (d 4 : ZMod 7) = 4)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    γ1 m d := by
  let c_vec : Fin 5 → ZMod 7 := ![1, 1, 1, 4, 4]
  set e45 := d 3 - d 4
  have he45_le : ψ m e45 ≤ m := (β6 m e45).mpr (hdist 3 4 (by decide))
  have he45_pos : 1 ≤ ψ m e45 := β1 (by omega) (by
    dsimp only [e45]; push_cast; rw [hmod3, hmod4, sub_self])
  let b3 : Fin 3 → ℤ := fun a => d (a.castLE (by decide))
  have hb3_dist : ∀ a b : Fin 3, a ≠ b → ¬ N m ∣ b3 a - b3 b := fun a b hab =>
    hdist _ _ (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h)))
  -- Pick `s = 3 * r7 e45` if all pairwise valuations in `A_1` equal `m`, else `s = r7 e45`!
  classical
  let s : ZMod 7 :=
    if ∀ a b : Fin 3, a ≠ b → ψ m (b3 a - b3 b) = m then 3 * r7 m e45 else r7 m e45
  have hs : s ≠ 0 := by
    dsimp only [s]; split_ifs
    · exact α3 (by decide) (δ6 he45_le)
    · exact δ6 he45_le
  obtain ⟨p3, hcase⟩ := ψ4 hb3_dist s hs
  let p5 : Fin 5 ≃ Fin 5 := α0 p3
  apply α6 p5
  set d1 : Fin 5 → ℤ := d ∘ p5
  have hmod1' : ∀ i : Fin 5, (d1 i : ZMod 7) = c_vec i := by
    intro i; fin_cases i
    · change (d (α0 p3 ((0 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [β8]; exact hmod1 (p3 0)
    · change (d (α0 p3 ((1 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [β8]; exact hmod1 (p3 1)
    · change (d (α0 p3 ((2 : Fin 3).castLE (by decide))) : ZMod 7) = 1
      rw [β8]; exact hmod1 (p3 2)
    · change (d (α0 p3 3) : ZMod 7) = 4; rw [θ5]; exact hmod3
    · change (d (α0 p3 4) : ZMod 7) = 4; rw [θ6]; exact hmod4
  have hdist1 : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d1 i - d1 j :=
    fun i j hij => hdist (p5 i) (p5 j) (fun h => hij (p5.injective h))
  have hd10 : d1 0 = b3 (p3 0) := by
    change d (α0 p3 ((0 : Fin 3).castLE (by decide))) = _; rw [β8]
  have hd11 : d1 1 = b3 (p3 1) := by
    change d (α0 p3 ((1 : Fin 3).castLE (by decide))) = _; rw [β8]
  have hd12 : d1 2 = b3 (p3 2) := by
    change d (α0 p3 ((2 : Fin 3).castLE (by decide))) = _; rw [β8]
  have hd13 : d1 3 = d 3 := by change d (α0 p3 3) = _; rw [θ5]
  have hd14 : d1 4 = d 4 := by change d (α0 p3 4) = _; rw [θ6]
  have hv13_le : ψ m (d1 0 - d1 2) ≤ m := (β6 m _).mpr (hdist1 0 2 (by decide))
  have hv23_le : ψ m (d1 1 - d1 2) ≤ m := (β6 m _).mpr (hdist1 1 2 (by decide))
  -- Helper: `InClosedArc` len 2 on `A_1` AND len 2 on `A_4` closes via `zmod7_rot_3_0_3`!
  have hclose_303 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t1 t4 : ℤ,
      β m t1 (u * d1 0) 2 → β m t1 (u * d1 1) 2 → β m t1 (u * d1 2) 2 →
      β m t4 (u * d1 3) 2 → β m t4 (u * d1 4) 2 → γ1 m d1 := by
    intro u hu t1 t4 h0 h1 h2 h3 h4
    apply τ hu
    obtain ⟨k, hk1, hk4⟩ := κ4 (q m t1) (q m t4)
    apply υ (by omega : 1 ≤ m) (κ hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (η (by decide) h0)
    · simpa [c_vec] using hk1 _ (η (by decide) h1)
    · simpa [c_vec] using hk1 _ (η (by decide) h2)
    · simpa [c_vec] using hk4 _ (η (by decide) h3)
    · simpa [c_vec] using hk4 _ (η (by decide) h4)
  -- Helper: `InClosedArc` len 3 on `A_1` AND len 1 on `A_4` closes via `zmod7_rot_4_0_2`!
  have hclose_402 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t1 t4 : ℤ,
      β m t1 (u * d1 0) 3 → β m t1 (u * d1 1) 3 → β m t1 (u * d1 2) 3 →
      β m t4 (u * d1 3) 1 → β m t4 (u * d1 4) 1 → γ1 m d1 := by
    intro u hu t1 t4 h0 h1 h2 h3 h4
    apply τ hu
    obtain ⟨k, hk1, hk4⟩ := τ6 (q m t1) (q m t4)
    apply υ (by omega : 1 ≤ m) (κ hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (η (by decide) h0)
    · simpa [c_vec] using hk1 _ (η (by decide) h1)
    · simpa [c_vec] using hk1 _ (η (by decide) h2)
    · simpa [c_vec] using hk4 _ (η (by decide) h3)
    · simpa [c_vec] using hk4 _ (η (by decide) h4)
  -- Helper: `InClosedArc` len 1 on `A_1` closes ALL of `case_3_0_2` via `{1, 2, 3}` scaling!
  have hclose_of_arc1 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t : ℤ,
      β m t (u * d1 0) 1 → β m t (u * d1 1) 1 → β m t (u * d1 2) 1 →
      γ1 m d1 := by
    intro u hu t h0 h1 h2
    have hM := α8 m; have hN := η1 m; have hNpos := κ2 m
    set δ1 := (u * d1 3 - u * d1 4) % N m
    set δ2 := (u * d1 4 - u * d1 3) % N m
    have hδ10 : 0 ≤ δ1 := Int.emod_nonneg _ (γ2 m)
    have hδ20 : 0 ≤ δ2 := Int.emod_nonneg _ (γ2 m)
    have hδ1lt : δ1 < N m := Int.emod_lt_of_pos _ hNpos
    have hδ2lt : δ2 < N m := Int.emod_lt_of_pos _ hNpos
    have hsum : δ1 + δ2 = N m ∨ (δ1 = 0 ∧ δ2 = 0) := by
      by_cases h0' : δ1 = 0
      · right; refine ⟨h0', ?_⟩
        have hNd : N m ∣ u * d1 3 - u * d1 4 := Int.dvd_of_emod_eq_zero h0'
        have hNd' : N m ∣ u * d1 4 - u * d1 3 := by
          rw [show u * d1 4 - u * d1 3 = -(u * d1 3 - u * d1 4) by ring]; exact dvd_neg.mpr hNd
        exact Int.emod_eq_zero_of_dvd hNd'
      · left
        have hd : u * d1 4 - u * d1 3 = (N m - δ1) + N m * (-((u * d1 3 - u * d1 4) / N m) - 1) := by
          linarith [Int.emod_add_mul_ediv (u * d1 3 - u * d1 4) (N m)]
        have h2eq : δ2 = N m - δ1 := by
          dsimp only [δ2]; rw [hd, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    -- Pick `a, b ∈ {3, 4}` with `δ := (u * d1 a - u * d1 b) % N m ≤ N m / 2` (i.e. `2 * δ ≤ 7 * M m`)!
    have hpick : ∀ x y : ℤ, (x = u * d1 3 ∧ y = u * d1 4 ∨ x = u * d1 4 ∧ y = u * d1 3) →
        2 * ((x - y) % N m) ≤ 7 * M m → γ1 m d1 := by
      intro x y hxy hle_half
      set δ := (x - y) % N m
      have hδ0 : 0 ≤ δ := Int.emod_nonneg _ (γ2 m)
      have hxy_arc : ∀ (c : ℤ) (hc : ¬ (7 : ℤ) ∣ c) (L1 L4 : ℕ),
          (L1 = 2 ∧ L4 = 2 ∨ L1 = 3 ∧ L4 = 1) →
          β m (c * t) (c * (u * d1 0)) L1 →
          β m (c * t) (c * (u * d1 1)) L1 →
          β m (c * t) (c * (u * d1 2)) L1 →
          (β m (c * y) (c * x) L4 ∨ β m (c * x) (c * y) L4) →
          γ1 m d1 := by
        intro c hc L1 L4 hL ha0 ha1 ha2 h4
        have hself : ∀ z : ℤ, β m z z L4 := fun z => by
          unfold β; simp only [sub_self, Int.zero_emod]; positivity
        rcases hL with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases h4 with h4 | h4
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hclose_303 (c * u) (ν hc hu) (c * t) (c * (u * d1 4))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using h4) (by simpa [mul_assoc] using hself _)
            · exact hclose_303 (c * u) (ν hc hu) (c * t) (c * (u * d1 3))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using hself _) (by simpa [mul_assoc] using h4)
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hclose_303 (c * u) (ν hc hu) (c * t) (c * (u * d1 3))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using hself _) (by simpa [mul_assoc] using h4)
            · exact hclose_303 (c * u) (ν hc hu) (c * t) (c * (u * d1 4))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using h4) (by simpa [mul_assoc] using hself _)
        · rcases h4 with h4 | h4
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hclose_402 (c * u) (ν hc hu) (c * t) (c * (u * d1 4))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using h4) (by simpa [mul_assoc] using hself _)
            · exact hclose_402 (c * u) (ν hc hu) (c * t) (c * (u * d1 3))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using hself _) (by simpa [mul_assoc] using h4)
          · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hclose_402 (c * u) (ν hc hu) (c * t) (c * (u * d1 3))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using hself _) (by simpa [mul_assoc] using h4)
            · exact hclose_402 (c * u) (ν hc hu) (c * t) (c * (u * d1 4))
                (by simpa [mul_assoc] using ha0) (by simpa [mul_assoc] using ha1)
                (by simpa [mul_assoc] using ha2) (by simpa [mul_assoc] using h4) (by simpa [mul_assoc] using hself _)
      by_cases h1' : δ ≤ 2 * M m
      · refine hxy_arc 1 (by decide) 2 2 (Or.inl ⟨rfl, rfl⟩) ?_ ?_ ?_ (Or.inl ?_)
        · unfold β at h0 ⊢; simp only [one_mul, Nat.cast_one, Nat.cast_ofNat] at h0 ⊢; linarith
        · unfold β at h1 ⊢; simp only [one_mul, Nat.cast_one, Nat.cast_ofNat] at h1 ⊢; linarith
        · unfold β at h2 ⊢; simp only [one_mul, Nat.cast_one, Nat.cast_ofNat] at h2 ⊢; linarith
        · unfold β; simp only [one_mul, Nat.cast_ofNat]; exact h1'
      · by_cases h2' : 2 * δ ≤ 5 * M m
        · -- Multiply by `3`: `6*M < 3*δ ≤ 7.5*M`, so `3*x - 3*y ≡ 3*δ (mod 7*M)` is within `M` of `0`!
          refine hxy_arc 3 (by decide) 3 1 (Or.inr ⟨rfl, rfl⟩)
            (β5 (k := 3) (L := 1) (by decide) h0)
            (β5 (k := 3) (L := 1) (by decide) h1)
            (β5 (k := 3) (L := 1) (by decide) h2) ?_
          by_cases h3δ : 3 * δ ≤ 7 * M m
          · right; unfold β
            have hmod : (3 * y - 3 * x) % N m = (N m - 3 * δ) % N m := by
              have hsub : 3 * y - 3 * x = -(3 * (x - y)) := by ring
              rw [hsub]
              have hd : -(3 * (x - y)) = (N m - 3 * δ) + N m * (-(3 * ((x - y) / N m)) - 1) := by
                linarith [Int.emod_add_mul_ediv (x - y) (N m)]
              rw [hd, Int.add_mul_emod_self_left]
            rw [hmod, Int.emod_eq_of_lt (by linarith) (by linarith)]
            simp only [Nat.cast_one, one_mul]; linarith
          · left; unfold β
            have hmod : (3 * x - 3 * y) % N m = (3 * δ - N m) % N m := by
              have hd : 3 * x - 3 * y = (3 * δ - N m) + N m * (3 * ((x - y) / N m) + 1) := by
                linarith [Int.emod_add_mul_ediv (x - y) (N m)]
              rw [hd, Int.add_mul_emod_self_left]
            rw [hmod, Int.emod_eq_of_lt (by linarith) (by linarith)]
            simp only [Nat.cast_one, one_mul]; linarith
        · -- Multiply by `2`: `5*M < 2*δ ≤ 7*M`, so `0 ≤ 7*M - 2*δ < 2*M`!
          refine hxy_arc 2 (by decide) 2 2 (Or.inl ⟨rfl, rfl⟩)
            (β5 (k := 2) (L := 1) (by decide) h0)
            (β5 (k := 2) (L := 1) (by decide) h1)
            (β5 (k := 2) (L := 1) (by decide) h2) (Or.inr ?_)
          unfold β
          have hmod : (2 * y - 2 * x) % N m = (N m - 2 * δ) % N m := by
            have hd : 2 * y - 2 * x = (N m - 2 * δ) + N m * (-(2 * ((x - y) / N m)) - 1) := by
              linarith [Int.emod_add_mul_ediv (x - y) (N m)]
            rw [hd, Int.add_mul_emod_self_left]
          rw [hmod, Int.emod_eq_of_lt (by linarith) (by linarith)]
          simp only [Nat.cast_ofNat]; linarith
    by_cases hle : 2 * δ1 ≤ 7 * M m
    · exact hpick (u * d1 3) (u * d1 4) (Or.inl ⟨rfl, rfl⟩) hle
    · exact hpick (u * d1 4) (u * d1 3) (Or.inr ⟨rfl, rfl⟩) (by rcases hsum with h | ⟨h1', h2'⟩ <;> linarith)
  -- Helper: given `InClosedArc m t4 (u * d1 3) 2 ∧ InClosedArc m t4 (u * d1 4) 2` from `q(u*(d1 3 - d1 4)) ∈ {0,1,5,6}`
  have harc4_of_q : ∀ (u : ℤ),
      (q m (u * (d1 3 - d1 4)) = 0 ∨ q m (u * (d1 3 - d1 4)) = 1 ∨
       q m (u * (d1 3 - d1 4)) = 5 ∨ q m (u * (d1 3 - d1 4)) = 6) →
      ∃ t4 : ℤ, β m t4 (u * d1 3) 2 ∧ β m t4 (u * d1 4) 2 := by
    intro u hq
    have hq' : q m (u * d1 3 - u * d1 4) = 0 ∨ q m (u * d1 3 - u * d1 4) = 1 ∨
        q m (u * d1 3 - u * d1 4) = 5 ∨ q m (u * d1 3 - u * d1 4) = 6 := by
      rwa [← mul_sub]
    rcases β2 hq' with h | h
    · exact ⟨u * d1 4, h, by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [α8 m]⟩
    · exact ⟨u * d1 3, by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [α8 m], h⟩
  rw [← hd10, ← hd11, ← hd12] at hcase
  rcases hcase with hdiff | ⟨hveq, hr2⟩ | ⟨hveq, hr3, hrs⟩
  · obtain ⟨u, hu, t, _, h0, h1, h2⟩ := η8 hv13_le hdiff
    exact hclose_of_arc1 u hu t h0 h1 h2
  · set h := ψ m (d1 1 - d1 2)
    by_cases hlt : h < m
    · obtain ⟨u, hu, t, _, h1, h0, h2⟩ := θ9 hlt rfl hveq hr2
      exact hclose_of_arc1 u hu t h0 h1 h2
    · -- Branch 2b: `h = m`, ratio 2 (`e23 = M, e13 = 2*M`)!
      have heq_m : h = m := by omega
      obtain ⟨u, hu, hqu⟩ := α5 heq_m (by decide : (1 : ZMod 7) ≠ 0)
      apply τ hu
      set d2 : Fin 5 → ℤ := fun i => u * d1 i
      have hM1 : M m ∣ d2 1 - d2 2 := by
        rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hM0 : M m ∣ d2 0 - d2 2 := by
        rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring]
        exact dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hq12 : q m (d2 1 - d2 2) = 1 := by simpa [d2, mul_sub] using hqu
      have hq02 : q m (d2 0 - d2 2) = 2 := by
        have hv0 : ψ m (d2 0 - d2 2) = m := by rw [show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, Δ hu]; omega
        have hv1 : ψ m (d2 1 - d2 2) = m := by rw [show d2 1 - d2 2 = u * (d1 1 - d1 2) by ring, Δ hu]; omega
        rw [Ξ hv0, show d2 0 - d2 2 = u * (d1 0 - d1 2) by ring, Ψ hu, hr2,
          mul_left_comm, ← Ψ hu, show u * (d1 1 - d1 2) = d2 1 - d2 2 by ring,
          ← Ξ hv1, hq12]
        decide
      have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
        intro i; dsimp only [d2]; push_cast; rw [hmod1' i]
      have hA1_arc2 : ∀ v : ℤ, (∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m) →
          β m (v * d2 2) (v * d2 0) 2 ∧ β m (v * d2 2) (v * d2 1) 2 ∧
          β m (v * d2 2) (v * d2 2) 2 := by
        intro v hvfix
        refine ⟨?_, ?_, ?_⟩
        · unfold β; rw [← mul_sub, hvfix _ hM0]
          have hmod := γ3 m (d2 0 - d2 2)
          have hqn : β3 m (d2 0 - d2 2) = 2 := by rw [← γ7, hq02]; rfl
          have hfr : ρ m (d2 0 - d2 2) = 0 := (α9 m _).mpr hM0
          rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
        · unfold β; rw [← mul_sub, hvfix _ hM1]
          have hmod := γ3 m (d2 1 - d2 2)
          have hqn : β3 m (d2 1 - d2 2) = 1 := by rw [← γ7, hq12]; rfl
          have hfr : ρ m (d2 1 - d2 2) = 0 := (α9 m _).mpr hM1
          rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp only [Nat.cast_ofNat]; linarith [α8 m]
        · unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [α8 m]
      by_cases hlt45 : ψ m (d2 3 - d2 4) < m
      · obtain ⟨k1, hk1⟩ := Θ hlt45 rfl 0
        set v := ε m (ψ m (d2 3 - d2 4)) k1
        have hv : ¬ (7 : ℤ) ∣ v := θ hlt45 k1
        have hv1 : 1 ≤ ψ m (d2 3 - d2 4) := by
          rw [show d2 3 - d2 4 = u * e45 by dsimp only [d2, e45]; rw [hd13, hd14]; ring, Δ hu]
          exact he45_pos
        have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
          ξ hlt45 k1 (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
        obtain ⟨ha0, ha1, ha2⟩ := hA1_arc2 v hvfix
        obtain ⟨t4, ht3, ht4⟩ := harc4_of_q (v * u) (Or.inl (by
          rw [show v * u * (d1 3 - d1 4) = v * (d2 3 - d2 4) by dsimp only [d2]; ring]; exact hk1))
        obtain ⟨k, hk_a1, hk_a4⟩ := κ4 (q m (v * d2 2)) (q m t4)
        apply τ hv
        apply υ (by omega : 1 ≤ m)
          (α3 (κ hv) (κ hu)) c_vec
          (fun i => by push_cast; rw [hmod2 i]; ring)
        refine ⟨k, fun i => ?_⟩
        fin_cases i
        · simpa [c_vec] using hk_a1 _ (η (by decide) ha0)
        · simpa [c_vec] using hk_a1 _ (η (by decide) ha1)
        · simpa [c_vec] using hk_a1 _ (η (by decide) ha2)
        · simpa [c_vec, d2, mul_assoc] using hk_a4 _ (η (by decide) ht3)
        · simpa [c_vec, d2, mul_assoc] using hk_a4 _ (η (by decide) ht4)
      · -- `M m ∣ d2 3 - d2 4`!
        have hM45 : M m ∣ d2 3 - d2 4 := γ (m := m) (by omega)
        by_cases hq_arc : q m (d2 3 - d2 4) = 0 ∨ q m (d2 3 - d2 4) = 1 ∨
            q m (d2 3 - d2 4) = 2 ∨ q m (d2 3 - d2 4) = 5 ∨ q m (d2 3 - d2 4) = 6
        · -- `q(d2 3 - d2 4) ∈ {0, 1, 2, 5, 6}` -> `InClosedArc` len 2 on `A_4`!
          have h4_arc : ∃ t4 : ℤ, β m t4 (d2 3) 2 ∧ β m t4 (d2 4) 2 := by
            by_cases h2' : q m (d2 3 - d2 4) = 2
            · refine ⟨d2 4, ?_, by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [α8 m]⟩
              unfold β
              have hmod := γ3 m (d2 3 - d2 4)
              have hqn : β3 m (d2 3 - d2 4) = 2 := by rw [← γ7, h2']; rfl
              have hfr : ρ m (d2 3 - d2 4) = 0 := (α9 m _).mpr hM45
              rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
            · obtain ⟨t4, ht3, ht4⟩ := harc4_of_q u (by
                have : u * (d1 3 - d1 4) = d2 3 - d2 4 := by dsimp only [d2]; ring
                rw [this]
                rcases hq_arc with h | h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact absurd h h2'
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr h)))
              exact ⟨t4, ht3, ht4⟩
          obtain ⟨t4, ht3, ht4⟩ := h4_arc
          obtain ⟨ha0, ha1, ha2⟩ := hA1_arc2 1 (fun z _ => by simp)
          obtain ⟨k, hk_a1, hk_a4⟩ := κ4 (q m (d2 2)) (q m t4)
          apply υ (by omega : 1 ≤ m) (κ hu) c_vec hmod2
          refine ⟨k, fun i => ?_⟩
          fin_cases i
          · simpa [c_vec] using hk_a1 _ (η (by decide) (by simpa using ha0))
          · simpa [c_vec] using hk_a1 _ (η (by decide) (by simpa using ha1))
          · simpa [c_vec] using hk_a1 _ (η (by decide) (by simpa using ha2))
          · simpa [c_vec] using hk_a4 _ (η (by decide) ht3)
          · simpa [c_vec] using hk_a4 _ (η (by decide) ht4)
        · -- `q(d2 3 - d2 4) ∈ {3, 4}`! Swap `3, 4` if `= 3` so `q(d3 - d4) = 4`!
          have h34 : q m (d2 3 - d2 4) = 3 ∨ q m (d2 3 - d2 4) = 4 := by
            have hfin : ∀ z : ZMod 7, ¬ (z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 5 ∨ z = 6) → z = 3 ∨ z = 4 := by decide
            exact hfin _ hq_arc
          let pswap : Fin 5 ≃ Fin 5 := if q m (d2 3 - d2 4) = 4 then Equiv.refl _ else Equiv.swap 3 4
          apply α6 pswap
          set d3 : Fin 5 → ℤ := d2 ∘ pswap
          have hd3_0 : d3 0 = d2 0 := by dsimp only [d3, pswap]; split_ifs <;> rfl
          have hd3_1 : d3 1 = d2 1 := by dsimp only [d3, pswap]; split_ifs <;> rfl
          have hd3_2 : d3 2 = d2 2 := by dsimp only [d3, pswap]; split_ifs <;> rfl
          have hM3_0 : M m ∣ d3 0 - d3 2 := by rw [hd3_0, hd3_2]; exact hM0
          have hM3_1 : M m ∣ d3 1 - d3 2 := by rw [hd3_1, hd3_2]; exact hM1
          have hq3_0 : q m (d3 0 - d3 2) = 2 := by rw [hd3_0, hd3_2]; exact hq02
          have hq3_1 : q m (d3 1 - d3 2) = 1 := by rw [hd3_1, hd3_2]; exact hq12
          have hM3_45 : M m ∣ d3 3 - d3 4 := by
            dsimp only [d3, pswap]; split_ifs
            · exact hM45
            · change M m ∣ d2 4 - d2 3; rw [show d2 4 - d2 3 = -(d2 3 - d2 4) by ring]; exact dvd_neg.mpr hM45
          have hq3_45 : q m (d3 3 - d3 4) = 4 := by
            dsimp only [d3, pswap]; split_ifs with h4'
            · exact h4'
            · change q m (d2 4 - d2 3) = 4
              rw [show d2 4 - d2 3 = -(d2 3 - d2 4) by ring, ψ2 m hM45, h34.resolve_right h4']; decide
          have hmod3 : ∀ i : Fin 5, (d3 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
            intro i; dsimp only [d3, pswap]; split_ifs
            · exact hmod2 i
            · fin_cases i <;> simp [hmod2, c_vec, Equiv.swap_apply_def]
          have hnd3_4 : ¬ (7 : ℤ) ∣ d3 4 := fun hd => by
            have h0 : (d3 4 : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
            rw [hmod3 4] at h0; simp [c_vec] at h0
            exact α3 (κ hu) (by decide : (4 : ZMod 7) ≠ 0) h0
          have hv42 : 1 ≤ ψ m (2 * d3 4 - d3 2) := β1 (by omega) (by
            push_cast; rw [hmod3 4, hmod3 2]; simp [c_vec]; ring_nf
            have h7 : (7 : ZMod 7) = 0 := by decide
            rw [h7, mul_zero])
          by_cases hbad : M m ∣ 2 * d3 4 - d3 2 ∧ q m (2 * d3 4 - d3 2) = 4
          · -- Multiply all 5 by `2`, apply `lem_m2_dvd ... 0`, close with `zmod7_rot_302_double`!
            apply τ (u := 2) (by decide)
            have hMbad2 : M m ∣ 2 * (2 * d3 4) - 2 * d3 2 := by
              rw [show 2 * (2 * d3 4) - 2 * d3 2 = 2 * (2 * d3 4 - d3 2) by ring]
              exact dvd_mul_of_dvd_right hbad.1 2
            have hqbad2 : q m (2 * (2 * d3 4) - 2 * d3 2) = 1 := by
              rw [show 2 * (2 * d3 4) - 2 * d3 2 = 2 * (2 * d3 4 - d3 2) by ring,
                η2 m 2 hbad.1, hbad.2]; decide
            obtain ⟨k1, hk1⟩ := θ4 hm (ν (by decide) hnd3_4) hMbad2 0 (Or.inl rfl)
            set v := ε m 1 k1
            have hv : ¬ (7 : ℤ) ∣ v := θ (by omega) k1
            have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
              ξ (by omega) k1 (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)
            apply τ hv
            have hq_242 : 2 * q m (v * (2 * d3 4)) - q m (v * (2 * d3 2)) = 1 := by
              rw [hk1, hqbad2, sub_zero]
            obtain ⟨k, h2', h1', h0', h4', h3'⟩ :=
              ο1 (q m (v * (2 * d3 2))) (q m (v * (2 * d3 4))) hq_242
            apply υ (by omega : 1 ≤ m)
              (α3 (α3 (κ hv) (by decide : (2 : ZMod 7) ≠ 0))
                (κ hu)) c_vec
              (fun i => by change ((v * (2 * d3 i) : ℤ) : ZMod 7) = _; push_cast; rw [hmod3 i]; ring)
            have hdiff_2v : ∀ x y : ℤ, M m ∣ x - y →
                q m (v * (2 * x)) = q m (v * (2 * y)) + 2 * q m (x - y) := by
              intro x y hMxy
              have hM2 : M m ∣ 2 * (x - y) := dvd_mul_of_dvd_right hMxy 2
              have hMv : M m ∣ v * (2 * x) - v * (2 * y) := by
                rw [show v * (2 * x) - v * (2 * y) = v * (2 * (x - y)) by ring]; exact dvd_mul_of_dvd_right hM2 v
              have hsub := β0 hMv
              rw [show v * (2 * x) - v * (2 * y) = v * (2 * (x - y)) by ring,
                ← Γ m (v * (2 * (x - y))), hvfix _ hM2, Γ, η2 m 2 hMxy] at hsub
              linear_combination hsub
            have hq0v : q m (v * (2 * d3 0)) = q m (v * (2 * d3 2)) + 4 := by
              rw [hdiff_2v _ _ hM3_0, hq3_0]; ring
            have hq1v : q m (v * (2 * d3 1)) = q m (v * (2 * d3 2)) + 2 := by
              rw [hdiff_2v _ _ hM3_1, hq3_1]; ring
            have hq3v : q m (v * (2 * d3 3)) = q m (v * (2 * d3 4)) + 1 := by
              rw [hdiff_2v _ _ hM3_45, hq3_45]
              have : (2 : ZMod 7) * 4 = 1 := by decide
              rw [this]
            refine ⟨k, fun i => ?_⟩
            fin_cases i
            · simpa [c_vec, hq0v] using h0'
            · simpa [c_vec, hq1v] using h1'
            · simpa [c_vec] using h2'
            · simpa [c_vec, hq3v] using h3'
            · simpa [c_vec] using h4'
          · -- `lem_m2_avoid` avoids `{3, 4}` -> `zmod7_rot_302_gap4`!
            have hnot : M m ∣ 2 * d3 4 - d3 2 →
                q m (2 * d3 4 - d3 2) ∉ ({3, 4} : Finset (ZMod 7)) ∨
                q m (2 * d3 4 - d3 2) - 1 ∉ ({3, 4} : Finset (ZMod 7)) := by
              intro hM; have hne : q m (2 * d3 4 - d3 2) ≠ 4 := fun h4' => hbad ⟨hM, h4'⟩
              have hfin : ∀ z : ZMod 7, z ≠ 4 →
                  z ∉ ({3, 4} : Finset (ZMod 7)) ∨ z - 1 ∉ ({3, 4} : Finset (ZMod 7)) := by decide
              exact hfin _ hne
            obtain ⟨v, hv, hvfix, hv_ok⟩ := η4 hm hnd3_4 hv42 {3, 4} ⟨3, by decide⟩ hnot
            apply τ hv
            have hne3 : 2 * q m (v * d3 4) - q m (v * d3 2) ≠ 3 := fun h => hv_ok (by simp [h])
            have hne4 : 2 * q m (v * d3 4) - q m (v * d3 2) ≠ 4 := fun h => hv_ok (by simp [h])
            obtain ⟨k, h2', h1', h0', h4', h3'⟩ :=
              ρ4 (q m (v * d3 2)) (q m (v * d3 4)) ⟨hne3, hne4⟩
            apply υ (by omega : 1 ≤ m)
              (α3 (κ hv) (κ hu)) c_vec
              (fun i => by push_cast; rw [hmod3 i]; ring)
            have hdiff_v : ∀ x y : ℤ, M m ∣ x - y →
                q m (v * x) = q m (v * y) + q m (x - y) := by
              intro x y hMxy
              have hMv : M m ∣ v * x - v * y := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hMxy v
              have hsub := β0 hMv
              rw [← mul_sub, ← Γ m (v * (x - y)), hvfix _ hMxy, Γ] at hsub
              linear_combination hsub
            have hq0v : q m (v * d3 0) = q m (v * d3 2) + 2 := by rw [hdiff_v _ _ hM3_0, hq3_0]
            have hq1v : q m (v * d3 1) = q m (v * d3 2) + 1 := by rw [hdiff_v _ _ hM3_1, hq3_1]
            have hq3v : q m (v * d3 3) = q m (v * d3 4) + 4 := by rw [hdiff_v _ _ hM3_45, hq3_45]
            refine ⟨k, fun i => ?_⟩
            fin_cases i
            · simpa [c_vec, hq0v] using h0'
            · simpa [c_vec, hq1v] using h1'
            · simpa [c_vec] using h2'
            · simpa [c_vec, hq3v] using h3'
            · simpa [c_vec] using h4'
  · -- Branch 3: `v7(d1 0 - d1 2) = v7(d1 1 - d1 2) = h`, `r7(d1 0 - d1 2) = 3 * r7(d1 1 - d1 2)`
    set h := ψ m (d1 1 - d1 2)
    by_cases hlt : h < m
    · -- Branch 3a: `h < m`, so `¬ ∀ a b, a ≠ b → v7(b3 a - b3 b) = m`, hence `s = r7 m e45`!
      have hs_eq : s = r7 m e45 := by
        dsimp only [s]; rw [if_neg]
        intro hall
        have h1 := hall (p3 1) (p3 2) (fun h' => absurd (p3.injective h') (by decide))
        rw [← hd11, ← hd12] at h1; omega
      rw [hs_eq] at hrs
      by_cases hlt_e : ψ m e45 < h
      · -- `v7 e45 < h < m`: `lem_b3_ratio3`, then `lamLevel m (v7 e45)` sets `q(e45) = 0`!
        obtain ⟨k1, _, t1, ha1, ha0, ha2⟩ := ε9 hlt rfl hveq hr3
        set u1 := ε m h k1
        have hu1 : ¬ (7 : ℤ) ∣ u1 := θ hlt k1
        have hve1 : ψ m (u1 * e45) = ψ m e45 := Δ hu1
        obtain ⟨k2, hk2⟩ := Θ (by omega : ψ m e45 < m) hve1 0
        set u2 := ε m (ψ m e45) k2
        have hu2 : ¬ (7 : ℤ) ∣ u2 := θ (by omega) k2
        have hfix_sub : ∀ x y : ℤ, (7 : ℤ) ^ h ∣ x - y →
            β m y x 2 → β m (u2 * y) (u2 * x) 2 := by
          intro x y hd harc
          unfold β at harc ⊢
          rw [← mul_sub, ξ (by omega : ψ m e45 < m) k2
            (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega : ψ m e45 + 1 ≤ h)) hd)]
          exact harc
        have hpd : ∀ a b : Fin 3, (7 : ℤ) ^ h ∣ u1 * d1 (a.castLE (by decide)) - u1 * d1 (b.castLE (by decide)) := by
          intro a b; rw [← mul_sub]; apply dvd_mul_of_dvd_right
          have h02 : (7 : ℤ) ^ h ∣ d1 0 - d1 2 := γ (m := m) (by omega)
          have h12 : (7 : ℤ) ^ h ∣ d1 1 - d1 2 := γ (m := m) (by omega)
          have h01 : (7 : ℤ) ^ h ∣ d1 0 - d1 1 := by
            rw [show d1 0 - d1 1 = (d1 0 - d1 2) - (d1 1 - d1 2) by ring]; exact dvd_sub h02 h12
          fin_cases a <;> fin_cases b
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 0; simp
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 1; exact h01
          · change (7 : ℤ) ^ h ∣ d1 0 - d1 2; exact h02
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 0; rw [show d1 1 - d1 0 = -(d1 0 - d1 1) by ring]; exact dvd_neg.mpr h01
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 1; simp
          · change (7 : ℤ) ^ h ∣ d1 1 - d1 2; exact h12
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 0; rw [show d1 2 - d1 0 = -(d1 0 - d1 2) by ring]; exact dvd_neg.mpr h02
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 1; rw [show d1 2 - d1 1 = -(d1 1 - d1 2) by ring]; exact dvd_neg.mpr h12
          · change (7 : ℤ) ^ h ∣ d1 2 - d1 2; simp
        have hpair : ∀ x y : ℤ, β m t1 x 2 → β m t1 y 2 →
            β m y x 2 ∨ β m x y 2 := by
          intro x y hx hy; unfold β at hx hy ⊢; simp only [Nat.cast_ofNat] at hx hy ⊢
          set dx := (x - t1) % N m; set dy := (y - t1) % N m
          have hdx0 : 0 ≤ dx := Int.emod_nonneg _ (γ2 m)
          have hdy0 : 0 ≤ dy := Int.emod_nonneg _ (γ2 m)
          have hN := η1 m; have hM := α8 m
          by_cases hle : dy ≤ dx
          · left; rw [show x - y = (x - t1) - (y - t1) by ring, Int.sub_emod,
              Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
          · right; rw [show y - x = (y - t1) - (x - t1) by ring, Int.sub_emod,
              Int.emod_eq_of_lt (by linarith) (by linarith)]; linarith
        have h01 := (hpair _ _ ha0 ha1).imp (hfix_sub _ _ (hpd 0 1)) (hfix_sub _ _ (hpd 1 0))
        have h02 := (hpair _ _ ha0 ha2).imp (hfix_sub _ _ (hpd 0 2)) (hfix_sub _ _ (hpd 2 0))
        have h12 := (hpair _ _ ha1 ha2).imp (hfix_sub _ _ (hpd 1 2)) (hfix_sub _ _ (hpd 2 1))
        obtain ⟨t2, _, hb0, hb1, hb2⟩ := γ0 (L := 2) (by decide) h01.symm h02.symm h12.symm
        obtain ⟨t4, ht3, ht4⟩ := harc4_of_q (u2 * u1) (Or.inl (by
          rw [show u2 * u1 * (d1 3 - d1 4) = u2 * (u1 * e45) by dsimp only [e45]; rw [hd13, hd14]; ring]; exact hk2))
        exact hclose_303 (u2 * u1) (ν hu2 hu1) t2 t4
          (by simpa [mul_assoc] using hb0) (by simpa [mul_assoc] using hb1)
          (by simpa [mul_assoc] using hb2) ht3 ht4
      · by_cases hgt_e : h < ψ m e45
        · -- `h < v7 e45`: `set_e_zero_or_M e45`, then `lem_b3_ratio3`!
          obtain ⟨u1, hu1, hqu1⟩ := ε2 (m := m) e45
          have hv1' : ψ m (u1 * d1 1 - u1 * d1 2) = h := by rw [← mul_sub, Δ hu1]
          have hv0' : ψ m (u1 * d1 0 - u1 * d1 2) = h := by rw [← mul_sub, Δ hu1]; exact hveq
          have hr3' : r7 m (u1 * d1 0 - u1 * d1 2) = 3 * r7 m (u1 * d1 1 - u1 * d1 2) := by
            rw [← mul_sub, ← mul_sub, Ψ hu1, Ψ hu1, hr3]; ring
          obtain ⟨k2, _, t2, hb1, hb0, hb2⟩ := ε9 hlt hv1' hv0' hr3'
          set u2 := ε m h k2
          have hu2 : ¬ (7 : ℤ) ∣ u2 := θ hlt k2
          have he45_fix : (u2 * (u1 * e45)) % N m = (u1 * e45) % N m :=
            ξ hlt k2
              (dvd_mul_of_dvd_right (γ (m := m) (by omega)) u1)
          have hq45 : q m ((u2 * u1) * (d1 3 - d1 4)) = 0 ∨ q m ((u2 * u1) * (d1 3 - d1 4)) = 1 := by
            rw [show (u2 * u1) * (d1 3 - d1 4) = u2 * (u1 * e45) by dsimp only [e45]; rw [hd13, hd14]; ring,
              ← Γ, he45_fix, Γ]
            rcases hqu1 with h0 | ⟨_, h1⟩
            · left; exact h0
            · right; exact h1
          obtain ⟨t4, ht3, ht4⟩ := harc4_of_q (u2 * u1) (hq45.elim Or.inl (fun h => Or.inr (Or.inl h)))
          exact hclose_303 (u2 * u1) (ν hu2 hu1) t2 t4
            (by simpa [mul_assoc] using hb0) (by simpa [mul_assoc] using hb1)
            (by simpa [mul_assoc] using hb2) ht3 ht4
        · -- `v7 e45 = h < m`: `r7(σ * e45) = r7(d1 0 - d1 2)`, set `f = σ*e45 - (d1 0 - d1 2)`, then `lem_b3_ratio3`!
          have hve_eq : ψ m e45 = h := by omega
          set σ : ℤ := if r7 m (d1 0 - d1 2) = r7 m e45 then 1 else -1
          have hσ_r : r7 m (σ * e45) = r7 m (d1 0 - d1 2) := by
            dsimp only [σ]; split_ifs with h1
            · rw [one_mul, h1]
            · rw [neg_one_mul, θ7]; exact (hrs.resolve_left h1).symm
          set f := σ * e45 - (d1 0 - d1 2)
          have hf_gt : h < ψ m f := by
            have hp1 : (7 : ℤ) ^ h ∣ σ * e45 :=
              dvd_mul_of_dvd_right (γ (m := m) (by omega)) σ
            have hp2 : (7 : ℤ) ^ h ∣ d1 0 - d1 2 := γ (m := m) (by omega)
            have h7div : (7 : ℤ) ∣ (σ * e45) / (7 : ℤ) ^ h - (d1 0 - d1 2) / (7 : ℤ) ^ h := by
              have hcast : (((σ * e45) / (7 : ℤ) ^ h - (d1 0 - d1 2) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = 0 := by
                push_cast
                have hvσ : ψ m (σ * e45) = h := by dsimp only [σ]; split_ifs <;> simp [ξ2, hve_eq]
                have h1 : (((σ * e45) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (σ * e45) := by unfold r7; rw [hvσ]
                have h2 : (((d1 0 - d1 2) / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m (d1 0 - d1 2) := by unfold r7; rw [hveq]
                rw [h1, h2, hσ_r, sub_self]
              exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hcast
            obtain ⟨t, ht⟩ := h7div
            have hpf : (7 : ℤ) ^ (h + 1) ∣ f := by
              refine ⟨t, ?_⟩
              have he1 := (Int.mul_ediv_cancel' hp1).symm
              have he2 := (Int.mul_ediv_cancel' hp2).symm
              rw [pow_succ, mul_assoc, ← ht]; dsimp only [f]; linear_combination he1 - he2
            by_contra hle
            exact α1 (by omega : ψ m f ≤ m) (by omega : ψ m f < h + 1) hpf
          obtain ⟨u1, hu1, hqu1⟩ := ε2 (m := m) f
          have hv1' : ψ m (u1 * d1 1 - u1 * d1 2) = h := by rw [← mul_sub, Δ hu1]
          have hv0' : ψ m (u1 * d1 0 - u1 * d1 2) = h := by rw [← mul_sub, Δ hu1]; exact hveq
          have hr3' : r7 m (u1 * d1 0 - u1 * d1 2) = 3 * r7 m (u1 * d1 1 - u1 * d1 2) := by
            rw [← mul_sub, ← mul_sub, Ψ hu1, Ψ hu1, hr3]; ring
          obtain ⟨k2, hqy_056, t2, hb1, hb0, hb2⟩ := ε9 hlt hv1' hv0' hr3'
          set u2 := ε m h k2
          have hu2 : ¬ (7 : ℤ) ∣ u2 := θ hlt k2
          have hpf1 : (7 : ℤ) ^ (h + 1) ∣ u1 * f :=
            dvd_mul_of_dvd_right (γ (m := m) (by omega)) u1
          have hfixf : (u2 * (u1 * f)) % N m = (u1 * f) % N m := ξ hlt k2 hpf1
          have hqf2 : q m (u2 * (u1 * f)) = 0 ∨ (M m ∣ u2 * (u1 * f) ∧ q m (u2 * (u1 * f)) = 1) := by
            rcases hqu1 with h0 | ⟨hM, h1⟩
            · left; rw [← Γ, hfixf, Γ]; exact h0
            · right; refine ⟨dvd_mul_of_dvd_right hM u2, ?_⟩; rw [← Γ, hfixf, Γ]; exact h1
          have hqσ_e : q m ((u2 * u1) * (σ * e45)) = 0 ∨ q m ((u2 * u1) * (σ * e45)) = 1 ∨
              q m ((u2 * u1) * (σ * e45)) = 5 ∨ q m ((u2 * u1) * (σ * e45)) = 6 := by
            have heq : (u2 * u1) * (σ * e45) = u2 * (u1 * d1 0 - u1 * d1 2) + u2 * (u1 * f) := by
              dsimp only [f]; ring
            rw [heq]
            rcases θ2 (x := u2 * (u1 * d1 0 - u1 * d1 2)) hqf2 with h0' | h1'
            · rw [h0']; rcases hqy_056 with h | h | h
              · left; exact h
              · right; right; left; exact h
              · right; right; right; exact h
            · rw [h1']; rcases hqy_056 with h | h | h <;> rw [h]
              · right; left; decide
              · right; right; right; decide
              · left; decide
          have hqe45 : q m ((u2 * u1) * (d1 3 - d1 4)) = 0 ∨ q m ((u2 * u1) * (d1 3 - d1 4)) = 1 ∨
              q m ((u2 * u1) * (d1 3 - d1 4)) = 5 ∨ q m ((u2 * u1) * (d1 3 - d1 4)) = 6 := by
            rw [show (u2 * u1) * (d1 3 - d1 4) = (u2 * u1) * e45 by dsimp only [e45]; rw [hd13, hd14]]
            dsimp only [σ] at hqσ_e; split_ifs at hqσ_e
            · simpa using hqσ_e
            · have hndM : ¬ M m ∣ (u2 * u1) * e45 := by
                intro hM
                have hvw : ψ m ((u2 * u1) * e45) = h := by rw [Δ (ν hu2 hu1), hve_eq]
                exact α1 (by omega : ψ m ((u2 * u1) * e45) ≤ m) (by omega) hM
              have hneg := η5 m hndM
              rw [show (u2 * u1) * (-1 * e45) = -((u2 * u1) * e45) by ring, hneg] at hqσ_e
              have hfin : ∀ z : ZMod 7, (-z - 1 = 0 ∨ -z - 1 = 1 ∨ -z - 1 = 5 ∨ -z - 1 = 6) →
                  z = 0 ∨ z = 1 ∨ z = 5 ∨ z = 6 := by decide
              exact hfin _ hqσ_e
          obtain ⟨t4, ht3, ht4⟩ := harc4_of_q (u2 * u1) hqe45
          exact hclose_303 (u2 * u1) (ν hu2 hu1) t2 t4
            (by simpa [mul_assoc] using hb0) (by simpa [mul_assoc] using hb1)
            (by simpa [mul_assoc] using hb2) ht3 ht4
    · -- Branch 3b: `h = m`, ratio 3 -> ALL pairwise valuations in `A_1` equal `m`, so `s = 3 * r7 e45`, `r7 e23 = ±r7 e45`!
      have heq_m : h = m := by omega
      have hall_m : ∀ a b : Fin 3, a ≠ b → ψ m (b3 a - b3 b) = m := by
        intro a b hab
        have h02 : ψ m (d1 0 - d1 2) = m := by omega
        have h12 : ψ m (d1 1 - d1 2) = m := heq_m
        have h01 : ψ m (d1 0 - d1 1) = m := by
          have hle : ψ m (d1 0 - d1 1) ≤ m := (β6 m _).mpr (hdist1 0 1 (by decide))
          have hge : m ≤ ψ m (d1 0 - d1 1) := by
            have := ρ2 (m := m) (d1 0 - d1 2) (-(d1 1 - d1 2))
            rw [ξ2] at this
            rw [show d1 0 - d1 1 = (d1 0 - d1 2) + (-(d1 1 - d1 2)) by ring]; omega
          omega
        obtain ⟨a', ha'⟩ := p3.surjective a; obtain ⟨b', hb'⟩ := p3.surjective b
        subst ha'; subst hb'
        have hab' : a' ≠ b' := fun h' => hab (congrArg p3 h')
        fin_cases a' <;> fin_cases b'
        · exact absurd rfl hab'
        · change ψ m (b3 (p3 0) - b3 (p3 1)) = m; rw [← hd10, ← hd11]; exact h01
        · change ψ m (b3 (p3 0) - b3 (p3 2)) = m; rw [← hd10, ← hd12]; exact h02
        · change ψ m (b3 (p3 1) - b3 (p3 0)) = m; rw [← hd11, ← hd10, δ0]; exact h01
        · exact absurd rfl hab'
        · change ψ m (b3 (p3 1) - b3 (p3 2)) = m; rw [← hd11, ← hd12]; exact h12
        · change ψ m (b3 (p3 2) - b3 (p3 0)) = m; rw [← hd12, ← hd10, δ0]; exact h02
        · change ψ m (b3 (p3 2) - b3 (p3 1)) = m; rw [← hd12, ← hd11, δ0]; exact h12
        · exact absurd rfl hab'
      have hs_eq : s = 3 * r7 m e45 := by dsimp only [s]; rw [if_pos hall_m]
      rw [hs_eq, hr3] at hrs
      have hre23 : r7 m (d1 1 - d1 2) = r7 m e45 ∨ r7 m (d1 1 - d1 2) = -r7 m e45 := by
        have hfin : ∀ a b : ZMod 7, (3 * a = 3 * b ∨ 3 * a = -(3 * b)) → a = b ∨ a = -b := by decide
        exact hfin _ _ hrs
      obtain ⟨u, hu, hqu⟩ := α5 heq_m (by decide : (1 : ZMod 7) ≠ 0)
      have hM1 : M m ∣ u * (d1 1 - d1 2) := dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hM0 : M m ∣ u * (d1 0 - d1 2) := dvd_mul_of_dvd_right (γ (m := m) (by omega)) u
      have hv0 : ψ m (u * (d1 0 - d1 2)) = m := by rw [Δ hu]; omega
      have hv1 : ψ m (u * (d1 1 - d1 2)) = m := by rw [Δ hu]; omega
      have hq0 : q m (u * (d1 0 - d1 2)) = 3 := by
        rw [Ξ hv0, Ψ hu, hr3, mul_left_comm, ← Ψ hu,
          ← Ξ hv1, hqu]
        decide
      have hA1_arc3 : ∀ v : ℤ, (∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m) →
          β m ((v * u) * d1 2) ((v * u) * d1 0) 3 ∧
          β m ((v * u) * d1 2) ((v * u) * d1 1) 3 ∧
          β m ((v * u) * d1 2) ((v * u) * d1 2) 3 := by
        intro v hvfix
        refine ⟨?_, ?_, ?_⟩
        · unfold β; rw [show (v * u) * d1 0 - (v * u) * d1 2 = v * (u * (d1 0 - d1 2)) by ring, hvfix _ hM0]
          have hmod := γ3 m (u * (d1 0 - d1 2))
          have hqn : β3 m (u * (d1 0 - d1 2)) = 3 := by rw [← γ7, hq0]; rfl
          have hfr : ρ m (u * (d1 0 - d1 2)) = 0 := (α9 m _).mpr hM0
          rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
        · unfold β; rw [show (v * u) * d1 1 - (v * u) * d1 2 = v * (u * (d1 1 - d1 2)) by ring, hvfix _ hM1]
          have hmod := γ3 m (u * (d1 1 - d1 2))
          have hqn : β3 m (u * (d1 1 - d1 2)) = 1 := by rw [← γ7, hqu]; rfl
          have hfr : ρ m (u * (d1 1 - d1 2)) = 0 := (α9 m _).mpr hM1
          rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp only [Nat.cast_ofNat]; linarith [α8 m]
        · unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_ofNat]; linarith [α8 m]
      by_cases hlt45 : ψ m e45 < m
      · have hve_u : ψ m (u * e45) = ψ m e45 := Δ hu
        obtain ⟨k1, hk1⟩ := Θ hlt45 hve_u 0
        set v := ε m (ψ m e45) k1
        have hv : ¬ (7 : ℤ) ∣ v := θ hlt45 k1
        have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
          ξ hlt45 k1 (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
        obtain ⟨ha0, ha1, ha2⟩ := hA1_arc3 v hvfix
        have hq0' : q m ((v * u) * d1 3 - (v * u) * d1 4) = 0 := by
          rw [show (v * u) * d1 3 - (v * u) * d1 4 = v * (u * e45) by dsimp only [e45]; rw [hd13, hd14]; ring]; exact hk1
        rcases β7 (Or.inl hq0') with h4a | h4b
        · exact hclose_402 (v * u) (ν hv hu) ((v * u) * d1 2) ((v * u) * d1 4) ha0 ha1 ha2 h4a
            (by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [α8 m])
        · exact hclose_402 (v * u) (ν hv hu) ((v * u) * d1 2) ((v * u) * d1 3) ha0 ha1 ha2
            (by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [α8 m]) h4b
      · -- `v7 e45 = m`: `q(u * e45) = ±1 ∈ {1, 6}` -> `InClosedArc` len 1 on `A_4`!
        have hve_m : ψ m (u * e45) = m := by rw [Δ hu]; omega
        have hM45 : M m ∣ u * e45 := γ (m := m) (by omega)
        have hq45 : q m (u * e45) = 1 ∨ q m (u * e45) = 6 := by
          rw [Ξ hve_m, Ψ hu]
          have h1 : (u : ZMod 7) * r7 m (d1 1 - d1 2) = 1 := by
            rw [← Ψ hu, ← Ξ hv1, hqu]
          rcases hre23 with h | h
          · left; rw [← h, h1]
          · right; have : (u : ZMod 7) * r7 m e45 = -1 := by
              have h' : r7 m e45 = -r7 m (d1 1 - d1 2) := by rw [h, neg_neg]
              rw [h', mul_neg, h1]
            rw [this]; decide
        obtain ⟨ha0, ha1, ha2⟩ := hA1_arc3 1 (fun z _ => by simp)
        have h4_arc : ∃ t4 : ℤ, β m t4 (u * d1 3) 1 ∧ β m t4 (u * d1 4) 1 := by
          rcases hq45 with h1' | h6'
          · refine ⟨u * d1 4, ?_, by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [α8 m]⟩
            unfold β; rw [show u * d1 3 - u * d1 4 = u * e45 by dsimp only [e45]; rw [hd13, hd14]; ring]
            have hmod := γ3 m (u * e45)
            have hqn : β3 m (u * e45) = 1 := by rw [← γ7, h1']; rfl
            have hfr : ρ m (u * e45) = 0 := (α9 m _).mpr hM45
            rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
          · have hq6' : q m (u * d1 3 - u * d1 4) = 6 := by
              rw [show u * d1 3 - u * d1 4 = u * e45 by dsimp only [e45]; rw [hd13, hd14]; ring]; exact h6'
            rcases β7 (Or.inr hq6') with h | h
            · exact ⟨u * d1 4, h, by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [α8 m]⟩
            · exact ⟨u * d1 3, by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [α8 m], h⟩
        obtain ⟨t4, ht3, ht4⟩ := h4_arc
        exact hclose_402 u hu (u * d1 2) t4 (by simpa using ha0) (by simpa using ha1) (by simpa using ha2) ht3 ht4

private lemma υ7 (q1 q3 q4 : ZMod 7)
    (hnb : (2 * q1 - q3, 2 * q4 - q1) ∉
      ({(4, 2), (4, 4), (5, 4), (6, 4), (6, 6)} : Finset (ZMod 7 × ZMod 7))) :
    ∃ k : ZMod 7,
      (q1 + k ≠ 0 ∧ q1 + k ≠ 6) ∧ (q1 + 2 + k ≠ 0 ∧ q1 + 2 + k ≠ 6) ∧
      (q3 + k * 2 ≠ 0 ∧ q3 + k * 2 ≠ 6) ∧ (q3 + 1 + k * 2 ≠ 0 ∧ q3 + 1 + k * 2 ≠ 6) ∧
      (q4 + k * 4 ≠ 0 ∧ q4 + k * 4 ≠ 6) := by
  revert q1 q3 q4 hnb; decide

private lemma υ8 (q1 q3 q4 : ZMod 7) (h24 : 2 * q1 - q3 ≠ 2 ∧ 2 * q1 - q3 ≠ 4) :
    ∃ k : ZMod 7,
      (q1 + k ≠ 0 ∧ q1 + k ≠ 6) ∧ (q1 + 1 + k ≠ 0 ∧ q1 + 1 + k ≠ 6) ∧
      (q3 + k * 2 ≠ 0 ∧ q3 + k * 2 ≠ 6) ∧ (q3 + 2 + k * 2 ≠ 0 ∧ q3 + 2 + k * 2 ≠ 6) ∧
      (q4 + k * 4 ≠ 0 ∧ q4 + k * 4 ≠ 6) := by
  revert q1 q3 q4 h24; decide

/-- Section 6.6: `|A_1| = 2, |A_2| = 2, |A_4| = 1` (`d 0..1` ≡ 1, `d 2..3` ≡ 2, `d 4` ≡ 4 mod 7). -/
lemma τ9 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod0 : (d 0 : ZMod 7) = 1) (hmod1 : (d 1 : ZMod 7) = 1)
    (hmod2 : (d 2 : ZMod 7) = 2) (hmod3 : (d 3 : ZMod 7) = 2)
    (hmod4 : (d 4 : ZMod 7) = 4)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    γ1 m d := by
  let c_vec : Fin 5 → ZMod 7 := ![1, 1, 2, 2, 4]
  have hmod : ∀ i : Fin 5, (d i : ZMod 7) = c_vec i := by
    intro i; fin_cases i <;> simpa [c_vec] using ‹_›
  -- Helper: if `InClosedArc` len 1 on `{0, 1}` AND len 1 on `{2, 3}`, close via `zmod7_rot_2_2_1`!
  have hclose_221 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t1 t2 : ℤ,
      β m t1 (u * d 0) 1 → β m t1 (u * d 1) 1 →
      β m t2 (u * d 2) 1 → β m t2 (u * d 3) 1 → γ1 m d := by
    intro u hu t1 t2 h0 h1 h2 h3
    apply τ hu
    obtain ⟨k, hk1, hk2, hk4⟩ := ξ6 (q m t1) (q m t2) (q m (u * d 4))
    apply υ (by omega : 1 ≤ m) (κ hu) c_vec
      (fun i => by push_cast; rw [hmod i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (η (by decide) h0)
    · simpa [c_vec] using hk1 _ (η (by decide) h1)
    · simpa [c_vec] using hk2 _ (η (by decide) h2)
    · simpa [c_vec] using hk2 _ (η (by decide) h3)
    · simpa [c_vec] using hk4
  -- Helper: `q m (x - y) ∈ {0, 6}` or `(M m ∣ x - y ∧ q m (x - y) = 1)` gives `InClosedArc ... 1`!
  have harc1_pair : ∀ x y : ℤ,
      (q m (x - y) = 0 ∨ q m (x - y) = 6 ∨ (M m ∣ x - y ∧ q m (x - y) = 1)) →
      ∃ t : ℤ, β m t x 1 ∧ β m t y 1 := by
    intro x y hq
    rcases hq with h0 | h6 | ⟨hM, h1⟩
    · rcases β7 (Or.inl h0) with h | h
      · exact ⟨y, h, by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [α8 m]⟩
      · exact ⟨x, by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [α8 m], h⟩
    · rcases β7 (Or.inr h6) with h | h
      · exact ⟨y, h, by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [α8 m]⟩
      · exact ⟨x, by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [α8 m], h⟩
    · refine ⟨y, ?_, by unfold β; simp only [sub_self, Int.zero_emod, Nat.cast_one, one_mul]; linarith [α8 m]⟩
      unfold β
      have hmod := γ3 m (x - y)
      have hqn : β3 m (x - y) = 1 := by rw [← γ7, h1]; rfl
      have hfr : ρ m (x - y) = 0 := (α9 m _).mpr hM
      rw [hqn, hfr] at hmod; norm_num at hmod; rw [hmod]; simp
  set e12 := d 0 - d 1
  set e34 := d 2 - d 3
  have hv12_le : ψ m e12 ≤ m := (β6 m e12).mpr (hdist 0 1 (by decide))
  have hv34_le : ψ m e34 ≤ m := (β6 m e34).mpr (hdist 2 3 (by decide))
  by_cases hlt1 : ψ m e12 < ψ m e34
  · obtain ⟨u1, hu1, hqu1⟩ := ε2 (m := m) e34
    have hv12' : ψ m (u1 * e12) = ψ m e12 := Δ hu1
    obtain ⟨k2, hk2⟩ := Θ (by omega : ψ m e12 < m) hv12' 0
    set u2 := ε m (ψ m e12) k2
    have hu2 : ¬ (7 : ℤ) ∣ u2 := θ (by omega) k2
    have hfix : (u2 * (u1 * e34)) % N m = (u1 * e34) % N m :=
      ξ (by omega) k2
        (dvd_mul_of_dvd_right (γ (m := m) (by omega)) u1)
    have hq34 : q m ((u2 * u1) * d 2 - (u2 * u1) * d 3) = 0 ∨
        (M m ∣ (u2 * u1) * d 2 - (u2 * u1) * d 3 ∧ q m ((u2 * u1) * d 2 - (u2 * u1) * d 3) = 1) := by
      rw [show (u2 * u1) * d 2 - (u2 * u1) * d 3 = u2 * (u1 * e34) by dsimp only [e34]; ring]
      rcases hqu1 with h0 | ⟨hM, h1⟩
      · left; rw [← Γ, hfix, Γ]; exact h0
      · right; refine ⟨dvd_mul_of_dvd_right hM u2, ?_⟩; rw [← Γ, hfix, Γ]; exact h1
    obtain ⟨t1, ht0, ht1⟩ := harc1_pair ((u2 * u1) * d 0) ((u2 * u1) * d 1) (Or.inl (by
      rw [show (u2 * u1) * d 0 - (u2 * u1) * d 1 = u2 * (u1 * e12) by dsimp only [e12]; ring]; exact hk2))
    obtain ⟨t2, ht2, ht3⟩ := harc1_pair ((u2 * u1) * d 2) ((u2 * u1) * d 3)
      (hq34.elim Or.inl (fun h => Or.inr (Or.inr h)))
    exact hclose_221 (u2 * u1) (ν hu2 hu1) t1 t2 ht0 ht1 ht2 ht3
  by_cases hlt2 : ψ m e34 < ψ m e12
  · obtain ⟨u1, hu1, hqu1⟩ := ε2 (m := m) e12
    have hv34' : ψ m (u1 * e34) = ψ m e34 := Δ hu1
    obtain ⟨k2, hk2⟩ := Θ (by omega : ψ m e34 < m) hv34' 0
    set u2 := ε m (ψ m e34) k2
    have hu2 : ¬ (7 : ℤ) ∣ u2 := θ (by omega) k2
    have hfix : (u2 * (u1 * e12)) % N m = (u1 * e12) % N m :=
      ξ (by omega) k2
        (dvd_mul_of_dvd_right (γ (m := m) (by omega)) u1)
    have hq12 : q m ((u2 * u1) * d 0 - (u2 * u1) * d 1) = 0 ∨
        (M m ∣ (u2 * u1) * d 0 - (u2 * u1) * d 1 ∧ q m ((u2 * u1) * d 0 - (u2 * u1) * d 1) = 1) := by
      rw [show (u2 * u1) * d 0 - (u2 * u1) * d 1 = u2 * (u1 * e12) by dsimp only [e12]; ring]
      rcases hqu1 with h0 | ⟨hM, h1⟩
      · left; rw [← Γ, hfix, Γ]; exact h0
      · right; refine ⟨dvd_mul_of_dvd_right hM u2, ?_⟩; rw [← Γ, hfix, Γ]; exact h1
    obtain ⟨t1, ht0, ht1⟩ := harc1_pair ((u2 * u1) * d 0) ((u2 * u1) * d 1)
      (hq12.elim Or.inl (fun h => Or.inr (Or.inr h)))
    obtain ⟨t2, ht2, ht3⟩ := harc1_pair ((u2 * u1) * d 2) ((u2 * u1) * d 3) (Or.inl (by
      rw [show (u2 * u1) * d 2 - (u2 * u1) * d 3 = u2 * (u1 * e34) by dsimp only [e34]; ring]; exact hk2))
    exact hclose_221 (u2 * u1) (ν hu2 hu1) t1 t2 ht0 ht1 ht2 ht3
  -- Now `v7 m e12 = v7 m e34 = h ≤ m`! Flip `(0, 1)` / `(2, 3)` so `r7 e12, r7 e34 ∈ {1, 2, 4}`!
  have hveq : ψ m e12 = ψ m e34 := by omega
  let p1 : Fin 5 ≃ Fin 5 :=
    if r7 m e12 = 1 ∨ r7 m e12 = 2 ∨ r7 m e12 = 4 then Equiv.refl _ else Equiv.swap 0 1
  let p2 : Fin 5 ≃ Fin 5 :=
    if r7 m e34 = 1 ∨ r7 m e34 = 2 ∨ r7 m e34 = 4 then Equiv.refl _ else Equiv.swap 2 3
  apply α6 (p1.trans p2)
  set d1 : Fin 5 → ℤ := d ∘ (p1.trans p2)
  have hmod1' : ∀ i : Fin 5, (d1 i : ZMod 7) = c_vec i := by
    intro i; dsimp only [d1, p1, p2]
    split_ifs <;> fin_cases i <;> simp [hmod0, hmod1, hmod2, hmod3, hmod4, c_vec, Equiv.swap_apply_def]
  set f12 := d1 0 - d1 1
  set f34 := d1 2 - d1 3
  have hf12_eq : f12 = e12 ∨ f12 = -e12 := by
    dsimp only [f12, d1, p1, p2]; split_ifs
    · left; rfl
    · left; simp [e12, Equiv.swap_apply_def]
    · right; simp [e12, Equiv.swap_apply_def]
    · right; simp [e12, Equiv.swap_apply_def]
  have hf34_eq : f34 = e34 ∨ f34 = -e34 := by
    dsimp only [f34, d1, p1, p2]; split_ifs
    · left; rfl
    · right; simp [e34, Equiv.swap_apply_def]
    · left; simp [e34, Equiv.swap_apply_def]
    · right; simp [e34, Equiv.swap_apply_def]
  have hvf12 : ψ m f12 = ψ m e12 := by rcases hf12_eq with h | h <;> rw [h] <;> simp [ξ2]
  have hvf34 : ψ m f34 = ψ m e12 := by rcases hf34_eq with h | h <;> rw [h] <;> simp [ξ2, hveq]
  have hneg124 : ∀ z : ZMod 7, z ≠ 0 → ¬ (z = 1 ∨ z = 2 ∨ z = 4) → -z = 1 ∨ -z = 2 ∨ -z = 4 := by decide
  have hrf12_124 : r7 m f12 = 1 ∨ r7 m f12 = 2 ∨ r7 m f12 = 4 := by
    by_cases h1 : r7 m e12 = 1 ∨ r7 m e12 = 2 ∨ r7 m e12 = 4
    · have hf : f12 = e12 := by
        dsimp only [f12, d1, p1, p2]; rw [if_pos h1]; split_ifs <;> simp [e12, Equiv.swap_apply_def]
      rw [hf]; exact h1
    · have hf : f12 = -e12 := by
        dsimp only [f12, d1, p1, p2]; rw [if_neg h1]; split_ifs <;> simp [e12, Equiv.swap_apply_def]
      rw [hf, θ7]; exact hneg124 _ (δ6 hv12_le) h1
  have hrf34_124 : r7 m f34 = 1 ∨ r7 m f34 = 2 ∨ r7 m f34 = 4 := by
    by_cases h2 : r7 m e34 = 1 ∨ r7 m e34 = 2 ∨ r7 m e34 = 4
    · have hf : f34 = e34 := by
        dsimp only [f34, d1, p1, p2]; rw [if_pos h2]; split_ifs <;> simp [e34, Equiv.swap_apply_def]
      rw [hf]; exact h2
    · have hf : f34 = -e34 := by
        dsimp only [f34, d1, p1, p2]; rw [if_neg h2]; split_ifs <;> simp [e34, Equiv.swap_apply_def]
      rw [hf, θ7]; exact hneg124 _ (δ6 hv34_le) h2
  have hclose1_221 : ∀ u : ℤ, ¬ (7 : ℤ) ∣ u → ∀ t1 t2 : ℤ,
      β m t1 (u * d1 0) 1 → β m t1 (u * d1 1) 1 →
      β m t2 (u * d1 2) 1 → β m t2 (u * d1 3) 1 → γ1 m d1 := by
    intro u hu t1 t2 h0 h1 h2 h3
    apply τ hu
    obtain ⟨k, hk1, hk2, hk4⟩ := ξ6 (q m t1) (q m t2) (q m (u * d1 4))
    apply υ (by omega : 1 ≤ m) (κ hu) c_vec
      (fun i => by push_cast; rw [hmod1' i])
    refine ⟨k, fun i => ?_⟩
    fin_cases i
    · simpa [c_vec] using hk1 _ (η (by decide) h0)
    · simpa [c_vec] using hk1 _ (η (by decide) h1)
    · simpa [c_vec] using hk2 _ (η (by decide) h2)
    · simpa [c_vec] using hk2 _ (η (by decide) h3)
    · simpa [c_vec] using hk4
  set h := ψ m e12
  by_cases hreq : r7 m f12 = r7 m f34
  · -- Subcase 2a: `r7 f12 = r7 f34`!
    by_cases hlt : h < m
    · set f := f12 - f34
      have hf_gt : h < ψ m f := by
        have hp1 : (7 : ℤ) ^ h ∣ f12 := γ (m := m) (by omega)
        have hp2 : (7 : ℤ) ^ h ∣ f34 := γ (m := m) (by omega)
        have h7div : (7 : ℤ) ∣ f12 / (7 : ℤ) ^ h - f34 / (7 : ℤ) ^ h := by
          have hcast : ((f12 / (7 : ℤ) ^ h - f34 / (7 : ℤ) ^ h : ℤ) : ZMod 7) = 0 := by
            push_cast
            have h1 : ((f12 / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m f12 := by unfold r7; rw [hvf12]
            have h2 : ((f34 / (7 : ℤ) ^ h : ℤ) : ZMod 7) = r7 m f34 := by unfold r7; rw [hvf34]
            rw [h1, h2, hreq, sub_self]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hcast
        obtain ⟨t, ht⟩ := h7div
        have hpf : (7 : ℤ) ^ (h + 1) ∣ f := by
          refine ⟨t, ?_⟩
          have he1 := (Int.mul_ediv_cancel' hp1).symm
          have he2 := (Int.mul_ediv_cancel' hp2).symm
          rw [pow_succ, mul_assoc, ← ht]; dsimp only [f]; linear_combination he1 - he2
        by_contra hle
        exact α1 (by omega : ψ m f ≤ m) (by omega : ψ m f < h + 1) hpf
      obtain ⟨u1, hu1, hqu1⟩ := ε2 (m := m) f
      have hvf34' : ψ m (u1 * f34) = h := by rw [Δ hu1]; exact hvf34
      obtain ⟨k2, hk2⟩ := Θ hlt hvf34' 6
      set u2 := ε m h k2
      have hu2 : ¬ (7 : ℤ) ∣ u2 := θ hlt k2
      have hfix : (u2 * (u1 * f)) % N m = (u1 * f) % N m :=
        ξ hlt k2
          (dvd_mul_of_dvd_right (γ (m := m) (by omega)) u1)
      have hqf2 : q m (u2 * (u1 * f)) = 0 ∨ (M m ∣ u2 * (u1 * f) ∧ q m (u2 * (u1 * f)) = 1) := by
        rcases hqu1 with h0 | ⟨hM, h1⟩
        · left; rw [← Γ, hfix, Γ]; exact h0
        · right; refine ⟨dvd_mul_of_dvd_right hM u2, ?_⟩; rw [← Γ, hfix, Γ]; exact h1
      have hq12 : q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 0 ∨
          q m ((u2 * u1) * d1 0 - (u2 * u1) * d1 1) = 6 := by
        have heq : (u2 * u1) * d1 0 - (u2 * u1) * d1 1 = u2 * (u1 * f34) + u2 * (u1 * f) := by
          dsimp only [f, f12, f34]; ring
        rw [heq]
        rcases θ2 (x := u2 * (u1 * f34)) hqf2 with h0' | h1'
        · right; rw [h0', hk2]
        · left; rw [h1', hk2]; decide
      obtain ⟨t1, ht0, ht1⟩ := harc1_pair ((u2 * u1) * d1 0) ((u2 * u1) * d1 1)
        (hq12.elim Or.inl (fun h => Or.inr (Or.inl h)))
      obtain ⟨t2, ht2, ht3⟩ := harc1_pair ((u2 * u1) * d1 2) ((u2 * u1) * d1 3) (Or.inr (Or.inl (by
        rw [show (u2 * u1) * d1 2 - (u2 * u1) * d1 3 = u2 * (u1 * f34) by dsimp only [f34]; ring]; exact hk2)))
      exact hclose1_221 (u2 * u1) (ν hu2 hu1) t1 t2 ht0 ht1 ht2 ht3
    · -- `h = m`, `r7 f12 = r7 f34`: scale so BOTH equal `M m`!
      have heq_m : h = m := by omega
      obtain ⟨u, hu, hqu⟩ := α5 (x := f12) (by omega : ψ m f12 = m) (by decide : (1 : ZMod 7) ≠ 0)
      have hM12 : M m ∣ u * d1 0 - u * d1 1 := by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right (γ (m := m) (x := f12) (by omega)) u
      have hM34 : M m ∣ u * d1 2 - u * d1 3 := by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right (γ (m := m) (x := f34) (by omega)) u
      have hq34 : q m (u * d1 2 - u * d1 3) = 1 := by
        have hv1 : ψ m (u * f12) = m := by rw [Δ hu]; omega
        have hv2 : ψ m (u * f34) = m := by rw [Δ hu]; omega
        rw [← mul_sub]; change q m (u * f34) = 1
        rw [Ξ hv2, Ψ hu, ← hreq, ← Ψ hu, ← Ξ hv1, hqu]
      obtain ⟨t1, ht0, ht1⟩ := harc1_pair (u * d1 0) (u * d1 1)
        (Or.inr (Or.inr ⟨hM12, by rw [← mul_sub]; exact hqu⟩))
      obtain ⟨t2, ht2, ht3⟩ := harc1_pair (u * d1 2) (u * d1 3) (Or.inr (Or.inr ⟨hM34, hq34⟩))
      exact hclose1_221 u hu t1 t2 ht0 ht1 ht2 ht3
  · -- Subcase 2b/2c: `r7 f12 ≠ r7 f34` (both in `{1, 2, 4}`) ⇒ one is `2 *` the other!
    have hratio : r7 m f12 = 2 * r7 m f34 ∨ r7 m f34 = 2 * r7 m f12 := by
      have hfin : ∀ a b : ZMod 7, (a = 1 ∨ a = 2 ∨ a = 4) → (b = 1 ∨ b = 2 ∨ b = 4) → a ≠ b →
          a = 2 * b ∨ b = 2 * a := by decide
      exact hfin _ _ hrf12_124 hrf34_124 hreq
    by_cases hlt : h < m
    · -- Subcase 2b: `h < m` -> `lem_b3_ratio2_pair` sets BOTH `q(u * f12), q(u * f34) ∈ {0, 6}`!
      rcases hratio with hr | hr
      · obtain ⟨u, hu, hq34, hq12, _⟩ := θ1 hlt hvf34 hvf12 hr
        obtain ⟨t1, ht0, ht1⟩ := harc1_pair (u * d1 0) (u * d1 1)
          (by rw [← mul_sub]; exact hq12.elim Or.inl (fun h => Or.inr (Or.inl h)))
        obtain ⟨t2, ht2, ht3⟩ := harc1_pair (u * d1 2) (u * d1 3)
          (by rw [← mul_sub]; exact hq34.elim Or.inl (fun h => Or.inr (Or.inl h)))
        exact hclose1_221 u hu t1 t2 ht0 ht1 ht2 ht3
      · obtain ⟨u, hu, hq12, hq34, _⟩ := θ1 hlt hvf12 hvf34 hr
        obtain ⟨t1, ht0, ht1⟩ := harc1_pair (u * d1 0) (u * d1 1)
          (by rw [← mul_sub]; exact hq12.elim Or.inl (fun h => Or.inr (Or.inl h)))
        obtain ⟨t2, ht2, ht3⟩ := harc1_pair (u * d1 2) (u * d1 3)
          (by rw [← mul_sub]; exact hq34.elim Or.inl (fun h => Or.inr (Or.inl h)))
        exact hclose1_221 u hu t1 t2 ht0 ht1 ht2 ht3
    · -- Subcase 2c: `h = m`!
      have heq_m : h = m := by omega
      have hnd1 : ¬ (7 : ℤ) ∣ d1 1 := fun hd => by
        have := hmod1' 1; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd] at this; exact absurd this (by decide)
      have hnd4 : ¬ (7 : ℤ) ∣ d1 4 := fun hd => by
        have := hmod1' 4; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd] at this; exact absurd this (by decide)
      rcases hratio with hr | hr
      · -- 2c(a): `r7 f12 = 2 * r7 f34`! Scale so `f34 = M m, f12 = 2 * M m`!
        obtain ⟨u, hu, hqu⟩ := α5 (x := f34) (by omega : ψ m f34 = m) (by decide : (1 : ZMod 7) ≠ 0)
        apply τ hu
        set d2 : Fin 5 → ℤ := fun i => u * d1 i
        have hM12 : M m ∣ d2 0 - d2 1 := by
          rw [show d2 0 - d2 1 = u * f12 by dsimp only [d2, f12]; ring]
          exact dvd_mul_of_dvd_right (γ (m := m) (x := f12) (by omega)) u
        have hM34 : M m ∣ d2 2 - d2 3 := by
          rw [show d2 2 - d2 3 = u * f34 by dsimp only [d2, f34]; ring]
          exact dvd_mul_of_dvd_right (γ (m := m) (x := f34) (by omega)) u
        have hq34 : q m (d2 2 - d2 3) = 1 := by simpa [d2, f34, mul_sub] using hqu
        have hq12 : q m (d2 0 - d2 1) = 2 := by
          have hv1 : ψ m (u * f12) = m := by rw [Δ hu]; omega
          have hv2 : ψ m (u * f34) = m := by rw [Δ hu]; omega
          rw [show d2 0 - d2 1 = u * f12 by dsimp only [d2, f12]; ring, Ξ hv1,
            Ψ hu, hr, mul_left_comm, ← Ψ hu, ← Ξ hv2, hqu]
          decide
        have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
          intro i; dsimp only [d2]; push_cast; rw [hmod1' i]
        let Bad : Finset (ZMod 7 × ZMod 7) := {(4, 2), (4, 4), (5, 4), (6, 4), (6, 6)}
        have hclose_a : ∀ v : ℤ, ¬ (7 : ℤ) ∣ v →
            (∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m) →
            (2 * q m (v * d2 1) - q m (v * d2 3), 2 * q m (v * d2 4) - q m (v * d2 1)) ∉ Bad →
            γ1 m d2 := by
          intro v hv hvfix hnb
          apply τ hv
          obtain ⟨k, h1', h0', h3', h2', h4'⟩ :=
            υ7 (q m (v * d2 1)) (q m (v * d2 3)) (q m (v * d2 4)) hnb
          apply υ (by omega : 1 ≤ m)
            (α3 (κ hv) (κ hu)) c_vec
            (fun i => by push_cast; rw [hmod2 i]; ring)
          have hq0v : q m (v * d2 0) = q m (v * d2 1) + 2 := by
            have hMv : M m ∣ v * d2 0 - v * d2 1 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM12 v
            have hsub := β0 hMv
            rw [← mul_sub, ← Γ m (v * (d2 0 - d2 1)), hvfix _ hM12, Γ, hq12] at hsub
            linear_combination hsub
          have hq2v : q m (v * d2 2) = q m (v * d2 3) + 1 := by
            have hMv : M m ∣ v * d2 2 - v * d2 3 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM34 v
            have hsub := β0 hMv
            rw [← mul_sub, ← Γ m (v * (d2 2 - d2 3)), hvfix _ hM34, Γ, hq34] at hsub
            linear_combination hsub
          refine ⟨k, fun i => ?_⟩
          fin_cases i
          · simpa [c_vec, hq0v] using h0'
          · simpa [c_vec] using h1'
          · simpa [c_vec, hq2v] using h2'
          · simpa [c_vec] using h3'
          · simpa [c_vec] using h4'
        have hv13_pos : 1 ≤ ψ m (2 * d2 1 - d2 3) := β1 (by omega) (by
          push_cast; rw [hmod2 1, hmod2 3]; simp [c_vec]; ring)
        have hv41_pos : 1 ≤ ψ m (2 * d2 4 - d2 1) := β1 (by omega) (by
          push_cast; rw [hmod2 4, hmod2 1]; simp [c_vec]; ring_nf
          have h7 : (7 : ZMod 7) = 0 := by decide
          rw [h7, mul_zero])
        by_cases hlt13 : ψ m (2 * d2 1 - d2 3) < m
        · obtain ⟨h', hh1, hhm, k', hk'⟩ := θ0 hv13_pos hlt13 ({4, 5, 6} : Finset (ZMod 7)) ⟨4, by decide⟩
          refine hclose_a (ε m h' k') (θ hhm k')
            (fun z hz => ξ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)) ?_
          intro hmem
          have hfst : ∀ p : ZMod 7 × ZMod 7, p ∈ Bad → p.1 ∈ ({4, 5, 6} : Finset (ZMod 7)) := by decide
          exact hk' (hfst _ hmem)
        · have hM13 : M m ∣ 2 * d2 1 - d2 3 := γ (m := m) (by omega)
          by_cases hlt41 : ψ m (2 * d2 4 - d2 1) < m
          · by_cases hq_safe : q m (2 * d2 1 - d2 3) = 0 ∨ q m (2 * d2 1 - d2 3) = 1 ∨
                q m (2 * d2 1 - d2 3) = 2 ∨ q m (2 * d2 1 - d2 3) = 3 ∨ q m (2 * d2 1 - d2 3) = 4
            · let c0 : ZMod 7 := if q m (2 * d2 1 - d2 3) = 4 then 1 else 0
              obtain ⟨k1, hk1⟩ := θ4 hm (ν hu hnd1) hM13 c0
                (by dsimp only [c0]; split_ifs <;> simp)
              refine hclose_a (ε m 1 k1) (θ (by omega) k1)
                (fun z hz => ξ (by omega) k1 (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)) ?_
              rw [hk1]; intro hmem
              have hfst : ∀ p : ZMod 7 × ZMod 7, p ∈ Bad → p.1 ∈ ({4, 5, 6} : Finset (ZMod 7)) := by decide
              have h1 := hfst _ hmem; dsimp only [c0] at h1
              rcases hq_safe with h | h | h | h | h <;> (rw [h] at h1; exact absurd h1 (by decide))
            · let X : Finset (ZMod 7) := if q m (2 * d2 1 - d2 3) = 5 then {2, 4} else {4, 6}
              have hX : γ5 X 4 := by
                dsimp only [X]; split_ifs
                · exact ⟨2, by decide⟩
                · exact ⟨4, by decide⟩
              obtain ⟨h', hh1, hhm, k', hk'⟩ := θ0 hv41_pos hlt41 X hX
              set v := ε m h' k'
              have hvfix : ∀ z : ℤ, M m ∣ z → (v * z) % N m = z % N m := fun z hz =>
                ξ hhm k' (dvd_trans (pow_dvd_pow (7 : ℤ) (by omega)) hz)
              refine hclose_a v (θ hhm k') hvfix ?_
              have hM13' : M m ∣ 2 * (v * d2 1) - v * d2 3 := by
                rw [show 2 * (v * d2 1) - v * d2 3 = v * (2 * d2 1 - d2 3) by ring]
                exact dvd_mul_of_dvd_right hM13 v
              have hq13' : q m (2 * (v * d2 1) - v * d2 3) = q m (2 * d2 1 - d2 3) := by
                rw [show 2 * (v * d2 1) - v * d2 3 = v * (2 * d2 1 - d2 3) by ring,
                  ← Γ, hvfix _ hM13, Γ]
              have hx_val : 2 * q m (v * d2 1) - q m (v * d2 3) = q m (2 * d2 1 - d2 3) ∨
                  2 * q m (v * d2 1) - q m (v * d2 3) = q m (2 * d2 1 - d2 3) - 1 := by
                have h2 := γ4 hM13'; rw [hq13'] at h2
                split_ifs at h2
                · left; rw [h2, sub_zero]
                · right; exact h2
              intro hmem
              have hfin : ∀ a y : ZMod 7,
                  ¬ (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4) →
                  ((a, y) ∈ Bad ∨ (a - 1, y) ∈ Bad) →
                  y ∈ (if a = 5 then ({2, 4} : Finset (ZMod 7)) else {4, 6}) := by decide
              apply hk'
              exact hfin (q m (2 * d2 1 - d2 3)) (2 * q m (v * d2 4) - q m (v * d2 1)) hq_safe
                (hx_val.elim (fun h => Or.inl (h ▸ hmem)) (fun h => Or.inr (h ▸ hmem)))
          · -- Both `M ∣ 2*d2 4 - d2 1` and `M ∣ 2*d2 1 - d2 3`: `lem_four_carries` on `(d2 4, d2 1, d2 3)`!
            have hM41 : M m ∣ 2 * d2 4 - d2 1 := γ (m := m) (by omega)
            have hfc : ∀ a b : ZMod 7, ∃ e1 e2 : ZMod 7, (e1 = 0 ∨ e1 = 1) ∧ (e2 = 0 ∨ e2 = 1) ∧
                (a - e2, b - e1) ∉ Bad := by decide
            obtain ⟨e1, e2, he1, he2, hnb⟩ := hfc (q m (2 * d2 1 - d2 3)) (q m (2 * d2 4 - d2 1))
            obtain ⟨k1, hk1, hk2⟩ := ξ1 hm (ν hu hnd4) hM41 hM13 e1 e2 he1 he2
            refine hclose_a (ε m 1 k1) (θ (by omega) k1)
              (fun z hz => ξ (by omega) k1 (dvd_trans (pow_dvd_pow (7 : ℤ) hm) hz)) ?_
            rw [hk1, hk2]; exact hnb
      · -- 2c(b): `r7 f34 = 2 * r7 f12`! Scale so `f12 = M m, f34 = 2 * M m`, `lem_m2_avoid` avoids `{2, 4}`!
        obtain ⟨u, hu, hqu⟩ := α5 (x := f12) (by omega : ψ m f12 = m) (by decide : (1 : ZMod 7) ≠ 0)
        apply τ hu
        set d2 : Fin 5 → ℤ := fun i => u * d1 i
        have hM12 : M m ∣ d2 0 - d2 1 := by
          rw [show d2 0 - d2 1 = u * f12 by dsimp only [d2, f12]; ring]
          exact dvd_mul_of_dvd_right (γ (m := m) (x := f12) (by omega)) u
        have hM34 : M m ∣ d2 2 - d2 3 := by
          rw [show d2 2 - d2 3 = u * f34 by dsimp only [d2, f34]; ring]
          exact dvd_mul_of_dvd_right (γ (m := m) (x := f34) (by omega)) u
        have hq12 : q m (d2 0 - d2 1) = 1 := by simpa [d2, f12, mul_sub] using hqu
        have hq34 : q m (d2 2 - d2 3) = 2 := by
          have hv1 : ψ m (u * f12) = m := by rw [Δ hu]; omega
          have hv2 : ψ m (u * f34) = m := by rw [Δ hu]; omega
          rw [show d2 2 - d2 3 = u * f34 by dsimp only [d2, f34]; ring, Ξ hv2,
            Ψ hu, hr, mul_left_comm, ← Ψ hu, ← Ξ hv1, hqu]
          decide
        have hmod2 : ∀ i : Fin 5, (d2 i : ZMod 7) = (u : ZMod 7) * c_vec i := by
          intro i; dsimp only [d2]; push_cast; rw [hmod1' i]
        have hv13_pos : 1 ≤ ψ m (2 * d2 1 - d2 3) := β1 (by omega) (by
          push_cast; rw [hmod2 1, hmod2 3]; simp [c_vec]; ring)
        have hnot : M m ∣ 2 * d2 1 - d2 3 →
            q m (2 * d2 1 - d2 3) ∉ ({2, 4} : Finset (ZMod 7)) ∨
            q m (2 * d2 1 - d2 3) - 1 ∉ ({2, 4} : Finset (ZMod 7)) := by
          intro _
          have hfin : ∀ z : ZMod 7, z ∉ ({2, 4} : Finset (ZMod 7)) ∨ z - 1 ∉ ({2, 4} : Finset (ZMod 7)) := by decide
          exact hfin _
        obtain ⟨v, hv, hvfix, hv_ok⟩ := η4 hm (ν hu hnd1) hv13_pos {2, 4} ⟨2, by decide⟩ hnot
        apply τ hv
        have hne2 : 2 * q m (v * d2 1) - q m (v * d2 3) ≠ 2 := fun h => hv_ok (by rw [h]; decide)
        have hne4 : 2 * q m (v * d2 1) - q m (v * d2 3) ≠ 4 := fun h => hv_ok (by rw [h]; decide)
        obtain ⟨k, h1', h0', h3', h2', h4'⟩ :=
          υ8 (q m (v * d2 1)) (q m (v * d2 3)) (q m (v * d2 4)) ⟨hne2, hne4⟩
        apply υ (by omega : 1 ≤ m)
          (α3 (κ hv) (κ hu)) c_vec
          (fun i => by push_cast; rw [hmod2 i]; ring)
        have hq0v : q m (v * d2 0) = q m (v * d2 1) + 1 := by
          have hMv : M m ∣ v * d2 0 - v * d2 1 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM12 v
          have hsub := β0 hMv
          rw [← mul_sub, ← Γ m (v * (d2 0 - d2 1)), hvfix _ hM12, Γ, hq12] at hsub
          linear_combination hsub
        have hq2v : q m (v * d2 2) = q m (v * d2 3) + 2 := by
          have hMv : M m ∣ v * d2 2 - v * d2 3 := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hM34 v
          have hsub := β0 hMv
          rw [← mul_sub, ← Γ m (v * (d2 2 - d2 3)), hvfix _ hM34, Γ, hq34] at hsub
          linear_combination hsub
        refine ⟨k, fun i => ?_⟩
        fin_cases i
        · simpa [c_vec, hq0v] using h0'
        · simpa [c_vec] using h1'
        · simpa [c_vec, hq2v] using h2'
        · simpa [c_vec] using h3'
        · simpa [c_vec] using h4'

/-- Core theorem of Barajas-Serra Section 6 (`|D_7(0)| = 5`, `m >= 2`, pairwise distinct mod `N m`). -/
theorem Γ7 {m : ℕ} (hm : 2 ≤ m) {d : Fin 5 → ℤ}
    (hmod : ∀ i : Fin 5, (d i : ZMod 7) = 1 ∨ (d i : ZMod 7) = 2 ∨ (d i : ZMod 7) = 4)
    (hdist : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ d i - d j) :
    γ1 m d := by
  -- Sort indices by residue class in `{1, 2, 4}` via counts, scale max class to `1`!
  let S : ZMod 7 → Finset (Fin 5) := fun r => Finset.univ.filter (fun i : Fin 5 => (d i : ZMod 7) = r)
  have h12 : Disjoint (S 1) (S 2) :=
    Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
  have h14 : Disjoint (S 1) (S 4) :=
    Finset.disjoint_filter.mpr fun i _ h1 h4 => by rw [h1] at h4; exact absurd h4 (by decide)
  have h24 : Disjoint (S 2) (S 4) :=
    Finset.disjoint_filter.mpr fun i _ h2 h4 => by rw [h2] at h4; exact absurd h4 (by decide)
  have hunion : S 1 ∪ S 2 ∪ S 4 = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S]
    rcases hmod i with h | h | h
    · left; left; exact h
    · left; right; exact h
    · right; exact h
  have hsum : (S 1).card + (S 2).card + (S 4).card = 5 := by
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h14, h24⟩),
      Finset.card_union_of_disjoint h12] at hcard
    simpa using hcard
  -- Helper: given a list/partition with `c1 ≥ c2, c4` (after scaling by `u ∈ {1, 2, 4}`), dispatch to 6.1–6.6!
  have hdispatch : ∀ (e : Fin 5 → ℤ),
      (∀ i : Fin 5, (e i : ZMod 7) = 1 ∨ (e i : ZMod 7) = 2 ∨ (e i : ZMod 7) = 4) →
      (∀ i j : Fin 5, i ≠ j → ¬ N m ∣ e i - e j) →
      let T1 := Finset.univ.filter (fun i : Fin 5 => (e i : ZMod 7) = 1)
      let T2 := Finset.univ.filter (fun i : Fin 5 => (e i : ZMod 7) = 2)
      let T4 := Finset.univ.filter (fun i : Fin 5 => (e i : ZMod 7) = 4)
      T2.card ≤ T1.card → T4.card ≤ T1.card → γ1 m e := by
    intro e he_mod he_dist T1 T2 T4 h21 h41
    have hT12 : Disjoint T1 T2 :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    have hT14 : Disjoint T1 T4 :=
      Finset.disjoint_filter.mpr fun i _ h1 h4 => by rw [h1] at h4; exact absurd h4 (by decide)
    have hT24 : Disjoint T2 T4 :=
      Finset.disjoint_filter.mpr fun i _ h2 h4 => by rw [h2] at h4; exact absurd h4 (by decide)
    have hTu : T1 ∪ T2 ∪ T4 = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, T1, T2, T4]
      rcases he_mod i with h | h | h
      · left; left; exact h
      · left; right; exact h
      · right; exact h
    have hTsum : T1.card + T2.card + T4.card = 5 := by
      have hc := congrArg Finset.card hTu
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hT14, hT24⟩),
        Finset.card_union_of_disjoint hT12] at hc
      simpa using hc
    -- Build an explicit equivalence `p : Fin 5 ≃ Fin 5` listing `T1`, then `T2`, then `T4`!
    let L : List (Fin 5) := T1.toList ++ T2.toList ++ T4.toList
    have hL_nodup : L.Nodup := by
      have hd12 : List.Disjoint T1.toList T2.toList := fun x hx1 hx2 =>
        Finset.disjoint_left.mp hT12 (Finset.mem_toList.mp hx1) (Finset.mem_toList.mp hx2)
      have hd12_4 : List.Disjoint (T1.toList ++ T2.toList) T4.toList := by
        intro x hx12 hx4
        rw [List.mem_append] at hx12
        rcases hx12 with hx1 | hx2
        · exact Finset.disjoint_left.mp hT14 (Finset.mem_toList.mp hx1) (Finset.mem_toList.mp hx4)
        · exact Finset.disjoint_left.mp hT24 (Finset.mem_toList.mp hx2) (Finset.mem_toList.mp hx4)
      exact List.Nodup.append (List.Nodup.append T1.nodup_toList T2.nodup_toList hd12)
        T4.nodup_toList hd12_4
    have hL_len : L.length = 5 := by
      simp only [L, List.length_append, Finset.length_toList]; exact hTsum
    let f : Fin 5 → Fin 5 := fun i => L[i.val]'(by omega)
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h' := (List.Nodup.getElem_inj_iff hL_nodup).mp hij
      exact Fin.ext h'
    let p : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hp_T1 : ∀ i : Fin 5, i.val < T1.card → (e (p i) : ZMod 7) = 1 := by
      intro i hi
      have hmem : p i ∈ T1.toList := by
        change L[i.val]'(by omega) ∈ T1.toList
        have hlen1 : i.val < T1.toList.length := by simpa using hi
        have hlen12 : i.val < (T1.toList ++ T2.toList).length := by simp; omega
        simp only [L, List.getElem_append_left hlen12, List.getElem_append_left hlen1]
        exact List.getElem_mem _
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    have hp_T2 : ∀ i : Fin 5, T1.card ≤ i.val → i.val < T1.card + T2.card → (e (p i) : ZMod 7) = 2 := by
      intro i hi1 hi2
      have hmem : p i ∈ T2.toList := by
        change L[i.val]'(by omega) ∈ T2.toList
        have hlen1 : T1.toList.length ≤ i.val := by simpa using hi1
        have hlen12 : i.val < (T1.toList ++ T2.toList).length := by simp; omega
        simp only [L, List.getElem_append_left hlen12, List.getElem_append_right hlen1]
        exact List.getElem_mem _
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    have hp_T4 : ∀ i : Fin 5, T1.card + T2.card ≤ i.val → (e (p i) : ZMod 7) = 4 := by
      intro i hi
      have hmem : p i ∈ T4.toList := by
        change L[i.val]'(by omega) ∈ T4.toList
        have hlen12 : (T1.toList ++ T2.toList).length ≤ i.val := by simp; omega
        simp only [L, List.getElem_append_right hlen12]
        exact List.getElem_mem _
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hmem)).2
    have hdist_p : ∀ i j : Fin 5, i ≠ j → ¬ N m ∣ (e ∘ p) i - (e ∘ p) j :=
      fun i j hij => he_dist (p i) (p j) (fun h => hij (p.injective h))
    -- Now split on `(T1.card, T2.card, T4.card)`!
    have hcases : (T1.card = 5 ∧ T2.card = 0 ∧ T4.card = 0) ∨
        (T1.card = 4 ∧ T2.card = 1 ∧ T4.card = 0) ∨
        (T1.card = 4 ∧ T2.card = 0 ∧ T4.card = 1) ∨
        (T1.card = 3 ∧ T2.card = 1 ∧ T4.card = 1) ∨
        (T1.card = 3 ∧ T2.card = 2 ∧ T4.card = 0) ∨
        (T1.card = 3 ∧ T2.card = 0 ∧ T4.card = 2) ∨
        (T1.card = 2 ∧ T2.card = 2 ∧ T4.card = 1) ∨
        (T1.card = 2 ∧ T2.card = 1 ∧ T4.card = 2) := by omega
    rcases hcases with ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩ |
        ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩ | ⟨c1, c2, c4⟩
    · apply α6 p
      exact Γ2 hm (fun i => hp_T1 i (by omega)) hdist_p
    · apply α6 p
      exact ψ5 hm (r4 := 2) (Or.inl rfl)
        (fun i => hp_T1 i.castSucc (by simp only [Fin.val_castSucc]; have := i.isLt; omega))
        (hp_T2 4 (by omega) (by omega)) hdist_p
    · apply α6 p
      exact ψ5 hm (r4 := 4) (Or.inr rfl)
        (fun i => hp_T1 i.castSucc (by simp only [Fin.val_castSucc]; have := i.isLt; omega))
        (hp_T4 4 (by omega)) hdist_p
    · apply α6 p
      exact Γ3 hm
        (fun i => hp_T1 _ (by simp only [Fin.val_castLE]; have := i.isLt; omega))
        (hp_T2 3 (by omega) (by omega)) (hp_T4 4 (by omega)) hdist_p
    · apply α6 p
      exact Γ4 hm
        (fun i => hp_T1 _ (by simp only [Fin.val_castLE]; have := i.isLt; omega))
        (hp_T2 3 (by omega) (by omega)) (hp_T2 4 (by omega) (by omega)) hdist_p
    · apply α6 p
      exact Γ5 hm
        (fun i => hp_T1 _ (by simp only [Fin.val_castLE]; have := i.isLt; omega))
        (hp_T4 3 (by omega)) (hp_T4 4 (by omega)) hdist_p
    · apply α6 p
      exact τ9 hm (hp_T1 0 (by omega)) (hp_T1 1 (by omega))
        (hp_T2 2 (by omega) (by omega)) (hp_T2 3 (by omega) (by omega)) (hp_T4 4 (by omega)) hdist_p
    · -- `(2, 1, 2)`: multiply by `2` (`2 * {4, 1, 2} = {1, 2, 4}`) and permute `[3, 4, 0, 1, 2]`!
      apply α6 p
      apply τ (u := 2) (by decide)
      let cyc : Fin 5 ≃ Fin 5 :=
        { toFun := fun i => match i.val with | 0 => 3 | 1 => 4 | 2 => 0 | 3 => 1 | _ => 2
          invFun := fun i => match i.val with | 3 => 0 | 4 => 1 | 0 => 2 | 1 => 3 | _ => 4
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun i => by fin_cases i <;> rfl }
      apply α6 cyc
      refine τ9 hm ?_ ?_ ?_ ?_ ?_ ?_
      · change ((2 * e (p 3) : ℤ) : ZMod 7) = 1; push_cast; rw [hp_T4 3 (by omega)]; decide
      · change ((2 * e (p 4) : ℤ) : ZMod 7) = 1; push_cast; rw [hp_T4 4 (by omega)]; decide
      · change ((2 * e (p 0) : ℤ) : ZMod 7) = 2; push_cast; rw [hp_T1 0 (by omega)]; decide
      · change ((2 * e (p 1) : ℤ) : ZMod 7) = 2; push_cast; rw [hp_T1 1 (by omega)]; decide
      · change ((2 * e (p 2) : ℤ) : ZMod 7) = 4; push_cast; rw [hp_T2 2 (by omega) (by omega)]; decide
      · intro i j hij hd
        have hNd : N m ∣ 2 * (e (p (cyc i)) - e (p (cyc j))) := by
          simpa [mul_sub] using hd
        have hco : IsCoprime (2 : ℤ) (N m) := by
          have : Nat.Coprime 2 (7 ^ (m + 1)) := Nat.Coprime.pow_right _ (by decide)
          have := Nat.isCoprime_iff_coprime.mpr this
          simpa [N] using this
        exact hdist_p (cyc i) (cyc j) (fun h => hij (cyc.injective h)) (hco.symm.dvd_of_dvd_mul_left hNd)
  -- Pick which of `1, 2, 4` has the max cardinality and scale it to `1`!
  have hscale : ∀ (u : ℤ), (u = 1 ∨ u = 4 ∨ u = 2) →
      (∀ i, ((u * d i : ℤ) : ZMod 7) = 1 ∨ ((u * d i : ℤ) : ZMod 7) = 2 ∨ ((u * d i : ℤ) : ZMod 7) = 4) ∧
      (∀ i j : Fin 5, i ≠ j → ¬ N m ∣ u * d i - u * d j) := by
    intro u hu
    have hu7 : ¬ (7 : ℤ) ∣ u := by rcases hu with rfl | rfl | rfl <;> decide
    refine ⟨fun i => ?_, fun i j hij hd => ?_⟩
    · push_cast
      rcases hu with rfl | rfl | rfl <;> rcases hmod i with h | h | h <;> rw [h] <;> decide
    · rw [← mul_sub] at hd
      have hco : IsCoprime u (N m) := by
        have hnat : Nat.Coprime u.natAbs (N m).natAbs := by
          have hNabs : (N m).natAbs = 7 ^ (m + 1) := by unfold N; rw [Int.natAbs_pow]; rfl
          rw [hNabs]
          apply Nat.Coprime.pow_right
          rcases hu with rfl | rfl | rfl <;> decide
        exact Int.isCoprime_iff_gcd_eq_one.mpr hnat
      exact hdist i j hij (hco.symm.dvd_of_dvd_mul_left hd)
  by_cases h1max : (S 2).card ≤ (S 1).card ∧ (S 4).card ≤ (S 1).card
  · exact hdispatch d hmod hdist h1max.1 h1max.2
  by_cases h2max : (S 1).card ≤ (S 2).card ∧ (S 4).card ≤ (S 2).card
  · -- Multiply by `4`: `4 * {2, 4, 1} = {1, 2, 4}`!
    apply τ (u := 4) (by decide)
    obtain ⟨hm4, hd4⟩ := hscale 4 (Or.inr (Or.inl rfl))
    have hmap : ∀ r r' : ZMod 7, (4 : ZMod 7) * r = r' →
        (Finset.univ.filter fun i : Fin 5 => ((4 * d i : ℤ) : ZMod 7) = r') = S r := by
      intro r r' hrr'; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      push_cast; constructor
      · intro h; rw [← hrr'] at h
        have hfin : ∀ a b : ZMod 7, (4 : ZMod 7) * a = 4 * b → a = b := by decide
        exact hfin _ _ h
      · intro h; rw [h, hrr']
    refine hdispatch (fun i => 4 * d i) hm4 hd4 ?_ ?_
    · rw [hmap 2 1 (by decide), hmap 4 2 (by decide)]; exact h2max.2
    · rw [hmap 2 1 (by decide), hmap 1 4 (by decide)]; exact h2max.1
  · -- `S 4` is the max! Multiply by `2`: `2 * {4, 1, 2} = {1, 2, 4}`!
    have h4max : (S 1).card ≤ (S 4).card ∧ (S 2).card ≤ (S 4).card := by omega
    apply τ (u := 2) (by decide)
    obtain ⟨hm2, hd2⟩ := hscale 2 (Or.inr (Or.inr rfl))
    have hmap : ∀ r r' : ZMod 7, (2 : ZMod 7) * r = r' →
        (Finset.univ.filter fun i : Fin 5 => ((2 * d i : ℤ) : ZMod 7) = r') = S r := by
      intro r r' hrr'; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      push_cast; constructor
      · intro h; rw [← hrr'] at h
        have hfin : ∀ a b : ZMod 7, (2 : ZMod 7) * a = 2 * b → a = b := by decide
        exact hfin _ _ h
      · intro h; rw [h, hrr']
    refine hdispatch (fun i => 2 * d i) hm2 hd2 ?_ ?_
    · rw [hmap 4 1 (by decide), hmap 1 2 (by decide)]; exact h4max.1
    · rw [hmap 4 1 (by decide), hmap 2 4 (by decide)]; exact h4max.2

/- ### Section 2E: Main Seven-Runner Theorem (`k = 6`, Barajas-Serra 2008) -/

private lemma δ7 {n : ℕ} (hn : 0 < n) :
    let v := n.factorization 7
    M v ∣ (n : ℤ) ∧ ¬ N v ∣ (n : ℤ) := by
  intro v
  have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hp7 : Nat.Prime 7 := by decide
  have hd_nat : 7 ^ v ∣ n := Nat.ordProj_dvd n 7
  have hnd_nat : ¬ 7 ^ (v + 1) ∣ n := fun h => by
    have hle := (hp7.pow_dvd_iff_le_factorization hne).mp h
    omega
  constructor
  · unfold M; exact_mod_cast hd_nat
  · intro h
    apply hnd_nat
    unfold N at h; exact_mod_cast h

theorem Δ0 (w : Fin 6 → ℕ) (hpos : ∀ i : Fin 6, 0 < w i) (hgcd : Finset.univ.gcd w = 1)
    (h7_ex : ∃ i : Fin 6, 7 ∣ w i)
    (h7_le2 : (Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)).card ≤ 2) :
    ∃ t : ℝ, t ≥ 0 ∧
      ∀ i : Fin 6, dist ((t * (w i : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((6 + 1 : ℕ) : ℝ) := by
  set S7 : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => 7 ∣ w i)
  have hS7_pos : 1 ≤ S7.card := by
    obtain ⟨i0, hi0⟩ := h7_ex
    exact Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
  have hS7_cases : S7.card = 1 ∨ S7.card = 2 := by omega
  rcases hS7_cases with hcard1 | hcard2
  · -- Case `|D_7(0)| = 5` (exactly 1 runner divisible by 7)
    obtain ⟨i5, hS7⟩ := Finset.card_eq_one.mp hcard1
    have hi5_7 : 7 ∣ w i5 := by
      have hm : i5 ∈ S7 := by rw [hS7]; simp
      exact (Finset.mem_filter.mp hm).2
    have hother : ∀ i : Fin 6, i ≠ i5 → ¬ 7 ∣ w i := by
      intro i hne hd
      have hm : i ∈ S7 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      rw [hS7, Finset.mem_singleton] at hm
      exact hne hm
    set m := (w i5).factorization 7
    have hm_pos : 1 ≤ m := by
      have hp7 : Nat.Prime 7 := by decide
      exact (hp7.pow_dvd_iff_le_factorization (Nat.pos_iff_ne_zero.mp (hpos i5))).mp
        (by rw [pow_one]; exact hi5_7)
    by_cases hm1 : m = 1
    · -- Subcase `m = 1`: Section 7 (`solve_m1`)!
      have hi5_49 : ¬ 49 ∣ w i5 := by
        have hnd := (δ7 (hpos i5)).2
        intro hd49; apply hnd
        have h1 : (7 : ℤ) ^ (m + 1) = 49 := by rw [hm1]; decide
        change (7 : ℤ) ^ (m + 1) ∣ (w i5 : ℤ)
        rw [h1]; exact_mod_cast hd49
      exact Γ9 w hgcd i5 hi5_7 hi5_49 hother
    · -- Subcase `m >= 2`: Section 6 (or Section 5 if two runners agree mod `N m`)!
      have hm2 : 2 ≤ m := by omega
      have ⟨hMi5, hNi5⟩ := δ7 (hpos i5)
      let eIdx : Fin 6 ≃ Fin 6 := Equiv.swap 5 i5
      have he5 : eIdx 5 = i5 := by simp [eIdx]
      have hnd_other : ∀ j : Fin 5, ¬ (7 : ℤ) ∣ (w (eIdx j.castSucc) : ℤ) := by
        intro j hd
        have hne : eIdx j.castSucc ≠ i5 := by
          intro h; have := eIdx.injective (h.trans he5.symm)
          have hval : j.val = 5 := by simpa using congrArg Fin.val this
          have := j.isLt; omega
        exact hother _ hne (by exact_mod_cast hd)
      let d : Fin 5 → ℤ := fun j =>
        let x : ℤ := (w (eIdx j.castSucc) : ℤ)
        if (x : ZMod 7) = 1 ∨ (x : ZMod 7) = 2 ∨ (x : ZMod 7) = 4 then x else -x
      have hd_mod : ∀ j : Fin 5, (d j : ZMod 7) = 1 ∨ (d j : ZMod 7) = 2 ∨ (d j : ZMod 7) = 4 := by
        intro j; dsimp only [d]
        have hne : ((w (eIdx j.castSucc) : ℤ) : ZMod 7) ≠ 0 := κ (hnd_other j)
        split_ifs with h
        · exact h
        · rw [Int.cast_neg]
          generalize ((w (eIdx j.castSucc) : ℤ) : ZMod 7) = z at hne h ⊢
          revert z hne h; decide
      have hd_nd : ∀ j : Fin 5, ¬ (7 : ℤ) ∣ d j := fun j hd => by
        have h0 : (d j : ZMod 7) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hd
        rcases hd_mod j with h | h | h <;> rw [h] at h0 <;> exact absurd h0 (by decide)
      have hgood_of_d : ∀ (lam : ℤ) (j : Fin 5), δ4 m lam (d j) → δ4 m lam (w (eIdx j.castSucc) : ℤ) := by
        intro lam j hg
        dsimp only [d] at hg; split_ifs at hg
        · exact hg
        · exact τ1.mp hg
      by_cases hdup : ∃ a b : Fin 5, a ≠ b ∧ N m ∣ d a - d b
      · -- Duplicate residue mod `N m`: drop `b` and use `sec5_core` on the remaining 4!
        obtain ⟨a, b, hab, hNab⟩ := hdup
        let d4 : Fin 4 → ℤ := fun idx => d (b.succAbove idx)
        obtain ⟨j, hj1, hj5, k, hk⟩ := ο9 (by omega : 1 ≤ m) d4 (fun idx => hd_nd _)
        set lam := ε m 0 k * (j : ℤ)
        have hj7 : ¬ (7 : ℤ) ∣ (j : ℤ) := by omega
        have hlam7 : ¬ (7 : ℤ) ∣ lam := ν (θ (by omega) k) hj7
        have hgood_notb : ∀ idx : Fin 5, idx ≠ b → δ4 m lam (d idx) := by
          intro idx hne
          obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hne
          have hq := hk y
          rw [← mul_assoc] at hq
          exact κ8 hq.1 hq.2
        refine δ9 (m := m) (lam := lam) (fun i => ?_)
        obtain ⟨idx, rfl⟩ := eIdx.surjective i
        refine Fin.lastCases ?_ (fun y => ?_) idx
        · change δ4 m lam (w (eIdx 5) : ℤ); rw [he5]
          exact δ3 hMi5 hNi5 hlam7
        · apply hgood_of_d
          by_cases hyb : y = b
          · rw [hyb]
            have hga := hgood_notb a hab
            have hmod : (lam * d b) % N m = (lam * d a) % N m := by
              have hNd : N m ∣ lam * d a - lam * d b := by
                rw [← mul_sub]; exact dvd_mul_of_dvd_right hNab lam
              obtain ⟨t, ht⟩ := hNd
              have h1 : lam * d a = lam * d b + N m * t := by linear_combination ht
              rw [h1, Int.add_mul_emod_self_left]
            unfold δ4 at hga ⊢; rw [hmod]; exact hga
          · exact hgood_notb y hyb
      · -- Pairwise distinct mod `N m`: `sec6_core`!
        have hdist : ∀ a b : Fin 5, a ≠ b → ¬ N m ∣ d a - d b := fun a b hab hd => hdup ⟨a, b, hab, hd⟩
        obtain ⟨lam, hlam7, hq⟩ := Γ7 hm2 hd_mod hdist
        refine δ9 (m := m) (lam := lam) (fun i => ?_)
        obtain ⟨idx, rfl⟩ := eIdx.surjective i
        refine Fin.lastCases ?_ (fun y => ?_) idx
        · change δ4 m lam (w (eIdx 5) : ℤ); rw [he5]
          exact δ3 hMi5 hNi5 hlam7
        · exact hgood_of_d lam y (κ8 (hq y).1 (hq y).2)
  · -- Case `|D_7(0)| = 4` (exactly 2 runners divisible by 7): Section 5 (`sec5_core`)!
    obtain ⟨a, b, hab, hS7⟩ := Finset.card_eq_two.mp hcard2
    -- Order `(i4, i5)` so `(w i4).factorization 7 ≤ (w i5).factorization 7`
    let i4 : Fin 6 := if (w a).factorization 7 ≤ (w b).factorization 7 then a else b
    let i5 : Fin 6 := if (w a).factorization 7 ≤ (w b).factorization 7 then b else a
    have h45_ne : i4 ≠ i5 := by dsimp only [i4, i5]; split_ifs <;> [exact hab; exact hab.symm]
    have hS7_eq : S7 = {i4, i5} := by
      dsimp only [i4, i5]; split_ifs
      · exact hS7
      · rw [hS7, Finset.pair_comm]
    have hi4_mem : i4 ∈ S7 := by rw [hS7_eq]; simp
    have hi5_mem : i5 ∈ S7 := by rw [hS7_eq]; simp
    have hi4_7 : 7 ∣ w i4 := (Finset.mem_filter.mp hi4_mem).2
    have hi5_7 : 7 ∣ w i5 := (Finset.mem_filter.mp hi5_mem).2
    have hother : ∀ i : Fin 6, i ≠ i4 → i ≠ i5 → ¬ 7 ∣ w i := by
      intro i h1 h2 hd
      have hm : i ∈ S7 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      rw [hS7_eq, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm.elim h1 h2
    set v4 := (w i4).factorization 7
    set m := (w i5).factorization 7
    have hv4_le : v4 ≤ m := by dsimp only [v4, m, i4, i5]; split_ifs with h <;> omega
    have hv4_pos : 1 ≤ v4 := by
      have hp7 : Nat.Prime 7 := by decide
      exact (hp7.pow_dvd_iff_le_factorization (Nat.pos_iff_ne_zero.mp (hpos i4))).mp
        (by rw [pow_one]; exact hi4_7)
    have hm_pos : 1 ≤ m := by omega
    have ⟨hMi5, hNi5⟩ := δ7 (hpos i5)
    -- Build bijection `eIdx : Fin 6 ≃ Fin 6` sending `4 ↦ i4, 5 ↦ i5`
    have hex_e : ∃ eIdx : Fin 6 ≃ Fin 6, eIdx 4 = i4 ∧ eIdx 5 = i5 := by
      let s1 := Equiv.swap (5 : Fin 6) i5
      let j4 := s1.symm i4
      have hj4_ne : j4 ≠ 5 := by
        intro h5; apply h45_ne
        have : s1 j4 = s1 5 := congrArg s1 h5
        simpa [s1, j4] using this
      let s2 := Equiv.swap (4 : Fin 6) j4
      refine ⟨s2.trans s1, ?_, ?_⟩
      · simp [s2, j4]
      · simp [s2, s1, Equiv.swap_apply_of_ne_of_ne (by decide : (5 : Fin 6) ≠ 4) hj4_ne.symm]
    obtain ⟨eIdx, he4, he5⟩ := hex_e
    have hnd_other : ∀ idx : Fin 4, ¬ (7 : ℤ) ∣ (w (eIdx (idx.castLE (by decide))) : ℤ) := by
      intro idx hd
      have h1 : eIdx (idx.castLE (by decide)) ≠ i4 := fun h => by
        have hval : idx.val = 4 := by simpa using congrArg Fin.val (eIdx.injective (h.trans he4.symm))
        have := idx.isLt; omega
      have h2 : eIdx (idx.castLE (by decide)) ≠ i5 := fun h => by
        have hval : idx.val = 5 := by simpa using congrArg Fin.val (eIdx.injective (h.trans he5.symm))
        have := idx.isLt; omega
      exact hother _ h1 h2 (by exact_mod_cast hd)
    by_cases hv4_eq : v4 = m
    · -- `v4 = m`: BOTH `i4` and `i5` have exact valuation `m`!
      have ⟨hMi4, hNi4⟩ := δ7 (hpos i4)
      rw [show (w i4).factorization 7 = m from hv4_eq] at hMi4 hNi4
      let d4 : Fin 4 → ℤ := fun idx => (w (eIdx (idx.castLE (by decide))) : ℤ)
      obtain ⟨j, hj1, hj5, k, hk⟩ := ο9 hm_pos d4 hnd_other
      set lam := ε m 0 k * (j : ℤ)
      have hj7 : ¬ (7 : ℤ) ∣ (j : ℤ) := by omega
      have hlam7 : ¬ (7 : ℤ) ∣ lam := ν (θ hm_pos k) hj7
      refine δ9 (m := m) (lam := lam) (fun i => ?_)
      obtain ⟨idx, rfl⟩ := eIdx.surjective i
      by_cases hlt4 : idx.val < 4
      · have hq := hk ⟨idx.val, hlt4⟩
        rw [← mul_assoc] at hq
        exact κ8 hq.1 hq.2
      · have h45 : idx = 4 ∨ idx = 5 := by
          have := idx.isLt; omega
        rcases h45 with rfl | rfl
        · rw [he4]; exact δ3 hMi4 hNi4 hlam7
        · rw [he5]; exact δ3 hMi5 hNi5 hlam7
    · -- `1 ≤ v4 < m`: Barajas-Serra `lam1 = u' * (1 + 7^(m - v4))` + `sec5_core`!
      have hv4_lt : v4 < m := by omega
      set u : ℕ := w i4 / 7 ^ v4
      have hwi4_eq : w i4 = 7 ^ v4 * u := (Nat.mul_div_cancel' (Nat.ordProj_dvd (w i4) 7)).symm
      have hu_nd7 : ¬ 7 ∣ u := by
        intro hd
        have hp7 : Nat.Prime 7 := by decide
        have hpow : 7 ^ (v4 + 1) ∣ w i4 := by
          rw [hwi4_eq, pow_succ]; exact mul_dvd_mul_left _ hd
        have := (hp7.pow_dvd_iff_le_factorization (Nat.pos_iff_ne_zero.mp (hpos i4))).mp hpow
        omega
      have hcop : Nat.Coprime u (7 ^ (m + 1 - v4)) :=
        (((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hu_nd7).symm).pow_right _
      obtain ⟨u', -, huu'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by
        have h1 : 1 ≤ m + 1 - v4 := by omega
        calc 1 < 7 ^ 1 := by decide
          _ ≤ 7 ^ (m + 1 - v4) := Nat.pow_le_pow_right (by decide) h1)
      have hu'_nd7 : ¬ (7 : ℤ) ∣ (u' : ℤ) := by
        intro hd
        have hd_nat : 7 ∣ u' := by exact_mod_cast hd
        have h7_div : 7 ∣ 7 ^ (m + 1 - v4) := dvd_pow_self 7 (by omega)
        have hmod7 : (u * u') % 7 = 1 % 7 := by
          rw [← Nat.mod_mod_of_dvd (u * u') h7_div, huu']
        have h0 : (u * u') % 7 = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd_nat u)
        omega
      set lam1 : ℤ := (u' : ℤ) * (1 + (7 : ℤ) ^ (m - v4))
      have hlam1_nd7 : ¬ (7 : ℤ) ∣ lam1 := by
        apply ν hu'_nd7
        intro hd
        have h7pow : (7 : ℤ) ∣ (7 : ℤ) ^ (m - v4) := dvd_pow_self (7 : ℤ) (by omega)
        have h1 : (7 : ℤ) ∣ 1 := by
          have : (1 : ℤ) = (1 + (7 : ℤ) ^ (m - v4)) - (7 : ℤ) ^ (m - v4) := by ring
          rw [this]; exact dvd_sub hd h7pow
        omega
      let d4 : Fin 4 → ℤ := fun idx => lam1 * (w (eIdx (idx.castLE (by decide))) : ℤ)
      obtain ⟨j, hj1, hj5, k, hk⟩ := ο9 hm_pos d4 (fun idx => ν hlam1_nd7 (hnd_other idx))
      set lam := ε m 0 k * ((j : ℤ) * lam1)
      have hj7 : ¬ (7 : ℤ) ∣ (j : ℤ) := by omega
      have hlam7 : ¬ (7 : ℤ) ∣ lam :=
        ν (θ hm_pos k) (ν hj7 hlam1_nd7)
      refine δ9 (m := m) (lam := lam) (fun i => ?_)
      obtain ⟨idx, rfl⟩ := eIdx.surjective i
      by_cases hlt4 : idx.val < 4
      · have hq := hk ⟨idx.val, hlt4⟩
        have hidx : (⟨idx.val, hlt4⟩ : Fin 4).castLE (by decide) = idx := Fin.ext rfl
        have heq : lam * (w (eIdx idx) : ℤ) = ε m 0 k * ((j : ℤ) * d4 ⟨idx.val, hlt4⟩) := by
          dsimp only [lam, d4]; rw [hidx]; ring
        rw [← heq] at hq
        exact κ8 hq.1 hq.2
      · have h45 : idx = 4 ∨ idx = 5 := by have := idx.isLt; omega
        rcases h45 with rfl | rfl
        · -- `i4`: `lam * w i4 ≡ j * (M m + 7^v4) (mod N m)`, lying in `[M m, 6 * M m]`!
          rw [he4]
          have h7_wi4 : (7 : ℤ) ^ 1 ∣ ((j : ℤ) * lam1) * (w i4 : ℤ) := by
            simp only [pow_one]
            exact dvd_mul_of_dvd_right (by exact_mod_cast hi4_7) _
          have hfix0 : (lam * (w i4 : ℤ)) % N m = (((j : ℤ) * lam1) * (w i4 : ℤ)) % N m := by
            rw [show lam * (w i4 : ℤ) = ε m 0 k * (((j : ℤ) * lam1) * (w i4 : ℤ)) by dsimp only [lam]; ring]
            exact ξ hm_pos k h7_wi4
          -- Prove `(lam1 * w i4) ≡ M m + 7 ^ v4 (mod N m)`!
          have huu'_sub : (7 : ℤ) ^ (m + 1 - v4) ∣ (u' : ℤ) * (u : ℤ) - 1 := by
            have h1 : ((u * u' : ℕ) : ℤ) % (7 : ℤ) ^ (m + 1 - v4) = 1 := by
              have : (u * u') % 7 ^ (m + 1 - v4) = 1 := huu'
              exact_mod_cast this
            have h2 : ((u' : ℤ) * (u : ℤ) - 1) % (7 : ℤ) ^ (m + 1 - v4) = 0 := by
              have hpos' : (1 : ℤ) < (7 : ℤ) ^ (m + 1 - v4) := by
                have : 1 ≤ m + 1 - v4 := by omega
                calc (1 : ℤ) < 7 ^ 1 := by norm_num
                  _ ≤ 7 ^ (m + 1 - v4) := pow_le_pow_right₀ (by norm_num) this
              rw [mul_comm, ← Nat.cast_mul, Int.sub_emod, h1, Int.emod_eq_of_lt (by norm_num) hpos',
                sub_self, Int.zero_emod]
            exact Int.dvd_of_emod_eq_zero h2
          obtain ⟨q_u, hq_u⟩ := huu'_sub
          have hlam1_wi4 : lam1 * (w i4 : ℤ) = (M m + (7 : ℤ) ^ v4) + N m * (q_u * (1 + (7 : ℤ) ^ (m - v4))) := by
            have hwi4_z : (w i4 : ℤ) = (7 : ℤ) ^ v4 * (u : ℤ) := by exact_mod_cast hwi4_eq
            have hp1 : (7 : ℤ) ^ v4 * (7 : ℤ) ^ (m - v4) = M m := by
              unfold M; rw [← pow_add, show v4 + (m - v4) = m by omega]
            have hp2 : (7 : ℤ) ^ v4 * (7 : ℤ) ^ (m + 1 - v4) = N m := by
              unfold N; rw [← pow_add, show v4 + (m + 1 - v4) = m + 1 by omega]
            dsimp only [lam1]; rw [hwi4_z]
            have hrel : (u' : ℤ) * (u : ℤ) = 1 + (7 : ℤ) ^ (m + 1 - v4) * q_u := by linear_combination hq_u
            calc (u' : ℤ) * (1 + (7 : ℤ) ^ (m - v4)) * ((7 : ℤ) ^ v4 * (u : ℤ))
                = ((u' : ℤ) * (u : ℤ)) * ((7 : ℤ) ^ v4 * (1 + (7 : ℤ) ^ (m - v4))) := by ring
              _ = (1 + (7 : ℤ) ^ (m + 1 - v4) * q_u) * ((7 : ℤ) ^ v4 * (1 + (7 : ℤ) ^ (m - v4))) := by rw [hrel]
              _ = ((7 : ℤ) ^ v4 + (7 : ℤ) ^ v4 * (7 : ℤ) ^ (m - v4)) +
                  ((7 : ℤ) ^ v4 * (7 : ℤ) ^ (m + 1 - v4)) * (q_u * (1 + (7 : ℤ) ^ (m - v4))) := by ring
              _ = (M m + (7 : ℤ) ^ v4) + N m * (q_u * (1 + (7 : ℤ) ^ (m - v4))) := by rw [hp1, hp2]; ring
          have hmod_j : (((j : ℤ) * lam1) * (w i4 : ℤ)) % N m = (j : ℤ) * (M m + (7 : ℤ) ^ v4) := by
            have hmul : ((j : ℤ) * lam1) * (w i4 : ℤ) =
                (j : ℤ) * (M m + (7 : ℤ) ^ v4) + N m * ((j : ℤ) * (q_u * (1 + (7 : ℤ) ^ (m - v4)))) := by
              linear_combination (j : ℤ) * hlam1_wi4
            have h7v4_pos : (0 : ℤ) < (7 : ℤ) ^ v4 := by positivity
            have h7v4_le : 7 * (7 : ℤ) ^ v4 ≤ M m := by
              unfold M
              rw [show (7 : ℤ) * (7 : ℤ) ^ v4 = (7 : ℤ) ^ (v4 + 1) by rw [pow_succ']]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            have hMpos := α8 m; have hNeq := η1 m
            have hj1z : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
            have hj5z : (j : ℤ) ≤ 5 := by exact_mod_cast hj5
            rw [hmul, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by nlinarith) (by nlinarith)]
          unfold δ4; rw [hfix0, hmod_j]
          have h7v4_pos : (0 : ℤ) < (7 : ℤ) ^ v4 := by positivity
          have h7v4_le : 7 * (7 : ℤ) ^ v4 ≤ M m := by
            unfold M
            rw [show (7 : ℤ) * (7 : ℤ) ^ v4 = (7 : ℤ) ^ (v4 + 1) by rw [pow_succ']]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hMpos := α8 m
          have hj1z : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj1
          have hj5z : (j : ℤ) ≤ 5 := by exact_mod_cast hj5
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [he5]; exact δ3 hMi5 hNi5 hlam7

end BarajasSerra7

theorem OMA.solution :
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro k hk5 hk6 w hpos hmono hgcd herase hsieve hq h7 hgap hsum
  by_cases hk : k = 5
  · subst hk
    exact LRC5.solve_k5 w hpos hmono hgcd herase hsieve (by simpa using hq) hgap hsum
  · have hk' : k = 6 := by omega
    subst hk'
    exact BarajasSerra7.Δ0 w hpos hgcd (hsieve 7 (by decide) (by decide)) (h7 rfl)
