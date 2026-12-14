import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.R1.H2.R1.H2.R1
-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)

namespace LR6

def ξ {σ : Type} (f : ℕ → σ → Option σ) : ℕ → ℕ → σ → Option σ :=
  Nat.rec (motive := fun _ => ℕ → σ → Option σ) (fun _ s => some s)
    (fun _ ih lo s => match f lo s with
      | none => none
      | some s' => ih (lo + 1) s')

theorem η {σ : Type} {f : ℕ → σ → Option σ} {P : ℕ → Prop}
    (hf : ∀ a s s', f a s = some s' → P a) :
    ∀ n lo s s', ξ f n lo s = some s' → ∀ a, lo ≤ a → a < lo + n → P a := by
  intro n
  induction n with
  | zero => intro lo s s' _ a h1 h2; omega
  | succ n ih =>
    intro lo s s' h a h1 h2
    have e : ξ f (n + 1) lo s = (match f lo s with
      | none => none
      | some s'' => ξ f n (lo + 1) s'') := rfl
    rw [e] at h
    rcases hfl : f lo s with _ | s1
    · rw [hfl] at h; exact absurd h (by simp)
    · rw [hfl] at h
      rcases Nat.eq_or_lt_of_le h1 with h3 | h3
      · subst h3; exact hf _ _ _ hfl
      · exact ih (lo + 1) s1 s' h a h3 (by omega)

def γ (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => γ B f n + f n * 2 ^ (B * n)

theorem β2 {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) :
    γ B f n < 2 ^ (B * n) := by
  induction n with
  | zero => simp [γ]
  | succ n ih =>
    have h1 := ih (fun a ha => hf a (by omega))
    have h2 : f n + 1 ≤ 2 ^ B := hf n (by omega)
    have h3 : 2 ^ (B * (n + 1)) = 2 ^ B * 2 ^ (B * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [γ, h3]
    calc γ B f n + f n * 2 ^ (B * n) < 2 ^ (B * n) + f n * 2 ^ (B * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (B * n) := by ring
      _ ≤ 2 ^ B * 2 ^ (B * n) := Nat.mul_le_mul_right _ h2

theorem κ {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {a r : ℕ}
    (ha : a < n) (hr : r < B) : (γ B f n).testBit (B * a + r) = (f a).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := β2 (fun a' (ha' : a' < n) => hf a' (by omega))
    rw [γ, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge a n with h | h
    · have h4 : B * (a + 1) ≤ B * n := Nat.mul_le_mul_left B h
      have : B * a + r < B * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a' ha' => hf a' (by omega)) h]
    · have hn : a = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem ν {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : i < B * n) : (γ B f n).testBit i = (f (i / B)).testBit (i % B) := by
  have hB : 0 < B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · subst h; simp at hi
    · exact h
  have := κ hf (a := i / B) (r := i % B)
    ((Nat.div_lt_iff_lt_mul hB).mpr (by rwa [Nat.mul_comm])) (Nat.mod_lt _ hB)
  rwa [Nat.div_add_mod] at this

theorem τ {B : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ a < n, f a < 2 ^ B) {i : ℕ}
    (hi : B * n ≤ i) : (γ B f n).testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (β2 hf) (Nat.pow_le_pow_right (by norm_num) hi))

theorem δ4 (m B : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    m * γ B f n = γ B (fun a => m * f a) n := by
  induction n with
  | zero => simp [γ]
  | succ n ih => rw [γ, γ, Nat.mul_add, ih, Nat.mul_assoc]

theorem δ5 (B : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    γ B f n + γ B g n = γ B (fun a => f a + g a) n := by
  induction n with
  | zero => simp [γ]
  | succ n ih => rw [γ, γ, γ, ← ih]; ring

def Θ (p a s : ℕ) : Bool := Nat.ble p (8 * (s * a % p)) && Nat.ble (8 * (s * a % p)) (7 * p)

theorem γ5 {p a s : ℕ} :
    Θ p a s = true ↔ p ≤ 8 * (s * a % p) ∧ 8 * (s * a % p) ≤ 7 * p := by
  simp [Θ, Nat.ble_eq]

def ο (p W a : ℕ) : ℕ := γ 1 (fun s => bif Θ p a s then 1 else 0) W

theorem β4 (p W a : ℕ) : ο p W a < 2 ^ W := by
  have := β2 (B := 1) (f := fun s => bif Θ p a s then 1 else 0) (n := W)
    (fun s _ => by cases Θ p a s <;> simp)
  rw [Nat.one_mul] at this
  exact this

theorem γ8 {p W a s : ℕ} (hs : s < W) : (ο p W a).testBit s = Θ p a s := by
  have := κ (B := 1) (f := fun s => bif Θ p a s then 1 else 0) (n := W)
    (fun s _ => by cases Θ p a s <;> simp) hs Nat.zero_lt_one
  simp only [Nat.one_mul, Nat.add_zero] at this
  rw [ο, this]
  cases Θ p a s <;> simp

def TB (p : ℕ) : ℕ := γ (p / 2 + 1 + 1) (ο p (p / 2 + 1)) (p / 2 + 1)
def RR (p : ℕ) : ℕ := γ (p / 2 + 1 + 1) (fun _ => 1) (p / 2 + 1)
def OO (p : ℕ) : ℕ := γ (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1) - 1) (p / 2 + 1)
def GG (p : ℕ) : ℕ := γ (p / 2 + 1 + 1) (fun _ => 2 ^ (p / 2 + 1)) (p / 2 + 1)

theorem Ξ (W : ℕ) : 2 ^ W < 2 ^ (W + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem δ6 (W n : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W) (a : ℕ) (ha : a < n) :
    (γ (W + 1) rows n >>> ((W + 1) * a)) &&& (2 ^ W - 1) = rows a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hb : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => lt_trans (hrow a') (Ξ _)
  rcases Nat.lt_or_ge i W with hi | hi
  · rw [κ hb ha (by omega)]
    simp [hi]
  · simp only [show ¬ (i < W) from by omega, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (hrow a)
      (Nat.pow_le_pow_right (by norm_num) hi))).symm

theorem ε0 (p a : ℕ) (ha : a ≤ p / 2) :
    (TB p >>> ((p / 2 + 1 + 1) * a)) &&& (2 ^ (p / 2 + 1) - 1) = ο p (p / 2 + 1) a :=
  δ6 _ _ _ (fun a => β4 _ _ _) a (by omega)

def υ (T R O G m : ℕ) : ℕ := Nat.xor (Nat.land (Nat.add (Nat.land (Nat.mul m R) T) O) G) G

theorem γ9 (T R O G m : ℕ) : υ T R O G m = ((((m * R) &&& T) + O) &&& G) ^^^ G := rfl

theorem δ7 (v W : ℕ) (hv : v < 2 ^ W) : (v + (2 ^ W - 1)).testBit W = decide (v ≠ 0) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
  rcases Nat.eq_zero_or_pos v with h | h
  · subst h
    rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
    simp
  · have : (v + (2 ^ W - 1)) / 2 ^ W = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    rw [this]
    simp [Nat.pos_iff_ne_zero.mp h]

theorem α4 (W n m : ℕ) (rows : ℕ → ℕ) (hrow : ∀ a, rows a < 2 ^ W)
    (hm : m < 2 ^ W) (a : ℕ) (ha : a < n) :
    (υ (γ (W + 1) rows n) (γ (W + 1) (fun _ => 1) n)
      (γ (W + 1) (fun _ => 2 ^ W - 1) n) (γ (W + 1) (fun _ => 2 ^ W) n) m).testBit
        ((W + 1) * a + W) = decide (m &&& rows a = 0) := by
  have h2 : 2 ^ (W + 1) = 2 * 2 ^ W := by rw [Nat.pow_succ, Nat.mul_comm]
  have hand : ∀ a', m &&& rows a' < 2 ^ W := fun a' => Nat.and_lt_two_pow _ (hrow a')
  have b1 : ∀ a' < n, m < 2 ^ (W + 1) := fun _ _ => by omega
  have b2 : ∀ a' < n, rows a' < 2 ^ (W + 1) := fun a' _ => by have := hrow a'; omega
  have b3 : ∀ a' < n, (m &&& rows a') < 2 ^ (W + 1) := fun a' _ => by have := hand a'; omega
  have hU : (m * γ (W + 1) (fun _ => 1) n) &&& γ (W + 1) rows n =
      γ (W + 1) (fun a' => m &&& rows a') n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, δ4]
    simp only [Nat.mul_one]
    rcases Nat.lt_or_ge i ((W + 1) * n) with hi | hi
    · rw [ν b1 hi, ν b2 hi, ν b3 hi,
        Nat.testBit_and]
    · rw [τ b1 hi, τ b2 hi, τ b3 hi]
      rfl
  have hY : ((m * γ (W + 1) (fun _ => 1) n) &&& γ (W + 1) rows n) +
      γ (W + 1) (fun _ => 2 ^ W - 1) n =
      γ (W + 1) (fun a' => (m &&& rows a') + (2 ^ W - 1)) n := by
    rw [hU, δ5]
  have hb : ∀ a' < n, (m &&& rows a') + (2 ^ W - 1) < 2 ^ (W + 1) := by
    intro a' _
    have := hand a'
    omega
  have hg : ∀ a' < n, 2 ^ W < 2 ^ (W + 1) := fun _ _ => Ξ _
  rw [γ9, Nat.testBit_xor, Nat.testBit_and, hY,
    κ hb ha (by omega), κ hg ha (by omega),
    δ7 _ _ (hand a), Nat.testBit_two_pow_self]
  by_cases h0 : (m &&& rows a) = 0 <;> simp [h0]

theorem β3 (p m a : ℕ) (hm : m < 2 ^ (p / 2 + 1)) (ha : a ≤ p / 2) :
    (υ (TB p) (RR p) (OO p) (GG p) m).testBit ((p / 2 + 1 + 1) * a + (p / 2 + 1)) =
      decide (m &&& ο p (p / 2 + 1) a = 0) :=
  α4 _ _ _ _ (fun a => β4 _ _ _) hm a (by omega)

def Q6 (p : ℕ) (t : List ℕ) : Prop :=
  ∀ (y0 : ℕ) (y : Fin 6 → ℕ), 8 ∣ y0 → y0 % p = 1 →
    (∀ i : Fin 6, y i % p = t.getD i 0) →
    (Finset.univ.filter (fun i : Fin 6 => 2 ∣ y i)).card ≤ 4 →
    (∃ j : Fin 6, y j % 8 = 1) →
    ∃ s : ℕ, (p ≤ s * y0 % (8 * p) ∧ s * y0 % (8 * p) ≤ 7 * p) ∧
      ∀ i : Fin 6, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p

theorem δ0 {p : ℕ} {t : List ℕ} (s : ℕ) (h0 : Θ p 1 s = true)
    (hs : ∀ i < 6, Θ p (t.getD i 0) s = true) : Q6 p t := by
  intro y0 y _ hy0p hy _ _
  refine ⟨8 * s, ?_, fun i => ?_⟩
  · have h1 : 8 * s * y0 % (8 * p) = 8 * (s * y0 % p) := by
      rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
    have h2 : s * y0 % p = s * 1 % p := by
      rw [← hy0p, Nat.mul_mod_mod]
    rw [h1, h2]
    exact γ5.mp h0
  · have h1 : 8 * s * y i % (8 * p) = 8 * (s * y i % p) := by
      rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
    have h2 : s * y i % p = s * t.getD i 0 % p := by
      rw [← hy i, Nat.mul_mod_mod]
    rw [h1, h2]
    exact γ5.mp (hs i i.isLt)

def α1 (p L α β t c : ℕ) : Bool :=
  Nat.ble (L * p) (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) &&
    Nat.ble (8 * ((L * (α * t % p) + p * (β * c % L)) % (L * p))) (7 * (L * p))

theorem γ2 (p L K α β y t c : ℕ) (hL : 0 < L) (hLK : L * K = 8)
    (hyt : y % p = t % p) (hyc : y % L = c % L) (h : α1 p L α β t c = true) :
    p ≤ K * (L * α + p * β) * y % (8 * p) ∧ K * (L * α + p * β) * y % (8 * p) ≤ 7 * p := by
  simp only [α1, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨v, hv⟩ : ∃ v, v = (L * (α * t % p) + p * (β * c % L)) % (L * p) := ⟨_, rfl⟩
  rw [← hv] at h1 h2
  have e1 : L * α * y % (L * p) = L * (α * t % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod, hyt, ← Nat.mul_mod]
  have e2 : p * β * y % (L * p) = p * (β * c % L) := by
    rw [Nat.mul_comm L p, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod, hyc, ← Nat.mul_mod]
  have hres : (L * α + p * β) * y % (L * p) = v := by
    rw [hv, Nat.add_mul, Nat.add_mod, e1, e2]
  have hK8 : 8 * p = K * (L * p) := by rw [← Nat.mul_assoc, Nat.mul_comm K L, hLK]
  have hfin : K * (L * α + p * β) * y % (8 * p) = K * v := by
    rw [hK8, Nat.mul_assoc, Nat.mul_mod_mul_left, hres]
  rw [hfin]
  constructor
  · have : L * p ≤ L * (K * v) := by rw [← Nat.mul_assoc, hLK]; exact h1
    exact Nat.le_of_mul_le_mul_left this hL
  · have : L * (K * v) ≤ L * (7 * p) := by
      rw [← Nat.mul_assoc, hLK, show L * (7 * p) = 7 * (L * p) by ring]; exact h2
    exact Nat.le_of_mul_le_mul_left this hL

def δ1 (p L α β t u : ℕ) : ℕ :=
  (bif α1 p L α β t u then 1 else 0) + (bif α1 p L α β t (u + L / 2) then 2 else 0)

theorem γ4 (p L α β t u b : ℕ) (hb : b < 2) :
    (δ1 p L α β t u).testBit b = α1 p L α β t (u + L / 2 * b) := by
  interval_cases b <;> cases h0 : α1 p L α β t u <;> cases h1 : α1 p L α β t (u + L / 2) <;>
    simp [δ1, h0, h1] <;> decide

def δ8 : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | A :: As, st, acc =>
    δ8 As (2 * st) ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0))

def δ2 (As : List ℕ) : ℕ := δ8 As 1 1

def θ : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 2 * θ bs

def α6 : List ℕ → List ℕ → Bool
  | A :: As, b :: bs => A.testBit b && α6 As bs
  | _, _ => true

theorem ε8 (A acc st : ℕ) (hacc : acc < 2 ^ st) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)) <
      2 ^ (2 * st) := by
  have h1 : (bif A.testBit 0 then acc else 0) < 2 ^ (2 * st) := by
    cases A.testBit 0
    · simp
    · exact lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : (bif A.testBit 1 then acc <<< st else 0) < 2 ^ (2 * st) := by
    cases A.testBit 1
    · simp
    · rw [Nat.shiftLeft_eq, show 2 * st = st + st by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hacc (Nat.two_pow_pos st)
  exact Nat.or_lt_two_pow h1 h2

theorem ε1 (A acc st r b : ℕ) (hacc : acc < 2 ^ st) (hr : r < st) (hb : b < 2) :
    ((bif A.testBit 0 then acc else 0) ||| (bif A.testBit 1 then acc <<< st else 0)).testBit
      (r + st * b) = (A.testBit b && acc.testBit r) := by
  rw [Nat.testBit_or]
  interval_cases b
  · have : (bif A.testBit 1 then acc <<< st else 0).testBit r = false := by
      cases A.testBit 1 <;> simp [Nat.testBit_shiftLeft, show ¬ st ≤ r from by omega]
    rw [Nat.mul_zero, Nat.add_zero, this, Bool.or_false]
    cases A.testBit 0 <;> simp
  · have : (bif A.testBit 0 then acc else 0).testBit (r + st) = false := by
      cases A.testBit 0
      · simp
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hacc
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.mul_one, this, Bool.false_or]
    cases A.testBit 1 <;> simp [Nat.testBit_shiftLeft]

theorem ε2 : ∀ (As bs : List ℕ) (st acc r : ℕ), As.length = bs.length →
    (∀ b ∈ bs, b < 2) → acc < 2 ^ st → r < st →
    (δ8 As st acc).testBit (r + st * θ bs) = (acc.testBit r && α6 As bs) := by
  intro As
  induction As with
  | nil =>
    intro bs st acc r hl _ _ _
    cases bs with
    | nil => simp [δ8, θ, α6]
    | cons b bs => simp at hl
  | cons A As ih =>
    intro bs st acc r hl hbs hacc hr
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hb : b < 2 := hbs b (by simp)
      have hidx : r + st * θ (b :: bs) = (r + st * b) + 2 * st * θ bs := by
        simp only [θ]; ring
      have hr' : r + st * b < 2 * st := by
        have : st * b ≤ st * 1 := Nat.mul_le_mul_left st (by omega)
        omega
      rw [δ8, hidx, ih bs (2 * st) _ (r + st * b) hl (fun b' hb' => hbs b' (by simp [hb']))
        (ε8 A acc st hacc) hr', ε1 A acc st r b hacc hr hb]
      simp only [α6]
      cases A.testBit b <;> cases acc.testBit r <;> simp

theorem α7 (As bs : List ℕ) (hl : As.length = bs.length) (hbs : ∀ b ∈ bs, b < 2) :
    (δ2 As).testBit (θ bs) = α6 As bs := by
  have := ε2 As bs 1 1 0 hl hbs (by norm_num) (by norm_num)
  rw [Nat.zero_add, Nat.one_mul] at this
  rw [δ2, this]
  simp

theorem β5 (A b : ℕ → ℕ) (h : α6 ((List.range 6).map A) ((List.range 6).map b) = true) :
    ∀ i < 6, (A i).testBit (b i) = true := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, α6, Bool.and_eq_true] at h
  intro i hi
  interval_cases i <;> simp_all

theorem Γ (b : ℕ → ℕ) (hb : ∀ i < 6, b i < 2) : θ ((List.range 6).map b) < 64 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, θ]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  omega

theorem α2 (b : ℕ → ℕ) (hb : ∀ i < 6, b i < 2) (i : ℕ) (hi : i < 6) :
    (θ ((List.range 6).map b) >>> i) % 2 = b i := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, θ, Nat.shiftRight_eq_div_pow]
  have := hb 0 (by norm_num); have := hb 1 (by norm_num); have := hb 2 (by norm_num)
  have := hb 3 (by norm_num); have := hb 4 (by norm_num); have := hb 5 (by norm_num)
  interval_cases i <;> simp <;> omega

def α8 (p d : ℕ) : ℕ := p / 8 + 1 + (d - 1) % (p / 2 - p / 8)
def α9 (p d : ℕ) : ℕ := 2 * ((d - 1) / (p / 2 - p / 8)) + 1

def δ9 (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (d : ℕ) : List ℕ :=
  (List.range 6).map (fun i => δ1 p L (α8 p d) (α9 p d) (t.getD i 0) (u i))

def β0 (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (d : ℕ) : ℕ :=
  bif α1 p L (α8 p d) (α9 p d) 1 0 then δ2 (δ9 p L t u d) else 0

def Δ (p L : ℕ) (t : List ℕ) (u : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => β0 p L t u d ||| ih) ds

theorem Φ {p L : ℕ} {t : List ℕ} {u : ℕ → ℕ} {g : ℕ} :
    ∀ ds : List ℕ, (Δ p L t u ds).testBit g = true →
      ∃ d, (β0 p L t u d).testBit g = true := by
  intro ds
  induction ds with
  | nil => intro h; simp [Δ] at h
  | cons d ds ih =>
    intro h
    have h' : (β0 p L t u d ||| Δ p L t u ds).testBit g = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨d, h'⟩
    · exact ih h'

theorem β9 {p L : ℕ} {t : List ℕ} {u b : ℕ → ℕ} {d : ℕ} (hb : ∀ i < 6, b i < 2)
    (h : (β0 p L t u d).testBit (θ ((List.range 6).map b)) = true) :
    α1 p L (α8 p d) (α9 p d) 1 0 = true ∧
      ∀ i < 6, α1 p L (α8 p d) (α9 p d) (t.getD i 0) (u i + L / 2 * b i) = true := by
  unfold β0 at h
  cases h0 : α1 p L (α8 p d) (α9 p d) 1 0
  · rw [h0] at h; simp at h
  · rw [h0, cond_true, δ9, α7 _ _ (by simp) (by simpa using fun i hi => hb i hi)] at h
    refine ⟨rfl, fun i hi => ?_⟩
    rw [← γ4 _ _ _ _ _ _ _ (hb i hi)]
    exact β5 _ _ h i hi

def ρ (w : ℕ → ℕ) : ℕ :=
  (2 ^ 64 - 1) ^^^ δ2 ((List.range 6).map (fun i => bif Nat.beq (w i) 1 then 2 else 3))

theorem α3 {w b : ℕ → ℕ} (hb : ∀ i < 6, b i < 2) (i : ℕ) (hi : i < 6) (hw : w i = 1)
    (hbi : b i = 0) : (ρ w).testBit (θ ((List.range 6).map b)) = true := by
  have hlt := Γ b hb
  rw [ρ, Nat.testBit_xor, α7 _ _ (by simp) (by simpa using fun i hi => hb i hi)]
  have h1 : (2 ^ 64 - 1).testBit (θ ((List.range 6).map b)) = true := by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hlt
  have h2 : α6 ((List.range 6).map (fun i => bif Nat.beq (w i) 1 then 2 else 3))
      ((List.range 6).map b) = false := by
    by_contra hc
    rw [Bool.not_eq_false] at hc
    have := β5 _ _ hc i hi
    rw [hw, hbi] at this
    simp at this
  rw [h1, h2]
  rfl

def γ0 : ℕ := 0xfffffffefffefee8

theorem γ6 : ∀ g < 64,
    (Finset.univ.filter (fun i : Fin 6 => g.testBit i = false)).card ≤ 4 →
    γ0.testBit g = true := by
  decide +kernel

def α0 (R : ℕ) : ℕ → ℕ → List ℕ × ℕ
  | 0, n => ([], n)
  | k + 1, n =>
    let d := n % R
    let q := n / R
    bif Nat.beq d 0 then ([], q) else
      let r := α0 R k q
      (d :: r.1, r.2)

def β6 (p : ℕ) (t : List ℕ) (v : ℕ → ℕ) (n : ℕ) : Option ℕ :=
  let b8 := α0 (4 * (p / 2 - p / 8) + 1) 32 n
  let om := ρ v
  bif Nat.beq (om &&& Δ p 8 t v b8.1) om then some b8.2 else none

def γ7 (p : ℕ) (t : List ℕ) (g2 n : ℕ) : Option ℕ :=
  let u : ℕ → ℕ := fun i => (g2 >>> i) % 2
  let b4 := α0 (2 * (p / 2 - p / 8) + 1) 32 n
  let om := ρ u
  let U := om ^^^ (om &&& Δ p 4 t u b4.1)
  bif Nat.beq U 0 then some b4.2 else
    ξ (fun g4 m =>
      bif U.testBit g4 then β6 p t (fun i => u i + 2 * ((g4 >>> i) % 2)) m
      else some m) 64 0 b4.2

def ψ (p : ℕ) (t : List ℕ) (n : ℕ) : Option ℕ :=
  let b2 := α0 (p / 2 - p / 8 + 1) 32 n
  let U := γ0 ^^^ (γ0 &&& Δ p 2 t (fun _ => 0) b2.1)
  bif Nat.beq U 0 then some b2.2 else
    ξ (fun g2 m =>
      bif U.testBit g2 then γ7 p t g2 m else some m) 64 0 b2.2

theorem γ3 {T O g : ℕ} (hT : T.testBit g = true) (hO : O.testBit g = false) :
    (T ^^^ (T &&& O)).testBit g = true := by
  rw [Nat.testBit_xor, Nat.testBit_and, hT, hO]; rfl

theorem β7 {p : ℕ} {t : List ℕ} {n n' : ℕ} (hl : ψ p t n = some n') :
    Q6 p t := by
  intro y0 y hy08 hy0p hy h2hi hj1
  let yf : ℕ → ℕ := fun i => if h : i < 6 then y ⟨i, h⟩ else 0
  have hyf : ∀ i : Fin 6, yf i = y i := fun i => by simp [yf, i.isLt]
  have fin : ∀ (L K α β : ℕ), 0 < L → L * K = 8 →
      α1 p L α β 1 0 = true →
      (∀ i < 6, α1 p L α β (t.getD i 0) (yf i % L) = true) →
      ∃ s : ℕ, (p ≤ s * y0 % (8 * p) ∧ s * y0 % (8 * p) ≤ 7 * p) ∧
        ∀ i : Fin 6, p ≤ s * y i % (8 * p) ∧ s * y i % (8 * p) ≤ 7 * p := by
    intro L K α β hL hLK hok0 hok
    refine ⟨K * (L * α + p * β), ?_, fun i => ?_⟩
    · have hLy0 : L ∣ y0 := dvd_trans ⟨K, hLK.symm⟩ hy08
      exact γ2 p L K α β y0 1 0 hL hLK
        (by rw [← hy0p, Nat.mod_mod])
        (by rw [Nat.mod_eq_zero_of_dvd hLy0, Nat.zero_mod]) hok0
    · have := hok i i.isLt
      rw [hyf i] at this
      exact γ2 p L K α β (y i) (t.getD i 0) (y i % L) hL hLK
        (by rw [← hy i, Nat.mod_mod]) (by rw [Nat.mod_mod]) this
  let b2 : ℕ → ℕ := fun i => yf i % 2
  have hb2 : ∀ i < 6, b2 i < 2 := fun i _ => Nat.mod_lt _ (by norm_num)
  set g2 := θ ((List.range 6).map b2)
  have hg2_lt : g2 < 64 := Γ b2 hb2
  have hbit2 : ∀ i < 6, (g2 >>> i) % 2 = yf i % 2 := fun i hi => α2 b2 hb2 i hi
  have hT2 : γ0.testBit g2 = true := by
    have hcard : (Finset.univ.filter (fun i : Fin 6 => g2.testBit i = false)).card =
        (Finset.univ.filter (fun i : Fin 6 => 2 ∣ y i)).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.testBit_eq_decide_div_mod_eq,
        decide_eq_false_iff_not]
      have := hbit2 i i.isLt
      rw [Nat.shiftRight_eq_div_pow, hyf i] at this
      rw [this, Nat.dvd_iff_mod_eq_zero]
      have := Nat.mod_lt (y i) (show 0 < 2 by norm_num)
      omega
    exact γ6 g2 hg2_lt (by omega)
  let r2 := α0 (p / 2 - p / 8 + 1) 32 n
  by_cases hc2 : (Δ p 2 t (fun _ => 0) r2.1).testBit g2 = true
  · obtain ⟨d, hd⟩ := Φ _ hc2
    obtain ⟨h0, hs⟩ := β9 hb2 hd
    exact fin 2 4 (α8 p d) (α9 p d) (by norm_num) (by norm_num) h0
      (fun i hi => by simpa [b2] using hs i hi)
  rw [Bool.not_eq_true] at hc2
  set U2 := γ0 ^^^ (γ0 &&& Δ p 2 t (fun _ => 0) r2.1)
  have hin2 : U2.testBit g2 = true := γ3 hT2 hc2
  change (bif Nat.beq U2 0 then some r2.2 else
    ξ (fun g m => bif U2.testBit g then γ7 p t g m else some m) 64 0 r2.2) = some n' at hl
  cases hU20 : Nat.beq U2 0
  · rw [hU20, cond_false] at hl
    have h4 := η
      (P := fun g => U2.testBit g = true → ∃ m m', γ7 p t g m = some m')
      (fun g s s' hs hg => by rw [hg, cond_true] at hs; exact ⟨s, s', hs⟩)
      64 0 r2.2 n' hl g2 (Nat.zero_le _) (by omega) hin2
    obtain ⟨m, m', hm⟩ := h4
    set u : ℕ → ℕ := fun i => (g2 >>> i) % 2
    have hu' : ∀ i < 6, u i = yf i % 2 := fun i hi => hbit2 i hi
    let b4 : ℕ → ℕ := fun i => (yf i % 4) / 2
    have hb4 : ∀ i < 6, b4 i < 2 := fun i _ => by simp only [b4]; omega
    set g4 := θ ((List.range 6).map b4)
    have hg4_lt : g4 < 64 := Γ b4 hb4
    obtain ⟨j1, hj1⟩ := hj1
    have h8j : yf j1 % 8 = 1 := by rw [hyf j1]; exact hj1
    have hT4 : (ρ u).testBit g4 = true :=
      α3 hb4 j1 j1.isLt (by rw [hu' j1 j1.isLt]; omega) (by simp only [b4]; omega)
    let r4 := α0 (2 * (p / 2 - p / 8) + 1) 32 m
    by_cases hc4 : (Δ p 4 t u r4.1).testBit g4 = true
    · obtain ⟨d, hd⟩ := Φ _ hc4
      obtain ⟨h0, hs⟩ := β9 hb4 hd
      refine fin 4 2 (α8 p d) (α9 p d) (by norm_num) (by norm_num) h0 (fun i hi => ?_)
      have e : u i + 4 / 2 * b4 i = yf i % 4 := by rw [hu' i hi]; simp only [b4]; omega
      rw [← e]; exact hs i hi
    rw [Bool.not_eq_true] at hc4
    set U4 := ρ u ^^^ (ρ u &&& Δ p 4 t u r4.1)
    have hin4 : U4.testBit g4 = true := γ3 hT4 hc4
    change (bif Nat.beq U4 0 then some r4.2 else
      ξ (fun g k => bif U4.testBit g then β6 p t (fun i => u i + 2 * ((g >>> i) % 2)) k
        else some k) 64 0 r4.2) = some m' at hm
    cases hU40 : Nat.beq U4 0
    · rw [hU40, cond_false] at hm
      have h8' := η
        (P := fun g => U4.testBit g = true → ∃ k k',
          β6 p t (fun i => u i + 2 * ((g >>> i) % 2)) k = some k')
        (fun g s s' hs hg => by rw [hg, cond_true] at hs; exact ⟨s, s', hs⟩)
        64 0 r4.2 m' hm g4 (Nat.zero_le _) (by omega) hin4
      obtain ⟨k, k', hk⟩ := h8'
      have hbit4 : ∀ i < 6, (g4 >>> i) % 2 = b4 i := fun i hi => α2 b4 hb4 i hi
      set v : ℕ → ℕ := fun i => u i + 2 * ((g4 >>> i) % 2)
      have hv' : ∀ i < 6, v i = yf i % 4 := fun i hi => by
        simp only [v, hbit4 i hi, hu' i hi, b4]; omega
      let b8 : ℕ → ℕ := fun i => (yf i % 8) / 4
      have hb8 : ∀ i < 6, b8 i < 2 := fun i _ => by simp only [b8]; omega
      have hT8 : (ρ v).testBit (θ ((List.range 6).map b8)) = true :=
        α3 hb8 j1 j1.isLt (by rw [hv' j1 j1.isLt]; omega) (by simp only [b8]; omega)
      simp only [β6] at hk
      cases hcb8 : Nat.beq (ρ v &&& Δ p 8 t v (α0 (4 * (p / 2 - p / 8) + 1) 32 k).1) (ρ v)
      · rw [hcb8, cond_false] at hk; simp at hk
      have hsub := Nat.eq_of_beq_eq_true hcb8
      have hc8 : (Δ p 8 t v (α0 (4 * (p / 2 - p / 8) + 1) 32 k).1).testBit
          (θ ((List.range 6).map b8)) = true := by
        have := congrArg (fun z => z.testBit (θ ((List.range 6).map b8))) hsub
        simp only [Nat.testBit_and, hT8, Bool.true_and] at this
        exact this
      obtain ⟨d, hd⟩ := Φ _ hc8
      obtain ⟨h0, hs⟩ := β9 hb8 hd
      refine fin 8 1 (α8 p d) (α9 p d) (by norm_num) (by norm_num) h0 (fun i hi => ?_)
      have e : v i + 8 / 2 * b8 i = yf i % 8 := by rw [hv' i hi]; simp only [b8]; omega
      rw [← e]; exact hs i hi
    · exfalso
      have hzero := Nat.eq_of_beq_eq_true hU40
      rw [hzero] at hin4; simp at hin4
  · exfalso
    have hzero := Nat.eq_of_beq_eq_true hU20
    rw [hzero] at hin2; simp at hin2

def Ψ (p : ℕ) (t : List ℕ) (st : ℕ × List ℕ) : Option (ℕ × List ℕ) :=
  match st with
  | (0, []) => none
  | (0, c :: cs) =>
    match ψ p t c with
    | none => none
    | some c' => some (c', cs)
  | (c + 1, cs) =>
    match ψ p t (c + 1) with
    | none => none
    | some c' => some (c', cs)

theorem γ1 {p : ℕ} {t : List ℕ} {st st' : ℕ × List ℕ}
    (h : Ψ p t st = some st') : Q6 p t := by
  rcases st with ⟨c, cs⟩
  rcases c with _ | c
  · rcases cs with _ | ⟨c0, cs0⟩
    · simp [Ψ] at h
    · simp only [Ψ] at h
      rcases hl : ψ p t c0 with _ | c'
      · rw [hl] at h; simp at h
      · exact β7 hl
  · simp only [Ψ] at h
    rcases hl : ψ p t (c + 1) with _ | c'
    · rw [hl] at h; simp at h
    · exact β7 hl

def ε (p lo n : ℕ) (cs : List ℕ) : Option (ℕ × List ℕ) :=
  let h := p / 2
  let T := TB p
  let R := RR p
  let O := OO p
  let G := GG p
  let B := h + 1 + 1
  let M := 2 ^ (h + 1) - 1
  let m0 := Nat.land (Nat.shiftRight T (Nat.mul B 1)) M
  ξ (fun a1 s =>
    let m1 := Nat.land m0 (Nat.land (Nat.shiftRight T (Nat.mul B a1)) M)
    ξ (fun a2 s =>
      let m2 := Nat.land m1 (Nat.land (Nat.shiftRight T (Nat.mul B a2)) M)
      ξ (fun a3 s =>
        let m3 := Nat.land m2 (Nat.land (Nat.shiftRight T (Nat.mul B a3)) M)
        ξ (fun a4 s =>
          let m4 := Nat.land m3 (Nat.land (Nat.shiftRight T (Nat.mul B a4)) M)
          ξ (fun a5 s =>
            let K := Nat.shiftRight
              (υ T R O G (Nat.land m4 (Nat.land (Nat.shiftRight T (Nat.mul B a5)) M)))
              (Nat.mul B a5)
            bif Nat.beq K 0 then some s else
            ξ (fun a6 s =>
              bif K.testBit ((h + 1 + 1) * (a6 - a5) + (h + 1)) then
                Ψ p [a1, a2, a3, a4, a5, a6] s
              else some s) (h + 1 - a5) a5 s)
          (h + 1 - a4) a4 s)
        (h + 1 - a3) a3 s)
      (h + 1 - a2) a2 s)
    (h + 1 - a1) a1 s)
  n lo (0, cs)

theorem δ3 {p a1 a2 a3 a4 a5 a6 : ℕ}
    (hne : ο p (p / 2 + 1) 1 &&& ο p (p / 2 + 1) a1 &&& ο p (p / 2 + 1) a2 &&&
      ο p (p / 2 + 1) a3 &&& ο p (p / 2 + 1) a4 &&& ο p (p / 2 + 1) a5 &&&
      ο p (p / 2 + 1) a6 ≠ 0) :
    Q6 p [a1, a2, a3, a4, a5, a6] := by
  obtain ⟨s, hs⟩ := Nat.exists_testBit_of_ne_zero hne
  have hsW : s < p / 2 + 1 := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (β4 p (p / 2 + 1) a6)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h)))
    simp [Nat.testBit_and, this] at hs
  simp only [Nat.testBit_and, Bool.and_eq_true, γ8 hsW] at hs
  obtain ⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hs
  refine δ0 s g0 (fun i hi => ?_)
  interval_cases i <;> simpa

theorem δ {p lo n : ℕ} {cs : List ℕ} {st' : ℕ × List ℕ}
    (h : ε p lo n cs = some st') :
    ∀ a1 a2 a3 a4 a5 a6, lo ≤ a1 → a1 < lo + n → 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q6 p [a1, a2, a3, a4, a5, a6] := by
  simp only [ε] at h
  have hra : ∀ a ≤ p / 2,
      Nat.land (Nat.shiftRight (TB p) (Nat.mul (p / 2 + 1 + 1) a)) (2 ^ (p / 2 + 1) - 1) =
        ο p (p / 2 + 1) a :=
    fun a ha => ε0 p a ha
  intro a1 a2 a3 a4 a5 a6 hlo hhi h1 h12 h23 h34 h45 h56 h6
  refine η (P := fun b1 => 1 ≤ b1 → ∀ b2 b3 b4 b5 b6, b1 ≤ b2 → b2 ≤ b3 → b3 ≤ b4 →
      b4 ≤ b5 → b5 ≤ b6 → b6 ≤ p / 2 → Q6 p [b1, b2, b3, b4, b5, b6]) ?_ n lo (0, cs) st' h a1 hlo hhi
      h1 a2 a3 a4 a5 a6 h12 h23 h34 h45 h56 h6
  intro b1 s1 s1' hs1 hb1 b2 b3 b4 b5 b6 g12 g23 g34 g45 g56 g6
  refine η (P := fun c2 => ∀ c3 c4 c5 c6, c2 ≤ c3 → c3 ≤ c4 → c4 ≤ c5 → c5 ≤ c6 →
      c6 ≤ p / 2 → Q6 p [b1, c2, c3, c4, c5, c6]) ?_ _ b1 s1 s1' hs1 b2 g12 (by omega)
      b3 b4 b5 b6 g23 g34 g45 g56 g6
  intro c2 s2 s2' hs2 c3 c4 c5 c6 k23 k34 k45 k56 k6
  refine η (P := fun d3 => ∀ d4 d5 d6, d3 ≤ d4 → d4 ≤ d5 → d5 ≤ d6 → d6 ≤ p / 2 →
      Q6 p [b1, c2, d3, d4, d5, d6]) ?_ _ c2 s2 s2' hs2 c3 k23 (by omega) c4 c5 c6 k34 k45 k56 k6
  intro d3 s3 s3' hs3 d4 d5 d6 l34 l45 l56 l6
  refine η (P := fun e4 => ∀ e5 e6, e4 ≤ e5 → e5 ≤ e6 → e6 ≤ p / 2 →
      Q6 p [b1, c2, d3, e4, e5, e6]) ?_ _ d3 s3 s3' hs3 d4 l34 (by omega) d5 d6 l45 l56 l6
  intro e4 s4 s4' hs4 e5 e6 m45 m56 m6
  refine η (P := fun f5 => ∀ f6, f5 ≤ f6 → f6 ≤ p / 2 →
      Q6 p [b1, c2, d3, e4, f5, f6]) ?_ _ e4 s4 s4' hs4 e5 m45 (by omega) e6 m56 m6
  intro f5 s5 s5' hs5 f6 n56 n6
  have hb1h : b1 ≤ p / 2 := by omega
  have hc2h : c2 ≤ p / 2 := by omega
  have hd3h : d3 ≤ p / 2 := by omega
  have he4h : e4 ≤ p / 2 := by omega
  have hf5h : f5 ≤ p / 2 := by omega
  rw [hra 1 (by omega), hra b1 hb1h, hra c2 hc2h, hra d3 hd3h, hra e4 he4h, hra f5 hf5h] at hs5
  set m5 := Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (ο p (p / 2 + 1) 1)
    (ο p (p / 2 + 1) b1)) (ο p (p / 2 + 1) c2)) (ο p (p / 2 + 1) d3))
    (ο p (p / 2 + 1) e4)) (ο p (p / 2 + 1) f5)
  set K := Nat.shiftRight (υ (TB p) (RR p) (OO p) (GG p) m5) (Nat.mul (p / 2 + 1 + 1) f5)
  have hm5lt : m5 < 2 ^ (p / 2 + 1) := Nat.and_lt_two_pow _ (β4 _ _ _)
  have hK : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) =
        decide (m5 &&& ο p (p / 2 + 1) a6 = 0) := by
    intro a6 ha6 ha6'
    show ((υ (TB p) (RR p) (OO p) (GG p) m5) >>> ((p / 2 + 1 + 1) * f5)).testBit _ = _
    rw [Nat.testBit_shiftRight, ← β3 p m5 a6 hm5lt ha6']
    congr 1
    have : (p / 2 + 1 + 1) * a6 = (p / 2 + 1 + 1) * f5 + (p / 2 + 1 + 1) * (a6 - f5) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' ha6]
    omega
  have hgood : ∀ a6, f5 ≤ a6 → a6 ≤ p / 2 →
      K.testBit ((p / 2 + 1 + 1) * (a6 - f5) + (p / 2 + 1)) = false →
        Q6 p [b1, c2, d3, e4, f5, a6] := by
    intro a6 ha6 ha6' hf
    rw [hK a6 ha6 ha6'] at hf
    exact δ3 (of_decide_eq_false hf)
  cases hk0 : Nat.beq K 0
  · rw [hk0, cond_false] at hs5
    refine η (P := fun g6 => f5 ≤ g6 → g6 ≤ p / 2 → Q6 p [b1, c2, d3, e4, f5, g6]) ?_ _
      f5 s5 s5' hs5 f6 n56 (by omega) n56 n6
    intro g6 s6 s6' hs6 hg6 hg6'
    cases hbit : K.testBit ((p / 2 + 1 + 1) * (g6 - f5) + (p / 2 + 1))
    · exact hgood g6 hg6 hg6' hbit
    · rw [hbit, cond_true] at hs6
      exact γ1 hs6
  · have hk : K = 0 := Nat.eq_of_beq_eq_true hk0
    exact hgood f6 n56 n6 (by rw [hk]; simp)

theorem Ω : ∀ (i0 i : Fin 7), i ≠ i0 → ∃ k : Fin 6, i0.succAbove k = i := by
  decide

theorem α5 (p : ℕ)
    (hQ : ∀ a1 a2 a3 a4 a5 a6, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
      a4 ≤ a5 → a5 ≤ a6 → a6 ≤ p / 2 → Q6 p [a1, a2, a3, a4, a5, a6]) :
    ∀ z : Fin 7 → ℕ,
      (∀ i, z i < 8 * p ∧ 1 ≤ z i % p ∧ z i % p ≤ p / 2) →
      (Finset.univ.filter fun i => 2 ∣ z i).card ≤ 5 →
      (∃ i, 8 ∣ z i ∧ z i % p = 1) →
      (∃ j, z j % 8 = 1) →
      ∃ t, ∀ i, p ≤ t * z i % (8 * p) ∧ t * z i % (8 * p) ≤ 7 * p := by
  intro z hz he ⟨i0, hi8, hip⟩ ⟨j0, hj8⟩
  let w : Fin 6 → ℕ := fun k => z (i0.succAbove k)
  let σ : Equiv.Perm (Fin 6) := Tuple.sort (fun k => w k % p)
  let y : Fin 6 → ℕ := fun k => w (σ k)
  let a : Fin 6 → ℕ := fun k => y k % p
  have hm : Monotone a := Tuple.monotone_sort (fun k => w k % p)
  have ha1 : 1 ≤ a 0 := (hz (i0.succAbove (σ 0))).2.1
  have ha6 : a 5 ≤ p / 2 := (hz (i0.succAbove (σ 5))).2.2
  have hQ' := hQ (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) ha1
    (hm (by decide : (0 : Fin 6) ≤ 1)) (hm (by decide : (1 : Fin 6) ≤ 2))
    (hm (by decide : (2 : Fin 6) ≤ 3)) (hm (by decide : (3 : Fin 6) ≤ 4))
    (hm (by decide : (4 : Fin 6) ≤ 5)) ha6
  have hy_res : ∀ k : Fin 6, y k % p = [a 0, a 1, a 2, a 3, a 4, a 5].getD k 0 := by
    intro k; fin_cases k <;> rfl
  have hy_even : (Finset.univ.filter (fun k : Fin 6 => 2 ∣ y k)).card ≤ 4 := by
    let emb : Fin 6 ↪ Fin 7 :=
      ⟨fun k => i0.succAbove (σ k), (Fin.succAbove_right_injective).comp σ.injective⟩
    have hsub : (Finset.univ.filter (fun k : Fin 6 => 2 ∣ y k)).map emb ⊆
        (Finset.univ.filter (fun i : Fin 7 => 2 ∣ z i)).erase i0 := by
      intro i hi
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨k, hk, rfl⟩ := hi
      exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne i0 (σ k),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    have hi0_mem : i0 ∈ Finset.univ.filter (fun i : Fin 7 => 2 ∣ z i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_trans (by decide : 2 ∣ 8) hi8⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_erase_of_mem hi0_mem] at hcard
    omega
  have hy_one : ∃ k : Fin 6, y k % 8 = 1 := by
    have hj_ne : j0 ≠ i0 := by
      intro h; subst h
      have := Nat.mod_eq_zero_of_dvd hi8
      omega
    obtain ⟨k', hk'⟩ := Ω i0 j0 hj_ne
    refine ⟨σ.symm k', ?_⟩
    show z (i0.succAbove (σ (σ.symm k'))) % 8 = 1
    rw [σ.apply_symm_apply, hk']
    exact hj8
  obtain ⟨s, hs0, hsy⟩ := hQ' (z i0) y hi8 hip hy_res hy_even hy_one
  refine ⟨s, fun i => ?_⟩
  rcases eq_or_ne i i0 with rfl | hne
  · exact hs0
  · obtain ⟨k', rfl⟩ := Ω i0 i hne
    have := hsy (σ.symm k')
    simpa [y, w] using this

theorem c0 : ε 61 1 4
    [0x2d76c64693b1580be6cbd7ea1f33a990387f9a2527df47f5caa125f4ef224add68c502987f35728d9bd74b7bc2e4533b8a0bd701d4949b023d7ebb98b0e5fe055e17575f2fd82f1f8bd7aa53eb4b0bfa5b9b2e502d528d34a0674b8f175a5e9cc741412ad95d017f99bf4e5acc96bc06db21f8003d1f3a182f295d4ad95480b9829de4df056a11615621fdb387a8c81be5612e04672acfafbc4c3c25381df40ee1dba3d4d65bf1e32d0edac73f8ec0f4e2c01cf867b9737cf32d1845b1b76adfd3c2bdd520c6e31ec599038487a2a4a7694d956ca5226a0d74714c6ee1022d8962918058daff1683401319ed851e0bf0b77cfb59f0e8621e4ad3891355fbdc24ef32ac448a9a6bf69cb25df803792d412e3a7607adb79f001
    ,0x5b10d18925a68f6db48de98242744e5c5c4f2f050e6b4f49f0bdf493c9159044670a335949d9011efaeac5f4bbcd7865c627aced8d8c0e88551268b29f8a2d6aa17595d26512a17f34e85ef9d9638a98f7022de8ac8d33013e0c627b20e9504e8a4abf56b581bd9ef8f2832f22822ef872415a1513bd14dfc14f4ae558f219189a339d53132204350baee6779c92c6f87ff42d7dba534d2ed0a6305d3c246ce8bbb51ae16715895c28b1c77443eecfd3418c9a4a0aa4e560bf88bf73362972d55023956bd8917c07e31101286edc9eda6006c25f1872ef68c52df819d0260f10d6f883b1f9fe005838eb8b9635536cb3926e0f9651abfdd56b7e8cf956ecfd92a3956bad11609bc7f34582c3199871d64236f943915b2fd8bb0444ded9118845f94c0c0b43d721
    ,0x45a00856fe94b211badb88b6fced668d4353a92be7831bd7a1457c2cf9970d78ecb9e6026e5423dd72fddc6122da95da727d93b4fdefc746d0f2c9e8509051fa6aaa490cd597a40afd6fadae7d8384cd42386770edf63f526499bc4f8a7449eb65409dd532985358fe698df73620b14c4500b96efc364393a1de8dd713c451862eef1682ff32cdcdc723c920c3323884a8a0665d5c7da86eccffa0e67775df810646affeee58506830bcc015426a51885d2837fbff4fd531727282a6935f83c85e5d4a1b4c1fe6728eb3172b0a9aa3836455947a2f8082a3a688915a0cd3f3286d7d6acffea8a5c1c29794e8e2c293017e5c82078df814986516178a704dc55c276438125b8a68079ad7ba3cf66b32c480e3cf652d6cc10e0621ab1aa76794e45a7a424fd3ccd986a80ab2eeb8f961e53
    ,0x31ce41682e157bc613377aa089da69bddf63203da6f49b32dca6069843765aad59982999b84b1086f0dc55597765a781aaa12e53429cf8216b7ef578705cafa3bffe22b2166e1a2aea55df831c7016c28fd49d87884ba92a2c174100a464cf5b2a19e8d46a777610b374e4c2e8c883abd43f0343beade5da3290baf7d1a96dd469df269af2ce82561134a6b531c782602381ae916b0e57364c393d2d4095f74f6fd9d52adc2101c30896cada5ff0277bd009a00fc2100d47581eea73e65c78827aa4114b65b32f727ffcee9ddd2fa62db0751803f88c2cd4c974ba1ee51363f132f39e714a06fa0d23fe3ccf37d853bc022fca07aa830855bb347b68f2d8cc10282352057e48d5929898107e7a7eed54a130e600ac77a711e9ffc1
    ,0x1bcaa87ea1eca9bdd3c3287ef1b5c3812295e30c3fac183871a1684e5454f351dfa562f0f24aa5f584455af52803923faaf908fc056a60cbcf5d28f6e512d13d96502a3e8a8618e26072e58ec7889899b9885a5572a176b3674f085fc8aa014aeb29d69631f99a9da7942ebd1975df001c0add2b40ebf2116667d03d1be45a11d9e2049f72264dd0678b9d7fbe11988bb09c46b174b9776e5a58b1ae15ca91982b708d2ab0cdd9f108ed347dd8317f5a94a6a8555a59b817bbe767267c83487576271cb03b7ff7b5f52e7f0e703983fdf95bb7c33ff3df1fd9e68c7817ab7a22c7f014687a1fd224c78add1d90f46fb3b9a2db696292335047c5945e6baa066355e2cb56e5ad94cc5230e8add0fa40b56a2865d732c6a7e234411a1162ae9c00e288ec9ec464c4cf309d22274e2a66ef3dc2094afb2be447baf67c7d089aa7570e17c4de7b9f2a53caa1ecc727931583f6a6aca9176e8bb839dd87a6ee
    ,0x200aa98ae125fe779a59ab5eb337a524a3bb59311e0ee7be56a73600394db2d86ba3bb0447548091c73498fc8058c5ee112dec8621a55cf83c82ed297ca65ef981277d1aeb230b0d246a63191b6f99230345f92d3e103a0b1c801fd7f52808fe1f8690b1cbed851aeefa8912dba22383fff4069d54460a66c182662fe3a7f3159e6d3c7eeae091ec1460527ea996838bdd8a4f091b0d002b438358e3214b0e5336d8b44a6c9ebeb1024b0010adf24bb6dcfe1a38b3769d82a0cdfd0d4bc3c71224e417747d92a006d915b37de7e4c6ef4d65add7a05d8dfdee28a67e4dddaa2a063dce74487e87aee830e3decd08ba03873c2f4c823cf73ead8e488b887036d834c8e741de281ed72f260d9e44a5f5f9906076a095f72fb34b
    ,0x5153c625186c697857ebb8383e8d287ba0ef6f0a5329399b13302865aaf67a93c66be87c0968e7994d5d40ed86a60509e62464a2d31f1d29270369147f258adfdd48d67c6154356a55d3cf045697926e3ed3b9ecd5334562f7f3aa06cb9e2acde45984bf4409e13549c458ae9fb15061f35579a3a1972b9b1631a4925f02853e65733ea18bfcd4788d58b7fa0d7543ecb2b4fab06daebe37ca490ae40bc1349de7018fa8bc865041ac055c5bec96941960daea29c3e293cfbf05a75be565c6aa22ee6f258a9caa880dbb8bb3a36aa3c0d00931c4cb6cdfc14c4e5e4e21925a5de1b27f4e7dea0c1e096e4a8d32badd6f79bddee422e52925f640e856ddfc6f4cb839c743920853
    ,0x3087a945da5a28b4bacae266781d2ae7b1302896ecaab0688abe2a9fd2a317812204817626449a3b0e9aeb95061bafe0b3b47ae91131173f1cd7ff13c6a762f803fb54327bb583d610a39227df03d23868d888825d5aea394ca78779b29ab863e66ba48d429f588bab010e62f85a9b7878627c4ce000c5188f535df9bc67e6114f3c1859afa5b6e818bdc86bf96dd351b38bab2d336ae53ccf5d5ba5bc76c5657819962d8593b5f11c7ed6149da10354b6b81c0d4e11527e1034bc4b14767cfb00afe29bab9316ce30495aafda2b0920f7f6ea862d13314d79193936de6ff3609596fcd123e80b6690bcecab55c46bb11ab74bb0d304965bac282bacaca4880997a2bb8d9f1ef0d1d37c4b709aae601eecac1cc8494df44
    ,0x14715837a8d43e13ae2ee14a528473e6958ea3d783eaab45589b6c1c6a306d591ba2cf3495bb30b724995d27c0790aa93f2585aa81e8572eeb386a6ea6d6cb97926ba8d163fb81fba59e4990797e5b7524] = some (0, []) := by
  decide +kernel

theorem c1 : ε 61 5 5
    [0x471bba42286f88ddf6cc08ee624a564689a659a86e77e4ef14497f399cc1d88b99f9a4860d3d640d2e8197953387dd4a327d2b5a2098ba4c93295035a5a7c2f50fe0a47d73fb68c382f6b0842c989424d45548956171faa0f6805a7a2cca04f56a9414755b10eec7474f6ba24499bc5d66ea914db10ba8b88d43248f14f077924647bad07cec1b2d787b387ad142c0b070c3383644b37d59f6244e6400898eabd0cc7a110cd22677af6693ce7443776b7f893769663c68acd75a03090d4523e76ecc6f17edeaed1be9110341460cc4a62fe62fd8aff28b0f3f0679f115cac9dec2fea01a46290e0f6ea541f9c285754ccf1e89eb0b6a8b20b282e371b1b90f179762fc7203aa9b302e7b96af57fe3b335fb
    ,0x329f8ca1fb309f44f75a77455b7bfe7bd0449c9cd409a42b2d519ee5b9be1d738d4eac31e5a17c0854a55c4be0b2089e038220c7c89e6b206cc82718d3313c6fafd69870e5c8145fc1b57ce0644dbbadb1eeeeef244080e7c06787c97d3398695a23831cd88122418ac493b3c442566e77cf257b36b2cd8777e539c9e10b190b4e804bc2602022d17dad8a534cfff68ada32378df1eed168e43fa9b7398f238bc8a13a3c55250cb1efe7cc2aab5dba2bdbff46733e02a7c13e6291471ccd2cbdadc3f030341cfd4a40cb37d736b9ea019cb3b22b78d3d24b2d126cd13146a7d5c68445a12a870a6d8c29d12fb002469ef8edeae74739801adb96610c8d7e35f24973808ec78037705
    ,0xb0ab6900eff8cfd1368e635e09387191c66409533d0618493d89370a460067bce0f59d7ffeca75a472098e73a9a189f00d423c8a426644a6a91c5b807cc02494e778a331a49e0816a491c806a57aefb07b9a676438eebc10017314cbf4bb20b72f42f504f0cafac2bb6e17764cac4b8c637050328b9db0212cdf99d99b5be1a1c806f3440e939ee6dbe2c5f7f9956490d7e34d6841c60741768f01838770233d9aa8c17dc8424825f30f1c55ed8d96b1c9af3131a4c1931c42b52c3ce80da56edf75dada2a1586bc3392dab67c499e4317c989e65c7a6520b3148399b8866f10665d430b4a488856ca8bd9eb4ca5ea4cb97b841db5989f0a6d0d2ccb8ad45cd72bb81c9fe16a5eda820f799f068d26ebd7032fe4ec182a
    ,0x469f59e027c33d4f25adc8f29d7942cbf5f58c6917c537835ffedb4e1f2ad75d012879bc367bd0bc7a6a6a9bfd0cc462b800cb7e01de29969e8d50b936cb8c2535d1950f5b55e794c86b6e5262dbbb977d2ba10d2bf60c2f9f80ca716cfb66bc27f448da8d724908852a4e841b9b051a8b0690f998e793d08b28f4ad0345b1212f72420242feb51e282eb036f5855c81373a57bcd32145cd0f3db1ccd9b64dcb1fb1da93e17c1cfea1828bab7ffdbfa327dc40486bb868c5b0cd7383bf6899ba0801d00f68be257d0d8d5bf3e17f3293656c8bd1033e9e8991adaa9dc9b24ba1018f120c1dd63100635259752d96faed0c3bc0571395f21644965d33b8300560eaa8a8da2451289e4d0487c1
    ,0x5925cfca84d211d030a0d77d5e6ab3ae2b09e1ddcd1dd35efc6f73eea6cf183af4c234beac89e84de44a86ad1f4c884b0c85a21d517fa8d37ce03e8941a41da554597385b3f1026e483a57fa7eaa129dceb857dfd9679dd60e1c08a3dc7d846d1592827a32a5024952afacdc6dbcab56eabcda9808737ab8957d0eb8540a5d3971465886375cc60c9273d5a06b99286cceb507d8728c4d1b379b5d5c645c7c2f49cb0de52db252d610681d2dc57d32ba2f64d2c66f23929c597f653797b78ea8acdc69891da99cad3671a7a26fcfda1e3288ec00c230445ec10e14cad1d0a214c79086e1527a10efa49ea58e09c3d4618170c6a5208074eb7acab67906215a6a4c350eaeab530ca9434d
    ,0x1a900058976f6cf3f72112754df2e5911c2a5883ffda16912e8c1eb795bdcb91fe38139deff2be411e2b2698428186dd9cb629ea144cae9f83976ee954016fec064173507cf9d17d9bd43d43e7f031e70e111f512b01f4ada2bda632bef3f2745bfd2e3693b1c49eb703da759a2729de9bbe405b0867abbf1b2c87b7ff1f6be08fabda6c65aa1d0b1d286b0759d1d63ad966418668a82c914d71f9946d68243a680a21d8c0849fa272931d01a3638e17875c8b75ac0d50c340a98621963314bfcf66fdce40c6a4ceb1156078a3f361966f4ec3f669441d1702b9c19c46d7d827d95926c1e57667db852b4394e8dc6ac19802673618d14f0f5779ed423af11ca12f09b1feee829db8029a53ae67934
    ,0x1f2956cb375e5194b06d07991c941fb33e3bd4b5977882f8047191aeee079bf37f8dbcc153ef2daa799a765a8315c03642d75eee3901d291a0a5cba614608844883b25783d8481d985855fc9b4d8a97d8d147fcde6b61916bb0f587aa1a65928abe47b93136ca6fe0530d9a7a73287552914ff059eca3fb34ad6ce591fe08bb1b3f8e620525987da8d8d98c2078e3b7224a5ed01ec9ec8dac7bbe0a26651d57934d87f403e852c5d4c74e9968d1b15012f2c6015d608d9926b10c351b86704a2ed4c82ee705e38d3fbcc105973c62788afd35175792aeabe31b2433cf11d0fe0ad30a9dee92fa7c79e38bae7a6eeec0de14e727aa505dcf802052908b56a0adc2bf9209a0d5a8551f4a1f5c5d9b8686859f3aaeb97bf04a33f851209961937829ec784b371397d
    ,0x12cfb4aeff2be385804aaf55e3ec08494556c7d5a23e2d61e80c5b29c441fb3655e99809e81abbdd9f076b98b47645ab67279668867212f32643f7b59a6d5863cea0d87442e6c6c00bb280f6f239d2a72b5471944caaf9d4ed2ade7c2241d6d75ab23962bbfef6f3813345c70d8ec622673e2a162a6651441a7b0330937ddb02f59f75de7b37554afb0128062476fc83e311e831077fcb508deff86ff9b964e5a325062b134c3d66c801240f970881673ce71e63ec48dca20c9becd2aca376bd7048332fb1e78058c6a237889b36be88074f56d431e5848bc812c3d7ac025d44cdb9ca2cadd5d2fe1c947d6bcebefcc7ad76fee15ded8cbf30dc1ef0582a5302f3c474e3e81c4c536cbc18bafdcade98528287cb8bc
    ,0xef8b4d61adc849dbb366b8145ed98ad026b985e01f33723480a406fef09c26a2956d34fe900c9790aafd625a86040683f0311426227d40ba639187c44f5720163ec7db7ef8e9aa7b0a52bb930f1a67412592c5583f52cdee7f3dd89cfe6fcc3c0a2bf6e61a5492572fe8ce5a01f49dae051de207882dfe2b70788d963f902cfce14807b2f678b390fd2fe7c28594387194e9b088575b1b7afa55022a9be48fe3a9702ee5f87b148ba0703182a3a39275b7772ad16d9baf039f41b05c710364b18e1457e1071c4e6b5a70ca84a8046395f48ed6296273a3bb8f3a3d0b6ee298105ddb87de381c2fe0d8e3e086204139a2afdf60b7b96f4c9a02f89ed0abbc279093c38587278d96b142b03f9
    ,0x1956467ff36eddbe220446f5b16a8a4fa24aa97d09e08c827c150843c4fb6a60fb2f7e18da6c757eb3a62f951341c4f683738d5d983f6f26a4e89e5d36faf7858015116ff144bcac9a21c23366d8e2076785b2b98c40e42bb2866b77f77b8e6a6984c373b746aa54f06b3e7c66b4a992558db062412628fe8049bc53122ae6ed415fb97a2f801f87498a8c6e26a362d2553402cde80c5564dc0a19bde9fb6fd896f4a950f9d55d8ce0cdd4dfc7e056a2fda985f0bbf21eff9656fa4bf9e10d58600c6c6ce8ac2f447118712cb0dbb2e0bec76a3f0ce0e8a09343c11750f13fc577bd64ea2e50f7cc6b7766fdc9ed37af5b709dbe1919b602a261df7ead64482a3b77bedc35ddeea6a8f199f863f74b045b3cf7f63a5b8b15efe84afcb112113fe2a1e08b
    ,0xb5570187935ec67e34a7d1283d5d5424fdda3167e1e805bc23477dabe6319942cc2ec3748508acd6c911acdc50ef14d5886bd70b13b4d16270e8a0de034a79b2ecbea7426270d25e727b63db08bd49ef9262fb98713eb738b6d6dec61517fc5f830f271e549510428b5fac69dbe7cd3b23783fcb54a05e938090d8e3eea31106ddc737b65346d084c6d8e78ebc7d17b0b7a6596d6af36c90fdfb71c774d15078b600d6f04dfcce4fd174225119f8736bab74dde7cc5659fd4b915cd8716c5cabcca64de0f7c7e801083e78ecb0fd692807ec0b36a8650cba1ff3bf49f9233b08018ade96e0021d0f5668deb3f858a9bfc03d12a0d477af03900db21a3d583184675e9ff1195523eeb7acc28ae90d7986439f86cb49736373e22f0efb96e24bcb6bf7
    ,0xd7e28daf2f8e47cfa77c0bf4d54447327615a44e84d2f9400a85902ac8fb051fa878d184b5eefba078eba4f9bc46fdf5564d36ed293b1592aad8178cbf6459810eebc6b1ab9eec64e52996ed8e2c9971576bb913118004bdcdc62ad8d2cac0d390e670d7a2b830e6b3451b449775290915c21f7309b15b48dfce69dacd922b0578fff38231e8c292bbb72a4a518f749d135a0ff654334e261568bffe3077e7f9b1b081973f9b0a915afa0c872fb39] = some (0, []) := by
  decide +kernel

theorem c2 : ε 61 10 21
    [0x17f3c505ebe00b9116cd9b41a9064448239b6166392b75e85cbee689d0cf028c51e986e47b80535bfd7fcc047d72832ae0f4a257abc54c00d8d8700e572c314712a84440be772b6fd2263f6ccef836dd28a334e219d63d4b1091941af3573937ce946aa01b44e8e7ff23d4aae81cc83f138b982b09157254af291d013107d39f548927b183f9d4d7cf8e1eb58ca660337181c3e34b11ae176b983212bbb56087445dd4e6a64d0c11ebbf4e116b7b219f069f3fe67ffe6899736b3c85071434b9030720316b830e906460e30313ed2f6bf262ba4960a53c56f03ca51d32acc8e9a4f496f39de821a4eaa38cb24658cc54dc8c051d802c0b63ebac6491e18b4dd92ce14266b15b4e9cca526a82973b24a0c5f55365a5e555f570977190e93121
    ,0x65d300483472ebb75b44de812841ec072fadfc49adc9efa8b1602aa8a1f0e27f8766eae9aa29bd160492e37485e3b26acf93b3027b98456a097f9b50f4cc8ea45c793a2a2e63c22c86ff18fc0b2d10b846a5840131108abe1e4f1ae56cc2e4a880b4e92811cbf631302cdead0bcf57390088df57753f7d8657947e786e8020fb73bc267438c090488204b80dbfd87619fc1314bb8dd5c1f021da8b256d33036ebab71570b563d136f791190ccb9e258d744754a80e66164ccd6ee4271fa0edfab792c9e90a065285b9e8e1c9bd0fcb7990f670ce007db4fb1d9e09fcc45f1d856d0d38d1f49d79a464c33a53bb2caa17ee811fed0caa3fef7571e69903d52b1bae5f8abe16945f4d7a03725b6d3fe8b6c8c0653ea6075a38b5b8cd6d77c3cef
    ,0x1287097518015a4d1a92e74914fa43cadfe87f0d3a486ab655a6ae2d21d1a422c6cccb3884026399e2ea0438c2b10604d33ee033114089cbe65d72013db6e060c38a3f380f552058396ee7098b8fe503c84968b754e210d9d268d425402685916fe9d8cec45a8cf137a7b90919d22128c3c4a3ce97a3f2bc7789129add1c8ff34d14a1569e274d89be74b1992c3f9acf412d834f8f8b0a97d3cf098d300fe3ef58fedd90eebe20369eaaf1f5d76855f311497c4cef373a1c442c825fbf436207ef0dd9e610e2f631404920673186b3d69c48fb3dae0ede3c1df55b465eba730ece01a80bdfe659b2618a4f03050c3e0351c6d4136a89af1a0a6b6367150ef823f9ab584c9e2b9bb1354cb2855da109a905c9e70c360698e683b2fc38e914bf50143011cd533f3a155145c442723a0a9e95a86842329d67dc5ea3a354c6ee088b951cb82e75f97e0
    ,0x35e6668bac96c1f3f383ffc6bf957776c59313d62ee4ef263d00e0d41bd213200596abd15778794808eaf3cd343d00b63b338f9344945ab5feff8e3b5e1b17c8b92e0e1ce1a968db8946c119a109ab4924254c4e04039730517f385c52992aa88fb842e14cdeda09e6d1fed0d15652971b25b2e24de3d09faaa2096f3306bb8064bee1457c781e0892a60558424992a2be33c6d81de7caadeda0903d040aa1fa5790f5f84195172c4e8bb20ea12d0e63593463d8e6843486bd7477433c090fc41806df9dc780681508688933f0b259ee6b84a6971175057dfa6e3f3e1da3f0c5bec81b37f219d0bf36fb07c21a4e0452081ffdc] = some (0, []) := by
  decide +kernel

theorem η3 : ∀ a1 a2 a3 a4 a5 a6, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
    a4 ≤ a5 → a5 ≤ a6 → a6 ≤ 61 / 2 → Q6 61 [a1, a2, a3, a4, a5, a6] := by
  intro a1 a2 a3 a4 a5 a6 h1 h12 h23 h34 h45 h56 h6
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact δ c0 a1 a2 a3 a4 a5 a6 (by omega) (by omega) h1 h12 h23 h34 h45 h56 h6
  rcases Nat.lt_or_ge a1 10 with hc | hc
  · exact δ c1 a1 a2 a3 a4 a5 a6 (by omega) (by omega) h1 h12 h23 h34 h45 h56 h6
  exact δ c2 a1 a2 a3 a4 a5 a6 (by omega) (by omega) h1 h12 h23 h34 h45 h56 h6

theorem c3 : ε 67 1 3
    [0x4fae7dda6b27b96b00ce05e8cab12d58c1be65ded8747e3a54757fd9d3873d04bf679252091df871c227694946b90beb230ecb25ccd66aa72a43af40783fb8731103da613d88242d49cc4bcfcf675154d2251a5444cc84769d4c7f798a05cc767f3a92b72f73c24e391e15e1b92e6f031c9c06c06891ff857bb496de5cefe518eec02b9ccdecc255502d5bc4a9d73a5b97496442d0ce9659030618f1855dc471a88eacfec1d57e6e3fc0844f967270160cc6f8e8d0ba6e9ff834768a7ee16be8b8816e65d8d8351d6b2284e5321d27456ff32926e83678aa503b8cf4641a55f4f45ddb878147c6dadd2cd4cdcaf032a7e59499b886aec3b363efeb61b0f9bf5844dc3d989028d26e0b45
    ,0x8e1e1fad2d98efbc3e30cfc42ec2db917c136782dc47900c9ce9432803c86f86956bb5a8ef8fcb25d45b8e1468ed5158c02becdfebd4203a3917c0e7ee48f804b51853b7e4ca9fc234154f556189ba374546e19646879a3c2e4df08eedd391af5dae1c0678fdd2ebe0e801c862d065eefa0bf1cc3c3a9c194bdec9966b5e3fa9fe4241899ae5453e0b1904723b3590cedc0e2fb17cdada1fcd4e085f5279a29d044c2ab610fa6fc4da7cab4dde5360ad493b9ff3265f986c7d69cc5303852cfd437b18b20befe9d16ff13d89b4216ba8fd4d5aab48bcd19443a1ec20494a9d8b9bef6db7d3bfd2be81d24c08bdd50e0dc7768d1e40e8
    ,0xa503c3406f53668e1b6391ac5cf9866c21f53f67ccf0dc40f385c9f202c89f23754969eabf92474863903983403dcd577d2a43fa73a538cf140e3a57e7e60b36f5dfe1b5222e0d31bbedf50a1bace4c4be01d5ed073bc276febd279ccd5aa0a8c72ffb9d6c7202e113bfbbdead246b79667fc42c2b4d75850a1accefc55b7ba5c6635ed849968647aa7d3fdf82b4d5d768a608d6b6c512111be04c665047c9c7be94dba1b231b2a4e121657f9e71ab4208bdc37bdb78008a6d89594c7ecccef28fd32c11ee28df9d4d4b50d26a66b5949056b4ecf382a0e882d1f811cdcb5251dd090d920182a3d5132bfcbb514debe36976d955cd4774c246eaf10dd50e88fe858a040c07488c1
    ,0x123848e8204b995c540efd5edef481741ad8045f92b03c2b7d485b3781f64f4de78d9d154dedbdb5592c082a2d76351fc8d64a4161acc5b43358e4be58c5a1fc1b435a645d0a496011c806325e942f8f4312a24a2373d3cda6315f44a88e9b9f6ca8fddf50a98fbe53da2234b1505795005ae02676e8cbfeb568dfa9d0df04f727c537071ebe7e61e4580bd465937ee9c4011698a4513c04f504968d9cd1ee68f5d521c84a07d9ed9a94811cf3154fd008873420caf662f5c36133af6e21bad844f97cb9706b48678fe66899bf79aa9c55c4415604e65587aed81d861c6de30b198f77308275c6db3cfbfafd9387e2fc23b22f62e349aeaec27a5b5d7ddc78d94cef02070f4aee
    ,0xbb84df9682c04a27b7a5803749031880d8ca578b6188160d9096677cafb964b7ec7f00b85b137adf0f2bb65232e9ebb31d521cdf9e87f6df2249e4aee3d3deaceeecf7d5cdc6b8d0e0946b4f1a2a3898e624b247563ec0071a9165fa41442988b124b33396bed65b226c3f2bb110f1d6ce3a3b139daa11c02ea06435ecd6fda92a97fb19728cb88651f45efb9b7eaa61ba171ad64f5d8a7cac7d40e2a6b9eafba2c917b41541f6e4e558c3246b1b54e5e511807b88e442c66f8affeefd1b818e034f2599e82c37e6a0c2638078db87fe733737e0903db7c007bd78197cf7019cf77e1c49c83d6e4961de36dc630e93103a47230059f5390029902efa5e657e8
    ,0x7028f7df6e2bbe6c15d7cd5a2fa7f031450ff07dc54634f8905f440eb48737a586615461bc679a88f42763db9a31656ae0bb8c94685d7c5ad5af65da8c84647e8c3965a3a7101a3308e695ce9c20423749e1698318e2d0e74e60ff7a87b17e5bc8f23f0e08ddac8ff70b28eb76764ddd47f45b1d07059026325e5c4c4c0c2439958a58a7db21041deacfa19f0ac046f0a334b6e15cb0a24b463d2ca3110f3f7a644acc374b1c4a9e615a5fcff0a37e54c8f83c7acb59335a01fe520650b23c0476b4ff4b6f2bd628ccd94cf4e997fbd20f0a5b914aba8f02aa480e1ec0400a5ce63931f18e87be8367221af4f9c165a6921d5895442d9617fbde7ab56d5386c028fe5d72c775432098d69da4c1a00a5109fa1b2b1d7a9c69a192b3bac425c39a19878971d1
    ,0x2f5085392eaa03e438129d6a0594bb6342497f851a4a02957128646fb503b84324378fc6e0d8db8383ec7d787bbdd6414d6044ddf78b860970def707086d9e091523a5ed394ed47e3ec206f9778436cb4d8988657f1f0971fc853bd6bd9b2584cbbdce82c26e196429f2ee6bc70e164cc507311359c3c2771f0831b82ad9d8a65f4c1d1bddbb7dd42241f9bb74a03fdd8b4a401169c1d1dee2bb5047904f66a73991aa946eb37f0ba7c3ae47b43b8556d19243cbe32653c2935de21e08b870dd56357ddbc203ae1ee894afcdaacae296651830fc6811daeff1fc9b75cc0fa1d0af0fa0371ded402e3a4bd140c8c238ab31ce1477ad02a53b3d209fd7cb845ddc5288160
    ,0x2a2d702cad9c28912eb5c38de1e69e94c8ff7a6425c9a728a2ecd51f2775ae785cef65fc8fa95c1f3751363d4384a27fee50ed0a40888647f80ce553d2bbe59167c309623476487405a7d69af3dd573b2321b036a34677bc8a447a042b2401a90c6210a17e709e7b7a52371a12241e6d51d71fcc0b9d333ddf50caab6ec550fac0b78e9c649788d7f6a53ccd58e03d731bc3d1d8cf9284f91082a124f9f8affadf6f38390acf635383b16ba8d8b596c4e6387e2cf49c0aa133d5b618caa48cecf34b861646f954f88fa3010e96a2363b9b5bd1bd6fba7369527632e8825fa4c76367c758d2b65e3b2d5759e504c08552d504b006661db6ba22cb8c01db2c6787b985604238bcf946cf1f3f42668974308ca3371
    ,0x4e4e4f21a6bd22a0d588a23fe6ab06932deb1a57cf01080b4e2e6db0a49df306ff7dc80fc174425eb01729c3fddb2b0a0bc8c0a84eba8cba78f045c2c79c9dcd4c4bc645813b930db3158d35eee2991776a15d9a5ff9a530f5206fdd80eeb1209e5e9d733f1185a9e5829d52624436d49f619d4ce9cc72d13eed68fa8f2f3e0c62158ed880d85bdec0b78ef3636ef328cd05905338f9baf7a4e1eaaf324948c4c39e0bfd33d8a7af0c8f0e4083525045a8e9eccff0860d08faeeb2853aba4f948df1d7462cc9a6f209b2e2cf570e3027e9b11dec20d687d89d8e1622a830f3724a5af48924cfa4ffe5c7f3026d879b4cdf860cdf9c5c1e71e0c6abbf04bfed7a36e5d7446dfc914b817fbe94e03b2d4b91b7d2a4487b6540b79be2c12678f3716f2e1d885026d4bac1c4d7065d6317ad66794657c0e3791e9503f91d7bae1caafc1808d34b3369e4a4ea346a90a9dccbc40
    ,0x1d8328f0c1238cfdd959e9a139d6858ea30f2695bd03b0b4a4201177cf9e79b6c4e13ac45f18b8f83e67a4bd39585f59fd4bbd47a58ab369079c64f495d174cbe042b8c89662244fd2a2a4567beba0d320883b5415321b5fd3c67206c20813b895eb7baac9040cba511d2318d8c14d80a4da024f026e0f064085c9a47bc1c10f2041ef4b9263c50bac2b2b36a29b614f0bd7240864c8a69e5aab61e6d661ccad61f5e3b2f140184ab1dedac07e2d9699d] = some (0, []) := by
  decide +kernel

theorem c4 : ε 67 4 2
    [0x1fe4bdc4662e3dd39f69a65badbc011ebe5937b0d7ca36db149c555373276d51ce6eafdad3a27b1eaae7c5e9d6f34d8041c0781e63a5ed8d8be6c935f178a7177105892946e93d6834678225444f52cc72b1fd4cd453deecf1a45aefe47623823b922ad06359f562f04d776c9de3939271e7be2625ba6f3137fa26e8e6277e8e8cab1aa30e0abc837a4452591fc31cfeb32283054a93b90eaa5bcf2f7c22c987ae642926d90cd5a9abf6af914bc840cad01d174cda5e7fea2c60a8506304881cfb224c78072c3af593bba903199a2fe16bbafb329c4a291980a9c229a6a12aaf6f4e1614b85a2933e2b6a1acc070fbd
    ,0x832da92ea7aa21be67f8dd252307807871fcd73078ea5a03cd60e6a79708fca86c2d9009eefe429705c2547688fb325dc739fdabd486a9abf7c9f7ccd1049da41c7e79337fc77e525ea5be72e5fb5f99faaa514a8852b22ea3e34834583136cf1d3b47ba02cc882e30c5efb12785850c67a1817d2510475b0b6ce192e33939cc4d2c19e9e441377160e97dff97e4f439f139bd4fd49067e517f9938bd4da43b64ee47efd35b2a6bde0a34d7c33b5f284dcd3a33b06ff97c815c1b5a1a62c2ad8c68b082a065c7177349a364f755e4ac88bdf1849c85277a2b91c64cc7f1fc3d1ed651b5b69ccf1395d9b0d73b843b680c0de9596de062b
    ,0x11a85186f7777185ca963a34b5dcf930470f289d8bd2c169babf01afddb6b873a926ed37e81af9f9de1febe5ae3c88c928be9b3af63de38c5cf73c8a3430fbb6b5be4f3a6630bb864a31a9e9e7aa1f90a2b6429d0ffd02d1724d34ba5e492d464dcdba86a2d30e94bf60659b709430ca299402b129a30668f9d521f8cb40eb902775d8315807aa39f9200a67e330029b580a417c8fec1717368ff33ec848079ac547493f83b05842d2dc20c658236ee8712d7a14b85542782413aaaa795642500d833119633411d68d2a9401275507fdc5eb81d00d12481567b3011aef07d4fca301ee8fb587c09f166b9eda20efc56b2e54efd602e
    ,0x5b9383a92d73550f79d5b02f3ec839a43e82c4fd1d0c3fc4c9f58c7ffafcfd833b0037ebd62aa87ccadac9f0d71f68a11586ec44221ad171595b8b7676d7a197e9654527e5adb7b34852260353793724a21b80ffd8d14791c4710c4e934f2a66cc4655a7ffee193631a4ee7a3d48cbeb85dc43e26e0390d05e76be03b960638b0c2d0229455aac5c864a4d6d6c17f1e835aa8ef4ee7de01dda176f12588b22e4dd1b6a7cae952ba282116baaeea26ebe3d9da3ccff6e68b75a29f1f983296ca4a2dd757612138c3404928f28521df8726ccf945308dee3562c65d227f8c6f7a0eac4dd0bc525799d219f95d116888b002809e1251
    ,0x1a2f43eb7d58398f3b39d47880e3e889ed7fa19dae7d9212c05b6feaf5de03b74ceee82dfc8a3d2a3d7c6b6c2aa183ce54eb8cbe6eabe0195bc8fc6dc1c1faadd5ca75b01ca9e954a4e0919b6f16b21f3278bf145bbef0c941b55ec4d34933b9cfdbc9ac9a294bf224a50daf6f83499dc502ce072eb20a463d3c12f45500972ebe2aed1a7dd367c8ea330c6216a77fe72075c7ff2c35976787a277ec02f9a7ff0f9942bd6e21fe65f9e9957a26da7495ca85e28e7f14612164079084e92a25fb8ca08f236a17067e05da8c08de82c831b149cadbd4fe6e6c70e35cd0e84392dcde199a18f44588a3d3adea17c0ff300d57a75db83
    ,0x1b9f3a6a7eb100e62d47c851a871e587e36337883118b4def4d1a0feeab482d16f4c4c8006c8c13fc7870440468f88972138039ee3e9ff77f70db89f011af032b1d1475d7d262658d958f86188bc18c83aa2251317b8988e2e8137d9da20e0652a8799d9f2bd9eae7126403e14f095fd4dde9006039db27384b851ffb227d389e733648603750d1bdb848fba68bca4dbb5eb46d3050ae1f6f6b7161467a1763568cc3e9dd9d4883abdaf9c4fd0d950d4900c344fef1383357806d0f2a5bbe14df32faa685946e055e1889ad30c0f0e3cab1d1aaf5e13a7ae5ae20e700b3c5c53b2f251085fe1f593cd2da9cfd772305e119fef7eae11c15778e6b54d
    ,0x12155dc28816a2ad0ecf37d2da7102f3c1ab024974c0cef141385d3af943a2cc4332477d1b9fb274a21b039f88f7ff45c817bb7966858053ae232b5282b5b33089ddc5795e3c2dadfa5e2964d7a355dd73f057dc2243f0f79b9b86c547cef42fce2c8616a7bbc52ad552688fff6830ab374a2e0adda5c999d0ef8db57b0ef5d3e043f2ffbc376226967f571e57679460ad103f6bf15e3ab931e63d91b1376728da1947d8ad088047a43c2fcca4ef91f881dcee51ab7846ffaa94580cb61bacfb060a0b67af5421e12672e4283bea58b04cbb25358699f8d9ccfa565b054f0d4ffd6cd8013da1c3ba57bb8e362e384441845b63eb8c6a867ad19d47776a00f7fb1e26e0013cb452cef6fa26c888b98baecd2744930
    ,0x983beede2f2925e197cbe59986a1f3d16339b524d1d015a13a88716938b6fbbba8dad447de373fc1fec0de6ac5c76fd2eebe5dfea5cc98b9434d0368baf878562e0dc09a0aaf944d50cb528d3faa3f1034fc99aabefd81af39d4d36d0ae1d4c1f30552b302abd8701b4011cc2cca51105fd1ae8bd7f233eeee9bab3160a6935f834586375a7a0c1aafff91f17695483aea2be883e8db5d4cb2f6a26d769cd574c11ff915beed708b7740eb1b21801d81963a22201d0ad40715c6a80302abe894028b7645fae9df59fbcd3d293affdd9d2cfe98cda9393482c05ee1d1016d7420c49d3fc6490b35fbd9d0b8
    ,0xd90fc93af263ea15e6ee3c4a28ef15b1453403d7f744661dcfca833fe7507aebfc2b27e356935c65d6fe071cdf7d5dee1351d2315a85081219e7302db99a22695d5579ed334f0e1eb84580db4cc4aff95a44ac4be68523cafdcd3a1314ec64dfdc213d0a33f1904e069a1d276f6b7b4eeb0f8421743a53619c72e241f02c31a8202bf346382779916717074578a9df58cb5f240326579620b57b5a4c0407cbf921a891e3adbfff05a72dd845d64aac05f397eb02494aedc88e077e77379a230c1f59b2d62ec2d3bb230b42a45124f3baff5a7ae2bdf07d8ad799e29393bf63ece7906c3124bead8100397d46f40c08106fe5bfb36fb7baa232c3a6a142b325
    ,0x83e81e7071d88c561fe9f3ac112e588262afe6d267460c4a40e9e903f4c9f95990b86c1025a2f7b74ddf443f39894a65e1490e3a3d20d5bb5c61f05753a89b5efded9aed8cf1bd6d665476135fc3ec4ff42b8e81f786ae8e95a7d0a4060effc546ed0dae760046346d1f1ef49e116862da826a857a465a1bf67dbddb89a0cc1aa5f8b79e80866263f7fbbc4bc22fdb8829b12b297f537bf1e329421c41ea2b1cef1909c7d1924f1a9c8c56d1244de0f8082f11c71187fd2e7619a5d82e0d661e7e51e81aad49d501bba8362d040c188678913cc27e62eee82f101d107c9de8df64520678e3943e83271aed2380c7d4822bbc79812542a9724052df2965f42db0bc66ad3586c78da783152b2847f7c97aa19d8752
    ,0x1d26f697df902c4b6ad5d2041ea4d5fa8a4ffa12fbdabc0075b1c4f364bfc15b3234b0d15c077cfdd8b33fc2d0883ed7d154d51708bd1314043855c7816f1b055c00cd7b0fb9b5afefe05c66ecc568f4d2b1ffe333340614b0e7e92a8f7429d1e1fbab9d130cff281c716b3a421d8976b40692d84b0055b8b5eb0f42c88cde152e78fe6bf8e53718680b962054e6d7c6ba0245c983013cecf8f8741a4b4125a38b104d793fab8a9017c1c1856deb5ec3dbe4f265c16aaf1fd5d2f81e0d7dbb2100590991ad1e13e1d20845cba88c2d31dd48a61980c51d6d2143aa3797573fbf0cb788ed0919c3142c957bbd997962c49f0ae2d257e97f00621cabef466ea743d6ba3a6f9802a82f0b2a6b5364b82b9f9eb3dfff852
    ,0xc4487d40c2c46c0018660ba03a2deb8c83ea3ba14db913a7a95ee5c490c62c49b6a06f1f7a91324230d2333bc142918051e43d04aa89ea113dedb7fde1c63f8b68e4681bbfc806f9a2032e5c8f714dc31844629e717088cac443b82120f59a0f6f78ec9d2b6b020b3c43140dc0a74540f83a17b0cb5baaa670ffc83fba61074c51744f88b5f6efb37e40fd0b8a702b1f565c27e1452e898983d405dfcf4bef3c7329f3589ed2c45c05b7e27e83d0aa461d387597f4f7f4d94e30f91d38efee28b75a93f0fca4a69406b3a932e3a853b7ae297b186a003f503abc5d1e151abcb3173e223095888c1aa1af27c9551c1118ba0b6f75
    ,0x1cd664e5122eb6e08410092ab598def09b8410140bfbded260e1071c3618bfa4a9a9806b5fc7aaac489cc3409b9694c48395c030512f8eb879420e19538b69554a090292a9a5f03ff77787d20bdff67c60751be18aeabefd054932ddf663a2d9f954f49110946ee6d9817489db61bef0348e824139b499d3376df939ff75616432ac3cbc4344aeba110d3233be3b2777567e54b5fb8c56222b7bf0d756b6dcc9d9490bbab59c6fa815cfc8d0eae7dea9bb8e752fd63601a08424f07545284b4a81ee0aaa9e527f1b3691c038740591590d3f9048b7e9bc841468a44bf9e0a28321dde0d7dc4f1654688bc491023d
    ,0x1ec0d4ba51bfd198f09a4ee0bc5700376e8f5a2afd13ab3a5bd26bd1f4c6d51372122155c5b12ff53c439ca9dbfcdbd55b9087cb1a2a9e9506f7819c68e480011e87ccc2192e5245583b10fae6943b48b581724eb83896d2fd9f18db12cb9e3a8666d96720bbfa7f24910cc2d5665f02da03319df1d4d5051f188b552fcb77c1f95a25f89649ea8d270098a4d21fff2295f07aeed74c0edbe6ea592cb6653b97d06b9ce56231276f653fbcd5513f35bbf6f61c2d7c47179225c2b62f8e822ee3666c6b3a96bfb13077a3fc2393004808d66cbc25539c10565a94fcb18a430250e5d631540d5949d84933ea672dca3d380f1e8b7aa4ce705d0fad5ba684
    ,0x37f72b1e1ec0f38f018001c1e83cfc9427e2da6038081809f1f62ff1fadef4246e3a2aaef6a61635b430a281e1bfb63adeec400bb84445b1150f1fed63cfc395a664814d76c47ec76bcd6a7f2d22217e62c333abca5352d4ffa56aa881eaa35edd25ed57334ddf43f3e0208beca52b33fd6ad71aff13074722fd2da5532c7d34bd11829e6eaf74a11f050470386d37376ff330e3c6a9c872dfdad5388717eccb5c5450f7eb6a27ed431284455b7a32e7030a47b44aa9700ddae554db6461d6ed5f5637faad05e32211a5d3ea912884a838532469750ab88c548cc469935a8db90b0a7953ffcf1aeca77824b4b49476ed5e529e38ae33ec7d293a5d04c390b09b04718d851d0fa
    ,0x2105b43f44fb44d1e3809d81068295a4677b285a855ae663176abafacf04c65cbbbd7eeddfd41e3bb4416516aa9f2d19d63853aaad42b4a45783591e714b39b6efcf8ffd24d204c0435543e973485fd50775af480c5bfab6df34e5b9e793f378b4348a8569009] = some (0, []) := by
  decide +kernel

theorem c5 : ε 67 6 3
    [0x594d0f3a5b720d55d36017e7b4fd42b6d756c370a5649dd84ac393b4405ab4871b9730bd8e0ca331fb2277c892e4db65ffa9a7b9c2c060e0d271344831dfb068270fe5a92f1f24176dc9a457a7d758fc82ac3ebe2d76b4dfc1fb6615492ef1b2c44c97b36c9aab8c735d43261a1f8cd45673bd7cb0cee8a87551628d9579cc7309ec10a3ea43c253bf0faa14510024a76920b4c02582ef3667dabb52cbfb4770a9aec64eb464c01bb5878d55168dfb0e6dc8c792e03edd903d2133fc30011e3ca6e2acc9305dffe320bd2c78b1e1391595f6c298a3c0a8f598de7ebcfd5b090ea05efcf4bfbb54725079de44746353d01e26fd9642b6b068f19952e1dc96d28733e85249f46676e3d1ec6eddeb
    ,0x1a516e990eb7fbcd7dc5152c28788f668958fb59b5386a62e69d17514f5dc73710c3c99f4e65016471fa0041acdbe6f9fd06b2495b66ef8604cd75d5d5b11944e671bd3a3cb5e5cd86f4d480dbb43615f101ad008e718070e17c5b774524e70e79945671252342fa48ed6733d94a47fa74a43bc65239465f6905573e2281167fb2762f3f0e13dea1b424b17729f4d82affe137de837912f4af93813c5f166b87ec024ba807022a8eddbb74e1c5e2d9f6a75ee9cdf12d6a693b9b6d98a1d06c5182aeb0c703f5e4e12c9b72540e271e99c61e24d42e7dc4742d142f4bc0056a2177a2d844e30dc9197ed176c7a63fa23a2de3
    ,0x50a21745c7dccfbc285c561fce5a66a67156440e1e2bf25617d8b8957f7227a258f09d78370b57fae030119e62c91ea2ce9fc2fb6279caeae00c80bc8af4319dbc2dd624f18f42a6e2370d096986978d7414dd335ad2a243b9ad5d5d6a6c79b563ecf0342a6af6095d5fa7ace253fd2bda33b91fd9f543f218f8ba3fa76eb81c8e5938804d8c84ba912e776b89db18a50b3e219973e7e3ac6f5e3ec599a24ed661d3d6ba77874867899de7578bc80192a2b0d8c5f8882c512f7ae8244484f499902b8b2ebf1e010f7f2ac4d6b0ae2247e8530b74ed2497d89a1ae83166ab59793037541f1f80f0a3a0133c1ae7969bbd8ab4e71b6588fa5
    ,0x10f8e5128d9020592ff05f9a3a4636a9ed5296fd5bbd2929818a2cb7e92bd3071fbbfcbc0ae6d770937aa8e4574effea822a3cc7fd6c723a90a0f1b0cedd74578f50aa8b16968900da314c3b678c35cebbb6a72d5145f8fda5ba107b05058286a1a49451e5af96385d49a880acfac235e455b4cf78e53d409d9e06b094efd14b2d67b11a3bdde726addfe954c6301a67faa3ec2fc5552a460db9dbbd5bc8a46fa56081b76878585443d0327ed8a902fa173a9cc8e6ea4e98b5b38d3bbd9cae393f1527326c393b3bea3632d605d9cec1d287f93b2282a5cd9ce209c48f9e25bc06c1a399f4f18f837da017f002fe59d050140a74d7f461525bd58bd6f5e7834ce2dcb92f57f213a4a7e8b3b1ed05f47
    ,0x15527e2051cfdb99f1fa6ccdeadd48df14374d5d72b1efd4642b4c68854699a2dabfee8382957155769a731150bdbe0aa1f1a4f993486623f8586f7b09ac846729fc49d8461184093a253911dc94f863477f4e28e113b2e46a958168e2fdfd20232d7b76dcec0a88bcb398f83b6ccdc65f727a32e3df6f20929c4b9ee5d05d5d967978298db764db3a75a0af6e31121ad0b0143fbdf3b20692b5afd5d6f534c8b3b753f482fc792fe6e93401295e46c77275382ddf45b50b36a4796d4f7ad8e0ab08f9489af5b5ba3914c4f2a47cd97206cba23c345efdb3d930cebce9e2b54818b401e72b9fc1485f3f345705f5697080bebe17eee902c00388ca2b4e622bef93affaf2b1b6b41
    ,0x1f92c45f0fdbbcb206ab4350730777182d49004d5f1eb3aeb709ab8de813fc45659d03b9c338aba42d4b25b4142fb94484e545a85267e68ddadda1a8d132f01908464edf2b2049634da83894b226b9b6f853122479f603786dddf380f096ffc9d7619cae50ea22ce988460231a17a9f3552292cb598aed985794be12dff355eeb0234e75d5e845bddc37906f5c0b6e5bd09fde387907ce57146e9600acf09f1738ae7f8b94cb362828409a981f5bc7346df5841f1490f521908377e59a308c90f684afae1fecbad4fdbcea4493cb0ff00440a7c6a5167b91a1ca01873f71b9da185bd01a910a206d36c759bba1729d5fb874619e687453d9569d20079b61427d7dddb902da54553cad570c370c24279893d8e8
    ,0x566c333b7742d596aac33e8dc1438419f74c3bcde7471c8b10f9161089c2b2cf68da79c878fd5de80d7f054932a7a702a7023c61cb4e2df12259935688b949edcf529ac179da131d097cfa9301f129b7bc353a4bc9c6deb0cc84480d94ef4cdf42b9e17e1dc4277748fa94e5305e9531d2ef51500437a8e5b56435e91f8c2352264308f5704b38881d500e1a7358ea379a9c1a780ba35dbae33d0ac283148ac28186fd105e0ffb1a12ce6fec6bfa4efe45e25b05726335d45b199ae00b42f666d20aded9b1730c93218fbc6c6db13aa002c890a9cd3df3dab39619e1cd2ddd60c31992e9d296c2e83ae90ad44cdfa4ee635317ae7396999928eef72703e7f2d1c7fe6f9e5c58d934f12c87e70f8f390206a832c931046109b6f9599ca61822
    ,0x490f856a1befc8981e45d17c9c8b3c4b2fae10e91187a1a6626471de4e832c3cd2f9ffe335d4dd660b6ae71ffd30ab41cac6ad90002f85120d1de8b8e252aed79d173f0d608dfa430594a0788862cde553c809b7d77bed268a82a6d0dfc5b6f22fd4108eeff1012d9e5e28a0160da1eb94a4d78c7c9502fabfacc4875f914b9f38189fa623b90022f033ea02d947c7ab6e6f33b576c8d466fcd6785ec64e362669574ba6d3e9f33d6f5144ee78610dc0e9e9be5910e45dd109894c3fc117cf9b81c8fbaeecfb35743a30ff0535a363e1348f3159f304c1c960571dd75be29cb113fda6408a64a55ca9a9
    ,0x255d40732d0814d89ff114f3d0f6ea5845926a4aa65bde8c3ff8e23660d96552a741c6062bf0507c9407f68f55d96e722136da64e5a736feebdc6e747a75fff492e0a24ca7c0714813fe339cb55a2219496bec7a0f277e20ae77c02687ea4e386ed491f5653e72c95f84e48788f95d8f919e0c0abdff5638187501eb4169da0618ba8d0772a6d358a161650fc784b9292822602991aa531c05b4c732f954c739435692ffc43f57f5c4558f7b20ca1535a03b0c9717c7c9d1ce1fc769150a2def6dbbe1e13605f4b1721f2f4846dd3821b555991e5157bda12730e8c5ff80562248c19e8544054fe2527060847ba189f5fe2
    ,0x1888e34eab9d539a57b4e8afafe79e8ab5c324b9cc7c59c808e0df558cd5f98f1f3c148b26ed1edea9240ae45acae54183ebd2357d6bfe5475566bc984336a3320042cb3b9f2a7bd71b1c75ea6e0eeda605c4b5a864e1d797a559eff7cf85984f84e238a9a72d5d3f03039ed2917b404fef5c26eca8eee30aed59d2d9c0e3fc0cca1b650640841683753424871b928a9efc1e5ddf7588cce2957a8971b67c63169e637d261d06f9ded9a38de765edcfaaa470cf1f4f4bc87e829e3da220c3d21cecb571dc3355e13316d7d0ef952783d2df9884911b0c0ca11739b63244609ad1b0ae99d291c681618711c23308677a52ce85ea17
    ,0x354c415382f09e9a770b37e190df96316064cfc68ec3b9064034d6985264e391c40ba00bd7a7bcb8b1580933d9cd6aefae20ed9733046f379c2389c84295a752b0bf8835cb48c5969d8d6d9d88195ca96967d02bb888133f5911494ff952829dffb63b5b906c04ac094e1635f87249f16a19274a7800157c9f093769c3b33aabde2c387d6e26237434be07c705579faa3f0ca5db88c2c2827324e924b96899e9f97e21836d724d8f95594971ae0b04048bc6c443cd358defeeb24a03e8ced47004bd454ced2d5f083d0b88bf5a6a87057112f726e63d00365f4117383ca3d664a6614350099c3f1d6eb73022114959afafb7cc035168cb73
    ,0x19f3bb980b44b78e77a2aa0f1d85adddca68cf155b19ad0d574bddbe72616ec08758a5aa5f61799cc353ca512e956701c859ab1b4d4c64d423f96d7278205af9126183f9f1f34bbe328f5a504e651a699da9154896e88c10e4d1bb504e909f7222ea37f8f8fce990a8979f2989f9880a9be840cd4526e45622440e442e4458c972a5f941c4e235c78a1f70f43a6619fb8c7cdb3c79a56bbe7334319f11846667405f4c99e2b87e2871bba9ba3e750753c3794c869a101e0ab84536af04414e0fbc4728ae90c6df01006fa55b77fa4f92c4330afd835f56801a7d7cc29ae9eddb8c9aa69070237da5057d7f2919aa5a3a224982cde96c9a23fba4371b0aafc167bfc8b674f9
    ,0x12e2d875f1bed9e2141d48e338accbb291aa4a0ca3fc91414aa6ef474a6947d921ad2d5afd8e3a9cf910f0eeac613a3a206bc1846a5e608bcc1730ded0866624e6ccd07e5fc59e51f1bb01d6e6216a83247b78823f4eed18c1457c837a761f5c318c4ac55badbd649241c5373b9dc9b2379b4de9ed25c61505a6eeaa337c1f56ed1d52defbbd2c09cb483e70a440a34b93900b797b93580ad601fc134d92da3882c8022792768ae35cd555edf4a1c06daf0c07a564bc546b9fdc88a7ab7bd043ea53f8b318d1894eee85eb75a3e27ffbb11f4198fe450597718950b543ffc99ecf7948d0a928241e498f2e726266fb675eb4871056494
    ,0x702f39fe16de5150254463988caa1e50439f7d43cebe934134fa61d79ee3998e1f312479ee386392b41cad8eeb138f71b9339f572e34e8b2a83d1e47581a167e1d375d8b4eec30800e708dd562d40d29da210e6ad972cdc6ddbfa41ce882d2d88959f43a66dea8623511012e2f5b4d0886d8318340142fb4fcacd39039d13b0516c801d82ff09f7663819a71bb97d33983526ffcc4dc489d5c933bf414c89f782c13912bd0b93c2ab8b3cee3a4cc33f94ba191e69317d9a022140568bd11a9371ac9b1c9719e5057c6b20add00bc34a93f652f738220247e9f4f5e504c79fe58b1cc173802e12a7200278f4ebbad5c074c42c4e2126dd6e7c666771a81fdd908dcee
    ,0x9c0aa6a0bee12a1262684a46af39660afbf7449fa34c83b54bec20c4f88d62fca8defd4343e12601bb7ef41894aa3361ed7a27fd665a3b34df7a88a07e7b590f2e23e3fb3790e2d9f7d8ba1385695b8ab5a087174b9dee0e3c41a4012102bf95c228d84dac1d6e2c4ed0d29eca8e441e472c90868377d2b17255406903e612791a675757b023de08647a8249a58bce8f25881c666db6d30f4389ab0934a93d0085ed4d083a6a1d09329e524c4dc9e802f892575359fe450fde3aba9f7eb8fa111615e4b52cbc8181605976a02d954ab6c619defe998a1aa24d1e46b3ec2c253fd2e7bb0ab9f869234a8f7427af56f297824a6d370
    ,0x1cc21de53c252c3e8a9c83841d6d6340360fa284485dbfb0a1b1ae0fd] = some (0, []) := by
  decide +kernel

theorem c6 : ε 67 9 5
    [0x7925b97a1d5ef324e52bc9463919b61c9cdd08932187d200c4eb6f8aeff07b4b5925dbb858bbf27d9c0622711dd264f87eb8297850b1ec81948ab1cbe1363c96f18fa27c01b33c945d1468478e3a09d5c3935ccc0c21fbf6438d0bf4e516692c641787e30d7fc41a3b3325dc098e7e88b8b86bff91119a320c73b66c27a4ec032f6e2d735886943d6f93f8991dbb36c7c745afb98075deacbeb93d5dcd6f86994292eae313729c5bf5006d19734773b2dee648dc87911c3a8ba15a11e2edce1a8c43cf500afbced0e9b52e06f5b331862e1a43c022da1137054d5bee3a54539c98ffd71ba6173e957400e8ba502baad49b60a805177802b5312d6100b08ec59d4b7d62be82
    ,0x17f8dafd83475ed8aa4e7def1cc8c9a942b0ab91f29ee1b42f15d0bfacf92ef6b74033e0f001d1c7afbf418d8ab0c51904132e92ebd1ba25c8d4038e8283286aa85d879748c0ca891a539c624c5a6590140f8980bc683b3967ba813ebe2c71de97b9c121adc45dd0dd52eee3e32c06efb78ad3d26ce802b4502c62d148db23026c2646a7f8ade34fce44702e64a526cafdbbb633106c8970d7aff2922a551816085c9f07b1909e14cafca9b3e12a601372b486b7a72a857ff4e3e11a3a2a4c881a2c173ea3bdc278ea94c37fd642470da650a525b5376e2badc50d8762a4fcc25eb82f0d8c140678c0b0cba676919138720ee5ce0c7787c1c4fedf7f1acf56ee049eb6bfdafc9fe35f2f37b3ec81db805d1e46f8268c7d847b1
    ,0x11796b0753b245f915394c86697925814624e8dc95b5db3f44d2d479e0215fc40ab7bf2fd0a517b57ad6018f2e4f91ffc8bcf0239729a1db0ca68ceee4856ebdd0fc2446cf1c75722d172f1ec133cc35fc47a18efb6bf63eac1c4012b7d46a26dd4a9ba887d85c7f6044734a349bc5f048a943c54fc385598de3f54fd6bb6843c05c655bf93a00176ca52f8f02f0b60f94ef7b44ffeaeac2e885fe722c47709ef0ca9dfdc4df292da49bf91eac01dace3f9ec6caabad47b3c99606eca0d78593d73ca30f5c4a820dabc5635bb990fd539e91ca1b001b361d99ee088109845ec94ba47c814523e8f3ba8e23a31a00ed51231b8c3ff520f2b027d8885fbf06c1562a5134dd572b587593b2e84e06e887c6d467cfb3c6fc08944188decd9c626f61af51da775dadf4e10da06f
    ,0x1a815049b94356a2d063c9ee8f0a64c46dd7a092ea31320a4886aecc1997aab4e65975c56f44cf517917f03adc4c9cd5ef9c7d70416fb1b2cc3b159aa46ea053ed349032bef178ff44ca3ea3d55e790425ae3b36a5d18fed701ba00f0ba62544c46cc9dd75e4ba1014f8b3ccb951bccfc4b8a133aa069680a9ad722f2d1a659de56bc4fb499faa28f0c303956a9e8cd5fe552a217f1ae3b0090f4ceea253622f58881a1005c1cb27a993109e240817d5af7181e1f8664b4f29fe4bc3ab696358b3eedb6c275091d9e629bedc2b383ef4497fe06ed6f86105d4abdf0967b8e506bf753ae4146c20cc67274c423d357e6e34499f9bbc0a33c3ff95dd2058483ce9fe9c230754c6608776e8e8a72ba028488443970217e5dbe109b2270c33cc4b11e3e67475788
    ,0x446a89b53de67d6b27799a4262ba572eb1459398719245eb53e9fb1f52a444ea6294e6d26a6e4b3c33a6eb87a9ad2c28d404f31bde56f9075053b3daa35e8f72a092e883e23de0b555dd025f873aaa06fdbf1134a787112ceac86b05f652b1cc475287ce832284cc4c6530f327613238351707e1a9fe6d76b900c65ccd98221560fd3b2055606f1ed2e166543024d8ce208d0ebadad2be78a81b9905a6a68f5f7e1b69ae49a57bc215e6a3d085b37f4d8b63127f86fa798f3be9d7194364f79d7bc91bfb13ef034d4cca150772f7c97ad82e1185cf1ec716193ac86651d81059c4571e471b94d6421e9b4f4b4355ca4fc898f4f1fd90078a63117761b06c38c50336ebc373d5a820fd80
    ,0x5f8d8ddad494b28d8d9df67358ad5563a0e746f25e54377fc7324a6be62955fe90874247e2532ac725699014370a82f6f171062ddfe864a466adea9d0ccfd4800bdc3650e927fd3aabec2564dea4725fd79c6c050cd1b9560408b600a019f0bdd3a299aa6e6c11d3f86192e6540931b7a6b94cb887603de08f8afd80a435611b1a6ac5d3139a48f5a60b59533b06f9a254d35827745ca627ae220f3bd6f570cbf90e3fcc2c3bc5b528728125cbd48e7ae6ee26cfadddab42a6057b7fb11064efaa90a382f513f2e6322b8dfb33eb318b03e36d6a00e4ab976b91c2ab55d486870afb9290616e6529575db11e0d7c5aefbd4bc60c98b99d00b7b79dd01
    ,0x4b7cfbddc932f25adefde75f3d39ee4f644dd6475aa8e2e0e820c38fb34eb47c1f140b45e2a5331889f04bc37b96b129718da79497b47e50e015096f24577f473e07eb6487f88a7300b0bd3a4fe3b1330f589d80dda3e9f3fef7f81889beef10351d400b2a160a7408324936c474f9175e19d47edf323a22868705715896796ea37f0dc375b1625910d03cb5edd79155caadf4cb0ceae6bc792d5fe6906c0f33a8951303a13bd158da03e9794693c45f191f9d1f2278ca11b4bda43884211ebc05e1cbf2b4e44f23976805ee026cc2b7fb268314d8c721e5226c8cc339fb7bbefaae31678a288f516146cef26f56adde4cb19d5a238169df4
    ,0x22c93a2528198b600c137e5655a21bf77f203db9c069431696a7dc10d6a083bb079dec1ce358e9c529b9e7f8677b4175c7967cb54306f589285ebfabdd0c3a53dfdd4cef7bdb4db1062b81fe84c6ac2a1465139ad32ff764d27bf33c282c0ef8efbb1b641caa36a6a69e22e098eeec2d4bc0692e1d1abb918c6c783069d81ab99e6d58767cb45e46a3cb942ab3bff9083a12191b64044e144154a9dc98a991a458ae10494dd1f17e3a8457281becb7c032f234b002b142bb6411cb1f5710255ae2b708affd8df679991d9c65e677ab2e24c8c0fef75f33a49d962214f3efae1f446888ef516c7805043c5b4080340117d99d8d307f47
    ,0x14dcba0f8a4a0def9c30fa06bf71dcde5d6306ca6f546bc5259d22f95e35ec1bb517d4f08fd0ba4ee00f822304fe4d5ab1abb09663537bff553fc4927ed46cb1f79b7a22a133068781d9683a029be593f97acbe66a25d5932819b8c69e8e6e28bcba5e4026b2a3d7dc6bc8a84867bf78e44da73c69cac15ae51ae5bba0af8ed9e77ec8ac0dbd3151d77849c956d65596ff309065d2d3f0470d78ea661db2326f5e3a8a301ad83cef6a10710ebb29d6dfacd43dffa037e6ce889ddbe8731b6e0d04279362fa6f6829625fbcc594fe00eb80c0e788974855feb1d255373a6611e7de87976eaf3a3d66e91dc5e3e938793a09598f0c4c35565d709ee7e5432f210087805943d1b3771529406018df6a986986f181276
    ,0x19298625257b7de52aabf045dd3f2006d1a4a736a551331911f0e1b4ba6d6f8d7fe2ea2cf2c04b98176e96e5343ff6a3f857eebb014897156eace30f8dfed7e6ac3b460b626dda9441c909574113294a6dedf0c142a4c7260af647eeb36f42fa495763eaf31f0f8d5874a6f88d41d7e06365eb58eee67cf2a38f9ccfb74f8284a9bd0ef319399fc24b065032bfcc7f26e685837f0109d40e7e1fa4931b5811e14b830dadb00186a0a1069cf6d065fc867d796f240939f73613e76a69e1d0e3561109dc1e29f83c8d7999a677397595cb4361acff3cd5127e514e0f5825a554ac518ed492d69a746f5c4790cb290479
    ,0x5e115e5a91109aa6dda8dcc9031920c09d196f368edfa3b1f64084b937013bc3e70cb9d9edacab38e0f5da1591615cdbee2bc8f1f807d114582cf8c86a55750d0f4fc85592d8481ca7f736588799b8386f85b918cb821caabdce6db1cd5e0b59d8798d0560730e7aa69e19e8c8ffded3cc30afc066d07166ab2042b6fc263295d93a6e205757b162220c439101532d01af1eeb8e8c1b39ba58f784f5262500aae09523fdc52d76a85a875bfe2d] = some (0, []) := by
  decide +kernel

theorem c7 : ε 67 14 20
    [0x247de4e09a966b16e234b7356e2a2de055ee3898e3a504086c7291fcf628695a9913b2da2a300535fb45d75744569fa53916e3f82039849be09fcdb25db0f044165224e004012799ed281bb1308f9d571fa3fb989781f8619e2f81ba97d54cebc3ce1353bc923bb7afe3e31d0a97ef67b09a211e973bd162352cba64c7c8bf780b2c6ae79733c0647de8831314c6b6e68b3597acdd49b95d94465dc1a54fc1659eea0f6e430fb74590a24f02395ff9e05f0a66eab84164fdf8918bf4ccf900613774c7c741d9a20cfdff4ef3d419058d517cc80f33905e71bf8d4333cf3698bf2e0931514c2dd581a56cf5ec92b9334417b0d9890e6bbcf574ac4ef5e42ce1ce311fe6c4b6c734d8a7e365acdbed7ed99784d706a75ee58e96c461cd200a34789791a543afa08a6a443798474ae684c81de822fef839e8bcb6b715f5eafb6436309c737f8ae1c28039f85d5f44c5adf6c910249cb63cb586cce187474cae0e6498df00d359ccfb55378b15ab700770a43361
    ,0x1c1a383efa6bb4f90cf51da42eb9ff96a8f74b79ec32a91f18e91f9893b4cdc275e830fde95f30072452b1d38184602496bbade989f31535bc6d51f8eabe27c706f56772a955d04a50a77853783e36c35f020a7562199302e6f514a0f1b8d562316c321d4af633eb638f0b703f5c16c39933a517864c67c2a483fd7e516eb79fb5fe9c92e279708f03b44ee9fb3af46f0d8cb8f2c6fbde85505cee6bdbd3e540ee3507c655ab1919bfddd62da02f8ca4762a229e287bc4ed23c1616d09415fcd0b96e27f9040369993c577899cc6bf607dba1fde8e4ebec58fdd96edf3b2589359af11c9d78e8e19cd4cc79
    ,0x714bc1bd4faeda332aa1a01eb7f9b009bb09db2df1782404dc254efdfcde2941d40edd70bf196a405b0bc128f00c8f147285375321343b4cee246dbcb993a2550dc5ec4a5366374f3a40d000f3bb0ae9295abd51556b53346fa26868dd543b4e9070788982a2538edfabb7da27c4a4a3a96f714e086443e2300f7b2b907c78e042ec444747c1cd93eb121e190667a627dbf7a9d430111d3be8fdb518315904214e58c5293feb4c9fc78f815158741921906b8ddb92a8d668c6bc83b69e4ced137643666c76d7494aefe0e5313f308c7d52d3757f0ec827e0908ca9d03b6a2c33a10bcb523d0d9789a71d318dfb36ddea8cad7ff394cb33b] = some (0, []) := by
  decide +kernel

theorem η4 : ∀ a1 a2 a3 a4 a5 a6, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
    a4 ≤ a5 → a5 ≤ a6 → a6 ≤ 67 / 2 → Q6 67 [a1, a2, a3, a4, a5, a6] := by
  intro a1 a2 a3 a4 a5 a6 h1 h12 h23 h34 h45 h56 h6
  rcases Nat.lt_or_ge a1 4 with hc | hc
  · exact δ c3 a1 a2 a3 a4 a5 a6 (by omega) (by omega) h1 h12 h23 h34 h45 h56 h6
  rcases Nat.lt_or_ge a1 6 with hc | hc
  · exact δ c4 a1 a2 a3 a4 a5 a6 (by omega) (by omega) h1 h12 h23 h34 h45 h56 h6
  rcases Nat.lt_or_ge a1 9 with hc | hc
  · exact δ c5 a1 a2 a3 a4 a5 a6 (by omega) (by omega) h1 h12 h23 h34 h45 h56 h6
  rcases Nat.lt_or_ge a1 14 with hc | hc
  · exact δ c6 a1 a2 a3 a4 a5 a6 (by omega) (by omega) h1 h12 h23 h34 h45 h56 h6
  exact δ c7 a1 a2 a3 a4 a5 a6 (by omega) (by omega) h1 h12 h23 h34 h45 h56 h6

theorem c8 : ε 71 1 4
    [0x12d7801b0d1326ae6b439a1214cf9fd275bce93d1e22c9eae0a6c36a55ba1847c64bbd0d25f148956c4aae4455ee8e5dbd81d3ba155e72938eb718cca22d17ec490ececee1287f95e792c0b24873cfe9c3d9a3d19487978db364f7894441fddd05d44b7bc3aebbad18eb9eeb10473a9699438a3c2949e3e61a143352d2716309c0fc87cf9f6dc327a2b188db42bd4f027904477178c47d2a086656003761c30c1acd3dfe2876cf084d6ba466561739cdb485f2e03d65e8a46d750080efbf7ee42c450eef4fa2260a463c1279dbba345865a3084e8e2a444c921a2fb6548329d655f9ecdeed7213e3ac83041dff56c15b04ea92af60cb81bf891b92b78ab8b71238f458acfedaebf48c5fedd8
    ,0x25b27710554d4aa3c62fbd09d8496ef5e9fe9123bc8d2a2dddd4d68b31936767d170ab3e8b80f32c8e64cd2f1d169addba503ecbe3eb31376ead93efe4620f7e9f906948a17046d23c71c92604b95304164f83f22a3c1c88c2915d483ffb801c8d710cc3546247f269e926641872fffcc6ec242e2a05e06859acaf0d26e86156fc82a6b326f83cb2dd52d5378d16e8ee8265fb7a101bbc19abedb504efe762e83dce8f5c1387429dab1aee82aec8bd8f89deecae375212ce8196479bc88bae846aab47c06ca223f35a79e531df8b666d46544cfcae9e4228e0f3fd962a03389272061f7d3d3d131b01d51ab1321c73722344915e5d83f73449efabb3a779b825bcc76912393640d5b7c74d284f0c68282f54b50f3bc54cfbd978fb8cf8c16579669bfc17
    ,0x231b5cdbde29cf204d2378ce7b32dbc5fe19c2d9e8b9b153ceb0ab14173755f5aef384be22b2208e3963126eddfd045c170a09405607fe901e84fee96f4ef8b213998d43b39718f44da7938da60c2e6f40703928621f96076398681b4a2b99df1be6eb4aee17e266eddd2ccd477ed06a861423c4482c66660be71b1bc6a3fbf062c67d99af125ff0d3171f87612b4080afd225f211ebdc8343942a28dfdd987d816ee674cb5610aa3110cc55b0f34dbe0e292eb012] = some (0, []) := by
  decide +kernel

theorem c9 : ε 71 5 6
    [0x134c087091e0d42c8e14ad3716957a482b1cd6432793746f2fb9b0a107f153e1fac10c8c78eafc0aed6fb7797d8586fe5ac6371f07ea3f1220a9b094658c041e650fadd8246cb47d02c48e88d298fd52479b2350216f15120c7a4a01f690e935c54f25fff6de173f58864e587cdb9936990df51eca44f9efed8b0a941df41170e601156a8ff7e2dce6073e26fde31a3061404e9c8b093c2bbe66155d448191b951ecb37f1d99abcd77d568fa6bff884059b77610e5dc3bdb6edd19e695668c1bb91c0f665c62b402b5569987432a206e919baf834ef52571704d0c554b049865670c7f1336d4fa506a646175f4400731a1d3a7da6f13d6fc3cfb09265b6a3ceaab01c9c2c7de
    ,0x28cea7bffc72252c5988a13565eff230654464ad93c232bfd04136e1523f36acf49c7b9057a7da6d6a27ccae5b8c81d779e6c85c3ee0a9c731f1bc713d9fbda40d808af0924adcd395f44e69cdac2de04f3ba95300f176cfaf6e21bf8f17f5b0fcd8ee6196726147e110e6cacdeb82931816f129b084404d84ae2435032673ca4bff985a951ba44531f76048644fb5834074e7390f6871a4baabc30e20367b1e2f63c62cde333d88205112cd85f83b83aad7cc42c962b79338ff825d2de830bea8d7e88545d7128a09c4035fc42757b69d4fd82eb22fba4826617085de618f600d30c10513d8e8a26fb9f16013ed1c2ba0760a287183742278e1ea5daadc37f4cfdde3a36af38
    ,0xe4d14c6c7dd792ab63c2beca4a1f47514ae655412d55ceaae19bf6f1bc05d76660843fc64ebb42186ccf3eed266ee464b2cb8129b335bd5f78706bf39c357e96d69361d6366a319414943762239c2e8149c8a3a30488bac7e6c9980c9546df825c945400ea698a0b3cf48055ff047854452f8a7e4d895ad33ee9a4a216d3eac5f74bd377acecbccd8aa6f9a979017a9a6a27068d4d48e4e148a0e1852b39078edd2174f15b00608740bdf36ffc9178a5983d12f1f7dc319b177b564902262c81189b64ced7ab523e204044ced5c9c4e1ea7f404e989876365ca05efb5a38d7a44143b524bf5096bc3bbfdcaf51ea281be843bbc14ce1559831c006202e646fa92c771457d110ac0296a1a5af
    ,0x101cee5c2d122f6fe74ddb86fd52e5265cdbc2c96bb4b37b0399b4c73904883d6169aa2bb049780f3017e65463000cf40415174741da28466afcf39f68a929ad15793253b8ab17b41cf9e6b9daf119d146085363c69a430659dc91658aedebb06d20db8b10c277fb792c4dc555c129cbfbb8bacb7b0509d6008836de48790a60e7ffdaa138ccc72df724b6a131d8c200ff8fb2e432b8fc6298650fba02ba3c2290c3e43762dd3fc29efd283841ab5aa77efe7194a328af81b2f1035132afe60c1c98a860d59daea5e7ed8b43174b3f20285a72593d8eaaff30d2062ef7d63c349fd9aed2b5f52817379e5cd911dcba4fc58f67981873603c2fecdc9a6889142c99d7ee59d21c4ce855592
    ,0x492828dfc0c8755d1801d6ecba19b450ea2822e45c4084540db63cf008f81c9393e8e775b9cb9af8e654d0a35df140bf48fcadae83c6c17ebb69efa57b1e9a2d9213001ad629f1b3844d7d680e0fef0d44796b0fc68a6f6678ea917369af1c73e3037255312925bb27aabd5a16a619452615800046318bec8fcdc4d81b5fef524b5114287216531a7c803ec2ca1358884edcbe355622f75e4dce545a44a623327c9f029cf3343da231f32c412e0e8a860ed5e7b581822213ed92478fcadd3dc21b421a01abd76bf1df892fcae42be1cf4120cfb3b45a53f38a3079400196b88f36ee687f57eaeeea7b9a17ac4a3ca9222e0e5ce6f098f329edafa045c9b7457772a2e77b4dd0bce421ec60b98c9ded53fe78] = some (0, []) := by
  decide +kernel

theorem η5 : ε 71 11 25
    [0xbf2bb45834e8e082f071bee97c8d23625d6c3e3d5849535e93432ebc45b4c0f62f8eeb1d9aebeb6d3ed4830933f30e139bad89bb1de6acccf73ff0c8eac6ea2bedd97ea7408fc20a182e56d0c2546539c9f89c9f3232768223deee0bf448e1aa9b1faaa7aaa3ad7589aeee110e6f0c27deff61e9319a8fd58c20bd3263be97a2dc95c65a29443193c2c0236e456fa9cf2429d04eafd9e107131147758b1fa48982defcab5a1894c108ee02c2c603dfbf0caba105621c7b3a82a0360e0c3369b47bd692e4111867c3750ca097f610db7a726ab67070bbf4bc5a90d0cf412dbcdbb920b9d44ec53f7eed4a442a8e6992c9dc3cb1b4ec311f6212af7751ffda1fbbb03c76660e1e33eccc37b
    ,0xbc305fd4905c55e83a1853d8a8a76e6b0a183058a074acb5878f971cbcd8f9bf333d0a65800cf958d1b83d79faee0f78a32e93ca94b1e4c51e4531ba1281e6556677bb25319ff0f75adfb48eb7fe5839cc892cf72f6876b3dead93c3585878255abf00c30cca2734a54bce3959752f22cbf279acc051342b86a77122e6ae7db3980900f531ecb68ce0f7da59ac7fe52c589ca171563892c3023afbd164ef7db8671fc822a15ddbc09a64cb0409b7ef0d0274f10f58bb84380a548fa552cfa8f38705294ac4fed1cdc261070635375dd496b84a64cdbf1b4782803ef5ffc37fd6f119658f420f59495ea11a2cc02a0621e4b2fbbb31a52faacde050efa8dfc624425587bcdba342f12c66501b74e1a22927c0c8684b7472fd6690b3c13bad4e7cb50c318b36db13f70419ffebad51d35fc96c0f5a1597826781f91e726e9c0463e65e13ac63a9105d1e389ace121a274e09364482ab2252ad3e77db
    ,0x1870363556841b4d74f9f266470b095af68c3c56a85e2f15] = some (0, []) := by
  decide +kernel

theorem η6 : ∀ a1 a2 a3 a4 a5 a6, 1 ≤ a1 → a1 ≤ a2 → a2 ≤ a3 → a3 ≤ a4 →
    a4 ≤ a5 → a5 ≤ a6 → a6 ≤ 71 / 2 → Q6 71 [a1, a2, a3, a4, a5, a6] := by
  intro a1 a2 a3 a4 a5 a6 h1 h12 h23 h34 h45 h56 h6
  rcases Nat.lt_or_ge a1 5 with hc | hc
  · exact δ c8 a1 a2 a3 a4 a5 a6 (by omega) (by omega) h1 h12 h23 h34 h45 h56 h6
  rcases Nat.lt_or_ge a1 11 with hc | hc
  · exact δ c9 a1 a2 a3 a4 a5 a6 (by omega) (by omega) h1 h12 h23 h34 h45 h56 h6
  exact δ η5 a1 a2 a3 a4 a5 a6 (by omega) (by omega) h1 h12 h23 h34 h45 h56 h6

end LR6

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1_H2_R1_H2_R1.H3 :=
  ⟨LR6.α5 61 LR6.η3, LR6.α5 67 LR6.η4, LR6.α5 71 LR6.η6⟩
