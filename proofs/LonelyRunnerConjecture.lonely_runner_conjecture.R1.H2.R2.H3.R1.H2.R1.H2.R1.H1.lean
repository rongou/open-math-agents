import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R2.H3.R1.H2.R1.H2.R1
-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7c7f38df5ecbc9ab1a88358399b8737dce03d954/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.lean (via LTS Wiki)

namespace LR8

/- ## Kernel helpers -/

/-- The bits `s < n` with `f s`. -/
def α3 (f : Nat → Bool) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => Nat.add ih (bif f k then Nat.pow 2 k else 0)) n

/-- The values `f i`, `i < n`, side by side in slots of `W` bits. -/
def κ (W : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun k ih => Nat.add ih (Nat.mul (f k) (Nat.pow 2 (Nat.mul W k)))) n

/-- The values of a list side by side in slots of `S` bits. -/
def δ2 (S : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun v _ ih => Nat.add v (Nat.mul (Nat.pow 2 S) ih)) l

/-- `n` slots of `W` bits, each holding `1`. -/
def α8 (W n : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow 2 (Nat.mul W n)) 1) (Nat.sub (Nat.pow 2 W) 1)

/-- `f` holds on the value `2^i` of every set bit `i` of `Z` (lowest first). -/
def Θ (ε4 : Nat) (f : Nat → Bool) (fuel Z : Nat) : Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun Z => Nat.beq Z 0)
    (fun _ ih Z => bif Nat.beq Z 0 then true else
      Nat.rec (motive := fun _ => Bool) false
        (fun m _ => bif f (Nat.succ m) then ih (Nat.xor Z (Nat.succ m)) else false) (Nat.gcd Z ε4))
    fuel Z

/-- `k` from `v = (2^W)^k`. -/
def κ0 (W v : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.mod v (Nat.mul (Nat.sub (Nat.pow 2 W) 1) (Nat.sub (Nat.pow 2 W) 1))) 1)
    (Nat.sub (Nat.pow 2 W) 1)

/-- Residues `y0 + i`, `i < n`, with bit `W i` of `C` set (as literals `Nat.succ m`). -/
def θ2 (W n y0 C : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat) (fun _ _ => [])
    (fun _ ih y C =>
      Nat.rec (motive := fun _ => List Nat) (ih 1 (Nat.shiftRight C W))
        (fun m _ => bif Nat.beq (Nat.mod C 2) 1 then
            Nat.succ m :: ih (Nat.succ (Nat.succ m)) (Nat.shiftRight C W)
          else ih (Nat.succ (Nat.succ m)) (Nat.shiftRight C W)) y)
    n y0 C

/-- Run `sub x F` on the entries `x` of `l` outside `F`, adding each of them to `F` afterwards. -/
def γ2 (sub : Nat → Nat → Bool) (l : List Nat) (F : Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ ih F => bif Nat.beq (Nat.land F (Nat.pow 2 x)) 0 then
        (bif sub x F then ih (Nat.lor F (Nat.pow 2 x)) else false)
      else ih F) l F

/- ## Level `p`: rows and tables -/

/-- `s * a mod p` lies in `[p/8, 7p/8]`. -/
def δ3 (p a s : Nat) : Bool :=
  Nat.ble p (Nat.mul 8 (Nat.mod (Nat.mul s a) p)) &&
    Nat.ble (Nat.mul 8 (Nat.mod (Nat.mul s a) p)) (Nat.mul 7 p)

def hh (p : Nat) : Nat := Nat.div p 2
def mm (p : Nat) : Nat := Nat.div (Nat.sub p 1) 8
def ν (p : Nat) : Nat := Nat.sub (hh p) (mm p)
def ww (p : Nat) : Nat := Nat.add (ν p) 1
def ε4 (p : Nat) : Nat := Nat.pow 2 (ν p)

/-- Bit `r` is set iff the time `r + (p - 1) / 8 + 1` is good for the residue `a`. -/
def R (p a : Nat) : Nat :=
  Nat.shiftRight (α3 (δ3 p a) (Nat.add (hh p) 1)) (Nat.add (mm p) 1)

def α4 (p : Nat) : Nat := κ (ww p) (fun i => R p (Nat.succ i)) (hh p)
def Δ (p : Nat) : Nat := α8 (ww p) (hh p)
def δ8 (p : Nat) : Nat := Nat.mul (Δ p) (Nat.sub (Nat.pow 2 (ν p)) 1)
def ο (p : Nat) : Nat := Nat.mul (Δ p) (Nat.pow 2 (ν p))

/-- The residues in `[1, p/2]` that are bad at the time with bit value `v`. -/
def cl (p v : Nat) : List Nat :=
  θ2 (ww p) (hh p) 1 (Nat.xor (Δ p) (Nat.land (Nat.div (α4 p) v) (Δ p)))

def γ5 (p x : Nat) : Nat := Nat.land (Nat.mul (R p x) (Δ p)) (α4 p)
def PT (p v : Nat) : Nat := δ2 (Nat.mul (ww p) (hh p)) ((cl p v).map (γ5 p))
def β5 (p v : Nat) : Nat := α8 (ww p) (Nat.mul (cl p v).length (hh p))
def γ7 (p v : Nat) : Nat := Nat.mul (β5 p v) (Nat.sub (Nat.pow 2 (ν p)) 1)
def ψ (p v : Nat) : Nat := Nat.mul (β5 p v) (Nat.pow 2 (ν p))

/- ## Lifts: levels `2p`, `4p`, `8p` (rows in the log domain of the generator `g`) -/

/-- The position `m / p + o / L` is at distance at least `1/8` from `0`. -/
def ν2 (p L o m : Nat) : Bool :=
  Nat.ble (Nat.mul L p) (Nat.mul 8 (Nat.mod (Nat.add (Nat.mul L m) (Nat.mul p o)) (Nat.mul L p))) &&
    Nat.ble (Nat.mul 8 (Nat.mod (Nat.add (Nat.mul L m) (Nat.mul p o)) (Nat.mul L p)))
      (Nat.mul 7 (Nat.mul L p))

def υ2 (p g L o : Nat) : Nat :=
  α3 (fun k => ν2 p L o (Nat.mod (Nat.pow g k) p)) (Nat.mul 2 (Nat.sub p 1))

def DL (p g : Nat) : Nat :=
  κ 0 (fun j => Nat.mul j (Nat.pow 2 (Nat.mul 8 (Nat.mod (Nat.pow g j) p)))) (Nat.sub p 1)

def dl (p g t : Nat) : Nat := Nat.mod (Nat.shiftRight (DL p g) (Nat.mul 8 t)) 256

/-- Bit `i < p - 1` set: the time `g^i % p` is good for the residue `t` with offset `o / L`. -/
def δ5 (p g L o t : Nat) : Nat :=
  bif Nat.beq (Nat.mod (Nat.pow g (dl p g t)) p) t then
    Nat.mod (Nat.shiftRight (υ2 p g L o) (dl p g t)) (Nat.pow 2 (Nat.sub p 1))
  else 0

def γ8 (p : Nat) : Nat := α8 p 128
def γ9 (p : Nat) : Nat := Nat.mul (γ8 p) (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1)
def α5 (p : Nat) : Nat := Nat.mul (γ8 p) (Nat.pow 2 (Nat.sub p 1))

/-- The blocks `q < 128` with bit `i` of `q` equal to `b`, filled with `c`. -/
def κ1 (p c b i : Nat) : Nat :=
  κ p (fun q => bif Nat.beq (Nat.mod (Nat.shiftRight q i) 2) b then c else 0) 128

/-- Block `q`: the row of `t` with offset `o0` (bit `i` of `q` clear) or `o1` (bit set). -/
def V (p g L o0 o1 t i : Nat) : Nat :=
  Nat.lor
    (Nat.land (Nat.mul (δ5 p g L o0 t) (γ8 p)) (κ1 p (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1) 0 i))
    (Nat.land (Nat.mul (δ5 p g L o1 t) (γ8 p)) (κ1 p (Nat.sub (Nat.pow 2 (Nat.sub p 1)) 1) 1 i))

/-- AND of the `V`s of the residues `ts` with known classes `ds` mod `L / 2`, positions from `i`. -/
def Ω (p g L β : Nat) (ts ds : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat → Nat) (fun _ _ => γ9 p)
    (fun t _ ih ds i => List.rec (motive := fun _ => Nat) (γ9 p)
      (fun d ds' _ => Nat.land
        (V p g L (Nat.mod (Nat.mul β d) L) (Nat.mod (Nat.mul β (Nat.add d (Nat.div L 2))) L) t i)
        (ih ds' (Nat.succ i))) ds) ts ds i

/-- Guard bit of block `q` set iff block `q` of `X` is not zero. -/
def NZ (p X : Nat) : Nat := Nat.land (Nat.add X (γ9 p)) (α5 p)

def γ (q i : Nat) : Nat := Nat.mod (Nat.shiftRight q i) 2

/-- Parity patterns (bit `i` = parity of entry `i`) with one to five even entries. -/
def β6 (p : Nat) : Nat :=
  κ p (fun q => bif (Nat.ble 2 (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (γ q 0)
      (γ q 1)) (γ q 2)) (γ q 3)) (γ q 4)) (γ q 5)) (γ q 6)) &&
    Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (γ q 0)
      (γ q 1)) (γ q 2)) (γ q 3)) (γ q 4)) (γ q 5)) (γ q 6)) 6)
    then Nat.pow 2 (Nat.sub p 1) else 0) 128

def α9 (p z i acc : Nat) : Nat :=
  bif Nat.beq (γ z i) 1 then Nat.land acc (κ1 p (Nat.pow 2 (Nat.sub p 1)) 1 i) else acc

/-- Guard bits of the blocks `q` with bit `i` clear for some `i < 7` with bit `i` of `z` set. -/
def VZ (p z : Nat) : Nat :=
  Nat.xor (α5 p)
    (α9 p z 6 (α9 p z 5 (α9 p z 4 (α9 p z 3 (α9 p z 2 (α9 p z 1 (α9 p z 0 (α5 p))))))))

def dg (q b i : Nat) (acc : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) (0 :: acc) (fun m _ => Nat.succ m :: acc)
    (Nat.add (γ q i) (Nat.mul 2 (γ b i)))

/-- The digits `bit q i + 2 * bit b i`, `i < 7`, as literals. -/
def β7 (q b : Nat) : List Nat :=
  dg q b 0 (dg q b 1 (dg q b 2 (dg q b 3 (dg q b 4 (dg q b 5 (dg q b 6 []))))))

def η0 (p g : Nat) (ts : List Nat) (q b : Nat) : Bool :=
  Nat.beq (Nat.land (VZ p (Nat.sub 127 (Nat.lor q b)))
    (Nat.lor (NZ p (Ω p g 8 1 ts (β7 q b) 0)) (NZ p (Ω p g 8 3 ts (β7 q b) 0))))
    (VZ p (Nat.sub 127 (Nat.lor q b)))

def η1 (p g : Nat) (ts : List Nat) (q : Nat) : Bool :=
  Θ (Nat.pow 2 (Nat.mul p 128))
    (fun vz => Nat.rec (motive := fun _ => Bool) (η0 p g ts q 0)
      (fun m _ => η0 p g ts q (Nat.succ m)) (κ0 p (Nat.div vz (Nat.pow 2 (Nat.sub p 1))))) 129
    (Nat.xor (VZ p (Nat.sub 127 q))
      (Nat.land (VZ p (Nat.sub 127 q)) (NZ p (Ω p g 4 1 ts (β7 q 0) 0))))

def α1 (p g : Nat) (ts : List Nat) : Bool :=
  Θ (Nat.pow 2 (Nat.mul p 128))
    (fun vz => Nat.rec (motive := fun _ => Bool) (η1 p g ts 0)
      (fun m _ => η1 p g ts (Nat.succ m)) (κ0 p (Nat.div vz (Nat.pow 2 (Nat.sub p 1))))) 129
    (Nat.xor (β6 p) (Nat.land (β6 p) (NZ p (Ω p g 2 1 ts [0, 0, 0, 0, 0, 0, 0] 0))))

/- ## The search -/

/-- Row `x` of the pair test: every `y` outside `F` whose block is zero passes the lift check. -/
def γ6 (p g : Nat) (ch : List Nat) (U x F : Nat) : Bool :=
  bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.land U (R p x)) (Δ p)) (α4 p)) (δ8 p))
      (ο p)) (ο p) then true
  else Θ (Nat.pow 2 (Nat.mul (ww p) (hh p)))
    (fun vz => Nat.rec (motive := fun _ => Bool) false
      (fun m _ => bif Nat.beq (Nat.land F (Nat.pow 2 (Nat.succ m))) 0 then
          α1 p g (Nat.succ m :: x :: ch) else true)
      (Nat.succ (κ0 (ww p) (Nat.div vz (Nat.pow 2 (ν p))))))
    (Nat.succ (hh p))
    (Nat.xor (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.land U (R p x)) (Δ p)) (α4 p)) (δ8 p))
      (ο p)) (ο p))

/-- Two residues left: the pair test, then row by row if it finds a zero block. -/
def ο6 (p g : Nat) (ch : List Nat) (U F : Nat) : Bool :=
  bif Nat.beq U 0 then false else
  Nat.rec (motive := fun _ => Bool) false
    (fun m _ =>
      bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (β5 p (Nat.succ m))) (PT p (Nat.succ m)))
        (γ7 p (Nat.succ m))) (ψ p (Nat.succ m))) (ψ p (Nat.succ m)) then true
      else γ2 (γ6 p g ch U) (cl p (Nat.succ m)) F)
    (Nat.gcd U (ε4 p))

/-- Branch on the residues that are bad at the lowest time left in `U`. -/
def ν3 (p : Nat) (sub : List Nat → Nat → Nat → Bool) (ch : List Nat) (U F : Nat) : Bool :=
  bif Nat.beq U 0 then false else
  Nat.rec (motive := fun _ => Bool) false
    (fun m _ => γ2 (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p (Nat.succ m)) F)
    (Nat.gcd U (ε4 p))

def δ9 (p g : Nat) : List Nat → Nat → Nat → Bool := ν3 p (ν3 p (ν3 p (ο6 p g)))

/- ## Bit lemmas -/

theorem η2 (f : ℕ → Bool) (n : ℕ) :
    α3 f (n + 1) = α3 f n + (bif f n then 2 ^ n else 0) := rfl

theorem υ3 (f : ℕ → Bool) (n : ℕ) : α3 f n < 2 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [η2, pow_succ]
    cases f n
    · simp only [cond_false]; omega
    · simp only [cond_true]; omega

theorem δ1 (f : ℕ → Bool) (n s : ℕ) :
    (α3 f n).testBit s = (decide (s < n) && f s) := by
  induction n with
  | zero =>
    have : α3 f 0 = 0 := rfl
    simp [this]
  | succ n ih =>
    have hlt := υ3 f n
    have e : α3 f (n + 1) = 2 ^ n * (bif f n then 1 else 0) + α3 f n := by
      rw [η2]; cases f n <;> simp [Nat.add_comm]
    rw [e, Nat.testBit_two_pow_mul_add _ hlt, ih]
    by_cases h : s < n
    · simp [h, Nat.lt_succ_of_lt h]
    · rcases Nat.eq_or_lt_of_le (not_lt.mp h) with h1 | h1
      · subst h1; cases f n <;> simp
      · have h3 : ¬ s < n + 1 := by omega
        have h4 : (bif f n then 1 else 0 : ℕ).testBit (s - n) = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ^ 1 ≤ 2 ^ (s - n) := Nat.pow_le_pow_right (by norm_num) (by omega)
          cases f n <;> simp <;> omega
        simp [h, h3, h4]

theorem τ (W : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    κ W f (n + 1) = κ W f n + f n * 2 ^ (W * n) := rfl

theorem β0 {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) :
    κ W f n < 2 ^ (W * n) := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have h1 := ih (fun i hi => hf i (by omega))
    have h2 : f n + 1 ≤ 2 ^ W := hf n (by omega)
    have h3 : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
    rw [τ, h3]
    calc κ W f n + f n * 2 ^ (W * n) < 2 ^ (W * n) + f n * 2 ^ (W * n) :=
          Nat.add_lt_add_right h1 _
      _ = (f n + 1) * 2 ^ (W * n) := by ring
      _ ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ h2

theorem υ {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) (i r : ℕ)
    (hi : i < n) (hr : r < W) : (κ W f n).testBit (W * i + r) = (f i).testBit r := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlt := β0 (fun a (ha : a < n) => hf a (by omega))
    rw [τ, Nat.add_comm, Nat.mul_comm (f n), Nat.testBit_two_pow_mul_add _ hlt]
    rcases Nat.lt_or_ge i n with h | h
    · have h4 : W * (i + 1) ≤ W * n := Nat.mul_le_mul_left W h
      have : W * i + r < W * n := by rw [Nat.mul_add, Nat.mul_one] at h4; omega
      rw [if_pos this, ih (fun a ha => hf a (by omega)) h]
    · have hn : i = n := by omega
      subst hn
      rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem ε3 {W : ℕ} {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i < n, f i < 2 ^ W) (j : ℕ)
    (hj : W * n ≤ j) : (κ W f n).testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (β0 hf) (Nat.pow_le_pow_right (by norm_num) hj))

theorem ε8 (W c n : ℕ) :
    κ W (fun _ => c) n = c * κ W (fun _ => 1) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [τ, τ, ih]; ring

theorem ο7 (W : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    κ W f n + κ W g n = κ W (fun a => f a + g a) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [τ, τ, τ, ← ih]; ring

theorem Ψ1 (W n : ℕ) (hW : 0 < W) : α8 W n = κ W (fun _ => 1) n := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have key : κ W (fun _ => 1) n * (2 ^ W - 1) = 2 ^ (W * n) - 1 := by
    induction n with
    | zero =>
      show 0 * (2 ^ W - 1) = 2 ^ (W * 0) - 1
      simp
    | succ n ih =>
      have h1 : 1 ≤ 2 ^ (W * n) := Nat.one_le_two_pow
      have h3 : 2 ^ (W * (n + 1)) = 2 ^ (W * n) * 2 ^ W := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      have h4 : 2 ^ (W * n) * (2 ^ W - 1) = 2 ^ (W * n) * 2 ^ W - 2 ^ (W * n) := by
        rw [Nat.mul_sub, Nat.mul_one]
      have h5 : 2 ^ (W * n) ≤ 2 ^ (W * n) * 2 ^ W := Nat.le_mul_of_pos_right _ (by omega)
      rw [τ, Nat.add_mul, ih, Nat.one_mul, h4, h3]
      omega
  show (2 ^ (W * n) - 1) / (2 ^ W - 1) = _
  rw [← key]
  exact Nat.mul_div_cancel _ (by omega)

theorem θ3 (W n c : ℕ) (hW : 0 < W) : c * α8 W n = κ W (fun _ => c) n := by
  rw [Ψ1 W n hW, ε8 W c n]

theorem ξ {W n c : ℕ} (hW : 0 < W) (hc : c < 2 ^ W) (i r : ℕ) (hi : i < n)
    (hr : r < W) : (c * α8 W n).testBit (W * i + r) = c.testBit r := by
  rw [θ3 _ _ _ hW]
  exact υ (fun _ _ => hc) i r hi hr

theorem β3 {W n c : ℕ} (hW : 0 < W) (hc : c < 2 ^ W) : c * α8 W n < 2 ^ (W * n) := by
  rw [θ3 _ _ _ hW]
  exact β0 (fun _ _ => hc)

theorem ν4 (W n X : ℕ) (hW : 0 < W) (hX : X < 2 ^ (W * n)) :
    X = κ W (fun b => (X >>> (W * b)) % 2 ^ W) n := by
  have hf : ∀ i < n, (fun b => (X >>> (W * b)) % 2 ^ W) i < 2 ^ W :=
    fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos W)
  apply Nat.eq_of_testBit_eq
  intro j
  rcases Nat.lt_or_ge j (W * n) with h | h
  · have hb : j / W < n := (Nat.div_lt_iff_lt_mul hW).mpr (by rwa [Nat.mul_comm] at h)
    have h1 := υ hf (j / W) (j % W) hb (Nat.mod_lt _ hW)
    rw [Nat.div_add_mod] at h1
    rw [h1, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.div_add_mod]
    simp [Nat.mod_lt _ hW]
  · rw [ε3 hf j h]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) h))

/-- Zero detection: if adding `2^D - 1` to every block sets the guard bit of block `b`, that block
is not zero. -/
theorem ν5 {D n X : ℕ} (hX : X < 2 ^ ((D + 1) * n))
    (hg : ∀ b < n, X.testBit ((D + 1) * b + D) = false) {b : ℕ} (hb : b < n)
    (h : (X + α8 (D + 1) n * (2 ^ D - 1)).testBit ((D + 1) * b + D) = true) :
    ∃ r < D, X.testBit ((D + 1) * b + r) = true := by
  have hW : 0 < D + 1 := Nat.succ_pos D
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun b => (X >>> ((D + 1) * b)) % 2 ^ (D + 1) := ⟨_, rfl⟩
  have hfb : ∀ a r, r < D + 1 → (f a).testBit r = X.testBit ((D + 1) * a + r) := by
    intro a r hr
    rw [hf]
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hr, decide_true, Bool.true_and]
  have hflt : ∀ a < n, f a < 2 ^ D := by
    intro a ha
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with h1 | h1
    · rw [← h1, hfb a D (by omega)]; exact hg a ha
    · apply Nat.testBit_lt_two_pow
      have h2 : f a < 2 ^ (D + 1) := by rw [hf]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) h1)
  have hXeq : X = κ (D + 1) f n := by rw [hf]; exact ν4 _ _ _ hW hX
  have hpos : 0 < 2 ^ D := Nat.two_pow_pos D
  have hsum : X + α8 (D + 1) n * (2 ^ D - 1) = κ (D + 1) (fun a => f a + (2 ^ D - 1)) n := by
    rw [Nat.mul_comm, θ3 _ _ _ hW, ← ο7, ← hXeq]
  have hbd : ∀ a < n, (fun a => f a + (2 ^ D - 1)) a < 2 ^ (D + 1) := by
    intro a ha
    have := hflt a ha
    rw [pow_succ]
    show f a + (2 ^ D - 1) < 2 ^ D * 2
    omega
  rw [hsum, υ hbd b D hb (by omega)] at h
  have hne : f b ≠ 0 := by
    intro h0
    rw [h0, Nat.zero_add, Nat.testBit_lt_two_pow (by omega : 2 ^ D - 1 < 2 ^ D)] at h
    cases h
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero hne
  have hrD : r < D := by
    by_contra hc
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hflt b hb)
      (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))
    rw [this] at hr
    cases hr
  exact ⟨r, hrD, by rw [← hfb b r (by omega)]; exact hr⟩

theorem β2 {D n b : ℕ} (hb : b < n) :
    (α8 (D + 1) n * 2 ^ D).testBit ((D + 1) * b + D) = true := by
  rw [Nat.mul_comm, ξ (Nat.succ_pos D) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    b D hb (by omega), Nat.testBit_two_pow_self]

/-- The lowest set bit, by a gcd with a power of two. -/
theorem ρ5 {Z N : ℕ} (hZ : Z ≠ 0) (hlt : Z < 2 ^ N) :
    ∃ r < N, Nat.gcd Z (2 ^ N) = 2 ^ r ∧ Z.testBit r = true := by
  obtain ⟨r, hr, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Nat.gcd_dvd_right Z (2 ^ N))
  have hdz : 2 ^ r ∣ Z := hg ▸ Nat.gcd_dvd_left Z (2 ^ N)
  have hrN : r < N := by
    rcases Nat.lt_or_ge r N with h | h
    · exact h
    · have : r = N := le_antisymm hr h
      subst this
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hZ) hdz) (not_le.mpr hlt)
  refine ⟨r, hrN, hg, ?_⟩
  obtain ⟨q, hq⟩ := hdz
  have hq2 : q % 2 = 1 := by
    by_contra hc
    have hq0 : q % 2 = 0 := by omega
    obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hq0
    have h1 : 2 ^ (r + 1) ∣ Z := ⟨q', by rw [hq, hq', pow_succ]; ring⟩
    have h2 : 2 ^ (r + 1) ∣ 2 ^ N := Nat.pow_dvd_pow 2 (by omega)
    have h3 : 2 ^ (r + 1) ∣ 2 ^ r := hg ▸ Nat.dvd_gcd h1 h2
    have h4 := Nat.le_of_dvd (Nat.two_pow_pos r) h3
    rw [pow_succ] at h4
    have : 0 < 2 ^ r := Nat.two_pow_pos r
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
  simp [hq2]

theorem ξ6 (ε4 : ℕ) (f : ℕ → Bool) (Z : ℕ) : Θ ε4 f 0 Z = Nat.beq Z 0 := rfl

theorem ξ7 (ε4 : ℕ) (f : ℕ → Bool) (fuel Z : ℕ) :
    Θ ε4 f (fuel + 1) Z = (bif Nat.beq Z 0 then true else
      Nat.rec (motive := fun _ => Bool) false
        (fun m _ => bif f (Nat.succ m) then Θ ε4 f fuel (Nat.xor Z (Nat.succ m)) else false)
        (Nat.gcd Z ε4)) := rfl

theorem α6 {Z : ℕ} (hZ : Z ≠ 0) : Nat.beq Z 0 = false := by
  cases h : Nat.beq Z 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) hZ

theorem ε5 {N : ℕ} {f : ℕ → Bool} : ∀ (fuel Z : ℕ), Θ (2 ^ N) f fuel Z = true →
    Z < 2 ^ N → ∀ i, Z.testBit i = true → f (2 ^ i) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro Z h _ i hi
    rw [ξ6] at h
    have : Z = 0 := Nat.eq_of_beq_eq_true h
    subst this
    simp at hi
  | succ fuel ih =>
    intro Z h hlt i hi
    rw [ξ7] at h
    have hZ : Z ≠ 0 := by
      rintro rfl
      simp at hi
    rw [α6 hZ, cond_false] at h
    obtain ⟨r, hrN, hg, hbit⟩ := ρ5 hZ hlt
    rw [hg] at h
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ r = m + 1 := ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩
    rw [hm] at h
    change (bif f (m + 1) then Θ (2 ^ N) f fuel (Nat.xor Z (m + 1)) else false) = true at h
    rw [← hm] at h
    cases hf : f (2 ^ r) with
    | false => rw [hf] at h; cases h
    | true =>
      rw [hf, cond_true] at h
      by_cases hir : i = r
      · subst hir; exact hf
      · apply ih _ h (Nat.xor_lt_two_pow hlt (Nat.pow_lt_pow_right (by norm_num) hrN)) i
        show (Z ^^^ 2 ^ r).testBit i = true
        rw [Nat.testBit_xor, hi, Nat.testBit_two_pow]
        simp [Ne.symm hir]

/-- The exponent of a power of `2^W`, by a reduction modulo `(2^W - 1)^2`. -/
theorem ο2 (W k : ℕ) (hW : 2 ≤ W) (hk : k + 1 < 2 ^ W) : κ0 W ((2 ^ W) ^ k) = k := by
  obtain ⟨c, hc⟩ : ∃ c, 2 ^ W = c + 1 := ⟨2 ^ W - 1, by have := Nat.two_pow_pos W; omega⟩
  have key : ∀ k, ∃ q, (c + 1) ^ k = q * (c * c) + (1 + k * c) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨q * (c + 1) + k, by rw [pow_succ, hq]; ring⟩
  obtain ⟨q, hq⟩ := key k
  have hkc : k < c := by omega
  have hc2 : 2 ≤ c := by
    have : 2 ^ 2 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    omega
  have hlt : 1 + k * c < c * c := by
    have h1 : (k + 1) * c ≤ c * c := Nat.mul_le_mul_right c hkc
    have h2 : (k + 1) * c = k * c + c := by ring
    omega
  have hcpos : 0 < c := by omega
  show ((2 ^ W) ^ k % ((2 ^ W - 1) * (2 ^ W - 1)) - 1) / (2 ^ W - 1) = k
  rw [hc, Nat.add_sub_cancel, hq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt,
    Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hcpos]

theorem ρ6 (W n m C : ℕ) :
    θ2 W (n + 1) (m + 1) C = (bif Nat.beq (C % 2) 1 then
      (m + 1) :: θ2 W n (m + 2) (C >>> W) else θ2 W n (m + 2) (C >>> W)) := rfl

theorem υ4 (W : ℕ) : ∀ n y C, 1 ≤ y → ∀ i < n, C.testBit (W * i) = true →
    y + i ∈ θ2 W n y C := by
  intro n
  induction n with
  | zero => intro y C _ i hi; omega
  | succ n ih =>
    intro y C hy i hi hbit
    obtain ⟨m, rfl⟩ : ∃ m, y = m + 1 := ⟨y - 1, by omega⟩
    rw [ρ6]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have h1 : C % 2 = 1 := by
        rw [Nat.mul_zero, Nat.testBit_zero] at hbit
        simpa using hbit
      have h2 : Nat.beq (C % 2) 1 = true := by rw [h1]; rfl
      rw [h2]
      simp
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h2 : (C >>> W).testBit (W * i') = true := by
        rw [Nat.testBit_shiftRight, ← hbit]
        congr 1
        ring
      have h3 := ih (m + 2) (C >>> W) (by omega) i' (by omega) h2
      have e : m + 1 + (i' + 1) = m + 2 + i' := by omega
      rw [e]
      cases Nat.beq (C % 2) 1
      · exact h3
      · exact List.mem_cons_of_mem _ h3

theorem ξ8 (S v : ℕ) (vs : List ℕ) : δ2 S (v :: vs) = v + 2 ^ S * δ2 S vs := rfl

theorem θ4 (S : ℕ) : ∀ (l : List ℕ), (∀ v ∈ l, v < 2 ^ S) → ∀ j r, j < l.length →
    r < S → (δ2 S l).testBit (S * j + r) = (l.getD j 0).testBit r := by
  intro l
  induction l with
  | nil => intro _ j r hj; simp at hj
  | cons v vs ih =>
    intro h j r hj hr
    have h2 : v < 2 ^ S := h v (List.mem_cons_self ..)
    rw [ξ8, Nat.add_comm, Nat.testBit_two_pow_mul_add _ h2]
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      rw [Nat.mul_zero, Nat.zero_add, if_pos hr]
      rfl
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e : S * (j' + 1) + r - S = S * j' + r := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hge : ¬ S * (j' + 1) + r < S := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [if_neg hge, e, ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) j' r
        (by simpa using hj) hr]
      rfl

theorem Ξ (F x : ℕ) : F &&& 2 ^ x = 0 ↔ F.testBit x = false := by
  constructor
  · intro h
    have := congrArg (fun z => z.testBit x) h
    simpa using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : x = j
    · subst hj; simp [h]
    · simp [hj]

theorem ρ7 (sub : ℕ → ℕ → Bool) (x : ℕ) (xs : List ℕ) (F : ℕ) :
    γ2 sub (x :: xs) F = (bif Nat.beq (Nat.land F (Nat.pow 2 x)) 0 then
      (bif sub x F then γ2 sub xs (Nat.lor F (Nat.pow 2 x)) else false) else γ2 sub xs F) := rfl

/-- `iter` reaches the first entry of `l` with the property `P`, with a set `F'` that still avoids
`P`. -/
theorem η3 {sub : ℕ → ℕ → Bool} {P : ℕ → Prop} : ∀ (l : List ℕ) (F : ℕ),
    γ2 sub l F = true → (∃ x ∈ l, P x) → (∀ x, P x → F.testBit x = false) →
    ∃ x F', P x ∧ sub x F' = true ∧ ∀ z, P z → F'.testBit z = false := by
  intro l
  induction l with
  | nil =>
    intro F _ hex
    obtain ⟨x, hx, _⟩ := hex
    simp at hx
  | cons x xs ih =>
    intro F h hex hF
    rw [ρ7] at h
    by_cases hx : F.testBit x = true
    · have hb : Nat.beq (Nat.land F (Nat.pow 2 x)) 0 = false := by
        apply α6
        intro h0
        have := (Ξ F x).1 h0
        rw [this] at hx
        cases hx
      rw [hb, cond_false] at h
      have hnP : ¬ P x := fun hp => by rw [hF x hp] at hx; cases hx
      obtain ⟨z, hz, hPz⟩ := hex
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact absurd hPz hnP
      · exact ih F h ⟨z, hz', hPz⟩ hF
    · have hx' : F.testBit x = false := by simpa using hx
      have hb : Nat.beq (Nat.land F (Nat.pow 2 x)) 0 = true := by
        have h0 : F &&& 2 ^ x = 0 := (Ξ F x).2 hx'
        show Nat.beq (F &&& 2 ^ x) 0 = true
        rw [h0]
        rfl
      rw [hb, cond_true] at h
      cases hs : sub x F with
      | false => rw [hs] at h; cases h
      | true =>
        rw [hs, cond_true] at h
        by_cases hP : P x
        · exact ⟨x, F, hP, hs, hF⟩
        · obtain ⟨z, hz, hPz⟩ := hex
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact absurd hPz hP
          · refine ih _ h ⟨z, hz', hPz⟩ (fun w hw => ?_)
            show (F ||| 2 ^ x).testBit w = false
            rw [Nat.testBit_or, hF w hw, Nat.testBit_two_pow]
            have : x ≠ w := fun e => hP (e ▸ hw)
            simp [this]

/- ## Soundness of the search -/

/-- The runner with speed `y` is lonely at the time `s / (8p)`. -/
def In (p s y : ℕ) : Prop := p ≤ s * y % (8 * p) ∧ s * y % (8 * p) ≤ 7 * p

/-- Two odd lifts and a lift divisible by 8. -/
def υ5 (ys : List ℕ) : Prop := 2 ≤ (ys.map (· % 2)).sum ∧ ∃ y ∈ ys, y % 8 = 0

def β8 (p : ℕ) (ys : List ℕ) : Prop := υ5 ys → ∃ s, ∀ y ∈ ys, In p s y

theorem β1 {p : ℕ} {l l' : List ℕ} (h : l.Perm l') (hg : β8 p l) : β8 p l' := by
  intro hc
  have hc' : υ5 l := by
    refine ⟨?_, ?_⟩
    · rw [(h.map (· % 2)).sum_eq]; exact hc.1
    · obtain ⟨y, hy, h8⟩ := hc.2; exact ⟨y, h.mem_iff.mpr hy, h8⟩
  obtain ⟨s, hs⟩ := hg hc'
  exact ⟨s, fun y hy => hs y (h.mem_iff.mpr hy)⟩

theorem υ6 {p a s : ℕ} :
    δ3 p a s = true ↔ p ≤ 8 * (s * a % p) ∧ 8 * (s * a % p) ≤ 7 * p := by
  show (Nat.ble p (8 * (s * a % p)) && Nat.ble (8 * (s * a % p)) (7 * p)) = true ↔ _
  simp [Nat.ble_eq]

theorem ψ4 {p a s y : ℕ} (h : δ3 p a s = true) (hy : y % p = a) : In p (8 * s) y := by
  obtain ⟨h1, h2⟩ := υ6.mp h
  have e1 : 8 * s * y % (8 * p) = 8 * (s * y % p) := by rw [Nat.mul_assoc, Nat.mul_mod_mul_left]
  have e2 : s * y % p = s * a % p := by rw [← hy, Nat.mul_mod_mod]
  unfold In
  rw [e1, e2]
  exact ⟨h1, h2⟩

theorem ν6 (p : ℕ) : ν p = p / 2 - (p - 1) / 8 := rfl

theorem α09 (p a : ℕ) : R p a = α3 (δ3 p a) (p / 2 + 1) >>> ((p - 1) / 8 + 1) := rfl

theorem κ2 (p a r : ℕ) : (R p a).testBit r =
    (decide ((p - 1) / 8 + 1 + r < p / 2 + 1) && δ3 p a ((p - 1) / 8 + 1 + r)) := by
  rw [α09, Nat.testBit_shiftRight, δ1]

theorem Ψ2 (p a : ℕ) : R p a < 2 ^ ν p := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [κ2]
  have : ¬ ((p - 1) / 8 + 1 + i < p / 2 + 1) := by rw [ν6] at hi; omega
  simp [this]

theorem ο8 (p a : ℕ) : R p a < 2 ^ (ν p + 1) :=
  lt_trans (Ψ2 p a) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

theorem Γ {p a r : ℕ} (h : (R p a).testBit r = true) :
    δ3 p a ((p - 1) / 8 + 1 + r) = true := by
  rw [κ2, Bool.and_eq_true] at h
  exact h.2

theorem ν7 (p : ℕ) : α4 p = κ (ν p + 1) (fun i => R p (i + 1)) (p / 2) := rfl

theorem β9 (p i r : ℕ) (hi : i < p / 2) (hr : r < ν p + 1) :
    (α4 p).testBit ((ν p + 1) * i + r) = (R p (i + 1)).testBit r := by
  rw [ν7]
  exact υ (fun a _ => ο8 p (a + 1)) i r hi hr

theorem ψ5 (p : ℕ) : α4 p < 2 ^ ((ν p + 1) * (p / 2)) := by
  rw [ν7]
  exact β0 (fun a _ => ο8 p (a + 1))

theorem γ0 (p : ℕ) : Δ p = α8 (ν p + 1) (p / 2) := rfl

theorem Ψ3 (p v : ℕ) :
    cl p v = θ2 (ν p + 1) (p / 2) 1 (Δ p ^^^ ((α4 p / v) &&& Δ p)) := rfl

theorem ρ8 {p r x : ℕ} (hr : r < ν p) (hx1 : 1 ≤ x) (hxh : x ≤ p / 2)
    (hbad : (R p x).testBit r = false) : x ∈ cl p (2 ^ r) := by
  rw [Ψ3]
  have hrep : (Δ p).testBit ((ν p + 1) * (x - 1)) = true := by
    have h1 := ξ (W := ν p + 1) (n := p / 2) (c := 1) (Nat.succ_pos _)
      (Nat.one_lt_two_pow (by omega)) (x - 1) 0 (by omega) (Nat.succ_pos _)
    rw [Nat.one_mul] at h1
    rw [γ0]
    exact h1
  have hrall : (α4 p / 2 ^ r).testBit ((ν p + 1) * (x - 1)) = false := by
    rw [Nat.testBit_div_two_pow, β9 p (x - 1) r (by omega) (by omega),
      show x - 1 + 1 = x by omega]
    exact hbad
  have h := υ4 (ν p + 1) (p / 2) 1 (Δ p ^^^ ((α4 p / 2 ^ r) &&& Δ p)) le_rfl (x - 1)
    (by omega) (by rw [Nat.testBit_xor, Nat.testBit_and, hrep, hrall]; rfl)
  rwa [show 1 + (x - 1) = x by omega] at h

/-- A set guard bit after the addition gives a common bit of `U` and of block `b` of `P`. -/
theorem ν8 {D n U P : ℕ} (hU : U < 2 ^ D) {b : ℕ} (hb : b < n)
    (h : (((U * α8 (D + 1) n) &&& P) + α8 (D + 1) n * (2 ^ D - 1)).testBit ((D + 1) * b + D) = true) :
    ∃ r < D, U.testBit r = true ∧ P.testBit ((D + 1) * b + r) = true := by
  have hU' : U < 2 ^ (D + 1) :=
    lt_trans hU (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  have hX : (U * α8 (D + 1) n) &&& P < 2 ^ ((D + 1) * n) :=
    lt_of_le_of_lt Nat.and_le_left (β3 (Nat.succ_pos D) hU')
  have hg : ∀ b' < n, ((U * α8 (D + 1) n) &&& P).testBit ((D + 1) * b' + D) = false := by
    intro b' hb'
    rw [Nat.testBit_and, ξ (Nat.succ_pos D) hU' b' D hb' (Nat.lt_succ_self D),
      Nat.testBit_lt_two_pow hU]
    rfl
  obtain ⟨r, hr, hbit⟩ := ν5 hX hg hb h
  rw [Nat.testBit_and, ξ (Nat.succ_pos D) hU' b r hb (by omega),
    Bool.and_eq_true] at hbit
  exact ⟨r, hr, hbit.1, hbit.2⟩

theorem Ψ4 (p v : ℕ) :
    PT p v = δ2 ((ν p + 1) * (p / 2)) ((cl p v).map (γ5 p)) := rfl
theorem ο9 (p x : ℕ) : γ5 p x = (R p x * Δ p) &&& α4 p := rfl
theorem ν9 (p v : ℕ) : β5 p v = α8 (ν p + 1) ((cl p v).length * (p / 2)) := rfl
theorem ρ9 (p v : ℕ) : γ7 p v = β5 p v * (2 ^ ν p - 1) := rfl
theorem ρ0 (p v : ℕ) : ψ p v = β5 p v * 2 ^ ν p := rfl
theorem τ0 (p : ℕ) : δ8 p = Δ p * (2 ^ ν p - 1) := rfl
theorem η4 (p : ℕ) : ο p = Δ p * 2 ^ ν p := rfl

theorem θ5 (p x i r : ℕ) (hi : i < p / 2) (hr : r < ν p + 1) :
    (γ5 p x).testBit ((ν p + 1) * i + r) = ((R p x).testBit r && (R p (i + 1)).testBit r) := by
  rw [ο9, Nat.testBit_and, γ0,
    ξ (Nat.succ_pos _) (ο8 p x) i r hi hr, β9 p i r hi hr]

theorem τ1 (p x : ℕ) : γ5 p x < 2 ^ ((ν p + 1) * (p / 2)) :=
  lt_of_le_of_lt Nat.and_le_right (ψ5 p)

/-- The pair test: if no block is zero, every pair `(x, i + 1)` with `x` in the list shares a time
with `U`. -/
theorem ρ1 {p v U : ℕ} (hU : U < 2 ^ ν p)
    (h : Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (β5 p v)) (PT p v)) (γ7 p v))
      (ψ p v)) (ψ p v) = true) :
    ∀ x ∈ cl p v, ∀ i < p / 2, ∃ r < ν p, U.testBit r = true ∧ (R p x).testBit r = true ∧
      (R p (i + 1)).testBit r = true := by
  intro x hx i hi
  obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
  have heq : (((U * β5 p v) &&& PT p v) + γ7 p v) &&& ψ p v = ψ p v :=
    Nat.eq_of_beq_eq_true h
  have hb : j * (p / 2) + i < (cl p v).length * (p / 2) := by
    have h1 : (j + 1) * (p / 2) ≤ (cl p v).length * (p / 2) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hbit := congrArg (fun z => z.testBit ((ν p + 1) * (j * (p / 2) + i) + ν p)) heq
  simp only [Nat.testBit_and] at hbit
  have hG : (ψ p v).testBit ((ν p + 1) * (j * (p / 2) + i) + ν p) = true := by
    rw [ρ0, ν9]
    exact β2 hb
  rw [hG, Bool.and_true, ρ9, ν9] at hbit
  obtain ⟨r, hr, hUr, hPr⟩ := ν8 hU hb hbit
  refine ⟨r, hr, hUr, ?_⟩
  have e : (ν p + 1) * (j * (p / 2) + i) + r =
      (ν p + 1) * (p / 2) * j + ((ν p + 1) * i + r) := by ring
  have hlt : (ν p + 1) * i + r < (ν p + 1) * (p / 2) := by
    have h1 : (ν p + 1) * (i + 1) ≤ (ν p + 1) * (p / 2) := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega
  have hjm : j < ((cl p v).map (γ5 p)).length := by simpa using hj
  rw [e, Ψ4, θ4 _ _ (by
      intro w hw
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw
      exact τ1 p z) j _ hjm hlt,
    List.getD_eq_getElem _ _ hjm, List.getElem_map, hjx, θ5 p x i r hi (by omega),
    Bool.and_eq_true] at hPr
  exact hPr

theorem ρ2 (p g : ℕ) (ch : List ℕ) (U x F : ℕ) : γ6 p g ch U x F =
    (bif Nat.beq (((((U &&& R p x) * Δ p) &&& α4 p) + δ8 p) &&& ο p) (ο p) then true
     else Θ (2 ^ ((ν p + 1) * (p / 2)))
       (fun vz => Nat.rec (motive := fun _ => Bool) false
          (fun m _ => bif Nat.beq (Nat.land F (Nat.pow 2 (Nat.succ m))) 0 then
            α1 p g (Nat.succ m :: x :: ch) else true)
          (Nat.succ (κ0 (ν p + 1) (vz / 2 ^ ν p))))
       (p / 2 + 1)
       ((((((U &&& R p x) * Δ p) &&& α4 p) + δ8 p) &&& ο p) ^^^ ο p)) := rfl

theorem τ2 (p i : ℕ) (hi : i < p / 2) : i + 1 < 2 ^ (ν p + 1) := by
  have h1 : ν p < 2 ^ ν p := Nat.lt_two_pow_self
  have h2 : 2 ^ (ν p + 1) = 2 * 2 ^ ν p := by rw [pow_succ]; ring
  rw [ν6] at h1 h2 ⊢
  omega

/-- A row of the pair test: every `i + 1` shares a time with `x` and `U`, or lies in `F`, or passes the
lift check together with `x` and the chosen residues. -/
theorem ξ0 {p g : ℕ} {ch : List ℕ} {U x F : ℕ} (hp : 8 ≤ p) (hU : U < 2 ^ ν p)
    (h : γ6 p g ch U x F = true) :
    ∀ i < p / 2, (∃ r < ν p, U.testBit r = true ∧ (R p x).testBit r = true ∧
      (R p (i + 1)).testBit r = true) ∨ F.testBit (i + 1) = true ∨
      α1 p g ((i + 1) :: x :: ch) = true := by
  intro i hi
  rw [ρ2] at h
  have hU' : U &&& R p x < 2 ^ ν p := lt_of_le_of_lt Nat.and_le_left hU
  obtain ⟨X, hXdef⟩ : ∃ X, X = (((U &&& R p x) * Δ p) &&& α4 p) + δ8 p := ⟨_, rfl⟩
  rw [← hXdef] at h
  by_cases hbit : X.testBit ((ν p + 1) * i + ν p) = true
  · left
    rw [hXdef, τ0, γ0] at hbit
    obtain ⟨r, hr, hUr, hPr⟩ := ν8 hU' hi hbit
    rw [β9 p i r hi (by omega)] at hPr
    rw [Nat.testBit_and, Bool.and_eq_true] at hUr
    exact ⟨r, hr, hUr.1, hUr.2, hPr⟩
  · right
    have hbit' : X.testBit ((ν p + 1) * i + ν p) = false := by simpa using hbit
    have hG : (ο p).testBit ((ν p + 1) * i + ν p) = true := by
      rw [η4, γ0]
      exact β2 hi
    have hne : Nat.beq (X &&& ο p) (ο p) = false := by
      cases hc : Nat.beq (X &&& ο p) (ο p) with
      | false => rfl
      | true =>
        have h1 := congrArg (fun z => z.testBit ((ν p + 1) * i + ν p)) (Nat.eq_of_beq_eq_true hc)
        simp only [Nat.testBit_and, hbit', hG] at h1
        cases h1
    rw [hne, cond_false] at h
    have hGlt : ο p < 2 ^ ((ν p + 1) * (p / 2)) := by
      rw [η4, γ0, Nat.mul_comm]
      exact β3 (Nat.succ_pos _) (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
    have hZlt : (X &&& ο p) ^^^ ο p < 2 ^ ((ν p + 1) * (p / 2)) :=
      Nat.xor_lt_two_pow (lt_of_le_of_lt Nat.and_le_right hGlt) hGlt
    have hZbit : ((X &&& ο p) ^^^ ο p).testBit ((ν p + 1) * i + ν p) = true := by
      rw [Nat.testBit_xor, Nat.testBit_and, hbit', hG]
      rfl
    have hf := ε5 _ _ h hZlt _ hZbit
    have e1 : 2 ^ ((ν p + 1) * i + ν p) / 2 ^ ν p = (2 ^ (ν p + 1)) ^ i := by
      rw [Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.pow_mul]
    have hW2 : 2 ≤ ν p + 1 := by rw [ν6]; omega
    simp only [e1, ο2 _ _ hW2 (τ2 p i hi)] at hf
    change (bif Nat.beq (Nat.land F (Nat.pow 2 (i + 1))) 0 then
      α1 p g ((i + 1) :: x :: ch) else true) = true at hf
    by_cases hF : F.testBit (i + 1) = true
    · left; exact hF
    · right
      have h0 : F &&& 2 ^ (i + 1) = 0 := (Ξ F (i + 1)).2 (by simpa using hF)
      have hb : Nat.beq (Nat.land F (Nat.pow 2 (i + 1))) 0 = true := by
        show Nat.beq (F &&& 2 ^ (i + 1)) 0 = true
        rw [h0]
        rfl
      rw [hb, cond_true] at hf
      exact hf

/-- The lift check is sound for the generator `g`. -/
def ξ1 (p g : ℕ) : Prop :=
  ∀ ts : List ℕ, α1 p g ts = true → ∀ ys : List ℕ, ys.map (· % p) = ts → ys.length = 7 →
    β8 p ys

/-- `sub` settles every tuple made of the chosen lifts `yc` and `k` more lifts outside `F`. -/
def η5 (p k : ℕ) (sub : List ℕ → ℕ → ℕ → Bool) : Prop :=
  ∀ (ch : List ℕ) (U F : ℕ), sub ch U F = true → ∀ yc yr : List ℕ, yc.map (· % p) = ch →
    yr.length = k → yc.length + k = 7 →
    (∀ y ∈ yr, 1 ≤ y % p ∧ y % p ≤ p / 2 ∧ F.testBit (y % p) = false) → U < 2 ^ ν p →
    (∀ r, U.testBit r = true → ∀ y ∈ yc, δ3 p (y % p) ((p - 1) / 8 + 1 + r) = true) →
    β8 p (yc ++ yr)

theorem θ6 {p r : ℕ} {l : List ℕ}
    (h : ∀ y ∈ l, δ3 p (y % p) ((p - 1) / 8 + 1 + r) = true) : β8 p l :=
  fun _ => ⟨8 * ((p - 1) / 8 + 1 + r), fun y hy => ψ4 (h y hy) rfl⟩

theorem η6 {D U : ℕ} {F : ℕ → Bool} (hU : U < 2 ^ D)
    (h : (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => F (Nat.succ m)) (Nat.gcd U (2 ^ D))) = true) :
    ∃ r < D, U.testBit r = true ∧ F (2 ^ r) = true := by
  have hU0 : U ≠ 0 := by
    rintro rfl
    cases h
  rw [α6 hU0, cond_false] at h
  obtain ⟨r, hr, hg, hbit⟩ := ρ5 hU0 hU
  rw [hg] at h
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ r = m + 1 := ⟨2 ^ r - 1, by have := Nat.two_pow_pos r; omega⟩
  rw [hm] at h
  exact ⟨r, hr, hbit, by rw [hm]; exact h⟩

theorem τ3 (p g : ℕ) (ch : List ℕ) (U F : ℕ) : ο6 p g ch U F =
    (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => (fun v => bif Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (β5 p v)) (PT p v))
          (γ7 p v)) (ψ p v)) (ψ p v) then true
        else γ2 (γ6 p g ch U) (cl p v) F) (Nat.succ m)) (Nat.gcd U (2 ^ ν p))) := rfl

theorem ξ9 {p g : ℕ} (hp : 8 ≤ p) (hL : ξ1 p g) : η5 p 2 (ο6 p g) := by
  intro ch U F h yc yr hch hlen htot hyr hU hgood
  rw [τ3] at h
  obtain ⟨r, hr, hUr, h⟩ := η6 (F := fun v => bif Nat.beq (Nat.land (Nat.add (Nat.land
    (Nat.mul U (β5 p v)) (PT p v)) (γ7 p v)) (ψ p v)) (ψ p v) then true
    else γ2 (γ6 p g ch U) (cl p v) F) hU h
  obtain ⟨y1, y2, rfl⟩ := List.length_eq_two.mp hlen
  have hy1 := hyr y1 (by simp)
  have hy2 := hyr y2 (by simp)
  -- a time that is good for the chosen lifts and for both remaining ones
  have fin : ∀ ya yb r', U.testBit r' = true → (R p (ya % p)).testBit r' = true →
      (R p (yb % p)).testBit r' = true → β8 p (yc ++ [ya, yb]) := by
    intro ya yb r' h0 h1 h2
    apply θ6 (r := r')
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hgood r' h0 y hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact Γ h1
      · exact Γ h2
  -- a row of the pair test, for the lift `yx` of the row and the other lift `yo`
  have row : ∀ yx yo F', 1 ≤ yo % p → yo % p ≤ p / 2 → γ6 p g ch U (yx % p) F' = true →
      F'.testBit (yo % p) = false → β8 p (yc ++ [yx, yo]) := by
    intro yx yo F' ho1 ho2 hrow hFo
    have e : yo % p - 1 + 1 = yo % p := by omega
    rcases ξ0 hp hU hrow (yo % p - 1) (by omega) with ⟨r', _, h0, h1, h2⟩ | hF | hlift
    · rw [e] at h2
      exact fin yx yo r' h0 h1 h2
    · rw [e, hFo] at hF
      cases hF
    · rw [e] at hlift
      have hG := hL _ hlift (yo :: yx :: yc) (by simp [hch]) (by simp; omega)
      exact β1 ((List.Perm.swap yx yo yc).trans
        (List.perm_append_comm (l₁ := [yx, yo]) (l₂ := yc))) hG
  -- the case of a lift `ya` that is bad at the time `r`
  have key : ∀ ya yb, 1 ≤ ya % p → ya % p ≤ p / 2 → 1 ≤ yb % p → yb % p ≤ p / 2 →
      F.testBit (ya % p) = false → F.testBit (yb % p) = false →
      (R p (ya % p)).testBit r = false → β8 p (yc ++ [ya, yb]) := by
    intro ya yb ha1 ha2 hb1 hb2 hFa hFb hbad
    have hmem : ya % p ∈ cl p (2 ^ r) := ρ8 hr ha1 ha2 hbad
    cases hfast : Nat.beq (Nat.land (Nat.add (Nat.land (Nat.mul U (β5 p (2 ^ r))) (PT p (2 ^ r)))
        (γ7 p (2 ^ r))) (ψ p (2 ^ r))) (ψ p (2 ^ r)) with
    | true =>
      obtain ⟨r', _, h0, h1, h2⟩ := ρ1 hU hfast (ya % p) hmem (yb % p - 1) (by omega)
      rw [show yb % p - 1 + 1 = yb % p by omega] at h2
      exact fin ya yb r' h0 h1 h2
    | false =>
      simp only [hfast, cond_false] at h
      obtain ⟨x, F', hP, hrow, hF'⟩ := η3 (P := fun x => x = ya % p ∨ x = yb % p) _ F h
        ⟨ya % p, hmem, Or.inl rfl⟩ (fun x hx => by rcases hx with rfl | rfl <;> assumption)
      rcases hP with rfl | rfl
      · exact row ya yb F' hb1 hb2 hrow (hF' _ (Or.inr rfl))
      · refine β1 ?_ (row yb ya F' ha1 ha2 hrow (hF' _ (Or.inl rfl)))
        exact (List.Perm.swap ya yb []).append_left yc
  by_cases hb1 : (R p (y1 % p)).testBit r = true
  · by_cases hb2 : (R p (y2 % p)).testBit r = true
    · exact fin y1 y2 r hUr hb1 hb2
    · refine β1 ?_ (key y2 y1 hy2.1 hy2.2.1 hy1.1 hy1.2.1 hy2.2.2 hy1.2.2 (by simpa using hb2))
      exact (List.Perm.swap y1 y2 []).append_left yc
  · exact key y1 y2 hy1.1 hy1.2.1 hy2.1 hy2.2.1 hy1.2.2 hy2.2.2 (by simpa using hb1)

theorem υ7 (p : ℕ) (sub : List ℕ → ℕ → ℕ → Bool) (ch : List ℕ) (U F : ℕ) :
    ν3 p sub ch U F = (bif Nat.beq U 0 then false else Nat.rec (motive := fun _ => Bool) false
      (fun m _ => (fun v => γ2 (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p v) F)
        (Nat.succ m)) (Nat.gcd U (2 ^ ν p))) := rfl

theorem δ0 {p k : ℕ} {sub : List ℕ → ℕ → ℕ → Bool} (hs : η5 p k sub) :
    η5 p (k + 1) (ν3 p sub) := by
  intro ch U F h yc yr hch hlen htot hyr hU hgood
  rw [υ7] at h
  obtain ⟨r, hr, hUr, h⟩ := η6
    (F := fun v => γ2 (fun x F => sub (x :: ch) (Nat.land U (R p x)) F) (cl p v) F) hU h
  by_cases hall : ∀ y ∈ yr, (R p (y % p)).testBit r = true
  · apply θ6 (r := r)
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hgood r hUr y hy
    · exact Γ (hall y hy)
  · obtain ⟨yb, hall⟩ := not_forall.mp hall
    obtain ⟨hyb, hbad⟩ := Classical.not_imp.mp hall
    have hbad' : (R p (yb % p)).testBit r = false := by simpa using hbad
    obtain ⟨x, F', ⟨y, hy, hyx⟩, hsub, hF'⟩ := η3 (P := fun x => ∃ y ∈ yr, y % p = x) _ F h
      ⟨yb % p, ρ8 hr (hyr yb hyb).1 (hyr yb hyb).2.1 hbad', yb, hyb, rfl⟩
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := hx; exact (hyr y hy).2.2)
    subst hyx
    have hG := hs (y % p :: ch) (U &&& R p (y % p)) F' hsub (y :: yc) (yr.erase y)
      (by simp [hch]) (by rw [List.length_erase_of_mem hy, hlen]; rfl)
      (by simp only [List.length_cons]; omega)
      (fun y' hy' => ⟨(hyr y' (List.mem_of_mem_erase hy')).1, (hyr y' (List.mem_of_mem_erase hy')).2.1,
        hF' _ ⟨y', List.mem_of_mem_erase hy', rfl⟩⟩)
      (lt_of_le_of_lt Nat.and_le_left hU)
      (fun r' hr' y' hy' => by
        rw [Nat.testBit_and, Bool.and_eq_true] at hr'
        rcases List.mem_cons.mp hy' with rfl | hy'
        · exact Γ hr'.2
        · exact hgood r' hr'.1 y' hy')
    exact β1 ((List.perm_middle (a := y) (l₁ := yc) (l₂ := yr.erase y)).symm.trans
      ((List.perm_cons_erase hy).symm.append_left yc)) hG


/- ## Soundness of the lift check -/

theorem ψ6 {p L o m : ℕ} : ν2 p L o m = true ↔
    L * p ≤ 8 * ((L * m + p * o) % (L * p)) ∧ 8 * ((L * m + p * o) % (L * p)) ≤ 7 * (L * p) := by
  show (Nat.ble (L * p) (8 * ((L * m + p * o) % (L * p))) &&
    Nat.ble (8 * ((L * m + p * o) % (L * p))) (7 * (L * p))) = true ↔ _
  simp [Nat.ble_eq]

/-- A good residue at level `L` (with `L K = 8`) gives the lonely time `K (L α + p β) / (8p)`. -/
theorem Ψ5 {p L K α β y : ℕ} (hL : 0 < L) (hLK : L * K = 8)
    (h : ν2 p L (β * (y % L) % L) (α * (y % p) % p) = true) :
    In p (K * (L * α + p * β)) y := by
  obtain ⟨h1, h2⟩ := ψ6.mp h
  obtain ⟨v, hv⟩ : ∃ v, v = (L * (α * (y % p) % p) + p * (β * (y % L) % L)) % (L * p) := ⟨_, rfl⟩
  rw [← hv] at h1 h2
  have e1 : L * α * y % (L * p) = L * (α * (y % p) % p) := by
    rw [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mod]
  have e2 : p * β * y % (L * p) = p * (β * (y % L) % L) := by
    rw [Nat.mul_comm L p, Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mod]
  have hres : (L * α + p * β) * y % (L * p) = v := by
    rw [hv, Nat.add_mul, Nat.add_mod (L * α * y), e1, e2]
  have hK8 : 8 * p = K * (L * p) := by rw [← Nat.mul_assoc, Nat.mul_comm K L, hLK]
  have hfin : K * (L * α + p * β) * y % (8 * p) = K * v := by
    rw [hK8, Nat.mul_assoc, Nat.mul_mod_mul_left, hres]
  unfold In
  rw [hfin]
  constructor
  · have h3 : L * p ≤ L * (K * v) := by rw [← Nat.mul_assoc, hLK]; exact h1
    exact Nat.le_of_mul_le_mul_left h3 hL
  · have h3 : L * (K * v) ≤ L * (7 * p) := by
      rw [← Nat.mul_assoc, hLK, show L * (7 * p) = 7 * (L * p) by ring]
      exact h2
    exact Nat.le_of_mul_le_mul_left h3 hL

theorem ξ2 (p g L o t : ℕ) : δ5 p g L o t =
    (bif Nat.beq (g ^ dl p g t % p) t then (υ2 p g L o >>> dl p g t) % 2 ^ (p - 1) else 0) := rfl

theorem υ9 (p g L o : ℕ) :
    υ2 p g L o = α3 (fun k => ν2 p L o (g ^ k % p)) (2 * (p - 1)) := rfl

theorem ψ7 (p g L o t : ℕ) : δ5 p g L o t < 2 ^ (p - 1) := by
  rw [ξ2]
  cases Nat.beq (g ^ dl p g t % p) t
  · exact Nat.two_pow_pos _
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem κ3 {p g L o t i : ℕ} (h : (δ5 p g L o t).testBit i = true) :
    ν2 p L o ((g ^ i % p) * t % p) = true := by
  rw [ξ2] at h
  cases hb : Nat.beq (g ^ dl p g t % p) t with
  | false => rw [hb] at h; simp at h
  | true =>
    rw [hb, cond_true, Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_shiftRight, υ9,
      δ1, Bool.and_eq_true] at h
    have ht : g ^ dl p g t % p = t := Nat.eq_of_beq_eq_true hb
    have e : g ^ (dl p g t + i) % p = (g ^ i % p) * t % p := by
      rw [Nat.pow_add, Nat.mul_comm, Nat.mul_mod, ht]
    rw [← e]
    exact h.2.2

theorem ψ8 (p c b i : ℕ) :
    κ1 p c b i = κ p (fun q => bif Nat.beq ((q >>> i) % 2) b then c else 0) 128 := rfl

theorem γ3 {p c b i q a : ℕ} (hc : c < 2 ^ p) (hq : q < 128) (ha : a < p) :
    (κ1 p c b i).testBit (p * q + a) = (Nat.beq ((q >>> i) % 2) b && c.testBit a) := by
  have hbd : ∀ q' < 128, (fun q => bif Nat.beq ((q >>> i) % 2) b then c else 0) q' < 2 ^ p := by
    intro q' _
    show (bif Nat.beq ((q' >>> i) % 2) b then c else 0) < 2 ^ p
    cases Nat.beq ((q' >>> i) % 2) b
    · exact Nat.two_pow_pos p
    · exact hc
  rw [ψ8, υ hbd q a hq ha]
  cases Nat.beq ((q >>> i) % 2) b <;> simp

theorem α10 (p g L o0 o1 t i : ℕ) : V p g L o0 o1 t i =
    ((δ5 p g L o0 t * γ8 p) &&& κ1 p (2 ^ (p - 1) - 1) 0 i) |||
      ((δ5 p g L o1 t * γ8 p) &&& κ1 p (2 ^ (p - 1) - 1) 1 i) := rfl

theorem α0 (p : ℕ) : γ8 p = α8 p 128 := rfl
theorem δ6 (p : ℕ) : γ9 p = γ8 p * (2 ^ (p - 1) - 1) := rfl
theorem η7 (p : ℕ) : α5 p = γ8 p * 2 ^ (p - 1) := rfl

theorem ε0 (p : ℕ) : 2 ^ (p - 1) - 1 < 2 ^ p :=
  lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))

theorem Ψ6 {p g L o0 o1 t i q a : ℕ} (hp : 1 ≤ p) (hq : q < 128) (ha : a < p)
    (h : (V p g L o0 o1 t i).testBit (p * q + a) = true) :
    ν2 p L (if (q >>> i) % 2 = 1 then o1 else o0) ((g ^ a % p) * t % p) = true := by
  have hrl : ∀ o, δ5 p g L o t < 2 ^ p := fun o =>
    lt_of_lt_of_le (ψ7 p g L o t) (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  rw [α10, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.testBit_and, Bool.and_eq_true, α0, ξ (by omega) (hrl o0) q a hq ha,
      γ3 (ε0 p) hq ha, Bool.and_eq_true] at h
    have h0 : (q >>> i) % 2 = 0 := Nat.eq_of_beq_eq_true h.2.1
    rw [if_neg (by omega)]
    exact κ3 h.1
  · rw [Nat.testBit_and, Bool.and_eq_true, α0, ξ (by omega) (hrl o1) q a hq ha,
      γ3 (ε0 p) hq ha, Bool.and_eq_true] at h
    have h1 : (q >>> i) % 2 = 1 := Nat.eq_of_beq_eq_true h.2.1
    rw [if_pos h1]
    exact κ3 h.1

theorem δ7 (p g L β t : ℕ) (ts : List ℕ) (d : ℕ) (ds : List ℕ) (i : ℕ) :
    Ω p g L β (t :: ts) (d :: ds) i =
      V p g L (β * d % L) (β * (d + L / 2) % L) t i &&& Ω p g L β ts ds (i + 1) := rfl

theorem ξ3 {p : ℕ} (hp : 1 ≤ p) : γ9 p < 2 ^ (p * 128) := by
  rw [δ6, α0, Nat.mul_comm]
  exact β3 (by omega) (ε0 p)

theorem ε6 {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (γ9 p).testBit (p * q + (p - 1)) = false := by
  rw [δ6, α0, Nat.mul_comm, ξ (by omega) (ε0 p) q (p - 1) hq (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)

theorem ε1 {p g L β : ℕ} (hp : 1 ≤ p) : ∀ (ts ds : List ℕ) (i : ℕ),
    Ω p g L β ts ds i < 2 ^ (p * 128) := by
  intro ts
  induction ts with
  | nil => intro ds i; exact ξ3 hp
  | cons t ts ih =>
    intro ds i
    cases ds with
    | nil => exact ξ3 hp
    | cons d ds => rw [δ7]; exact lt_of_le_of_lt Nat.and_le_right (ih ds (i + 1))

theorem β4 {p g L β q : ℕ} (hp : 1 ≤ p) (hq : q < 128) : ∀ (ts ds : List ℕ) (i : ℕ),
    (Ω p g L β ts ds i).testBit (p * q + (p - 1)) = false := by
  intro ts
  induction ts with
  | nil => intro ds i; exact ε6 hp hq
  | cons t ts ih =>
    intro ds i
    cases ds with
    | nil => exact ε6 hp hq
    | cons d ds => rw [δ7, Nat.testBit_and, ih ds (i + 1), Bool.and_false]

theorem τ4 {p g L β q a : ℕ} (hp : 1 ≤ p) (hq : q < 128) (ha : a < p) :
    ∀ (ts ds : List ℕ) (i : ℕ), (Ω p g L β ts ds i).testBit (p * q + a) = true →
      ts.length ≤ ds.length → ∀ j < ts.length,
      ν2 p L (β * (ds.getD j 0 + L / 2 * ((q >>> (i + j)) % 2)) % L)
        ((g ^ a % p) * ts.getD j 0 % p) = true := by
  intro ts
  induction ts with
  | nil => intro ds i _ _ j hj; simp at hj
  | cons t ts ih =>
    intro ds i h hlen j hj
    cases ds with
    | nil => simp at hlen
    | cons d ds =>
      rw [δ7, Nat.testBit_and, Bool.and_eq_true] at h
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        have hv := Ψ6 hp hq ha h.1
        simp only [List.getD_cons_zero, Nat.add_zero]
        rcases Nat.mod_two_eq_zero_or_one (q >>> i) with hb | hb
        · rw [hb] at hv ⊢
          simpa using hv
        · rw [hb] at hv ⊢
          simpa using hv
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have h1 := ih ds (i + 1) h.2 (by simpa using hlen) j' (by simpa using hj)
        simp only [List.getD_cons_succ]
        rw [show i + (j' + 1) = i + 1 + j' by omega]
        exact h1

theorem Ψ7 (p X : ℕ) : NZ p X = (X + γ9 p) &&& α5 p := rfl

theorem η8 {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (α5 p).testBit (p * q + (p - 1)) = true := by
  have h1 := β2 (D := p - 1) (n := 128) hq
  rw [show p - 1 + 1 = p by omega] at h1
  rw [η7, α0]
  exact h1

theorem κ4 {p : ℕ} (hp : 1 ≤ p) : α5 p < 2 ^ (p * 128) := by
  rw [η7, α0, Nat.mul_comm]
  exact β3 (by omega) (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem ε2 {p X q : ℕ} (hp : 1 ≤ p) (hq : q < 128) (hX : X < 2 ^ (p * 128))
    (hg : ∀ q' < 128, X.testBit (p * q' + (p - 1)) = false)
    (h : (NZ p X).testBit (p * q + (p - 1)) = true) : ∃ a < p - 1, X.testBit (p * q + a) = true := by
  rw [Ψ7, Nat.testBit_and, Bool.and_eq_true] at h
  have h1 := h.1
  rw [δ6, α0] at h1
  have e : p - 1 + 1 = p := by omega
  have h2 := ν5 (D := p - 1) (n := 128) (X := X) (by rw [e]; exact hX)
    (by intro b hb; rw [e]; exact hg b hb) hq (by rw [e]; exact h1)
  rw [e] at h2
  exact h2

theorem α7 (q i : ℕ) : γ q i = (q >>> i) % 2 := rfl

/-- The number with the binary digits `f 0, …, f 6`. -/
def ρ (f : ℕ → ℕ) : ℕ := f 0 + 2 * f 1 + 4 * f 2 + 8 * f 3 + 16 * f 4 + 32 * f 5 + 64 * f 6

theorem ξ4 {f : ℕ → ℕ} (hf : ∀ j < 7, f j < 2) : ρ f < 128 := by
  have h0 := hf 0 (by norm_num); have h1 := hf 1 (by norm_num); have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num); have h4 := hf 4 (by norm_num); have h5 := hf 5 (by norm_num)
  have h6 := hf 6 (by norm_num)
  unfold ρ
  omega

theorem θ8 {f : ℕ → ℕ} (hf : ∀ j < 7, f j < 2) (j : ℕ) (hj : j < 7) : γ (ρ f) j = f j := by
  have h0 := hf 0 (by norm_num); have h1 := hf 1 (by norm_num); have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num); have h4 := hf 4 (by norm_num); have h5 := hf 5 (by norm_num)
  have h6 := hf 6 (by norm_num)
  rw [α7, Nat.shiftRight_eq_div_pow]
  unfold ρ
  interval_cases j <;> norm_num <;> omega

theorem κ5 {q i : ℕ} (hq : q < 128) (hi : i < 7) : γ (127 - q) i = 1 - γ q i := by
  rw [α7, α7, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  interval_cases i <;> norm_num <;> omega

theorem η9 (x i : ℕ) : γ x i = 0 ↔ x.testBit i = false := by
  rw [α7, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (x / 2 ^ i)
  constructor
  · intro h; simp [h]
  · intro h
    have h1 : ¬ (x / 2 ^ i % 2 = 1) := by simpa using h
    omega

theorem ο0 {q b i : ℕ} (h1 : γ q i = 0) (h2 : γ b i = 0) : γ (q ||| b) i = 0 := by
  rw [η9] at h1 h2 ⊢
  rw [Nat.testBit_or, h1, h2]
  rfl

theorem θ0 (p : ℕ) : β6 p = κ p (fun q =>
    bif (Nat.ble 2 (γ q 0 + γ q 1 + γ q 2 + γ q 3 + γ q 4 + γ q 5 + γ q 6) &&
      Nat.ble (γ q 0 + γ q 1 + γ q 2 + γ q 3 + γ q 4 + γ q 5 + γ q 6) 6)
    then 2 ^ (p - 1) else 0) 128 := rfl

theorem κ6 (p : ℕ) (hp : 1 ≤ p) : ∀ q' < 128, (fun q =>
    bif (Nat.ble 2 (γ q 0 + γ q 1 + γ q 2 + γ q 3 + γ q 4 + γ q 5 + γ q 6) &&
      Nat.ble (γ q 0 + γ q 1 + γ q 2 + γ q 3 + γ q 4 + γ q 5 + γ q 6) 6)
    then 2 ^ (p - 1) else 0) q' < 2 ^ p := by
  intro q' _
  show (bif (Nat.ble 2 (γ q' 0 + γ q' 1 + γ q' 2 + γ q' 3 + γ q' 4 + γ q' 5 + γ q' 6) &&
      Nat.ble (γ q' 0 + γ q' 1 + γ q' 2 + γ q' 3 + γ q' 4 + γ q' 5 + γ q' 6) 6)
    then 2 ^ (p - 1) else 0) < 2 ^ p
  cases (Nat.ble 2 (γ q' 0 + γ q' 1 + γ q' 2 + γ q' 3 + γ q' 4 + γ q' 5 + γ q' 6) &&
      Nat.ble (γ q' 0 + γ q' 1 + γ q' 2 + γ q' 3 + γ q' 4 + γ q' 5 + γ q' 6) 6)
  · exact Nat.two_pow_pos p
  · exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem τ5 {p : ℕ} (hp : 1 ≤ p) : β6 p < 2 ^ (p * 128) := by
  rw [θ0]
  exact β0 (κ6 p hp)

theorem ο1 {p q : ℕ} (hp : 1 ≤ p) (hq : q < 128)
    (h2 : 2 ≤ γ q 0 + γ q 1 + γ q 2 + γ q 3 + γ q 4 + γ q 5 + γ q 6)
    (h6 : γ q 0 + γ q 1 + γ q 2 + γ q 3 + γ q 4 + γ q 5 + γ q 6 ≤ 6) :
    (β6 p).testBit (p * q + (p - 1)) = true := by
  rw [θ0, υ (κ6 p hp) q (p - 1) hq (by omega)]
  have h : (Nat.ble 2 (γ q 0 + γ q 1 + γ q 2 + γ q 3 + γ q 4 + γ q 5 + γ q 6) &&
      Nat.ble (γ q 0 + γ q 1 + γ q 2 + γ q 3 + γ q 4 + γ q 5 + γ q 6) 6) = true := by
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h2, Nat.ble_eq.mpr h6⟩
  rw [h, cond_true, Nat.testBit_two_pow_self]

theorem ο3 (p z i acc : ℕ) : α9 p z i acc =
    (bif Nat.beq (γ z i) 1 then acc &&& κ1 p (2 ^ (p - 1)) 1 i else acc) := rfl

theorem γ1 (p z i acc : ℕ) : α9 p z i acc ≤ acc := by
  rw [ο3]
  cases Nat.beq (γ z i) 1
  · exact le_rfl
  · exact Nat.and_le_left

theorem ψ9 {p z i acc q : ℕ} (hp : 1 ≤ p) (hq : q < 128) :
    (α9 p z i acc).testBit (p * q + (p - 1)) =
      (acc.testBit (p * q + (p - 1)) && (!(Nat.beq (γ z i) 1) || Nat.beq (γ q i) 1)) := by
  rw [ο3]
  cases hz : Nat.beq (γ z i) 1
  · simp
  · rw [cond_true, Nat.testBit_and, γ3 (Nat.pow_lt_pow_right (by norm_num) (by omega)) hq
      (by omega), Nat.testBit_two_pow_self, ← α7]
    simp

theorem τ6 (p z : ℕ) : VZ p z = α5 p ^^^ α9 p z 6 (α9 p z 5 (α9 p z 4 (α9 p z 3
    (α9 p z 2 (α9 p z 1 (α9 p z 0 (α5 p))))))) := rfl

theorem α11 {p : ℕ} (hp : 1 ≤ p) (z : ℕ) : VZ p z < 2 ^ (p * 128) := by
  rw [τ6]
  refine Nat.xor_lt_two_pow (κ4 hp) (lt_of_le_of_lt ?_ (κ4 hp))
  exact (γ1 _ _ _ _).trans ((γ1 _ _ _ _).trans ((γ1 _ _ _ _).trans ((γ1 _ _ _ _).trans
    ((γ1 _ _ _ _).trans ((γ1 _ _ _ _).trans (γ1 _ _ _ _))))))

theorem ο4 {p z q : ℕ} (hp : 1 ≤ p) (hq : q < 128) (h : ∃ i < 7, γ z i = 1 ∧ γ q i = 0) :
    (VZ p z).testBit (p * q + (p - 1)) = true := by
  obtain ⟨i, hi, hz, hqi⟩ := h
  have hz' : Nat.beq (γ z i) 1 = true := by rw [hz]; rfl
  have hq' : Nat.beq (γ q i) 1 = false := by rw [hqi]; rfl
  rw [τ6, Nat.testBit_xor, η8 hp hq]
  simp only [ψ9 hp hq, η8 hp hq]
  interval_cases i <;> simp [hz', hq']

theorem α12 (q b i : ℕ) (acc : List ℕ) : dg q b i acc = (γ q i + 2 * γ b i) :: acc := by
  show Nat.rec (motive := fun _ => List ℕ) (0 :: acc) (fun m _ => Nat.succ m :: acc)
    (γ q i + 2 * γ b i) = _
  cases (γ q i + 2 * γ b i) <;> rfl

theorem ο5 (q b : ℕ) : β7 q b = [γ q 0 + 2 * γ b 0, γ q 1 + 2 * γ b 1,
    γ q 2 + 2 * γ b 2, γ q 3 + 2 * γ b 3, γ q 4 + 2 * γ b 4, γ q 5 + 2 * γ b 5,
    γ q 6 + 2 * γ b 6] := by
  show dg q b 0 (dg q b 1 (dg q b 2 (dg q b 3 (dg q b 4 (dg q b 5 (dg q b 6 [])))))) = _
  simp only [α12]

theorem κ7 (q b j : ℕ) (hj : j < 7) : (β7 q b).getD j 0 = γ q j + 2 * γ b j := by
  rw [ο5]
  interval_cases j <;> rfl

theorem γ4 (q b : ℕ) : (β7 q b).length = 7 := by rw [ο5]; rfl

theorem τ7 (p g : ℕ) (ts : List ℕ) (q b : ℕ) : η0 p g ts q b =
    Nat.beq (VZ p (127 - (q ||| b)) &&& (NZ p (Ω p g 8 1 ts (β7 q b) 0) |||
      NZ p (Ω p g 8 3 ts (β7 q b) 0))) (VZ p (127 - (q ||| b))) := rfl

theorem τ8 (p g : ℕ) (ts : List ℕ) (q : ℕ) : η1 p g ts q =
    Θ (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (η0 p g ts q 0)
      (fun m _ => η0 p g ts q (Nat.succ m)) (κ0 p (vz / 2 ^ (p - 1)))) 129
      (VZ p (127 - q) ^^^ (VZ p (127 - q) &&& NZ p (Ω p g 4 1 ts (β7 q 0) 0))) := rfl

theorem ν1 (p g : ℕ) (ts : List ℕ) : α1 p g ts =
    Θ (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (η1 p g ts 0)
      (fun m _ => η1 p g ts (Nat.succ m)) (κ0 p (vz / 2 ^ (p - 1)))) 129
      (β6 p ^^^ (β6 p &&& NZ p (Ω p g 2 1 ts [0, 0, 0, 0, 0, 0, 0] 0))) := rfl

theorem ψ0 (f : ℕ → Bool) (x : ℕ) :
    Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) x = f x := by
  cases x <;> rfl

/-- A valid pattern that the level does not settle is passed on to the next level. -/
theorem ψ3 {p : ℕ} (hp : 8 ≤ p) {VAL N : ℕ} {f : ℕ → Bool} {q : ℕ} (hq : q < 128)
    (hVlt : VAL < 2 ^ (p * 128)) (hV : VAL.testBit (p * q + (p - 1)) = true)
    (hN : N.testBit (p * q + (p - 1)) = false)
    (h : Θ (2 ^ (p * 128)) (fun vz => Nat.rec (motive := fun _ => Bool) (f 0)
      (fun m _ => f (Nat.succ m)) (κ0 p (vz / 2 ^ (p - 1)))) 129 (VAL ^^^ (VAL &&& N)) = true) :
    f q = true := by
  have hlt : VAL ^^^ (VAL &&& N) < 2 ^ (p * 128) :=
    Nat.xor_lt_two_pow hVlt (lt_of_le_of_lt Nat.and_le_left hVlt)
  have hbit : (VAL ^^^ (VAL &&& N)).testBit (p * q + (p - 1)) = true := by
    rw [Nat.testBit_xor, Nat.testBit_and, hV, hN]
    rfl
  have h1 := ε5 _ _ h hlt _ hbit
  have e1 : 2 ^ (p * q + (p - 1)) / 2 ^ (p - 1) = (2 ^ p) ^ q := by
    rw [Nat.pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.pow_mul]
  have hq2 : q + 1 < 2 ^ p := by
    have : 2 ^ 8 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  simp only [e1, ο2 p q (by omega) hq2, ψ0] at h1
  exact h1

theorem α13 {l : List ℕ} (h : l.length = 7) : ∃ a b c d e f g, l = [a, b, c, d, e, f, g] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨x, l⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact ⟨_, _, _, _, _, _, _, rfl⟩
    | (simp at h)

theorem δ {p g : ℕ} (hp : 8 ≤ p) : ξ1 p g := by
  intro ts hl ys hmap hlen hcond
  have hp1 : 1 ≤ p := by omega
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, rfl⟩ := α13 hlen
  subst hmap
  obtain ⟨c2, hc2d⟩ : ∃ c2 : ℕ → ℕ, c2 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 2 := ⟨_, rfl⟩
  obtain ⟨c4, hc4d⟩ : ∃ c4 : ℕ → ℕ, c4 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 4 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨c8, hc8d⟩ : ∃ c8 : ℕ → ℕ, c8 = fun j => [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8 / 4 :=
    ⟨_, rfl⟩
  have hc2 : ∀ j < 7, c2 j < 2 := fun j _ => by rw [hc2d]; exact Nat.mod_lt _ (by norm_num)
  have hc4 : ∀ j < 7, c4 j < 2 := fun j _ => by rw [hc4d]; show _ % 4 / 2 < 2; omega
  have hc8 : ∀ j < 7, c8 j < 2 := fun j _ => by rw [hc8d]; show _ % 8 / 4 < 2; omega
  have hq := ξ4 hc2
  have hb := ξ4 hc4
  have hd := ξ4 hc8
  have hbq := θ8 hc2
  have hbb := θ8 hc4
  have hbd := θ8 hc8
  have hts : ∀ j < 7, (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6]).getD j 0 =
      [y0, y1, y2, y3, y4, y5, y6].getD j 0 % p := by
    intro j hj
    interval_cases j <;> rfl
  -- a set bit of the AND at some level gives a lonely time
  have fin : ∀ (L K β a : ℕ) (ds : List ℕ) (pt : ℕ), 0 < L → L * K = 8 → pt < 128 → a < p →
      ds.length = 7 →
      (∀ j < 7, β * (ds.getD j 0 + L / 2 * γ pt j) % L =
        β * ([y0, y1, y2, y3, y4, y5, y6].getD j 0 % L) % L) →
      (Ω p g L β (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6]) ds 0).testBit
        (p * pt + a) = true → ∃ s, ∀ y ∈ [y0, y1, y2, y3, y4, y5, y6], In p s y := by
    intro L K β a ds pt hL hLK hpt ha hdl hcls hbit
    refine ⟨K * (L * (g ^ a % p) + p * β), fun y hy => ?_⟩
    obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hy
    have hj7 : j < 7 := by simpa using hj
    have h1 := τ4 hp1 hpt ha _ ds 0 hbit (by simp [hdl]) j (by simpa using hj7)
    rw [Nat.zero_add, ← α7, hcls j hj7, hts j hj7, List.getD_eq_getElem _ _ hj, hjy] at h1
    exact Ψ5 hL hLK h1
  obtain ⟨hsum, y8, hy8, h8⟩ := hcond
  obtain ⟨i8, hi8, hi8y⟩ := List.getElem_of_mem hy8
  have hi7 : i8 < 7 := by simpa using hi8
  have hy8' : [y0, y1, y2, y3, y4, y5, y6].getD i8 0 % 8 = 0 := by
    rw [List.getD_eq_getElem _ _ hi8, hi8y]; exact h8
  have hz2 : c2 i8 = 0 := by rw [hc2d]; show _ % 2 = 0; omega
  have hz4 : c4 i8 = 0 := by rw [hc4d]; show _ % 4 / 2 = 0; omega
  have hz8 : c8 i8 = 0 := by rw [hc8d]; show _ % 8 / 4 = 0; omega
  have hsum2 : 2 ≤ γ (ρ c2) 0 + γ (ρ c2) 1 + γ (ρ c2) 2 + γ (ρ c2) 3 +
      γ (ρ c2) 4 + γ (ρ c2) 5 + γ (ρ c2) 6 := by
    rw [hbq 0 (by norm_num), hbq 1 (by norm_num), hbq 2 (by norm_num), hbq 3 (by norm_num),
      hbq 4 (by norm_num), hbq 5 (by norm_num), hbq 6 (by norm_num), hc2d]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hsum
    show 2 ≤ y0 % 2 + y1 % 2 + y2 % 2 + y3 % 2 + y4 % 2 + y5 % 2 + y6 % 2
    omega
  have hsum6 : γ (ρ c2) 0 + γ (ρ c2) 1 + γ (ρ c2) 2 + γ (ρ c2) 3 +
      γ (ρ c2) 4 + γ (ρ c2) 5 + γ (ρ c2) 6 ≤ 6 := by
    rw [hbq 0 (by norm_num), hbq 1 (by norm_num), hbq 2 (by norm_num), hbq 3 (by norm_num),
      hbq 4 (by norm_num), hbq 5 (by norm_num), hbq 6 (by norm_num)]
    have e0 := hc2 0 (by norm_num); have e1 := hc2 1 (by norm_num); have e2 := hc2 2 (by norm_num)
    have e3 := hc2 3 (by norm_num); have e4 := hc2 4 (by norm_num); have e5 := hc2 5 (by norm_num)
    have e6 := hc2 6 (by norm_num)
    interval_cases i8 <;> omega
  -- the residue classes mod 2, 4, 8 from the patterns
  have hcl2 : ∀ j < 7, c2 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 2 := fun j _ => by rw [hc2d]
  have hcl4 : ∀ j < 7, c2 j + 2 * c4 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 4 := fun j _ => by
    rw [hc2d, hc4d]; show _ % 2 + 2 * (_ % 4 / 2) = _ % 4; omega
  have hcl8 : ∀ j < 7, c2 j + 2 * c4 j + 4 * c8 j = [y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8 :=
    fun j _ => by
      rw [hc2d, hc4d, hc8d]; show _ % 2 + 2 * (_ % 4 / 2) + 4 * (_ % 8 / 4) = _ % 8; omega
  have hbit0 : ∀ j, γ 0 j = 0 := fun j => by rw [α7]; simp
  rw [ν1] at hl
  by_cases hN2 : (NZ p (Ω p g 2 1 (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6])
      [0, 0, 0, 0, 0, 0, 0] 0)).testBit (p * ρ c2 + (p - 1)) = true
  · obtain ⟨a, ha, hbit⟩ := ε2 hp1 hq (ε1 hp1 _ _ _) (fun q' hq' => β4 hp1 hq' _ _ _) hN2
    refine fin 2 4 1 a _ (ρ c2) (by norm_num) (by norm_num) hq (by omega) rfl (fun j hj => ?_) hbit
    have e : [0, 0, 0, 0, 0, 0, 0].getD j 0 = 0 := by interval_cases j <;> rfl
    rw [e, hbq j hj, hcl2 j hj]
    norm_num
  have h4 := ψ3 hp hq (τ5 hp1) (ο1 hp1 hq hsum2 hsum6) (by simpa using hN2) hl
  rw [τ8] at h4
  have hzq : γ (ρ c2) i8 = 0 := by rw [hbq i8 hi7]; exact hz2
  have hzb : γ (ρ c4) i8 = 0 := by rw [hbb i8 hi7]; exact hz4
  have hzd : γ (ρ c8) i8 = 0 := by rw [hbd i8 hi7]; exact hz8
  by_cases hN4 : (NZ p (Ω p g 4 1 (List.map (fun x => x % p) [y0, y1, y2, y3, y4, y5, y6])
      (β7 (ρ c2) 0) 0)).testBit (p * ρ c4 + (p - 1)) = true
  · obtain ⟨a, ha, hbit⟩ := ε2 hp1 hb (ε1 hp1 _ _ _) (fun q' hq' => β4 hp1 hq' _ _ _) hN4
    refine fin 4 2 1 a _ (ρ c4) (by norm_num) (by norm_num) hb (by omega) (γ4 _ _)
      (fun j hj => ?_) hbit
    rw [κ7 _ _ j hj, hbit0, hbq j hj, hbb j hj, ← hcl4 j hj]
    norm_num
  have h8 := ψ3 hp hb (α11 hp1 _)
    (ο4 hp1 hb ⟨i8, hi7, by rw [κ5 hq hi7, hzq], hzb⟩) (by simpa using hN4) h4
  rw [τ7] at h8
  have heq := Nat.eq_of_beq_eq_true h8
  have hqb : ρ c2 ||| ρ c4 < 128 := Nat.or_lt_two_pow (n := 7) hq hb
  have hVd : (VZ p (127 - (ρ c2 ||| ρ c4))).testBit (p * ρ c8 + (p - 1)) = true :=
    ο4 hp1 hd ⟨i8, hi7, by rw [κ5 hqb hi7, ο0 hzq hzb], hzd⟩
  have hor := congrArg (fun z => z.testBit (p * ρ c8 + (p - 1))) heq
  simp only [Nat.testBit_and, hVd, Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at hor
  have cls8 : ∀ β j, j < 7 → β * ((β7 (ρ c2) (ρ c4)).getD j 0 + 8 / 2 * γ (ρ c8) j) % 8 =
      β * ([y0, y1, y2, y3, y4, y5, y6].getD j 0 % 8) % 8 := by
    intro β j hj
    rw [κ7 _ _ j hj, hbq j hj, hbb j hj, hbd j hj, ← hcl8 j hj]
  rcases hor with hN | hN
  · obtain ⟨a, ha, hbit⟩ := ε2 hp1 hd (ε1 hp1 _ _ _) (fun q' hq' => β4 hp1 hq' _ _ _) hN
    exact fin 8 1 1 a _ (ρ c8) (by norm_num) (by norm_num) hd (by omega) (γ4 _ _)
      (cls8 1) hbit
  · obtain ⟨a, ha, hbit⟩ := ε2 hp1 hd (ε1 hp1 _ _ _) (fun q' hq' => β4 hp1 hq' _ _ _) hN
    exact fin 8 1 3 a _ (ρ c8) (by norm_num) (by norm_num) hd (by omega) (γ4 _ _)
      (cls8 3) hbit


def θ (p : ℕ) : Prop :=
  ∀ (y0 : ℕ) (ys : List ℕ), y0 % p = 1 → ys.length = 6 →
    (∀ y ∈ ys, 1 ≤ y % p ∧ y % p ≤ p / 2) → β8 p (y0 :: ys)

theorem ε {p g : ℕ} (hp : 8 ≤ p) (h : ν3 p (δ9 p g) [1] (R p 1) 0 = true) : θ p := by
  intro y0 ys hy0 hlen hys
  exact δ0 (δ0 (δ0 (δ0 (ξ9 hp (δ hp))))) [1] (R p 1) 0 h [y0] ys (by simp [hy0]) hlen rfl
    (fun y hy => ⟨(hys y hy).1, (hys y hy).2, Nat.zero_testBit _⟩) (Ψ2 p 1)
    (fun r hr y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy; rw [hy0]; exact Γ hr)

def NC (p : ℕ) : Prop :=
  ∀ z : Fin 7 → ℕ,
    (∀ i, z i < 8 * p ∧ 1 ≤ z i % p ∧ z i % p ≤ p / 2) →
    (Finset.univ.filter fun i => 2 ∣ z i).card ≤ 5 →
    (∃ i, 8 ∣ z i ∧ z i % p = 1) →
    (∃ j, z j % 8 = 1) →
    ∃ t, ∀ i, p ≤ t * z i % (8 * p) ∧ t * z i % (8 * p) ≤ 7 * p

theorem Ψ {p : ℕ} (hS : θ p) : NC p := by
  intro z hz he ⟨i0, hi8, hip⟩ _
  let σ := Equiv.swap (0 : Fin 7) i0
  let w : Fin 7 → ℕ := fun k => z (σ k)
  have hw0 : w 0 % p = 1 := by simp [w, σ, hip]
  have hG := hS (w 0) (List.ofFn (fun i : Fin 6 => w i.succ)) hw0 (by simp) (fun y hy => by
    have hy' : ∃ i : Fin 6, w i.succ = y := by
      rw [List.mem_ofFn] at hy
      exact hy
    obtain ⟨i, rfl⟩ := hy'
    exact (hz (σ i.succ)).2)
  have hlist : w 0 :: List.ofFn (fun i : Fin 6 => w i.succ) = List.ofFn w :=
    (List.ofFn_succ (f := w)).symm
  rw [hlist] at hG
  have hmem : ∀ k, w k ∈ List.ofFn w := fun k => by
    rw [List.mem_ofFn]
    exact ⟨k, rfl⟩
  have h2 : 2 ≤ ∑ i : Fin 7, z i % 2 := by
    have hcard : (Finset.univ.filter fun i : Fin 7 => 2 ∣ z i).card =
        ∑ i : Fin 7, if 2 ∣ z i then 1 else 0 := by
      rw [Finset.card_filter]
    have hsum : ∑ i : Fin 7, ((if 2 ∣ z i then 1 else 0) + z i % 2) = 7 := by
      have h1 : ∀ i : Fin 7, (if 2 ∣ z i then 1 else 0) + z i % 2 = 1 := by
        intro i
        by_cases hd : 2 ∣ z i
        · simp [hd, Nat.mod_eq_zero_of_dvd hd]
        · have hodd : z i % 2 = 1 := by rw [Nat.dvd_iff_mod_eq_zero] at hd; omega
          simp [hd, hodd]
      simp [h1]
    rw [Finset.sum_add_distrib, ← hcard] at hsum
    omega
  have hcond : υ5 (List.ofFn w) := by
    refine ⟨?_, w 0, hmem 0, by simp [w, σ, Nat.mod_eq_zero_of_dvd hi8]⟩
    have e1 : ((List.ofFn w).map (· % 2)).sum = ∑ k : Fin 7, w k % 2 := by
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    have e2 : ∑ k : Fin 7, w k % 2 = ∑ k : Fin 7, z k % 2 :=
      Equiv.sum_comp σ (fun k => z k % 2)
    omega
  obtain ⟨t, ht⟩ := hG hcond
  refine ⟨t, fun i => ?_⟩
  have hwi : w (σ i) = z i := by simp [w, σ]
  rw [← hwi]
  exact ht (w (σ i)) (hmem (σ i))

def α15 : PLift (ν3 31 (δ9 31 3) [1] (R 31 1) 0 = true) := ⟨by decide +kernel⟩
def α16 : PLift (ν3 37 (δ9 37 2) [1] (R 37 1) 0 = true) := ⟨by decide +kernel⟩
def α17 : PLift (ν3 43 (δ9 43 3) [1] (R 43 1) 0 = true) := ⟨by decide +kernel⟩

end LR8

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 :=
  ⟨LR8.Ψ (LR8.ε (by norm_num) LR8.α15.down),
   LR8.Ψ (LR8.ε (by norm_num) LR8.α16.down),
   LR8.Ψ (LR8.ε (by norm_num) LR8.α17.down)⟩
