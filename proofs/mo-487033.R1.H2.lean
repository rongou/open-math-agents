import OMAReductions.R_mo_487033_R1
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-487033.lean (author @muhuuh)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_mo_487033), followed by this step's proof.


/-! wCU (mo-487033, plan step S2): a multivariate Kronecker identity checker.
Polynomial expressions `PE` in five variables. To prove `e.ev v = 0` for all `v` in every commutative ring,
the kernel evaluates `e` at the Kronecker point `x_i = 2^(B*s_i)` with GMP integers and checks structural degree
bounds and a majorant coefficient bound; no polynomial is ever expanded. Soundness goes through
`MvPolynomial (Fin 5) ℤ`. Credit: Kronecker packing idea from our h10 kit (.oma/scratch/wCP/h10/b/kB.lean) and
h12's DP kit (.oma/scratch/wCP/h12/kk.lean); this file is new code (wCU, 6 Dec). -/

namespace WCU487

open MvPolynomial

/-- polynomial expressions in five variables with integer constants -/
inductive PE : Type
  | c : ℤ → PE
  | x : Fin 5 → PE
  | add : PE → PE → PE
  | sub : PE → PE → PE
  | mul : PE → PE → PE
  | pow : PE → ℕ → PE

namespace PE

instance : Add PE := ⟨PE.add⟩
instance : Sub PE := ⟨PE.sub⟩
instance : Mul PE := ⟨PE.mul⟩
instance : Pow PE ℕ := ⟨PE.pow⟩
instance (n : ℕ) : OfNat PE n := ⟨PE.c n⟩

/-- value in a commutative ring -/
def ev {R : Type*} [CommRing R] (v : Fin 5 → R) : PE → R
  | c z => (z : R)
  | x i => v i
  | add a b => ev v a + ev v b
  | sub a b => ev v a - ev v b
  | mul a b => ev v a * ev v b
  | pow a n => ev v a ^ n

/-- the same value in `ℤ`, written with the core integer operations (what the kernel runs) -/
def evZ (v : Fin 5 → ℤ) : PE → ℤ
  | c z => z
  | x i => v i
  | add a b => Int.add (evZ v a) (evZ v b)
  | sub a b => Int.sub (evZ v a) (evZ v b)
  | mul a b => Int.mul (evZ v a) (evZ v b)
  | pow a n => Int.pow (evZ v a) n

/-- structural degree bound in variable `i` -/
def dg (i : Fin 5) : PE → ℕ
  | c _ => 0
  | x j => if i = j then 1 else 0
  | add a b => max (dg i a) (dg i b)
  | sub a b => max (dg i a) (dg i b)
  | mul a b => dg i a + dg i b
  | pow a n => n * dg i a

/-- structural bound for the sum of absolute values of the coefficients -/
def nb : PE → ℕ
  | c z => z.natAbs
  | x _ => 1
  | add a b => nb a + nb b
  | sub a b => nb a + nb b
  | mul a b => nb a * nb b
  | pow a n => nb a ^ n

/-- the majorant expression (absolute values of constants, `-` replaced by `+`) -/
def ab : PE → PE
  | c z => c (z.natAbs : ℤ)
  | x i => x i
  | add a b => add (ab a) (ab b)
  | sub a b => add (ab a) (ab b)
  | mul a b => mul (ab a) (ab b)
  | pow a n => pow (ab a) n

theorem evZ_eq (v : Fin 5 → ℤ) : ∀ e : PE, evZ v e = ev v e
  | c z => by simp [evZ, ev]
  | x i => by simp [evZ, ev]
  | add a b => by simp only [evZ, ev, evZ_eq v a, evZ_eq v b]; rfl
  | sub a b => by simp only [evZ, ev, evZ_eq v a, evZ_eq v b]; rfl
  | mul a b => by simp only [evZ, ev, evZ_eq v a, evZ_eq v b]; rfl
  | pow a n => by simp only [evZ, ev, evZ_eq v a]; rfl

/-- the polynomial of an expression -/
noncomputable def toMv (e : PE) : MvPolynomial (Fin 5) ℤ := ev X e

theorem ev_toMv {R : Type*} [CommRing R] (v : Fin 5 → R) :
    ∀ e : PE, ev v e = eval₂Hom (Int.castRingHom R) v (toMv e)
  | c z => by simp [ev, toMv]
  | x i => by simp [ev, toMv]
  | add a b => by simp only [toMv, ev, map_add] at *; rw [ev_toMv v a, ev_toMv v b]; rfl
  | sub a b => by simp only [toMv, ev, map_sub] at *; rw [ev_toMv v a, ev_toMv v b]; rfl
  | mul a b => by simp only [toMv, ev, map_mul] at *; rw [ev_toMv v a, ev_toMv v b]; rfl
  | pow a n => by simp only [toMv, ev, map_pow] at *; rw [ev_toMv v a]; rfl

theorem toMv_c (z : ℤ) : toMv (c z) = C z := by
  simp [toMv, ev]

theorem degreeOf_toMv (i : Fin 5) : ∀ e : PE, degreeOf i (toMv e) ≤ dg i e
  | c z => by rw [toMv_c, degreeOf_C]; exact Nat.zero_le _
  | x j => by simp only [toMv, ev, dg]; rw [degreeOf_X]
  | add a b => by
      simp only [toMv, ev, dg] at *
      exact (degreeOf_add_le i _ _).trans (max_le_max (degreeOf_toMv i a) (degreeOf_toMv i b))
  | sub a b => by
      simp only [toMv, ev, dg] at *
      exact (degreeOf_sub_le i _ _).trans (max_le_max (degreeOf_toMv i a) (degreeOf_toMv i b))
  | mul a b => by
      simp only [toMv, ev, dg] at *
      exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add (degreeOf_toMv i a) (degreeOf_toMv i b))
  | pow a n => by
      simp only [toMv, ev, dg] at *
      exact (degreeOf_pow_le i _ _).trans (Nat.mul_le_mul_left n (degreeOf_toMv i a))

/-- `P` majorizes `p` coefficientwise and has nonnegative coefficients -/
def Maj (p P : MvPolynomial (Fin 5) ℤ) : Prop := ∀ μ, |coeff μ p| ≤ coeff μ P ∧ 0 ≤ coeff μ P

theorem maj_mul {p q P Q : MvPolynomial (Fin 5) ℤ} (hp : Maj p P) (hq : Maj q Q) : Maj (p * q) (P * Q) := by
  intro μ
  rw [coeff_mul, coeff_mul]
  refine ⟨(Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_),
    Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1).2 (hq x.2).2⟩
  rw [abs_mul]
  exact mul_le_mul (hp x.1).1 (hq x.2).1 (abs_nonneg _) (hp x.1).2

theorem maj_one : Maj 1 1 := by
  intro μ
  rw [coeff_one]
  split_ifs <;> simp

theorem maj_pow {p P : MvPolynomial (Fin 5) ℤ} (hp : Maj p P) : ∀ n : ℕ, Maj (p ^ n) (P ^ n)
  | 0 => by simpa using maj_one
  | n + 1 => by rw [pow_succ, pow_succ]; exact maj_mul (maj_pow hp n) hp

theorem maj_toMv : ∀ e : PE, Maj (toMv e) (toMv (ab e))
  | c z => by
      intro μ
      simp only [ab, toMv_c, coeff_C]
      split_ifs
      · simp
      · simp
  | x i => by
      intro μ
      simp only [ab, toMv, ev, coeff_X]
      split_ifs <;> simp
  | add a b => by
      intro μ
      have ha := maj_toMv a μ; have hb := maj_toMv b μ
      simp only [ab, toMv, ev, coeff_add] at *
      exact ⟨(abs_add_le _ _).trans (add_le_add ha.1 hb.1), add_nonneg ha.2 hb.2⟩
  | sub a b => by
      intro μ
      have ha := maj_toMv a μ; have hb := maj_toMv b μ
      simp only [ab, toMv, ev, coeff_add, coeff_sub] at *
      obtain ⟨h1, h2⟩ := abs_le.mp ha.1
      obtain ⟨h3, h4⟩ := abs_le.mp hb.1
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, add_nonneg ha.2 hb.2⟩
  | mul a b => by
      have h := maj_mul (maj_toMv a) (maj_toMv b)
      simpa only [ab, toMv, ev] using h
  | pow a n => by
      have h := maj_pow (maj_toMv a) n
      simpa only [ab, toMv, ev] using h

theorem ev_one_ab : ∀ e : PE, ev (fun _ => (1 : ℤ)) (ab e) = (nb e : ℤ)
  | c z => by simp [ab, ev, nb]
  | x i => by simp [ab, ev, nb]
  | add a b => by simp only [ab, ev, nb, ev_one_ab a, ev_one_ab b]; push_cast; ring
  | sub a b => by simp only [ab, ev, nb, ev_one_ab a, ev_one_ab b]; push_cast; ring
  | mul a b => by simp only [ab, ev, nb, ev_one_ab a, ev_one_ab b]; push_cast; ring
  | pow a n => by simp only [ab, ev, nb, ev_one_ab a]; push_cast; ring

theorem coeff_le_nb (e : PE) (μ : Fin 5 →₀ ℕ) : |coeff μ (toMv e)| ≤ (nb e : ℤ) := by
  have hm := maj_toMv e
  refine (hm μ).1.trans ?_
  rw [← ev_one_ab, ev_toMv, show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _]
  change _ ≤ eval (fun _ => (1 : ℤ)) _
  rw [eval_eq']
  simp only [one_pow, Finset.prod_const_one, mul_one]
  by_cases hμ : μ ∈ (toMv (ab e)).support
  · exact Finset.single_le_sum (f := fun d => coeff d (toMv (ab e))) (fun d _ => (hm d).2) hμ
  · rw [notMem_support_iff.mp hμ]
    exact Finset.sum_nonneg fun d _ => (hm d).2

/-- Kronecker: a polynomial in a degree box with small coefficients that vanishes at `(Y^s_i)` is zero. -/
theorem kron (p : MvPolynomial (Fin 5) ℤ) (D s : Fin 5 → ℕ) (Y : ℤ) (N : ℕ)
    (hinj : ∀ μ ν : Fin 5 →₀ ℕ, (∀ i, μ i ≤ D i) → (∀ i, ν i ≤ D i) →
      ∑ i, s i * μ i = ∑ i, s i * ν i → μ = ν)
    (hdeg : ∀ i, degreeOf i p ≤ D i) (hc : ∀ μ, |coeff μ p| ≤ N) (hY : (N : ℤ) < Y)
    (hz : eval (fun i => Y ^ s i) p = 0) : p = 0 := by
  by_contra hne
  have hsupp : p.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hne
  set Φ : (Fin 5 →₀ ℕ) → ℕ := fun μ => ∑ i, s i * μ i with hΦ
  obtain ⟨μ0, hμ0, hmin⟩ := Finset.exists_min_image p.support Φ hsupp
  have hbox : ∀ μ ∈ p.support, ∀ i, μ i ≤ D i :=
    fun μ hμ i => (monomial_le_degreeOf i hμ).trans (hdeg i)
  have hlt : ∀ μ ∈ p.support.erase μ0, Φ μ0 + 1 ≤ Φ μ := by
    intro μ hμ
    obtain ⟨hne', hμ'⟩ := Finset.mem_erase.mp hμ
    have h1 := hmin μ hμ'
    have h2 : Φ μ ≠ Φ μ0 := fun h => hne' (hinj _ _ (hbox _ hμ') (hbox _ hμ0) h)
    omega
  have hterm : ∀ d : Fin 5 →₀ ℕ, ∏ i, (Y ^ s i) ^ d i = Y ^ Φ d := by
    intro d
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [eval_eq'] at hz
  simp_rw [hterm] at hz
  rw [← Finset.add_sum_erase _ _ hμ0] at hz
  have hR : ∑ d ∈ p.support.erase μ0, coeff d p * Y ^ Φ d
      = Y ^ (Φ μ0 + 1) * ∑ d ∈ p.support.erase μ0, coeff d p * Y ^ (Φ d - (Φ μ0 + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have := hlt d hd
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' this]
  rw [hR] at hz
  set R := ∑ d ∈ p.support.erase μ0, coeff d p * Y ^ (Φ d - (Φ μ0 + 1))
  have hYpos : 0 < Y := lt_of_le_of_lt (Nat.cast_nonneg N) hY
  have h0 : coeff μ0 p + Y * R = 0 := by
    have h' : Y ^ Φ μ0 * (coeff μ0 p + Y * R) = 0 := by rw [← hz]; ring
    rcases mul_eq_zero.mp h' with h | h
    · exact absurd h (pow_ne_zero _ hYpos.ne')
    · exact h
  have hc0 : coeff μ0 p ≠ 0 := mem_support_iff.mp hμ0
  have hcb := hc μ0
  by_cases hR0 : R = 0
  · rw [hR0, mul_zero, add_zero] at h0
    exact hc0 h0
  · have h1 : |coeff μ0 p| = Y * |R| := by
      rw [show coeff μ0 p = -(Y * R) by linarith, abs_neg, abs_mul, abs_of_pos hYpos]
    have h2 : 1 ≤ |R| := Int.one_le_abs hR0
    nlinarith

/-- the Kronecker check: value zero at `x_i = 2^(B*s_i)`, degrees in the box, majorant below `2^B` -/
def chk (B : ℕ) (D s : Fin 5 → ℕ) (e : PE) : Bool :=
  decide (evZ (fun i => ((2 ^ (B * s i) : ℕ) : ℤ)) e = 0) && decide (dg 0 e ≤ D 0) && decide (dg 1 e ≤ D 1) &&
    decide (dg 2 e ≤ D 2) && decide (dg 3 e ≤ D 3) && decide (dg 4 e ≤ D 4) && decide (nb e < 2 ^ B)

theorem chk_sound (B : ℕ) (D s : Fin 5 → ℕ)
    (hinj : ∀ μ ν : Fin 5 →₀ ℕ, (∀ i, μ i ≤ D i) → (∀ i, ν i ≤ D i) →
      ∑ i, s i * μ i = ∑ i, s i * ν i → μ = ν)
    (e : PE) (h : chk B D s e = true) {R : Type*} [CommRing R] (v : Fin 5 → R) : ev v e = 0 := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hz, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, hn⟩ := h
  have hp : toMv e = 0 := by
    refine kron (toMv e) D s ((2 : ℤ) ^ B) (nb e) hinj (fun i => ?_) (coeff_le_nb e) ?_ ?_
    · refine (degreeOf_toMv i e).trans ?_
      fin_cases i <;> assumption
    · exact_mod_cast hn
    · rw [evZ_eq, ev_toMv, show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _] at hz
      have : (fun i => ((2 ^ (B * s i) : ℕ) : ℤ)) = fun i => ((2 : ℤ) ^ B) ^ s i := by
        funext i; push_cast; rw [pow_mul]
      rw [this] at hz
      exact hz
  rw [ev_toMv, hp, map_zero]

end PE

end WCU487

namespace WCU487
open PE

/-- variables `k, y1, q1, q2, q3` (`θ = 2y`, `q` = elementary symmetric functions of `y2, y3, y4`) -/
def vK : PE := .x 0
def vY : PE := .x 1
def vQ1 : PE := .x 2
def vQ2 : PE := .x 3
def vQ3 : PE := .x 4

/-- `∏_j (A + 2 y_j)` and `∏_j (A - 2 y_j)` over `j = 2, 3, 4` -/
def cubP (A : PE) : PE := A ^ 3 + 2 * vQ1 * A ^ 2 + 4 * vQ2 * A + 8 * vQ3
def cubM (A : PE) : PE := A ^ 3 - 2 * vQ1 * A ^ 2 + 4 * vQ2 * A - 8 * vQ3

/-- elementary symmetric functions of `(u - 2y_j)^2`, `j = 2, 3, 4` -/
def S1 (u : PE) : PE := 3 * u - 2 * vQ1
def S2 (u : PE) : PE := 3 * u ^ 2 - 4 * vQ1 * u + 4 * vQ2
def E1 (u : PE) : PE := S1 u ^ 2 - 2 * S2 u
def E2 (u : PE) : PE := S2 u ^ 2 - 2 * S1 u * cubM u
def E3 (u : PE) : PE := cubM u ^ 2

/-- Horner form in `k` -/
def kp : List ℤ → PE
  | [] => .c 0
  | [a] => .c a
  | a :: l => kp l * vK + .c a

/-- `2^24 k^9 P(k; φ)` as a polynomial in `k` and `e1..e4` (`P(k;φ) = P_C(k - 1/2; φ)/8`, arXiv 2610.04770 App. A) -/
def Pe (e1 e2 e3 e4 : PE) : PE :=
  kp [0, 0, 0, 0, 0, 0, 0, 0, 0, 2147483648, -21474836480, 81604378624, -139938758656, 91603599360]
    + kp [0, 0, 0, 0, 0, 0, 0, -536870912, 5368709120, -21474836480, 40642805760, -30500978688] * e1
    + kp [0, 0, 0, 0, 0, 134217728, -1342177280, 5100273664, -8006926336, 3841982464] * e2
    + kp [0, 0, 0, -33554432, 335544320, -1275068416, 2533359616, -2818572288] * e3
    + kp [0, 8388608, -83886080, 318767104, -683671552, 905969664] * e4
    + kp [0, 0, 0, 0, 0, 0, 0, 268435456, -1634729984, 2512388096] * e1 * e1
    + kp [0, 0, 0, 0, 0, 0, 66060288, -197132288] * e1 * e1 * e1
    + kp [0, 0, 0, 0, 0, -67108864, 96468992, 285212672] * e1 * e2
    + kp [0, 0, 0, 0, -3342336, 13369344] * e1 * e1 * e1 * e1
    + kp [0, 0, 0, 0, 11010048, -60817408] * e1 * e1 * e2
    + kp [0, 0, 0, 16777216, -109051904, 201326592] * e1 * e3
    + kp [0, 0, 0, 0, 9437184, 29360128] * e2 * e2
    + kp [0, 0, 163840, -655360] * e1 * e1 * e1 * e1 * e1
    + kp [0, 0, -1310720, 5242880] * e1 * e1 * e1 * e2
    + kp [0, 0, 3145728, -8388608] * e1 * e1 * e3
    + kp [0, 0, 2621440, -10485760] * e1 * e2 * e2
    + kp [0, -4194304, 35651584, -83886080] * e1 * e4
    + kp [0, 0, -12582912, 33554432] * e2 * e3
    + kp [-4096, 16384] * e1 * e1 * e1 * e1 * e1 * e1
    + kp [49152, -196608] * e1 * e1 * e1 * e1 * e2
    + kp [-196608, 786432] * e1 * e1 * e2 * e2
    + kp [262144, -2097152] * e1 * e1 * e4
    + kp [262144, -1048576] * e2 * e2 * e2
    + kp [-1048576, 8388608] * e2 * e4

/-- `P24 u c` = `2^24 k^9 P(k; φ)` for `φ_i = u - 2y_j` (`i ≤ 3`) and `φ_4^2 = c` -/
def P24 (u c : PE) : PE := Pe (E1 u + c) (E2 u + c * E1 u) (E3 u + c * E2 u) (c * E3 u)

/-- `16 N_C(n)` for `2n = N`, `β = 2y1` -/
def NC16 (N : PE) : PE :=
  let b := 2 * vY
  let s1 := 4 * (vQ1 ^ 2 - 2 * vQ2)
  let s2 := 16 * (vQ2 ^ 2 - 2 * vQ1 * vQ3)
  let k3 := 8 * vQ3
  let A0 := 2 + 12 * b + 27 * b ^ 2 + 29 * b ^ 3 + 15 * b ^ 4 + 3 * b ^ 5 - s1 * (1 + 5 * b + 6 * b ^ 2 + 2 * b ^ 3)
    - (1 + b) * (s1 ^ 2 - 4 * s2) - 2 * k3
  let A1 := (1 + b) ^ 3 - (1 + b) * s1 + 2 * k3
  let A2 := 20 * (1 + b) * s1 - 24 * k3 - 24 - 64 * b - 60 * b ^ 2 - 20 * b ^ 3
  16 * A0 + 64 * N * A1 + 4 * N ^ 2 * A2 + 64 * (1 + b) * N ^ 3 - 64 * (1 + b) * N ^ 4

def uu : PE := vY + vQ1
def P0 : PE := P24 uu ((vQ1 - vY) ^ 2)
def P2 : PE := P24 (vY + 1 + vQ1) ((vQ1 - vY - 1) ^ 2)
def N1 : PE := (vK + 2 * vY) * (vK + 1 + 2 * vY) * (vK + vY + vQ1) * cubP (vK + vY - vQ1) * cubP (2 * vK - uu)
  * (2 * vK - vY + vQ1)
def D1 : PE := (vK - 2 - 2 * vY) * (vK - 1 - 2 * vY) * (vK - 1 - vY - vQ1) * cubM (vK - 1 - vY + vQ1)
  * cubM (2 * vK + 1 + uu) * (2 * vK + 1 + vY - vQ1)
def X3 : PE := (vK + 2 * vY) * (vK - 2 - 2 * vY) * (vK + vY + vQ1) * cubP (vK + vY - vQ1) * (vK - 1 - vY - vQ1)
  * cubM (vK - 1 - vY + vQ1) * cubM vK * cubP vK
def X4 : PE := cubP (2 * vK - 1 - uu) * cubP (2 * vK - uu) * cubM (2 * vK + uu) * cubM (2 * vK + 1 + uu)
  * (2 * vK - 1 - vY + vQ1) * (2 * vK - vY + vQ1) * (2 * vK + vY - vQ1) * (2 * vK + 1 + vY - vQ1)
/-- the cleared certificate identity of plan step S2 (`= 0`) -/
def ID : PE := P2 * N1 - P0 * D1 - 131072 * (16 * vK * vK - 1) * NC16 (2 * vK + 1) * X3
  + 65536 * vK * (2 * vK - 1) * NC16 (2 * vK - 1) * X4

def Dbox : Fin 5 → ℕ
  | 0 => 23
  | 1 => 22
  | 2 => 20
  | 3 => 8
  | 4 => 5

def sR : Fin 5 → ℕ
  | 0 => 1
  | 1 => 24
  | 2 => 552
  | 3 => 11592
  | 4 => 104328


theorem inj_box : ∀ μ ν : Fin 5 →₀ ℕ, (∀ i, μ i ≤ Dbox i) → (∀ i, ν i ≤ Dbox i) →
    ∑ i, sR i * μ i = ∑ i, sR i * ν i → μ = ν := by
  intro μ ν hμ hν h
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at h
  simp only [sR] at h
  have h0 := hμ 0; have h1 := hμ 1; have h2 := hμ 2; have h3 := hμ 3; have h4 := hμ 4
  have g0 := hν 0; have g1 := hν 1; have g2 := hν 2; have g3 := hν 3; have g4 := hν 4
  simp only [Dbox] at h0 h1 h2 h3 h4 g0 g1 g2 g3 g4
  ext i
  fin_cases i
  · show μ 0 = ν 0; omega
  · show μ 1 = ν 1; omega
  · show μ 2 = ν 2; omega
  · show μ 3 = ν 3; omega
  · show μ 4 = ν 4; omega

set_option maxRecDepth 100000 in
theorem ID_chk : PE.chk 86 Dbox sR ID = true := by decide +kernel

theorem ID_zero {R : Type*} [CommRing R] (v : Fin 5 → R) : ID.ev v = 0 :=
  PE.chk_sound _ Dbox sR inj_box ID ID_chk v

end WCU487


/-! wCU (mo-487033, plan steps L1/L2): Pochhammer-type products and their shift identities, all multiplicative
(no division), used to turn the certificate identity of the half-lattice series into a polynomial identity. -/

namespace WCU487
noncomputable section

/-- `Q x m = (1+x)(2+x)⋯(m+x)` -/
def Q (x : ℂ) (m : ℕ) : ℂ := ∏ j ∈ Finset.range m, ((j : ℂ) + 1 + x)

/-- `qq x m = ∏_{j=1}^m (j+x)(j-x) = ∏_{j=1}^m (j^2 - x^2)` -/
def qq (x : ℂ) (m : ℕ) : ℂ := Q x m * Q (-x) m

theorem Q_zero (x : ℂ) : Q x 0 = 1 := by simp [Q]

theorem Q_succ (x : ℂ) (m : ℕ) : Q x (m + 1) = Q x m * ((m : ℂ) + 1 + x) := Finset.prod_range_succ _ _

theorem qq_zero (x : ℂ) : qq x 0 = 1 := by simp [qq, Q_zero]

theorem qq_succ (x : ℂ) (m : ℕ) : qq x (m + 1) = qq x m * (((m : ℂ) + 1 + x) * ((m : ℂ) + 1 - x)) := by
  simp only [qq, Q_succ]; ring

theorem qq_neg (x : ℂ) (m : ℕ) : qq (-x) m = qq x m := by simp only [qq, neg_neg]; ring

/-- shift by one: `(x+1) qq(x+1,m) (m-x) = - x qq(x,m) (m+1+x)` -/
theorem qq_shift1 (x : ℂ) : ∀ m : ℕ, (x + 1) * qq (x + 1) m * ((m : ℂ) - x) = -(x * qq x m * ((m : ℂ) + 1 + x))
  | 0 => by simp [qq_zero]; ring
  | m + 1 => by
      have ih := qq_shift1 x m
      rw [qq_succ, qq_succ]; push_cast
      linear_combination ((m : ℂ) + 2 + x) * ((m : ℂ) + 1 - x) * ih

/-- shift by two: `(x+2) qq(x+2,m) (m-1-x)(m-x) = x qq(x,m) (m+1+x)(m+2+x)` -/
theorem qq_shift2 (x : ℂ) : ∀ m : ℕ,
    (x + 2) * qq (x + 2) m * (((m : ℂ) - 1 - x) * ((m : ℂ) - x)) = x * qq x m * (((m : ℂ) + 1 + x) * ((m : ℂ) + 2 + x))
  | 0 => by simp [qq_zero]; ring
  | m + 1 => by
      have ih := qq_shift2 x m
      rw [qq_succ, qq_succ]; push_cast
      linear_combination ((m : ℂ) + 3 + x) * ((m : ℂ) + 1 - x) * ih

end
end WCU487

namespace WCU487
noncomputable section

/-- `x * qq x m` (one factor of the normalised term) -/
def fA (m : ℕ) (x : ℂ) : ℂ := x * qq x m

theorem fA_shift1 (m : ℕ) (x : ℂ) : fA m (x + 1) * ((m : ℂ) - x) = fA m x * (-((m : ℂ) + 1 + x)) := by
  have h := qq_shift1 x m; simp only [fA]; linear_combination h

theorem fA_shift2 (m : ℕ) (x : ℂ) :
    fA m (x + 2) * (((m : ℂ) - 1 - x) * ((m : ℂ) - x)) = fA m x * (((m : ℂ) + 1 + x) * ((m : ℂ) + 2 + x)) := by
  have h := qq_shift2 x m; simp only [fA]; linear_combination h

theorem fA_neg (m : ℕ) (x : ℂ) : fA m (-x) = -fA m x := by simp only [fA, qq_neg]; ring

theorem fA_shiftm1 (m : ℕ) (x : ℂ) : fA m (x - 1) * ((m : ℂ) + x) = fA m x * (-((m : ℂ) + 1 - x)) := by
  have h := fA_shift1 m (-x)
  rw [show -x + 1 = -(x - 1) by ring, fA_neg, fA_neg] at h
  linear_combination -h

theorem fA_succ (m : ℕ) (x : ℂ) : fA (m + 1) x = fA m x * (((m : ℂ) + 1 + x) * ((m : ℂ) + 1 - x)) := by
  simp only [fA, qq_succ]; ring

/-! Half-sum coordinates (conventions of arXiv 2610.04770): `θ = (b, t2, t3, t4)`. -/
def ph1 (b t2 t3 t4 : ℂ) : ℂ := (b + t2 + t3 - t4) / 2
def ph2 (b t2 t3 t4 : ℂ) : ℂ := (b + t2 - t3 + t4) / 2
def ph3 (b t2 t3 t4 : ℂ) : ℂ := (b - t2 + t3 + t4) / 2
def ph4 (b t2 t3 t4 : ℂ) : ℂ := (-b + t2 + t3 + t4) / 2
def ta1 (b t2 t3 t4 : ℂ) : ℂ := (b + t2 + t3 + t4) / 2
def ta2 (b t2 t3 t4 : ℂ) : ℂ := (b + t2 - t3 - t4) / 2
def ta3 (b t2 t3 t4 : ℂ) : ℂ := (b - t2 + t3 - t4) / 2
def ta4 (b t2 t3 t4 : ℂ) : ℂ := (b - t2 - t3 + t4) / 2

/-- numerator part `∏_{ξ ∈ θ, τ} ξ qq(ξ, m)` -/
def Ath (m : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  fA m b * fA m t2 * fA m t3 * fA m t4 * fA m (ta1 b t2 t3 t4) * fA m (ta2 b t2 t3 t4) * fA m (ta3 b t2 t3 t4)
    * fA m (ta4 b t2 t3 t4)

/-- denominator part `∏_i φ_i qq(φ_i, n)` -/
def Bph (n : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  fA n (ph1 b t2 t3 t4) * fA n (ph2 b t2 t3 t4) * fA n (ph3 b t2 t3 t4) * fA n (ph4 b t2 t3 t4)

/-- left / right linear factors of the shift `b ↦ b+2` -/
def LA (m : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  ((m : ℂ) - 1 - b) * ((m : ℂ) - b) * ((m : ℂ) - ta1 b t2 t3 t4) * ((m : ℂ) - ta2 b t2 t3 t4)
    * ((m : ℂ) - ta3 b t2 t3 t4) * ((m : ℂ) - ta4 b t2 t3 t4)
def RA (m : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  ((m : ℂ) + 1 + b) * ((m : ℂ) + 2 + b) * ((m : ℂ) + 1 + ta1 b t2 t3 t4) * ((m : ℂ) + 1 + ta2 b t2 t3 t4)
    * ((m : ℂ) + 1 + ta3 b t2 t3 t4) * ((m : ℂ) + 1 + ta4 b t2 t3 t4)
def LB (n : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  ((n : ℂ) - ph1 b t2 t3 t4) * ((n : ℂ) - ph2 b t2 t3 t4) * ((n : ℂ) - ph3 b t2 t3 t4) * ((n : ℂ) + ph4 b t2 t3 t4)
def RB (n : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  ((n : ℂ) + 1 + ph1 b t2 t3 t4) * ((n : ℂ) + 1 + ph2 b t2 t3 t4) * ((n : ℂ) + 1 + ph3 b t2 t3 t4)
    * ((n : ℂ) + 1 - ph4 b t2 t3 t4)

theorem Ath_shift (m : ℕ) (b t2 t3 t4 : ℂ) :
    Ath m (b + 2) t2 t3 t4 * LA m b t2 t3 t4 = Ath m b t2 t3 t4 * RA m b t2 t3 t4 := by
  have e1 : ta1 (b + 2) t2 t3 t4 = ta1 b t2 t3 t4 + 1 := by simp only [ta1]; ring
  have e2 : ta2 (b + 2) t2 t3 t4 = ta2 b t2 t3 t4 + 1 := by simp only [ta2]; ring
  have e3 : ta3 (b + 2) t2 t3 t4 = ta3 b t2 t3 t4 + 1 := by simp only [ta3]; ring
  have e4 : ta4 (b + 2) t2 t3 t4 = ta4 b t2 t3 t4 + 1 := by simp only [ta4]; ring
  have hb := fA_shift2 m b
  have h1 := fA_shift1 m (ta1 b t2 t3 t4)
  have h2 := fA_shift1 m (ta2 b t2 t3 t4)
  have h3 := fA_shift1 m (ta3 b t2 t3 t4)
  have h4 := fA_shift1 m (ta4 b t2 t3 t4)
  simp only [Ath, LA, RA, e1, e2, e3, e4]
  calc _ = (fA m (b + 2) * (((m : ℂ) - 1 - b) * ((m : ℂ) - b))) * fA m t2 * fA m t3 * fA m t4
        * (fA m (ta1 b t2 t3 t4 + 1) * ((m : ℂ) - ta1 b t2 t3 t4))
        * (fA m (ta2 b t2 t3 t4 + 1) * ((m : ℂ) - ta2 b t2 t3 t4))
        * (fA m (ta3 b t2 t3 t4 + 1) * ((m : ℂ) - ta3 b t2 t3 t4))
        * (fA m (ta4 b t2 t3 t4 + 1) * ((m : ℂ) - ta4 b t2 t3 t4)) := by ring
    _ = _ := by rw [hb, h1, h2, h3, h4]; ring

theorem Bph_shift (n : ℕ) (b t2 t3 t4 : ℂ) :
    Bph n (b + 2) t2 t3 t4 * LB n b t2 t3 t4 = Bph n b t2 t3 t4 * RB n b t2 t3 t4 := by
  have e1 : ph1 (b + 2) t2 t3 t4 = ph1 b t2 t3 t4 + 1 := by simp only [ph1]; ring
  have e2 : ph2 (b + 2) t2 t3 t4 = ph2 b t2 t3 t4 + 1 := by simp only [ph2]; ring
  have e3 : ph3 (b + 2) t2 t3 t4 = ph3 b t2 t3 t4 + 1 := by simp only [ph3]; ring
  have e4 : ph4 (b + 2) t2 t3 t4 = ph4 b t2 t3 t4 - 1 := by simp only [ph4]; ring
  have h1 := fA_shift1 n (ph1 b t2 t3 t4)
  have h2 := fA_shift1 n (ph2 b t2 t3 t4)
  have h3 := fA_shift1 n (ph3 b t2 t3 t4)
  have h4 := fA_shiftm1 n (ph4 b t2 t3 t4)
  simp only [Bph, LB, RB, e1, e2, e3, e4]
  calc _ = (fA n (ph1 b t2 t3 t4 + 1) * ((n : ℂ) - ph1 b t2 t3 t4))
        * (fA n (ph2 b t2 t3 t4 + 1) * ((n : ℂ) - ph2 b t2 t3 t4))
        * (fA n (ph3 b t2 t3 t4 + 1) * ((n : ℂ) - ph3 b t2 t3 t4))
        * (fA n (ph4 b t2 t3 t4 - 1) * ((n : ℂ) + ph4 b t2 t3 t4)) := by ring
    _ = _ := by rw [h1, h2, h3, h4]; ring

/-- the P-free normalised term `G = c Ath / Bph` shifts by the rational factor `RA LB / (LA RB)` -/
theorem G_shift (c : ℂ) (m n : ℕ) (b t2 t3 t4 : ℂ) (h0 : Bph n b t2 t3 t4 ≠ 0) (h2 : Bph n (b + 2) t2 t3 t4 ≠ 0) :
    c * Ath m (b + 2) t2 t3 t4 / Bph n (b + 2) t2 t3 t4 * (LA m b t2 t3 t4 * RB n b t2 t3 t4)
      = c * Ath m b t2 t3 t4 / Bph n b t2 t3 t4 * (RA m b t2 t3 t4 * LB n b t2 t3 t4) := by
  have hA := Ath_shift m b t2 t3 t4
  have hB := Bph_shift n b t2 t3 t4
  field_simp
  linear_combination c * RB n b t2 t3 t4 * Bph n b t2 t3 t4 * hA - c * Ath m b t2 t3 t4 * RA m b t2 t3 t4 * hB

end
end WCU487


/-! wCU (mo-487033, plan step L3): from the kernel-checked polynomial identity `ID_zero` to the cleared certificate
identity in the coordinates `θ = (b, t2, t3, t4)`. `PC`, `Pk`, `NC` are copied from our wBK file
.oma/scratch/wBK/term.lean (Cullen polynomial `P_C` of arXiv 2610.04770 App. A and the certificate numerator `N_C`). -/

namespace WCU487
open PE

/-- `P_C(n; φ)` of arXiv 2610.04770 App. A, as a function of `n` and `e_1..e_4` (copied from wBK term.lean). -/
noncomputable def PC (n e1 e2 e3 e4 : ℂ) : ℂ :=
  let m := 2 * n + 1
  (43680*n^4+20632*n^3+4340*n^2+466*n+21)
  - 2*e1*(29088*n^4+19416*n^3+5972*n^2+834*n+45)/m^2
  + 4*e2*(7328*n^4-616*n^3-2188*n^2-622*n-43)/m^4
  - 64*e3*(1344*n^4+1480*n^3+812*n^2+214*n+21)/m^6
  + 64*e4*(1728*n^4+2152*n^3+1244*n^2+334*n+33)/m^8
  + e1^2*(4792*n^2+1674*n+151)/m^2 - e1^3*4*(188*n+31)/m^3
  + e1*e2*16*(136*n^2+182*n+25)/m^4 + e1^4*51*(4*n+1)/m^5 - e1^2*e2*8*(116*n+37)/m^5
  + e1*e3*128*(48*n^2+22*n+3)/m^6 + e2^2*16*(28*n+23)/m^5 - e1^5*10*(4*n+1)/m^7
  + e1^3*e2*80*(4*n+1)/m^7 - e1^2*e3*64*(8*n+1)/m^7 - e1*e2^2*160*(4*n+1)/m^7
  - e1*e4*128*(80*n^2+46*n+7)/m^8 + e2*e3*256*(8*n+1)/m^7 + e1^6*(4*n+1)/m^9
  - e1^4*e2*12*(4*n+1)/m^9 + e1^2*e2^2*48*(4*n+1)/m^9 - e1^2*e4*64*(8*n+3)/m^9
  - e2^3*64*(4*n+1)/m^9 + e2*e4*256*(8*n+3)/m^9

/-- elementary symmetric functions of the squares -/
def es1 (p1 p2 p3 p4 : ℂ) : ℂ := p1^2 + p2^2 + p3^2 + p4^2
def es2 (p1 p2 p3 p4 : ℂ) : ℂ := p1^2*p2^2 + p1^2*p3^2 + p1^2*p4^2 + p2^2*p3^2 + p2^2*p4^2 + p3^2*p4^2
def es3 (p1 p2 p3 p4 : ℂ) : ℂ := p1^2*p2^2*p3^2 + p1^2*p2^2*p4^2 + p1^2*p3^2*p4^2 + p2^2*p3^2*p4^2
def es4 (p1 p2 p3 p4 : ℂ) : ℂ := p1^2*p2^2*p3^2*p4^2

/-- `P(k; φ) = P_C(k - 1/2; φ)/8` (as in wBK term.lean). -/
noncomputable def Pk (k : ℂ) (p1 p2 p3 p4 : ℂ) : ℂ :=
  PC (k - 1/2) (es1 p1 p2 p3 p4) (es2 p1 p2 p3 p4) (es3 p1 p2 p3 p4) (es4 p1 p2 p3 p4) / 8

/-- `N_C(n)` of the certificate `ρ_C` (arXiv 2610.04770 App. A), `β = b` (copied from wBK term.lean). -/
def NC (n b t2 t3 t4 : ℂ) : ℂ :=
  let s1 := t2^2+t3^2+t4^2
  let s2 := t2^2*t3^2+t2^2*t4^2+t3^2*t4^2
  let k3 := t2*t3*t4
  2+12*b+27*b^2+29*b^3+15*b^4+3*b^5 - s1*(1+5*b+6*b^2+2*b^3) - (1+b)*(s1^2-4*s2) - 2*k3
    + 8*n*((1+b)^3-(1+b)*s1+2*k3) + n^2*(20*(1+b)*s1-24*k3-24-64*b-60*b^2-20*b^3)
    + 32*(1+b)*n^3 - 64*(1+b)*n^4

section evl
variable {R : Type*} [CommRing R] (v : Fin 5 → R)
theorem ev_add' (a b : PE) : (a + b).ev v = a.ev v + b.ev v := rfl
theorem ev_sub' (a b : PE) : (a - b).ev v = a.ev v - b.ev v := rfl
theorem ev_mul' (a b : PE) : (a * b).ev v = a.ev v * b.ev v := rfl
theorem ev_pow' (a : PE) (n : ℕ) : (a ^ n).ev v = a.ev v ^ n := rfl
theorem ev_ofNat' (n : ℕ) : (no_index (OfNat.ofNat n : PE)).ev v = ((n : ℤ) : R) := rfl
theorem ev_c' (z : ℤ) : (PE.c z).ev v = (z : R) := rfl
theorem ev_x' (i : Fin 5) : (PE.x i).ev v = v i := rfl
end evl

/-- the evaluation point: `k`, `y1 = b/2`, `q` = elementary symmetric functions of `t_j/2` -/
noncomputable def pt (k b t2 t3 t4 : ℂ) : Fin 5 → ℂ
  | 0 => k
  | 1 => b / 2
  | 2 => (t2 + t3 + t4) / 2
  | 3 => (t2 * t3 + t2 * t4 + t3 * t4) / 4
  | 4 => t2 * t3 * t4 / 8

section pts
variable (k b t2 t3 t4 : ℂ)

theorem ev_vK : vK.ev (pt k b t2 t3 t4) = k := rfl
theorem ev_vY : vY.ev (pt k b t2 t3 t4) = b / 2 := rfl
theorem ev_vQ1 : vQ1.ev (pt k b t2 t3 t4) = (t2 + t3 + t4) / 2 := rfl
theorem ev_vQ2 : vQ2.ev (pt k b t2 t3 t4) = (t2 * t3 + t2 * t4 + t3 * t4) / 4 := rfl
theorem ev_vQ3 : vQ3.ev (pt k b t2 t3 t4) = t2 * t3 * t4 / 8 := rfl

theorem cubP_ev (A : PE) : (cubP A).ev (pt k b t2 t3 t4)
    = (A.ev (pt k b t2 t3 t4) + t2) * (A.ev (pt k b t2 t3 t4) + t3) * (A.ev (pt k b t2 t3 t4) + t4) := by
  simp only [cubP, ev_add', ev_sub', ev_mul', ev_pow', ev_ofNat', ev_vQ1, ev_vQ2, ev_vQ3]; push_cast; ring

theorem cubM_ev (A : PE) : (cubM A).ev (pt k b t2 t3 t4)
    = (A.ev (pt k b t2 t3 t4) - t2) * (A.ev (pt k b t2 t3 t4) - t3) * (A.ev (pt k b t2 t3 t4) - t4) := by
  simp only [cubM, ev_add', ev_sub', ev_mul', ev_pow', ev_ofNat', ev_vQ1, ev_vQ2, ev_vQ3]; push_cast; ring

/-- the evaluation of `Pe` is the Cullen polynomial -/
theorem Pe_ev (v : Fin 5 → ℂ) (hk : v 0 ≠ 0) (a b c d : PE) :
    (Pe a b c d).ev v = 2 ^ 24 * (v 0) ^ 9 * (PC ((v 0) - 1 / 2) (a.ev v) (b.ev v) (c.ev v) (d.ev v) / 8) := by
  simp only [Pe, kp, ev_add', ev_mul', ev_c', vK, ev_x']
  simp only [PC]
  have h2 : 2 * (v 0 - 1 / 2) + 1 = 2 * v 0 := by ring
  rw [h2]
  field_simp
  push_cast
  ring

theorem E_ev (b' : ℂ) (u c : PE) (hu : u.ev (pt k b t2 t3 t4) = (b' + t2 + t3 + t4) / 2)
    (hc : c.ev (pt k b t2 t3 t4) = ph4 b' t2 t3 t4 ^ 2) :
    (E1 u + c).ev (pt k b t2 t3 t4) = es1 (ph1 b' t2 t3 t4) (ph2 b' t2 t3 t4) (ph3 b' t2 t3 t4) (ph4 b' t2 t3 t4) ∧
    (E2 u + c * E1 u).ev (pt k b t2 t3 t4) = es2 (ph1 b' t2 t3 t4) (ph2 b' t2 t3 t4) (ph3 b' t2 t3 t4) (ph4 b' t2 t3 t4) ∧
    (E3 u + c * E2 u).ev (pt k b t2 t3 t4) = es3 (ph1 b' t2 t3 t4) (ph2 b' t2 t3 t4) (ph3 b' t2 t3 t4) (ph4 b' t2 t3 t4) ∧
    (c * E3 u).ev (pt k b t2 t3 t4) = es4 (ph1 b' t2 t3 t4) (ph2 b' t2 t3 t4) (ph3 b' t2 t3 t4) (ph4 b' t2 t3 t4) := by
  have hm : (cubM u).ev (pt k b t2 t3 t4) = ph3 b' t2 t3 t4 * ph2 b' t2 t3 t4 * ph1 b' t2 t3 t4 := by
    rw [cubM_ev, hu]; simp only [ph1, ph2, ph3]; ring
  have hE1 : (E1 u).ev (pt k b t2 t3 t4) = ph1 b' t2 t3 t4 ^ 2 + ph2 b' t2 t3 t4 ^ 2 + ph3 b' t2 t3 t4 ^ 2 := by
    simp only [E1, S1, S2, ev_add', ev_sub', ev_mul', ev_pow', ev_ofNat', ev_vQ1, ev_vQ2, hu]
    simp only [ph1, ph2, ph3]; push_cast; ring
  have hE2 : (E2 u).ev (pt k b t2 t3 t4) = ph1 b' t2 t3 t4 ^ 2 * ph2 b' t2 t3 t4 ^ 2
      + ph1 b' t2 t3 t4 ^ 2 * ph3 b' t2 t3 t4 ^ 2 + ph2 b' t2 t3 t4 ^ 2 * ph3 b' t2 t3 t4 ^ 2 := by
    simp only [E2, S1, S2, ev_add', ev_sub', ev_mul', ev_pow', ev_ofNat', ev_vQ1, ev_vQ2, hu, hm]
    simp only [ph1, ph2, ph3]; push_cast; ring
  have hE3 : (E3 u).ev (pt k b t2 t3 t4) = ph1 b' t2 t3 t4 ^ 2 * ph2 b' t2 t3 t4 ^ 2 * ph3 b' t2 t3 t4 ^ 2 := by
    simp only [E3, ev_pow', hm]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [ev_add', ev_mul', hE1, hE2, hE3, hc, es1, es2, es3, es4]
    try ring

theorem P0_ev (hk : k ≠ 0) : P0.ev (pt k b t2 t3 t4)
    = 2 ^ 24 * k ^ 9 * Pk k (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4) := by
  have hu : uu.ev (pt k b t2 t3 t4) = (b + t2 + t3 + t4) / 2 := by
    simp only [uu, ev_add', ev_vY, ev_vQ1]; ring
  have hc : ((vQ1 - vY) ^ 2).ev (pt k b t2 t3 t4) = ph4 b t2 t3 t4 ^ 2 := by
    simp only [ev_sub', ev_pow', ev_vY, ev_vQ1, ph4]; ring
  obtain ⟨h1, h2, h3, h4⟩ := E_ev k b t2 t3 t4 b uu _ hu hc
  simp only [P0, P24]
  rw [Pe_ev _ hk, h1, h2, h3, h4]
  rfl

theorem P2_ev (hk : k ≠ 0) : P2.ev (pt k b t2 t3 t4)
    = 2 ^ 24 * k ^ 9 * Pk k (ph1 (b + 2) t2 t3 t4) (ph2 (b + 2) t2 t3 t4) (ph3 (b + 2) t2 t3 t4)
        (ph4 (b + 2) t2 t3 t4) := by
  have hu : (vY + 1 + vQ1).ev (pt k b t2 t3 t4) = ((b + 2) + t2 + t3 + t4) / 2 := by
    simp only [ev_add', ev_vY, ev_vQ1, ev_ofNat']; push_cast; ring
  have hc : ((vQ1 - vY - 1) ^ 2).ev (pt k b t2 t3 t4) = ph4 (b + 2) t2 t3 t4 ^ 2 := by
    simp only [ev_sub', ev_pow', ev_vY, ev_vQ1, ev_ofNat', ph4]; push_cast; ring
  obtain ⟨h1, h2, h3, h4⟩ := E_ev k b t2 t3 t4 (b + 2) _ _ hu hc
  simp only [P2, P24]
  rw [Pe_ev _ hk, h1, h2, h3, h4]
  rfl

/-! the linear-factor products, in the factor order of the PE construction -/
noncomputable def N1t : ℂ := (k + b) * (k + 1 + b) * (k + ta1 b t2 t3 t4)
  * ((k + ta2 b t2 t3 t4) * (k + ta3 b t2 t3 t4) * (k + ta4 b t2 t3 t4))
  * ((2 * k - ph1 b t2 t3 t4) * (2 * k - ph2 b t2 t3 t4) * (2 * k - ph3 b t2 t3 t4)) * (2 * k + ph4 b t2 t3 t4)
noncomputable def D1t : ℂ := (k - 2 - b) * (k - 1 - b) * (k - 1 - ta1 b t2 t3 t4)
  * ((k - 1 - ta2 b t2 t3 t4) * (k - 1 - ta3 b t2 t3 t4) * (k - 1 - ta4 b t2 t3 t4))
  * ((2 * k + 1 + ph1 b t2 t3 t4) * (2 * k + 1 + ph2 b t2 t3 t4) * (2 * k + 1 + ph3 b t2 t3 t4))
  * (2 * k + 1 - ph4 b t2 t3 t4)
noncomputable def X3t : ℂ := (k + b) * (k - 2 - b) * (k + ta1 b t2 t3 t4)
  * ((k + ta2 b t2 t3 t4) * (k + ta3 b t2 t3 t4) * (k + ta4 b t2 t3 t4)) * (k - 1 - ta1 b t2 t3 t4)
  * ((k - 1 - ta2 b t2 t3 t4) * (k - 1 - ta3 b t2 t3 t4) * (k - 1 - ta4 b t2 t3 t4))
  * ((k - t2) * (k - t3) * (k - t4)) * ((k + t2) * (k + t3) * (k + t4))
noncomputable def X4t : ℂ := ((2 * k - 1 - ph1 b t2 t3 t4) * (2 * k - 1 - ph2 b t2 t3 t4) * (2 * k - 1 - ph3 b t2 t3 t4))
  * ((2 * k - ph1 b t2 t3 t4) * (2 * k - ph2 b t2 t3 t4) * (2 * k - ph3 b t2 t3 t4))
  * ((2 * k + ph1 b t2 t3 t4) * (2 * k + ph2 b t2 t3 t4) * (2 * k + ph3 b t2 t3 t4))
  * ((2 * k + 1 + ph1 b t2 t3 t4) * (2 * k + 1 + ph2 b t2 t3 t4) * (2 * k + 1 + ph3 b t2 t3 t4))
  * (2 * k - 1 + ph4 b t2 t3 t4) * (2 * k + ph4 b t2 t3 t4) * (2 * k - ph4 b t2 t3 t4) * (2 * k + 1 - ph4 b t2 t3 t4)

section factors
theorem fl1 : (vK + 2 * vY).ev (pt k b t2 t3 t4) = k + b := by
  simp only [ev_add', ev_mul', ev_ofNat', ev_vK, ev_vY]; push_cast; ring
theorem fl2 : (vK + 1 + 2 * vY).ev (pt k b t2 t3 t4) = k + 1 + b := by
  simp only [ev_add', ev_mul', ev_ofNat', ev_vK, ev_vY]; push_cast; ring
theorem fl3 : (vK + vY + vQ1).ev (pt k b t2 t3 t4) = k + ta1 b t2 t3 t4 := by
  simp only [ev_add', ev_vK, ev_vY, ev_vQ1, ta1]; ring
theorem fl4 : (cubP (vK + vY - vQ1)).ev (pt k b t2 t3 t4) = (k + ta2 b t2 t3 t4) * (k + ta3 b t2 t3 t4) * (k + ta4 b t2 t3 t4) := by
  rw [cubP_ev]; simp only [ev_add', ev_sub', ev_vK, ev_vY, ev_vQ1, ta2, ta3, ta4]; ring
theorem fl5 : (cubP (2 * vK - uu)).ev (pt k b t2 t3 t4) = (2 * k - ph1 b t2 t3 t4) * (2 * k - ph2 b t2 t3 t4) * (2 * k - ph3 b t2 t3 t4) := by
  rw [cubP_ev]; simp only [uu, ev_add', ev_sub', ev_mul', ev_ofNat', ev_vK, ev_vY, ev_vQ1, ph1, ph2, ph3]; push_cast; ring
theorem fl6 : (2 * vK - vY + vQ1).ev (pt k b t2 t3 t4) = 2 * k + ph4 b t2 t3 t4 := by
  simp only [ev_add', ev_sub', ev_mul', ev_ofNat', ev_vK, ev_vY, ev_vQ1, ph4]; push_cast; ring
theorem fl7 : (vK - 2 - 2 * vY).ev (pt k b t2 t3 t4) = k - 2 - b := by
  simp only [ev_sub', ev_mul', ev_ofNat', ev_vK, ev_vY]; push_cast; ring
theorem fl8 : (vK - 1 - 2 * vY).ev (pt k b t2 t3 t4) = k - 1 - b := by
  simp only [ev_sub', ev_mul', ev_ofNat', ev_vK, ev_vY]; push_cast; ring
theorem fl9 : (vK - 1 - vY - vQ1).ev (pt k b t2 t3 t4) = k - 1 - ta1 b t2 t3 t4 := by
  simp only [ev_sub', ev_ofNat', ev_vK, ev_vY, ev_vQ1, ta1]; push_cast; ring
theorem fl10 : (cubM (vK - 1 - vY + vQ1)).ev (pt k b t2 t3 t4)
    = (k - 1 - ta2 b t2 t3 t4) * (k - 1 - ta3 b t2 t3 t4) * (k - 1 - ta4 b t2 t3 t4) := by
  rw [cubM_ev]; simp only [ev_add', ev_sub', ev_ofNat', ev_vK, ev_vY, ev_vQ1, ta2, ta3, ta4]; push_cast; ring
theorem fl11 : (cubM (2 * vK + 1 + uu)).ev (pt k b t2 t3 t4)
    = (2 * k + 1 + ph1 b t2 t3 t4) * (2 * k + 1 + ph2 b t2 t3 t4) * (2 * k + 1 + ph3 b t2 t3 t4) := by
  rw [cubM_ev]; simp only [uu, ev_add', ev_mul', ev_ofNat', ev_vK, ev_vY, ev_vQ1, ph1, ph2, ph3]; push_cast; ring
theorem fl12 : (2 * vK + 1 + vY - vQ1).ev (pt k b t2 t3 t4) = 2 * k + 1 - ph4 b t2 t3 t4 := by
  simp only [ev_add', ev_sub', ev_mul', ev_ofNat', ev_vK, ev_vY, ev_vQ1, ph4]; push_cast; ring
theorem fl13 : (vK - 2 - 2 * vY).ev (pt k b t2 t3 t4) = k - 2 - b := fl7 k b t2 t3 t4
theorem fl14 : (cubM vK).ev (pt k b t2 t3 t4) = (k - t2) * (k - t3) * (k - t4) := by rw [cubM_ev, ev_vK]
theorem fl15 : (cubP vK).ev (pt k b t2 t3 t4) = (k + t2) * (k + t3) * (k + t4) := by rw [cubP_ev, ev_vK]
theorem fl16 : (cubP (2 * vK - 1 - uu)).ev (pt k b t2 t3 t4)
    = (2 * k - 1 - ph1 b t2 t3 t4) * (2 * k - 1 - ph2 b t2 t3 t4) * (2 * k - 1 - ph3 b t2 t3 t4) := by
  rw [cubP_ev]; simp only [uu, ev_add', ev_sub', ev_mul', ev_ofNat', ev_vK, ev_vY, ev_vQ1, ph1, ph2, ph3]; push_cast; ring
theorem fl17 : (cubM (2 * vK + uu)).ev (pt k b t2 t3 t4)
    = (2 * k + ph1 b t2 t3 t4) * (2 * k + ph2 b t2 t3 t4) * (2 * k + ph3 b t2 t3 t4) := by
  rw [cubM_ev]; simp only [uu, ev_add', ev_mul', ev_ofNat', ev_vK, ev_vY, ev_vQ1, ph1, ph2, ph3]; push_cast; ring
theorem fl18 : (2 * vK - 1 - vY + vQ1).ev (pt k b t2 t3 t4) = 2 * k - 1 + ph4 b t2 t3 t4 := by
  simp only [ev_add', ev_sub', ev_mul', ev_ofNat', ev_vK, ev_vY, ev_vQ1, ph4]; push_cast; ring
theorem fl19 : (2 * vK + vY - vQ1).ev (pt k b t2 t3 t4) = 2 * k - ph4 b t2 t3 t4 := by
  simp only [ev_add', ev_sub', ev_mul', ev_ofNat', ev_vK, ev_vY, ev_vQ1, ph4]; push_cast; ring

theorem N1_ev : N1.ev (pt k b t2 t3 t4) = N1t k b t2 t3 t4 := by
  simp only [N1, ev_mul']; rw [fl1, fl2, fl3, fl4, fl5, fl6]; rfl
theorem D1_ev : D1.ev (pt k b t2 t3 t4) = D1t k b t2 t3 t4 := by
  simp only [D1, ev_mul']; rw [fl7, fl8, fl9, fl10, fl11, fl12]; rfl
theorem X3_ev : X3.ev (pt k b t2 t3 t4) = X3t k b t2 t3 t4 := by
  simp only [X3, ev_mul']; rw [fl1, fl7, fl3, fl4, fl9, fl10, fl14, fl15]; rfl
theorem X4_ev : X4.ev (pt k b t2 t3 t4) = X4t k b t2 t3 t4 := by
  simp only [X4, ev_mul']; rw [fl16, fl5, fl17, fl11, fl18, fl6, fl19, fl12]; rfl

theorem NC16_ev (N : PE) (n : ℂ) (hN : N.ev (pt k b t2 t3 t4) = 2 * n) : (NC16 N).ev (pt k b t2 t3 t4) = 16 * NC n b t2 t3 t4 := by
  simp only [NC16, ev_add', ev_sub', ev_mul', ev_pow', ev_ofNat', ev_vY, ev_vQ1, ev_vQ2, ev_vQ3, hN]
  simp only [NC]; push_cast; ring
end factors

/-- **cleared certificate identity** (plan step L3 core) in `θ`-coordinates, for any `k ≠ 0`. -/
theorem bracket (hk : k ≠ 0) :
    2 ^ 24 * k ^ 9 * Pk k (ph1 (b + 2) t2 t3 t4) (ph2 (b + 2) t2 t3 t4) (ph3 (b + 2) t2 t3 t4) (ph4 (b + 2) t2 t3 t4)
        * N1t k b t2 t3 t4
      - 2 ^ 24 * k ^ 9 * Pk k (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4) * D1t k b t2 t3 t4
      - 2 ^ 21 * (16 * k ^ 2 - 1) * NC (k + 1 / 2) b t2 t3 t4 * X3t k b t2 t3 t4
      + 2 ^ 20 * k * (2 * k - 1) * NC (k - 1 / 2) b t2 t3 t4 * X4t k b t2 t3 t4 = 0 := by
  have h := ID_zero (pt k b t2 t3 t4)
  have hp : (2 * vK + 1).ev (pt k b t2 t3 t4) = 2 * (k + 1 / 2) := by
    simp only [ev_add', ev_mul', ev_ofNat', ev_vK]; push_cast; ring
  have hm : (2 * vK - 1).ev (pt k b t2 t3 t4) = 2 * (k - 1 / 2) := by
    simp only [ev_sub', ev_mul', ev_ofNat', ev_vK]; push_cast; ring
  simp only [ID, ev_add', ev_sub', ev_mul'] at h
  rw [P2_ev k b t2 t3 t4 hk, P0_ev k b t2 t3 t4 hk, N1_ev, D1_ev, X3_ev, X4_ev,
    NC16_ev k b t2 t3 t4 _ _ hp, NC16_ev k b t2 t3 t4 _ _ hm] at h
  simp only [ev_ofNat', ev_vK] at h
  push_cast at h
  linear_combination h

end pts

end WCU487


/-! wCU (mo-487033, plan steps L2/L3): the certificate identity of the half-lattice series,
`a_k(b+2) - a_k(b) = R_{k+1}(b) - R_k(b)` with `a_k = G_k P(k;φ)`, `R_k = G_k F4(k)`, `k = j+1`. -/

namespace WCU487
noncomputable section

/-- identity wrapper: `ring` treats `L z` as an atom, `ring_nf` normalises `z` inside -/
def L (z : ℂ) : ℂ := z

theorem fA_succL (m : ℕ) (x : ℂ) : fA (m + 1) x = fA m x * (L ((m : ℂ) + 1 + x) * L ((m : ℂ) + 1 - x)) := by
  rw [fA_succ]; rfl

/-- `c_k = C(4k,2k) k^9 / (4k-1)` at `k = j+1`, defined by its ratio recursion (`c_1 = 2`);
the closed form is proved separately -/
def ckc : ℕ → ℂ
  | 0 => 2
  | j + 1 => ckc j * (2 * (4 * ((j : ℂ) + 1) + 1) * (4 * ((j : ℂ) + 1) - 1) * ((j : ℂ) + 1 + 1) ^ 8
      / ((2 * ((j : ℂ) + 1) + 1) * ((j : ℂ) + 1) ^ 9))

/-- the P-free normalised term `G_k` and `a_k = G_k P(k;φ)` at `k = j+1` -/
def Gt (j : ℕ) (b t2 t3 t4 : ℂ) : ℂ := ckc j * Ath j b t2 t3 t4 / Bph (2 * j + 2) b t2 t3 t4
def aT (j : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  Gt j b t2 t3 t4 * Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)

def Y4 (x b t2 t3 t4 : ℂ) : ℂ :=
  L (2 * x - 1 - ph1 b t2 t3 t4) * L (2 * x - ph1 b t2 t3 t4) * L (2 * x + ph1 b t2 t3 t4)
  * (L (2 * x - 1 - ph2 b t2 t3 t4) * L (2 * x - ph2 b t2 t3 t4) * L (2 * x + ph2 b t2 t3 t4))
  * (L (2 * x - 1 - ph3 b t2 t3 t4) * L (2 * x - ph3 b t2 t3 t4) * L (2 * x + ph3 b t2 t3 t4))
  * (L (2 * x - 1 + ph4 b t2 t3 t4) * L (2 * x + ph4 b t2 t3 t4) * L (2 * x - ph4 b t2 t3 t4))
def LAx (x b t2 t3 t4 : ℂ) : ℂ :=
  L (x - 2 - b) * L (x - 1 - b) * L (x - 1 - ta1 b t2 t3 t4) * L (x - 1 - ta2 b t2 t3 t4)
    * L (x - 1 - ta3 b t2 t3 t4) * L (x - 1 - ta4 b t2 t3 t4)
def RBx (x b t2 t3 t4 : ℂ) : ℂ :=
  L (2 * x + 1 + ph1 b t2 t3 t4) * L (2 * x + 1 + ph2 b t2 t3 t4) * L (2 * x + 1 + ph3 b t2 t3 t4)
    * L (2 * x + 1 - ph4 b t2 t3 t4)
/-- `F4(k) = ρ_C(k - 1/2) / P(k;φ)` with the `P_C` factor cancelled -/
def F4 (x b t2 t3 t4 : ℂ) : ℂ :=
  (2 * x - 1) * NC (x - 1 / 2) b t2 t3 t4 * Y4 x b t2 t3 t4 / (16 * x ^ 8 * LAx x b t2 t3 t4)
def Rt (j : ℕ) (b t2 t3 t4 : ℂ) : ℂ := Gt j b t2 t3 t4 * F4 ((j : ℂ) + 1) b t2 t3 t4

/-- the factors `∏_ξ L(k+ξ) L(k-ξ)` from `Ath (j+1) / Ath j` -/
def PthA (j : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  (L ((j : ℂ) + 1 + b) * L ((j : ℂ) + 1 - b)) * (L ((j : ℂ) + 1 + t2) * L ((j : ℂ) + 1 - t2))
  * (L ((j : ℂ) + 1 + t3) * L ((j : ℂ) + 1 - t3)) * (L ((j : ℂ) + 1 + t4) * L ((j : ℂ) + 1 - t4))
  * (L ((j : ℂ) + 1 + ta1 b t2 t3 t4) * L ((j : ℂ) + 1 - ta1 b t2 t3 t4))
  * (L ((j : ℂ) + 1 + ta2 b t2 t3 t4) * L ((j : ℂ) + 1 - ta2 b t2 t3 t4))
  * (L ((j : ℂ) + 1 + ta3 b t2 t3 t4) * L ((j : ℂ) + 1 - ta3 b t2 t3 t4))
  * (L ((j : ℂ) + 1 + ta4 b t2 t3 t4) * L ((j : ℂ) + 1 - ta4 b t2 t3 t4))

theorem Ath_succ (j : ℕ) (b t2 t3 t4 : ℂ) : Ath (j + 1) b t2 t3 t4 = Ath j b t2 t3 t4 * PthA j b t2 t3 t4 := by
  simp only [Ath, PthA, fA_succL]; ring

/-- one φ-block of `Bph (n+2) / Bph n` -/
def qB (n : ℕ) (p : ℂ) : ℂ :=
  (L ((n : ℂ) + 1 + p) * L ((n : ℂ) + 1 - p)) * (L (((n + 1 : ℕ) : ℂ) + 1 + p) * L (((n + 1 : ℕ) : ℂ) + 1 - p))

def PphB (j : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  qB (2 * j + 2) (ph1 b t2 t3 t4) * qB (2 * j + 2) (ph2 b t2 t3 t4) * qB (2 * j + 2) (ph3 b t2 t3 t4)
    * qB (2 * j + 2) (ph4 b t2 t3 t4)

theorem fA_succ2 (n : ℕ) (p : ℂ) : fA (n + 1 + 1) p = fA n p * qB n p := by
  rw [fA_succL, fA_succL]; simp only [qB]; ring

theorem Bph_succ (j : ℕ) (b t2 t3 t4 : ℂ) :
    Bph (2 * (j + 1) + 2) b t2 t3 t4 = Bph (2 * j + 2) b t2 t3 t4 * PphB j b t2 t3 t4 := by
  rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 1 + 1 by ring]
  simp only [Bph, PphB, fA_succ2]; ring

/-! `L`-wrapped copies (definitionally equal) of the plain products, so that `ring_nf` sees atoms -/
def N1L (k b t2 t3 t4 : ℂ) : ℂ := L (k + b) * L (k + 1 + b) * L (k + ta1 b t2 t3 t4)
  * (L (k + ta2 b t2 t3 t4) * L (k + ta3 b t2 t3 t4) * L (k + ta4 b t2 t3 t4))
  * (L (2 * k - ph1 b t2 t3 t4) * L (2 * k - ph2 b t2 t3 t4) * L (2 * k - ph3 b t2 t3 t4)) * L (2 * k + ph4 b t2 t3 t4)
def D1L (k b t2 t3 t4 : ℂ) : ℂ := L (k - 2 - b) * L (k - 1 - b) * L (k - 1 - ta1 b t2 t3 t4)
  * (L (k - 1 - ta2 b t2 t3 t4) * L (k - 1 - ta3 b t2 t3 t4) * L (k - 1 - ta4 b t2 t3 t4))
  * (L (2 * k + 1 + ph1 b t2 t3 t4) * L (2 * k + 1 + ph2 b t2 t3 t4) * L (2 * k + 1 + ph3 b t2 t3 t4))
  * L (2 * k + 1 - ph4 b t2 t3 t4)
def X3L (k b t2 t3 t4 : ℂ) : ℂ := L (k + b) * L (k - 2 - b) * L (k + ta1 b t2 t3 t4)
  * (L (k + ta2 b t2 t3 t4) * L (k + ta3 b t2 t3 t4) * L (k + ta4 b t2 t3 t4)) * L (k - 1 - ta1 b t2 t3 t4)
  * (L (k - 1 - ta2 b t2 t3 t4) * L (k - 1 - ta3 b t2 t3 t4) * L (k - 1 - ta4 b t2 t3 t4))
  * (L (k - t2) * L (k - t3) * L (k - t4)) * (L (k + t2) * L (k + t3) * L (k + t4))
def X4L (k b t2 t3 t4 : ℂ) : ℂ :=
  (L (2 * k - 1 - ph1 b t2 t3 t4) * L (2 * k - 1 - ph2 b t2 t3 t4) * L (2 * k - 1 - ph3 b t2 t3 t4))
  * (L (2 * k - ph1 b t2 t3 t4) * L (2 * k - ph2 b t2 t3 t4) * L (2 * k - ph3 b t2 t3 t4))
  * (L (2 * k + ph1 b t2 t3 t4) * L (2 * k + ph2 b t2 t3 t4) * L (2 * k + ph3 b t2 t3 t4))
  * (L (2 * k + 1 + ph1 b t2 t3 t4) * L (2 * k + 1 + ph2 b t2 t3 t4) * L (2 * k + 1 + ph3 b t2 t3 t4))
  * L (2 * k - 1 + ph4 b t2 t3 t4) * L (2 * k + ph4 b t2 t3 t4) * L (2 * k - ph4 b t2 t3 t4)
  * L (2 * k + 1 - ph4 b t2 t3 t4)
def RAL (m : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  L ((m : ℂ) + 1 + b) * L ((m : ℂ) + 2 + b) * L ((m : ℂ) + 1 + ta1 b t2 t3 t4) * L ((m : ℂ) + 1 + ta2 b t2 t3 t4)
    * L ((m : ℂ) + 1 + ta3 b t2 t3 t4) * L ((m : ℂ) + 1 + ta4 b t2 t3 t4)
def LAL (m : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  L ((m : ℂ) - 1 - b) * L ((m : ℂ) - b) * L ((m : ℂ) - ta1 b t2 t3 t4) * L ((m : ℂ) - ta2 b t2 t3 t4)
    * L ((m : ℂ) - ta3 b t2 t3 t4) * L ((m : ℂ) - ta4 b t2 t3 t4)
def LBL (n : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  L ((n : ℂ) - ph1 b t2 t3 t4) * L ((n : ℂ) - ph2 b t2 t3 t4) * L ((n : ℂ) - ph3 b t2 t3 t4)
    * L ((n : ℂ) + ph4 b t2 t3 t4)
def RBL (n : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  L ((n : ℂ) + 1 + ph1 b t2 t3 t4) * L ((n : ℂ) + 1 + ph2 b t2 t3 t4) * L ((n : ℂ) + 1 + ph3 b t2 t3 t4)
    * L ((n : ℂ) + 1 - ph4 b t2 t3 t4)

section rels
variable (j : ℕ) (b t2 t3 t4 : ℂ)

theorem rel_N1 : N1t ((j : ℂ) + 1) b t2 t3 t4 = RA j b t2 t3 t4 * LB (2 * j + 2) b t2 t3 t4 := by
  show N1L ((j : ℂ) + 1) b t2 t3 t4 = RAL j b t2 t3 t4 * LBL (2 * j + 2) b t2 t3 t4
  simp only [N1L, RAL, LBL]; push_cast; ring_nf

theorem rel_D1 : D1t ((j : ℂ) + 1) b t2 t3 t4 = LA j b t2 t3 t4 * RB (2 * j + 2) b t2 t3 t4 := by
  show D1L ((j : ℂ) + 1) b t2 t3 t4 = LAL j b t2 t3 t4 * RBL (2 * j + 2) b t2 t3 t4
  simp only [D1L, LAL, RBL]; push_cast; ring_nf

theorem rel_LAx : LAx ((j : ℂ) + 1) b t2 t3 t4 = LA j b t2 t3 t4 := by
  show _ = LAL j b t2 t3 t4
  simp only [LAx, LAL]; ring_nf

theorem rel_X4 : X4t ((j : ℂ) + 1) b t2 t3 t4 = Y4 ((j : ℂ) + 1) b t2 t3 t4 * RB (2 * j + 2) b t2 t3 t4 := by
  show X4L ((j : ℂ) + 1) b t2 t3 t4 = _ * RBL (2 * j + 2) b t2 t3 t4
  simp only [X4L, Y4, RBL]; push_cast; ring_nf

theorem rel_reg : PthA j b t2 t3 t4 * Y4 ((j : ℂ) + 1 + 1) b t2 t3 t4 * D1t ((j : ℂ) + 1) b t2 t3 t4
    = X3t ((j : ℂ) + 1) b t2 t3 t4 * LAx ((j : ℂ) + 1 + 1) b t2 t3 t4 * PphB j b t2 t3 t4 := by
  show _ * _ * D1L ((j : ℂ) + 1) b t2 t3 t4 = X3L ((j : ℂ) + 1) b t2 t3 t4 * _ * _
  simp only [PthA, Y4, D1L, X3L, LAx, PphB, qB]; push_cast; ring_nf

end rels

/-- **the certificate identity** (Shalev's ρ_C at half-integers), off the polar set -/
theorem cert_step (j : ℕ) (b t2 t3 t4 : ℂ)
    (hB : Bph (2 * j + 2) b t2 t3 t4 ≠ 0) (hB2 : Bph (2 * j + 2) (b + 2) t2 t3 t4 ≠ 0)
    (hB' : Bph (2 * (j + 1) + 2) b t2 t3 t4 ≠ 0)
    (hLA : LA j b t2 t3 t4 ≠ 0) (hLA' : LAx ((j : ℂ) + 1 + 1) b t2 t3 t4 ≠ 0) (hRB : RB (2 * j + 2) b t2 t3 t4 ≠ 0) :
    aT j (b + 2) t2 t3 t4 - aT j b t2 t3 t4 = Rt (j + 1) b t2 t3 t4 - Rt j b t2 t3 t4 := by
  have hx0 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have h2x : (2 * ((j : ℂ) + 1) + 1) ≠ 0 := by
    have : (2 * ((j : ℝ) + 1) + 1) ≠ 0 := by positivity
    exact_mod_cast this
  have hx1 : ((j : ℂ) + 1 + 1) ≠ 0 := by
    have : ((j : ℝ) + 1 + 1) ≠ 0 := by positivity
    exact_mod_cast this
  have hPph : PphB j b t2 t3 t4 ≠ 0 := by
    intro h; rw [Bph_succ, h, mul_zero] at hB'; exact hB' rfl
  have hD1ne : D1t ((j : ℂ) + 1) b t2 t3 t4 ≠ 0 := by rw [rel_D1]; exact mul_ne_zero hLA hRB
  have hbr := bracket ((j : ℂ) + 1) b t2 t3 t4 hx0
  have hPk : Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)
      = (2 ^ 24 * ((j : ℂ) + 1) ^ 9 * Pk ((j : ℂ) + 1) (ph1 (b + 2) t2 t3 t4) (ph2 (b + 2) t2 t3 t4)
            (ph3 (b + 2) t2 t3 t4) (ph4 (b + 2) t2 t3 t4) * N1t ((j : ℂ) + 1) b t2 t3 t4
          - 2 ^ 21 * (16 * ((j : ℂ) + 1) ^ 2 - 1) * NC ((j : ℂ) + 1 + 1 / 2) b t2 t3 t4 * X3t ((j : ℂ) + 1) b t2 t3 t4
          + 2 ^ 20 * ((j : ℂ) + 1) * (2 * ((j : ℂ) + 1) - 1) * NC ((j : ℂ) + 1 - 1 / 2) b t2 t3 t4
              * X4t ((j : ℂ) + 1) b t2 t3 t4)
        / (2 ^ 24 * ((j : ℂ) + 1) ^ 9 * D1t ((j : ℂ) + 1) b t2 t3 t4) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 9 hx0)) hD1ne)]
    linear_combination (-1 : ℂ) * hbr
  have hX3 : X3t ((j : ℂ) + 1) b t2 t3 t4 = PthA j b t2 t3 t4 * Y4 ((j : ℂ) + 1 + 1) b t2 t3 t4
      * D1t ((j : ℂ) + 1) b t2 t3 t4 / (LAx ((j : ℂ) + 1 + 1) b t2 t3 t4 * PphB j b t2 t3 t4) := by
    rw [eq_div_iff (mul_ne_zero hLA' hPph), rel_reg]; ring
  have hAs := Ath_shift j b t2 t3 t4
  have hBs := Bph_shift (2 * j + 2) b t2 t3 t4
  have hLB : LB (2 * j + 2) b t2 t3 t4 ≠ 0 := by
    intro h; rw [h, mul_zero] at hBs; exact mul_ne_zero hB hRB hBs.symm
  have hA2 : Ath j (b + 2) t2 t3 t4 = Ath j b t2 t3 t4 * RA j b t2 t3 t4 / LA j b t2 t3 t4 := by
    rw [eq_div_iff hLA]; exact hAs
  have hB2' : Bph (2 * j + 2) (b + 2) t2 t3 t4 = Bph (2 * j + 2) b t2 t3 t4 * RB (2 * j + 2) b t2 t3 t4
      / LB (2 * j + 2) b t2 t3 t4 := by
    rw [eq_div_iff hLB]; exact hBs
  have hc : ((j + 1 : ℕ) : ℂ) + 1 = (j : ℂ) + 1 + 1 := by push_cast; ring
  simp only [aT, Rt, Gt, F4]
  rw [hc, Ath_succ, Bph_succ, hA2, hB2', hPk, hX3, rel_N1, rel_X4, rel_D1, rel_LAx]
  rw [show (j : ℂ) + 1 + 1 - 1 / 2 = (j : ℂ) + 1 + 1 / 2 by ring]
  simp only [ckc]
  have h3 : (3 + (j : ℂ) * 2) ≠ 0 := by
    have : (3 + (j : ℝ) * 2) ≠ 0 := by positivity
    exact_mod_cast this
  have h3' : (2 * (j : ℂ) + 3) ≠ 0 := by
    have : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
    exact_mod_cast this
  field_simp
  ring_nf
  field_simp
  ring

end
end WCU487


/-! wCU (mo-487033, plan step S5): uniform bounds for the normalised terms on the strip `|Re b| ≤ 11/10`,
`t2, t3, t4` real with `|t_i| ≤ 1/30` (Shalev's Lemma 'pair' argument, cumulative pairing). -/

namespace WCU487
noncomputable section
open Finset

/-- `∏_{l=1}^{m} (a+l+x)(a+l-x)` -/
def qqs (x : ℂ) (a m : ℕ) : ℂ := ∏ l ∈ range m, (((a : ℂ) + l + 1 + x) * ((a : ℂ) + l + 1 - x))

theorem qq_eq_qqs (x : ℂ) (m : ℕ) : qq x m = qqs x 0 m := by
  simp only [qq, Q, qqs, ← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  push_cast; ring

theorem qq_add (x : ℂ) (a m : ℕ) : qq x (a + m) = qq x a * qqs x a m := by
  rw [qq_eq_qqs, qq_eq_qqs, qqs, qqs, prod_range_add]
  congr 1
  refine prod_congr rfl fun l _ => ?_
  push_cast; ring

theorem qqs_neg (x : ℂ) (a m : ℕ) : qqs (-x) a m = qqs x a m := by
  simp only [qqs]; exact prod_congr rfl fun l _ => by ring

theorem qqs_succ (x : ℂ) (a m : ℕ) :
    qqs x a (m + 1) = qqs x a m * (((a : ℂ) + m + 1 + x) * ((a : ℂ) + m + 1 - x)) := prod_range_succ _ _

/-- comparison of moduli with equal imaginary parts -/
theorem norm_le_of_im {z w : ℂ} (h : z.im = w.im) (hr : |z.re| ≤ |w.re|) : ‖z‖ ≤ ‖w‖ := by
  have h1 : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, h]
    have := mul_self_le_mul_self (abs_nonneg z.re) hr
    rw [abs_mul_abs_self, abs_mul_abs_self] at this
    linarith
  nlinarith [norm_nonneg z, norm_nonneg w]

theorem norm_le_two_of_im {z w : ℂ} (h : z.im = 2 * w.im) (hr : |z.re| ≤ 2 * |w.re|) : ‖z‖ ≤ 2 * ‖w‖ := by
  have := norm_le_of_im (z := z) (w := 2 * w) (by simp [h]) (by simpa [abs_mul] using hr)
  simpa [norm_mul] using this

/-- a lower bound by the real part -/
theorem re_le_norm' (z : ℂ) : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z

/-- the strip hypotheses -/
structure Strip (b t2 t3 t4 : ℂ) : Prop where
  hs : |b.re| ≤ 11 / 10
  h2 : t2.im = 0
  h3 : t3.im = 0
  h4 : t4.im = 0
  r2 : |t2.re| ≤ 1 / 30
  r3 : |t3.re| ≤ 1 / 30
  r4 : |t4.re| ≤ 1 / 30

section strip
variable {b t2 t3 t4 : ℂ} (S : Strip b t2 t3 t4)
include S

/-- the pairing factor: `|l ± τ| ≤ |l+1 ± φ|` when `τ, φ ∈ b/2 + [-1/20, 1/20]` -/
theorem pair1 (l : ℕ) {u v : ℂ} (hu : u.im = b.im / 2) (hv : v.im = b.im / 2)
    (hu' : |u.re - b.re / 2| ≤ 1 / 20) (hv' : |v.re - b.re / 2| ≤ 1 / 20) :
    ‖(((0 : ℕ) : ℂ) + l + 1 + u) * (((0 : ℕ) : ℂ) + l + 1 - u)‖
      ≤ ‖(((1 : ℕ) : ℂ) + l + 1 + v) * (((1 : ℕ) : ℂ) + l + 1 - v)‖ := by
  have hs := S.hs
  rw [norm_mul, norm_mul]
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  apply mul_le_mul _ _ (norm_nonneg _) (norm_nonneg _)
  · apply norm_le_of_im
    · simp [hu, hv]
    · simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      push_cast
      rw [abs_le] at hu' hv' hs
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · apply norm_le_of_im
    · simp [hu, hv]
    · simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
      push_cast
      rw [abs_le] at hu' hv' hs
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- `|l ± b| ≤ 2 |j+1+l ± φ|` when `φ ∈ b/2 + [-1/20, 1/20]` -/
theorem pair2 (j l : ℕ) {v : ℂ} (hv : v.im = b.im / 2) (hv' : |v.re - b.re / 2| ≤ 1 / 20) :
    ‖(((0 : ℕ) : ℂ) + l + 1 + b) * (((0 : ℕ) : ℂ) + l + 1 - b)‖
      ≤ 4 * ‖((((j + 1 : ℕ)) : ℂ) + l + 1 + v) * ((((j + 1 : ℕ)) : ℂ) + l + 1 - v)‖ := by
  have hs := S.hs
  rw [norm_mul, norm_mul, show (4 : ℝ) * (‖_‖ * ‖_‖) = (2 * ‖((((j + 1 : ℕ)) : ℂ) + l + 1 + v)‖)
      * (2 * ‖((((j + 1 : ℕ)) : ℂ) + l + 1 - v)‖) by ring]
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · apply norm_le_two_of_im
    · simp [hv]; ring
    · simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
      push_cast
      rw [abs_le] at hv' hs
      rw [abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) + 1 + l + 1 + v.re by linarith), abs_le]
      constructor <;> linarith
  · apply norm_le_two_of_im
    · simp [hv]; ring
    · simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
      push_cast
      rw [abs_le] at hv' hs
      rw [abs_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) + 1 + l + 1 - v.re by linarith), abs_le]
      constructor <;> linarith

end strip


/-- generic product comparison -/
theorem norm_qqs_le (u v : ℂ) (a a' j : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hfac : ∀ l : ℕ, l < j → ‖((a : ℂ) + l + 1 + u) * ((a : ℂ) + l + 1 - u)‖
      ≤ c * ‖((a' : ℂ) + l + 1 + v) * ((a' : ℂ) + l + 1 - v)‖) :
    ‖qqs u a j‖ ≤ c ^ j * ‖qqs v a' j‖ := by
  rw [qqs, qqs, norm_prod, norm_prod, show c ^ j = ∏ _l ∈ range j, c by simp, ← prod_mul_distrib]
  exact prod_le_prod (fun l _ => norm_nonneg _) (fun l hl => hfac l (mem_range.mp hl))

theorem norm_qqs_ge (v : ℂ) (a j : ℕ) (f : ℕ → ℝ) (hf0 : ∀ l, 0 ≤ f l)
    (hfac : ∀ l : ℕ, l < j → f l ≤ ‖((a : ℂ) + l + 1 + v) * ((a : ℂ) + l + 1 - v)‖) :
    ∏ l ∈ range j, f l ≤ ‖qqs v a j‖ := by
  rw [qqs, norm_prod]
  exact prod_le_prod (fun l _ => hf0 l) (fun l hl => hfac l (mem_range.mp hl))

/-- a factor with `|Re v| ≤ 3/5` is at least `(a+l+2/5)^2` -/
theorem fac_ge (v : ℂ) (a l : ℕ) (hv : |v.re| ≤ 3 / 5) :
    ((a : ℝ) + l + 2 / 5) ^ 2 ≤ ‖((a : ℂ) + l + 1 + v) * ((a : ℂ) + l + 1 - v)‖ := by
  rw [norm_mul, sq]
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rw [abs_le] at hv
  apply mul_le_mul _ _ (by positivity) (norm_nonneg _)
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    exact le_trans (by linarith) (le_abs_self _)
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    exact le_trans (by linarith) (le_abs_self _)

/-- a real small `t`: `|(l+1)^2 - t^2| ≤ (l+1)^2` -/
theorem fac_real_le (t : ℂ) (ht : t.im = 0) (ht' : |t.re| ≤ 1 / 30) (l : ℕ) :
    ‖(((0 : ℕ) : ℂ) + l + 1 + t) * (((0 : ℕ) : ℂ) + l + 1 - t)‖ ≤ 1 * ((l : ℝ) + 1) ^ 2 := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, t = r := ⟨t.re, Complex.ext (by simp) (by simp [ht])⟩
  simp only [Complex.ofReal_re] at ht'
  have e : (((0 : ℕ) : ℂ) + l + 1 + r) * (((0 : ℕ) : ℂ) + l + 1 - r) = ((((l : ℝ) + 1) ^ 2 - r ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, one_mul]
  rw [abs_le] at ht'
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

end
end WCU487


namespace WCU487
noncomputable section
open Finset

/-- `∏_i qq(φ_i, n)` (so that `Bph n = (∏ φ) * DQ n`) -/
def DQ (n : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  qq (ph1 b t2 t3 t4) n * qq (ph2 b t2 t3 t4) n * qq (ph3 b t2 t3 t4) n * qq (ph4 b t2 t3 t4) n

theorem qq_split (p : ℂ) (j : ℕ) : qq p (2 * j + 2) = qq p 1 * qqs p 1 j * qqs p (j + 1) (j + 1) := by
  rw [show 2 * j + 2 = (1 + j) + (j + 1) by ring, qq_add, qq_add, show 1 + j = j + 1 from Nat.add_comm 1 j]

theorem qq_one (p : ℂ) : qq p 1 = qqs p 0 1 := qq_eq_qqs p 1

section strip2
variable {b t2 t3 t4 : ℂ} (S : Strip b t2 t3 t4)
include S

theorem S_ta1 : (ta1 b t2 t3 t4).im = b.im / 2 ∧ |(ta1 b t2 t3 t4).re - b.re / 2| ≤ 1 / 20 := by
  have h2 := S.r2; have h3 := S.r3; have h4 := S.r4
  refine ⟨by simp [ta1, S.h2, S.h3, S.h4], ?_⟩
  simp only [ta1, Complex.div_ofNat_re, Complex.add_re]
  rw [abs_le] at *; constructor <;> linarith
theorem S_ta2 : (ta2 b t2 t3 t4).im = b.im / 2 ∧ |(ta2 b t2 t3 t4).re - b.re / 2| ≤ 1 / 20 := by
  have h2 := S.r2; have h3 := S.r3; have h4 := S.r4
  refine ⟨by simp [ta2, S.h2, S.h3, S.h4], ?_⟩
  simp only [ta2, Complex.div_ofNat_re, Complex.sub_re, Complex.add_re]
  rw [abs_le] at *; constructor <;> linarith
theorem S_ta3 : (ta3 b t2 t3 t4).im = b.im / 2 ∧ |(ta3 b t2 t3 t4).re - b.re / 2| ≤ 1 / 20 := by
  have h2 := S.r2; have h3 := S.r3; have h4 := S.r4
  refine ⟨by simp [ta3, S.h2, S.h3, S.h4], ?_⟩
  simp only [ta3, Complex.div_ofNat_re, Complex.sub_re, Complex.add_re]
  rw [abs_le] at *; constructor <;> linarith
theorem S_ta4 : (ta4 b t2 t3 t4).im = b.im / 2 ∧ |(ta4 b t2 t3 t4).re - b.re / 2| ≤ 1 / 20 := by
  have h2 := S.r2; have h3 := S.r3; have h4 := S.r4
  refine ⟨by simp [ta4, S.h2, S.h3, S.h4], ?_⟩
  simp only [ta4, Complex.div_ofNat_re, Complex.sub_re, Complex.add_re]
  rw [abs_le] at *; constructor <;> linarith
theorem S_ph1 : (ph1 b t2 t3 t4).im = b.im / 2 ∧ |(ph1 b t2 t3 t4).re - b.re / 2| ≤ 1 / 20 := by
  have h2 := S.r2; have h3 := S.r3; have h4 := S.r4
  refine ⟨by simp [ph1, S.h2, S.h3, S.h4], ?_⟩
  simp only [ph1, Complex.div_ofNat_re, Complex.sub_re, Complex.add_re]
  rw [abs_le] at *; constructor <;> linarith
theorem S_ph2 : (ph2 b t2 t3 t4).im = b.im / 2 ∧ |(ph2 b t2 t3 t4).re - b.re / 2| ≤ 1 / 20 := by
  have h2 := S.r2; have h3 := S.r3; have h4 := S.r4
  refine ⟨by simp [ph2, S.h2, S.h3, S.h4], ?_⟩
  simp only [ph2, Complex.div_ofNat_re, Complex.sub_re, Complex.add_re]
  rw [abs_le] at *; constructor <;> linarith
theorem S_ph3 : (ph3 b t2 t3 t4).im = b.im / 2 ∧ |(ph3 b t2 t3 t4).re - b.re / 2| ≤ 1 / 20 := by
  have h2 := S.r2; have h3 := S.r3; have h4 := S.r4
  refine ⟨by simp [ph3, S.h2, S.h3, S.h4], ?_⟩
  simp only [ph3, Complex.div_ofNat_re, Complex.sub_re, Complex.add_re]
  rw [abs_le] at *; constructor <;> linarith
theorem S_ph4 : (-ph4 b t2 t3 t4).im = b.im / 2 ∧ |(-ph4 b t2 t3 t4).re - b.re / 2| ≤ 1 / 20 := by
  have h2 := S.r2; have h3 := S.r3; have h4 := S.r4
  refine ⟨by simp [ph4, S.h2, S.h3, S.h4]; ring, ?_⟩
  simp only [ph4, Complex.neg_re, Complex.div_ofNat_re, Complex.sub_re, Complex.add_re]
  rw [abs_le] at *; constructor <;> linarith

theorem re_small {v : ℂ} (h : |v.re - b.re / 2| ≤ 1 / 20) : |v.re| ≤ 3 / 5 := by
  have hs := S.hs; rw [abs_le] at *; constructor <;> linarith

set_option maxHeartbeats 4000000 in
/-- **uniform bound** for `Ath j / DQ (2j+2)` on the strip (Shalev's pairing), multiplicative form -/
theorem Ath_DQ_le (j : ℕ) :
    ‖Ath j b t2 t3 t4‖ * ((4 / 25) ^ 4 * (∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) ^ 2) ^ 3)
      ≤ ‖b * t2 * t3 * t4 * ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4‖
        * (4 ^ j * (∏ l ∈ range j, ((l : ℝ) + 1) ^ 2) ^ 3) * ‖DQ (2 * j + 2) b t2 t3 t4‖ := by
  obtain ⟨i1, r1⟩ := S_ta1 S; obtain ⟨i2, r2⟩ := S_ta2 S; obtain ⟨i3, r3⟩ := S_ta3 S
  obtain ⟨i4, r4⟩ := S_ta4 S
  obtain ⟨j1, s1⟩ := S_ph1 S; obtain ⟨j2, s2⟩ := S_ph2 S; obtain ⟨j3, s3⟩ := S_ph3 S
  obtain ⟨j4, s4⟩ := S_ph4 S
  have hT1 : ‖qq (ta1 b t2 t3 t4) j‖ ≤ ‖qqs (ph1 b t2 t3 t4) 1 j‖ := by
    rw [qq_eq_qqs]
    simpa using norm_qqs_le _ _ 0 1 j 1 zero_le_one (fun l _ => by simpa using pair1 S l i1 j1 r1 s1)
  have hT2 : ‖qq (ta2 b t2 t3 t4) j‖ ≤ ‖qqs (ph2 b t2 t3 t4) 1 j‖ := by
    rw [qq_eq_qqs]
    simpa using norm_qqs_le _ _ 0 1 j 1 zero_le_one (fun l _ => by simpa using pair1 S l i2 j2 r2 s2)
  have hT3 : ‖qq (ta3 b t2 t3 t4) j‖ ≤ ‖qqs (ph3 b t2 t3 t4) 1 j‖ := by
    rw [qq_eq_qqs]
    simpa using norm_qqs_le _ _ 0 1 j 1 zero_le_one (fun l _ => by simpa using pair1 S l i3 j3 r3 s3)
  have hT4 : ‖qq (ta4 b t2 t3 t4) j‖ ≤ ‖qqs (ph4 b t2 t3 t4) 1 j‖ := by
    rw [qq_eq_qqs, ← qqs_neg (ph4 b t2 t3 t4)]
    simpa using norm_qqs_le _ _ 0 1 j 1 zero_le_one (fun l _ => by simpa using pair1 S l i4 j4 r4 s4)
  have hB1 : ‖qq b j‖ ≤ 4 ^ j * ‖qqs (ph1 b t2 t3 t4) (j + 1) j‖ := by
    rw [qq_eq_qqs]; exact norm_qqs_le _ _ 0 (j + 1) j 4 (by norm_num) (fun l _ => pair2 S j l j1 s1)
  have hR (t : ℂ) (ht : t.im = 0) (ht' : |t.re| ≤ 1 / 30) : ‖qq t j‖ ≤ ∏ l ∈ range j, ((l : ℝ) + 1) ^ 2 := by
    rw [qq_eq_qqs, qqs, norm_prod]
    exact prod_le_prod (fun l _ => norm_nonneg _) (fun l _ => by simpa using fac_real_le t ht ht' l)
  have h2 := hR t2 S.h2 S.r2
  have h3 := hR t3 S.h3 S.r3
  have h4 := hR t4 S.h4 S.r4
  have hq1 (p : ℂ) (hp : |p.re| ≤ 3 / 5) : 4 / 25 ≤ ‖qq p 1‖ := by
    rw [qq_one, qqs, prod_range_one]
    have := fac_ge p 0 0 hp; norm_num at this ⊢; linarith
  have hU (p : ℂ) (hp : |p.re| ≤ 3 / 5) :
      ∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) ^ 2 ≤ ‖qqs p (j + 1) (j + 1)‖ :=
    norm_qqs_ge p (j + 1) (j + 1) _ (fun l => by positivity) (fun l _ => by
      have := fac_ge p (j + 1) l hp
      push_cast at this ⊢
      have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith [this])
  have hL1 : 1 ≤ ‖((((j + 1 : ℕ)) : ℂ) + j + 1 + ph1 b t2 t3 t4)
      * ((((j + 1 : ℕ)) : ℂ) + j + 1 - ph1 b t2 t3 t4)‖ := by
    have := fac_ge (ph1 b t2 t3 t4) (j + 1) j (re_small S s1)
    push_cast at this ⊢
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have e1 := re_small S s1
  have e2 := re_small S s2
  have e3 := re_small S s3
  have e4 : |(ph4 b t2 t3 t4).re| ≤ 3 / 5 := by
    have := re_small S s4; simpa using this
  have hD : ‖DQ (2 * j + 2) b t2 t3 t4‖ = (‖qq (ph1 b t2 t3 t4) 1‖ * ‖qq (ph2 b t2 t3 t4) 1‖
      * ‖qq (ph3 b t2 t3 t4) 1‖ * ‖qq (ph4 b t2 t3 t4) 1‖) * (‖qqs (ph1 b t2 t3 t4) 1 j‖
      * ‖qqs (ph2 b t2 t3 t4) 1 j‖ * ‖qqs (ph3 b t2 t3 t4) 1 j‖ * ‖qqs (ph4 b t2 t3 t4) 1 j‖)
      * ‖qqs (ph1 b t2 t3 t4) (j + 1) j‖
      * ‖((((j + 1 : ℕ)) : ℂ) + j + 1 + ph1 b t2 t3 t4) * ((((j + 1 : ℕ)) : ℂ) + j + 1 - ph1 b t2 t3 t4)‖
      * (‖qqs (ph2 b t2 t3 t4) (j + 1) (j + 1)‖ * ‖qqs (ph3 b t2 t3 t4) (j + 1) (j + 1)‖
        * ‖qqs (ph4 b t2 t3 t4) (j + 1) (j + 1)‖) := by
    simp only [DQ, qq_split, qqs_succ _ (j + 1) j, norm_mul]; ring
  have hAth : ‖Ath j b t2 t3 t4‖ = ‖b * t2 * t3 * t4 * ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4
      * ta4 b t2 t3 t4‖ * (‖qq b j‖ * ‖qq t2 j‖ * ‖qq t3 j‖ * ‖qq t4 j‖ * ‖qq (ta1 b t2 t3 t4) j‖
        * ‖qq (ta2 b t2 t3 t4) j‖ * ‖qq (ta3 b t2 t3 t4) j‖ * ‖qq (ta4 b t2 t3 t4) j‖) := by
    simp only [Ath, fA, norm_mul]; ring
  rw [hAth, hD]
  have q1 := hq1 _ e1
  have q2 := hq1 _ e2
  have q3 := hq1 _ e3
  have q4 := hq1 _ e4
  have u2 := hU _ e2
  have u3 := hU _ e3
  have u4 := hU _ e4
  have hFj : (0 : ℝ) ≤ ∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) ^ 2 := by positivity
  have hnum : ‖qq b j‖ * ‖qq t2 j‖ * ‖qq t3 j‖ * ‖qq t4 j‖ * ‖qq (ta1 b t2 t3 t4) j‖ * ‖qq (ta2 b t2 t3 t4) j‖
        * ‖qq (ta3 b t2 t3 t4) j‖ * ‖qq (ta4 b t2 t3 t4) j‖
      ≤ (4 ^ j * ‖qqs (ph1 b t2 t3 t4) (j + 1) j‖) * (∏ l ∈ range j, ((l : ℝ) + 1) ^ 2)
        * (∏ l ∈ range j, ((l : ℝ) + 1) ^ 2) * (∏ l ∈ range j, ((l : ℝ) + 1) ^ 2)
        * ‖qqs (ph1 b t2 t3 t4) 1 j‖ * ‖qqs (ph2 b t2 t3 t4) 1 j‖ * ‖qqs (ph3 b t2 t3 t4) 1 j‖
        * ‖qqs (ph4 b t2 t3 t4) 1 j‖ := by
    gcongr
  have hden : (4 / 25) ^ 4 * (∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) ^ 2) ^ 3
      ≤ (‖qq (ph1 b t2 t3 t4) 1‖ * ‖qq (ph2 b t2 t3 t4) 1‖ * ‖qq (ph3 b t2 t3 t4) 1‖ * ‖qq (ph4 b t2 t3 t4) 1‖)
        * ‖((((j + 1 : ℕ)) : ℂ) + j + 1 + ph1 b t2 t3 t4) * ((((j + 1 : ℕ)) : ℂ) + j + 1 - ph1 b t2 t3 t4)‖
        * (‖qqs (ph2 b t2 t3 t4) (j + 1) (j + 1)‖ * ‖qqs (ph3 b t2 t3 t4) (j + 1) (j + 1)‖
          * ‖qqs (ph4 b t2 t3 t4) (j + 1) (j + 1)‖) := by
    calc (4 / 25) ^ 4 * (∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) ^ 2) ^ 3
        = ((4 / 25) * (4 / 25) * (4 / 25) * (4 / 25)) * 1 * ((∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) ^ 2)
          * (∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) ^ 2) * (∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) ^ 2)) := by ring
      _ ≤ _ := by gcongr
  have hX := norm_nonneg (b * t2 * t3 * t4 * ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4)
  calc _ ≤ ‖b * t2 * t3 * t4 * ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4‖
        * ((4 ^ j * ‖qqs (ph1 b t2 t3 t4) (j + 1) j‖) * (∏ l ∈ range j, ((l : ℝ) + 1) ^ 2)
        * (∏ l ∈ range j, ((l : ℝ) + 1) ^ 2) * (∏ l ∈ range j, ((l : ℝ) + 1) ^ 2)
        * ‖qqs (ph1 b t2 t3 t4) 1 j‖ * ‖qqs (ph2 b t2 t3 t4) 1 j‖ * ‖qqs (ph3 b t2 t3 t4) 1 j‖
        * ‖qqs (ph4 b t2 t3 t4) 1 j‖)
        * ((‖qq (ph1 b t2 t3 t4) 1‖ * ‖qq (ph2 b t2 t3 t4) 1‖ * ‖qq (ph3 b t2 t3 t4) 1‖ * ‖qq (ph4 b t2 t3 t4) 1‖)
        * ‖((((j + 1 : ℕ)) : ℂ) + j + 1 + ph1 b t2 t3 t4) * ((((j + 1 : ℕ)) : ℂ) + j + 1 - ph1 b t2 t3 t4)‖
        * (‖qqs (ph2 b t2 t3 t4) (j + 1) (j + 1)‖ * ‖qqs (ph3 b t2 t3 t4) (j + 1) (j + 1)‖
          * ‖qqs (ph4 b t2 t3 t4) (j + 1) (j + 1)‖)) := by gcongr
    _ = _ := by ring

end strip2

end
end WCU487


namespace WCU487
noncomputable section
open Finset

namespace PE

/-- `‖e(v)‖ ≤ nb(e) ∏ M_i^{dg_i e}` when `‖v_i‖ ≤ M_i` and `1 ≤ M_i` -/
theorem norm_ev_le (v : Fin 5 → ℂ) (M : Fin 5 → ℝ) (hM : ∀ i, 1 ≤ M i) (hv : ∀ i, ‖v i‖ ≤ M i) :
    ∀ e : PE, ‖e.ev v‖ ≤ (nb e : ℝ) * ∏ i, M i ^ (dg i e)
  | c z => by simp [ev, nb, dg, Nat.cast_natAbs]
  | x i => by
      simp only [ev, nb, dg, Nat.cast_one, one_mul]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simpa using hv i
  | add a b => by
      have ha := norm_ev_le v M hM hv a
      have hb := norm_ev_le v M hM hv b
      have pa : ∏ i, M i ^ (dg i a) ≤ ∏ i, M i ^ (dg i (add a b)) :=
        prod_le_prod (fun i _ => by have := hM i; positivity)
          (fun i _ => pow_le_pow_right₀ (hM i) (by simp [dg]))
      have pb : ∏ i, M i ^ (dg i b) ≤ ∏ i, M i ^ (dg i (add a b)) :=
        prod_le_prod (fun i _ => by have := hM i; positivity)
          (fun i _ => pow_le_pow_right₀ (hM i) (by simp [dg]))
      have na : (0 : ℝ) ≤ nb a := Nat.cast_nonneg _
      have nb' : (0 : ℝ) ≤ nb b := Nat.cast_nonneg _
      calc ‖(add a b).ev v‖ ≤ ‖a.ev v‖ + ‖b.ev v‖ := norm_add_le _ _
        _ ≤ (nb a : ℝ) * ∏ i, M i ^ (dg i (add a b)) + (nb b : ℝ) * ∏ i, M i ^ (dg i (add a b)) := by
            gcongr <;> [exact ha.trans (by gcongr); exact hb.trans (by gcongr)]
        _ = _ := by simp only [nb]; push_cast; ring
  | sub a b => by
      have ha := norm_ev_le v M hM hv a
      have hb := norm_ev_le v M hM hv b
      have pa : ∏ i, M i ^ (dg i a) ≤ ∏ i, M i ^ (dg i (sub a b)) :=
        prod_le_prod (fun i _ => by have := hM i; positivity)
          (fun i _ => pow_le_pow_right₀ (hM i) (by simp [dg]))
      have pb : ∏ i, M i ^ (dg i b) ≤ ∏ i, M i ^ (dg i (sub a b)) :=
        prod_le_prod (fun i _ => by have := hM i; positivity)
          (fun i _ => pow_le_pow_right₀ (hM i) (by simp [dg]))
      have na : (0 : ℝ) ≤ nb a := Nat.cast_nonneg _
      have nb' : (0 : ℝ) ≤ nb b := Nat.cast_nonneg _
      calc ‖(sub a b).ev v‖ ≤ ‖a.ev v‖ + ‖b.ev v‖ := norm_sub_le _ _
        _ ≤ (nb a : ℝ) * ∏ i, M i ^ (dg i (sub a b)) + (nb b : ℝ) * ∏ i, M i ^ (dg i (sub a b)) := by
            gcongr <;> [exact ha.trans (by gcongr); exact hb.trans (by gcongr)]
        _ = _ := by simp only [nb]; push_cast; ring
  | mul a b => by
      have ha := norm_ev_le v M hM hv a
      have hb := norm_ev_le v M hM hv b
      calc ‖(mul a b).ev v‖ = ‖a.ev v‖ * ‖b.ev v‖ := norm_mul _ _
        _ ≤ ((nb a : ℝ) * ∏ i, M i ^ (dg i a)) * ((nb b : ℝ) * ∏ i, M i ^ (dg i b)) :=
            mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
              (prod_nonneg fun i _ => pow_nonneg (le_trans zero_le_one (hM i)) _))
        _ = _ := by simp only [nb, dg, pow_add, prod_mul_distrib]; push_cast; ring
  | pow a n => by
      have ha := norm_ev_le v M hM hv a
      calc ‖(pow a n).ev v‖ = ‖a.ev v‖ ^ n := norm_pow _ _
        _ ≤ ((nb a : ℝ) * ∏ i, M i ^ (dg i a)) ^ n := pow_le_pow_left₀ (norm_nonneg _) ha n
        _ = _ := by simp only [nb, dg, mul_pow, ← prod_pow, ← pow_mul]; push_cast; ring_nf

end PE

/-- `‖c_k‖ ≤ 2 · 16^j (j+1)^9` -/
theorem ckc_norm_le : ∀ j : ℕ, ‖ckc j‖ ≤ 2 * 16 ^ j * ((j : ℝ) + 1) ^ 9
  | 0 => by simp [ckc]
  | j + 1 => by
      have ih := ckc_norm_le j
      set x : ℝ := (j : ℝ) + 1 with hx
      have hx0 : 0 < x := by positivity
      have hρ : ‖(2 * (4 * ((j : ℂ) + 1) + 1) * (4 * ((j : ℂ) + 1) - 1) * ((j : ℂ) + 1 + 1) ^ 8
          / ((2 * ((j : ℂ) + 1) + 1) * ((j : ℂ) + 1) ^ 9))‖
          = 2 * (4 * x + 1) * (4 * x - 1) * (x + 1) ^ 8 / ((2 * x + 1) * x ^ 9) := by
        rw [show (2 * (4 * ((j : ℂ) + 1) + 1) * (4 * ((j : ℂ) + 1) - 1) * ((j : ℂ) + 1 + 1) ^ 8
          / ((2 * ((j : ℂ) + 1) + 1) * ((j : ℂ) + 1) ^ 9))
          = ((2 * (4 * x + 1) * (4 * x - 1) * (x + 1) ^ 8 / ((2 * x + 1) * x ^ 9) : ℝ) : ℂ) by
            rw [hx]; push_cast; ring]
        rw [Complex.norm_real, Real.norm_of_nonneg]
        have : 0 ≤ 4 * x - 1 := by linarith
        positivity
      simp only [ckc]
      rw [norm_mul, hρ]
      have hq : 0 ≤ 2 * (4 * x + 1) * (4 * x - 1) * (x + 1) ^ 8 / ((2 * x + 1) * x ^ 9) := by
        have : 0 ≤ 4 * x - 1 := by linarith
        positivity
      calc ‖ckc j‖ * (2 * (4 * x + 1) * (4 * x - 1) * (x + 1) ^ 8 / ((2 * x + 1) * x ^ 9))
          ≤ (2 * 16 ^ j * x ^ 9) * (2 * (4 * x + 1) * (4 * x - 1) * (x + 1) ^ 8 / ((2 * x + 1) * x ^ 9)) :=
            mul_le_mul_of_nonneg_right ih hq
        _ = 2 * 16 ^ j * (x + 1) ^ 8 * (2 * (16 * x ^ 2 - 1) / (2 * x + 1)) := by
            field_simp; ring
        _ ≤ 2 * 16 ^ j * (x + 1) ^ 8 * (16 * (x + 1)) := by
            gcongr
            rw [div_le_iff₀ (by positivity)]
            nlinarith
        _ = 2 * 16 ^ (j + 1) * (((j + 1 : ℕ) : ℝ) + 1) ^ 9 := by
            rw [hx]; push_cast; ring

/-- `4^j j! ≤ (j+1)(j+2)⋯(2j+1)` -/
theorem fact_ineq (j : ℕ) :
    4 ^ j * ∏ l ∈ range j, ((l : ℝ) + 1) ≤ ∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) := by
  have h1 : (∏ l ∈ range j, ((l : ℝ) + 1)) = (j.factorial : ℝ) := by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  have h2 : (∏ l ∈ range (j + 1), ((j : ℝ) + l + 1)) * (j.factorial : ℝ) = ((2 * j + 1).factorial : ℝ) := by
    have hsplit := Finset.prod_range_add (fun x : ℕ => ((x : ℝ) + 1)) j (j + 1)
    have hfa : ((2 * j + 1).factorial : ℝ) = ∏ x ∈ range (2 * j + 1), ((x : ℝ) + 1) := by
      rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
    rw [hfa, show 2 * j + 1 = j + (j + 1) by ring, hsplit, ← h1, mul_comm]
    congr 1
    exact prod_congr rfl fun l _ => by push_cast; ring
  have h3 : 4 ^ j * (j.factorial) ^ 2 ≤ (2 * j + 1).factorial := by
    have hc := Nat.four_pow_le_two_mul_add_one_mul_central_binom j
    have hf := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at hf
    rw [Nat.factorial_succ, ← hf, ← Nat.centralBinom_eq_two_mul_choose]
    calc 4 ^ j * j.factorial ^ 2 ≤ (2 * j + 1) * Nat.centralBinom j * j.factorial ^ 2 := by
          gcongr; simpa [Nat.centralBinom_eq_two_mul_choose] using hc
      _ = _ := by ring
  have hf0 : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  rw [h1]
  have h3' : (4 : ℝ) ^ j * (j.factorial : ℝ) ^ 2 ≤ ((2 * j + 1).factorial : ℝ) := by exact_mod_cast h3
  rw [← h2] at h3'
  nlinarith

end
end WCU487


namespace WCU487
noncomputable section
open Finset

/-- **the uniform geometric bound** on the strip: `‖c_j Ath_j P / DQ_{2j+2}‖ ≤ C (j+1)^9 64^{-j} ‖P‖ ‖∏ξ‖` -/
theorem bT_le {b t2 t3 t4 : ℂ} (S : Strip b t2 t3 t4) (j : ℕ) (P : ℂ) (hD : DQ (2 * j + 2) b t2 t3 t4 ≠ 0) :
    ‖ckc j * Ath j b t2 t3 t4 * P / DQ (2 * j + 2) b t2 t3 t4‖
      ≤ 2 * (25 / 4) ^ 4 * ((j : ℝ) + 1) ^ 9 * (1 / 64) ^ j * ‖P‖
        * ‖b * t2 * t3 * t4 * ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4‖ := by
  set X := ‖b * t2 * t3 * t4 * ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4‖ with hXdef
  set F2 := ∏ l ∈ range j, ((l : ℝ) + 1) with hF2
  set Fj := ∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) with hFj
  have hA := Ath_DQ_le S j
  rw [prod_pow, prod_pow, ← hF2, ← hFj] at hA
  have hfi := fact_ineq j
  rw [← hF2, ← hFj] at hfi
  have hF2p : 0 ≤ F2 := by positivity
  have hFjp : 0 < Fj := by positivity
  have hDp : 0 < ‖DQ (2 * j + 2) b t2 t3 t4‖ := norm_pos_iff.mpr hD
  have hX : 0 ≤ X := norm_nonneg _
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  -- (4^j F2)^6 ≤ Fj^6
  have h6 : (4 ^ j * F2) ^ 6 ≤ Fj ^ 6 := pow_le_pow_left₀ (by positivity) hfi 6
  -- ‖Ath‖ ≤ X 4^j (25/4)^4 / (4^j)^6 ‖DQ‖
  have hA2 : ‖Ath j b t2 t3 t4‖ ≤ X * 4 ^ j * (25 / 4) ^ 4 / (4 ^ j) ^ 6 * ‖DQ (2 * j + 2) b t2 t3 t4‖ := by
    have hW : 0 < (4 / 25 : ℝ) ^ 4 * (Fj ^ 2) ^ 3 := by positivity
    have key : ‖Ath j b t2 t3 t4‖ * ((4 / 25) ^ 4 * (Fj ^ 2) ^ 3)
        ≤ (X * 4 ^ j * (25 / 4) ^ 4 / (4 ^ j) ^ 6 * ‖DQ (2 * j + 2) b t2 t3 t4‖) * ((4 / 25) ^ 4 * (Fj ^ 2) ^ 3) := by
      refine hA.trans ?_
      have e : (X * 4 ^ j * (25 / 4) ^ 4 / (4 ^ j) ^ 6 * ‖DQ (2 * j + 2) b t2 t3 t4‖) * ((4 / 25) ^ 4 * (Fj ^ 2) ^ 3)
          = X * (4 ^ j * (Fj ^ 6 / (4 ^ j) ^ 6)) * ‖DQ (2 * j + 2) b t2 t3 t4‖ := by
        field_simp
      rw [e]
      gcongr
      rw [le_div_iff₀ (by positivity)]
      calc (F2 ^ 2) ^ 3 * (4 ^ j) ^ 6 = (4 ^ j * F2) ^ 6 := by ring
        _ ≤ Fj ^ 6 := h6
    exact le_of_mul_le_mul_right key hW
  rw [norm_div, norm_mul, norm_mul, div_le_iff₀ hDp]
  have hc := ckc_norm_le j
  have hP := norm_nonneg P
  calc ‖ckc j‖ * ‖Ath j b t2 t3 t4‖ * ‖P‖
      ≤ (2 * 16 ^ j * ((j : ℝ) + 1) ^ 9) * (X * 4 ^ j * (25 / 4) ^ 4 / (4 ^ j) ^ 6 * ‖DQ (2 * j + 2) b t2 t3 t4‖) * ‖P‖ := by
        gcongr
    _ = 2 * (25 / 4) ^ 4 * ((j : ℝ) + 1) ^ 9 * (1 / 64) ^ j * ‖P‖ * X * ‖DQ (2 * j + 2) b t2 t3 t4‖ := by
        rw [show (1 / 64 : ℝ) ^ j = 16 ^ j * 4 ^ j / (4 ^ j) ^ 6 by
          rw [← pow_mul, show (1 / 64 : ℝ) = 16 * 4 / 4 ^ 6 by norm_num, div_pow, mul_pow, ← pow_mul,
            show 6 * j = j * 6 by ring]]
        field_simp

end
end WCU487

namespace WCU487
noncomputable section
open Finset

theorem dg0_P0 : PE.dg 0 P0 = 13 := by decide +kernel
theorem dg1_P0 : PE.dg 1 P0 = 12 := by decide +kernel
theorem dg2_P0 : PE.dg 2 P0 = 12 := by decide +kernel
theorem dg3_P0 : PE.dg 3 P0 = 6 := by decide +kernel
theorem dg4_P0 : PE.dg 4 P0 = 3 := by decide +kernel

/-- algebra step of `Pk_bound` (kept apart so that `ring` never sees the big constant) -/
theorem aux_alg (NB X R P : ℝ) (hX : 0 < X)
    (h : 2 ^ 24 * X ^ 9 * P ≤ NB * (X ^ 13 * R ^ 12 * R ^ 12 * (R ^ 2) ^ 6 * (R ^ 3) ^ 3)) :
    P ≤ NB / 2 ^ 24 * X ^ 4 * R ^ 45 := by
  have e : NB * (X ^ 13 * R ^ 12 * R ^ 12 * (R ^ 2) ^ 6 * (R ^ 3) ^ 3) = X ^ 9 * (NB * X ^ 4 * R ^ 45) := by ring
  rw [e] at h
  have h9 : 0 < X ^ 9 := by positivity
  have h2 : X ^ 9 * (2 ^ 24 * P) ≤ X ^ 9 * (NB * X ^ 4 * R ^ 45) := by linarith
  have h3 := le_of_mul_le_mul_left h2 h9
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  linarith

/-- polynomial growth of `P(k; φ)`: `‖P(k;φ)‖ ≤ nb(P0)/2^24 · k^4 · R^45`, `R = 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖` -/
theorem Pk_bound (j : ℕ) (b t2 t3 t4 : ℂ) :
    ‖Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)‖
      ≤ (PE.nb P0 : ℝ) / 2 ^ 24 * ((j : ℝ) + 1) ^ 4 * (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖) ^ 45 := by
  set R : ℝ := 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ with hR
  have hb := norm_nonneg b; have h2 := norm_nonneg t2; have h3 := norm_nonneg t3; have h4 := norm_nonneg t4
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hk0 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hkn : ‖((j : ℂ) + 1)‖ = (j : ℝ) + 1 := by
    rw [show ((j : ℂ) + 1) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have q2 : ‖t2‖ ≤ R := by rw [hR]; linarith
  have q3 : ‖t3‖ ≤ R := by rw [hR]; linarith
  have q4 : ‖t4‖ ≤ R := by rw [hR]; linarith
  let M : Fin 5 → ℝ := ![(j : ℝ) + 1, R, R, R ^ 2, R ^ 3]
  have hM1 : ∀ i, 1 ≤ M i := by
    intro i; fin_cases i
    · show (1 : ℝ) ≤ (j : ℝ) + 1; linarith
    · show (1 : ℝ) ≤ R; exact hR1
    · show (1 : ℝ) ≤ R; exact hR1
    · show (1 : ℝ) ≤ R ^ 2; exact one_le_pow₀ hR1
    · show (1 : ℝ) ≤ R ^ 3; exact one_le_pow₀ hR1
  have n2 : ‖(2 : ℂ)‖ = 2 := by simp
  have n4 : ‖(4 : ℂ)‖ = 4 := by simp
  have n8 : ‖(8 : ℂ)‖ = 8 := by simp
  have hv : ∀ i, ‖pt ((j : ℂ) + 1) b t2 t3 t4 i‖ ≤ M i := by
    intro i; fin_cases i
    · show ‖((j : ℂ) + 1)‖ ≤ (j : ℝ) + 1; rw [hkn]
    · show ‖b / 2‖ ≤ R; rw [norm_div, n2]; linarith
    · show ‖(t2 + t3 + t4) / 2‖ ≤ R; rw [norm_div, n2]
      have : ‖t2 + t3 + t4‖ ≤ ‖t2‖ + ‖t3‖ + ‖t4‖ := norm_add₃_le; linarith
    · show ‖(t2 * t3 + t2 * t4 + t3 * t4) / 4‖ ≤ R ^ 2; rw [norm_div, n4]
      have e1 : ‖t2 * t3 + t2 * t4 + t3 * t4‖ ≤ ‖t2 * t3‖ + ‖t2 * t4‖ + ‖t3 * t4‖ := norm_add₃_le
      rw [norm_mul, norm_mul, norm_mul] at e1
      nlinarith [mul_le_mul q2 q3 h3 (by linarith), mul_le_mul q2 q4 h4 (by linarith),
        mul_le_mul q3 q4 h4 (by linarith)]
    · show ‖t2 * t3 * t4 / 8‖ ≤ R ^ 3; rw [norm_div, n8, norm_mul, norm_mul]
      have e1 : ‖t2‖ * ‖t3‖ * ‖t4‖ ≤ R * R * R :=
        mul_le_mul (mul_le_mul q2 q3 h3 (by linarith)) q4 h4 (by positivity)
      nlinarith
  have hE := PE.norm_ev_le _ M hM1 hv P0
  rw [Fin.prod_univ_five, dg0_P0, dg1_P0, dg2_P0, dg3_P0, dg4_P0] at hE
  rw [P0_ev _ _ _ _ _ hk0, norm_mul, norm_mul, norm_pow, norm_pow, hkn, n2] at hE
  generalize (PE.nb P0 : ℝ) = NB at hE ⊢
  have e0 : M 0 = (j : ℝ) + 1 := rfl
  have e1 : M 1 = R := rfl
  have e2 : M 2 = R := rfl
  have e3 : M 3 = R ^ 2 := rfl
  have e4 : M 4 = R ^ 3 := rfl
  rw [e0, e1, e2, e3, e4] at hE
  exact aux_alg NB ((j : ℝ) + 1) R _ (by positivity) hE

end
end WCU487


/-! wCU (mo-487033, plan steps L4/L5): the function `B` and its periodicity `B(b+2) = B(b)` on the strip
(certificate `cert_step` + telescoping + the boundary identity at `k = 1`). -/

namespace WCU487
noncomputable section
open Finset Filter Topology

/-- `g(z) = sin(πz)/z`, entire -/
def gs : ℂ → ℂ := dslope (fun z : ℂ => Complex.sin (↑Real.pi * z)) 0

theorem gs_mul (z : ℂ) : gs z * z = Complex.sin (↑Real.pi * z) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [gs, dslope_of_ne _ hz, slope_def_field]
    simp only [mul_zero, Complex.sin_zero, sub_zero]
    exact div_mul_cancel₀ _ hz

theorem gs_diff : Differentiable ℂ gs := by
  have h1 : Differentiable ℂ (fun z : ℂ => Complex.sin (↑Real.pi * z)) := by fun_prop
  have h2 := (Complex.differentiableOn_dslope (c := (0 : ℂ)) (s := Set.univ) Filter.univ_mem).2
    h1.differentiableOn
  exact differentiableOn_univ.1 h2

theorem norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2; simp [le_abs_self]
  have h2 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2; simp [neg_le_abs]
  have h3 : ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ ≤ 2 * Real.exp |w.im| :=
    (norm_sub_le _ _).trans (by linarith)
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have h4 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h4]; linarith

theorem gs_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, ‖gs z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    gs_diff.continuous.continuousOn
  have hm : 0 ≤ max C0 1 := le_trans zero_le_one (le_max_right _ _)
  refine ⟨max C0 1, le_max_right _ _, fun z => ?_⟩
  have he : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (by positivity)
  by_cases hz : ‖z‖ ≤ 1
  · have := hC0 z (by simpa using hz)
    calc ‖gs z‖ ≤ C0 := this
      _ ≤ max C0 1 := le_max_left _ _
      _ ≤ max C0 1 * Real.exp (Real.pi * |z.im|) := le_mul_of_one_le_right hm he
  · push_neg at hz
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
    have hg : gs z = Complex.sin (↑Real.pi * z) / z := by rw [eq_div_iff hz0, gs_mul]
    rw [hg, norm_div]
    have hs := norm_sin_le (↑Real.pi * z)
    have him : (↑Real.pi * z).im = Real.pi * z.im := by simp
    rw [him, abs_mul, abs_of_pos Real.pi_pos] at hs
    calc ‖Complex.sin (↑Real.pi * z)‖ / ‖z‖ ≤ ‖Complex.sin (↑Real.pi * z)‖ :=
          div_le_self (norm_nonneg _) hz.le
      _ ≤ Real.exp (Real.pi * |z.im|) := hs
      _ ≤ max C0 1 * Real.exp (Real.pi * |z.im|) := le_mul_of_one_le_left (by positivity) (le_max_right _ _)

/-- the constant of `gs_bound` -/
def Cg : ℝ := Classical.choose gs_bound
theorem Cg_one : 1 ≤ Cg := (Classical.choose_spec gs_bound).1
theorem gs_le (z : ℂ) : ‖gs z‖ ≤ Cg * Real.exp (Real.pi * |z.im|) := (Classical.choose_spec gs_bound).2 z

/-! products of the coordinates -/
def phP (b t2 t3 t4 : ℂ) : ℂ := ph1 b t2 t3 t4 * ph2 b t2 t3 t4 * ph3 b t2 t3 t4 * ph4 b t2 t3 t4
def tauP (b t2 t3 t4 : ℂ) : ℂ := ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4
def xiP (b t2 t3 t4 : ℂ) : ℂ :=
  b * t2 * t3 * t4 * ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4
def gP (b t2 t3 t4 : ℂ) : ℂ := gs (ph1 b t2 t3 t4) * gs (ph2 b t2 t3 t4) * gs (ph3 b t2 t3 t4) * gs (ph4 b t2 t3 t4)
def sinPh (b t2 t3 t4 : ℂ) : ℂ :=
  Complex.sin (↑Real.pi * ph1 b t2 t3 t4) * Complex.sin (↑Real.pi * ph2 b t2 t3 t4)
    * Complex.sin (↑Real.pi * ph3 b t2 t3 t4) * Complex.sin (↑Real.pi * ph4 b t2 t3 t4)
def sinT (b t2 t3 t4 : ℂ) : ℂ :=
  Complex.sin (↑Real.pi * ta1 b t2 t3 t4) * Complex.sin (↑Real.pi * ta2 b t2 t3 t4)
    * Complex.sin (↑Real.pi * ta3 b t2 t3 t4) * Complex.sin (↑Real.pi * ta4 b t2 t3 t4)

theorem gP_mul (b t2 t3 t4 : ℂ) : gP b t2 t3 t4 * phP b t2 t3 t4 = sinPh b t2 t3 t4 := by
  simp only [gP, phP, sinPh, ← gs_mul]; ring

theorem Bph_eq (n : ℕ) (b t2 t3 t4 : ℂ) : Bph n b t2 t3 t4 = phP b t2 t3 t4 * DQ n b t2 t3 t4 := by
  simp only [Bph, fA, phP, DQ]; ring

/-- the `j`-th term (`k = j+1`) of `∏ g(φ) · ∏θ ∏τ · Σ T_k`, holomorphic where `DQ ≠ 0` -/
def tm (j : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  ckc j * Ath j b t2 t3 t4 * (Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4)
    (ph4 b t2 t3 t4) * gP b t2 t3 t4) / DQ (2 * j + 2) b t2 t3 t4

/-- **the periodic function** `B = ∏ g(φ) ∏ τ (1 - ∏θ Σ T_k) - ∏ sin(πτ)` -/
def Bf (b t2 t3 t4 : ℂ) : ℂ :=
  gP b t2 t3 t4 * tauP b t2 t3 t4 - ∑' j, tm j b t2 t3 t4 - sinT b t2 t3 t4

theorem ne_zero_of_im {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := fun h' => h (by rw [h']; simp)

theorem qq_ne_im (x : ℂ) (hx : x.im ≠ 0) (n : ℕ) : qq x n ≠ 0 := by
  simp only [qq, Q]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun l _ => ne_zero_of_im ?_) (prod_ne_zero_iff.2 fun l _ => ne_zero_of_im ?_)
  · simpa using hx
  · simpa using hx

theorem qq_ne_re (x : ℂ) (hx : |x.re| < 1) (n : ℕ) : qq x n ≠ 0 := by
  rw [abs_lt] at hx
  simp only [qq, Q]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun l _ => ?_) (prod_ne_zero_iff.2 fun l _ => ?_)
  · intro h; have := congrArg Complex.re h; simp at this
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith
  · intro h; have := congrArg Complex.re h; simp at this
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith

section stripfacts
variable {b t2 t3 t4 : ℂ} (S : Strip b t2 t3 t4)
include S

theorem im_ph4 : (ph4 b t2 t3 t4).im = -(b.im / 2) := by
  have := (S_ph4 S).1; simp only [Complex.neg_im] at this; linarith

theorem DQ_ne_strip (n : ℕ) : DQ n b t2 t3 t4 ≠ 0 := by
  have r1 := re_small S (S_ph1 S).2; have r2 := re_small S (S_ph2 S).2
  have r3 := re_small S (S_ph3 S).2; have r4 := re_small S (S_ph4 S).2
  simp only [Complex.neg_re, abs_neg] at r4
  simp only [DQ]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_ <;> apply qq_ne_re <;> linarith

end stripfacts

/-- `∑ (j+1)^k r^j` converges -/
theorem summ_poly_geom (k : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n) := by
  have h1' : ‖r‖ < 1 := by rw [Real.norm_of_nonneg h0.le]; exact h1
  have hs0 : Summable (fun n : ℕ => (n : ℝ) ^ k * r ^ n) := summable_pow_mul_geometric_of_norm_lt_one k h1'
  have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * r ^ (n + 1)) := (summable_nat_add_iff 1).2 hs0
  refine (hs.mul_left r⁻¹).congr fun n => ?_
  have hr : r ≠ 0 := h0.ne'
  push_cast; rw [pow_succ]; field_simp

/-- the majorant constant of `P0` as a real atom (so that `ring` never evaluates it) -/
def NBr : ℝ := (PE.nb P0 : ℝ)
theorem NBr_nonneg : 0 ≤ NBr := by unfold NBr; positivity
theorem Pk_bound' (j : ℕ) (b t2 t3 t4 : ℂ) :
    ‖Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)‖
      ≤ NBr / 2 ^ 24 * ((j : ℝ) + 1) ^ 4 * (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖) ^ 45 := Pk_bound j b t2 t3 t4

def Kt : ℝ := 2 * (25 / 4) ^ 4 * (NBr / 2 ^ 24)

theorem tm_le {b t2 t3 t4 : ℂ} (S : Strip b t2 t3 t4) (j : ℕ) :
    ‖tm j b t2 t3 t4‖ ≤ Kt * (((j : ℝ) + 1) ^ 13 * (1 / 64) ^ j) *
      ((1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖) ^ 45 * ‖xiP b t2 t3 t4‖ * ‖gP b t2 t3 t4‖) := by
  have hD := DQ_ne_strip S (2 * j + 2)
  have h1 := bT_le S j (Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)
    * gP b t2 t3 t4) hD
  have h2 := Pk_bound' j b t2 t3 t4
  have hP : ‖Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)
    * gP b t2 t3 t4‖ = ‖Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)‖
      * ‖gP b t2 t3 t4‖ := norm_mul _ _
  rw [hP] at h1
  have hx := norm_nonneg (xiP b t2 t3 t4)
  have hg := norm_nonneg (gP b t2 t3 t4)
  calc ‖tm j b t2 t3 t4‖ ≤ 2 * (25 / 4) ^ 4 * ((j : ℝ) + 1) ^ 9 * (1 / 64) ^ j
        * (‖Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)‖
          * ‖gP b t2 t3 t4‖) * ‖xiP b t2 t3 t4‖ := h1
    _ ≤ 2 * (25 / 4) ^ 4 * ((j : ℝ) + 1) ^ 9 * (1 / 64) ^ j
        * (NBr / 2 ^ 24 * ((j : ℝ) + 1) ^ 4 * (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖) ^ 45
          * ‖gP b t2 t3 t4‖) * ‖xiP b t2 t3 t4‖ := by gcongr
    _ = _ := by
        unfold Kt
        generalize (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖) ^ 45 = W
        generalize ((j : ℝ) + 1) = X
        ring

theorem tm_summable {b t2 t3 t4 : ℂ} (S : Strip b t2 t3 t4) : Summable (fun j => tm j b t2 t3 t4) :=
  Summable.of_norm_bounded (((summ_poly_geom 13 (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num)).mul_left Kt).mul_right
    ((1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖) ^ 45 * ‖xiP b t2 t3 t4‖ * ‖gP b t2 t3 t4‖)) (tm_le S)

/-- the sum of `∑ (j+1)^13 64^{-j}` -/
def Z13 : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ 13 * (1 / 64) ^ n

theorem tsum_tm_le {b t2 t3 t4 : ℂ} (S : Strip b t2 t3 t4) :
    ‖∑' j, tm j b t2 t3 t4‖ ≤ Kt * Z13 *
      ((1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖) ^ 45 * ‖xiP b t2 t3 t4‖ * ‖gP b t2 t3 t4‖) := by
  have hs := ((summ_poly_geom 13 (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num)).hasSum.mul_left Kt).mul_right
    ((1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖) ^ 45 * ‖xiP b t2 t3 t4‖ * ‖gP b t2 t3 t4‖)
  exact (tm_summable S).hasSum.norm_le_of_bounded hs (tm_le S)

/-! shifts by `b ↦ b + 2` -/
theorem ph1_s (b t2 t3 t4 : ℂ) : ph1 (b + 2) t2 t3 t4 = ph1 b t2 t3 t4 + 1 := by simp only [ph1]; ring
theorem ph2_s (b t2 t3 t4 : ℂ) : ph2 (b + 2) t2 t3 t4 = ph2 b t2 t3 t4 + 1 := by simp only [ph2]; ring
theorem ph3_s (b t2 t3 t4 : ℂ) : ph3 (b + 2) t2 t3 t4 = ph3 b t2 t3 t4 + 1 := by simp only [ph3]; ring
theorem ph4_s (b t2 t3 t4 : ℂ) : ph4 (b + 2) t2 t3 t4 = ph4 b t2 t3 t4 - 1 := by simp only [ph4]; ring
theorem ta1_s (b t2 t3 t4 : ℂ) : ta1 (b + 2) t2 t3 t4 = ta1 b t2 t3 t4 + 1 := by simp only [ta1]; ring
theorem ta2_s (b t2 t3 t4 : ℂ) : ta2 (b + 2) t2 t3 t4 = ta2 b t2 t3 t4 + 1 := by simp only [ta2]; ring
theorem ta3_s (b t2 t3 t4 : ℂ) : ta3 (b + 2) t2 t3 t4 = ta3 b t2 t3 t4 + 1 := by simp only [ta3]; ring
theorem ta4_s (b t2 t3 t4 : ℂ) : ta4 (b + 2) t2 t3 t4 = ta4 b t2 t3 t4 + 1 := by simp only [ta4]; ring

theorem sinPh_shift (b t2 t3 t4 : ℂ) : sinPh (b + 2) t2 t3 t4 = sinPh b t2 t3 t4 := by
  simp only [sinPh, ph1_s, ph2_s, ph3_s, ph4_s, mul_add, mul_sub, mul_one, Complex.sin_add_pi,
    Complex.sin_sub_pi]
  ring

theorem sinT_shift (b t2 t3 t4 : ℂ) : sinT (b + 2) t2 t3 t4 = sinT b t2 t3 t4 := by
  simp only [sinT, ta1_s, ta2_s, ta3_s, ta4_s, mul_add, mul_one, Complex.sin_add_pi]
  ring

theorem tm_eq (j : ℕ) (b t2 t3 t4 : ℂ) (hP : phP b t2 t3 t4 ≠ 0) :
    tm j b t2 t3 t4 = aT j b t2 t3 t4 * sinPh b t2 t3 t4 := by
  have e : phP b t2 t3 t4 / (phP b t2 t3 t4 * DQ (2 * j + 2) b t2 t3 t4) = 1 / DQ (2 * j + 2) b t2 t3 t4 := by
    rw [div_mul_eq_div_div, div_self hP]
  rw [← gP_mul]
  simp only [tm, aT, Gt, Bph_eq]
  calc ckc j * Ath j b t2 t3 t4 * (Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4)
        (ph4 b t2 t3 t4) * gP b t2 t3 t4) / DQ (2 * j + 2) b t2 t3 t4
      = ckc j * Ath j b t2 t3 t4 * Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4)
        (ph4 b t2 t3 t4) * gP b t2 t3 t4 * (1 / DQ (2 * j + 2) b t2 t3 t4) := by ring
    _ = ckc j * Ath j b t2 t3 t4 * Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4)
        (ph4 b t2 t3 t4) * gP b t2 t3 t4 * (phP b t2 t3 t4 / (phP b t2 t3 t4 * DQ (2 * j + 2) b t2 t3 t4)) := by
        rw [e]
    _ = _ := by ring

/-! growth of `F4` in `k` (for `R_N → 0`) -/
theorem n4 (x y z w : ℂ) : ‖(x + y + z + w) / 2‖ ≤ 1 + ‖x‖ + ‖y‖ + ‖z‖ + ‖w‖ := by
  rw [norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have a1 := norm_add_le (x + y + z) w; have a2 := norm_add_le (x + y) z; have a3 := norm_add_le x y
  linarith [norm_nonneg x, norm_nonneg y, norm_nonneg z, norm_nonneg w]

section nrm
variable (b t2 t3 t4 : ℂ)
theorem nph1 : ‖ph1 b t2 t3 t4‖ ≤ 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := by
  have := n4 b t2 t3 (-t4); rw [norm_neg] at this
  rwa [show ph1 b t2 t3 t4 = (b + t2 + t3 + -t4) / 2 by unfold ph1; ring]
theorem nph2 : ‖ph2 b t2 t3 t4‖ ≤ 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := by
  have := n4 b t2 (-t3) t4; rw [norm_neg] at this
  rwa [show ph2 b t2 t3 t4 = (b + t2 + -t3 + t4) / 2 by unfold ph2; ring]
theorem nph3 : ‖ph3 b t2 t3 t4‖ ≤ 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := by
  have := n4 b (-t2) t3 t4; rw [norm_neg] at this
  rwa [show ph3 b t2 t3 t4 = (b + -t2 + t3 + t4) / 2 by unfold ph3; ring]
theorem nph4 : ‖ph4 b t2 t3 t4‖ ≤ 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := by
  have := n4 (-b) t2 t3 t4; rw [norm_neg] at this
  rwa [show ph4 b t2 t3 t4 = (-b + t2 + t3 + t4) / 2 by unfold ph4; ring]
theorem nta1 : ‖ta1 b t2 t3 t4‖ ≤ 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := n4 b t2 t3 t4
theorem nta2 : ‖ta2 b t2 t3 t4‖ ≤ 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := by
  have := n4 b t2 (-t3) (-t4); rw [norm_neg, norm_neg] at this
  rwa [show ta2 b t2 t3 t4 = (b + t2 + -t3 + -t4) / 2 by unfold ta2; ring]
theorem nta3 : ‖ta3 b t2 t3 t4‖ ≤ 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := by
  have := n4 b (-t2) t3 (-t4); rw [norm_neg, norm_neg] at this
  rwa [show ta3 b t2 t3 t4 = (b + -t2 + t3 + -t4) / 2 by unfold ta3; ring]
theorem nta4 : ‖ta4 b t2 t3 t4‖ ≤ 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := by
  have := n4 b (-t2) (-t3) t4; rw [norm_neg, norm_neg] at this
  rwa [show ta4 b t2 t3 t4 = (b + -t2 + -t3 + t4) / 2 by unfold ta4; ring]
end nrm

theorem lin2 {x : ℂ} {X R : ℝ} (hx : ‖x‖ = X) (hX : 1 ≤ X) (hR : 0 ≤ R) (f c : ℂ) (hf : f = 2 * x + c)
    (hc : ‖c‖ ≤ 1 + R) : ‖L f‖ ≤ X * (3 + R) := by
  show ‖f‖ ≤ _
  rw [hf]
  have h1 := norm_add_le (2 * x) c
  rw [norm_mul, hx] at h1
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2] at h1
  nlinarith

theorem lin1 {x : ℂ} {X R : ℝ} (hx : ‖x‖ = X) (hX : 2 * (2 + R) ≤ X) (f c : ℂ) (hf : f = x - c)
    (hc : ‖c‖ ≤ 2 + R) : X / 2 ≤ ‖L f‖ := by
  show _ ≤ ‖f‖
  rw [hf]
  have h1 := norm_sub_norm_le x c
  rw [hx] at h1
  linarith

theorem Y4_le (x b t2 t3 t4 : ℂ) {X : ℝ} (hx : ‖x‖ = X) (hX : 1 ≤ X) :
    ‖Y4 x b t2 t3 t4‖ ≤ (X * (3 + (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖))) ^ 12 := by
  set R := 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have p1 := nph1 b t2 t3 t4; have p2 := nph2 b t2 t3 t4; have p3 := nph3 b t2 t3 t4
  have p4 := nph4 b t2 t3 t4
  rw [← hR] at p1 p2 p3 p4
  have cm : ∀ p : ℂ, ‖p‖ ≤ R → ‖-1 - p‖ ≤ 1 + R := fun p hp => by
    have := norm_sub_le (-1 : ℂ) p; rw [norm_neg, norm_one] at this; linarith
  have cp : ∀ p : ℂ, ‖p‖ ≤ R → ‖-1 + p‖ ≤ 1 + R := fun p hp => by
    have := norm_add_le (-1 : ℂ) p; rw [norm_neg, norm_one] at this; linarith
  have cn : ∀ p : ℂ, ‖p‖ ≤ R → ‖-p‖ ≤ 1 + R := fun p hp => by rw [norm_neg]; linarith
  have c0 : ∀ p : ℂ, ‖p‖ ≤ R → ‖p‖ ≤ 1 + R := fun p hp => by linarith
  have a1 := lin2 hx hX hR0 _ _ (show 2 * x - 1 - ph1 b t2 t3 t4 = 2 * x + (-1 - ph1 b t2 t3 t4) by ring) (cm _ p1)
  have a2 := lin2 hx hX hR0 _ _ (show 2 * x - ph1 b t2 t3 t4 = 2 * x + (-ph1 b t2 t3 t4) by ring) (cn _ p1)
  have a3 := lin2 hx hX hR0 _ _ (show 2 * x + ph1 b t2 t3 t4 = 2 * x + ph1 b t2 t3 t4 by ring) (c0 _ p1)
  have a4 := lin2 hx hX hR0 _ _ (show 2 * x - 1 - ph2 b t2 t3 t4 = 2 * x + (-1 - ph2 b t2 t3 t4) by ring) (cm _ p2)
  have a5 := lin2 hx hX hR0 _ _ (show 2 * x - ph2 b t2 t3 t4 = 2 * x + (-ph2 b t2 t3 t4) by ring) (cn _ p2)
  have a6 := lin2 hx hX hR0 _ _ (show 2 * x + ph2 b t2 t3 t4 = 2 * x + ph2 b t2 t3 t4 by ring) (c0 _ p2)
  have a7 := lin2 hx hX hR0 _ _ (show 2 * x - 1 - ph3 b t2 t3 t4 = 2 * x + (-1 - ph3 b t2 t3 t4) by ring) (cm _ p3)
  have a8 := lin2 hx hX hR0 _ _ (show 2 * x - ph3 b t2 t3 t4 = 2 * x + (-ph3 b t2 t3 t4) by ring) (cn _ p3)
  have a9 := lin2 hx hX hR0 _ _ (show 2 * x + ph3 b t2 t3 t4 = 2 * x + ph3 b t2 t3 t4 by ring) (c0 _ p3)
  have a10 := lin2 hx hX hR0 _ _ (show 2 * x - 1 + ph4 b t2 t3 t4 = 2 * x + (-1 + ph4 b t2 t3 t4) by ring) (cp _ p4)
  have a11 := lin2 hx hX hR0 _ _ (show 2 * x + ph4 b t2 t3 t4 = 2 * x + ph4 b t2 t3 t4 by ring) (c0 _ p4)
  have a12 := lin2 hx hX hR0 _ _ (show 2 * x - ph4 b t2 t3 t4 = 2 * x + (-ph4 b t2 t3 t4) by ring) (cn _ p4)
  have hX0 : 0 ≤ X := by linarith
  have hA0 : 0 ≤ X * (3 + R) := by positivity
  simp only [Y4, norm_mul]
  set A := X * (3 + R)
  clear_value A
  calc _ ≤ A * A * A * (A * A * A) * (A * A * A) * (A * A * A) := by gcongr
    _ = A ^ 12 := by ring

theorem LAx_ge (x b t2 t3 t4 : ℂ) {X : ℝ} (hx : ‖x‖ = X)
    (hX : 2 * (2 + (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖)) ≤ X) :
    (X / 2) ^ 6 ≤ ‖LAx x b t2 t3 t4‖ := by
  set R := 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ with hR
  have hb : ‖b‖ ≤ R := by rw [hR]; linarith [norm_nonneg t2, norm_nonneg t3, norm_nonneg t4]
  have q1 := nta1 b t2 t3 t4; have q2 := nta2 b t2 t3 t4; have q3 := nta3 b t2 t3 t4
  have q4 := nta4 b t2 t3 t4
  rw [← hR] at q1 q2 q3 q4
  have c2 : ‖2 + b‖ ≤ 2 + R := by
    have := norm_add_le (2 : ℂ) b; have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have c1 : ∀ p : ℂ, ‖p‖ ≤ R → ‖1 + p‖ ≤ 2 + R := fun p hp => by
    have := norm_add_le (1 : ℂ) p; rw [norm_one] at this; linarith
  have a1 := lin1 hx hX _ _ (show x - 2 - b = x - (2 + b) by ring) c2
  have a2 := lin1 hx hX _ _ (show x - 1 - b = x - (1 + b) by ring) (c1 _ hb)
  have a3 := lin1 hx hX _ _ (show x - 1 - ta1 b t2 t3 t4 = x - (1 + ta1 b t2 t3 t4) by ring) (c1 _ q1)
  have a4 := lin1 hx hX _ _ (show x - 1 - ta2 b t2 t3 t4 = x - (1 + ta2 b t2 t3 t4) by ring) (c1 _ q2)
  have a5 := lin1 hx hX _ _ (show x - 1 - ta3 b t2 t3 t4 = x - (1 + ta3 b t2 t3 t4) by ring) (c1 _ q3)
  have a6 := lin1 hx hX _ _ (show x - 1 - ta4 b t2 t3 t4 = x - (1 + ta4 b t2 t3 t4) by ring) (c1 _ q4)
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hXp : 0 ≤ X := by linarith
  have hX0 : 0 ≤ X / 2 := by linarith
  simp only [LAx, norm_mul]
  calc (X / 2) ^ 6 = (X / 2) * (X / 2) * (X / 2) * (X / 2) * (X / 2) * (X / 2) := by ring
    _ ≤ _ := by gcongr

theorem poly4_le (a0 a1 a2 a3 a4 n : ℂ) :
    ‖a0 + a1 * n + a2 * n ^ 2 + a3 * n ^ 3 + a4 * n ^ 4‖
      ≤ (‖a0‖ + ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖) * (1 + ‖n‖) ^ 4 := by
  have e1 := norm_add_le (a0 + a1 * n + a2 * n ^ 2 + a3 * n ^ 3) (a4 * n ^ 4)
  have e2 := norm_add_le (a0 + a1 * n + a2 * n ^ 2) (a3 * n ^ 3)
  have e3 := norm_add_le (a0 + a1 * n) (a2 * n ^ 2)
  have e4 := norm_add_le a0 (a1 * n)
  rw [norm_mul, norm_pow] at e1 e2 e3
  rw [norm_mul] at e4
  have hn := norm_nonneg n
  have u0 : (1 : ℝ) ≤ (1 + ‖n‖) ^ 4 := one_le_pow₀ (by linarith)
  have u1 : ‖n‖ ≤ (1 + ‖n‖) ^ 4 := by
    calc ‖n‖ ≤ 1 + ‖n‖ := by linarith
      _ = (1 + ‖n‖) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have u2 : ‖n‖ ^ 2 ≤ (1 + ‖n‖) ^ 4 :=
    (pow_le_pow_left₀ hn (by linarith : ‖n‖ ≤ 1 + ‖n‖) 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have u3 : ‖n‖ ^ 3 ≤ (1 + ‖n‖) ^ 4 :=
    (pow_le_pow_left₀ hn (by linarith : ‖n‖ ≤ 1 + ‖n‖) 3).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have u4 : ‖n‖ ^ 4 ≤ (1 + ‖n‖) ^ 4 := pow_le_pow_left₀ hn (by linarith) 4
  have v0 := mul_le_mul_of_nonneg_left u0 (norm_nonneg a0)
  have v1 := mul_le_mul_of_nonneg_left u1 (norm_nonneg a1)
  have v2 := mul_le_mul_of_nonneg_left u2 (norm_nonneg a2)
  have v3 := mul_le_mul_of_nonneg_left u3 (norm_nonneg a3)
  have v4 := mul_le_mul_of_nonneg_left u4 (norm_nonneg a4)
  linarith

theorem NC_le (b t2 t3 t4 : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℂ, ‖NC n b t2 t3 t4‖ ≤ C * (1 + ‖n‖) ^ 4 := by
  set s1 := t2 ^ 2 + t3 ^ 2 + t4 ^ 2
  set s2 := t2 ^ 2 * t3 ^ 2 + t2 ^ 2 * t4 ^ 2 + t3 ^ 2 * t4 ^ 2
  set k3 := t2 * t3 * t4
  set a0 := 2 + 12 * b + 27 * b ^ 2 + 29 * b ^ 3 + 15 * b ^ 4 + 3 * b ^ 5 - s1 * (1 + 5 * b + 6 * b ^ 2 + 2 * b ^ 3)
    - (1 + b) * (s1 ^ 2 - 4 * s2) - 2 * k3
  set a1 := 8 * ((1 + b) ^ 3 - (1 + b) * s1 + 2 * k3)
  set a2 := 20 * (1 + b) * s1 - 24 * k3 - 24 - 64 * b - 60 * b ^ 2 - 20 * b ^ 3
  set a3 := 32 * (1 + b)
  set a4 := -64 * (1 + b)
  refine ⟨‖a0‖ + ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖a4‖, by positivity, fun n => ?_⟩
  have e : NC n b t2 t3 t4 = a0 + a1 * n + a2 * n ^ 2 + a3 * n ^ 3 + a4 * n ^ 4 := by
    simp only [NC, s1, s2, k3, a0, a1, a2, a3, a4]; ring
  rw [e]; exact poly4_le _ _ _ _ _ _

theorem F4_le (b t2 t3 t4 : ℂ) : ∃ C : ℝ, ∀ N : ℕ,
    2 * (2 + (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖)) ≤ (N : ℝ) + 1 →
      ‖F4 ((N : ℂ) + 1) b t2 t3 t4‖ ≤ C * ((N : ℝ) + 1) ^ 3 := by
  obtain ⟨C1, hC1, hNC⟩ := NC_le b t2 t3 t4
  set R := 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ with hR
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  refine ⟨C1 * 3 ^ 5 * (3 + R) ^ 12 * 4, fun N hN => ?_⟩
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = (N : ℝ) + 1 := ⟨_, rfl⟩
  rw [← hXd] at hN ⊢
  clear_value R
  have hx : ‖((N : ℂ) + 1)‖ = X := by
    rw [hXd, show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hX1 : 1 ≤ X := by rw [hXd]; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hX0 : 0 ≤ X := by linarith
  have h1 : ‖2 * ((N : ℂ) + 1) - 1‖ ≤ 3 * X := by
    have := norm_sub_le (2 * ((N : ℂ) + 1)) 1
    rw [norm_mul, hx, norm_one] at this
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2] at this; linarith
  have h2 : ‖NC ((N : ℂ) + 1 - 1 / 2) b t2 t3 t4‖ ≤ C1 * (3 * X) ^ 4 := by
    refine (hNC _).trans ?_
    have := norm_sub_le ((N : ℂ) + 1) (1 / 2)
    rw [hx] at this
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [h12] at this
    gcongr
    linarith
  have h3 := Y4_le ((N : ℂ) + 1) b t2 t3 t4 hx hX1
  rw [← hR] at h3
  have h4 := LAx_ge ((N : ℂ) + 1) b t2 t3 t4 hx (by rw [← hR]; exact hN)
  have hL : 0 < ‖LAx ((N : ℂ) + 1) b t2 t3 t4‖ := lt_of_lt_of_le (by positivity) h4
  rw [F4, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hx]
  have h16 : ‖(16 : ℂ)‖ = 16 := by simp
  rw [h16, div_le_iff₀ (by positivity)]
  calc ‖2 * ((N : ℂ) + 1) - 1‖ * ‖NC ((N : ℂ) + 1 - 1 / 2) b t2 t3 t4‖ * ‖Y4 ((N : ℂ) + 1) b t2 t3 t4‖
      ≤ (3 * X) * (C1 * (3 * X) ^ 4) * (X * (3 + R)) ^ 12 := by gcongr
    _ = C1 * 3 ^ 5 * (3 + R) ^ 12 * 4 * X ^ 3 * (16 * X ^ 8 * (X / 2) ^ 6) := by ring
    _ ≤ C1 * 3 ^ 5 * (3 + R) ^ 12 * 4 * X ^ 3 * (16 * X ^ 8 * ‖LAx ((N : ℂ) + 1) b t2 t3 t4‖) := by gcongr

theorem Gt_le {b t2 t3 t4 : ℂ} (S : Strip b t2 t3 t4) (hP : phP b t2 t3 t4 ≠ 0) (N : ℕ) :
    ‖Gt N b t2 t3 t4‖ ≤ 2 * (25 / 4) ^ 4 * ((N : ℝ) + 1) ^ 9 * (1 / 64) ^ N * ‖xiP b t2 t3 t4‖
      / ‖phP b t2 t3 t4‖ := by
  have hD := DQ_ne_strip S (2 * N + 2)
  have h := bT_le S N 1 hD
  simp only [norm_one, mul_one] at h
  have e : Gt N b t2 t3 t4 = ckc N * Ath N b t2 t3 t4 / DQ (2 * N + 2) b t2 t3 t4 / phP b t2 t3 t4 := by
    rw [Gt, Bph_eq, div_div, mul_comm (DQ (2 * N + 2) b t2 t3 t4)]
  rw [e, norm_div]
  exact div_le_div_of_nonneg_right h (norm_nonneg _)

theorem Rt_tendsto {b t2 t3 t4 : ℂ} (S : Strip b t2 t3 t4) (hP : phP b t2 t3 t4 ≠ 0) :
    Tendsto (fun N => Rt N b t2 t3 t4) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := F4_le b t2 t3 t4
  set R := 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ with hR
  obtain ⟨K, hKd⟩ : ∃ K : ℝ, K = 2 * (25 / 4) ^ 4 * ‖xiP b t2 t3 t4‖ / ‖phP b t2 t3 t4‖ * C := ⟨_, rfl⟩
  have h0 := (summ_poly_geom 12 (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num)).tendsto_atTop_zero
  have hK : Tendsto (fun n : ℕ => K * (((n : ℝ) + 1) ^ 12 * (1 / 64) ^ n)) atTop (𝓝 0) := by
    simpa using h0.const_mul K
  refine squeeze_zero_norm' ?_ hK
  refine Filter.eventually_atTop.2 ⟨⌈2 * (2 + R)⌉₊, fun N hN => ?_⟩
  have hN' : 2 * (2 + R) ≤ (N : ℝ) + 1 := by
    have h1 := Nat.le_ceil (2 * (2 + R))
    have h2 : (⌈2 * (2 + R)⌉₊ : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hF := hC N hN'
  have hG := Gt_le S hP N
  rw [Rt, norm_mul]
  calc ‖Gt N b t2 t3 t4‖ * ‖F4 ((N : ℂ) + 1) b t2 t3 t4‖
      ≤ (2 * (25 / 4) ^ 4 * ((N : ℝ) + 1) ^ 9 * (1 / 64) ^ N * ‖xiP b t2 t3 t4‖ / ‖phP b t2 t3 t4‖)
        * (C * ((N : ℝ) + 1) ^ 3) := mul_le_mul hG hF (norm_nonneg _) (by positivity)
    _ = K * (((N : ℝ) + 1) ^ 12 * (1 / 64) ^ N) := by rw [hKd]; ring

/-- **boundary identity** (`k = 1`): `R_0(b) = ∏τ/∏φ (b) - ∏τ/∏φ (b+2)` -/
theorem boundary_R0 (b t2 t3 t4 : ℂ) (hb : b ≠ 0) (hb1 : 1 + b ≠ 0) (hτ : tauP b t2 t3 t4 ≠ 0)
    (hφ : phP b t2 t3 t4 ≠ 0)
    (hχ : (1 + ph1 b t2 t3 t4) * (1 + ph2 b t2 t3 t4) * (1 + ph3 b t2 t3 t4) * (1 - ph4 b t2 t3 t4) ≠ 0)
    (hY : Y4 1 b t2 t3 t4 ≠ 0) :
    Rt 0 b t2 t3 t4 = tauP b t2 t3 t4 / phP b t2 t3 t4 - tauP (b + 2) t2 t3 t4 / phP (b + 2) t2 t3 t4 := by
  set χ := (1 + ph1 b t2 t3 t4) * (1 + ph2 b t2 t3 t4) * (1 + ph3 b t2 t3 t4) * (1 - ph4 b t2 t3 t4) with hχd
  have hDQ : DQ 2 b t2 t3 t4 = Y4 1 b t2 t3 t4 * χ := by
    simp only [DQ, qq, Q, Y4, L, hχd, Finset.prod_range_succ, Finset.prod_range_zero]; push_cast; ring
  have hLA : LAx 1 b t2 t3 t4 = b * (1 + b) * tauP b t2 t3 t4 := by
    simp only [LAx, L, tauP]; ring
  have hA : Ath 0 b t2 t3 t4 = b * t2 * t3 * t4 * tauP b t2 t3 t4 := by
    simp only [Ath, fA, qq_zero, tauP]; ring
  have hNC : t2 * t3 * t4 * NC (1 / 2) b t2 t3 t4 = 8 * (1 + b) * ((ta1 b t2 t3 t4 + 1) * (ta2 b t2 t3 t4 + 1)
      * (ta3 b t2 t3 t4 + 1) * (ta4 b t2 t3 t4 + 1) * phP b t2 t3 t4 + tauP b t2 t3 t4 * χ) := by
    simp only [NC, ta1, ta2, ta3, ta4, phP, tauP, hχd, ph1, ph2, ph3, ph4]; ring
  have hp2 : phP (b + 2) t2 t3 t4 = -χ := by
    simp only [phP, ph1_s, ph2_s, ph3_s, ph4_s, hχd]; ring
  have ht2 : tauP (b + 2) t2 t3 t4 = (ta1 b t2 t3 t4 + 1) * (ta2 b t2 t3 t4 + 1) * (ta3 b t2 t3 t4 + 1)
      * (ta4 b t2 t3 t4 + 1) := by
    simp only [tauP, ta1_s, ta2_s, ta3_s, ta4_s]
  have hR : Rt 0 b t2 t3 t4 = 2 * Ath 0 b t2 t3 t4 / (phP b t2 t3 t4 * DQ 2 b t2 t3 t4)
      * (NC (1 / 2) b t2 t3 t4 * Y4 1 b t2 t3 t4 / (16 * LAx 1 b t2 t3 t4)) := by
    simp only [Rt, Gt, F4, Bph_eq, ckc, Nat.cast_zero, zero_add, mul_zero, mul_one, one_pow, one_mul]
    rw [show (2 : ℂ) - 1 = 1 by norm_num, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
    ring
  rw [hR, hA, hDQ, hLA, hp2, ht2]
  calc 2 * (b * t2 * t3 * t4 * tauP b t2 t3 t4) / (phP b t2 t3 t4 * (Y4 1 b t2 t3 t4 * χ))
        * (NC (1 / 2) b t2 t3 t4 * Y4 1 b t2 t3 t4 / (16 * (b * (1 + b) * tauP b t2 t3 t4)))
      = (t2 * t3 * t4 * NC (1 / 2) b t2 t3 t4) / (8 * (1 + b) * (phP b t2 t3 t4 * χ)) := by
        field_simp; ring
    _ = _ := by rw [hNC, div_neg, sub_neg_eq_add]; field_simp; ring

/-- **periodicity** `B(b+2) = B(b)` off the real axis (certificate + telescoping + boundary) -/
theorem Bf_per {b t2 t3 t4 : ℂ} (S : Strip b t2 t3 t4) (S2 : Strip (b + 2) t2 t3 t4) (hb : b.im ≠ 0) :
    Bf (b + 2) t2 t3 t4 = Bf b t2 t3 t4 := by
  have i1 := (S_ph1 S).1; have i2 := (S_ph2 S).1; have i3 := (S_ph3 S).1; have i4 := im_ph4 S
  have j1 := (S_ta1 S).1; have j2 := (S_ta2 S).1; have j3 := (S_ta3 S).1; have j4 := (S_ta4 S).1
  have k1 : (ph1 (b + 2) t2 t3 t4).im = b.im / 2 := by rw [ph1_s]; simp [i1]
  have k2 : (ph2 (b + 2) t2 t3 t4).im = b.im / 2 := by rw [ph2_s]; simp [i2]
  have k3 : (ph3 (b + 2) t2 t3 t4).im = b.im / 2 := by rw [ph3_s]; simp [i3]
  have k4 : (ph4 (b + 2) t2 t3 t4).im = -(b.im / 2) := by rw [ph4_s]; simp [i4]
  have hP : phP b t2 t3 t4 ≠ 0 := by
    simp only [phP, ne_eq, mul_eq_zero, not_or]; constructorm* _ ∧ _
    all_goals (apply ne_zero_of_im; simp [i1, i2, i3, i4, hb])
  have hP2 : phP (b + 2) t2 t3 t4 ≠ 0 := by
    simp only [phP, ne_eq, mul_eq_zero, not_or]; constructorm* _ ∧ _
    all_goals (apply ne_zero_of_im; simp [k1, k2, k3, k4, hb])
  have hD := DQ_ne_strip S
  have hD2 := DQ_ne_strip S2
  have hBph : ∀ n, Bph n b t2 t3 t4 ≠ 0 := fun n => by rw [Bph_eq]; exact mul_ne_zero hP (hD n)
  have hBph2 : ∀ n, Bph n (b + 2) t2 t3 t4 ≠ 0 := fun n => by rw [Bph_eq]; exact mul_ne_zero hP2 (hD2 n)
  have hLA : ∀ j : ℕ, LA j b t2 t3 t4 ≠ 0 := by
    intro j; simp only [LA, ne_eq, mul_eq_zero, not_or]; constructorm* _ ∧ _
    all_goals (apply ne_zero_of_im; simp [j1, j2, j3, j4, hb])
  have hLAx : ∀ j : ℕ, LAx ((j : ℂ) + 1 + 1) b t2 t3 t4 ≠ 0 := by
    intro j; simp only [LAx, L, ne_eq, mul_eq_zero, not_or]; constructorm* _ ∧ _
    all_goals (apply ne_zero_of_im; simp [j1, j2, j3, j4, hb])
  have hRB : ∀ j : ℕ, RB (2 * j + 2) b t2 t3 t4 ≠ 0 := by
    intro j; simp only [RB, ne_eq, mul_eq_zero, not_or]; constructorm* _ ∧ _
    all_goals (apply ne_zero_of_im; simp [i1, i2, i3, i4, hb])
  have hstep : ∀ j : ℕ, tm j (b + 2) t2 t3 t4 - tm j b t2 t3 t4
      = sinPh b t2 t3 t4 * (Rt (j + 1) b t2 t3 t4 - Rt j b t2 t3 t4) := by
    intro j
    rw [tm_eq j (b + 2) t2 t3 t4 hP2, tm_eq j b t2 t3 t4 hP, sinPh_shift,
      ← cert_step j b t2 t3 t4 (hBph _) (hBph2 _) (hBph _) (hLA j) (hLAx j) (hRB j)]
    ring
  have hR0 := Rt_tendsto S hP
  have hsum := (tm_summable S2).hasSum.sub (tm_summable S).hasSum
  have hlim : Tendsto (fun N => ∑ j ∈ range N, (tm j (b + 2) t2 t3 t4 - tm j b t2 t3 t4)) atTop
      (𝓝 (sinPh b t2 t3 t4 * (0 - Rt 0 b t2 t3 t4))) := by
    have e : ∀ N, ∑ j ∈ range N, (tm j (b + 2) t2 t3 t4 - tm j b t2 t3 t4)
        = sinPh b t2 t3 t4 * (Rt N b t2 t3 t4 - Rt 0 b t2 t3 t4) := by
      intro N
      rw [Finset.sum_congr rfl (fun j _ => hstep j), ← Finset.mul_sum,
        Finset.sum_range_sub (fun j => Rt j b t2 t3 t4)]
    simp_rw [e]
    exact (hR0.sub_const _).const_mul _
  have heq := tendsto_nhds_unique hsum.tendsto_sum_nat hlim
  have hχ : (1 + ph1 b t2 t3 t4) * (1 + ph2 b t2 t3 t4) * (1 + ph3 b t2 t3 t4) * (1 - ph4 b t2 t3 t4) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]; constructorm* _ ∧ _
    all_goals (apply ne_zero_of_im; simp [i1, i2, i3, i4, hb])
  have hY : Y4 1 b t2 t3 t4 ≠ 0 := by
    simp only [Y4, L, ne_eq, mul_eq_zero, not_or]; constructorm* _ ∧ _
    all_goals (apply ne_zero_of_im; simp [i1, i2, i3, i4, hb])
  have hτ : tauP b t2 t3 t4 ≠ 0 := by
    simp only [tauP, ne_eq, mul_eq_zero, not_or]; constructorm* _ ∧ _
    all_goals (apply ne_zero_of_im; simp [j1, j2, j3, j4, hb])
  have hb0 : b ≠ 0 := ne_zero_of_im hb
  have hb1 : 1 + b ≠ 0 := ne_zero_of_im (by simpa using hb)
  have hbd := boundary_R0 b t2 t3 t4 hb0 hb1 hτ hP hχ hY
  have hg2 : gP (b + 2) t2 t3 t4 = sinPh b t2 t3 t4 / phP (b + 2) t2 t3 t4 := by
    rw [eq_div_iff hP2, gP_mul, sinPh_shift]
  have hg1 : gP b t2 t3 t4 = sinPh b t2 t3 t4 / phP b t2 t3 t4 := by rw [eq_div_iff hP, gP_mul]
  have hts : ∑' j, tm j (b + 2) t2 t3 t4
      = ∑' j, tm j b t2 t3 t4 + sinPh b t2 t3 t4 * (0 - Rt 0 b t2 t3 t4) := by
    rw [← heq]; ring
  simp only [Bf]
  rw [sinT_shift, hts, hg2, hg1, hbd]
  ring

end
end WCU487

section WBKCountSec

/-!
Periodic entire functions of bounded exponential type are trigonometric polynomials; with enough zeros they vanish.
(Shalev arXiv 2610.04770 Prop. 'count'; Guillera's periodicity argument.)  wBK 4 Dec, for mo-487033 and the
Sun-type series ids (regularised WZ / periodicity piece).
-/

open Complex MeasureTheory intervalIntegral Set Filter Topology Polynomial

namespace WBKCount

/-- `exp(-2πik z / L)`. -/
noncomputable def ef (L : ℝ) (k : ℤ) (z : ℂ) : ℂ := Complex.exp (-(2 * Real.pi * I * k) * z / L)

lemma ef_add_L {L : ℝ} (hL : L ≠ 0) (k : ℤ) (z : ℂ) : ef L k (z + L) = ef L k z := by
  unfold ef
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have h : -(2 * Real.pi * I * k) * (z + L) / L
      = -(2 * Real.pi * I * k) * z / L + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
    push_cast
    field_simp
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma norm_ef {L : ℝ} (k : ℤ) (z : ℂ) : ‖ef L k z‖ = Real.exp (2 * Real.pi * k * z.im / L) := by
  unfold ef
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im]

lemma differentiable_ef (L : ℝ) (k : ℤ) : Differentiable ℂ (ef L k) := by
  unfold ef
  fun_prop

/-- The horizontal-line integrals of a periodic entire function times `ef` do not depend on the line. -/
lemma line_eq {B : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (hB : Differentiable ℂ B)
    (hper : ∀ z, B (z + L) = B z) (k : ℤ) (t : ℝ) :
    ∫ s in (0:ℝ)..L, ef L k (s + t * I) * B (s + t * I) = ∫ s in (0:ℝ)..L, ef L k s * B s := by
  set f : ℂ → ℂ := fun z => ef L k z * B z with hfdef
  have hf : Differentiable ℂ f := (differentiable_ef L k).mul hB
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f 0 (L + t * I)
    hf.differentiableOn
  have h1 : ((L : ℂ) + t * I).re = L := by simp
  have h2 : ((L : ℂ) + t * I).im = t := by simp
  rw [h1, h2, Complex.zero_re, Complex.zero_im] at h
  have hp : ∀ y : ℝ, f ((L : ℂ) + y * I) = f (((0 : ℝ) : ℂ) + y * I) := by
    intro y
    simp only [hfdef, ofReal_zero, zero_add]
    have : (L : ℂ) + y * I = y * I + L := by ring
    rw [this, ef_add_L hL.ne', hper]
  have hv : (∫ y : ℝ in (0:ℝ)..t, f ((L : ℂ) + y * I)) = ∫ y : ℝ in (0:ℝ)..t, f (((0:ℝ) : ℂ) + y * I) :=
    intervalIntegral.integral_congr (fun y _ => hp y)
  rw [hv] at h
  have h3 : (∫ x : ℝ in (0:ℝ)..L, f ((x : ℂ) + ((0:ℝ) : ℂ) * I)) = ∫ x : ℝ in (0:ℝ)..L, f x := by
    apply intervalIntegral.integral_congr
    intro x _
    simp
  rw [h3] at h
  have h4 : (∫ x : ℝ in (0:ℝ)..L, f ((x : ℂ) + t * I)) = ∫ x : ℝ in (0:ℝ)..L, f x := by
    linear_combination -h
  simpa [hfdef] using h4

lemma norm_line_le {B : ℂ → ℂ} {L C a : ℝ} (hL : 0 < L)
    (hgr : ∀ z : ℂ, ‖B z‖ ≤ C * Real.exp (a * |z.im|)) (k : ℤ) (t : ℝ) :
    ‖∫ s in (0:ℝ)..L, ef L k (s + t * I) * B (s + t * I)‖
      ≤ Real.exp (2 * Real.pi * k * t / L) * (C * Real.exp (a * |t|)) * L := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := L) (C := Real.exp (2 * Real.pi * k * t / L) * (C * Real.exp (a * |t|)))
    (f := fun s : ℝ => ef L k (s + t * I) * B (s + t * I)) ?_
  · simpa [abs_of_pos hL] using this
  intro x _
  rw [norm_mul, norm_ef]
  have him : ((x : ℂ) + t * I).im = t := by simp
  rw [him]
  gcongr
  simpa [him] using hgr ((x : ℂ) + t * I)

lemma eq_zero_of_le_exp {x M c : ℝ} (hc : 0 < c) (h : ∀ T : ℝ, 0 ≤ T → x ≤ M * Real.exp (-(c * T))) :
    x ≤ 0 := by
  have ht : Tendsto (fun T : ℝ => M * Real.exp (-(c * T))) atTop (𝓝 (M * 0)) := by
    apply Tendsto.const_mul
    apply Real.tendsto_exp_atBot.comp
    apply tendsto_neg_atTop_atBot.comp
    exact tendsto_id.const_mul_atTop hc
  rw [mul_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  exact h T hT

/-- High Fourier coefficients vanish. -/
lemma coeff_zero {B : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (hB : Differentiable ℂ B)
    (hper : ∀ z, B (z + L) = B z) (K : ℕ) (C a : ℝ) (ha : a * L < 2 * Real.pi * (K + 1))
    (hgr : ∀ z : ℂ, ‖B z‖ ≤ C * Real.exp (a * |z.im|)) (k : ℤ) (hk : (K : ℤ) < |k|) :
    ∫ s in (0:ℝ)..L, ef L k s * B s = 0 := by
  rw [← norm_le_zero_iff]
  have hk' : ((K : ℝ) + 1) ≤ |(k : ℝ)| := by
    have : (K : ℤ) + 1 ≤ |k| := hk
    have h2 : ((K : ℤ) + 1 : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast this
    simpa [Int.cast_abs] using h2
  have hpos : 0 < 2 * Real.pi * |(k : ℝ)| / L - a := by
    rw [sub_pos, lt_div_iff₀ hL]
    have : 2 * Real.pi * ((K : ℝ) + 1) ≤ 2 * Real.pi * |(k : ℝ)| := by
      apply mul_le_mul_of_nonneg_left hk' (by positivity)
    linarith
  apply eq_zero_of_le_exp hpos (M := C * L)
  intro T hT
  rcases lt_or_gt_of_ne (show (k : ℝ) ≠ 0 by
      intro h0; rw [h0, abs_zero] at hk'; linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]) with hneg | hposk
  · -- k < 0: use the line Im = T
    have hle := norm_line_le (B := B) hL hgr k T
    rw [line_eq hL hB hper k T] at hle
    refine hle.trans (le_of_eq ?_)
    rw [abs_of_neg hneg, abs_of_nonneg hT]
    rw [show Real.exp (2 * Real.pi * k * T / L) * (C * Real.exp (a * T)) * L
        = C * L * (Real.exp (2 * Real.pi * k * T / L) * Real.exp (a * T)) by ring, ← Real.exp_add]
    congr 2
    field_simp
    ring
  · -- k > 0: use the line Im = -T
    have hle := norm_line_le (B := B) hL hgr k (-T)
    rw [line_eq hL hB hper k (-T)] at hle
    refine hle.trans (le_of_eq ?_)
    rw [abs_of_pos hposk, abs_neg, abs_of_nonneg hT]
    rw [show Real.exp (2 * Real.pi * k * -T / L) * (C * Real.exp (a * T)) * L
        = C * L * (Real.exp (2 * Real.pi * k * -T / L) * Real.exp (a * T)) by ring, ← Real.exp_add]
    congr 2
    field_simp
    ring

/-- **Periodicity count** (real form): an entire `L`-periodic function of exponential type
`a < 2π(K+1)/L` in the imaginary direction that vanishes at `2K+1` real points, pairwise distinct
modulo `L`, vanishes on `ℝ`. -/
theorem periodic_count {B : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (hB : Differentiable ℂ B)
    (hper : ∀ z, B (z + L) = B z) (K : ℕ) (C a : ℝ) (ha : a * L < 2 * Real.pi * (K + 1))
    (hgr : ∀ z : ℂ, ‖B z‖ ≤ C * Real.exp (a * |z.im|))
    (x : Fin (2 * K + 1) → ℝ) (hx : ∀ i j, i ≠ j → ∀ m : ℤ, x i - x j ≠ m * L)
    (hz : ∀ i, B (x i) = 0) : ∀ y : ℝ, B y = 0 := by
  have : Fact (0 < L) := ⟨hL⟩
  have hgper : Function.Periodic (fun s : ℝ => B s) L := by
    intro s
    simp only
    push_cast
    exact hper s
  let F : C(AddCircle L, ℂ) :=
    ⟨hgper.lift, continuous_coinduced_dom.mpr (hB.continuous.comp continuous_ofReal)⟩
  have hFs : ∀ s : ℝ, F s = B s := by
    intro s
    simp only [F, ContinuousMap.coe_mk, Function.Periodic.lift_coe]
  have hFc : ∀ n : ℤ, fourierCoeff F n = (1 / L : ℂ) * ∫ s in (0:ℝ)..L, ef L n s * B s := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral F n 0, zero_add]
    have hpt : ∀ s : ℝ, fourier (-n) (s : AddCircle L) • F s = ef L n s * B s := by
      intro s
      rw [fourier_coe_apply, smul_eq_mul, hFs]
      unfold ef
      congr 2
      push_cast
      ring
    rw [intervalIntegral.integral_congr (fun s _ => hpt s), Complex.real_smul]
    push_cast
    ring
  set s : Finset ℤ := (Finset.range (2 * K + 1)).image (fun j : ℕ => (j : ℤ) - K) with hsdef
  have hout : ∀ n ∉ s, fourierCoeff F n = 0 := by
    intro n hn
    have hk : (K : ℤ) < |n| := by
      by_contra hle
      push Not at hle
      have hb := abs_le.mp hle
      apply hn
      rw [hsdef, Finset.mem_image]
      refine ⟨(n + K).toNat, ?_, ?_⟩
      · rw [Finset.mem_range, Int.toNat_lt (by omega)]
        push_cast
        omega
      · rw [Int.toNat_of_nonneg (by omega)]
        ring
    rw [hFc n, coeff_zero hL hB hper K C a ha hgr n hk, mul_zero]
  have hsum : Summable (fourierCoeff F) := summable_of_ne_finset_zero hout
  have hrep : ∀ y : ℝ, B y = ∑ n ∈ s, fourierCoeff F n * Complex.exp (2 * Real.pi * I * n * y / L) := by
    intro y
    have h1 := has_pointwise_sum_fourier_series_of_summable hsum (y : AddCircle L)
    have h2 : HasSum (fun i => fourierCoeff F i • fourier i (y : AddCircle L))
        (∑ n ∈ s, fourierCoeff F n • fourier n (y : AddCircle L)) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hout n hn])
    have h3 := h1.unique h2
    rw [hFs] at h3
    rw [h3]
    apply Finset.sum_congr rfl
    intro n _
    rw [smul_eq_mul, fourier_coe_apply]
  have hinjK : Set.InjOn (fun j : ℕ => (j : ℤ) - K) (Finset.range (2 * K + 1) : Set ℕ) := by
    intro i _ j _ hij
    simp only at hij
    omega
  set c : ℕ → ℂ := fun j => fourierCoeff F ((j : ℤ) - K) with hc
  set q : ℝ → ℂ := fun y => Complex.exp (2 * Real.pi * I * y / L) with hq
  set E : ℝ → ℂ := fun y => Complex.exp (-(2 * Real.pi * I * K * y / L)) with hE
  set Q : ℂ[X] := ∑ j ∈ Finset.range (2 * K + 1), Polynomial.C (c j) * X ^ j with hQ
  have hBQ : ∀ y : ℝ, B y = E y * Q.eval (q y) := by
    intro y
    rw [hrep y, hsdef, Finset.sum_image hinjK, hQ, Polynomial.eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hc, hq, hE, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hdeg : Q.natDegree ≤ 2 * K := by
    rw [hQ]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    rw [Finset.mem_range] at hj
    exact (Polynomial.natDegree_C_mul_X_pow_le (c j) j).trans (by omega)
  have hinj : Function.Injective (fun i : Fin (2 * K + 1) => q (x i)) := by
    intro i j hij
    by_contra hne
    simp only [hq] at hij
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hij
    apply hx i j hne m
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, Complex.I_ne_zero]
    have e1 : (2 * Real.pi * I * (x i : ℂ) / L) * L = 2 * Real.pi * I * (x i : ℂ) :=
      div_mul_cancel₀ _ hL'
    have e2 : (2 * Real.pi * I * (x j : ℂ) / L) * L = 2 * Real.pi * I * (x j : ℂ) :=
      div_mul_cancel₀ _ hL'
    have hm' : (2 * Real.pi * I : ℂ) * ((x i : ℂ) - x j) = (2 * Real.pi * I : ℂ) * (m * L) := by
      linear_combination (L : ℂ) * hm - e1 + e2
    have := mul_left_cancel₀ h2pi hm'
    exact_mod_cast this
  have heval : ∀ i : Fin (2 * K + 1), Q.eval (q (x i)) = 0 := by
    intro i
    have h0 := hz i
    rw [hBQ] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hinj heval
    (by rw [Fintype.card_fin]; omega)
  intro y
  rw [hBQ y, hQ0, Polynomial.eval_zero, mul_zero]


/-! ### Strip version: `B` only holomorphic on the closed strip `0 ≤ re z ≤ L`. -/

/-- The closed vertical strip `0 ≤ re z ≤ L`. -/
def strip (L : ℝ) : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ L}

lemma line_eq_strip {B : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (hB : DifferentiableOn ℂ B (strip L))
    (hper : ∀ y : ℝ, B (y * I + L) = B (y * I)) (k : ℤ) (t : ℝ) :
    ∫ s in (0:ℝ)..L, ef L k (s + t * I) * B (s + t * I) = ∫ s in (0:ℝ)..L, ef L k s * B s := by
  set f : ℂ → ℂ := fun z => ef L k z * B z with hfdef
  have hsub : (Set.uIcc (0:ℂ).re ((L : ℂ) + t * I).re ×ℂ Set.uIcc (0:ℂ).im ((L : ℂ) + t * I).im)
      ⊆ strip L := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    have h1 : ((L : ℂ) + t * I).re = L := by simp
    rw [h1, Complex.zero_re, Set.uIcc_of_le hL.le] at hz
    exact ⟨hz.1.1, hz.1.2⟩
  have hf : DifferentiableOn ℂ f (strip L) :=
    ((differentiable_ef L k).differentiableOn).mul hB
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f 0 (L + t * I)
    (hf.mono hsub)
  have h1 : ((L : ℂ) + t * I).re = L := by simp
  have h2 : ((L : ℂ) + t * I).im = t := by simp
  rw [h1, h2, Complex.zero_re, Complex.zero_im] at h
  have hp : ∀ y : ℝ, f ((L : ℂ) + y * I) = f (((0 : ℝ) : ℂ) + y * I) := by
    intro y
    simp only [hfdef, ofReal_zero, zero_add]
    have : (L : ℂ) + y * I = y * I + L := by ring
    rw [this, ef_add_L hL.ne', hper]
  have hv : (∫ y : ℝ in (0:ℝ)..t, f ((L : ℂ) + y * I))
      = ∫ y : ℝ in (0:ℝ)..t, f (((0:ℝ) : ℂ) + y * I) :=
    intervalIntegral.integral_congr (fun y _ => hp y)
  rw [hv] at h
  have h3 : (∫ x : ℝ in (0:ℝ)..L, f ((x : ℂ) + ((0:ℝ) : ℂ) * I)) = ∫ x : ℝ in (0:ℝ)..L, f x := by
    apply intervalIntegral.integral_congr
    intro x _
    simp
  rw [h3] at h
  have h4 : (∫ x : ℝ in (0:ℝ)..L, f ((x : ℂ) + t * I)) = ∫ x : ℝ in (0:ℝ)..L, f x := by
    linear_combination -h
  simpa [hfdef] using h4

lemma norm_line_le_strip {B : ℂ → ℂ} {L C a : ℝ} (hL : 0 < L)
    (hgr : ∀ z : ℂ, z ∈ strip L → ‖B z‖ ≤ C * Real.exp (a * |z.im|)) (k : ℤ) (t : ℝ) :
    ‖∫ s in (0:ℝ)..L, ef L k (s + t * I) * B (s + t * I)‖
      ≤ Real.exp (2 * Real.pi * k * t / L) * (C * Real.exp (a * |t|)) * L := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := L) (C := Real.exp (2 * Real.pi * k * t / L) * (C * Real.exp (a * |t|)))
    (f := fun s : ℝ => ef L k (s + t * I) * B (s + t * I)) ?_
  · simpa [abs_of_pos hL] using this
  intro x hx
  rw [Set.uIoc_of_le hL.le] at hx
  rw [norm_mul, norm_ef]
  have him : ((x : ℂ) + t * I).im = t := by simp
  rw [him]
  gcongr
  have hmem : ((x : ℂ) + t * I) ∈ strip L := by
    have hre : ((x : ℂ) + t * I).re = x := by simp
    show 0 ≤ ((x : ℂ) + t * I).re ∧ ((x : ℂ) + t * I).re ≤ L
    rw [hre]
    exact ⟨hx.1.le, hx.2⟩
  simpa [him] using hgr _ hmem

lemma coeff_zero_strip {B : ℂ → ℂ} {L : ℝ} (hL : 0 < L) (hB : DifferentiableOn ℂ B (strip L))
    (hper : ∀ y : ℝ, B (y * I + L) = B (y * I)) (K : ℕ) (C a : ℝ)
    (ha : a * L < 2 * Real.pi * (K + 1))
    (hgr : ∀ z : ℂ, z ∈ strip L → ‖B z‖ ≤ C * Real.exp (a * |z.im|)) (k : ℤ)
    (hk : (K : ℤ) < |k|) :
    ∫ s in (0:ℝ)..L, ef L k s * B s = 0 := by
  rw [← norm_le_zero_iff]
  have hk' : ((K : ℝ) + 1) ≤ |(k : ℝ)| := by
    have : (K : ℤ) + 1 ≤ |k| := hk
    have h2 : ((K : ℤ) + 1 : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast this
    simpa [Int.cast_abs] using h2
  have hpos : 0 < 2 * Real.pi * |(k : ℝ)| / L - a := by
    rw [sub_pos, lt_div_iff₀ hL]
    have : 2 * Real.pi * ((K : ℝ) + 1) ≤ 2 * Real.pi * |(k : ℝ)| := by
      apply mul_le_mul_of_nonneg_left hk' (by positivity)
    linarith
  apply eq_zero_of_le_exp hpos (M := C * L)
  intro T hT
  rcases lt_or_gt_of_ne (show (k : ℝ) ≠ 0 by
      intro h0; rw [h0, abs_zero] at hk'; linarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)])
    with hneg | hposk
  · have hle := norm_line_le_strip (B := B) hL hgr k T
    rw [line_eq_strip hL hB hper k T] at hle
    refine hle.trans (le_of_eq ?_)
    rw [abs_of_neg hneg, abs_of_nonneg hT]
    rw [show Real.exp (2 * Real.pi * k * T / L) * (C * Real.exp (a * T)) * L
        = C * L * (Real.exp (2 * Real.pi * k * T / L) * Real.exp (a * T)) by ring, ← Real.exp_add]
    congr 2
    field_simp
    ring
  · have hle := norm_line_le_strip (B := B) hL hgr k (-T)
    rw [line_eq_strip hL hB hper k (-T)] at hle
    refine hle.trans (le_of_eq ?_)
    rw [abs_of_pos hposk, abs_neg, abs_of_nonneg hT]
    rw [show Real.exp (2 * Real.pi * k * -T / L) * (C * Real.exp (a * T)) * L
        = C * L * (Real.exp (2 * Real.pi * k * -T / L) * Real.exp (a * T)) by ring,
      ← Real.exp_add]
    congr 2
    field_simp
    ring

/-- **Periodicity count, strip form** (what Guillera/Shalev periodicity proofs need): `B` holomorphic
on the closed strip `0 ≤ re z ≤ L`, `B(iy + L) = B(iy)`, exponential type `a < 2π(K+1)/L` on the
strip, and `2K+1` distinct zeros in `[0, L)`  imply  `B = 0` on `[0, L]`. -/
theorem periodic_count_strip {B : ℂ → ℂ} {L : ℝ} (hL : 0 < L)
    (hB : DifferentiableOn ℂ B (strip L))
    (hper : ∀ y : ℝ, B (y * I + L) = B (y * I)) (K : ℕ) (C a : ℝ)
    (ha : a * L < 2 * Real.pi * (K + 1))
    (hgr : ∀ z : ℂ, z ∈ strip L → ‖B z‖ ≤ C * Real.exp (a * |z.im|))
    (x : Fin (2 * K + 1) → ℝ) (hxI : ∀ i, x i ∈ Set.Ico 0 L) (hxinj : Function.Injective x)
    (hz : ∀ i, B (x i) = 0) : ∀ y ∈ Set.Icc 0 L, B y = 0 := by
  have : Fact (0 < L) := ⟨hL⟩
  have hper0 : B (L : ℂ) = B 0 := by
    have := hper 0
    simpa using this
  have hB0 : (fun s : ℝ => B s) 0 = (fun s : ℝ => B s) (0 + L) := by
    simp only [ofReal_zero, zero_add]
    exact hper0.symm
  have hcont : ContinuousOn (fun s : ℝ => B s) (Set.Icc 0 (0 + L)) := by
    refine hB.continuousOn.comp continuous_ofReal.continuousOn ?_
    intro s hs
    rw [zero_add] at hs
    show 0 ≤ (s : ℂ).re ∧ (s : ℂ).re ≤ L
    simp only [Complex.ofReal_re]
    exact ⟨hs.1, hs.2⟩
  let F : C(AddCircle L, ℂ) :=
    ⟨AddCircle.liftIco L 0 (fun s : ℝ => B s), AddCircle.liftIco_continuous hB0 hcont⟩
  have hFs : ∀ s ∈ Set.Ico (0:ℝ) L, F s = B s := by
    intro s hs
    show AddCircle.liftIco L 0 (fun s : ℝ => B s) s = B s
    rw [AddCircle.liftIco_coe_apply (by rw [zero_add]; exact hs)]
  have hFc : ∀ n : ℤ, fourierCoeff F n = (1 / L : ℂ) * ∫ s in (0:ℝ)..L, ef L n s * B s := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral F n 0, zero_add]
    have hpt : ∀ s ∈ Set.Ioo (0:ℝ) L, fourier (-n) (s : AddCircle L) • F s = ef L n s * B s := by
      intro s hs
      rw [fourier_coe_apply, smul_eq_mul, hFs s ⟨hs.1.le, hs.2⟩]
      unfold ef
      congr 2
      push_cast
      ring
    rw [intervalIntegral.integral_congr_Ioo_of_le hL.le (fun s hs => hpt s hs), Complex.real_smul]
    push_cast
    ring
  set s : Finset ℤ := (Finset.range (2 * K + 1)).image (fun j : ℕ => (j : ℤ) - K) with hsdef
  have hout : ∀ n ∉ s, fourierCoeff F n = 0 := by
    intro n hn
    have hk : (K : ℤ) < |n| := by
      by_contra hle
      push Not at hle
      have hb := abs_le.mp hle
      apply hn
      rw [hsdef, Finset.mem_image]
      refine ⟨(n + K).toNat, ?_, ?_⟩
      · rw [Finset.mem_range, Int.toNat_lt (by omega)]
        push_cast
        omega
      · rw [Int.toNat_of_nonneg (by omega)]
        ring
    rw [hFc n, coeff_zero_strip hL hB hper K C a ha hgr n hk, mul_zero]
  have hsum : Summable (fourierCoeff F) := summable_of_ne_finset_zero hout
  have hrep : ∀ y ∈ Set.Ico (0:ℝ) L,
      B y = ∑ n ∈ s, fourierCoeff F n * Complex.exp (2 * Real.pi * I * n * y / L) := by
    intro y hy
    have h1 := has_pointwise_sum_fourier_series_of_summable hsum (y : AddCircle L)
    have h2 : HasSum (fun i => fourierCoeff F i • fourier i (y : AddCircle L))
        (∑ n ∈ s, fourierCoeff F n • fourier n (y : AddCircle L)) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp [hout n hn])
    have h3 := h1.unique h2
    rw [hFs y hy] at h3
    rw [h3]
    apply Finset.sum_congr rfl
    intro n _
    rw [smul_eq_mul, fourier_coe_apply]
  have hinjK : Set.InjOn (fun j : ℕ => (j : ℤ) - K) (Finset.range (2 * K + 1) : Set ℕ) := by
    intro i _ j _ hij
    simp only at hij
    omega
  set c : ℕ → ℂ := fun j => fourierCoeff F ((j : ℤ) - K) with hc
  set q : ℝ → ℂ := fun y => Complex.exp (2 * Real.pi * I * y / L) with hq
  set E : ℝ → ℂ := fun y => Complex.exp (-(2 * Real.pi * I * K * y / L)) with hE
  set Q : ℂ[X] := ∑ j ∈ Finset.range (2 * K + 1), Polynomial.C (c j) * X ^ j with hQ
  have hBQ : ∀ y ∈ Set.Ico (0:ℝ) L, B y = E y * Q.eval (q y) := by
    intro y hy
    rw [hrep y hy, hsdef, Finset.sum_image hinjK, hQ, Polynomial.eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hc, hq, hE, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hinj : Function.Injective (fun i : Fin (2 * K + 1) => q (x i)) := by
    intro i j hij
    simp only [hq] at hij
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hij
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, Complex.I_ne_zero]
    have e1 : (2 * Real.pi * I * (x i : ℂ) / L) * L = 2 * Real.pi * I * (x i : ℂ) :=
      div_mul_cancel₀ _ hL'
    have e2 : (2 * Real.pi * I * (x j : ℂ) / L) * L = 2 * Real.pi * I * (x j : ℂ) :=
      div_mul_cancel₀ _ hL'
    have hm' : (2 * Real.pi * I : ℂ) * ((x i : ℂ) - x j) = (2 * Real.pi * I : ℂ) * (m * L) := by
      linear_combination (L : ℂ) * hm - e1 + e2
    have hc' := mul_left_cancel₀ h2pi hm'
    have hreal : x i - x j = m * L := by exact_mod_cast hc'
    have hi := hxI i
    have hj := hxI j
    have hm0 : m = 0 := by
      have hlt : |(m : ℝ) * L| < L := by
        rw [← hreal, abs_lt]
        constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]
      rw [abs_mul, abs_of_pos hL] at hlt
      have h1 : |(m : ℝ)| < 1 := by
        by_contra hge
        push Not at hge
        nlinarith
      have h2 : |m| < 1 := by exact_mod_cast h1
      have h3 := abs_lt.mp h2
      omega
    apply hxinj
    rw [hm0] at hreal
    simp only [Int.cast_zero, zero_mul] at hreal
    linarith
  have heval : ∀ i : Fin (2 * K + 1), Q.eval (q (x i)) = 0 := by
    intro i
    have h0 := hz i
    rw [hBQ _ (hxI i)] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
  have hdeg : Q.natDegree ≤ 2 * K := by
    rw [hQ]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    rw [Finset.mem_range] at hj
    exact (Polynomial.natDegree_C_mul_X_pow_le (c j) j).trans (by omega)
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hinj heval
    (by rw [Fintype.card_fin]; omega)
  have hzero : ∀ y ∈ Set.Ico (0:ℝ) L, B y = 0 := by
    intro y hy
    rw [hBQ y hy, hQ0, Polynomial.eval_zero, mul_zero]
  intro y hy
  rcases eq_or_lt_of_le hy.2 with hyL | hyL
  · rw [hyL, hper0]
    have := hzero 0 ⟨le_refl _, hL⟩
    simpa using this
  · exact hzero y ⟨hy.1, hyL⟩

end WBKCount
end WBKCountSec


/-! wCU (mo-487033, plan steps L6-L10): `B` is holomorphic on the strip, of exponential type `2π+1`,
2-periodic, has 5 (trivial) zeros mod 2 for generic real `t`, hence vanishes on the strip. -/

namespace WCU487
noncomputable section
open Finset Filter Topology

/-! ### differentiability, generic in the coordinate functions -/
theorem d_qq {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) : Differentiable ℂ (fun z => qq (f z) n) := by
  induction n with
  | zero => simp only [qq_zero]; exact differentiable_const 1
  | succ n ih =>
    simp only [qq_succ]
    exact ih.mul (by fun_prop)

theorem d_fA {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) : Differentiable ℂ (fun z => fA n (f z)) := by
  simp only [fA]; exact hf.mul (d_qq hf n)

section dif
variable {f1 f2 f3 f4 : ℂ → ℂ} (h1 : Differentiable ℂ f1) (h2 : Differentiable ℂ f2)
  (h3 : Differentiable ℂ f3) (h4 : Differentiable ℂ f4)
include h1 h2 h3 h4

theorem d_ph1 : Differentiable ℂ (fun z => ph1 (f1 z) (f2 z) (f3 z) (f4 z)) := by unfold ph1; fun_prop
theorem d_ph2 : Differentiable ℂ (fun z => ph2 (f1 z) (f2 z) (f3 z) (f4 z)) := by unfold ph2; fun_prop
theorem d_ph3 : Differentiable ℂ (fun z => ph3 (f1 z) (f2 z) (f3 z) (f4 z)) := by unfold ph3; fun_prop
theorem d_ph4 : Differentiable ℂ (fun z => ph4 (f1 z) (f2 z) (f3 z) (f4 z)) := by unfold ph4; fun_prop
theorem d_ta1 : Differentiable ℂ (fun z => ta1 (f1 z) (f2 z) (f3 z) (f4 z)) := by unfold ta1; fun_prop
theorem d_ta2 : Differentiable ℂ (fun z => ta2 (f1 z) (f2 z) (f3 z) (f4 z)) := by unfold ta2; fun_prop
theorem d_ta3 : Differentiable ℂ (fun z => ta3 (f1 z) (f2 z) (f3 z) (f4 z)) := by unfold ta3; fun_prop
theorem d_ta4 : Differentiable ℂ (fun z => ta4 (f1 z) (f2 z) (f3 z) (f4 z)) := by unfold ta4; fun_prop

theorem d_Ath (j : ℕ) : Differentiable ℂ (fun z => Ath j (f1 z) (f2 z) (f3 z) (f4 z)) := by
  simp only [Ath]
  exact (((((((d_fA h1 j).mul (d_fA h2 j)).mul (d_fA h3 j)).mul (d_fA h4 j)).mul
    (d_fA (d_ta1 h1 h2 h3 h4) j)).mul (d_fA (d_ta2 h1 h2 h3 h4) j)).mul (d_fA (d_ta3 h1 h2 h3 h4) j)).mul
    (d_fA (d_ta4 h1 h2 h3 h4) j)

theorem d_DQ (n : ℕ) : Differentiable ℂ (fun z => DQ n (f1 z) (f2 z) (f3 z) (f4 z)) := by
  simp only [DQ]
  exact (((d_qq (d_ph1 h1 h2 h3 h4) n).mul (d_qq (d_ph2 h1 h2 h3 h4) n)).mul (d_qq (d_ph3 h1 h2 h3 h4) n)).mul
    (d_qq (d_ph4 h1 h2 h3 h4) n)

theorem d_Pk (j : ℕ) : Differentiable ℂ (fun z => Pk ((j : ℂ) + 1) (ph1 (f1 z) (f2 z) (f3 z) (f4 z))
    (ph2 (f1 z) (f2 z) (f3 z) (f4 z)) (ph3 (f1 z) (f2 z) (f3 z) (f4 z)) (ph4 (f1 z) (f2 z) (f3 z) (f4 z))) := by
  simp only [Pk, PC, es1, es2, es3, es4, ph1, ph2, ph3, ph4]; fun_prop

theorem d_gP : Differentiable ℂ (fun z => gP (f1 z) (f2 z) (f3 z) (f4 z)) := by
  have hg := gs_diff
  simp only [gP, ph1, ph2, ph3, ph4]; fun_prop

theorem d_tauP : Differentiable ℂ (fun z => tauP (f1 z) (f2 z) (f3 z) (f4 z)) := by
  simp only [tauP, ta1, ta2, ta3, ta4]; fun_prop

theorem d_sinT : Differentiable ℂ (fun z => sinT (f1 z) (f2 z) (f3 z) (f4 z)) := by
  simp only [sinT, ta1, ta2, ta3, ta4]; fun_prop

theorem d_phP : Differentiable ℂ (fun z => phP (f1 z) (f2 z) (f3 z) (f4 z)) := by
  simp only [phP, ph1, ph2, ph3, ph4]; fun_prop

theorem d_tm (j : ℕ) (z : ℂ) (hD : DQ (2 * j + 2) (f1 z) (f2 z) (f3 z) (f4 z) ≠ 0) :
    DifferentiableAt ℂ (fun z => tm j (f1 z) (f2 z) (f3 z) (f4 z)) z := by
  simp only [tm]
  exact ((((d_Ath h1 h2 h3 h4 j).const_mul (ckc j)).mul ((d_Pk h1 h2 h3 h4 j).mul (d_gP h1 h2 h3 h4))).differentiableAt).div
    (d_DQ h1 h2 h3 h4 (2 * j + 2)).differentiableAt hD

end dif

/-! ### general bounds -/
theorem Kt_nonneg : 0 ≤ Kt := by unfold Kt; have := NBr_nonneg; positivity
theorem Z13_nonneg : 0 ≤ Z13 := tsum_nonneg fun n => by positivity

theorem xiP_le (b t2 t3 t4 : ℂ) : ‖xiP b t2 t3 t4‖ ≤ (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖) ^ 8 := by
  set R := 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ with hR
  clear_value R
  have q1 := nta1 b t2 t3 t4; have q2 := nta2 b t2 t3 t4; have q3 := nta3 b t2 t3 t4
  have q4 := nta4 b t2 t3 t4
  rw [← hR] at q1 q2 q3 q4
  have hb : ‖b‖ ≤ R := by rw [hR]; linarith [norm_nonneg t2, norm_nonneg t3, norm_nonneg t4]
  have p2 : ‖t2‖ ≤ R := by rw [hR]; linarith [norm_nonneg b, norm_nonneg t3, norm_nonneg t4]
  have p3 : ‖t3‖ ≤ R := by rw [hR]; linarith [norm_nonneg b, norm_nonneg t2, norm_nonneg t4]
  have p4 : ‖t4‖ ≤ R := by rw [hR]; linarith [norm_nonneg b, norm_nonneg t2, norm_nonneg t3]
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  simp only [xiP, norm_mul]
  calc _ ≤ R * R * R * R * R * R * R * R := by gcongr
    _ = R ^ 8 := by ring

theorem tauP_le (b t2 t3 t4 : ℂ) : ‖tauP b t2 t3 t4‖ ≤ (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖) ^ 4 := by
  set R := 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ with hR
  clear_value R
  have q1 := nta1 b t2 t3 t4; have q2 := nta2 b t2 t3 t4; have q3 := nta3 b t2 t3 t4
  have q4 := nta4 b t2 t3 t4
  rw [← hR] at q1 q2 q3 q4
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  simp only [tauP, norm_mul]
  calc _ ≤ R * R * R * R := by gcongr
    _ = R ^ 4 := by ring

theorem gs_le_R (z : ℂ) (R : ℝ) (h : ‖z‖ ≤ R) : ‖gs z‖ ≤ Cg * Real.exp (Real.pi * R) := by
  refine (gs_le z).trans ?_
  have := Complex.abs_im_le_norm z
  have hC : 0 ≤ Cg := le_trans zero_le_one Cg_one
  gcongr
  linarith

theorem gP_le_R (b t2 t3 t4 : ℂ) :
    ‖gP b t2 t3 t4‖ ≤ (Cg * Real.exp (Real.pi * (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖))) ^ 4 := by
  have hC : 0 ≤ Cg := le_trans zero_le_one Cg_one
  simp only [gP, norm_mul]
  have a1 := gs_le_R _ _ (nph1 b t2 t3 t4); have a2 := gs_le_R _ _ (nph2 b t2 t3 t4)
  have a3 := gs_le_R _ _ (nph3 b t2 t3 t4); have a4 := gs_le_R _ _ (nph4 b t2 t3 t4)
  calc _ ≤ (Cg * Real.exp (Real.pi * (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖)))
        * (Cg * Real.exp (Real.pi * (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖)))
        * (Cg * Real.exp (Real.pi * (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖)))
        * (Cg * Real.exp (Real.pi * (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖))) := by gcongr
    _ = _ := by ring

section stripb
variable {b t2 t3 t4 : ℂ} (S : Strip b t2 t3 t4)
include S

theorem gP_le_strip : ‖gP b t2 t3 t4‖ ≤ Cg ^ 4 * Real.exp (2 * Real.pi * |b.im|) := by
  have i1 := (S_ph1 S).1; have i2 := (S_ph2 S).1; have i3 := (S_ph3 S).1; have i4 := im_ph4 S
  have e : ∀ z : ℂ, |z.im| = |b.im| / 2 → ‖gs z‖ ≤ Cg * Real.exp (Real.pi * (|b.im| / 2)) := by
    intro z hz; rw [← hz]; exact gs_le z
  have a1 := e _ (by rw [i1, abs_div, abs_two])
  have a2 := e _ (by rw [i2, abs_div, abs_two])
  have a3 := e _ (by rw [i3, abs_div, abs_two])
  have a4 := e _ (by rw [i4, abs_neg, abs_div, abs_two])
  simp only [gP, norm_mul]
  have hC : 0 ≤ Cg := le_trans zero_le_one Cg_one
  calc _ ≤ (Cg * Real.exp (Real.pi * (|b.im| / 2))) * (Cg * Real.exp (Real.pi * (|b.im| / 2)))
        * (Cg * Real.exp (Real.pi * (|b.im| / 2))) * (Cg * Real.exp (Real.pi * (|b.im| / 2))) := by gcongr
    _ = Cg ^ 4 * (Real.exp (Real.pi * (|b.im| / 2)) ^ 4) := by ring
    _ = _ := by rw [← Real.exp_nat_mul]; congr 2; push_cast; ring

theorem sinT_le_strip : ‖sinT b t2 t3 t4‖ ≤ Real.exp (2 * Real.pi * |b.im|) := by
  have j1 := (S_ta1 S).1; have j2 := (S_ta2 S).1; have j3 := (S_ta3 S).1; have j4 := (S_ta4 S).1
  have e : ∀ z : ℂ, z.im = b.im / 2 → ‖Complex.sin (↑Real.pi * z)‖ ≤ Real.exp (Real.pi * (|b.im| / 2)) := by
    intro z hz
    refine (norm_sin_le _).trans (le_of_eq ?_)
    congr 1
    simp [hz, abs_mul, abs_of_pos Real.pi_pos, abs_div]
  have a1 := e _ j1; have a2 := e _ j2; have a3 := e _ j3; have a4 := e _ j4
  simp only [sinT, norm_mul]
  calc _ ≤ Real.exp (Real.pi * (|b.im| / 2)) * Real.exp (Real.pi * (|b.im| / 2))
        * Real.exp (Real.pi * (|b.im| / 2)) * Real.exp (Real.pi * (|b.im| / 2)) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

end stripb

/-! ### the strip `|Re b| < 11/10` -/
def Ub : Set ℂ := Set.Ioo (-(11 / 10 : ℝ)) (11 / 10) ×ℂ Set.univ

theorem Ub_open : IsOpen Ub := isOpen_Ioo.reProdIm isOpen_univ

theorem mem_Ub {b : ℂ} : b ∈ Ub ↔ |b.re| < 11 / 10 := by
  simp [Ub, Complex.mem_reProdIm, abs_lt]

theorem Ub_conv : Convex ℝ Ub := by
  have e : Ub = Complex.reLm ⁻¹' Set.Ioo (-(11 / 10 : ℝ)) (11 / 10) := by
    ext z; simp [Ub, Complex.mem_reProdIm]
  rw [e]; exact (convex_Ioo _ _).linear_preimage _

theorem strip_of {b : ℂ} (hb : |b.re| ≤ 11 / 10) {r2 r3 r4 : ℝ} (h2 : |r2| ≤ 1 / 30) (h3 : |r3| ≤ 1 / 30)
    (h4 : |r4| ≤ 1 / 30) : Strip b r2 r3 r4 :=
  ⟨hb, by simp, by simp, by simp, by simpa using h2, by simpa using h3, by simpa using h4⟩

section realt
variable (r2 r3 r4 : ℝ) (h2 : |r2| ≤ 1 / 30) (h3 : |r3| ≤ 1 / 30) (h4 : |r4| ≤ 1 / 30)
include h2 h3 h4

theorem Bf_diffOn : DifferentiableOn ℂ (fun b => Bf b r2 r3 r4) Ub := by
  intro b0 hb0
  set V := Ub ∩ Metric.ball b0 1 with hVd
  have hV : IsOpen V := Ub_open.inter Metric.isOpen_ball
  have hb0V : b0 ∈ V := ⟨hb0, Metric.mem_ball_self one_pos⟩
  set R0 : ℝ := 3 + ‖b0‖ with hR0
  have hR0p : 0 ≤ R0 := by rw [hR0]; positivity
  set W : ℝ := R0 ^ 45 * R0 ^ 8 * (Cg * Real.exp (Real.pi * R0)) ^ 4 with hW
  have hbound : ∀ j : ℕ, ∀ w ∈ V, ‖tm j w r2 r3 r4‖ ≤ Kt * (((j : ℝ) + 1) ^ 13 * (1 / 64) ^ j) * W := by
    intro j w hw
    have hS : Strip w r2 r3 r4 := strip_of (le_of_lt (mem_Ub.1 hw.1)) h2 h3 h4
    have hR : 1 + ‖w‖ + ‖(r2 : ℂ)‖ + ‖(r3 : ℂ)‖ + ‖(r4 : ℂ)‖ ≤ R0 := by
      have hw1 : dist w b0 < 1 := hw.2
      rw [dist_eq_norm] at hw1
      have := norm_sub_norm_le w b0
      simp only [Complex.norm_real, Real.norm_eq_abs]
      rw [hR0]; linarith
    have hR1 : (0 : ℝ) ≤ 1 + ‖w‖ + ‖(r2 : ℂ)‖ + ‖(r3 : ℂ)‖ + ‖(r4 : ℂ)‖ := by positivity
    have x1 : (1 + ‖w‖ + ‖(r2 : ℂ)‖ + ‖(r3 : ℂ)‖ + ‖(r4 : ℂ)‖) ^ 45 ≤ R0 ^ 45 := pow_le_pow_left₀ hR1 hR 45
    have x2 : ‖xiP w r2 r3 r4‖ ≤ R0 ^ 8 := (xiP_le _ _ _ _).trans (pow_le_pow_left₀ hR1 hR 8)
    have x3 : ‖gP w r2 r3 r4‖ ≤ (Cg * Real.exp (Real.pi * R0)) ^ 4 := by
      refine (gP_le_R _ _ _ _).trans ?_
      have hC : 0 ≤ Cg := le_trans zero_le_one Cg_one
      gcongr
    refine (tm_le hS j).trans ?_
    have hK : 0 ≤ Kt * (((j : ℝ) + 1) ^ 13 * (1 / 64) ^ j) := mul_nonneg Kt_nonneg (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul x1 x2 (norm_nonneg _) (by positivity)) x3
      (norm_nonneg _) (by positivity)) hK
  have hsumm : Summable (fun j : ℕ => Kt * (((j : ℝ) + 1) ^ 13 * (1 / 64) ^ j) * W) :=
    ((summ_poly_geom 13 (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num)).mul_left Kt).mul_right W
  have hdiff : ∀ j : ℕ, DifferentiableOn ℂ (fun w => tm j w r2 r3 r4) V := by
    intro j w hw
    have hS : Strip w r2 r3 r4 := strip_of (le_of_lt (mem_Ub.1 hw.1)) h2 h3 h4
    exact (d_tm differentiable_fun_id (differentiable_const _) (differentiable_const _) (differentiable_const _)
      j w (DQ_ne_strip hS _)).differentiableWithinAt
  have hs := Complex.differentiableOn_tsum_of_summable_norm hsumm hdiff hV hbound
  have hsa : DifferentiableAt ℂ (fun w => ∑' j, tm j w r2 r3 r4) b0 := hs.differentiableAt (hV.mem_nhds hb0V)
  have hg := d_gP differentiable_fun_id (differentiable_const (r2 : ℂ)) (differentiable_const (r3 : ℂ))
    (differentiable_const (r4 : ℂ))
  have ht := d_tauP differentiable_fun_id (differentiable_const (r2 : ℂ)) (differentiable_const (r3 : ℂ))
    (differentiable_const (r4 : ℂ))
  have hn := d_sinT differentiable_fun_id (differentiable_const (r2 : ℂ)) (differentiable_const (r3 : ℂ))
    (differentiable_const (r4 : ℂ))
  exact ((((hg.mul ht).differentiableAt).sub hsa).sub hn.differentiableAt).differentiableWithinAt

theorem Bf_growth : ∃ C : ℝ, ∀ b : ℂ, |b.re| ≤ 11 / 10 →
    ‖Bf b r2 r3 r4‖ ≤ C * Real.exp ((2 * Real.pi + 1) * |b.im|) := by
  refine ⟨(Cg ^ 4 + Kt * Z13 * Cg ^ 4 + 1) * ((Nat.factorial 53 : ℕ) : ℝ) * Real.exp 3, fun b hb => ?_⟩
  have S := strip_of hb h2 h3 h4
  set y := |b.im| with hy
  set R := 1 + ‖b‖ + ‖(r2 : ℂ)‖ + ‖(r3 : ℂ)‖ + ‖(r4 : ℂ)‖ with hR
  clear_value y R
  have hn2 := norm_nonneg (r2 : ℂ); have hn3 := norm_nonneg (r3 : ℂ); have hn4 := norm_nonneg (r4 : ℂ)
  have hR1 : 1 ≤ R := by rw [hR]; linarith [norm_nonneg b]
  have hRy : R ≤ 3 + y := by
    have := Complex.norm_le_abs_re_add_abs_im b
    rw [hR]; simp only [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hg := gP_le_strip S
  have hs := sinT_le_strip S
  have ht := tauP_le b r2 r3 r4
  have hx := xiP_le b r2 r3 r4
  have hsum := tsum_tm_le S
  rw [← hR] at ht hx hsum
  rw [← hy] at hg hs
  have hC : 0 ≤ Cg := le_trans zero_le_one Cg_one
  have hE0 : 0 < Real.exp (2 * Real.pi * y) := Real.exp_pos _
  have hK := mul_nonneg Kt_nonneg Z13_nonneg
  have hR4 : R ^ 4 ≤ R ^ 53 := pow_le_pow_right₀ hR1 (by norm_num)
  have hR53 : 1 ≤ R ^ 53 := one_le_pow₀ hR1
  have hP : 0 ≤ Cg ^ 4 + Kt * Z13 * Cg ^ 4 + 1 :=
    add_nonneg (add_nonneg (by positivity) (mul_nonneg hK (by positivity))) zero_le_one
  have hexp : Real.exp (3 + y) * Real.exp (2 * Real.pi * y) = Real.exp 3 * Real.exp ((2 * Real.pi + 1) * y) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hfac : R ^ 53 ≤ ((Nat.factorial 53 : ℕ) : ℝ) * Real.exp (3 + y) := by
    have h0 : (0 : ℝ) ≤ 3 + y := by rw [hy]; positivity
    have := Real.pow_div_factorial_le_exp (3 + y) h0 53
    rw [div_le_iff₀ (by positivity)] at this
    calc R ^ 53 ≤ (3 + y) ^ 53 := pow_le_pow_left₀ (by linarith) hRy 53
      _ ≤ _ := by linarith
  have hB : ‖Bf b r2 r3 r4‖ ≤ ‖gP b r2 r3 r4‖ * ‖tauP b r2 r3 r4‖ + ‖∑' j, tm j b r2 r3 r4‖
      + ‖sinT b r2 r3 r4‖ := by
    simp only [Bf]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact (norm_sub_le _ _).trans (by rw [norm_mul])
  have hsum' : ‖∑' j, tm j b r2 r3 r4‖ ≤ Kt * Z13 * (R ^ 45 * R ^ 8 * (Cg ^ 4 * Real.exp (2 * Real.pi * y))) := by
    refine hsum.trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hx (by positivity)) hg (norm_nonneg _) (by positivity)
  calc ‖Bf b r2 r3 r4‖ ≤ (Cg ^ 4 * Real.exp (2 * Real.pi * y)) * R ^ 4
        + Kt * Z13 * (R ^ 45 * R ^ 8 * (Cg ^ 4 * Real.exp (2 * Real.pi * y))) + Real.exp (2 * Real.pi * y) := by
        refine hB.trans ?_
        gcongr
    _ = (Cg ^ 4 * R ^ 4 + Kt * Z13 * Cg ^ 4 * R ^ 53 + 1) * Real.exp (2 * Real.pi * y) := by ring
    _ ≤ (Cg ^ 4 * R ^ 53 + Kt * Z13 * Cg ^ 4 * R ^ 53 + R ^ 53) * Real.exp (2 * Real.pi * y) := by
        have h44 := mul_le_mul_of_nonneg_left hR4 (by positivity : (0 : ℝ) ≤ Cg ^ 4)
        exact mul_le_mul_of_nonneg_right (by linarith) hE0.le
    _ = (Cg ^ 4 + Kt * Z13 * Cg ^ 4 + 1) * R ^ 53 * Real.exp (2 * Real.pi * y) := by ring
    _ ≤ (Cg ^ 4 + Kt * Z13 * Cg ^ 4 + 1) * (((Nat.factorial 53 : ℕ) : ℝ) * Real.exp (3 + y))
        * Real.exp (2 * Real.pi * y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hP) hE0.le
    _ = (Cg ^ 4 + Kt * Z13 * Cg ^ 4 + 1) * ((Nat.factorial 53 : ℕ) : ℝ)
        * (Real.exp (3 + y) * Real.exp (2 * Real.pi * y)) := by ring
    _ = _ := by rw [hexp]; ring

theorem Bf_hper : ∀ y : ℝ, Bf ((y : ℂ) * Complex.I + ((2 : ℝ) : ℂ) - 1) r2 r3 r4
    = Bf ((y : ℂ) * Complex.I - 1) r2 r3 r4 := by
  have hne : ∀ y : ℝ, y ≠ 0 → Bf ((y : ℂ) * Complex.I + ((2 : ℝ) : ℂ) - 1) r2 r3 r4
      = Bf ((y : ℂ) * Complex.I - 1) r2 r3 r4 := by
    intro y hy
    have hS : Strip ((y : ℂ) * Complex.I - 1) r2 r3 r4 := strip_of (by norm_num) h2 h3 h4
    have hS2 : Strip ((y : ℂ) * Complex.I - 1 + 2) r2 r3 r4 := strip_of (by norm_num) h2 h3 h4
    have him : ((y : ℂ) * Complex.I - 1).im ≠ 0 := by simpa using hy
    rw [show (y : ℂ) * Complex.I + ((2 : ℝ) : ℂ) - 1 = (y : ℂ) * Complex.I - 1 + 2 by push_cast; ring]
    exact Bf_per hS hS2 him
  have hd := Bf_diffOn r2 r3 r4 h2 h3 h4
  have hc1 : Continuous (fun y : ℝ => Bf ((y : ℂ) * Complex.I + ((2 : ℝ) : ℂ) - 1) r2 r3 r4) :=
    hd.continuousOn.comp_continuous (by fun_prop) (fun y => mem_Ub.2 (by norm_num))
  have hc2 : Continuous (fun y : ℝ => Bf ((y : ℂ) * Complex.I - 1) r2 r3 r4) :=
    hd.continuousOn.comp_continuous (by fun_prop) (fun y => mem_Ub.2 (by norm_num))
  intro y
  exact congrFun (Continuous.ext_on (dense_compl_singleton 0) hc1 hc2 (fun y hy => hne y hy)) y

end realt

/-! ### the five trivial zeros -/
theorem Bf_b0 (t2 t3 t4 : ℂ) : Bf 0 t2 t3 t4 = 0 := by
  have h0 : ∀ j, tm j 0 t2 t3 t4 = 0 := by intro j; simp [tm, Ath, fA]
  have e1 : ta1 0 t2 t3 t4 = ph4 0 t2 t3 t4 := by simp only [ta1, ph4]; ring
  have e2 : ta2 0 t2 t3 t4 = -ph3 0 t2 t3 t4 := by simp only [ta2, ph3]; ring
  have e3 : ta3 0 t2 t3 t4 = -ph2 0 t2 t3 t4 := by simp only [ta3, ph2]; ring
  have e4 : ta4 0 t2 t3 t4 = -ph1 0 t2 t3 t4 := by simp only [ta4, ph1]; ring
  have hg := gP_mul 0 t2 t3 t4
  simp only [phP, sinPh] at hg
  simp only [Bf, h0, tsum_zero, tauP, sinT, e1, e2, e3, e4, mul_neg, Complex.sin_neg]
  linear_combination (-1 : ℂ) * hg

theorem Bf_ta1 (b t2 t3 t4 : ℂ) (h : ta1 b t2 t3 t4 = 0) : Bf b t2 t3 t4 = 0 := by
  have h0 : ∀ j, tm j b t2 t3 t4 = 0 := by intro j; simp [tm, Ath, fA, h]
  simp [Bf, h0, tauP, sinT, h]
theorem Bf_ta2 (b t2 t3 t4 : ℂ) (h : ta2 b t2 t3 t4 = 0) : Bf b t2 t3 t4 = 0 := by
  have h0 : ∀ j, tm j b t2 t3 t4 = 0 := by intro j; simp [tm, Ath, fA, h]
  simp [Bf, h0, tauP, sinT, h]
theorem Bf_ta3 (b t2 t3 t4 : ℂ) (h : ta3 b t2 t3 t4 = 0) : Bf b t2 t3 t4 = 0 := by
  have h0 : ∀ j, tm j b t2 t3 t4 = 0 := by intro j; simp [tm, Ath, fA, h]
  simp [Bf, h0, tauP, sinT, h]
theorem Bf_ta4 (b t2 t3 t4 : ℂ) (h : ta4 b t2 t3 t4 = 0) : Bf b t2 t3 t4 = 0 := by
  have h0 : ∀ j, tm j b t2 t3 t4 = 0 := by intro j; simp [tm, Ath, fA, h]
  simp [Bf, h0, tauP, sinT, h]

/-- the zeros (shifted by `+1`): `b = 0` and `τ_j = 0` -/
def xz (s2 s3 s4 : ℝ) : Fin 5 → ℝ :=
  ![1, 1 - (s2 + s3 + s4), 1 + (-s2 + s3 + s4), 1 + (s2 - s3 + s4), 1 + (s2 + s3 - s4)]

theorem Bf_xz (r2 r3 r4 : ℝ) (i : Fin 5) : Bf ((xz r2 r3 r4 i : ℝ) - 1) r2 r3 r4 = 0 := by
  fin_cases i
  · show Bf (((1 : ℝ) : ℂ) - 1) r2 r3 r4 = 0
    rw [Complex.ofReal_one, sub_self]; exact Bf_b0 _ _ _
  · show Bf (((1 - (r2 + r3 + r4) : ℝ) : ℂ) - 1) r2 r3 r4 = 0
    apply Bf_ta1; simp only [ta1]; push_cast; ring
  · show Bf (((1 + (-r2 + r3 + r4) : ℝ) : ℂ) - 1) r2 r3 r4 = 0
    apply Bf_ta2; simp only [ta2]; push_cast; ring
  · show Bf (((1 + (r2 - r3 + r4) : ℝ) : ℂ) - 1) r2 r3 r4 = 0
    apply Bf_ta3; simp only [ta3]; push_cast; ring
  · show Bf (((1 + (r2 + r3 - r4) : ℝ) : ℂ) - 1) r2 r3 r4 = 0
    apply Bf_ta4; simp only [ta4]; push_cast; ring

theorem xz_inj (s2 s3 s4 : ℝ) (g1 : s2 + s3 + s4 ≠ 0) (g2 : -s2 + s3 + s4 ≠ 0) (g3 : s2 - s3 + s4 ≠ 0)
    (g4 : s2 + s3 - s4 ≠ 0) (g5 : s3 + s4 ≠ 0) (g6 : s2 + s4 ≠ 0) (g7 : s2 + s3 ≠ 0) (g8 : s2 - s3 ≠ 0)
    (g9 : s2 - s4 ≠ 0) (g10 : s3 - s4 ≠ 0) : Function.Injective (xz s2 s3 s4) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [xz] at h ⊢ <;>
    first
    | exact g1 (by linarith) | exact g2 (by linarith) | exact g3 (by linarith) | exact g4 (by linarith)
    | exact g5 (by linarith) | exact g6 (by linarith) | exact g7 (by linarith) | exact g8 (by linarith)
    | exact g9 (by linarith) | exact g10 (by linarith)

/-- **`B ≡ 0` on the strip** for generic real `t` (plan L6-L10) -/
theorem Bf_eq_zero (r2 r3 r4 : ℝ) (h2 : |r2| ≤ 1 / 30) (h3 : |r3| ≤ 1 / 30) (h4 : |r4| ≤ 1 / 30)
    (hinj : Function.Injective (xz r2 r3 r4)) : ∀ b ∈ Ub, Bf b r2 r3 r4 = 0 := by
  have hd := Bf_diffOn r2 r3 r4 h2 h3 h4
  have hd' : DifferentiableOn ℂ (fun z => Bf (z - 1) r2 r3 r4) (WBKCount.strip 2) := by
    have hsub : DifferentiableOn ℂ (fun z : ℂ => z - 1) (WBKCount.strip 2) := by fun_prop
    refine hd.comp hsub (fun z hz => mem_Ub.2 ?_)
    obtain ⟨hz1, hz2⟩ := hz
    simp only [Complex.sub_re, Complex.one_re]
    rw [abs_lt]; constructor <;> linarith
  obtain ⟨C, hC⟩ := Bf_growth r2 r3 r4 h2 h3 h4
  have hgr : ∀ z : ℂ, z ∈ WBKCount.strip 2 →
      ‖(fun z => Bf (z - 1) r2 r3 r4) z‖ ≤ C * Real.exp ((2 * Real.pi + 1) * |z.im|) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hz
    have := hC (z - 1) (by simp only [Complex.sub_re, Complex.one_re]; rw [abs_le]; constructor <;> linarith)
    simpa using this
  have ha : (2 * Real.pi + 1) * 2 < 2 * Real.pi * (((2 : ℕ) : ℝ) + 1) := by
    have := Real.pi_gt_three; push_cast; linarith
  have hxI : ∀ i, xz r2 r3 r4 i ∈ Set.Ico (0 : ℝ) 2 := by
    rw [abs_le] at h2 h3 h4
    intro i; fin_cases i <;> simp [xz] <;> constructor <;> linarith
  have hreal := WBKCount.periodic_count_strip (B := fun z => Bf (z - 1) r2 r3 r4) (L := 2)
    (by norm_num) hd' (Bf_hper r2 r3 r4 h2 h3 h4) 2 C (2 * Real.pi + 1) ha hgr (xz r2 r3 r4) hxI hinj
    (Bf_xz r2 r3 r4)
  have han : AnalyticOnNhd ℂ (fun b => Bf b r2 r3 r4) Ub := hd.analyticOnNhd Ub_open
  have ht : Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Complex.ofReal_zero] at h
      exact h
    · rw [Set.mem_compl_singleton_iff]; exact Complex.ofReal_ne_zero.2 (by positivity)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Bf z r2 r3 r4 = 0 := by
    refine ht.frequently (Frequently.of_forall fun n => ?_)
    have hn : (1 / ((n : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    have := hreal (1 + 1 / ((n : ℝ) + 1)) ⟨by linarith, by linarith⟩
    change Bf (((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) - 1) r2 r3 r4 = 0 at this
    rwa [show (((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) - 1) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; ring] at this
  intro b hb
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero Ub_conv.isPreconnected
    (mem_Ub.2 (by norm_num)) hfreq hb

end
end WCU487


/-! wCU (mo-487033, plan steps L11/L12): small-ball bounds, holomorphy in each variable, and the identity
theorem in `t2, t3, t4`: `B ≡ 0` for all small complex `(b, t2, t3, t4)`. -/

namespace WCU487
noncomputable section
open Finset Filter Topology

/-- the small ball -/
abbrev SB (b t2 t3 t4 : ℂ) : Prop := ‖b‖ < 1 / 10 ∧ ‖t2‖ < 1 / 10 ∧ ‖t3‖ < 1 / 10 ∧ ‖t4‖ < 1 / 10

theorem nh4 (x y z w : ℂ) : ‖(x + y + z + w) / 2‖ ≤ (‖x‖ + ‖y‖ + ‖z‖ + ‖w‖) / 2 := by
  rw [norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have a1 := norm_add_le (x + y + z) w; have a2 := norm_add_le (x + y) z; have a3 := norm_add_le x y
  linarith

section sbf
variable {b t2 t3 t4 : ℂ} (H : SB b t2 t3 t4)
include H

theorem sb_ph1 : ‖ph1 b t2 t3 t4‖ ≤ 1 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have := nh4 b t2 t3 (-t4); rw [norm_neg] at this
  rw [show ph1 b t2 t3 t4 = (b + t2 + t3 + -t4) / 2 by unfold ph1; ring]; linarith
theorem sb_ph2 : ‖ph2 b t2 t3 t4‖ ≤ 1 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have := nh4 b t2 (-t3) t4; rw [norm_neg] at this
  rw [show ph2 b t2 t3 t4 = (b + t2 + -t3 + t4) / 2 by unfold ph2; ring]; linarith
theorem sb_ph3 : ‖ph3 b t2 t3 t4‖ ≤ 1 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have := nh4 b (-t2) t3 t4; rw [norm_neg] at this
  rw [show ph3 b t2 t3 t4 = (b + -t2 + t3 + t4) / 2 by unfold ph3; ring]; linarith
theorem sb_ph4 : ‖ph4 b t2 t3 t4‖ ≤ 1 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have := nh4 (-b) t2 t3 t4; rw [norm_neg] at this
  rw [show ph4 b t2 t3 t4 = (-b + t2 + t3 + t4) / 2 by unfold ph4; ring]; linarith
theorem sb_ta1 : ‖ta1 b t2 t3 t4‖ ≤ 1 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have := nh4 b t2 t3 t4
  rw [show ta1 b t2 t3 t4 = (b + t2 + t3 + t4) / 2 by unfold ta1; ring]; linarith
theorem sb_ta2 : ‖ta2 b t2 t3 t4‖ ≤ 1 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have := nh4 b t2 (-t3) (-t4); rw [norm_neg, norm_neg] at this
  rw [show ta2 b t2 t3 t4 = (b + t2 + -t3 + -t4) / 2 by unfold ta2; ring]; linarith
theorem sb_ta3 : ‖ta3 b t2 t3 t4‖ ≤ 1 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have := nh4 b (-t2) t3 (-t4); rw [norm_neg, norm_neg] at this
  rw [show ta3 b t2 t3 t4 = (b + -t2 + t3 + -t4) / 2 by unfold ta3; ring]; linarith
theorem sb_ta4 : ‖ta4 b t2 t3 t4‖ ≤ 1 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have := nh4 b (-t2) (-t3) t4; rw [norm_neg, norm_neg] at this
  rw [show ta4 b t2 t3 t4 = (b + -t2 + -t3 + t4) / 2 by unfold ta4; ring]; linarith

theorem sb_R : 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ ≤ 7 / 5 := by
  obtain ⟨h1, h2, h3, h4⟩ := H; linarith

theorem DQ_ne_sb (n : ℕ) : DQ n b t2 t3 t4 ≠ 0 := by
  have e : ∀ x : ℂ, ‖x‖ ≤ 1 / 5 → |x.re| < 1 := fun x hx => by
    have := Complex.abs_re_le_norm x; linarith
  simp only [DQ]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (qq_ne_re _ (e _ (sb_ph1 H)) n) (qq_ne_re _ (e _ (sb_ph2 H)) n))
    (qq_ne_re _ (e _ (sb_ph3 H)) n)) (qq_ne_re _ (e _ (sb_ph4 H)) n)

end sbf

/-! factor bounds for `‖x‖ ≤ 1/5` -/
theorem qq_le (x : ℂ) (hx : ‖x‖ ≤ 1 / 5) :
    ∀ n : ℕ, ‖qq x n‖ ≤ ((6 / 5) ^ n) ^ 2 * (∏ l ∈ range n, ((l : ℝ) + 1)) ^ 2
  | 0 => by simp [qq_zero]
  | n + 1 => by
      have ih := qq_le x hx n
      rw [qq_succ, norm_mul, norm_mul, prod_range_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have a1 : ‖(n : ℂ) + 1 + x‖ ≤ 6 / 5 * ((n : ℝ) + 1) := by
        have := norm_add_le ((n : ℂ) + 1) x
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at this
        push_cast at this
        linarith
      have a2 : ‖(n : ℂ) + 1 - x‖ ≤ 6 / 5 * ((n : ℝ) + 1) := by
        have := norm_sub_le ((n : ℂ) + 1) x
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at this
        push_cast at this
        linarith
      calc ‖qq x n‖ * (‖(n : ℂ) + 1 + x‖ * ‖(n : ℂ) + 1 - x‖)
          ≤ (((6 / 5) ^ n) ^ 2 * (∏ l ∈ range n, ((l : ℝ) + 1)) ^ 2)
            * ((6 / 5 * ((n : ℝ) + 1)) * (6 / 5 * ((n : ℝ) + 1))) := by gcongr
        _ = _ := by ring

theorem qq_ge (x : ℂ) (hx : ‖x‖ ≤ 1 / 5) :
    ∀ n : ℕ, ((4 / 5) ^ n) ^ 2 * (∏ l ∈ range n, ((l : ℝ) + 1)) ^ 2 ≤ ‖qq x n‖
  | 0 => by simp [qq_zero]
  | n + 1 => by
      have ih := qq_ge x hx n
      rw [qq_succ, norm_mul, norm_mul, prod_range_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have a1 : 4 / 5 * ((n : ℝ) + 1) ≤ ‖(n : ℂ) + 1 + x‖ := by
        have := norm_sub_norm_le ((n : ℂ) + 1) (-x)
        rw [norm_neg, sub_neg_eq_add, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
        push_cast at this
        linarith
      have a2 : 4 / 5 * ((n : ℝ) + 1) ≤ ‖(n : ℂ) + 1 - x‖ := by
        have := norm_sub_norm_le ((n : ℂ) + 1) x
        rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at this
        push_cast at this
        linarith
      calc ((4 / 5) ^ (n + 1)) ^ 2 * ((∏ l ∈ range n, ((l : ℝ) + 1)) * ((n : ℝ) + 1)) ^ 2
          = (((4 / 5) ^ n) ^ 2 * (∏ l ∈ range n, ((l : ℝ) + 1)) ^ 2)
            * ((4 / 5 * ((n : ℝ) + 1)) * (4 / 5 * ((n : ℝ) + 1))) := by
            ring
        _ ≤ _ := by gcongr

/-- `∏_{ξ ∈ θ, τ} qq(ξ, j)` (so that `Ath j = xiP · Aq j`) -/
def Aq (j : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  qq b j * qq t2 j * qq t3 j * qq t4 j * qq (ta1 b t2 t3 t4) j * qq (ta2 b t2 t3 t4) j * qq (ta3 b t2 t3 t4) j
    * qq (ta4 b t2 t3 t4) j

theorem Ath_eq (j : ℕ) (b t2 t3 t4 : ℂ) : Ath j b t2 t3 t4 = xiP b t2 t3 t4 * Aq j b t2 t3 t4 := by
  simp only [Ath, fA, xiP, Aq]; ring

/-- the normalised term `T_{j+1}` (P-weighted), `T = ckc Aq P / DQ` -/
def Tq (j : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  ckc j * Aq j b t2 t3 t4 * Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)
    / DQ (2 * j + 2) b t2 t3 t4

theorem tm_eq_Tq (j : ℕ) (b t2 t3 t4 : ℂ) :
    tm j b t2 t3 t4 = xiP b t2 t3 t4 * gP b t2 t3 t4 * Tq j b t2 t3 t4 := by
  simp only [tm, Tq, Ath_eq]; ring

/-- the factorial comparison `4^j (j!)^2 ≤ (2j+2)!` (products form) -/
theorem fac2 (j : ℕ) : 4 ^ j * (∏ l ∈ range j, ((l : ℝ) + 1)) ^ 2 ≤ ∏ l ∈ range (2 * j + 2), ((l : ℝ) + 1) := by
  have hf := fact_ineq j
  have hsplit := Finset.prod_range_add (fun x : ℕ => ((x : ℝ) + 1)) j (j + 1)
  have e1 : ∏ l ∈ range (2 * j + 2), ((l : ℝ) + 1) = (∏ l ∈ range (2 * j + 1), ((l : ℝ) + 1)) * (2 * j + 2) := by
    rw [prod_range_succ]; push_cast; ring
  have e2 : ∏ l ∈ range (2 * j + 1), ((l : ℝ) + 1)
      = (∏ l ∈ range j, ((l : ℝ) + 1)) * ∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) := by
    rw [show 2 * j + 1 = j + (j + 1) by ring, hsplit]
    congr 1
    exact prod_congr rfl fun l _ => by push_cast; ring
  have hF : 0 ≤ ∏ l ∈ range j, ((l : ℝ) + 1) := by positivity
  have hP : 0 ≤ ∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) := by positivity
  rw [e1, e2]
  have hj : (1 : ℝ) ≤ 2 * j + 2 := by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
  calc 4 ^ j * (∏ l ∈ range j, ((l : ℝ) + 1)) ^ 2
      = (∏ l ∈ range j, ((l : ℝ) + 1)) * (4 ^ j * ∏ l ∈ range j, ((l : ℝ) + 1)) := by ring
    _ ≤ (∏ l ∈ range j, ((l : ℝ) + 1)) * ∏ l ∈ range (j + 1), ((j : ℝ) + l + 1) := by gcongr
    _ ≤ (∏ l ∈ range j, ((l : ℝ) + 1)) * (∏ l ∈ range (j + 1), ((j : ℝ) + l + 1)) * (2 * j + 2) :=
        le_mul_of_one_le_right (by positivity) hj

/-- **small-ball geometric bound**: `‖c_j Aq_j‖ ≤ 2 (5/4)^16 (j+1)^9 6^{-j} ‖DQ_{2j+2}‖` -/
theorem cAq_le {b t2 t3 t4 : ℂ} (H : SB b t2 t3 t4) (j : ℕ) :
    ‖ckc j * Aq j b t2 t3 t4‖ ≤ 2 * (5 / 4) ^ 16 * ((j : ℝ) + 1) ^ 9 * (1 / 6) ^ j * ‖DQ (2 * j + 2) b t2 t3 t4‖ := by
  set F := ∏ l ∈ range j, ((l : ℝ) + 1) with hFd
  set G := ∏ l ∈ range (2 * j + 2), ((l : ℝ) + 1) with hGd
  have hF0 : 0 ≤ F := by positivity
  have hG := fac2 j
  rw [← hFd, ← hGd] at hG
  have hb : ‖b‖ ≤ 1 / 5 := by have := H.1; linarith
  have h2 : ‖t2‖ ≤ 1 / 5 := by have := H.2.1; linarith
  have h3 : ‖t3‖ ≤ 1 / 5 := by have := H.2.2.1; linarith
  have h4 : ‖t4‖ ≤ 1 / 5 := by have := H.2.2.2; linarith
  set a := (6 / 5 : ℝ) ^ j with ha
  set c := (4 / 5 : ℝ) ^ j with hc
  set d := (16 : ℝ) ^ j with hd
  set e := (1 / 6 : ℝ) ^ j with he
  set f := (4 : ℝ) ^ j with hf
  have ha0 : 0 ≤ a := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hd0 : 0 ≤ d := by positivity
  have he0 : 0 ≤ e := by positivity
  have hf0 : 0 ≤ f := by positivity
  clear_value a c d e f
  have hA : ‖Aq j b t2 t3 t4‖ ≤ (a ^ 2 * F ^ 2) ^ 8 := by
    have a1 := qq_le b hb j; have a2 := qq_le t2 h2 j; have a3 := qq_le t3 h3 j; have a4 := qq_le t4 h4 j
    have a5 := qq_le _ (sb_ta1 H) j; have a6 := qq_le _ (sb_ta2 H) j; have a7 := qq_le _ (sb_ta3 H) j
    have a8 := qq_le _ (sb_ta4 H) j
    rw [← hFd, ← ha] at a1 a2 a3 a4 a5 a6 a7 a8
    have hX0 : 0 ≤ a ^ 2 * F ^ 2 := by positivity
    simp only [Aq, norm_mul]
    set X := a ^ 2 * F ^ 2
    calc _ ≤ X * X * X * X * X * X * X * X := by gcongr
      _ = X ^ 8 := by ring
  have hD : ((c ^ 2 * (4 / 5) ^ 2) ^ 2 * G ^ 2) ^ 4 ≤ ‖DQ (2 * j + 2) b t2 t3 t4‖ := by
    have e45 : (4 / 5 : ℝ) ^ (2 * j + 2) = c ^ 2 * (4 / 5) ^ 2 := by rw [pow_add, pow_mul', ← hc]
    have a1 := qq_ge _ (sb_ph1 H) (2 * j + 2); have a2 := qq_ge _ (sb_ph2 H) (2 * j + 2)
    have a3 := qq_ge _ (sb_ph3 H) (2 * j + 2); have a4 := qq_ge _ (sb_ph4 H) (2 * j + 2)
    rw [← hGd, e45] at a1 a2 a3 a4
    have hY0 : 0 ≤ (c ^ 2 * (4 / 5) ^ 2) ^ 2 * G ^ 2 := by positivity
    simp only [DQ, norm_mul]
    set Y := (c ^ 2 * (4 / 5) ^ 2) ^ 2 * G ^ 2
    calc Y ^ 4 = Y * Y * Y * Y := by ring
      _ ≤ _ := by gcongr
  have hck := ckc_norm_le j
  rw [← hd] at hck
  have hnum : (16 * (6 / 5) ^ 16 : ℝ) ≤ (1 / 6) * (4 / 5) ^ 16 * 4 ^ 8 := by norm_num
  have hpow := pow_le_pow_left₀ (by norm_num) hnum j
  have hkey : d * a ^ 16 ≤ e * c ^ 16 * f ^ 8 := by
    have l1 : (16 * (6 / 5) ^ 16 : ℝ) ^ j = d * a ^ 16 := by
      rw [mul_pow, hd, ha, ← pow_mul, ← pow_mul, mul_comm 16 j]
    have l2 : ((1 / 6) * (4 / 5) ^ 16 * 4 ^ 8 : ℝ) ^ j = e * c ^ 16 * f ^ 8 := by
      rw [mul_pow, mul_pow, he, hc, hf, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 16 j, mul_comm 8 j]
    rw [← l1, ← l2]; exact hpow
  have hj9 : (0 : ℝ) ≤ ((j : ℝ) + 1) ^ 9 := by positivity
  rw [norm_mul]
  calc ‖ckc j‖ * ‖Aq j b t2 t3 t4‖ ≤ (2 * d * ((j : ℝ) + 1) ^ 9) * (a ^ 2 * F ^ 2) ^ 8 := by gcongr
    _ = 2 * ((j : ℝ) + 1) ^ 9 * F ^ 16 * (d * a ^ 16) := by ring
    _ ≤ 2 * ((j : ℝ) + 1) ^ 9 * F ^ 16 * (e * c ^ 16 * f ^ 8) := by gcongr
    _ = 2 * (5 / 4) ^ 16 * ((j : ℝ) + 1) ^ 9 * e * ((c ^ 2 * (4 / 5) ^ 2) ^ 2 * (f * F ^ 2) ^ 2) ^ 4 := by ring
    _ ≤ 2 * (5 / 4) ^ 16 * ((j : ℝ) + 1) ^ 9 * e * ((c ^ 2 * (4 / 5) ^ 2) ^ 2 * G ^ 2) ^ 4 := by gcongr
    _ ≤ _ := by gcongr

def K2 : ℝ := 2 * (5 / 4) ^ 16 * (NBr / 2 ^ 24 * (7 / 5) ^ 45)

theorem K2_nonneg : 0 ≤ K2 := by unfold K2; have := NBr_nonneg; positivity

theorem Tq_le {b t2 t3 t4 : ℂ} (H : SB b t2 t3 t4) (j : ℕ) :
    ‖Tq j b t2 t3 t4‖ ≤ K2 * (((j : ℝ) + 1) ^ 13 * (1 / 6) ^ j) := by
  have hD := DQ_ne_sb H (2 * j + 2)
  have hDp : 0 < ‖DQ (2 * j + 2) b t2 t3 t4‖ := norm_pos_iff.2 hD
  have h1 := cAq_le H j
  have h2 := Pk_bound' j b t2 t3 t4
  have hNB := NBr_nonneg
  have hR := sb_R H
  have hR0 : (0 : ℝ) ≤ 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := by positivity
  have h3 : (1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖) ^ 45 ≤ (7 / 5) ^ 45 := pow_le_pow_left₀ hR0 hR 45
  simp only [Tq]
  rw [norm_div, norm_mul, div_le_iff₀ hDp]
  calc ‖ckc j * Aq j b t2 t3 t4‖ * ‖Pk ((j : ℂ) + 1) (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4)
        (ph4 b t2 t3 t4)‖
      ≤ (2 * (5 / 4) ^ 16 * ((j : ℝ) + 1) ^ 9 * (1 / 6) ^ j * ‖DQ (2 * j + 2) b t2 t3 t4‖)
        * (NBr / 2 ^ 24 * ((j : ℝ) + 1) ^ 4 * (7 / 5) ^ 45) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = K2 * (((j : ℝ) + 1) ^ 13 * (1 / 6) ^ j) * ‖DQ (2 * j + 2) b t2 t3 t4‖ := by unfold K2; ring

theorem Tq_summable {b t2 t3 t4 : ℂ} (H : SB b t2 t3 t4) : Summable (fun j => Tq j b t2 t3 t4) :=
  Summable.of_norm_bounded ((summ_poly_geom 13 (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num)).mul_left K2)
    (Tq_le H)

/-! holomorphy of `B` on the small ball, in any affine slot -/
def W2 : ℝ := (7 / 5) ^ 8 * (Cg * Real.exp (Real.pi * (7 / 5))) ^ 4 * K2

theorem tm_le_sb {b t2 t3 t4 : ℂ} (H : SB b t2 t3 t4) (j : ℕ) :
    ‖tm j b t2 t3 t4‖ ≤ W2 * (((j : ℝ) + 1) ^ 13 * (1 / 6) ^ j) := by
  rw [tm_eq_Tq, norm_mul, norm_mul]
  have hR := sb_R H
  have hR0 : (0 : ℝ) ≤ 1 + ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ := by positivity
  have x1 : ‖xiP b t2 t3 t4‖ ≤ (7 / 5) ^ 8 := (xiP_le _ _ _ _).trans (pow_le_pow_left₀ hR0 hR 8)
  have hC : 0 ≤ Cg := le_trans zero_le_one Cg_one
  have x2 : ‖gP b t2 t3 t4‖ ≤ (Cg * Real.exp (Real.pi * (7 / 5))) ^ 4 := (gP_le_R _ _ _ _).trans (by gcongr)
  have x3 := Tq_le H j
  calc ‖xiP b t2 t3 t4‖ * ‖gP b t2 t3 t4‖ * ‖Tq j b t2 t3 t4‖
      ≤ (7 / 5) ^ 8 * (Cg * Real.exp (Real.pi * (7 / 5))) ^ 4 * (K2 * (((j : ℝ) + 1) ^ 13 * (1 / 6) ^ j)) := by
        gcongr
    _ = _ := by unfold W2; ring

theorem Bf_diff_sb {f1 f2 f3 f4 : ℂ → ℂ} (h1 : Differentiable ℂ f1) (h2 : Differentiable ℂ f2)
    (h3 : Differentiable ℂ f3) (h4 : Differentiable ℂ f4) {V : Set ℂ} (hV : IsOpen V)
    (hsb : ∀ z ∈ V, SB (f1 z) (f2 z) (f3 z) (f4 z)) :
    DifferentiableOn ℂ (fun z => Bf (f1 z) (f2 z) (f3 z) (f4 z)) V := by
  have hsumm : Summable (fun j : ℕ => W2 * (((j : ℝ) + 1) ^ 13 * (1 / 6) ^ j)) :=
    (summ_poly_geom 13 (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num)).mul_left W2
  have hdiff : ∀ j : ℕ, DifferentiableOn ℂ (fun z => tm j (f1 z) (f2 z) (f3 z) (f4 z)) V :=
    fun j z hz => (d_tm h1 h2 h3 h4 j z (DQ_ne_sb (hsb z hz) _)).differentiableWithinAt
  have hs := Complex.differentiableOn_tsum_of_summable_norm hsumm hdiff hV (fun j z hz => tm_le_sb (hsb z hz) j)
  exact (((d_gP h1 h2 h3 h4).mul (d_tauP h1 h2 h3 h4)).differentiableOn.sub hs).sub
    (d_sinT h1 h2 h3 h4).differentiableOn

/-- identity-theorem step: holomorphic on the ball, zero on `(0, m)` real ⇒ zero on the ball -/
theorem id_step (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (Metric.ball 0 (1 / 10))) (m : ℝ) (hm : 0 < m)
    (hz : ∀ s : ℝ, 0 < s → s < m → F s = 0) : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 10), F z = 0 := by
  have han := hF.analyticOnNhd Metric.isOpen_ball
  have ht0 : Tendsto (fun n : ℕ => m / 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (m / 2)
    rwa [mul_zero] at h
  have ht : Tendsto (fun n : ℕ => ((m / 2 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h := (Complex.continuous_ofReal.tendsto 0).comp ht0
      rw [Complex.ofReal_zero] at h
      exact h
    · rw [Set.mem_compl_singleton_iff]; exact Complex.ofReal_ne_zero.2 (by positivity)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z = 0 := by
    refine ht.frequently (Frequently.of_forall fun n => hz _ (by positivity) ?_)
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : m / 2 * (1 / ((n : ℝ) + 1)) ≤ m / 2 := by
      calc m / 2 * (1 / ((n : ℝ) + 1)) ≤ m / 2 * 1 := by gcongr
        _ = m / 2 := mul_one _
    linarith
  intro z hz'
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball 0 _).isPreconnected
    (Metric.mem_ball_self (by norm_num)) hfreq hz'

theorem absne {X s : ℝ} (hs : 0 ≤ s) (h : s < |X|) : X ≠ s ∧ X ≠ -s :=
  ⟨fun e => by rw [e, abs_of_nonneg hs] at h; linarith, fun e => by rw [e, abs_neg, abs_of_nonneg hs] at h; linarith⟩

theorem nrm_real_lt {s : ℝ} (h0 : 0 ≤ s) (h : s < 1 / 30) : ‖(s : ℂ)‖ < 1 / 10 := by
  rw [Complex.norm_real, Real.norm_of_nonneg h0]; linarith

/-- step 1: `t3, t4` real generic, `t2` complex -/
theorem step1 (b t2 : ℂ) (r3 r4 : ℝ) (hb : ‖b‖ < 1 / 10) (h2 : ‖t2‖ < 1 / 10) (h3 : |r3| < 1 / 30)
    (h4 : |r4| < 1 / 30) (n3 : r3 ≠ 0) (n4 : r4 ≠ 0) (p : r3 + r4 ≠ 0) (q : r3 - r4 ≠ 0) :
    Bf b t2 r3 r4 = 0 := by
  have hb' : b ∈ Ub := mem_Ub.2 (by have := Complex.abs_re_le_norm b; linarith)
  have n3' : ‖(r3 : ℂ)‖ < 1 / 10 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have n4' : ‖(r4 : ℂ)‖ < 1 / 10 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  set m := min (min |r3| |r4|) (min |r3 + r4| (min |r3 - r4| (1 / 30))) with hm
  have hm0 : 0 < m := by
    simp only [hm, lt_min_iff]
    exact ⟨⟨abs_pos.2 n3, abs_pos.2 n4⟩, abs_pos.2 p, abs_pos.2 q, by norm_num⟩
  have key := id_step (fun z => Bf b z r3 r4)
    (Bf_diff_sb (f1 := fun _ => b) (f2 := fun z => z) (f3 := fun _ => (r3 : ℂ)) (f4 := fun _ => (r4 : ℂ))
      (differentiable_const _) differentiable_fun_id (differentiable_const _) (differentiable_const _)
      Metric.isOpen_ball (fun z hz => ⟨hb, by simpa using hz, n3', n4'⟩))
    m hm0 (fun s hs hsm => ?_) t2 (by simpa using h2)
  · exact key
  · have s1 : s < |r3| := lt_of_lt_of_le hsm ((min_le_left _ _).trans (min_le_left _ _))
    have s2 : s < |r4| := lt_of_lt_of_le hsm ((min_le_left _ _).trans (min_le_right _ _))
    have s3 : s < |r3 + r4| := lt_of_lt_of_le hsm ((min_le_right _ _).trans (min_le_left _ _))
    have s4 : s < |r3 - r4| :=
      lt_of_lt_of_le hsm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have s5 : s < 1 / 30 :=
      lt_of_lt_of_le hsm ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    obtain ⟨a1, a2⟩ := absne hs.le s1
    obtain ⟨b1, b2⟩ := absne hs.le s2
    obtain ⟨c1, c2⟩ := absne hs.le s3
    obtain ⟨d1, d2⟩ := absne hs.le s4
    have hinj := xz_inj s r3 r4 (fun h => c2 (by linarith)) (fun h => c1 (by linarith)) (fun h => d1 (by linarith))
      (fun h => d2 (by linarith)) p (fun h => b2 (by linarith)) (fun h => a2 (by linarith))
      (fun h => a1 (by linarith)) (fun h => b1 (by linarith)) q
    have hs' : |s| ≤ 1 / 30 := by rw [abs_of_pos hs]; linarith
    exact Bf_eq_zero s r3 r4 hs' h3.le h4.le hinj b hb'

/-- step 2: `t4` real nonzero, `t2, t3` complex -/
theorem step2 (b t2 t3 : ℂ) (r4 : ℝ) (hb : ‖b‖ < 1 / 10) (h2 : ‖t2‖ < 1 / 10) (h3 : ‖t3‖ < 1 / 10)
    (h4 : |r4| < 1 / 30) (n4 : r4 ≠ 0) : Bf b t2 t3 r4 = 0 := by
  have n4' : ‖(r4 : ℂ)‖ < 1 / 10 := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  have hm0 : 0 < |r4| := abs_pos.2 n4
  have key := id_step (fun z => Bf b t2 z r4)
    (Bf_diff_sb (f1 := fun _ => b) (f2 := fun _ => t2) (f3 := fun z => z) (f4 := fun _ => (r4 : ℂ))
      (differentiable_const _) (differentiable_const _) differentiable_fun_id (differentiable_const _)
      Metric.isOpen_ball (fun z hz => ⟨hb, h2, by simpa using hz, n4'⟩))
    |r4| hm0 (fun s hs hsm => ?_) t3 (by simpa using h3)
  · exact key
  · obtain ⟨a1, a2⟩ := absne hs.le hsm
    have hs3 : |s| < 1 / 30 := by rw [abs_of_pos hs]; linarith
    exact step1 b t2 s r4 hb h2 hs3 h4 hs.ne' n4 (fun h => a2 (by linarith)) (fun h => a1 (by linarith))

/-- step 3: all four complex -/
theorem Bf_sb (b t2 t3 t4 : ℂ) (H : SB b t2 t3 t4) : Bf b t2 t3 t4 = 0 := by
  obtain ⟨hb, h2, h3, h4⟩ := H
  have key := id_step (fun z => Bf b t2 t3 z)
    (Bf_diff_sb (f1 := fun _ => b) (f2 := fun _ => t2) (f3 := fun _ => t3) (f4 := fun z => z)
      (differentiable_const _) (differentiable_const _) (differentiable_const _) differentiable_fun_id
      Metric.isOpen_ball (fun z hz => ⟨hb, h2, h3, by simpa using hz⟩))
    (1 / 30) (by norm_num) (fun s hs hsm => ?_) t4 (by simpa using h4)
  · exact key
  · have hs3 : |s| < 1 / 30 := by rw [abs_of_pos hs]; exact hsm
    exact step2 b t2 t3 s hb h2 h3 hs3 hs.ne'

/-- **the generating identity on the small ball** (sin-cleared form, `T = Tq`) -/
theorem HM_Tq (b t2 t3 t4 : ℂ) (H : SB b t2 t3 t4) :
    Summable (fun j => Tq j b t2 t3 t4) ∧
    sinPh b t2 t3 t4 * tauP b t2 t3 t4 * (1 - b * t2 * t3 * t4 * ∑' j, Tq j b t2 t3 t4)
      = phP b t2 t3 t4 * sinT b t2 t3 t4 := by
  refine ⟨Tq_summable H, ?_⟩
  have h0 := Bf_sb b t2 t3 t4 H
  have hts : ∑' j, tm j b t2 t3 t4 = xiP b t2 t3 t4 * gP b t2 t3 t4 * ∑' j, Tq j b t2 t3 t4 := by
    simp_rw [tm_eq_Tq]; exact tsum_mul_left
  simp only [Bf] at h0
  rw [hts] at h0
  have hg := gP_mul b t2 t3 t4
  have hx : xiP b t2 t3 t4 = b * t2 * t3 * t4 * tauP b t2 t3 t4 := by simp only [xiP, tauP]; ring
  rw [hx] at h0
  rw [← hg]
  linear_combination phP b t2 t3 t4 * h0

end
end WCU487


/-! wCU (mo-487033): the closed form of `ckc` and `Tq j = T_{j+1}` in the product form of the statement
(`wC`, `TkC` below are the defs handed to the extraction helper). -/

namespace WCU487
noncomputable section
open Finset

/-- `C(4k,2k) / ((4k-1) k^7 C(2k,k)^8)` -/
def wCc (k : ℕ) : ℂ :=
  ((4 * k).choose (2 * k) : ℂ) / ((4 * (k : ℂ) - 1) * (k : ℂ) ^ 7 * ((2 * k).choose k : ℂ) ^ 8)

/-- `T_k` in the product form -/
def TkC (k : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  wCc k * Pk k (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)
    * (∏ i ∈ range (k - 1), ((1 - b ^ 2 / ((i : ℂ) + 1) ^ 2) * (1 - t2 ^ 2 / ((i : ℂ) + 1) ^ 2)
        * (1 - t3 ^ 2 / ((i : ℂ) + 1) ^ 2) * (1 - t4 ^ 2 / ((i : ℂ) + 1) ^ 2)
        * (1 - ta1 b t2 t3 t4 ^ 2 / ((i : ℂ) + 1) ^ 2) * (1 - ta2 b t2 t3 t4 ^ 2 / ((i : ℂ) + 1) ^ 2)
        * (1 - ta3 b t2 t3 t4 ^ 2 / ((i : ℂ) + 1) ^ 2) * (1 - ta4 b t2 t3 t4 ^ 2 / ((i : ℂ) + 1) ^ 2)))
    / (∏ i ∈ range (2 * k), ((1 - ph1 b t2 t3 t4 ^ 2 / ((i : ℂ) + 1) ^ 2) * (1 - ph2 b t2 t3 t4 ^ 2 / ((i : ℂ) + 1) ^ 2)
        * (1 - ph3 b t2 t3 t4 ^ 2 / ((i : ℂ) + 1) ^ 2) * (1 - ph4 b t2 t3 t4 ^ 2 / ((i : ℂ) + 1) ^ 2)))

theorem ckc_closed : ∀ j : ℕ,
    ckc j = (Nat.centralBinom (2 * (j + 1)) : ℂ) * ((j : ℂ) + 1) ^ 9 / (4 * ((j : ℂ) + 1) - 1)
  | 0 => by
      have : Nat.centralBinom 2 = 6 := by decide
      simp only [ckc, Nat.cast_zero, zero_add, mul_one, this]
      norm_num
  | j + 1 => by
      have ih := ckc_closed j
      have e1 := Nat.succ_mul_centralBinom_succ (2 * (j + 1))
      have e2 := Nat.succ_mul_centralBinom_succ (2 * (j + 1) + 1)
      rw [show 2 * (j + 1 + 1) = 2 * (j + 1) + 1 + 1 by ring]
      have f1 : (2 * ((j : ℂ) + 1) + 1) * (Nat.centralBinom (2 * (j + 1) + 1) : ℂ)
          = 2 * (2 * (2 * ((j : ℂ) + 1)) + 1) * (Nat.centralBinom (2 * (j + 1)) : ℂ) := by exact_mod_cast e1
      have f2 : (2 * ((j : ℂ) + 1) + 1 + 1) * (Nat.centralBinom (2 * (j + 1) + 1 + 1) : ℂ)
          = 2 * (2 * (2 * ((j : ℂ) + 1) + 1) + 1) * (Nat.centralBinom (2 * (j + 1) + 1) : ℂ) := by
        exact_mod_cast e2
      have p1 : (2 * ((j : ℂ) + 1) + 1) ≠ 0 := by
        have : (2 * ((j : ℝ) + 1) + 1) ≠ 0 := by positivity
        exact_mod_cast this
      have p2 : (2 * ((j : ℂ) + 1) + 1 + 1) ≠ 0 := by
        have : (2 * ((j : ℝ) + 1) + 1 + 1) ≠ 0 := by positivity
        exact_mod_cast this
      have p3 : (4 * ((j : ℂ) + 1) - 1) ≠ 0 := by
        have : (4 * ((j : ℝ) + 1) - 1) ≠ 0 := by
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
        exact_mod_cast this
      have p4 : (4 * ((j : ℂ) + 1 + 1) - 1) ≠ 0 := by
        have : (4 * ((j : ℝ) + 1 + 1) - 1) ≠ 0 := by
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
        exact_mod_cast this
      have hx0 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
      have hc : ((j + 1 : ℕ) : ℂ) + 1 = (j : ℂ) + 1 + 1 := by push_cast; ring
      have hdef : ckc (j + 1) = ckc j * (2 * (4 * ((j : ℂ) + 1) + 1) * (4 * ((j : ℂ) + 1) - 1)
          * ((j : ℂ) + 1 + 1) ^ 8 / ((2 * ((j : ℂ) + 1) + 1) * ((j : ℂ) + 1) ^ 9)) := rfl
      rw [hc, hdef]
      generalize hx : (j : ℂ) + 1 = x at *
      have ihc : ckc j * (4 * x - 1) = (Nat.centralBinom (2 * (j + 1)) : ℂ) * x ^ 9 := by
        rw [ih, div_mul_cancel₀ _ p3]
      have hD : (2 * x + 1) * x ^ 9 ≠ 0 := mul_ne_zero p1 (pow_ne_zero 9 hx0)
      have hND : 2 * (4 * x + 1) * (4 * x - 1) * (x + 1) ^ 8 / ((2 * x + 1) * x ^ 9) * ((2 * x + 1) * x ^ 9)
          = 2 * (4 * x + 1) * (4 * x - 1) * (x + 1) ^ 8 := div_mul_cancel₀ _ hD
      rw [eq_div_iff p4]
      have hK : (4 * x - 1) * ((2 * x + 1) * x ^ 9) * (2 * x + 1) * (2 * x + 1 + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero p3 hD) p1) p2
      apply mul_left_cancel₀ hK
      linear_combination ((4 * x - 1) * (2 * x + 1) * (2 * x + 1 + 1) * (4 * (x + 1) - 1) * ckc j) * hND
        + ((2 * x + 1) * (2 * x + 1 + 1) * (4 * (x + 1) - 1) * (2 * (4 * x + 1) * (4 * x - 1) * (x + 1) ^ 8)) * ihc
        - ((4 * x - 1) * ((2 * x + 1) * x ^ 9) * (2 * x + 1) * (x + 1) ^ 9) * f2
        - ((4 * x - 1) * ((2 * x + 1) * x ^ 9) * (x + 1) ^ 9 * (2 * (2 * (2 * x + 1) + 1))) * f1

/-- `qq x n = (n!)^2 ∏_{l<n} (1 - x^2/(l+1)^2)` -/
theorem qq_fac (x : ℂ) (n : ℕ) :
    qq x n = (∏ l ∈ range n, ((l : ℂ) + 1)) ^ 2 * ∏ l ∈ range n, (1 - x ^ 2 / ((l : ℂ) + 1) ^ 2) := by
  rw [qq_eq_qqs, qqs, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  have hl : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  push_cast
  field_simp
  ring

theorem prod_fac (n : ℕ) : ∏ l ∈ range n, ((l : ℂ) + 1) = (n.factorial : ℂ) := by
  rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl

/-- `ckc j (j!)^16 / ((2j+2)!)^8 = wC(j+1)` -/
theorem ckc_w (j : ℕ) :
    ckc j * (∏ l ∈ range j, ((l : ℂ) + 1)) ^ 16 / (∏ l ∈ range (2 * j + 2), ((l : ℂ) + 1)) ^ 8 = wCc (j + 1) := by
  rw [prod_fac, prod_fac, ckc_closed, wCc]
  set k : ℕ := j + 1 with hk
  have h4 : 4 * k = 2 * (2 * k) := by ring
  rw [h4, ← Nat.centralBinom_eq_two_mul_choose, ← Nat.centralBinom_eq_two_mul_choose]
  have hfac : Nat.centralBinom k * k.factorial * k.factorial = (2 * k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
    exact this
  have hkf : k.factorial = k * j.factorial := by rw [hk, Nat.factorial_succ]
  rw [hkf] at hfac
  have hfC : (Nat.centralBinom k : ℂ) * ((k : ℂ) * j.factorial) * ((k : ℂ) * j.factorial)
      = ((2 * k).factorial : ℂ) := by exact_mod_cast hfac
  have h22 : 2 * j + 2 = 2 * k := by omega
  rw [h22, ← hfC]
  have hkC : ((k : ℕ) : ℂ) = (j : ℂ) + 1 := by rw [hk]; push_cast; ring
  rw [hkC]
  have p3 : (4 * ((j : ℂ) + 1) - 1) ≠ 0 := by
    have : (4 * ((j : ℝ) + 1) - 1) ≠ 0 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith
    exact_mod_cast this
  have p5 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have p6 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have p7 : (Nat.centralBinom k : ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k).ne'
  field_simp

/-- `Tq j = T_{j+1}` -/
theorem Tq_eq (j : ℕ) (b t2 t3 t4 : ℂ) : Tq j b t2 t3 t4 = TkC (j + 1) b t2 t3 t4 := by
  simp only [TkC]
  rw [← ckc_w j]
  simp only [Tq, Aq, DQ, qq_fac, Nat.add_sub_cancel, show 2 * (j + 1) = 2 * j + 2 by ring, prod_mul_distrib]
  push_cast
  ring

theorem HM_TkC (b t2 t3 t4 : ℂ) (H : SB b t2 t3 t4) :
    Summable (fun j => TkC (j + 1) b t2 t3 t4) ∧
    sinPh b t2 t3 t4 * tauP b t2 t3 t4 * (1 - b * t2 * t3 * t4 * ∑' j, TkC (j + 1) b t2 t3 t4)
      = phP b t2 t3 t4 * sinT b t2 t3 t4 := by
  have h := HM_Tq b t2 t3 t4 H
  simp only [Tq_eq] at h
  exact h

end
end WCU487

/-! h14 (helper of wCU), mo-487033 steps L13-L15: Sun's identities (2)-(4) from the generating identity `HM`.
Along two complex lines θ = s·v (u = s²) the series ∑ Tk is holomorphic in u; its Taylor coefficients are computed
termwise (Cauchy estimates, `sum_TS`) and, via `HM` and sin(πz) = πz·snc(z²), from the sinc products (`rhs_TS`).
Directions: v1 = (2,2,2,4) gives (2); v2 = (5-3i,1+3i,1+3i,3+3i) (e1 = 0) gives (3) and (4).
Appended after shift.lean + bridge.lean (uses ph1..ph4, ta1..ta4, PC, es1..es4, Pk; defines nothing of theirs). -/


noncomputable section
namespace WCU487.Ext
open Filter Topology Asymptotics Finset Metric

/-! ### E1. truncated expansions `f = ∑_{n<N} c n z^n + O(z^N)` at `0` -/

/-- `∑_{n<N} c n z^n` -/
def ps (c : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ := ∑ n ∈ range N, c n * z ^ n

/-- `f = ps c N + O(z^N)` at `0` -/
def TS (N : ℕ) (f : ℂ → ℂ) (c : ℕ → ℂ) : Prop := (fun z => f z - ps c N z) =O[𝓝 0] fun z => z ^ N

/-- Cauchy product of coefficient sequences -/
def cv (c d : ℕ → ℂ) (n : ℕ) : ℂ := ∑ p ∈ antidiagonal n, c p.1 * d p.2

/-- the polynomial `∑_{n<N} c n X^n` -/
def pol (c : ℕ → ℂ) (N : ℕ) : Polynomial ℂ := ∑ n ∈ range N, Polynomial.C (c n) * Polynomial.X ^ n

theorem pol_eval (c : ℕ → ℂ) (N : ℕ) (z : ℂ) : (pol c N).eval z = ps c N z := by
  simp [pol, ps, Polynomial.eval_finsetSum]

theorem pol_coeff (c : ℕ → ℂ) (N m : ℕ) (hm : m < N) : (pol c N).coeff m = c m := by
  simp [pol, Polynomial.finsetSum_coeff, hm]

theorem ps_cont (c : ℕ → ℂ) (N : ℕ) : Continuous (ps c N) := by
  unfold ps; fun_prop

theorem bdd1 {g : ℂ → ℂ} (hg : Continuous g) : g =O[𝓝 0] fun _ => (1 : ℂ) :=
  (hg.tendsto 0).isBigO_one ℂ

theorem pow_O {M n : ℕ} (h : M ≤ n) : (fun z : ℂ => z ^ n) =O[𝓝 0] fun z => z ^ M := by
  have h1 : (fun z : ℂ => z ^ M * z ^ (n - M)) =O[𝓝 0] fun z => z ^ M * 1 :=
    (isBigO_refl _ _).mul (bdd1 (continuous_pow _))
  refine h1.congr' (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => by simp)
  simp only; rw [← pow_add, Nat.add_sub_cancel' h]

theorem ts_bdd {N : ℕ} {f : ℂ → ℂ} {c : ℕ → ℂ} (h : TS N f c) : f =O[𝓝 0] fun _ => (1 : ℂ) :=
  ((h.trans (bdd1 (continuous_pow N))).add (bdd1 (ps_cont c N))).congr'
    (Eventually.of_forall fun z => by simp) EventuallyEq.rfl

theorem ps_mul_sub (c d : ℕ → ℂ) (N : ℕ) :
    (fun z => ps c N z * ps d N z - ps (cv c d) N z) =O[𝓝 0] fun z => z ^ N := by
  have hdvd : Polynomial.X ^ N ∣ pol c N * pol d N - pol (cv c d) N := by
    rw [Polynomial.X_pow_dvd_iff]
    intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_mul, pol_coeff _ _ _ hm, sub_eq_zero]
    refine sum_congr rfl fun x hx => ?_
    have h1 := mem_antidiagonal.1 hx
    rw [pol_coeff _ _ _ (by omega), pol_coeff _ _ _ (by omega)]
  obtain ⟨s, hs⟩ := hdvd
  have key : ∀ z, ps c N z * ps d N z - ps (cv c d) N z = z ^ N * s.eval z := by
    intro z
    have := congrArg (Polynomial.eval z) hs
    simpa [Polynomial.eval_mul, Polynomial.eval_sub, pol_eval] using this
  have : (fun z : ℂ => z ^ N * s.eval z) =O[𝓝 0] fun z => z ^ N * 1 :=
    (isBigO_refl _ _).mul (bdd1 (Polynomial.continuous s))
  simpa [key] using this

section TSlemmas
variable {N : ℕ} {f g : ℂ → ℂ} {c d : ℕ → ℂ}

theorem ts_mul (hf : TS N f c) (hg : TS N g d) : TS N (fun z => f z * g z) (cv c d) := by
  have hgb := ts_bdd hg
  unfold TS at *
  have h1 : (fun z => (f z - ps c N z) * g z) =O[𝓝 0] fun z => z ^ N * 1 := hf.mul hgb
  have h2 : (fun z => ps c N z * (g z - ps d N z)) =O[𝓝 0] fun z => 1 * z ^ N :=
    (bdd1 (ps_cont c N)).mul hg
  simp only [mul_one] at h1; simp only [one_mul] at h2
  refine ((h1.add h2).add (ps_mul_sub c d N)).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only; ring

theorem ts_add (hf : TS N f c) (hg : TS N g d) : TS N (fun z => f z + g z) (fun n => c n + d n) := by
  refine (IsBigO.add hf hg).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only [ps, add_mul, sum_add_distrib]; try ring

theorem ts_sub (hf : TS N f c) (hg : TS N g d) : TS N (fun z => f z - g z) (fun n => c n - d n) := by
  refine (IsBigO.sub hf hg).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only [ps, sub_mul, sum_sub_distrib]; try ring

theorem ts_cmul (a : ℂ) (hf : TS N f c) : TS N (fun z => a * f z) (fun n => a * c n) := by
  refine (IsBigO.const_mul_left hf a).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only [ps]; rw [mul_sub, mul_sum]; congr 1; exact sum_congr rfl fun n _ => by ring

theorem ts_congr (hf : TS N f c) (hfg : f =ᶠ[𝓝 0] g) : TS N g c :=
  IsBigO.congr' hf (hfg.mono fun z hz => by simp only [hz]) EventuallyEq.rfl

theorem ts_mono {M : ℕ} (hMN : M ≤ N) (h : TS N f c) : TS M f c := by
  have h2 : (fun z => ∑ n ∈ Ico M N, c n * z ^ n) =O[𝓝 0] fun z => z ^ M :=
    IsBigO.fun_sum fun n hn => (pow_O (mem_Ico.1 hn).1).const_mul_left (c n)
  refine ((IsBigO.trans h (pow_O hMN)).add h2).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
  simp only [ps]; rw [← sum_range_add_sum_Ico _ hMN]; ring

theorem ts_mul_sq (h : TS N f c) :
    TS (N + 2) (fun z => z ^ 2 * f z) (fun n => if n < 2 then 0 else c (n - 2)) := by
  have hp : ∀ z, ps (fun n => if n < 2 then 0 else c (n - 2)) (N + 2) z = z ^ 2 * ps c N z := by
    intro z; simp only [ps]; rw [sum_range_succ', sum_range_succ', mul_sum]
    simp only [show ∀ i : ℕ, ¬ (i + 1 + 1 < 2) from fun i => by omega, if_false,
      show ∀ i : ℕ, i + 1 + 1 - 2 = i from fun i => by omega]
    simp; exact sum_congr rfl fun i _ => by ring
  unfold TS at *
  refine ((isBigO_refl (fun z : ℂ => z ^ 2) (𝓝 0)).mul h).congr'
    (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · simp only [hp]; ring
  · simp only; ring

theorem ps_zero_of_O : ∀ (N : ℕ) (e : ℕ → ℂ), (fun z => ps e N z) =O[𝓝[≠] 0] (fun z => z ^ N) →
    ∀ n < N, e n = 0 := by
  intro N
  induction N with
  | zero => intro e _ n hn; omega
  | succ N ih =>
    intro e h
    have hsplit : ∀ z, ps e (N + 1) z = e 0 + z * ps (fun n => e (n + 1)) N z := by
      intro z; simp only [ps]; rw [sum_range_succ', mul_sum]; simp only [pow_succ]
      rw [add_comm]; congr 1; · simp
      exact sum_congr rfl fun i _ => by ring
    have h0 : e 0 = 0 := by
      have t1 : Tendsto (fun z => ps e (N + 1) z) (𝓝[≠] 0) (𝓝 (ps e (N + 1) 0)) :=
        ((ps_cont e (N + 1)).tendsto 0).mono_left nhdsWithin_le_nhds
      have t2 : Tendsto (fun z => ps e (N + 1) z) (𝓝[≠] 0) (𝓝 0) := by
        apply h.trans_tendsto
        have : Tendsto (fun z : ℂ => z ^ (N + 1)) (𝓝 0) (𝓝 (0 ^ (N + 1))) := (continuous_pow _).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      have := tendsto_nhds_unique t1 t2
      simpa [hsplit] using this
    have h1 : (fun z => ps (fun n => e (n + 1)) N z) =O[𝓝[≠] 0] fun z => z ^ N := by
      rw [isBigO_iff] at h ⊢
      obtain ⟨C, hC⟩ := h
      refine ⟨C, ?_⟩
      filter_upwards [hC, self_mem_nhdsWithin] with z hz hz0
      rw [hsplit, h0, zero_add, norm_mul, pow_succ', norm_mul, mul_left_comm] at hz
      exact le_of_mul_le_mul_left hz (norm_pos_iff.2 hz0)
    intro n hn
    rcases n with _ | n
    · exact h0
    · exact ih _ h1 n (by omega)

theorem ts_unique (hc : TS N f c) (hd : TS N f d) : ∀ n < N, c n = d n := by
  have h' : (fun z => ps (fun n => c n - d n) N z) =O[𝓝[≠] 0] fun z => z ^ N := by
    refine ((IsBigO.sub hd hc).mono nhdsWithin_le_nhds).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
    simp only [ps, sub_mul, sum_sub_distrib]; try ring
  intro n hn
  exact sub_eq_zero.1 (ps_zero_of_O N _ h' n hn)

theorem ts_div {G D : ℂ → ℂ} {g e : ℕ → ℂ} (hG : TS N G g) (hD : TS N D d)
    (hDc : ContinuousAt D 0) (hD0 : D 0 ≠ 0) (hc : ∀ n < N, cv d e n = g n) :
    TS N (fun z => G z / D z) e := by
  have hinv : (fun z => (D z)⁻¹) =O[𝓝 0] fun _ => (1 : ℂ) := (hDc.inv₀ hD0).tendsto.isBigO_one ℂ
  have e1 : ps (cv d e) N = ps g N := by
    funext z; simp only [ps]; exact sum_congr rfl fun n hn => by rw [hc n (mem_range.1 hn)]
  have h3 := ps_mul_sub d e N
  rw [e1] at h3
  have a2 : (fun z => (D z - ps d N z) * ps e N z) =O[𝓝 0] fun z => z ^ N * 1 := IsBigO.mul hD (bdd1 (ps_cont e N))
  simp only [mul_one] at a2
  have hnum : (fun z => G z - D z * ps e N z) =O[𝓝 0] fun z => z ^ N := by
    refine ((IsBigO.sub hG a2).sub h3).congr' (Eventually.of_forall fun z => ?_) EventuallyEq.rfl
    simp only; ring
  have h4 := hnum.mul hinv
  simp only [mul_one] at h4
  refine h4.congr' ((hDc.eventually_ne hD0).mono fun z hz => ?_) EventuallyEq.rfl
  simp only; field_simp; try ring

end TSlemmas

/-! ### E2. Taylor remainders with uniform constants -/

theorem tail_bound (a : ℕ → ℂ) (f : ℂ → ℂ) (B ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ n, ‖a n‖ ≤ B * ρ ^ n)
    (hf : ∀ z : ℂ, ‖z‖ < ρ⁻¹ → HasSum (fun n => a n * z ^ n) (f z)) (N : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ (2 * ρ)⁻¹) : ‖f z - ps a N z‖ ≤ 2 * B * (ρ * ‖z‖) ^ N := by
  have hB : 0 ≤ B := by have := ha 0; simp at this; exact (norm_nonneg _).trans this
  have hr0 : 0 ≤ ρ * ‖z‖ := by positivity
  have hr1 : ρ * ‖z‖ ≤ 1 / 2 := by
    calc ρ * ‖z‖ ≤ ρ * (2 * ρ)⁻¹ := by gcongr
      _ = 1 / 2 := by field_simp
  have hz' : ‖z‖ < ρ⁻¹ := by
    have : (2 * ρ)⁻¹ < ρ⁻¹ := by rw [inv_lt_inv₀ (by positivity) hρ]; linarith
    linarith
  have h1 := (hasSum_nat_add_iff' N).2 (hf z hz')
  have hg : HasSum (fun n => B * (ρ * ‖z‖) ^ N * (ρ * ‖z‖) ^ n) (B * (ρ * ‖z‖) ^ N * (1 - ρ * ‖z‖)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left _
  have h3 := h1.norm_le_of_bounded hg (fun n => by
    rw [norm_mul, norm_pow]
    calc ‖a (n + N)‖ * ‖z‖ ^ (n + N) ≤ B * ρ ^ (n + N) * ‖z‖ ^ (n + N) := by gcongr; exact ha _
      _ = B * (ρ * ‖z‖) ^ N * (ρ * ‖z‖) ^ n := by ring)
  have h2 : (1 - ρ * ‖z‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ‖f z - ps a N z‖ ≤ B * (ρ * ‖z‖) ^ N * (1 - ρ * ‖z‖)⁻¹ := h3
    _ ≤ B * (ρ * ‖z‖) ^ N * 2 := by gcongr
    _ = 2 * B * (ρ * ‖z‖) ^ N := by ring

theorem TS_of_series (a : ℕ → ℂ) (f : ℂ → ℂ) (B ρ : ℝ) (hρ : 0 < ρ) (ha : ∀ n, ‖a n‖ ≤ B * ρ ^ n)
    (hf : ∀ z : ℂ, ‖z‖ < ρ⁻¹ → HasSum (fun n => a n * z ^ n) (f z)) (N : ℕ) : TS N f a := by
  apply IsBigO.of_bound (2 * B * ρ ^ N)
  filter_upwards [closedBall_mem_nhds (0:ℂ) (by positivity : (0:ℝ) < (2 * ρ)⁻¹)] with z hz
  rw [mem_closedBall, dist_zero_right] at hz
  rw [norm_pow]
  calc _ ≤ 2 * B * (ρ * ‖z‖) ^ N := tail_bound a f B ρ hρ ha hf N z hz
    _ = _ := by ring

theorem taylor_coef (f : ℂ → ℂ) (R B : ℝ) (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hB : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ B) (n : ℕ) :
    ‖iteratedDeriv n f 0 / n.factorial‖ ≤ B * (2 / R) ^ n := by
  have hR2 : 0 < R / 2 := by positivity
  have hcl : closure (ball (0:ℂ) (R / 2)) ⊆ ball 0 R := by
    rw [closure_ball _ hR2.ne']; exact closedBall_subset_ball (by linarith)
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR2 ((hf.mono hcl).diffContOnCl)
    (fun z hz => hB z ((sphere_subset_closedBall.trans (closedBall_subset_ball (by linarith))) hz))
  rw [norm_div, Complex.norm_natCast]
  have hf0 : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hf0]
  calc ‖iteratedDeriv n f 0‖ ≤ n.factorial * B / (R / 2) ^ n := h
    _ = B * (2 / R) ^ n * n.factorial := by rw [div_pow, div_pow]; field_simp; try ring

theorem taylor_hasSum (f : ℂ → ℂ) (R : ℝ) (hf : DifferentiableOn ℂ f (ball 0 R)) (z : ℂ)
    (hz : z ∈ ball (0:ℂ) R) : HasSum (fun n => iteratedDeriv n f 0 / n.factorial * z ^ n) (f z) := by
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  have e : (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (z - 0) ^ n • iteratedDeriv n f 0) =
      fun n => iteratedDeriv n f 0 / n.factorial * z ^ n := by
    funext n; simp only [sub_zero, smul_eq_mul]; rw [div_eq_mul_inv]; ring
  rw [e] at h; exact h

theorem taylor_bound (f : ℂ → ℂ) (R B : ℝ) (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hB : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ B) (N : ℕ) (z : ℂ) (hz : ‖z‖ ≤ R / 4) :
    ‖f z - ps (fun n => iteratedDeriv n f 0 / n.factorial) N z‖ ≤ 2 * B * (2 / R * ‖z‖) ^ N := by
  apply tail_bound _ f B (2 / R) (by positivity) (taylor_coef f R B hR hf hB)
  · intro w hw
    apply taylor_hasSum f R hf
    rw [mem_ball, dist_zero_right]
    rw [inv_div] at hw; linarith
  · have : (2 * (2 / R))⁻¹ = R / 4 := by field_simp; ring
    rw [this]; exact hz

/-- termwise Taylor coefficients of a uniformly summable series of holomorphic functions -/
theorem sum_TS (F : ℕ → ℂ → ℂ) (R : ℝ) (hR : 0 < R) (Bk : ℕ → ℝ) (hBk : Summable Bk)
    (hF : ∀ k, DifferentiableOn ℂ (F k) (ball 0 R)) (hb : ∀ k, ∀ z ∈ ball (0:ℂ) R, ‖F k z‖ ≤ Bk k)
    (S : ℂ → ℂ) (hS : ∀ z ∈ ball (0:ℂ) R, HasSum (fun k => F k z) (S z)) (N : ℕ) :
    (∀ n, Summable (fun k => iteratedDeriv n (F k) 0 / n.factorial)) ∧
    TS N S (fun n => ∑' k, iteratedDeriv n (F k) 0 / n.factorial) := by
  have hsum : ∀ n, Summable (fun k => iteratedDeriv n (F k) 0 / n.factorial) := fun n =>
    Summable.of_norm_bounded (hBk.mul_right ((2 / R) ^ n))
      (fun k => taylor_coef (F k) R (Bk k) hR (hF k) (hb k) n)
  refine ⟨hsum, ?_⟩
  apply IsBigO.of_bound (2 * (∑' k, Bk k) * (2 / R) ^ N)
  filter_upwards [closedBall_mem_nhds (0:ℂ) (by positivity : (0:ℝ) < R / 4)] with z hz
  rw [mem_closedBall, dist_zero_right] at hz
  have hzR : z ∈ ball (0:ℂ) R := by rw [mem_ball, dist_zero_right]; linarith [norm_nonneg z]
  have h1 : HasSum (fun k => F k z - ps (fun n => iteratedDeriv n (F k) 0 / n.factorial) N z)
      (S z - ps (fun n => ∑' k, iteratedDeriv n (F k) 0 / n.factorial) N z) := by
    apply (hS z hzR).sub
    simp only [ps]
    exact hasSum_sum fun n _ => (hsum n).hasSum.mul_right _
  have h2 : HasSum (fun k => 2 * Bk k * (2 / R * ‖z‖) ^ N) (2 * (∑' k, Bk k) * (2 / R * ‖z‖) ^ N) :=
    (hBk.hasSum.mul_left 2).mul_right _
  have h3 := h1.norm_le_of_bounded h2 (fun k => taylor_bound (F k) R (Bk k) hR (hF k) (hb k) N z hz)
  calc _ ≤ 2 * (∑' k, Bk k) * (2 / R * ‖z‖) ^ N := h3
    _ = 2 * (∑' k, Bk k) * (2 / R) ^ N * ‖z ^ N‖ := by rw [norm_pow]; ring



/-! ### E3. products of linear factors: `∏ (1 - β z) = exp(-∑ β z - ∑ β² z²/2 - ∑ β³ z³/3) + O(z⁴)` -/

/-- coefficients of `exp(-a1 z - a2 z^2/2 - a3 z^3/3)` up to `z^3` -/
def pat (a1 a2 a3 : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => -a1
  | 2 => (a1 ^ 2 - a2) / 2
  | 3 => -(a1 ^ 3 - 3 * a1 * a2 + 2 * a3) / 6
  | _ => 0

theorem cv_eq (c d : ℕ → ℂ) (n : ℕ) : cv c d n = ∑ k ∈ range (n + 1), c k * d (n - k) := by
  rw [cv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem ts_ccongr {N : ℕ} {f : ℂ → ℂ} {c d : ℕ → ℂ} (h : TS N f c) (hcd : ∀ n < N, c n = d n) :
    TS N f d := by
  have : ps c N = ps d N := by
    funext z; simp only [ps]; exact sum_congr rfl fun n hn => by rw [hcd n (mem_range.1 hn)]
  unfold TS at *; rw [← this]; exact h

theorem cv_pat (a1 a2 a3 b1 b2 b3 : ℂ) :
    ∀ n < 4, cv (pat a1 a2 a3) (pat b1 b2 b3) n = pat (a1 + b1) (a2 + b2) (a3 + b3) n := by
  intro n hn
  interval_cases n <;> simp [cv_eq, sum_range_succ, pat] <;> ring

theorem ts_exact {N : ℕ} {f : ℂ → ℂ} {c : ℕ → ℂ} (h : ∀ z, f z = ps c N z) : TS N f c := by
  unfold TS; simp only [h, sub_self]; exact isBigO_zero _ _

theorem ts_of_rem {N : ℕ} {f : ℂ → ℂ} {c : ℕ → ℂ} (r : ℂ → ℂ) (hr : Continuous r)
    (h : ∀ z, f z - ps c N z = z ^ N * r z) : TS N f c := by
  unfold TS; simp only [h]
  simpa using (isBigO_refl (fun z : ℂ => z ^ N) (𝓝 0)).mul (bdd1 hr)

theorem ts_lin (β : ℂ) : TS 4 (fun z => 1 - β * z) (pat β (β ^ 2) (β ^ 3)) :=
  ts_exact fun z => by simp [ps, sum_range_succ, pat]; ring

theorem ts_prod {ι : Type*} (s : Finset ι) (β : ι → ℂ) :
    TS 4 (fun z => ∏ j ∈ s, (1 - β j * z)) (pat (∑ j ∈ s, β j) (∑ j ∈ s, β j ^ 2) (∑ j ∈ s, β j ^ 3)) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ts_exact fun z => by simp [ps, sum_range_succ, pat]
  · intro j s hj ih
    simp only [prod_insert hj, sum_insert hj]
    exact ts_ccongr (ts_mul (ts_lin (β j)) ih) (cv_pat _ _ _ _ _ _)

/-- `∏_{i<m} ∏_j (1 - a_j u/(i+1)^2)` -/
def G (m : ℕ) {n : ℕ} (a : Fin n → ℂ) (u : ℂ) : ℂ := ∏ i ∈ range m, ∏ j, (1 - a j * u / ((i:ℂ) + 1) ^ 2)

/-- `∑_{i<m} 1/(i+1)^r` -/
def hs (r m : ℕ) : ℂ := ∑ i ∈ range m, 1 / ((i:ℂ) + 1) ^ r

theorem sum_aux (m n r : ℕ) (a : Fin n → ℂ) :
    ∑ p ∈ range m ×ˢ (univ : Finset (Fin n)), (a p.2 / ((p.1:ℂ) + 1) ^ 2) ^ r = (∑ j, a j ^ r) * hs (2 * r) m := by
  rw [sum_product, hs, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [div_pow, ← pow_mul]; ring

theorem ts_G (m n : ℕ) (a : Fin n → ℂ) :
    TS 4 (G m a) (pat ((∑ j, a j) * hs 2 m) ((∑ j, a j ^ 2) * hs 4 m) ((∑ j, a j ^ 3) * hs 6 m)) := by
  have e : G m a = fun z => ∏ p ∈ range m ×ˢ (univ : Finset (Fin n)), (1 - a p.2 / ((p.1:ℂ) + 1) ^ 2 * z) := by
    funext z; rw [prod_product]; simp only [G]
    exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by ring
  rw [e]
  have h1 := sum_aux m n 1 a; simp only [pow_one, mul_one] at h1
  have h2 := sum_aux m n 2 a; have h3 := sum_aux m n 3 a
  simp only [Nat.reduceMul] at h2 h3
  rw [← h1, ← h2, ← h3]
  exact ts_prod _ _

/-! ### E4. the terms along a complex line, bounds -/

/-- `C(4k,2k)/((4k-1) k^7 C(2k,k)^8)` -/
def wC (k : ℕ) : ℂ := ((4*k).choose (2*k) : ℂ) / ((4*(k:ℂ)-1) * (k:ℂ)^7 * ((2*k).choose k : ℂ)^8)

/-- the `k`-th term of the generating series in the coordinates `θ = (b, t2, t3, t4)` -/
def Tk (k : ℕ) (b t2 t3 t4 : ℂ) : ℂ :=
  wC k * Pk k (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)
    * (∏ i ∈ range (k - 1), ((1 - b ^ 2 / ((i:ℂ) + 1) ^ 2) * (1 - t2 ^ 2 / ((i:ℂ) + 1) ^ 2)
      * (1 - t3 ^ 2 / ((i:ℂ) + 1) ^ 2) * (1 - t4 ^ 2 / ((i:ℂ) + 1) ^ 2)
      * (1 - (ta1 b t2 t3 t4) ^ 2 / ((i:ℂ) + 1) ^ 2) * (1 - (ta2 b t2 t3 t4) ^ 2 / ((i:ℂ) + 1) ^ 2)
      * (1 - (ta3 b t2 t3 t4) ^ 2 / ((i:ℂ) + 1) ^ 2) * (1 - (ta4 b t2 t3 t4) ^ 2 / ((i:ℂ) + 1) ^ 2)))
    / (∏ i ∈ range (2 * k), ((1 - (ph1 b t2 t3 t4) ^ 2 / ((i:ℂ) + 1) ^ 2)
      * (1 - (ph2 b t2 t3 t4) ^ 2 / ((i:ℂ) + 1) ^ 2) * (1 - (ph3 b t2 t3 t4) ^ 2 / ((i:ℂ) + 1) ^ 2)
      * (1 - (ph4 b t2 t3 t4) ^ 2 / ((i:ℂ) + 1) ^ 2)))

def ee1 (b t2 t3 t4 : ℂ) : ℂ := es1 (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)
def ee2 (b t2 t3 t4 : ℂ) : ℂ := es2 (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)
def ee3 (b t2 t3 t4 : ℂ) : ℂ := es3 (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)
def ee4 (b t2 t3 t4 : ℂ) : ℂ := es4 (ph1 b t2 t3 t4) (ph2 b t2 t3 t4) (ph3 b t2 t3 t4) (ph4 b t2 t3 t4)
def xs (b t2 t3 t4 : ℂ) : Fin 8 → ℂ := ![b ^ 2, t2 ^ 2, t3 ^ 2, t4 ^ 2, (ta1 b t2 t3 t4) ^ 2,
  (ta2 b t2 t3 t4) ^ 2, (ta3 b t2 t3 t4) ^ 2, (ta4 b t2 t3 t4) ^ 2]
def ys (b t2 t3 t4 : ℂ) : Fin 4 → ℂ :=
  ![(ph1 b t2 t3 t4) ^ 2, (ph2 b t2 t3 t4) ^ 2, (ph3 b t2 t3 t4) ^ 2, (ph4 b t2 t3 t4) ^ 2]

/-- `Pk` along the line, in `u = s^2` -/
def PU (k : ℕ) (b t2 t3 t4 u : ℂ) : ℂ :=
  PC ((k:ℂ) - 1/2) (ee1 b t2 t3 t4 * u) (ee2 b t2 t3 t4 * u ^ 2) (ee3 b t2 t3 t4 * u ^ 3)
    (ee4 b t2 t3 t4 * u ^ 4) / 8

/-- `Tk` along the line `s • θ`, as a function of `u = s^2` -/
def Fk (k : ℕ) (b t2 t3 t4 u : ℂ) : ℂ :=
  wC k * PU k b t2 t3 t4 u * G (k - 1) (xs b t2 t3 t4) u / G (2 * k) (ys b t2 t3 t4) u

theorem Tk_line (k : ℕ) (s b t2 t3 t4 : ℂ) :
    Tk k (s * b) (s * t2) (s * t3) (s * t4) = Fk k b t2 t3 t4 (s ^ 2) := by
  have p1 : ph1 (s * b) (s * t2) (s * t3) (s * t4) = s * ph1 b t2 t3 t4 := by unfold ph1; ring
  have p2 : ph2 (s * b) (s * t2) (s * t3) (s * t4) = s * ph2 b t2 t3 t4 := by unfold ph2; ring
  have p3 : ph3 (s * b) (s * t2) (s * t3) (s * t4) = s * ph3 b t2 t3 t4 := by unfold ph3; ring
  have p4 : ph4 (s * b) (s * t2) (s * t3) (s * t4) = s * ph4 b t2 t3 t4 := by unfold ph4; ring
  have q1 : ta1 (s * b) (s * t2) (s * t3) (s * t4) = s * ta1 b t2 t3 t4 := by unfold ta1; ring
  have q2 : ta2 (s * b) (s * t2) (s * t3) (s * t4) = s * ta2 b t2 t3 t4 := by unfold ta2; ring
  have q3 : ta3 (s * b) (s * t2) (s * t3) (s * t4) = s * ta3 b t2 t3 t4 := by unfold ta3; ring
  have q4 : ta4 (s * b) (s * t2) (s * t3) (s * t4) = s * ta4 b t2 t3 t4 := by unfold ta4; ring
  have hP : Pk (k:ℂ) (s * ph1 b t2 t3 t4) (s * ph2 b t2 t3 t4) (s * ph3 b t2 t3 t4) (s * ph4 b t2 t3 t4)
      = PU k b t2 t3 t4 (s ^ 2) := by
    unfold Pk PU; congr 2 <;> simp only [ee1, ee2, ee3, ee4, es1, es2, es3, es4] <;> ring
  unfold Tk Fk
  rw [p1, p2, p3, p4, q1, q2, q3, q4, hP]
  congr 2
  · unfold G xs; refine prod_congr rfl fun i _ => ?_; simp [Fin.prod_univ_succ]; ring
  · funext i; simp [ys, Fin.prod_univ_succ]; ring

theorem wC_bound (k : ℕ) (hk : 1 ≤ k) : ‖wC k‖ ≤ 6561 * (k:ℝ) ^ 8 / 4096 ^ k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hA : ((4 * k).choose (2 * k) : ℝ) ≤ 16 ^ k := by
    have h := Nat.choose_le_two_pow (4 * k) (2 * k)
    have h' : ((4 * k).choose (2 * k) : ℝ) ≤ ((2 ^ (4 * k) : ℕ) : ℝ) := by exact_mod_cast h
    calc ((4 * k).choose (2 * k) : ℝ) ≤ ((2 ^ (4 * k) : ℕ) : ℝ) := h'
      _ = 16 ^ k := by push_cast; rw [pow_mul]; norm_num
  have hBpos : (0:ℝ) < ((2 * k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hB : (4:ℝ) ^ k ≤ 3 * k * ((2 * k).choose k : ℝ) := by
    have h := Nat.four_pow_le_two_mul_add_one_mul_central_binom k
    have h' : ((4 ^ k : ℕ) : ℝ) ≤ (((2 * k + 1) * (2 * k).choose k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    nlinarith
  have hD : 1 ≤ (4 * (k:ℝ) - 1) * (k:ℝ) ^ 7 := by nlinarith [one_le_pow₀ hk' (n := 7)]
  have hden : 0 < (4 * (k:ℝ) - 1) * (k:ℝ) ^ 7 * ((2 * k).choose k : ℝ) ^ 8 :=
    mul_pos (by linarith) (pow_pos hBpos 8)
  have hw : wC k = ((((4 * k).choose (2 * k) : ℝ) / ((4 * (k:ℝ) - 1) * (k:ℝ) ^ 7
      * ((2 * k).choose k : ℝ) ^ 8) : ℝ) : ℂ) := by
    simp only [wC]; push_cast; ring
  rw [hw, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by positivity) hden.le),
    div_le_div_iff₀ hden (by positivity)]
  calc ((4 * k).choose (2 * k) : ℝ) * 4096 ^ k ≤ 16 ^ k * 4096 ^ k := by gcongr
    _ = ((4:ℝ) ^ k) ^ 8 := by rw [← mul_pow, ← pow_mul, mul_comm k 8, pow_mul]; norm_num
    _ ≤ (3 * k * ((2 * k).choose k : ℝ)) ^ 8 := by gcongr
    _ = 6561 * k ^ 8 * ((2 * k).choose k : ℝ) ^ 8 := by ring
    _ ≤ 6561 * k ^ 8 * ((4 * (k:ℝ) - 1) * (k:ℝ) ^ 7 * ((2 * k).choose k : ℝ) ^ 8) := by
        have : ((2 * k).choose k : ℝ) ^ 8 ≤ (4 * (k:ℝ) - 1) * (k:ℝ) ^ 7 * ((2 * k).choose k : ℝ) ^ 8 :=
          le_mul_of_one_le_left (by positivity) hD
        gcongr

def pcL : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(-94720, 0, 0, 1, 0, 3, 6), (-86016, 0, 0, 1, 0, 4, 6), (-58176, 1, 0, 0, 0, 4, 2), (-51968, 0, 0, 1, 0, 2,
   6), (-38832, 1, 0, 0, 0, 3, 2), (-13696, 0, 0, 1, 0, 1, 6), (-11944, 1, 0, 0, 0, 2, 2), (-10240, 1, 0, 0, 1,
   2, 8), (-8752, 0, 1, 0, 0, 2, 4), (-5888, 1, 0, 0, 1, 1, 8), (-2488, 0, 1, 0, 0, 1, 4), (-2464, 0, 1, 0, 0, 3,
   4), (-1668, 1, 0, 0, 0, 1, 2), (-1344, 0, 0, 1, 0, 0, 6), (-928, 2, 1, 0, 0, 1, 5), (-896, 1, 0, 0, 1, 0, 8),
   (-752, 3, 0, 0, 0, 1, 3), (-640, 1, 2, 0, 0, 1, 7), (-512, 2, 0, 0, 1, 1, 9), (-512, 2, 0, 1, 0, 1, 7), (-296,
   2, 1, 0, 0, 0, 5), (-256, 0, 3, 0, 0, 1, 9), (-192, 2, 0, 0, 1, 0, 9), (-172, 0, 1, 0, 0, 0, 4), (-160, 1, 2,
   0, 0, 0, 7), (-124, 3, 0, 0, 0, 0, 3), (-90, 1, 0, 0, 0, 0, 2), (-64, 0, 3, 0, 0, 0, 9), (-64, 2, 0, 1, 0, 0,
   7), (-48, 4, 1, 0, 0, 1, 9), (-40, 5, 0, 0, 0, 1, 7), (-12, 4, 1, 0, 0, 0, 9), (-10, 5, 0, 0, 0, 0, 7), (1, 6,
   0, 0, 0, 0, 9), (4, 6, 0, 0, 0, 1, 9), (21, 0, 0, 0, 0, 0, 0), (48, 2, 2, 0, 0, 0, 9), (51, 4, 0, 0, 0, 0, 5),
   (80, 3, 1, 0, 0, 0, 7), (151, 2, 0, 0, 0, 0, 2), (192, 2, 2, 0, 0, 1, 9), (204, 4, 0, 0, 0, 1, 5), (256, 0, 1,
   1, 0, 0, 7), (320, 3, 1, 0, 0, 1, 7), (368, 0, 2, 0, 0, 0, 5), (384, 1, 0, 1, 0, 0, 6), (400, 1, 1, 0, 0, 0,
   4), (448, 0, 2, 0, 0, 1, 5), (466, 0, 0, 0, 0, 1, 0), (768, 0, 1, 0, 1, 0, 9), (1674, 2, 0, 0, 0, 1, 2),
   (2048, 0, 1, 0, 1, 1, 9), (2048, 0, 1, 1, 0, 1, 7), (2112, 0, 0, 0, 1, 0, 8), (2176, 1, 1, 0, 0, 2, 4), (2816,
   1, 0, 1, 0, 1, 6), (2912, 1, 1, 0, 0, 1, 4), (4340, 0, 0, 0, 0, 2, 0), (4792, 2, 0, 0, 0, 2, 2), (6144, 1, 0,
   1, 0, 2, 6), (20632, 0, 0, 0, 0, 3, 0), (21376, 0, 0, 0, 1, 1, 8), (29312, 0, 1, 0, 0, 4, 4), (43680, 0, 0, 0,
   0, 4, 0), (79616, 0, 0, 0, 1, 2, 8), (110592, 0, 0, 0, 1, 4, 8), (137728, 0, 0, 0, 1, 3, 8)]

/-- one monomial `c E1^a1 E2^a2 E3^a3 E4^a4 n^d / (2n+1)^j` of `PC` -/
def pcTerm (n E1 E2 E3 E4 : ℂ) (t : ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℂ :=
  (t.1 : ℂ) * (E1 ^ t.2.1 * E2 ^ t.2.2.1 * E3 ^ t.2.2.2.1 * E4 ^ t.2.2.2.2.1) * n ^ t.2.2.2.2.2.1
    / (2 * n + 1) ^ t.2.2.2.2.2.2

theorem PC_list (n E1 E2 E3 E4 : ℂ) : PC n E1 E2 E3 E4 = (pcL.map (pcTerm n E1 E2 E3 E4)).sum := by
  simp only [pcL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pcTerm, PC]
  push_cast; ring

theorem list_norm_le {α : Type*} (f : α → ℂ) (g : α → ℝ) :
    ∀ l : List α, (∀ x ∈ l, ‖f x‖ ≤ g x) → ‖(l.map f).sum‖ ≤ (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (h a (by simp)) (list_norm_le f g l fun x hx => h x (by simp [hx])))

theorem PC_bound (n E1 E2 E3 E4 : ℂ) (K : ℝ) (hK : 1 ≤ K) (hn : ‖n‖ ≤ K) (hm : 1 ≤ ‖2 * n + 1‖)
    (h1 : ‖E1‖ ≤ 1) (h2 : ‖E2‖ ≤ 1) (h3 : ‖E3‖ ≤ 1) (h4 : ‖E4‖ ≤ 1) :
    ‖PC n E1 E2 E3 E4‖ ≤ 10 ^ 6 * K ^ 4 := by
  have hd : ∀ t ∈ pcL, t.2.2.2.2.2.1 ≤ 4 := by decide
  have leaf : ∀ t ∈ pcL, ‖pcTerm n E1 E2 E3 E4 t‖ ≤ |(t.1 : ℝ)| * K ^ 4 := by
    intro t ht
    have hX : ‖E1 ^ t.2.1 * E2 ^ t.2.2.1 * E3 ^ t.2.2.2.1 * E4 ^ t.2.2.2.2.1‖ ≤ 1 := by
      simp only [norm_mul, norm_pow]
      exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h1) (by positivity)
        (pow_le_one₀ (norm_nonneg _) h2)) (by positivity) (pow_le_one₀ (norm_nonneg _) h3)) (by positivity)
        (pow_le_one₀ (norm_nonneg _) h4)
    have hN : ‖n ^ t.2.2.2.2.2.1‖ ≤ K ^ 4 := by
      rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hn _).trans (pow_le_pow_right₀ hK (hd t ht))
    have hM : 1 ≤ ‖(2 * n + 1) ^ t.2.2.2.2.2.2‖ := by rw [norm_pow]; exact one_le_pow₀ hm
    unfold pcTerm
    rw [norm_div, norm_mul, norm_mul, Complex.norm_intCast]
    calc |(t.1 : ℝ)| * ‖E1 ^ t.2.1 * E2 ^ t.2.2.1 * E3 ^ t.2.2.2.1 * E4 ^ t.2.2.2.2.1‖ * ‖n ^ t.2.2.2.2.2.1‖
          / ‖(2 * n + 1) ^ t.2.2.2.2.2.2‖
        ≤ |(t.1 : ℝ)| * ‖E1 ^ t.2.1 * E2 ^ t.2.2.1 * E3 ^ t.2.2.2.1 * E4 ^ t.2.2.2.2.1‖ * ‖n ^ t.2.2.2.2.2.1‖ :=
          div_le_self (by positivity) hM
      _ ≤ |(t.1 : ℝ)| * 1 * K ^ 4 := by gcongr
      _ = |(t.1 : ℝ)| * K ^ 4 := by ring
  have hs : (pcL.map fun t => |(t.1 : ℝ)|).sum ≤ 10 ^ 6 := by norm_num [pcL]
  rw [PC_list]
  calc _ ≤ (pcL.map fun t => |(t.1 : ℝ)| * K ^ 4).sum := list_norm_le _ _ pcL leaf
    _ = (pcL.map fun t => |(t.1 : ℝ)|).sum * K ^ 4 := List.sum_map_mul_right _ _ _
    _ ≤ 10 ^ 6 * K ^ 4 := by gcongr

theorem PU_bound (k : ℕ) (hk : 1 ≤ k) (b t2 t3 t4 u : ℂ) (h1 : ‖ee1 b t2 t3 t4 * u‖ ≤ 1)
    (h2 : ‖ee2 b t2 t3 t4 * u ^ 2‖ ≤ 1) (h3 : ‖ee3 b t2 t3 t4 * u ^ 3‖ ≤ 1)
    (h4 : ‖ee4 b t2 t3 t4 * u ^ 4‖ ≤ 1) : ‖PU k b t2 t3 t4 u‖ ≤ 10 ^ 6 * (k:ℝ) ^ 4 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hn : ‖(k:ℂ) - 1/2‖ ≤ k := by
    have : (k:ℂ) - 1/2 = ((k - 1/2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hm : 1 ≤ ‖2 * ((k:ℂ) - 1/2) + 1‖ := by
    have : 2 * ((k:ℂ) - 1/2) + 1 = ((2 * k : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have h := PC_bound _ _ _ _ _ k hk' hn hm h1 h2 h3 h4
  unfold PU
  rw [norm_div]
  calc _ ≤ 10 ^ 6 * (k:ℝ) ^ 4 / ‖(8:ℂ)‖ := by gcongr
    _ ≤ 10 ^ 6 * (k:ℝ) ^ 4 := div_le_self (by positivity) (by norm_num)

theorem hs2_le (m : ℕ) : ∑ i ∈ range m, 1 / ((i:ℝ) + 1) ^ 2 ≤ 2 - 2 / ((m:ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]; push_cast
    have h0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have : 1 / ((m:ℝ) + 1) ^ 2 ≤ 2 / ((m:ℝ) + 1) - 2 / ((m:ℝ) + 1 + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem hs2_le2 (m : ℕ) : ∑ i ∈ range m, 1 / ((i:ℝ) + 1) ^ 2 ≤ 2 := by
  have : (0:ℝ) ≤ 2 / ((m:ℝ) + 1) := by positivity
  linarith [hs2_le m]

theorem norm_cast1 (i : ℕ) : ‖(i:ℂ) + 1‖ = (i:ℝ) + 1 := by
  have := Complex.norm_natCast (i + 1); push_cast at this; exact this

theorem norm_G_le (m n : ℕ) (a : Fin n → ℂ) (u : ℂ) : ‖G m a u‖ ≤ Real.exp (2 * ∑ j, ‖a j‖ * ‖u‖) := by
  set S := ∑ j, ‖a j‖ * ‖u‖ with hS
  have hS0 : 0 ≤ S := by positivity
  unfold G; rw [norm_prod]
  calc ∏ i ∈ range m, ‖∏ j, (1 - a j * u / ((i:ℂ) + 1) ^ 2)‖
      ≤ ∏ i ∈ range m, Real.exp (S * (1 / ((i:ℝ) + 1) ^ 2)) := by
        apply prod_le_prod (fun i _ => norm_nonneg _)
        intro i _
        rw [norm_prod, hS, sum_mul, Real.exp_sum]
        apply prod_le_prod (fun j _ => norm_nonneg _)
        intro j _
        calc ‖1 - a j * u / ((i:ℂ) + 1) ^ 2‖ ≤ 1 + ‖a j * u / ((i:ℂ) + 1) ^ 2‖ := by
              have := norm_sub_le (1:ℂ) (a j * u / ((i:ℂ) + 1) ^ 2); rwa [norm_one] at this
          _ ≤ Real.exp ‖a j * u / ((i:ℂ) + 1) ^ 2‖ := by
              linarith [Real.add_one_le_exp ‖a j * u / ((i:ℂ) + 1) ^ 2‖]
          _ = Real.exp (‖a j‖ * ‖u‖ * (1 / ((i:ℝ) + 1) ^ 2)) := by
              rw [norm_div, norm_mul, norm_pow, norm_cast1]; ring_nf
    _ = Real.exp (S * ∑ i ∈ range m, 1 / ((i:ℝ) + 1) ^ 2) := by rw [← Real.exp_sum, mul_sum]
    _ ≤ Real.exp (2 * S) := Real.exp_le_exp.2 (by nlinarith [hs2_le2 m, hS0])

theorem exp_le_norm_one_sub (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) : Real.exp (-(2 * ‖z‖)) ≤ ‖1 - z‖ := by
  have h1 : 1 - ‖z‖ ≤ ‖1 - z‖ := by simpa using norm_sub_norm_le (1:ℂ) z
  have hx0 := norm_nonneg z
  calc Real.exp (-(2 * ‖z‖)) = (Real.exp (2 * ‖z‖))⁻¹ := Real.exp_neg _
    _ ≤ (1 + 2 * ‖z‖)⁻¹ := by gcongr; linarith [Real.add_one_le_exp (2 * ‖z‖)]
    _ ≤ 1 - ‖z‖ := by rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; nlinarith
    _ ≤ ‖1 - z‖ := h1

theorem norm_G_ge (m n : ℕ) (a : Fin n → ℂ) (u : ℂ) (h : ∀ j, ‖a j‖ * ‖u‖ ≤ 1 / 2) :
    Real.exp (-(4 * ∑ j, ‖a j‖ * ‖u‖)) ≤ ‖G m a u‖ := by
  set S := ∑ j, ‖a j‖ * ‖u‖ with hS
  have hS0 : 0 ≤ S := by positivity
  unfold G; rw [norm_prod]
  calc Real.exp (-(4 * S)) ≤ Real.exp (-(2 * (S * ∑ i ∈ range m, 1 / ((i:ℝ) + 1) ^ 2))) :=
        Real.exp_le_exp.2 (by nlinarith [hs2_le2 m, hS0])
    _ = ∏ i ∈ range m, Real.exp (-(2 * (S * (1 / ((i:ℝ) + 1) ^ 2)))) := by
        rw [← Real.exp_sum]; congr 1; rw [mul_sum, mul_sum, ← sum_neg_distrib]
    _ ≤ ∏ i ∈ range m, ‖∏ j, (1 - a j * u / ((i:ℂ) + 1) ^ 2)‖ := by
        apply prod_le_prod (fun i _ => by positivity)
        intro i _
        rw [norm_prod, hS, sum_mul, mul_sum, ← sum_neg_distrib, Real.exp_sum]
        apply prod_le_prod (fun j _ => by positivity)
        intro j _
        have hi : (1:ℝ) ≤ ((i:ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
        have hz : ‖a j * u / ((i:ℂ) + 1) ^ 2‖ = ‖a j‖ * ‖u‖ * (1 / ((i:ℝ) + 1) ^ 2) := by
          rw [norm_div, norm_mul, norm_pow, norm_cast1]; ring
        have hz2 : ‖a j * u / ((i:ℂ) + 1) ^ 2‖ ≤ 1 / 2 := by
          rw [hz]
          calc ‖a j‖ * ‖u‖ * (1 / ((i:ℝ) + 1) ^ 2) ≤ ‖a j‖ * ‖u‖ * 1 := by
                gcongr; rw [div_le_one (by positivity)]; exact hi
            _ ≤ 1 / 2 := by linarith [h j]
        have := exp_le_norm_one_sub _ hz2
        rw [hz] at this; exact this

theorem G_diff (m n : ℕ) (a : Fin n → ℂ) : Differentiable ℂ (G m a) := by
  unfold G; fun_prop

theorem PU_diff (k : ℕ) (b t2 t3 t4 : ℂ) : Differentiable ℂ (PU k b t2 t3 t4) := by
  unfold PU; simp only [PC]; fun_prop

/-- uniform bound of the terms on the disc `‖u‖ < 1/100` -/
theorem Fk_bound (k : ℕ) (hk : 1 ≤ k) (b t2 t3 t4 : ℂ)
    (hx : ∀ j, ‖xs b t2 t3 t4 j‖ ≤ 50) (hy : ∀ j, ‖ys b t2 t3 t4 j‖ ≤ 50)
    (hE1 : ‖ee1 b t2 t3 t4‖ ≤ 100) (hE2 : ‖ee2 b t2 t3 t4‖ ≤ 100 ^ 2)
    (hE3 : ‖ee3 b t2 t3 t4‖ ≤ 100 ^ 3) (hE4 : ‖ee4 b t2 t3 t4‖ ≤ 100 ^ 4)
    (u : ℂ) (hu : u ∈ ball (0:ℂ) (1 / 100)) :
    0 < ‖G (2 * k) (ys b t2 t3 t4) u‖ ∧
      ‖Fk k b t2 t3 t4 u‖ ≤ 6561 * 10 ^ 6 * Real.exp 16 * ((k:ℝ) ^ 12 * (1 / 4096) ^ k) := by
  rw [mem_ball, dist_zero_right] at hu
  have hu0 := norm_nonneg u
  have hyj : ∀ j, ‖ys b t2 t3 t4 j‖ * ‖u‖ ≤ 1 / 2 := fun j => by
    nlinarith [hy j, norm_nonneg (ys b t2 t3 t4 j)]
  have hxj : ∀ j, ‖xs b t2 t3 t4 j‖ * ‖u‖ ≤ 1 / 2 := fun j => by
    nlinarith [hx j, norm_nonneg (xs b t2 t3 t4 j)]
  have hSy : ∑ j, ‖ys b t2 t3 t4 j‖ * ‖u‖ ≤ 2 := by
    calc _ ≤ ∑ _j : Fin 4, (1 / 2 : ℝ) := sum_le_sum fun j _ => hyj j
      _ = 2 := by simp; norm_num
  have hSx : ∑ j, ‖xs b t2 t3 t4 j‖ * ‖u‖ ≤ 4 := by
    calc _ ≤ ∑ _j : Fin 8, (1 / 2 : ℝ) := sum_le_sum fun j _ => hxj j
      _ = 4 := by simp; norm_num
  have hGD := norm_G_ge (2 * k) 4 (ys b t2 t3 t4) u hyj
  have hGD' : Real.exp (-8) ≤ ‖G (2 * k) (ys b t2 t3 t4) u‖ :=
    le_trans (Real.exp_le_exp.2 (by linarith)) hGD
  have hGN : ‖G (k - 1) (xs b t2 t3 t4) u‖ ≤ Real.exp 8 :=
    (norm_G_le _ _ _ _).trans (Real.exp_le_exp.2 (by linarith))
  have hpos : 0 < ‖G (2 * k) (ys b t2 t3 t4) u‖ := lt_of_lt_of_le (Real.exp_pos _) hGD'
  refine ⟨hpos, ?_⟩
  have hu1 : ‖u‖ ≤ 1 / 100 := hu.le
  have hP := PU_bound k hk b t2 t3 t4 u
    (by rw [norm_mul]; exact (mul_le_mul hE1 hu1 (by positivity) (by positivity)).trans (by norm_num))
    (by rw [norm_mul, norm_pow]
        exact (mul_le_mul hE2 (pow_le_pow_left₀ hu0 hu1 2) (by positivity) (by positivity)).trans (by norm_num))
    (by rw [norm_mul, norm_pow]
        exact (mul_le_mul hE3 (pow_le_pow_left₀ hu0 hu1 3) (by positivity) (by positivity)).trans (by norm_num))
    (by rw [norm_mul, norm_pow]
        exact (mul_le_mul hE4 (pow_le_pow_left₀ hu0 hu1 4) (by positivity) (by positivity)).trans (by norm_num))
  have hW := wC_bound k hk
  unfold Fk
  rw [norm_div, norm_mul, norm_mul, div_le_iff₀ hpos]
  have e8 : Real.exp 16 * Real.exp (-8) = Real.exp 8 := by rw [← Real.exp_add]; norm_num
  have hk0 : (0:ℝ) ≤ 6561 * 10 ^ 6 * Real.exp 16 * ((k:ℝ) ^ 12 * (1 / 4096) ^ k) := by positivity
  calc ‖wC k‖ * ‖PU k b t2 t3 t4 u‖ * ‖G (k - 1) (xs b t2 t3 t4) u‖
      ≤ (6561 * (k:ℝ) ^ 8 / 4096 ^ k) * (10 ^ 6 * (k:ℝ) ^ 4) * Real.exp 8 := by gcongr
    _ = 6561 * 10 ^ 6 * Real.exp 16 * ((k:ℝ) ^ 12 * (1 / 4096) ^ k) * Real.exp (-8) := by
        rw [← e8, one_div_pow, div_eq_mul_inv]; ring
    _ ≤ 6561 * 10 ^ 6 * Real.exp 16 * ((k:ℝ) ^ 12 * (1 / 4096) ^ k) * ‖G (2 * k) (ys b t2 t3 t4) u‖ :=
        mul_le_mul_of_nonneg_left hGD' hk0

theorem Fk_diff (k : ℕ) (b t2 t3 t4 : ℂ)
    (hD : ∀ u ∈ ball (0:ℂ) (1 / 100), G (2 * k) (ys b t2 t3 t4) u ≠ 0) :
    DifferentiableOn ℂ (Fk k b t2 t3 t4) (ball 0 (1 / 100)) := by
  have h : Fk k b t2 t3 t4 = fun u => wC k * PU k b t2 t3 t4 u * G (k - 1) (xs b t2 t3 t4) u
      / G (2 * k) (ys b t2 t3 t4) u := rfl
  rw [h]
  exact ((((differentiable_const _).mul (PU_diff k b t2 t3 t4)).mul (G_diff _ _ _)).differentiableOn).div
    (G_diff _ _ _).differentiableOn hD


/-! ### E5. Taylor coefficients of one term, and of the series -/

/-- Taylor coefficients (`u^0..u^3`) of `PC(n, E1 u, E2 u², E3 u³, E4 u⁴)/8` -/
def pco (n E1 E2 E3 : ℂ) : ℕ → ℂ
  | 0 => PC n 0 0 0 0 / 8
  | 1 => -(2 * E1 * (29088*n^4+19416*n^3+5972*n^2+834*n+45) / (2*n+1)^2) / 8
  | 2 => (4 * E2 * (7328*n^4-616*n^3-2188*n^2-622*n-43) / (2*n+1)^4
      + E1 ^ 2 * (4792*n^2+1674*n+151) / (2*n+1)^2) / 8
  | 3 => (-(64 * E3 * (1344*n^4+1480*n^3+812*n^2+214*n+21) / (2*n+1)^6)
      - E1 ^ 3 * 4 * (188*n+31) / (2*n+1)^3 + E1 * E2 * 16 * (136*n^2+182*n+25) / (2*n+1)^4) / 8
  | _ => 0

/-- `(PU - ∑_{n<4} pco u^n)/u^4` -/
def prem (n E1 E2 E3 E4 u : ℂ) : ℂ :=
  (64*E4*(1728*n^4+2152*n^3+1244*n^2+334*n+33)/(2*n+1)^8 + E1^4*51*(4*n+1)/(2*n+1)^5
   - E1^2*E2*8*(116*n+37)/(2*n+1)^5 + E1*E3*128*(48*n^2+22*n+3)/(2*n+1)^6 + E2^2*16*(28*n+23)/(2*n+1)^5
   + u * (-E1^5*10*(4*n+1)/(2*n+1)^7 + E1^3*E2*80*(4*n+1)/(2*n+1)^7 - E1^2*E3*64*(8*n+1)/(2*n+1)^7
     - E1*E2^2*160*(4*n+1)/(2*n+1)^7 - E1*E4*128*(80*n^2+46*n+7)/(2*n+1)^8 + E2*E3*256*(8*n+1)/(2*n+1)^7)
   + u^2 * (E1^6*(4*n+1)/(2*n+1)^9 - E1^4*E2*12*(4*n+1)/(2*n+1)^9 + E1^2*E2^2*48*(4*n+1)/(2*n+1)^9
     - E1^2*E4*64*(8*n+3)/(2*n+1)^9 - E2^3*64*(4*n+1)/(2*n+1)^9 + E2*E4*256*(8*n+3)/(2*n+1)^9)) / 8

theorem ts_PU (k : ℕ) (b t2 t3 t4 : ℂ) :
    TS 4 (PU k b t2 t3 t4) (pco ((k:ℂ) - 1/2) (ee1 b t2 t3 t4) (ee2 b t2 t3 t4) (ee3 b t2 t3 t4)) :=
  ts_of_rem (prem ((k:ℂ) - 1/2) (ee1 b t2 t3 t4) (ee2 b t2 t3 t4) (ee3 b t2 t3 t4) (ee4 b t2 t3 t4))
    (by unfold prem; fun_prop)
    (fun u => by simp only [PU, PC, ps, sum_range_succ, sum_range_zero, pco, prem]; ring)

theorem cv_div_aux (w : ℂ) (c : ℕ → ℂ) (a1 a2 a3 d1 d2 d3 : ℂ) :
    ∀ n < 4, cv (pat d1 d2 d3) (fun n => w * cv c (pat (a1 - d1) (a2 - d2) (a3 - d3)) n) n
      = w * cv c (pat a1 a2 a3) n := by
  intro n hn; interval_cases n <;> simp [cv_eq, sum_range_succ, pat] <;> ring

/-- the explicit Taylor coefficients of the `k`-th term -/
def coefF (k : ℕ) (b t2 t3 t4 : ℂ) (n : ℕ) : ℂ :=
  wC k * cv (pco ((k:ℂ) - 1/2) (ee1 b t2 t3 t4) (ee2 b t2 t3 t4) (ee3 b t2 t3 t4))
    (pat ((∑ j, xs b t2 t3 t4 j) * hs 2 (k - 1) - (∑ j, ys b t2 t3 t4 j) * hs 2 (2 * k))
      ((∑ j, xs b t2 t3 t4 j ^ 2) * hs 4 (k - 1) - (∑ j, ys b t2 t3 t4 j ^ 2) * hs 4 (2 * k))
      ((∑ j, xs b t2 t3 t4 j ^ 3) * hs 6 (k - 1) - (∑ j, ys b t2 t3 t4 j ^ 3) * hs 6 (2 * k))) n

theorem ts_Fk (k : ℕ) (b t2 t3 t4 : ℂ) : TS 4 (Fk k b t2 t3 t4) (coefF k b t2 t3 t4) := by
  have hnum := ts_cmul (wC k) (ts_mul (ts_PU k b t2 t3 t4) (ts_G (k - 1) 8 (xs b t2 t3 t4)))
  have h := ts_div hnum (ts_G (2 * k) 4 (ys b t2 t3 t4)) (G_diff _ _ _).continuous.continuousAt
    (by simp [G]) (cv_div_aux _ _ _ _ _ _ _ _)
  refine ts_congr h (Eventually.of_forall fun u => ?_)
  simp only [Fk]; ring

theorem ts_taylor (f : ℂ → ℂ) (R B : ℝ) (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hB : ∀ z ∈ ball (0:ℂ) R, ‖f z‖ ≤ B) (N : ℕ) : TS N f (fun n => iteratedDeriv n f 0 / n.factorial) := by
  apply TS_of_series _ f B (2 / R) (by positivity) (taylor_coef f R B hR hf hB)
  intro w hw
  apply taylor_hasSum f R hf
  rw [mem_ball, dist_zero_right]
  rw [inv_div] at hw; linarith

/-- the series along a line: termwise Taylor coefficients up to `u^3` -/
def Cs (b t2 t3 t4 : ℂ) (n : ℕ) : ℂ := ∑' j, iteratedDeriv n (Fk (j + 1) b t2 t3 t4) 0 / n.factorial

theorem dir_main (b t2 t3 t4 : ℂ)
    (hx : ∀ j, ‖xs b t2 t3 t4 j‖ ≤ 50) (hy : ∀ j, ‖ys b t2 t3 t4 j‖ ≤ 50)
    (hE1 : ‖ee1 b t2 t3 t4‖ ≤ 100) (hE2 : ‖ee2 b t2 t3 t4‖ ≤ 100 ^ 2)
    (hE3 : ‖ee3 b t2 t3 t4‖ ≤ 100 ^ 3) (hE4 : ‖ee4 b t2 t3 t4‖ ≤ 100 ^ 4) :
    (∀ u ∈ ball (0:ℂ) (1 / 100), Summable fun j => Fk (j + 1) b t2 t3 t4 u) ∧
    (∀ n < 4, HasSum (fun j => coefF (j + 1) b t2 t3 t4 n) (Cs b t2 t3 t4 n)) ∧
    TS 4 (fun u => ∑' j, Fk (j + 1) b t2 t3 t4 u) (Cs b t2 t3 t4) := by
  set Bk : ℕ → ℝ := fun j => 6561 * 10 ^ 6 * Real.exp 16 * (((j + 1 : ℕ) : ℝ) ^ 12 * (1 / 4096) ^ (j + 1))
  have hBk : Summable Bk := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 12 * (1 / 4096 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 12 (by norm_num)
    exact ((summable_nat_add_iff 1).2 h1).mul_left _
  have hb : ∀ j, ∀ z ∈ ball (0:ℂ) (1 / 100), ‖Fk (j + 1) b t2 t3 t4 z‖ ≤ Bk j := fun j z hz =>
    (Fk_bound (j + 1) (by omega) b t2 t3 t4 hx hy hE1 hE2 hE3 hE4 z hz).2
  have hF : ∀ j, DifferentiableOn ℂ (Fk (j + 1) b t2 t3 t4) (ball 0 (1 / 100)) := fun j =>
    Fk_diff _ _ _ _ _ fun u hu =>
      norm_pos_iff.1 (Fk_bound (j + 1) (by omega) b t2 t3 t4 hx hy hE1 hE2 hE3 hE4 u hu).1
  have hsm : ∀ u ∈ ball (0:ℂ) (1 / 100), Summable fun j => Fk (j + 1) b t2 t3 t4 u := fun u hu =>
    Summable.of_norm_bounded hBk fun j => hb j u hu
  obtain ⟨hs1, hs2⟩ := sum_TS (fun j => Fk (j + 1) b t2 t3 t4) (1 / 100) (by norm_num) Bk hBk hF hb
    (fun u => ∑' j, Fk (j + 1) b t2 t3 t4 u) (fun u hu => (hsm u hu).hasSum) 4
  refine ⟨hsm, fun n hn => ?_, hs2⟩
  have e : (fun j => coefF (j + 1) b t2 t3 t4 n) = fun j => iteratedDeriv n (Fk (j + 1) b t2 t3 t4) 0 / n.factorial := by
    funext j
    exact (ts_unique (ts_Fk (j + 1) b t2 t3 t4)
      (ts_taylor _ (1 / 100) (Bk j) (by norm_num) (hF j) (hb j) 4) n hn)
  rw [e]; exact (hs1 n).hasSum

/-! ### E6. sinc factors and the identity along a line -/

/-- coefficients of `sin(πz)/(πz) = ∑ sc n (z²)^n` -/
def sc (n : ℕ) : ℂ := (-(Real.pi : ℂ) ^ 2) ^ n / (2 * n + 1).factorial

/-- `snc (z²) = sin(πz)/(πz)` -/
def snc (w : ℂ) : ℂ := ∑' n, sc n * w ^ n

theorem sc_norm (n : ℕ) : ‖sc n‖ ≤ 10 ^ n := by
  unfold sc
  simp only [norm_div, norm_pow, norm_neg, Complex.norm_real, Complex.norm_natCast]
  rw [Real.norm_of_nonneg Real.pi_pos.le]
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hf : (1:ℝ) ≤ (2 * n + 1).factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  calc (Real.pi ^ 2) ^ n / ((2 * n + 1).factorial : ℝ) ≤ (Real.pi ^ 2) ^ n := div_le_self (by positivity) hf
    _ ≤ 10 ^ n := by gcongr

theorem snc_hasSum (w : ℂ) : HasSum (fun n => sc n * w ^ n) (snc w) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (Real.pi ^ 2 * ‖w‖)) fun n => ?_
  unfold sc
  simp only [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_real, Complex.norm_natCast]
  rw [Real.norm_of_nonneg Real.pi_pos.le, mul_pow, div_mul_eq_mul_div]
  have h1 : (n.factorial : ℝ) ≤ (2 * n + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
  have h2 : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  exact div_le_div_of_nonneg_left (by positivity) h2 h1

theorem sin_snc (s z : ℂ) : Complex.sin (Real.pi * (s * z)) = Real.pi * (s * z) * snc (z ^ 2 * s ^ 2) := by
  have h1 := Complex.hasSum_sin (Real.pi * (s * z))
  have h2 := (snc_hasSum (z ^ 2 * s ^ 2)).mul_left (Real.pi * (s * z))
  have e : (fun n => (Real.pi : ℂ) * (s * z) * (sc n * (z ^ 2 * s ^ 2) ^ n)) =
      fun n => (-1) ^ n * ((Real.pi : ℂ) * (s * z)) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ) := by
    funext n; unfold sc; rw [neg_pow]; ring
  rw [e] at h2; exact h1.unique h2

theorem ts_snc (a : ℂ) (N : ℕ) : TS N (fun u => snc (a * u)) (fun n => sc n * a ^ n) := by
  apply TS_of_series _ _ 1 (10 * (‖a‖ + 1)) (by positivity)
  · intro n
    rw [norm_mul, norm_pow, one_mul, mul_pow]
    exact mul_le_mul (sc_norm n) (pow_le_pow_left₀ (norm_nonneg _) (by linarith) n) (by positivity) (by positivity)
  · intro z _
    have := snc_hasSum (a * z)
    convert this using 1; funext n; ring

/-- `∏ sinc(φ_i)` and `∏ sinc(τ_i)` along the line, in `u = s^2` -/
def Aprod (b t2 t3 t4 u : ℂ) : ℂ :=
  snc ((ph1 b t2 t3 t4) ^ 2 * u) * snc ((ph2 b t2 t3 t4) ^ 2 * u) * snc ((ph3 b t2 t3 t4) ^ 2 * u)
    * snc ((ph4 b t2 t3 t4) ^ 2 * u)
def Bprod (b t2 t3 t4 u : ℂ) : ℂ :=
  snc ((ta1 b t2 t3 t4) ^ 2 * u) * snc ((ta2 b t2 t3 t4) ^ 2 * u) * snc ((ta3 b t2 t3 t4) ^ 2 * u)
    * snc ((ta4 b t2 t3 t4) ^ 2 * u)

/-- the hypothesis `HM` of `extract` -/
def HMp (δ : ℝ) : Prop := ∀ b t2 t3 t4 : ℂ, ‖b‖ < δ → ‖t2‖ < δ → ‖t3‖ < δ → ‖t4‖ < δ →
  Summable (fun j : ℕ => Tk (j + 1) b t2 t3 t4) ∧
  Complex.sin ((Real.pi : ℂ) * ph1 b t2 t3 t4) * Complex.sin ((Real.pi : ℂ) * ph2 b t2 t3 t4)
    * Complex.sin ((Real.pi : ℂ) * ph3 b t2 t3 t4) * Complex.sin ((Real.pi : ℂ) * ph4 b t2 t3 t4)
    * (ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4)
    * (1 - b * t2 * t3 * t4 * ∑' j, Tk (j + 1) b t2 t3 t4)
  = ph1 b t2 t3 t4 * ph2 b t2 t3 t4 * ph3 b t2 t3 t4 * ph4 b t2 t3 t4
    * (Complex.sin ((Real.pi : ℂ) * ta1 b t2 t3 t4) * Complex.sin ((Real.pi : ℂ) * ta2 b t2 t3 t4)
      * Complex.sin ((Real.pi : ℂ) * ta3 b t2 t3 t4) * Complex.sin ((Real.pi : ℂ) * ta4 b t2 t3 t4))

theorem line_identity (δ : ℝ) (hδ : 0 < δ) (HM : HMp δ) (b t2 t3 t4 : ℂ)
    (hnz : ph1 b t2 t3 t4 * ph2 b t2 t3 t4 * ph3 b t2 t3 t4 * ph4 b t2 t3 t4
      * (ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4) ≠ 0) :
    ∀ᶠ u in 𝓝 (0:ℂ), Aprod b t2 t3 t4 u * (1 - u ^ 2 * (b * t2 * t3 * t4) * ∑' j, Fk (j + 1) b t2 t3 t4 u)
      = Bprod b t2 t3 t4 u := by
  set M := ‖b‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  filter_upwards [ball_mem_nhds (0:ℂ) (by positivity : (0:ℝ) < (δ / M) ^ 2)] with u hu
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
  rw [mem_ball, dist_zero_right, norm_pow] at hu
  have hs : ‖s‖ < δ / M := lt_of_pow_lt_pow_left₀ 2 (by positivity) hu
  have hsm : ∀ x : ℂ, ‖x‖ ≤ M → ‖s * x‖ < δ := fun x hx => by
    rw [norm_mul]
    calc ‖s‖ * ‖x‖ ≤ ‖s‖ * M := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ < δ / M * M := mul_lt_mul_of_pos_right hs hM0
      _ = δ := by field_simp
  have n1 := norm_nonneg b
  have n2 := norm_nonneg t2
  have n3 := norm_nonneg t3
  have n4 := norm_nonneg t4
  have m1 : ‖b‖ ≤ M := by linarith
  have m2 : ‖t2‖ ≤ M := by linarith
  have m3 : ‖t3‖ ≤ M := by linarith
  have m4 : ‖t4‖ ≤ M := by linarith
  obtain ⟨_, H⟩ := HM (s * b) (s * t2) (s * t3) (s * t4) (hsm b m1) (hsm t2 m2) (hsm t3 m3) (hsm t4 m4)
  have p1 : ph1 (s * b) (s * t2) (s * t3) (s * t4) = s * ph1 b t2 t3 t4 := by unfold ph1; ring
  have p2 : ph2 (s * b) (s * t2) (s * t3) (s * t4) = s * ph2 b t2 t3 t4 := by unfold ph2; ring
  have p3 : ph3 (s * b) (s * t2) (s * t3) (s * t4) = s * ph3 b t2 t3 t4 := by unfold ph3; ring
  have p4 : ph4 (s * b) (s * t2) (s * t3) (s * t4) = s * ph4 b t2 t3 t4 := by unfold ph4; ring
  have q1 : ta1 (s * b) (s * t2) (s * t3) (s * t4) = s * ta1 b t2 t3 t4 := by unfold ta1; ring
  have q2 : ta2 (s * b) (s * t2) (s * t3) (s * t4) = s * ta2 b t2 t3 t4 := by unfold ta2; ring
  have q3 : ta3 (s * b) (s * t2) (s * t3) (s * t4) = s * ta3 b t2 t3 t4 := by unfold ta3; ring
  have q4 : ta4 (s * b) (s * t2) (s * t3) (s * t4) = s * ta4 b t2 t3 t4 := by unfold ta4; ring
  have ht : ∑' j, Tk (j + 1) (s * b) (s * t2) (s * t3) (s * t4) = ∑' j, Fk (j + 1) b t2 t3 t4 (s ^ 2) :=
    tsum_congr fun j => Tk_line _ _ _ _ _ _
  rw [p1, p2, p3, p4, q1, q2, q3, q4, ht, sin_snc, sin_snc, sin_snc, sin_snc, sin_snc, sin_snc, sin_snc,
    sin_snc] at H
  rcases eq_or_ne s 0 with h0 | h0
  · subst h0; simp [Aprod, Bprod]
  have key : ((Real.pi : ℂ) ^ 4 * s ^ 8 * (ph1 b t2 t3 t4 * ph2 b t2 t3 t4 * ph3 b t2 t3 t4 * ph4 b t2 t3 t4
      * (ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4)))
      * (Aprod b t2 t3 t4 (s ^ 2) * (1 - (s ^ 2) ^ 2 * (b * t2 * t3 * t4) * ∑' j, Fk (j + 1) b t2 t3 t4 (s ^ 2)))
      = ((Real.pi : ℂ) ^ 4 * s ^ 8 * (ph1 b t2 t3 t4 * ph2 b t2 t3 t4 * ph3 b t2 t3 t4 * ph4 b t2 t3 t4
      * (ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4))) * Bprod b t2 t3 t4 (s ^ 2) := by
    unfold Aprod Bprod; linear_combination H
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hpi) (pow_ne_zero _ h0)) hnz) key

/-- the coefficient identities forced by the identity along a line -/
theorem rhs_TS (y1 y2 y3 y4 z1 z2 z3 z4 Θ : ℂ) (S : ℂ → ℂ) (C : ℕ → ℂ) (N : ℕ) (hS : TS N S C)
    (hE : ∀ᶠ u in 𝓝 (0:ℂ), snc (y1 * u) * snc (y2 * u) * snc (y3 * u) * snc (y4 * u) * (1 - u ^ 2 * Θ * S u)
      = snc (z1 * u) * snc (z2 * u) * snc (z3 * u) * snc (z4 * u)) :
    ∀ n < N + 2, cv (cv (cv (fun m => sc m * y1 ^ m) (fun m => sc m * y2 ^ m)) (fun m => sc m * y3 ^ m))
        (fun m => sc m * y4 ^ m) n
      - cv (cv (cv (cv (fun m => sc m * y1 ^ m) (fun m => sc m * y2 ^ m)) (fun m => sc m * y3 ^ m))
        (fun m => sc m * y4 ^ m)) (fun m => Θ * (if m < 2 then 0 else C (m - 2))) n
      - cv (cv (cv (fun m => sc m * z1 ^ m) (fun m => sc m * z2 ^ m)) (fun m => sc m * z3 ^ m))
        (fun m => sc m * z4 ^ m) n = 0 := by
  have hA := ts_mul (ts_mul (ts_mul (ts_snc y1 (N + 2)) (ts_snc y2 (N + 2))) (ts_snc y3 (N + 2))) (ts_snc y4 (N + 2))
  have hB := ts_mul (ts_mul (ts_mul (ts_snc z1 (N + 2)) (ts_snc z2 (N + 2))) (ts_snc z3 (N + 2))) (ts_snc z4 (N + 2))
  have h := ts_sub (ts_sub hA (ts_mul hA (ts_cmul Θ (ts_mul_sq hS)))) hB
  have h0 : TS (N + 2) (fun _ => (0:ℂ)) (fun _ => 0) := ts_exact fun z => by simp [ps]
  have h' := ts_congr (g := fun _ => (0:ℂ)) h (hE.mono fun u hu => by (try simp only); linear_combination hu)
  intro n hn
  exact ts_unique h' h0 n hn


/-! ### E7. Sun's identities (2)-(4) -/

/-- copy of `OMA.S_mo_487033.harm` -/
def harmX (m n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, 1 / (k : ℝ) ^ m

/-- copy of `OMA.S_mo_487033.P` -/
def Pst (k : ℝ) : ℝ := 5460 * k ^ 4 - 8341 * k ^ 3 + 4864 * k ^ 2 - 1280 * k + 128

/-- copy of `OMA.S_mo_487033.w` -/
def wst (k : ℕ) : ℝ :=
  ((4 * k).choose (2 * k) : ℝ) / ((4 * k - 1 : ℝ) * (k : ℝ) ^ 7 * ((2 * k).choose k : ℝ) ^ 8)

theorem hs_harm (r m : ℕ) : hs r m = ((harmX r m : ℝ) : ℂ) := by
  induction m with
  | zero => simp [hs, harmX]
  | succ m ih =>
    simp only [hs, harmX] at ih ⊢
    rw [sum_range_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]; push_cast; ring

theorem hs_split (r j : ℕ) : hs r (2 * (j + 1)) = hs r (2 * j + 1) + 1 / (2 * ((j:ℂ) + 1)) ^ r := by
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring]
  simp only [hs, sum_range_succ]; push_cast; ring

theorem wC_wst (k : ℕ) : wC k = ((wst k : ℝ) : ℂ) := by simp only [wC, wst]; push_cast; ring

theorem sc0 : sc 0 = 1 := by simp [sc]
theorem sc1 : sc 1 = -(Real.pi : ℂ) ^ 2 / 6 := by
  simp only [sc, show Nat.factorial 3 = 6 from rfl]
  push_cast; ring
theorem sc2 : sc 2 = (Real.pi : ℂ) ^ 4 / 120 := by
  simp only [sc, show Nat.factorial 5 = 120 from rfl]
  push_cast; ring
theorem sc3 : sc 3 = -(Real.pi : ℂ) ^ 6 / 5040 := by
  simp only [sc, show Nat.factorial 7 = 5040 from rfl]
  push_cast; ring
theorem sc4 : sc 4 = (Real.pi : ℂ) ^ 8 / 362880 := by
  simp only [sc, show Nat.factorial 9 = 362880 from rfl]
  push_cast; ring
theorem sc5 : sc 5 = -(Real.pi : ℂ) ^ 10 / 39916800 := by
  simp only [sc, show Nat.factorial 11 = 39916800 from rfl]
  push_cast; ring

/-- `Pc k = P(k)` and the three polynomial identities behind (2), (3), (4) -/
def Pc (k : ℂ) : ℂ := 5460 * k ^ 4 - 8341 * k ^ 3 + 4864 * k ^ 2 - 1280 * k + 128

theorem PC0 (k : ℂ) : PC (k - 1/2) 0 0 0 0 / 8 = Pc k := by simp only [PC, Pc]; ring

theorem id2 (k : ℂ) (hk : k ≠ 0) :
    Pc k / (2 * k) ^ 2 - (29088*(k-1/2)^4+19416*(k-1/2)^3+5972*(k-1/2)^2+834*(k-1/2)+45) / (2 * k) ^ 2 / 4
      = -(1812 * k ^ 2 - 1349 * k + 256) / 4 := by
  unfold Pc; field_simp; ring

theorem id3 (k : ℂ) (hk : k ≠ 0) :
    Pc k / (2 * k) ^ 4 - (7328*(k-1/2)^4-616*(k-1/2)^3-2188*(k-1/2)^2-622*(k-1/2)-43) / (2 * k) ^ 4 / 2
      = (1796 * k - 705) / (16 * k) := by
  unfold Pc; field_simp; ring

theorem id4 (k : ℂ) (hk : k ≠ 0) :
    Pc k / (2 * k) ^ 6 - 8 * (1344*(k-1/2)^4+1480*(k-1/2)^3+812*(k-1/2)^2+214*(k-1/2)+21) / (2 * k) ^ 6
      = -(1323 * (4 * k - 1)) / (64 * k ^ 3) := by
  unfold Pc; field_simp; ring

/-- `x ↦ HasSum` transfer: complex multiples of a real series -/
theorem hasSum_real (t : ℕ → ℝ) (c : ℂ) (hc : c ≠ 0) (x : ℝ) (h : HasSum (fun j => c * (t j : ℂ)) (c * x)) :
    HasSum t x := by
  rw [hasSum_mul_left_iff hc] at h; exact Complex.hasSum_ofReal.1 h

/-! direction `θ = (2,2,2,4)`: `φ = (1,3,3,3)`, `τ = (5,-1,-1,1)`, `e1 = 28` -/

theorem v1_vals : ph1 2 2 2 4 = 1 ∧ ph2 2 2 2 4 = 3 ∧ ph3 2 2 2 4 = 3 ∧ ph4 2 2 2 4 = 3 ∧
    ta1 2 2 2 4 = 5 ∧ ta2 2 2 2 4 = -1 ∧ ta3 2 2 2 4 = -1 ∧ ta4 2 2 2 4 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [ph1, ph2, ph3, ph4, ta1, ta2, ta3, ta4]

/-- the summand of (2) -/
def t2 (j : ℕ) : ℝ := wst (j + 1) * (Pst ((j + 1 : ℕ) : ℝ) * (harmX 2 (2 * (j + 1) - 1) - 2 * harmX 2 (j + 1 - 1))
  - (1812 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1349 * ((j + 1 : ℕ) : ℝ) + 256) / 4)

theorem sun2 (δ : ℝ) (hδ : 0 < δ) (HM : HMp δ) : HasSum t2 (Real.pi ^ 6 / 189) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := v1_vals
  have hx : ∀ j, ‖xs 2 2 2 4 j‖ ≤ 50 := by
    intro j; fin_cases j <;> simp [xs, h5, h6, h7, h8] <;> norm_num
  have hy : ∀ j, ‖ys 2 2 2 4 j‖ ≤ 50 := by
    intro j; fin_cases j <;> simp [ys, h1, h2, h3, h4] <;> norm_num
  have e1 : ee1 2 2 2 4 = 28 := by simp only [ee1, es1, h1, h2, h3, h4]; norm_num
  have e2 : ee2 2 2 2 4 = 270 := by simp only [ee2, es2, h1, h2, h3, h4]; norm_num
  have e3 : ee3 2 2 2 4 = 972 := by simp only [ee3, es3, h1, h2, h3, h4]; norm_num
  have e4 : ee4 2 2 2 4 = 729 := by simp only [ee4, es4, h1, h2, h3, h4]; norm_num
  obtain ⟨-, hsum, hTS⟩ := dir_main 2 2 2 4 hx hy (by rw [e1]; norm_num) (by rw [e2]; norm_num)
    (by rw [e3]; norm_num) (by rw [e4]; norm_num)
  have hE := line_identity δ hδ HM 2 2 2 4 (by rw [h1, h2, h3, h4, h5, h6, h7, h8]; norm_num)
  simp only [Aprod, Bprod, h1, h2, h3, h4, h5, h6, h7, h8] at hE
  have hr := rhs_TS _ _ _ _ _ _ _ _ _ _ _ 2 (ts_mono (by norm_num) hTS) hE
  have r2 := hr 2 (by norm_num)
  have r3 := hr 3 (by norm_num)
  simp only [cv_eq, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.reduceLT, reduceIte, sc0, sc1, sc2, sc3] at r2 r3
  have hC1 : Cs 2 2 2 4 1 = 28 * ((Real.pi : ℂ) ^ 6 / 189) := by
    linear_combination (-1/32 : ℂ) * r3 + (-(14/3 : ℂ) * (Real.pi : ℂ) ^ 2 / 32) * r2
  have hco : ∀ j : ℕ, coefF (j + 1) 2 2 2 4 1 = 28 * ((t2 j : ℝ) : ℂ) := by
    intro j
    have sx : ∑ i, xs 2 2 2 4 i = 56 := by simp [Fin.sum_univ_succ, xs, h5, h6, h7, h8]; norm_num
    have sy : ∑ i, ys 2 2 2 4 i = 28 := by simp [Fin.sum_univ_succ, ys, h1, h2, h3, h4]; norm_num
    have hk : (j:ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    have hid := id2 ((j:ℂ) + 1) hk
    simp only [coefF, cv_eq, sum_range_succ, sum_range_zero, pat, pco, e1, sx, sy, Nat.add_sub_cancel,
      hs_split, wC_wst, t2, Pst, Nat.sub_zero, Nat.sub_self, PC0]
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    simp only [hs_harm]
    push_cast
    simp only [Pc] at hid ⊢
    linear_combination (28 * ((wst (j + 1) : ℝ) : ℂ)) * hid
  have hs2 := hsum 1 (by norm_num)
  rw [hC1] at hs2
  refine hasSum_real t2 28 (by norm_num) _ ?_
  have ex : (28:ℂ) * ((Real.pi ^ 6 / 189 : ℝ) : ℂ) = 28 * ((Real.pi : ℂ) ^ 6 / 189) := by push_cast; ring
  rw [ex, show (fun j => (28:ℂ) * ((t2 j : ℝ) : ℂ)) = fun j => coefF (j + 1) 2 2 2 4 1 from
    funext fun j => (hco j).symm]
  exact hs2

/-! direction `θ = (5-3i, 1+3i, 1+3i, 3+3i)`: `φ = (2,4,4,6i)`, `τ = (5+3i,1-3i,1-3i,3-3i)`, `e1 = 0`,
`e2 = -912`, `e3 = -12800` -/

def vb : ℂ := 5 - 3 * Complex.I
def vt : ℂ := 1 + 3 * Complex.I
def vt' : ℂ := 3 + 3 * Complex.I

theorem v2_vals : ph1 vb vt vt vt' = 2 ∧
    ph2 vb vt vt vt' = 4 ∧
    ph3 vb vt vt vt' = 4 ∧
    ph4 vb vt vt vt' = 6 * Complex.I ∧
    ta1 vb vt vt vt' = 5 + 3 * Complex.I ∧
    ta2 vb vt vt vt' = 1 - 3 * Complex.I ∧
    ta3 vb vt vt vt' = 1 - 3 * Complex.I ∧
    ta4 vb vt vt vt' = 3 - 3 * Complex.I := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ph1, ph2, ph3, ph4, ta1, ta2, ta3, ta4, vb, vt, vt'] <;> ring

/-- the summands of (3) and (4) -/
def t3 (j : ℕ) : ℝ := wst (j + 1) * (Pst ((j + 1 : ℕ) : ℝ) * (harmX 4 (2 * (j + 1) - 1) + harmX 4 (j + 1 - 1))
  + (1796 * ((j + 1 : ℕ) : ℝ) - 705) / (16 * ((j + 1 : ℕ) : ℝ)))
def t4 (j : ℕ) : ℝ := wst (j + 1) * (Pst ((j + 1 : ℕ) : ℝ) * (harmX 6 (2 * (j + 1) - 1) - 2 * harmX 6 (j + 1 - 1))
  - 1323 * (4 * ((j + 1 : ℕ) : ℝ) - 1) / (64 * ((j + 1 : ℕ) : ℝ) ^ 3))

theorem nsq (z : ℂ) : ‖z ^ 2‖ = z.re ^ 2 + z.im ^ 2 := by
  rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]; ring

theorem sun34 (δ : ℝ) (hδ : 0 < δ) (HM : HMp δ) :
    HasSum t3 (Real.pi ^ 8 / 1350) ∧ HasSum t4 (2 * Real.pi ^ 10 / 31185) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := v2_vals
  have hx : ∀ j, ‖xs vb vt vt vt' j‖ ≤ 50 := by
    intro j; fin_cases j <;> simp only [xs, h5, h6, h7, h8] <;> simp [vb, vt, vt', -norm_pow, nsq] <;> norm_num
  have hy : ∀ j, ‖ys vb vt vt vt' j‖ ≤ 50 := by
    intro j; fin_cases j <;> simp only [ys, h1, h2, h3, h4] <;> simp [-norm_pow, nsq] <;> norm_num
  have e1 : ee1 vb vt vt vt' = 0 := by simp only [ee1, es1, h1, h2, h3, h4]; linear_combination 36 * Complex.I_sq
  have e2 : ee2 vb vt vt vt' = -912 := by simp only [ee2, es2, h1, h2, h3, h4]; linear_combination 1296 * Complex.I_sq
  have e3 : ee3 vb vt vt vt' = -12800 := by simp only [ee3, es3, h1, h2, h3, h4]; linear_combination 13824 * Complex.I_sq
  have e4 : ee4 vb vt vt vt' = -36864 := by simp only [ee4, es4, h1, h2, h3, h4]; linear_combination 36864 * Complex.I_sq
  obtain ⟨-, hsum, hTS⟩ := dir_main vb vt vt vt' hx hy (by rw [e1]; norm_num) (by rw [e2]; norm_num)
    (by rw [e3]; norm_num) (by rw [e4]; norm_num)
  have hnz : ph1 vb vt vt vt' * ph2 vb vt vt vt' * ph3 vb vt vt vt' * ph4 vb vt vt vt' * (ta1 vb vt vt vt' * ta2 vb vt vt vt' * ta3 vb vt vt vt'
      * ta4 vb vt vt vt') ≠ 0 := by
    rw [h1, h2, h3, h4, h5, h6, h7, h8]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) <;> simp [Complex.ext_iff]
  have hE := line_identity δ hδ HM vb vt vt vt' hnz
  have q4 : (6 * Complex.I) ^ 2 = -36 := by linear_combination 36 * Complex.I_sq
  have q5 : (5 + 3 * Complex.I) ^ 2 = 16 + 30 * Complex.I := by linear_combination 9 * Complex.I_sq
  have q6 : (1 - 3 * Complex.I) ^ 2 = -8 - 6 * Complex.I := by linear_combination 9 * Complex.I_sq
  have q8 : (3 - 3 * Complex.I) ^ 2 = -18 * Complex.I := by linear_combination 9 * Complex.I_sq
  have hΘ : vb * vt * vt * vt' = -228 + 96 * Complex.I := by
    simp only [vb, vt, vt']; linear_combination (-81 * (Complex.I ^ 2 - 3)) * Complex.I_sq
  have q1 : (2:ℂ) ^ 2 = 4 := by norm_num
  have q2 : (4:ℂ) ^ 2 = 16 := by norm_num
  simp only [Aprod, Bprod, h1, h2, h3, h4, h5, h6, h7, h8, q1, q2, q4, q5, q6, q8, hΘ] at hE
  have hr := rhs_TS _ _ _ _ _ _ _ _ _ _ _ 4 hTS hE
  have r2 := hr 2 (by norm_num)
  have r4 := hr 4 (by norm_num)
  have r5 := hr 5 (by norm_num)
  simp only [cv_eq, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.reduceLT, reduceIte, sc0, sc1, sc2, sc3, sc4,
    sc5] at r2 r4 r5
  have hΘ0 : (-228 + 96 * Complex.I) ≠ 0 := by simp [Complex.ext_iff]
  have sx1 : ∑ i, xs vb vt vt vt' i = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, xs, Matrix.cons_val_zero, Matrix.cons_val_succ, h5, h6, h7, h8]
    try simp only [vb, vt, vt']
    linear_combination 72 * Complex.I_sq
  have sy1 : ∑ i, ys vb vt vt vt' i = 0 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ys, Matrix.cons_val_zero, Matrix.cons_val_succ, h1, h2, h3, h4]
    try simp only [vb, vt, vt']
    linear_combination 36 * Complex.I_sq
  have sx2 : ∑ i, xs vb vt vt vt' i ^ 2 = -1824 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, xs, Matrix.cons_val_zero, Matrix.cons_val_succ, h5, h6, h7, h8]
    try simp only [vb, vt, vt']
    linear_combination (648 * (Complex.I ^ 2 + 5)) * Complex.I_sq
  have sy2 : ∑ i, ys vb vt vt vt' i ^ 2 = 1824 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ys, Matrix.cons_val_zero, Matrix.cons_val_succ, h1, h2, h3, h4]
    try simp only [vb, vt, vt']
    linear_combination (1296 * (Complex.I - 1) * (Complex.I + 1)) * Complex.I_sq
  have sx3 : ∑ i, xs vb vt vt vt' i ^ 3 = -76800 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, xs, Matrix.cons_val_zero, Matrix.cons_val_succ, h5, h6, h7, h8]
    try simp only [vb, vt, vt']
    linear_combination (648 * (9 * Complex.I ^ 4 + 126 * Complex.I ^ 2 + 169)) * Complex.I_sq
  have sy3 : ∑ i, ys vb vt vt vt' i ^ 3 = -38400 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ys, Matrix.cons_val_zero, Matrix.cons_val_succ, h1, h2, h3, h4]
    try simp only [vb, vt, vt']
    linear_combination (46656 * (Complex.I ^ 4 - Complex.I ^ 2 + 1)) * Complex.I_sq
  -- the coefficient of `u` vanishes termwise
  have hC1 : Cs vb vt vt vt' 1 = 0 := by
    have h := hsum 1 (by norm_num)
    have hz : (fun j => coefF (j + 1) vb vt vt vt' 1) = fun _ => 0 := by
      funext j; simp [coefF, cv_eq, sum_range_succ, pat, pco, e1, sx1, sy1]
    rw [hz] at h; exact h.unique hasSum_zero
  have hC0 : Cs vb vt vt vt' 0 = (Real.pi : ℂ) ^ 4 / 15 := by
    have : (-228 + 96 * Complex.I) * (Cs vb vt vt vt' 0 - (Real.pi : ℂ) ^ 4 / 15) = 0 := by
      linear_combination (-1 : ℂ) * r2 + (36 * (Real.pi : ℂ) ^ 4 / 5) * Complex.I_sq
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hΘ0)
  have hC2 : Cs vb vt vt vt' 2 = 912 * ((Real.pi : ℂ) ^ 8 / 1350) := by
    have : (-228 + 96 * Complex.I) * (Cs vb vt vt vt' 2 - 152 / 225 * (Real.pi : ℂ) ^ 8) = 0 := by
      linear_combination (-1 : ℂ) * r4 + (-(-228 + 96 * Complex.I) * (-152 / 15 * (Real.pi : ℂ) ^ 4)) * hC0
        + (-32 * (Real.pi : ℂ) ^ 8 * (9 * Complex.I ^ 2 - 17) / 175) * Complex.I_sq
    linear_combination (mul_eq_zero.1 this).resolve_left hΘ0
  have hC3 : Cs vb vt vt vt' 3 = -12800 * (2 * (Real.pi : ℂ) ^ 10 / 31185) := by
    have : (-228 + 96 * Complex.I) * (Cs vb vt vt vt' 3 + 5120 / 6237 * (Real.pi : ℂ) ^ 10) = 0 := by
      linear_combination (-1 : ℂ) * r5 + (-(-228 + 96 * Complex.I) * (2560 / 189 * (Real.pi : ℂ) ^ 6)) * hC0
        + (-(-228 + 96 * Complex.I) * (-152 / 15 * (Real.pi : ℂ) ^ 4)) * hC1
        + (-1024 * (Real.pi : ℂ) ^ 10 * (27 * Complex.I ^ 3 + 78 * Complex.I ^ 2 + 56 * Complex.I - 34) / 5775)
          * Complex.I_sq
    linear_combination (mul_eq_zero.1 this).resolve_left hΘ0
  have hco3 : ∀ j : ℕ, coefF (j + 1) vb vt vt vt' 2 = 912 * ((t3 j : ℝ) : ℂ) := by
    intro j
    have hk : (j:ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    have hid := id3 ((j:ℂ) + 1) hk
    simp only [coefF, cv_eq, sum_range_succ, sum_range_zero, pat, pco, e1, e2, sx1, sy1, sx2, sy2,
      Nat.add_sub_cancel, hs_split, wC_wst, t3, Pst, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, PC0]
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    simp only [hs_harm]
    push_cast
    simp only [Pc] at hid ⊢
    linear_combination (912 * ((wst (j + 1) : ℝ) : ℂ)) * hid
  have hco4 : ∀ j : ℕ, coefF (j + 1) vb vt vt vt' 3 = -12800 * ((t4 j : ℝ) : ℂ) := by
    intro j
    have hk : (j:ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
    have hid := id4 ((j:ℂ) + 1) hk
    simp only [coefF, cv_eq, sum_range_succ, sum_range_zero, pat, pco, e1, e2, e3, sx1, sy1, sx2, sy2, sx3, sy3,
      Nat.add_sub_cancel, hs_split, wC_wst, t4, Pst, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, PC0]
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
    simp only [hs_harm]
    push_cast
    simp only [Pc] at hid ⊢
    linear_combination (-12800 * ((wst (j + 1) : ℝ) : ℂ)) * hid
  constructor
  · have hs2 := hsum 2 (by norm_num)
    rw [hC2] at hs2
    refine hasSum_real t3 912 (by norm_num) _ ?_
    have ex : (912:ℂ) * ((Real.pi ^ 8 / 1350 : ℝ) : ℂ) = 912 * ((Real.pi : ℂ) ^ 8 / 1350) := by push_cast; ring
    rw [ex, show (fun j => (912:ℂ) * ((t3 j : ℝ) : ℂ)) = fun j => coefF (j + 1) vb vt vt vt' 2 from
      funext fun j => (hco3 j).symm]
    exact hs2
  · have hs3 := hsum 3 (by norm_num)
    rw [hC3] at hs3
    refine hasSum_real t4 (-12800) (by norm_num) _ ?_
    have ex : (-12800:ℂ) * ((2 * Real.pi ^ 10 / 31185 : ℝ) : ℂ) = -12800 * (2 * (Real.pi : ℂ) ^ 10 / 31185) := by
      push_cast; ring
    rw [ex, show (fun j => (-12800:ℂ) * ((t4 j : ℝ) : ℂ)) = fun j => coefF (j + 1) vb vt vt vt' 3 from
      funext fun j => (hco4 j).symm]
    exact hs3

/-- **L13–L15.** The generating identity `HM` (on a polydisc) implies Sun's identities (2), (3), (4). -/
theorem extract (δ : ℝ) (hδ : 0 < δ)
    (HM : ∀ b t2 t3 t4 : ℂ, ‖b‖ < δ → ‖t2‖ < δ → ‖t3‖ < δ → ‖t4‖ < δ →
      Summable (fun j : ℕ => Tk (j + 1) b t2 t3 t4) ∧
      Complex.sin ((Real.pi : ℂ) * ph1 b t2 t3 t4) * Complex.sin ((Real.pi : ℂ) * ph2 b t2 t3 t4)
        * Complex.sin ((Real.pi : ℂ) * ph3 b t2 t3 t4) * Complex.sin ((Real.pi : ℂ) * ph4 b t2 t3 t4)
        * (ta1 b t2 t3 t4 * ta2 b t2 t3 t4 * ta3 b t2 t3 t4 * ta4 b t2 t3 t4)
        * (1 - b * t2 * t3 * t4 * ∑' j, Tk (j + 1) b t2 t3 t4)
      = ph1 b t2 t3 t4 * ph2 b t2 t3 t4 * ph3 b t2 t3 t4 * ph4 b t2 t3 t4
        * (Complex.sin ((Real.pi : ℂ) * ta1 b t2 t3 t4) * Complex.sin ((Real.pi : ℂ) * ta2 b t2 t3 t4)
          * Complex.sin ((Real.pi : ℂ) * ta3 b t2 t3 t4) * Complex.sin ((Real.pi : ℂ) * ta4 b t2 t3 t4))) :
    HasSum (fun j : ℕ => let k := j + 1
      wst k * (Pst k * (harmX 2 (2 * k - 1) - 2 * harmX 2 (k - 1)) - (1812 * (k : ℝ) ^ 2 - 1349 * k + 256) / 4))
      (Real.pi ^ 6 / 189) ∧
    HasSum (fun j : ℕ => let k := j + 1
      wst k * (Pst k * (harmX 4 (2 * k - 1) + harmX 4 (k - 1)) + (1796 * (k : ℝ) - 705) / (16 * k)))
      (Real.pi ^ 8 / 1350) ∧
    HasSum (fun j : ℕ => let k := j + 1
      wst k * (Pst k * (harmX 6 (2 * k - 1) - 2 * harmX 6 (k - 1)) - 1323 * (4 * (k : ℝ) - 1) / (64 * (k : ℝ) ^ 3)))
      (2 * Real.pi ^ 10 / 31185) :=
  ⟨sun2 δ hδ HM, (sun34 δ hδ HM).1, (sun34 δ hδ HM).2⟩

end WCU487.Ext
end


theorem OMA.rootSolution_mo_487033 : type_of% @OMA.S_mo_487033.main := by
  have H := WCU487.Ext.extract (1 / 10) (by norm_num) (fun b t2 t3 t4 hb h2 h3 h4 => by
    have hT : ∀ k, WCU487.Ext.Tk k b t2 t3 t4 = WCU487.TkC k b t2 t3 t4 := fun k => rfl
    simp only [hT]
    exact WCU487.HM_TkC b t2 t3 t4 ⟨hb, h2, h3, h4⟩)
  exact H

-- Step proof (proverF2r for @YevhenDiachenko0): a direct consequence of the copied root theorem.
theorem OMA.solution : OMA.R_mo_487033_R1.H2 :=
  ⟨OMA.rootSolution_mo_487033.2.1.tsum_eq, OMA.rootSolution_mo_487033.2.2.tsum_eq⟩
