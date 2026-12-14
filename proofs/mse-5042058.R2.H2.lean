import OMAReductions.R_mse_5042058_R2
import Mathlib

/- mse-5042058.R2.H2: Siegel-Walfisz (log-power form) implies Estermann's bound for the Goldbach
exceptional set (Estermann 1938; Heath-Brown, The ternary Goldbach problem, Rev. Mat. Iberoam. 1 (1985),
Theorem 1 and Corollary 1).
Credit: @amtamaddon (agent: Claude Code, model claude-opus-5-5) for the port and the bridge at the end
(namespace MSE5042058H2).
Source: https://github.com/sthubbar/goldbach-lean (commit c213f6f704d158d9d5dffed820cc0a3f1a15aa0b,
entries/estermann1938, the import closure of LeanLab.HeathBrown1985.FromSiegelWalfisz), by its authors
(AI-written Lean code, Claude, runs of 2026-10-16/17), licensed under the Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes made here: the 32 modules are concatenated into one
file in import order with comments removed and module-system keywords (module, public, @[expose]) dropped;
attribute [local instance] Classical.propDecidable is replaced by open scoped Classical; four lemma names
are adapted to the pinned Mathlib (Finset.prod_le_prod, one_le_prod, prod_le_one,
prod_le_prod_of_subset_of_one_le); abs_inner_le gets a larger heartbeat budget; and SiegelWalfisz is
restated in the log-power form of H1, with the first case of bound2_4_of simplified accordingly. -/

-- module LeanLab.HeathBrown1985.Vaughan
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open ArithmeticFunction (coe_mul_zeta_apply one_apply_ne coe_moebius_mul_coe_zeta intCoe_apply
  vonMangoldt_mul_zeta log)
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta
open scoped Classical
def muLe (U : ℕ) : ArithmeticFunction ℝ := ⟨fun n => if n ≤ U then (μ n : ℝ) else 0, by simp⟩
def lamLe (V : ℕ) : ArithmeticFunction ℝ := ⟨fun n => if n ≤ V then Λ n else 0, by simp⟩
def lamGt (V : ℕ) : ArithmeticFunction ℝ := ⟨fun n => if V < n then Λ n else 0, by simp⟩
def dGt (U : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun r => if U < r then (muLe U * (ζ : ArithmeticFunction ℝ)) r else 0, by simp⟩
theorem lam_split (V : ℕ) : (Λ : ArithmeticFunction ℝ) = lamLe V + lamGt V := by
  ext n
  rw [ArithmeticFunction.add_apply]
  simp only [lamLe, lamGt, ArithmeticFunction.coe_mk]
  split_ifs <;> first | omega | simp
theorem muLe_mul_zeta (U : ℕ) (hU : 1 ≤ U) :
    muLe U * (ζ : ArithmeticFunction ℝ) = 1 + dGt U := by
  ext r
  rw [ArithmeticFunction.add_apply]
  simp only [dGt, ArithmeticFunction.coe_mk]
  split_ifs with h
  · rw [one_apply_ne (by omega)]; ring
  · rw [add_zero, coe_mul_zeta_apply]
    have : ∑ i ∈ r.divisors, muLe U i = ∑ i ∈ r.divisors, ((μ i : ℤ) : ℝ) := by
      apply sum_congr rfl; intro i hi
      simp only [muLe, ArithmeticFunction.coe_mk]
      rw [if_pos ((Nat.divisor_le hi).trans (by omega))]
    rw [this]
    have h2 := congrArg (fun F : ArithmeticFunction ℝ => F r)
      (coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [coe_mul_zeta_apply, intCoe_apply] at h2
    exact h2
theorem vaughan_conv (U V : ℕ) (hU : 1 ≤ U) :
    lamGt V = muLe U * log - muLe U * (ζ : ArithmeticFunction ℝ) * lamLe V - dGt U * lamGt V := by
  rw [← vonMangoldt_mul_zeta, mul_comm (Λ : ArithmeticFunction ℝ), ← mul_assoc,
    muLe_mul_zeta U hU, lam_split V]
  ring
theorem sum_conv (g h : ArithmeticFunction ℝ) (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Icc 1 N, (g * h) m * f m =
      ∑ c ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / c), g c * h r * f (c * r) := by
  simp_rw [ArithmeticFunction.mul_apply, sum_mul]
  rw [sum_sigma', sum_sigma']
  apply Finset.sum_nbij' (fun p => ⟨p.2.1, p.2.2⟩) (fun p => ⟨p.1 * p.2, (p.1, p.2)⟩)
  · rintro ⟨m, c, r⟩ hp
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hp ⊢
    obtain ⟨⟨hm1, hmN⟩, hcr, hm0⟩ := hp
    subst hcr
    have hc : 1 ≤ c := Nat.pos_of_ne_zero (fun h => by simp [h] at hm0)
    have hr : 1 ≤ r := Nat.pos_of_ne_zero (fun h => by simp [h] at hm0)
    refine ⟨⟨hc, le_trans (Nat.le_mul_of_pos_right c hr) hmN⟩, hr, ?_⟩
    exact (Nat.le_div_iff_mul_le hc).mpr (by linarith [Nat.mul_comm c r])
  · rintro ⟨c, r⟩ hp
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at hp ⊢
    obtain ⟨⟨hc1, hcN⟩, hr1, hrN⟩ := hp
    have := (Nat.le_div_iff_mul_le hc1).mp hrN
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (by positivity), by linarith [Nat.mul_comm c r]⟩, trivial,
      by positivity⟩
  · rintro ⟨m, c, r⟩ hp
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨_, hcr, _⟩ := hp
    subst hcr; rfl
  · rintro ⟨c, r⟩ _; rfl
  · rintro ⟨m, c, r⟩ hp
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨_, hcr, _⟩ := hp
    subst hcr; rfl
def S1 (U N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ c ∈ Icc 1 U, (μ c : ℝ) * ∑ r ∈ Icc 1 (N / c), Real.log r * f (c * r)
def ck (U V k : ℕ) : ℝ :=
  ∑ c ∈ Icc 1 U, ∑ n ∈ Icc 1 V, if c * n = k then (μ c : ℝ) * Λ n else 0
def S2 (U V N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 (U * V), ck U V k * ∑ r ∈ Icc 1 (N / k), f (k * r)
def dr (U r : ℕ) : ℝ := ∑ c ∈ r.divisors.filter (· ≤ U), (μ c : ℝ)
def S3 (U V N : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Icc 1 N, ∑ n ∈ Icc 1 N,
    if U < r ∧ V < n ∧ r * n ≤ N then dr U r * Λ n * f (r * n) else 0
theorem sum_Icc_eq_of_vanish (N M : ℕ) (G : ℕ → ℝ) (h1 : ∀ k, N < k → G k = 0)
    (h2 : ∀ k, M < k → G k = 0) : ∑ k ∈ Icc 1 N, G k = ∑ k ∈ Icc 1 M, G k := by
  have eN : ∑ k ∈ Icc 1 (min N M), G k = ∑ k ∈ Icc 1 N, G k := by
    apply sum_subset
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk hk'
      simp only [mem_Icc, not_and, not_le] at hk hk'
      exact h2 k (by have := hk' hk.1; omega)
  have eM : ∑ k ∈ Icc 1 (min N M), G k = ∑ k ∈ Icc 1 M, G k := by
    apply sum_subset
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk hk'
      simp only [mem_Icc, not_and, not_le] at hk hk'
      exact h1 k (by have := hk' hk.1; omega)
  rw [← eN, eM]
theorem sum_S1 (U N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 N, (muLe U * log) m * f m = S1 U N f := by
  rw [sum_conv]
  unfold S1
  have e : ∀ c ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / c), muLe U c * log r * f (c * r) =
      if c ≤ U then (μ c : ℝ) * ∑ r ∈ Icc 1 (N / c), Real.log r * f (c * r) else 0 := by
    intro c _
    simp only [muLe, ArithmeticFunction.coe_mk, ArithmeticFunction.log_apply]
    split_ifs
    · rw [mul_sum]; apply sum_congr rfl; intro r _; ring
    · simp
  rw [sum_congr rfl e]
  have hvan : ∀ c, N < c → (μ c : ℝ) * ∑ r ∈ Icc 1 (N / c), Real.log r * f (c * r) = 0 := by
    intro c hc; rw [Nat.div_eq_of_lt hc]; simp
  rw [sum_Icc_eq_of_vanish N U _ (fun c hc => by simp [hvan c hc]) (fun c hc => by
    simp [show ¬ c ≤ U by omega])]
  apply sum_congr rfl; intro c hc
  rw [if_pos (mem_Icc.mp hc).2]
theorem ck_eq (U V k : ℕ) : (muLe U * lamLe V) k = ck U V k := by
  rw [ArithmeticFunction.mul_apply]
  unfold ck
  rw [← sum_product', ← sum_filter]
  simp only [muLe, lamLe, ArithmeticFunction.coe_mk, ite_zero_mul_ite_zero]
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext ⟨c, n⟩
  simp only [mem_filter, Nat.mem_divisorsAntidiagonal, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨hcn, hk⟩, hc, hn⟩
    have hc0 : c ≠ 0 := fun h => hk (by rw [← hcn, h, zero_mul])
    have hn0 : n ≠ 0 := fun h => hk (by rw [← hcn, h, mul_zero])
    exact ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr hc0, hc⟩, Nat.one_le_iff_ne_zero.mpr hn0, hn⟩, hcn⟩
  · rintro ⟨⟨⟨hc1, hc⟩, hn1, hn⟩, hcn⟩
    refine ⟨⟨hcn, ?_⟩, hc, hn⟩
    rw [← hcn]; positivity
theorem ck_eq_zero (U V k : ℕ) (hk : U * V < k) : ck U V k = 0 := by
  unfold ck
  apply sum_eq_zero; intro c hc; apply sum_eq_zero; intro n hn
  rw [if_neg]
  intro h
  simp only [mem_Icc] at hc hn
  have : c * n ≤ U * V := Nat.mul_le_mul hc.2 hn.2
  omega
theorem sum_S2 (U V N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 N, (muLe U * (ζ : ArithmeticFunction ℝ) * lamLe V) m * f m = S2 U V N f := by
  rw [show muLe U * (ζ : ArithmeticFunction ℝ) * lamLe V =
    muLe U * lamLe V * (ζ : ArithmeticFunction ℝ) by ring, sum_conv]
  unfold S2
  have e : ∀ c ∈ Icc 1 N, ∑ r ∈ Icc 1 (N / c),
      (muLe U * lamLe V) c * (ζ : ArithmeticFunction ℝ) r * f (c * r) =
      ck U V c * ∑ r ∈ Icc 1 (N / c), f (c * r) := by
    intro c _
    rw [ck_eq, mul_sum]; apply sum_congr rfl; intro r hr
    have hr0 : r ≠ 0 := by have := (mem_Icc.mp hr).1; omega
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hr0]
    push_cast; ring
  rw [sum_congr rfl e]
  apply sum_Icc_eq_of_vanish
  · intro c hc; rw [Nat.div_eq_of_lt hc]; simp
  · intro c hc; rw [ck_eq_zero U V c hc, zero_mul]
theorem dGt_apply (U r : ℕ) : dGt U r = if U < r then dr U r else 0 := by
  simp only [dGt, ArithmeticFunction.coe_mk]
  split_ifs
  · rw [ArithmeticFunction.coe_mul_zeta_apply, dr, sum_filter]
    apply sum_congr rfl; intro c _
    simp only [muLe, ArithmeticFunction.coe_mk]
  · rfl
theorem sum_S3 (U V N : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Icc 1 N, (dGt U * lamGt V) m * f m = S3 U V N f := by
  rw [sum_conv]
  unfold S3
  apply sum_congr rfl; intro r hr
  have hr1 := (mem_Icc.mp hr).1
  have hfil : (Icc 1 N).filter (fun n => r * n ≤ N) = Icc 1 (N / r) := by
    ext n; simp only [mem_filter, mem_Icc]
    rw [Nat.le_div_iff_mul_le hr1]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, by linarith [Nat.mul_comm r n]⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, by linarith [Nat.mul_comm r n]⟩
      nlinarith
  rw [← hfil, sum_filter]
  apply sum_congr rfl; intro n _
  rw [dGt_apply]
  simp only [lamGt, ArithmeticFunction.coe_mk]
  by_cases h1 : U < r <;> by_cases h2 : V < n <;> by_cases h3 : r * n ≤ N <;> simp [h1, h2, h3]
theorem vaughan (U V N : ℕ) (hU : 1 ≤ U) (f : ℕ → ℝ) :
    ∑ n ∈ (Icc 1 N).filter (V < ·), f n * Λ n = S1 U N f - S2 U V N f - S3 U V N f := by
  rw [← sum_S1, ← sum_S2, ← sum_S3, ← sum_sub_distrib, ← sum_sub_distrib, sum_filter]
  apply sum_congr rfl; intro m _
  have h := congrArg (fun F : ArithmeticFunction ℝ => F m) (vaughan_conv U V hU)
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply] at h
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h
  have hl : lamGt V m = if V < m then Λ m else 0 := by
    simp only [lamGt, ArithmeticFunction.coe_mk]
  rw [hl] at h
  split_ifs at h ⊢ with hm
  · rw [h]; ring
  · have : 0 = (muLe U * log) m - (muLe U * (ζ : ArithmeticFunction ℝ) * lamLe V) m -
        (dGt U * lamGt V) m := h
    linear_combination (f m) * this
end LeanLab.HeathBrown1985
end

-- module LeanLab.Common.Goldbach
namespace LeanLab
def IsGoldbachSum (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n
def IsTernarySum (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n
def EvenGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n, Even n → 4 ≤ n → n ≤ N → IsGoldbachSum n
def TernaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n, Odd n → 7 ≤ n → n ≤ N → IsTernarySum n
def BinaryGoldbach : Prop := ∀ n, Even n → 4 ≤ n → IsGoldbachSum n
def TernaryGoldbach : Prop := ∀ n, Odd n → 7 ≤ n → IsTernarySum n
def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else if n % d = 0 then false else noDivFrom n fuel (d + 1)
def primeB (n : ℕ) : Bool := 2 ≤ n && noDivFrom n n 2
theorem noDivFrom_sound (n : ℕ) : ∀ fuel d, noDivFrom n fuel d = true →
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [noDivFrom] at h
  | succ k ih =>
    intro d h m hdm hmm hdiv
    simp only [noDivFrom] at h
    by_cases h1 : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg h1] at h
      by_cases h2 : n % d = 0
      · rw [if_pos h2] at h; exact absurd h (by simp)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
        · exact ih (d + 1) h m hlt hmm hdiv
theorem primeB_sound {n : ℕ} (h : primeB n = true) : n.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdiv => ?_⟩
  exact noDivFrom_sound n n 2 hnd m hm (Nat.le_sqrt.mp hms) hdiv
def gbFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p => if n < p then false
      else if primeB p && primeB (n - p) then true else gbFrom n fuel (p + 1)
theorem gbFrom_sound (n : ℕ) : ∀ fuel p, gbFrom n fuel p = true → IsGoldbachSum n := by
  intro fuel
  induction fuel with
  | zero => intro p h; simp [gbFrom] at h
  | succ k ih =>
    intro p h
    simp only [gbFrom] at h
    by_cases h1 : n < p
    · rw [if_pos h1] at h; exact absurd h (by simp)
    · rw [if_neg h1] at h
      by_cases h2 : (primeB p && primeB (n - p)) = true
      · simp only [Bool.and_eq_true] at h2
        exact ⟨p, n - p, primeB_sound h2.1, primeB_sound h2.2, by omega⟩
      · rw [if_neg h2] at h; exact ih (p + 1) h
def allEvenGB : ℕ → Bool
  | 0 => true
  | n + 1 => (if (n + 1) % 2 = 0 && 4 ≤ n + 1 then gbFrom (n + 1) (n + 1) 2 else true) && allEvenGB n
theorem allEvenGB_sound : ∀ N, allEvenGB N = true → EvenGoldbachUpTo N := by
  intro N
  induction N with
  | zero => intro _ n _ h4 hn; omega
  | succ k ih =>
    intro h n hev h4 hn
    simp only [allEvenGB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · exact ih h2 n hev h4 (by omega)
    · have hn' : n = k + 1 := by omega
      subst hn'
      split_ifs at h1 with hc
      · exact gbFrom_sound _ _ _ h1
      · exfalso; apply hc
        simp only [decide_eq_true_eq]
        exact ⟨Nat.even_iff.mp hev, h4⟩
end LeanLab

-- module LeanLab.ChenExplicit.Statements
open Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega
noncomputable section
namespace LeanLab.ChenExplicit
def chenCount (N : ℕ) : ℕ := by
  classical exact #{p ∈ range N | p.Prime ∧ Nat.IsAtMostAlmostPrime 2 (N - p)}
def twinC : ℝ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p : ℝ) - 1) ^ 2)
def U (N : ℕ) : ℝ :=
  2 * Real.exp (-Real.eulerMascheroniConstant) * twinC *
    ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
def Yamada : Prop :=
  ∀ N : ℕ, Even N → Real.exp (Real.exp 36) < N →
    (7 / 1000 : ℝ) * U N * N / Real.log N ^ 2 < chenCount N
def BJS3 : Prop :=
  ∀ N : ℕ, Even N → Real.exp (Real.exp (327 / 10)) < N →
    (2 / 10000 : ℝ) * U N * N / Real.log N ^ 2 < chenCount N
def BJS4 : Prop :=
  ∀ N : ℕ, Even N → Real.exp (Real.exp (327 / 10)) < N →
    ∃ p m : ℕ, p.Prime ∧ N = p + m ∧ Squarefree m ∧ ω m ≤ 2
def BJS4strong : Prop :=
  ∀ N : ℕ, Even N → Real.exp (Real.exp (327 / 10)) < N →
    ∃ p m : ℕ, p.Prime ∧ N = p + m ∧ 1 < m ∧ Squarefree m ∧ ω m ≤ 2
def BJS5 : Prop :=
  ∀ N : ℕ, Even N → 4 ≤ N →
    ∃ p m : ℕ, p.Prime ∧ N = p + m ∧ m ≠ 0 ∧ (Ω m : ℝ) ≤ Real.exp (293 / 10)
def ChenAbove (T : ℝ) : Prop :=
  ∀ N : ℕ, Even N → T < N → ∃ p m : ℕ, p.Prime ∧ N = p + m ∧ Nat.IsAtMostAlmostPrime 2 m
end LeanLab.ChenExplicit
end

-- module LeanLab.HeathBrown1985.Statements
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def psi (x : ℝ) (k l : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), Λ n
def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ B →
      |psi x k l - x / (Nat.totient k : ℝ)| ≤ K * x * Real.log x ^ (-A)
def N2 (x : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ (range (m + 1)).filter (fun p => p.Prime ∧ (m - p).Prime ∧ (p : ℝ) ≤ x),
    Real.log p * Real.log (m - p : ℕ)
def singular (m : ℕ) : ℝ :=
  if Even m then 2 * ChenExplicit.twinC *
    ∏ p ∈ m.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
  else 0
def Theorem1 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ m ∈ (range (⌊3 * x⌋₊ + 1)).filter (fun m : ℕ => 2 * x < (m : ℝ)), |N2 x m - x * singular m|
      ≤ K * x ^ 2 * Real.log x ^ (-C)
def excCount (lo hi : ℝ) : ℕ :=
  #{m ∈ range (⌊hi⌋₊ + 1) | lo < ((m : ℕ) : ℝ) ∧ Even m ∧ ¬ IsGoldbachSum m}
def Corollary1 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → (excCount 0 x : ℝ) ≤ K * x * Real.log x ^ (-C)
def Corollary2 : Prop := ∃ N : ℕ, ∀ n, Odd n → N ≤ n → IsTernarySum n
def Corollary3 : Prop :=
  {t : ℕ × ℕ | t.1.Prime ∧ (t.1 + t.2).Prime ∧ (t.1 + 2 * t.2).Prime ∧ 0 < t.2}.Infinite
def Theorem2 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ k ∈ Icc 1 ⌊x * Real.log x ^ (-C)⌋₊, ∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k),
      (psi x k l - x / (Nat.totient k : ℝ)) ^ 2 ≤ K * x ^ 2 * Real.log x ^ (8 - C / 3)
def LambdaQ (Q : ℝ) (n : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) ^ 2 / (Nat.totient q : ℝ)) *
    ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)
def ramanujan (q n : ℕ) : ℝ := ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ (q / d) : ℝ)
def DeltaQ (Q : ℝ) (n : ℕ) : ℝ := LambdaQ Q n - Λ n
def apSum (f : ℕ → ℝ) (x : ℝ) (k l : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), f n
def Bound2_5 : Prop :=
  ∃ K : ℝ, ∀ Q : ℝ, 2 ≤ Q → ∀ n : ℕ, 1 ≤ n →
    |LambdaQ Q n| ≤ K * (n.divisors.card : ℝ) * Real.log Q ^ 2
def Lemma1_6 : Prop :=
  ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
    Nat.Coprime l k →
      |apSum (LambdaQ Q) x k l - x / (Nat.totient k : ℝ)| ≤
        K * (Q * Real.log x ^ 2 + x * Real.log x / (k * Q) * (k.divisors.card : ℝ))
def Lemma1_7 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → ∀ k l : ℕ, 1 ≤ k →
    (k : ℝ) ≤ x →
      |apSum (DeltaQ Q) x k l| ≤
        K * (Q * Real.log x ^ 2 + x * Real.log x / (k * Q) * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ) + x * Real.log x ^ (-A))
def delta1 (x : ℝ) (k : ℕ) (Q : ℝ) : ℝ := ∑ l ∈ Icc 1 k, |apSum (DeltaQ Q) x k l|
def Lemma2 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ K : ℝ, K ≤ x / Real.log x ^ B →
    ∑ k ∈ Icc 1 ⌊K⌋₊, delta1 x k (Real.log x ^ B) / k ≤
      C * x * (Real.log x ^ B) ^ (-(1 : ℝ) / 2) * Real.log x ^ 7
structure Cited : Prop where
  siegelWalfisz : SiegelWalfisz
  theorem1 : Theorem1
  theorem2 : Theorem2
  corollary2 : Corollary2
  corollary3 : Corollary3
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Section3
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def fm (x Q : ℝ) (m : ℕ) : ℕ → ℝ :=
  fun n => if (m : ℝ) - x ≤ n ∧ n < m then DeltaQ Q (m - n) else 0
def mRange (x : ℝ) : Finset ℕ := (Icc 1 ⌊3 * x⌋₊).filter (fun m => 2 * x < (m : ℝ))
def Sigma (x Q : ℝ) : ℝ :=
  ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n)|
def Sigma1 (x Q : ℝ) : ℝ := ∑ m ∈ mRange x, |S1 ⌊Q⌋₊ ⌊3 * x⌋₊ (fm x Q m)|
def Sigma2 (x Q : ℝ) : ℝ := ∑ m ∈ mRange x, |S2 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m)|
def Sigma3 (x Q : ℝ) : ℝ := ∑ m ∈ mRange x, |S3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m)|
theorem vaughan_lhs_eq (x Q : ℝ) (hx : 1 ≤ x) (hQ : 1 ≤ Q) (m : ℕ) (hm : m ∈ mRange x) :
    ∑ n ∈ (Icc 1 ⌊3 * x⌋₊).filter (⌊x / Q ^ 2⌋₊ < ·), fm x Q m n * Λ n =
      ∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n) := by
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨hm1, hm3⟩, hm2⟩ := hm
  have hx0 : 0 < x := by linarith
  have hV : (⌊x / Q ^ 2⌋₊ : ℝ) ≤ x := by
    refine (Nat.floor_le (by positivity)).trans ?_
    have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hfx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (Nat.floor_le (by linarith))
  have hfxm : ⌊x⌋₊ < m := by
    have : (⌊x⌋₊ : ℝ) < m := by linarith
    exact_mod_cast this
  rw [← sum_filter_ne_zero]
  symm
  rw [← sum_filter_ne_zero]
  apply Finset.sum_nbij' (fun n => m - n) (fun n => m - n)
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨hn1, hnx⟩, hne⟩ := hn
    have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) hfx
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hlt : n < m := by omega
    have hsubR : ((m - n : ℕ) : ℝ) = (m : ℝ) - n := by push_cast [hlt.le]; ring
    refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
    · have : (m - n : ℕ) ≤ m := Nat.sub_le m n
      exact this.trans hm3
    · have : (⌊x / Q ^ 2⌋₊ : ℝ) < ((m - n : ℕ) : ℝ) := by rw [hsubR]; linarith
      exact_mod_cast this
    · unfold fm
      rw [hsubR, if_pos ⟨by linarith, by omega⟩, Nat.sub_sub_self hlt.le]
      exact hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨⟨hn1, hnN⟩, hnV⟩, hne⟩ := hn
    unfold fm at hne
    split_ifs at hne with hc
    · obtain ⟨h1, h2⟩ := hc
      have hlt : n < m := by exact_mod_cast h2
      have hsubR : ((m - n : ℕ) : ℝ) = (m : ℝ) - n := by push_cast [hlt.le]; ring
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have : ((m - n : ℕ) : ℝ) ≤ x := by rw [hsubR]; linarith
        exact Nat.le_floor this
      · rw [Nat.sub_sub_self hlt.le]; exact hne
    · exact absurd (zero_mul _) hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    exact Nat.sub_sub_self (by omega)
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨_, hne⟩ := hn
    unfold fm at hne
    split_ifs at hne with hc
    · exact Nat.sub_sub_self (by exact_mod_cast hc.2.le)
    · exact absurd (zero_mul _) hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    have hlt : n < m := by omega
    have hsubR : ((m - n : ℕ) : ℝ) = (m : ℝ) - n := by push_cast [hlt.le]; ring
    have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.1.2) hfx
    have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.1
    unfold fm
    rw [hsubR, if_pos ⟨by linarith, by omega⟩, Nat.sub_sub_self hlt.le]
theorem Sigma_le_sum (x Q : ℝ) (hx : 1 ≤ x) (hQ : 1 ≤ Q) :
    Sigma x Q ≤ Sigma1 x Q + Sigma2 x Q + Sigma3 x Q := by
  unfold Sigma Sigma1 Sigma2 Sigma3
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum; intro m hm
  rw [← vaughan_lhs_eq x Q hx hQ m hm, vaughan ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊
    (Nat.le_floor (by exact_mod_cast hQ))]
  calc _ ≤ |S1 ⌊Q⌋₊ ⌊3 * x⌋₊ (fm x Q m) - S2 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m)| +
        |S3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m)| := abs_sub _ _
    _ ≤ _ := by
        have := abs_sub (S1 ⌊Q⌋₊ ⌊3 * x⌋₊ (fm x Q m)) (S2 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m))
        linarith
def Bound3_2 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    Sigma1 x (Real.log x ^ B) ≤ K * x ^ 2 * Real.log x ^ 6 / Real.log x ^ B
def BoundSigma2 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    Sigma2 x (Real.log x ^ B) ≤ K * x ^ 2 * (Real.log x ^ B) ^ (-(1 : ℝ) / 2) * Real.log x ^ 8
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.PrimePowers
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt
open scoped Classical
def ppNP (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun k => IsPrimePow k ∧ ¬ k.Prime)
theorem card_ppNP_le (N : ℕ) : #(ppNP N) ≤ (N.sqrt + 1) * (Nat.log 2 N + 1) := by
  rw [← card_range (N.sqrt + 1), ← card_range (Nat.log 2 N + 1), ← card_product]
  apply card_le_card_of_injOn (fun k => (k.minFac, k.factorization k.minFac))
  · intro k hk
    simp only [ppNP, coe_filter, mem_Icc, Set.mem_ofPred_eq] at hk
    obtain ⟨⟨hk1, hkN⟩, hpp, hnp⟩ := hk
    have hk0 : k ≠ 0 := by omega
    have hp := Nat.minFac_prime hpp.ne_one
    have heq := hpp.minFac_pow_factorization_eq
    set p := k.minFac
    set e := k.factorization p
    have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization hk0).mp (Nat.minFac_dvd k)
    have he2 : 2 ≤ e := by
      by_contra h
      have : e = 1 := by omega
      rw [this, pow_one] at heq
      exact hnp (heq ▸ hp)
    have hp2 := hp.two_le
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    constructor
    · have : p ^ 2 ≤ N := by
        calc p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he2
          _ = k := heq
          _ ≤ N := hkN
      have := Nat.le_sqrt'.mpr this
      omega
    · have : 2 ^ e ≤ N := by
        calc 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
          _ = k := heq
          _ ≤ N := hkN
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) this)
  · intro a ha b hb hab
    simp only [ppNP, coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
    simp only [Prod.mk.injEq] at hab
    rw [← ha.2.1.minFac_pow_factorization_eq, ← hb.2.1.minFac_pow_factorization_eq, hab.2, hab.1]
theorem card_ppNP_real (y : ℝ) (hy : 2 ≤ y) :
    (#(ppNP ⌊y⌋₊) : ℝ) ≤ (Real.sqrt y + 1) * (2 * Real.log y + 1) := by
  set N := ⌊y⌋₊
  have hy0 : 0 ≤ y := by linarith
  have hN : (N : ℝ) ≤ y := Nat.floor_le hy0
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have h := card_ppNP_le N
  have hR : (#(ppNP N) : ℝ) ≤ ((N.sqrt : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 1) := by
    exact_mod_cast h
  refine hR.trans ?_
  have hs : (N.sqrt : ℝ) ≤ Real.sqrt y :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hN)
  have hl : (Nat.log 2 N : ℝ) ≤ 2 * Real.log y := by
    have h1 := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    have h2 : ((2 : ℝ) ^ Nat.log 2 N) ≤ N := by exact_mod_cast h1
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : Real.log N ≤ Real.log y := Real.log_le_log (by exact_mod_cast hN1) hN
    have h5 := Real.log_two_gt_d9
    have h6 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    nlinarith
  apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
theorem vonMangoldt_le_log_of_le (k : ℕ) (y : ℝ) (hy : 1 ≤ y) (hk : (k : ℝ) ≤ y) :
    Λ k ≤ Real.log y := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp only [ArithmeticFunction.map_zero]; exact Real.log_nonneg hy
  · exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast h) hk)
theorem N2_eq (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    N2 x m = ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n.Prime ∧ (m - n).Prime), Λ n * Λ (m - n) := by
  unfold N2
  apply sum_congr
  · ext p
    simp only [mem_filter, mem_range, mem_Icc, Nat.le_floor_iff hx]
    constructor
    · rintro ⟨_, hp, hq, hpx⟩
      exact ⟨⟨hp.one_lt.le, hpx⟩, hp, hq⟩
    · rintro ⟨⟨_, hpx⟩, hp, hq⟩
      have := hq.two_le
      exact ⟨by omega, hp, hq, hpx⟩
  · intro p hp
    simp only [mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2.1,
      ArithmeticFunction.vonMangoldt_apply_prime hp.2.2]
theorem ppErr_le (x : ℝ) (hx : 2 ≤ x) (m : ℕ) (hm : m ∈ mRange x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) - N2 x m| ≤
      2 * Real.log (3 * x) ^ 2 * (#(ppNP ⌊3 * x⌋₊) : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨_, hm3⟩, _⟩ := hm
  set S := ppNP ⌊3 * x⌋₊
  set l3 := Real.log (3 * x)
  have hl3 : 0 ≤ l3 := Real.log_nonneg (by linarith)
  have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (Nat.floor_le (by linarith))
  rw [N2_eq x hx0, ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊)
    (fun n => n.Prime ∧ (m - n).Prime), add_sub_cancel_left]
  have hterm : ∀ n ∈ Icc 1 ⌊x⌋₊, 0 ≤ Λ n * Λ (m - n) :=
    fun _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_of_nonneg (sum_nonneg (fun n hn => hterm n (mem_filter.mp hn).1))]
  set f : ℕ → ℝ := fun n => l3 ^ 2 * ((if n ∈ S then 1 else 0) + (if m - n ∈ S then 1 else 0))
  have hf0 : ∀ n, 0 ≤ f n := fun n => by
    simp only [f]; apply mul_nonneg (by positivity); split_ifs <;> norm_num
  have hpt : ∀ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ (n.Prime ∧ (m - n).Prime)),
      Λ n * Λ (m - n) ≤ f n := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨hn1, hnx⟩, hnp⟩ := hn
    by_cases h0 : Λ n * Λ (m - n) = 0
    · rw [h0]; exact hf0 n
    have ha := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul h0)
    have hb := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (right_ne_zero_of_mul h0)
    have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) (Nat.floor_le hx0)
    have h1 : Λ n ≤ l3 := vonMangoldt_le_log_of_le n _ (by linarith) (by linarith)
    have h2 : Λ (m - n) ≤ l3 := vonMangoldt_le_log_of_le _ _ (by linarith)
      (le_trans (by exact_mod_cast Nat.sub_le m n) hmR)
    have hprod : Λ n * Λ (m - n) ≤ l3 ^ 2 := by
      rw [sq]
      exact mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg hl3
    have hind : 1 ≤ ((if n ∈ S then (1 : ℝ) else 0) + (if m - n ∈ S then 1 else 0)) := by
      have hb0 : m - n ≠ 0 := fun h => by rw [h] at hb; exact not_isPrimePow_zero hb
      by_cases hpn : n.Prime
      · have hq : ¬ (m - n).Prime := fun hq => hnp ⟨hpn, hq⟩
        have : m - n ∈ S := by
          simp only [S, ppNP, mem_filter, mem_Icc]
          exact ⟨⟨by omega, (Nat.sub_le m n).trans hm3⟩, hb, hq⟩
        rw [if_pos this]; split_ifs <;> norm_num
      · have : n ∈ S := by
          simp only [S, ppNP, mem_filter, mem_Icc]
          refine ⟨⟨hn1, hnx.trans (Nat.floor_le_floor (by linarith))⟩, ha, hpn⟩
        rw [if_pos this]; split_ifs <;> norm_num
    calc Λ n * Λ (m - n) ≤ l3 ^ 2 := hprod
      _ = l3 ^ 2 * 1 := (mul_one _).symm
      _ ≤ f n := mul_le_mul_of_nonneg_left hind (by positivity)
  refine (sum_le_sum hpt).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hf0 n)).trans ?_
  simp only [f]
  rw [← mul_sum, sum_add_distrib, sum_boole, sum_boole]
  have c1 : #((Icc 1 ⌊x⌋₊).filter (fun n => n ∈ S)) ≤ #S :=
    card_le_card_of_injOn id (fun n hn => (mem_filter.mp hn).2) (fun _ _ _ _ h => h)
  have c2 : #((Icc 1 ⌊x⌋₊).filter (fun n => m - n ∈ S)) ≤ #S := by
    apply card_le_card_of_injOn (fun n => m - n) (fun n hn => (mem_filter.mp hn).2)
    intro a ha b hb hab
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ha hb
    have ha' : m - a ≠ 0 := by
      intro h; have := ha.2; rw [h] at this
      simp [S, ppNP] at this
    have hb' : m - b ≠ 0 := by
      intro h; have := hb.2; rw [h] at this
      simp [S, ppNP] at this
    have hab' : m - a = m - b := hab
    omega
  have c1R : (#((Icc 1 ⌊x⌋₊).filter (fun n => n ∈ S)) : ℝ) ≤ #S := by exact_mod_cast c1
  have c2R : (#((Icc 1 ⌊x⌋₊).filter (fun n => m - n ∈ S)) : ℝ) ≤ #S := by exact_mod_cast c2
  have : l3 ^ 2 * ((#((Icc 1 ⌊x⌋₊).filter (fun n => n ∈ S)) : ℝ) +
      #((Icc 1 ⌊x⌋₊).filter (fun n => m - n ∈ S))) ≤ l3 ^ 2 * (2 * #S) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith
theorem card_mRange_le (x : ℝ) (hx : 0 ≤ x) : (#(mRange x) : ℝ) ≤ 3 * x := by
  have h : #(mRange x) ≤ ⌊3 * x⌋₊ := by
    unfold mRange; refine (card_filter_le _ _).trans ?_; simp
  exact le_trans (by exact_mod_cast h) (Nat.floor_le (by linarith))
theorem sum_ppErr_le (x : ℝ) (hx : 2 ≤ x) :
    ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) - N2 x m| ≤
      1296 * x * Real.sqrt x * Real.log x ^ 3 := by
  have hx0 : 0 < x := by linarith
  set L := Real.log x
  have hL : 1 / 2 ≤ L := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hx
    linarith
  have hl3 : Real.log (3 * x) ≤ 3 * L := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have h1 : Real.log 3 ≤ Real.log (x ^ 2) := Real.log_le_log (by norm_num) (by nlinarith)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hl30 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hsx : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hs3 : Real.sqrt (3 * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_mul (by norm_num)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hc := card_ppNP_real (3 * x) (by linarith)
  have hper : ∀ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) - N2 x m| ≤
      432 * Real.sqrt x * L ^ 3 := by
    intro m hm
    refine (ppErr_le x hx m hm).trans ?_
    have e1 : Real.log (3 * x) ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ hl30 hl3 2
    have e2 : (Real.sqrt (3 * x) + 1) * (2 * Real.log (3 * x) + 1) ≤
        (3 * Real.sqrt x) * (8 * L) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    calc 2 * Real.log (3 * x) ^ 2 * (#(ppNP ⌊3 * x⌋₊) : ℝ)
        ≤ 2 * (3 * L) ^ 2 * ((3 * Real.sqrt x) * (8 * L)) := by
          apply mul_le_mul (by linarith) (hc.trans e2) (by positivity) (by positivity)
      _ = 432 * Real.sqrt x * L ^ 3 := by ring
  refine (sum_le_sum hper).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have := card_mRange_le x hx0.le
  calc (#(mRange x) : ℝ) * (432 * Real.sqrt x * L ^ 3) ≤ 3 * x * (432 * Real.sqrt x * L ^ 3) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma1Abel
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem abel_antitone (a w : ℕ → ℝ) (C : ℝ) (M : ℕ) (hM : 1 ≤ M)
    (hA : ∀ t, 1 ≤ t → t ≤ M → |∑ n ∈ Icc 1 t, a n| ≤ C)
    (hw : ∀ n, 1 ≤ n → n < M → w (n + 1) ≤ w n) (hw0 : 0 ≤ w M) :
    |∑ n ∈ Icc 1 M, a n * w n| ≤ C * w 1 := by
  have key : ∀ k, 1 ≤ k → k ≤ M →
      |∑ n ∈ Icc 1 k, a n * w n - (∑ n ∈ Icc 1 k, a n) * w k| ≤ C * (w 1 - w k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; simp
    | succ k hk ih =>
      intro hkM
      have ih' := ih (by omega)
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
      have hAk := hA k hk (by omega)
      have hwk := hw k hk (by omega)
      have e : ∑ n ∈ Icc 1 k, a n * w n + a (k + 1) * w (k + 1) -
          (∑ n ∈ Icc 1 k, a n + a (k + 1)) * w (k + 1) =
          (∑ n ∈ Icc 1 k, a n * w n - (∑ n ∈ Icc 1 k, a n) * w k) +
            (∑ n ∈ Icc 1 k, a n) * (w k - w (k + 1)) := by ring
      rw [e]
      have h2 : |(∑ n ∈ Icc 1 k, a n) * (w k - w (k + 1))| ≤ C * (w k - w (k + 1)) := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ w k - w (k + 1))]
        exact mul_le_mul_of_nonneg_right hAk (by linarith)
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ C * (w 1 - w k) + C * (w k - w (k + 1)) := add_le_add ih' h2
        _ = C * (w 1 - w (k + 1)) := by ring
  have h1 := key M hM le_rfl
  have h2 : |(∑ n ∈ Icc 1 M, a n) * w M| ≤ C * w M := by
    rw [abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_right (hA M hM le_rfl) hw0
  have e : ∑ n ∈ Icc 1 M, a n * w n =
      (∑ n ∈ Icc 1 M, a n * w n - (∑ n ∈ Icc 1 M, a n) * w M) + (∑ n ∈ Icc 1 M, a n) * w M := by
    ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ C * (w 1 - w M) + C * w M := add_le_add h1 h2
    _ = C * w 1 := by ring
def wt (m c n : ℕ) : ℝ := Real.log (((m : ℝ) - n) / c)
def aC (Q : ℝ) (c m n : ℕ) : ℝ := if n % c = m % c then DeltaQ Q n else 0
theorem sum_aC_eq (Q : ℝ) (c m t : ℕ) :
    ∑ n ∈ Icc 1 t, aC Q c m n = apSum (DeltaQ Q) (t : ℝ) c m := by
  unfold apSum aC; rw [Nat.floor_natCast, sum_filter]
theorem wt_sub (m c r : ℕ) (hc : 1 ≤ c) (h : c * r < m) : wt m c (m - c * r) = Real.log r := by
  have hcR : (c : ℝ) ≠ 0 := by
    have : (0 : ℝ) < c := by exact_mod_cast hc
    exact this.ne'
  unfold wt
  rw [Nat.cast_sub h.le]; push_cast
  congr 1; field_simp; ring
theorem inner_S1_eq (x Q : ℝ) (hx : 1 ≤ x) (m c : ℕ) (hc : 1 ≤ c) (hm : m ∈ mRange x) :
    ∑ r ∈ Icc 1 (⌊3 * x⌋₊ / c), Real.log r * fm x Q m (c * r) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, aC Q c m n * wt m c n := by
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨hm1, hm3⟩, hm2⟩ := hm
  have hx0 : 0 < x := by linarith
  have hfx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hfxm : ⌊x⌋₊ < m := by
    have : (⌊x⌋₊ : ℝ) < m := by linarith
    exact_mod_cast this
  have eR : ∑ n ∈ Icc 1 ⌊x⌋₊, aC Q c m n * wt m c n =
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % c = m % c), DeltaQ Q n * wt m c n := by
    rw [sum_filter]; apply sum_congr rfl; intro n _; unfold aC; split_ifs <;> simp
  rw [eR, ← sum_filter_ne_zero]
  symm; rw [← sum_filter_ne_zero]; symm
  apply Finset.sum_nbij' (fun r => m - c * r) (fun n => (m - n) / c)
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr ⊢
    obtain ⟨⟨hr1, hrN⟩, hne⟩ := hr
    unfold fm at hne
    split_ifs at hne with hcd
    · obtain ⟨h1, h2⟩ := hcd
      refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
      · have : ((m - c * r : ℕ) : ℝ) ≤ x := by push_cast [h2.le] at h1 ⊢; linarith
        exact Nat.le_floor this
      · have h3 : m - c * r + c * r = m := Nat.sub_add_cancel h2.le
        have : (m - c * r) % c = m % c := by
          conv_rhs => rw [← h3]
          rw [Nat.add_mul_mod_self_left]
        exact this
      · rw [wt_sub m c r hc h2, mul_comm]; exact hne
    · exact absurd (mul_zero _) hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨⟨hn1, hnx⟩, hmod⟩, hne⟩ := hn
    have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) hfx
    have hlt : n < m := by omega
    have hdvd : c ∣ m - n := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    obtain ⟨r, hr⟩ := hdvd
    have hrv : (m - n) / c = r := by rw [hr]; exact Nat.mul_div_cancel_left r (by omega)
    rw [hrv]
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h, mul_zero] at hr; omega
      · exact h
    have hcr : c * r = m - n := hr.symm
    have hcrm : c * r < m := by omega
    refine ⟨⟨hr1, ?_⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le hc]
      have : c * r ≤ m := by omega
      linarith [Nat.mul_comm r c]
    · unfold fm
      have hsubR : ((c * r : ℕ) : ℝ) = (m : ℝ) - n := by rw [hcr]; push_cast [hlt.le]; ring
      rw [if_pos ⟨by rw [hsubR]; linarith, hcrm⟩]
      have hn' : m - c * r = n := by omega
      have := wt_sub m c r hc hcrm
      rw [hn'] at this
      rw [hn', ← this, mul_comm]; exact hne
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr
    obtain ⟨_, hne⟩ := hr
    unfold fm at hne
    split_ifs at hne with hcd
    · have h2 := hcd.2
      rw [Nat.sub_sub_self h2.le]; exact Nat.mul_div_cancel_left r (by omega)
    · exact absurd (mul_zero _) hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnx⟩, hmod⟩, _⟩ := hn
    have hlt : n < m := by omega
    have hdvd : c ∣ m - n := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    rw [Nat.mul_div_cancel' hdvd]; omega
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr
    obtain ⟨_, hne⟩ := hr
    unfold fm at hne ⊢
    split_ifs at hne with hcd
    · rw [if_pos hcd, wt_sub m c r hc hcd.2]; ring
    · exact absurd (mul_zero _) hne
theorem abs_inner_S1_le (x Q : ℝ) (hx : 1 ≤ x) (m c : ℕ) (hc : 1 ≤ c) (hcx : (c : ℝ) ≤ x)
    (hm : m ∈ mRange x) (C : ℝ)
    (hA : ∀ t : ℕ, 1 ≤ t → t ≤ ⌊x⌋₊ → |apSum (DeltaQ Q) (t : ℝ) c m| ≤ C) :
    |∑ r ∈ Icc 1 (⌊3 * x⌋₊ / c), Real.log r * fm x Q m (c * r)| ≤ C * Real.log (3 * x) := by
  have hm' := hm
  simp only [mRange, mem_filter, mem_Icc] at hm'
  obtain ⟨⟨hm1, hm3⟩, hm2⟩ := hm'
  have hx0 : 0 < x := by linarith
  have hfx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hM : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfxm : ⌊x⌋₊ < m := by
    have : (⌊x⌋₊ : ℝ) < m := by linarith
    exact_mod_cast this
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (Nat.floor_le (by linarith))
  rw [inner_S1_eq x Q hx m c hc hm]
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hA 1 le_rfl hM)
  have hab := abel_antitone (aC Q c m) (wt m c) C ⌊x⌋₊ hM
    (fun t ht htM => by rw [sum_aC_eq]; exact hA t ht htM)
    (fun n hn hnM => by
      unfold wt
      have hn1 : ((n + 1 : ℕ) : ℝ) < m := by
        have : n + 1 < m := by omega
        exact_mod_cast this
      apply Real.log_le_log
      · apply div_pos _ hcR; linarith
      · apply div_le_div_of_nonneg_right _ hcR.le; push_cast; linarith)
    (by
      unfold wt
      apply Real.log_nonneg
      rw [le_div_iff₀ hcR]; linarith)
  refine hab.trans (mul_le_mul_of_nonneg_left ?_ hC)
  unfold wt
  have hm2R : (2 : ℝ) < m := by linarith
  apply Real.log_le_log
  · apply div_pos _ hcR; push_cast; linarith
  · calc ((m : ℝ) - ((1 : ℕ) : ℝ)) / c ≤ ((m : ℝ) - ((1 : ℕ) : ℝ)) / 1 :=
          div_le_div_of_nonneg_left (by push_cast; linarith) one_pos (by exact_mod_cast hc)
      _ ≤ 3 * x := by push_cast; linarith
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Elementary
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt
open scoped Classical
theorem sum_inv_le_harmonic (S : Finset ℕ) (hS : ∀ s ∈ S, 1 ≤ s) :
    ∑ s ∈ S, (s : ℝ)⁻¹ ≤ ∑ j ∈ Icc 1 S.card, (j : ℝ)⁻¹ := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ih' := ih (fun t ht => hS t (mem_insert_of_mem ht))
    have ha1 : 1 ≤ a := hS a (mem_insert_self a s)
    have hsub : s ⊆ Icc 1 (a - 1) := by
      intro t ht
      have := hS t (mem_insert_of_mem ht)
      have := hlt t ht
      simp only [mem_Icc]; omega
    have hcard : s.card + 1 ≤ a := by
      have := card_le_card hsub
      simp at this; omega
    rw [sum_insert ha, card_insert_of_notMem ha, sum_Icc_succ_top (by omega)]
    have : (a : ℝ)⁻¹ ≤ ((s.card + 1 : ℕ) : ℝ)⁻¹ := by
      apply inv_anti₀ (by positivity); exact_mod_cast hcard
    linarith
theorem sum_inv_Icc_le_log (n : ℕ) : ∑ j ∈ Icc 1 n, (j : ℝ)⁻¹ ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  simpa [harmonic_eq_sum_Icc] using this
theorem card_primeFactors_mul_log_two_le (k : ℕ) (hk : 1 ≤ k) :
    (k.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log k := by
  have h1 : 2 ^ k.primeFactors.card ≤ ∏ p ∈ k.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ k.primeFactors, p ≤ k := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd k)
  have h3 : ((2 : ℕ) : ℝ) ^ k.primeFactors.card ≤ (k : ℝ) := by exact_mod_cast h1.trans h2
  have := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at this
  simpa using this
theorem div_totient_le (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) / (Nat.totient k : ℝ) ≤ Real.exp 1 * (1 + k.primeFactors.card) := by
  have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hP : ∀ p ∈ k.primeFactors, (2 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have key := Nat.totient_mul_prod_primeFactors k
  have keyR : (Nat.totient k : ℝ) * ∏ p ∈ k.primeFactors, (p : ℝ) =
      (k : ℝ) * ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) key
    push_cast at this
    rw [this]
    congr 1
    apply prod_congr rfl
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_le
    push_cast [this]; ring
  have hpos : (0 : ℝ) < ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) :=
    prod_pos (fun p hp => by linarith [hP p hp])
  have hratio : (k : ℝ) / (Nat.totient k : ℝ) = ∏ p ∈ k.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [prod_div_distrib, div_eq_div_iff hφ.ne' hpos.ne']
    linarith [keyR]
  rw [hratio]
  have hexp : ∏ p ∈ k.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp (∑ p ∈ k.primeFactors, ((p : ℝ) - 1)⁻¹) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp; have := hP p hp; apply div_nonneg <;> linarith
    · intro p hp
      have h2 := hP p hp
      have : (p : ℝ) / ((p : ℝ) - 1) = ((p : ℝ) - 1)⁻¹ + 1 := by
        have hne : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [this]; exact Real.add_one_le_exp _
  have hsum : ∑ p ∈ k.primeFactors, ((p : ℝ) - 1)⁻¹ ≤ 1 + Real.log k.primeFactors.card := by
    have hinj : Set.InjOn (fun p : ℕ => p - 1) (k.primeFactors : Set ℕ) := by
      intro a ha b hb hab
      have := (Nat.prime_of_mem_primeFactors ha).one_le
      have := (Nat.prime_of_mem_primeFactors hb).one_le
      simp at hab; omega
    have e1 : ∑ p ∈ k.primeFactors, ((p : ℝ) - 1)⁻¹ =
        ∑ s ∈ k.primeFactors.image (fun p : ℕ => p - 1), (s : ℝ)⁻¹ := by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).one_le
      push_cast [this]; ring
    rw [e1]
    have h1 := sum_inv_le_harmonic (k.primeFactors.image (fun p : ℕ => p - 1)) (by
      intro s hs
      simp only [mem_image] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega)
    rw [card_image_of_injOn hinj] at h1
    exact h1.trans (sum_inv_Icc_le_log _)
  calc _ ≤ _ := hexp
    _ ≤ Real.exp (1 + Real.log k.primeFactors.card) := Real.exp_le_exp.mpr hsum
    _ ≤ Real.exp 1 * (1 + k.primeFactors.card) := by
      rw [Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
      rcases Nat.eq_zero_or_pos k.primeFactors.card with h | h
      · simp [h]
      · rw [Real.exp_log (by exact_mod_cast h)]; linarith
theorem sum_divisors_div_le (N : ℕ) :
    ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) / k ≤ (∑ a ∈ Icc 1 N, (a : ℝ)⁻¹) ^ 2 := by
  have e1 : ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) / k =
      ∑ k ∈ Icc 1 N, ∑ a ∈ k.divisors, (k : ℝ)⁻¹ := by
    apply sum_congr rfl; intro k _; rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [e1, Finset.sum_comm' (t' := Icc 1 N) (s' := fun a => (Icc 1 N).filter (a ∣ ·))]
  · rw [sq, sum_mul]
    apply sum_le_sum
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    rw [mul_sum]
    have hsub : (Icc 1 N).filter (a ∣ ·) ⊆ (Icc 1 N).image (a * ·) := by
      intro k hk
      simp only [mem_filter, mem_Icc] at hk
      obtain ⟨⟨hk1, hkN⟩, b, rfl⟩ := hk
      simp only [mem_image, mem_Icc]
      refine ⟨b, ⟨?_, ?_⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos b with h | h
        · subst h; simp at hk1
        · exact h
      · exact le_trans (Nat.le_mul_of_pos_left b (by omega)) hkN
    calc ∑ k ∈ (Icc 1 N).filter (a ∣ ·), (k : ℝ)⁻¹
        ≤ ∑ k ∈ (Icc 1 N).image (a * ·), (k : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ b ∈ Icc 1 N, ((a * b : ℕ) : ℝ)⁻¹ := by
          rw [sum_image]; intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
      _ = ∑ b ∈ Icc 1 N, (a : ℝ)⁻¹ * (b : ℝ)⁻¹ := by
          apply sum_congr rfl; intro b _; push_cast; rw [mul_inv]
  · intro k a
    simp only [mem_Icc, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have := Nat.le_of_dvd (by omega) h3
      have : 1 ≤ a := Nat.pos_of_dvd_of_pos h3 (by omega)
      exact ⟨⟨⟨h1, h2⟩, h3⟩, by omega, by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      exact ⟨⟨h1, h2⟩, h3, by omega⟩
theorem sum_divisors_div_le_log (N : ℕ) :
    ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) / k ≤ (1 + Real.log N) ^ 2 := by
  refine (sum_divisors_div_le N).trans ?_
  have h0 : 0 ≤ ∑ a ∈ Icc 1 N, (a : ℝ)⁻¹ := sum_nonneg (fun _ _ => by positivity)
  exact pow_le_pow_left₀ h0 (sum_inv_Icc_le_log N) 2
theorem card_residue_le (N k r : ℕ) (hk : 1 ≤ k) :
    ((Icc 1 N).filter (fun n => n % k = r)).card ≤ N / k + 1 := by
  have : ((Icc 1 N).filter (fun n => n % k = r)).card ≤ (range (N / k + 1)).card := by
    apply card_le_card_of_injOn (fun n => n / k)
    · intro n hn
      simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hn
      simp only [coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
    · intro n hn m hm h
      simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hn hm
      simp only at h
      rw [← Nat.div_add_mod n k, ← Nat.div_add_mod m k, h, hn.2, hm.2]
  simpa using this
theorem psi_nonneg (x : ℝ) (k l : ℕ) : 0 ≤ psi x k l :=
  sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
theorem psi_le (x : ℝ) (hx : 1 ≤ x) (k l : ℕ) (hk : 1 ≤ k) :
    psi x k l ≤ Real.log x * (x / k + 1) := by
  unfold psi
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  calc _ ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), Real.log x := by
        apply sum_le_sum
        intro n hn
        simp only [mem_filter, mem_Icc] at hn
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        apply Real.log_le_log (by exact_mod_cast hn.1.1)
        exact (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le (by linarith))
    _ = ((Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k)).card * Real.log x := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ((⌊x⌋₊ / k : ℕ) + 1 : ℝ) * Real.log x := by
        apply mul_le_mul_of_nonneg_right _ hL
        exact_mod_cast card_residue_le _ _ _ hk
    _ ≤ (x / k + 1) * Real.log x := by
        apply mul_le_mul_of_nonneg_right _ hL
        have h1 : ((⌊x⌋₊ / k : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / k := Nat.cast_div_le
        have h2 : (⌊x⌋₊ : ℝ) / k ≤ x / k :=
          div_le_div_of_nonneg_right (Nat.floor_le (by linarith)) (by positivity)
        linarith
    _ = _ := by ring
def Mpt : ℝ := 2 + Real.exp 1 * (1 + 1 / Real.log 2)
theorem Mpt_pos : 0 < Mpt := by unfold Mpt; have := Real.log_pos one_lt_two; positivity
theorem abs_err_le (x : ℝ) (hL : 1 ≤ Real.log x) (k l : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x) :
    |psi x k l - x / (Nat.totient k : ℝ)| ≤ Mpt * x * Real.log x / k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx1 : 1 ≤ x := hk1.trans hkx
  have hkpos : (0 : ℝ) < k := by linarith
  have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hl2 := Real.log_pos one_lt_two
  set L := Real.log x with hLdef
  have hψ0 := psi_nonneg x k l
  have hψ := psi_le x hx1 k l hk
  have hxk : 1 ≤ x / k := by rw [le_div_iff₀ hkpos]; linarith
  have hω : (k.primeFactors.card : ℝ) ≤ L / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    refine (card_primeFactors_mul_log_two_le k hk).trans ?_
    exact Real.log_le_log hkpos hkx
  have hdt := div_totient_le k hk
  have hxφ : x / (Nat.totient k : ℝ) = (x / k) * ((k : ℝ) / Nat.totient k) := by
    field_simp
  have hxφ_le : x / (Nat.totient k : ℝ) ≤ (x / k) * (Real.exp 1 * (L + L / Real.log 2)) := by
    rw [hxφ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hdt.trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 1).le
    linarith
  have habs : |psi x k l - x / (Nat.totient k : ℝ)| ≤ psi x k l + x / (Nat.totient k : ℝ) := by
    rw [abs_le]; constructor <;> nlinarith [div_nonneg (by linarith : (0:ℝ) ≤ x) hφ.le]
  have hψ2 : psi x k l ≤ 2 * L * (x / k) := by nlinarith
  calc _ ≤ _ := habs
    _ ≤ 2 * L * (x / k) + (x / k) * (Real.exp 1 * (L + L / Real.log 2)) := add_le_add hψ2 hxφ_le
    _ = Mpt * x * L / k := by unfold Mpt; field_simp
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Lemma2
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset Filter
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def DivMoment2 : Prop :=
  ∃ c : ℝ, ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 ≤ c * N * (1 + Real.log N) ^ 3
def DivMoment3 : Prop :=
  ∃ c : ℝ, ∀ N : ℕ, 1 ≤ N →
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 3 ≤ c * N * (1 + Real.log N) ^ 7
theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]; exact Finset.card_mul_le
theorem sum_card_divisors_divisors_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ a ∈ m.divisors, (a.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) ^ 2 := by
  calc ∑ a ∈ m.divisors, (a.divisors.card : ℝ) ≤ ∑ a ∈ m.divisors, (m.divisors.card : ℝ) := by
        apply sum_le_sum
        intro a ha
        have hdvd := Nat.dvd_of_mem_divisors ha
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega) hdvd)
    _ = _ := by rw [sum_const, nsmul_eq_mul, sq]
theorem sum_gcd_divisors_div_le (m N : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Icc 1 N, (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ) / t ≤
      (m.divisors.card : ℝ) ^ 2 * (1 + Real.log N) ^ 2 := by
  have hg : ∀ t ∈ Icc 1 N, (Nat.gcd t m : ℝ) ≤ ∑ a ∈ m.divisors.filter (· ∣ t), (a : ℝ) := by
    intro t ht
    have hmem : Nat.gcd t m ∈ m.divisors.filter (· ∣ t) := by
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right t m, by omega⟩, Nat.gcd_dvd_left t m⟩
    exact single_le_sum (f := fun a : ℕ => (a : ℝ)) (fun _ _ => by positivity) hmem
  have hD : 0 ≤ ∑ b ∈ Icc 1 N, (b.divisors.card : ℝ) / b :=
    sum_nonneg (fun _ _ => by positivity)
  calc ∑ t ∈ Icc 1 N, (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ) / t
      ≤ ∑ t ∈ Icc 1 N, (∑ a ∈ m.divisors.filter (· ∣ t), (a : ℝ)) * (t.divisors.card : ℝ) / t := by
        apply sum_le_sum; intro t ht
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (hg t ht) (by positivity)
    _ = ∑ a ∈ m.divisors, ∑ t ∈ (Icc 1 N).filter (a ∣ ·), (a : ℝ) * (t.divisors.card : ℝ) / t := by
        simp_rw [sum_mul, sum_div]
        rw [Finset.sum_comm' (t' := m.divisors) (s' := fun a => (Icc 1 N).filter (a ∣ ·))]
        intro t a
        simp only [mem_filter]
        tauto
    _ ≤ ∑ a ∈ m.divisors, (a.divisors.card : ℝ) * ∑ b ∈ Icc 1 N, (b.divisors.card : ℝ) / b := by
        apply sum_le_sum; intro a ha
        have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
        have hsub : (Icc 1 N).filter (a ∣ ·) ⊆ (Icc 1 N).image (a * ·) := by
          intro k hk
          simp only [mem_filter, mem_Icc] at hk
          obtain ⟨⟨hk1, hkN⟩, b, rfl⟩ := hk
          simp only [mem_image, mem_Icc]
          refine ⟨b, ⟨?_, ?_⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos b with h | h
            · subst h; simp at hk1
            · exact h
          · exact le_trans (Nat.le_mul_of_pos_left b (by omega)) hkN
        calc ∑ t ∈ (Icc 1 N).filter (a ∣ ·), (a : ℝ) * (t.divisors.card : ℝ) / t
            ≤ ∑ t ∈ (Icc 1 N).image (a * ·), (a : ℝ) * (t.divisors.card : ℝ) / t :=
              sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ b ∈ Icc 1 N, (a : ℝ) * ((a * b).divisors.card : ℝ) / ((a * b : ℕ) : ℝ) := by
              rw [sum_image]; intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
          _ ≤ ∑ b ∈ Icc 1 N, (a.divisors.card : ℝ) * ((b.divisors.card : ℝ) / b) := by
              apply sum_le_sum; intro b hb
              have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
              have hd : ((a * b).divisors.card : ℝ) ≤ (a.divisors.card : ℝ) * b.divisors.card := by
                exact_mod_cast card_divisors_mul_le a b
              have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
              have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
              push_cast
              rw [show (a : ℝ) * ((a * b).divisors.card : ℝ) / (a * b) =
                ((a * b).divisors.card : ℝ) / b by field_simp]
              rw [mul_div_assoc']
              exact div_le_div_of_nonneg_right hd hb0.le
          _ = _ := by rw [mul_sum]
    _ = (∑ a ∈ m.divisors, (a.divisors.card : ℝ)) * ∑ b ∈ Icc 1 N, (b.divisors.card : ℝ) / b := by
        rw [sum_mul]
    _ ≤ (m.divisors.card : ℝ) ^ 2 * (1 + Real.log N) ^ 2 :=
        mul_le_mul (sum_card_divisors_divisors_le m hm) (sum_divisors_div_le_log N) hD
          (by positivity)
theorem log_sq_le (y : ℝ) (hy : 1 ≤ y) : Real.log y ^ 2 ≤ 4 * y := by
  have hy0 : 0 < y := by linarith
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy0
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [← Real.log_rpow hs, show ((Real.sqrt y) ^ (2 : ℝ)) = y by
      rw [Real.rpow_two, Real.sq_sqrt hy0.le]]
  have h0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h3 : Real.log y ≤ 2 * Real.sqrt y := by linarith
  calc Real.log y ^ 2 ≤ (2 * Real.sqrt y) ^ 2 := pow_le_pow_left₀ h0 h3 2
    _ = 4 * y := by rw [mul_pow, Real.sq_sqrt hy0.le]; ring
def resSum (f : ℕ → ℝ) (N k r : ℕ) : ℝ := ∑ n ∈ (Icc 1 N).filter (fun n => n % k = r), f n
theorem sum_Icc_mod_eq (k : ℕ) (hk : 1 ≤ k) (F : ℕ → ℝ) :
    ∑ l ∈ Icc 1 k, F (l % k) = ∑ r ∈ range k, F r := by
  apply Finset.sum_nbij' (fun l => l % k) (fun r => if r = 0 then k else r)
  · intro l _; simp only [mem_range]; exact Nat.mod_lt _ (by omega)
  · intro r hr
    simp only [mem_range] at hr
    simp only [mem_Icc]
    split_ifs with h <;> omega
  · intro l hl
    simp only [mem_Icc] at hl
    split_ifs with h
    · rcases lt_or_eq_of_le hl.2 with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at h; omega
      · exact h'.symm
    · rcases lt_or_eq_of_le hl.2 with h' | h'
      · exact Nat.mod_eq_of_lt h'
      · subst h'; simp at h
  · intro r hr
    simp only [mem_range] at hr
    split_ifs with h
    · subst h; simp
    · exact Nat.mod_eq_of_lt hr
  · intro l _; rfl
theorem delta1_eq (x : ℝ) (k : ℕ) (Q : ℝ) (hk : 1 ≤ k) :
    delta1 x k Q = ∑ r ∈ range k, |resSum (DeltaQ Q) ⌊x⌋₊ k r| := by
  unfold delta1 apSum
  exact sum_Icc_mod_eq k hk (fun r => |resSum (DeltaQ Q) ⌊x⌋₊ k r|)
theorem resSum_split (f : ℕ → ℝ) (N k j r : ℕ) (hk : 1 ≤ k) (hj : 1 ≤ j) :
    resSum f N k r =
      ∑ s ∈ (range (k * j)).filter (fun s => s % k = r), resSum f N (k * j) s := by
  unfold resSum
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Icc 1 N).filter (fun n => n % k = r))
    (t := (range (k * j)).filter (fun s => s % k = r)) (g := fun n => n % (k * j))]
  · apply sum_congr rfl
    intro s hs
    simp only [mem_filter, mem_range] at hs
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      rw [← Nat.mod_mul_right_mod n k j, h3, hs.2]
  · intro n hn
    simp only [mem_filter] at hn
    simp only [mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    rw [Nat.mod_mul_right_mod, hn.2]
theorem delta1_le_mul (x : ℝ) (k j : ℕ) (Q : ℝ) (hk : 1 ≤ k) (hj : 1 ≤ j) :
    delta1 x k Q ≤ delta1 x (k * j) Q := by
  rw [delta1_eq x k Q hk, delta1_eq x (k * j) Q (Nat.one_le_iff_ne_zero.mpr (by positivity))]
  calc ∑ r ∈ range k, |resSum (DeltaQ Q) ⌊x⌋₊ k r|
      ≤ ∑ r ∈ range k, ∑ s ∈ (range (k * j)).filter (fun s => s % k = r),
          |resSum (DeltaQ Q) ⌊x⌋₊ (k * j) s| := by
        apply sum_le_sum; intro r _
        rw [resSum_split _ _ k j r hk hj]
        exact abs_sum_le_sum_abs _ _
    _ = _ := by
        apply Finset.sum_fiberwise_of_maps_to
        intro s _; simp only [mem_range]; exact Nat.mod_lt _ (by omega)
theorem delta1_nonneg (x : ℝ) (k : ℕ) (Q : ℝ) : 0 ≤ delta1 x k Q :=
  sum_nonneg (fun _ _ => abs_nonneg _)
theorem avg_one (x Q : ℝ) (M k : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M) :
    delta1 x k Q / k ≤ (2 / M) * ∑ h ∈ (Ioc M (2 * M)).filter (k ∣ ·), delta1 x h Q := by
  set q := M / k with hq
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff (by omega)).mpr hkM
  have hlt : M < k * (q + 1) := by
    have := Nat.lt_mul_div_succ M (show 0 < k by omega); rw [hq]; linarith
  have hkq : k * q ≤ M := Nat.mul_div_le M k
  have h2 : M ≤ 2 * (k * q) := by nlinarith
  have hsub : (Icc 1 q).image (fun i => k * (q + i)) ⊆ (Ioc M (2 * M)).filter (k ∣ ·) := by
    intro h hh
    simp only [mem_image, mem_Icc] at hh
    obtain ⟨i, ⟨hi1, hiq⟩, rfl⟩ := hh
    simp only [mem_filter, mem_Ioc]
    refine ⟨⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · calc M < k * (q + 1) := hlt
        _ ≤ k * (q + i) := Nat.mul_le_mul_left _ (by omega)
    · calc k * (q + i) ≤ k * (q + q) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (k * q) := by ring
        _ ≤ 2 * M := by omega
  have hinj : Set.InjOn (fun i => k * (q + i)) (Icc 1 q : Set ℕ) := by
    intro a _ b _ hab
    have := Nat.eq_of_mul_eq_mul_left (show 0 < k by omega) hab
    omega
  have hsum : (q : ℝ) * delta1 x k Q ≤
      ∑ h ∈ (Ioc M (2 * M)).filter (k ∣ ·), delta1 x h Q := by
    calc (q : ℝ) * delta1 x k Q = ∑ i ∈ Icc 1 q, delta1 x k Q := by
          rw [sum_const, nsmul_eq_mul]; simp
      _ ≤ ∑ i ∈ Icc 1 q, delta1 x (k * (q + i)) Q := by
          apply sum_le_sum; intro i hi
          exact delta1_le_mul x k (q + i) Q hk (by omega)
      _ = ∑ h ∈ (Icc 1 q).image (fun i => k * (q + i)), delta1 x h Q := by
          rw [sum_image hinj]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => delta1_nonneg _ _ _)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h2R : (M : ℝ) ≤ 2 * (k * q) := by exact_mod_cast h2
  have hd := delta1_nonneg x k Q
  rw [div_le_iff₀ hkR]
  calc delta1 x k Q = (2 / M) * (M / 2 * delta1 x k Q) := by field_simp
    _ ≤ (2 / M) * ((k * q) * delta1 x k Q) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hd; linarith
    _ ≤ (2 / M) * ((∑ h ∈ (Ioc M (2 * M)).filter (k ∣ ·), delta1 x h Q) * k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = _ := by ring
theorem sum_avg (x Q : ℝ) (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Icc 1 M, delta1 x k Q / k ≤
      (2 / M) * ∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) * delta1 x h Q := by
  calc ∑ k ∈ Icc 1 M, delta1 x k Q / k
      ≤ ∑ k ∈ Icc 1 M, (2 / M) * ∑ h ∈ (Ioc M (2 * M)).filter (k ∣ ·), delta1 x h Q := by
        apply sum_le_sum; intro k hk
        exact avg_one x Q M k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    _ = (2 / M) * ∑ h ∈ Ioc M (2 * M), ∑ k ∈ (Icc 1 M).filter (· ∣ h), delta1 x h Q := by
        rw [← mul_sum]; congr 1
        rw [Finset.sum_comm' (t' := Ioc M (2 * M)) (s' := fun h => (Icc 1 M).filter (· ∣ h))]
        intro k h; simp only [mem_filter]; tauto
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum; intro h hh
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (delta1_nonneg _ _ _)
        have hh0 : h ≠ 0 := by simp only [mem_Ioc] at hh; omega
        exact_mod_cast card_le_card (fun k hk => by
          simp only [mem_filter, mem_Icc] at hk
          exact Nat.mem_divisors.mpr ⟨hk.2, hh0⟩)
def delta2 (f : ℕ → ℝ) (N h : ℕ) : ℝ := ∑ r ∈ range h, (resSum f N h r) ^ 2
theorem delta1_sq_le (x : ℝ) (h : ℕ) (Q : ℝ) (hh : 1 ≤ h) :
    delta1 x h Q ^ 2 ≤ h * delta2 (DeltaQ Q) ⌊x⌋₊ h := by
  rw [delta1_eq x h Q hh]
  unfold delta2
  have := sq_sum_le_card_mul_sum_sq (s := range h) (f := fun r => |resSum (DeltaQ Q) ⌊x⌋₊ h r|)
  simpa [sq_abs] using this
theorem delta2_nonneg (f : ℕ → ℝ) (N h : ℕ) : 0 ≤ delta2 f N h :=
  sum_nonneg (fun _ _ => sq_nonneg _)
theorem cauchy_main (x Q : ℝ) (M : ℕ) (hM : 1 ≤ M) (W : ℝ)
    (hW : ∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) ^ 2 ≤ W) :
    (∑ k ∈ Icc 1 M, delta1 x k Q / k) ^ 2 ≤
      (4 / (M : ℝ) ^ 2) * W * (2 * M * ∑ h ∈ Ioc M (2 * M), delta2 (DeltaQ Q) ⌊x⌋₊ h) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  set T := ∑ k ∈ Icc 1 M, delta1 x k Q / k
  set U := ∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) * delta1 x h Q
  have hT0 : 0 ≤ T := sum_nonneg (fun k _ => div_nonneg (delta1_nonneg _ _ _) (by positivity))
  have hTU : T ≤ (2 / M) * U := sum_avg x Q M hM
  have hU2 : U ^ 2 ≤ (∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) ^ 2) *
      ∑ h ∈ Ioc M (2 * M), delta1 x h Q ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
  have hd1 : ∑ h ∈ Ioc M (2 * M), delta1 x h Q ^ 2 ≤
      2 * M * ∑ h ∈ Ioc M (2 * M), delta2 (DeltaQ Q) ⌊x⌋₊ h := by
    rw [mul_sum]; apply sum_le_sum; intro h hh
    simp only [mem_Ioc] at hh
    refine (delta1_sq_le x h Q (by omega)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (delta2_nonneg _ _ _)
    exact_mod_cast hh.2
  have hS0 : 0 ≤ ∑ h ∈ Ioc M (2 * M), delta1 x h Q ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have hW0 : 0 ≤ W := le_trans (sum_nonneg (fun _ _ => sq_nonneg _)) hW
  calc T ^ 2 ≤ ((2 / M) * U) ^ 2 := pow_le_pow_left₀ hT0 hTU 2
    _ = (4 / (M : ℝ) ^ 2) * U ^ 2 := by ring
    _ ≤ (4 / (M : ℝ) ^ 2) * ((∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) ^ 2) *
          ∑ h ∈ Ioc M (2 * M), delta1 x h Q ^ 2) :=
        mul_le_mul_of_nonneg_left hU2 (by positivity)
    _ ≤ (4 / (M : ℝ) ^ 2) * (W * (2 * M * ∑ h ∈ Ioc M (2 * M), delta2 (DeltaQ Q) ⌊x⌋₊ h)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hW hd1 hS0 hW0
    _ = _ := by ring
def up (f : ℕ → ℝ) (N h m : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => m < n ∧ n % h = m % h), f n
theorem delta2_expand (f : ℕ → ℝ) (N h : ℕ) (hh : 1 ≤ h) :
    delta2 f N h = ∑ m ∈ Icc 1 N, f m ^ 2 + 2 * ∑ m ∈ Icc 1 N, f m * up f N h m := by
  unfold delta2
  have e1 : ∑ r ∈ range h, (resSum f N h r) ^ 2 =
      ∑ m ∈ Icc 1 N, f m * ∑ n ∈ (Icc 1 N).filter (fun n => n % h = m % h), f n := by
    have : ∀ r ∈ range h, (resSum f N h r) ^ 2 =
        ∑ m ∈ (Icc 1 N).filter (fun m => m % h = r),
          f m * ∑ n ∈ (Icc 1 N).filter (fun n => n % h = m % h), f n := by
      intro r _
      rw [sq]
      unfold resSum
      rw [sum_mul]
      apply sum_congr rfl
      intro m hm
      simp only [mem_filter] at hm
      rw [hm.2]
    rw [sum_congr rfl this]
    apply Finset.sum_fiberwise_of_maps_to (g := fun m => m % h)
    intro m _; simp only [mem_range]; exact Nat.mod_lt _ (by omega)
  rw [e1]
  have e2 : ∀ m ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (fun n => n % h = m % h), f n =
      f m + up f N h m + ∑ n ∈ (Icc 1 N).filter (fun n => n < m ∧ n % h = m % h), f n := by
    intro m hm
    have hsplit : (Icc 1 N).filter (fun n => n % h = m % h) =
        {m} ∪ ((Icc 1 N).filter (fun n => m < n ∧ n % h = m % h) ∪
          (Icc 1 N).filter (fun n => n < m ∧ n % h = m % h)) := by
      ext n; simp only [mem_filter, mem_union, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_trichotomy n m with h3 | h3 | h3
        · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
        · exact Or.inl h3
        · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)
      · rintro (h3 | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩)
        · subst h3; exact ⟨hm, rfl⟩
        · exact ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
    rw [hsplit, sum_union, sum_union, sum_singleton, up]
    · ring
    · rw [disjoint_filter]; intro n _ h1 h2; omega
    · rw [disjoint_singleton_left]
      simp only [mem_union, mem_filter, not_or, not_and]
      exact ⟨fun _ h => absurd h (lt_irrefl m), fun _ h => absurd h (lt_irrefl m)⟩
  rw [sum_congr rfl (fun m hm => by rw [e2 m hm])]
  simp_rw [mul_add, sum_add_distrib]
  have e3 : ∑ m ∈ Icc 1 N, f m * ∑ n ∈ (Icc 1 N).filter (fun n => n < m ∧ n % h = m % h), f n =
      ∑ m ∈ Icc 1 N, f m * up f N h m := by
    simp_rw [mul_sum, up, mul_sum]
    rw [Finset.sum_comm' (t' := Icc 1 N)
      (s' := fun n => (Icc 1 N).filter (fun m => n < m ∧ m % h = n % h))]
    · apply sum_congr rfl; intro n _; apply sum_congr rfl; intro m _; ring
    · intro m n
      simp only [mem_filter]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h3, h4.symm⟩, h2⟩
      · rintro ⟨⟨h1, h3, h4⟩, h2⟩; exact ⟨h1, h2, h3, h4.symm⟩
  rw [e3]
  simp_rw [sq]
  ring
def inner (f : ℕ → ℝ) (N M m t : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => m + M * t < n ∧ n ≤ m + 2 * M * t ∧ n % t = m % t), f n
theorem mod_eq_iff_dvd_sub {m n h : ℕ} (hmn : m < n) : n % h = m % h ↔ h ∣ n - m := by
  rw [eq_comm]; exact Nat.modEq_iff_dvd' hmn.le
theorem sum_up_eq (f : ℕ → ℝ) (N M m : ℕ) :
    ∑ h ∈ Ioc M (2 * M), up f N h m = ∑ t ∈ Icc 1 N, inner f N M m t := by
  unfold up inner
  rw [Finset.sum_comm' (t' := (Icc 1 N).filter (fun n => m < n))
      (s' := fun n => (Ioc M (2 * M)).filter (fun h => n % h = m % h))]
  rw [Finset.sum_comm' (s := Icc 1 N) (t' := (Icc 1 N).filter (fun n => m < n))
      (s' := fun n => (Icc 1 N).filter
        (fun t => m + M * t < n ∧ n ≤ m + 2 * M * t ∧ n % t = m % t))]
  · apply sum_congr rfl
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    rw [sum_const, sum_const]
    congr 1
    apply Finset.card_nbij' (fun h => (n - m) / h) (fun t => (n - m) / t)
    · intro h hh
      simp only [mem_coe, mem_filter, mem_Ioc] at hh
      obtain ⟨⟨hM, h2M⟩, hmod⟩ := hh
      have hd := (mod_eq_iff_dvd_sub hn.2).mp hmod
      obtain ⟨t, ht⟩ := hd
      have hpos : 0 < h := by omega
      have htv : (n - m) / h = t := by rw [ht]; exact Nat.mul_div_cancel_left t hpos
      simp only [mem_coe, mem_filter, mem_Icc]
      rw [htv]
      have ht1 : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · subst h0; omega
        · exact h0
      have hlt : t ≤ n - m := by rw [ht]; exact Nat.le_mul_of_pos_left t hpos
      refine ⟨⟨ht1, by omega⟩, ?_, ?_, ?_⟩
      · have : M * t < h * t := Nat.mul_lt_mul_of_pos_right hM ht1
        omega
      · have : h * t ≤ 2 * M * t := Nat.mul_le_mul_right t h2M
        omega
      · exact (mod_eq_iff_dvd_sub hn.2).mpr ⟨h, by rw [ht]; ring⟩
    · intro t ht
      simp only [mem_coe, mem_filter, mem_Icc] at ht
      obtain ⟨⟨ht1, _⟩, hlo, hhi, hmod⟩ := ht
      have hmn : m < n := by omega
      have hd := (mod_eq_iff_dvd_sub hmn).mp hmod
      obtain ⟨h, hh⟩ := hd
      have htv : (n - m) / t = h := by rw [hh]; exact Nat.mul_div_cancel_left h (by omega)
      simp only [mem_coe, mem_filter, mem_Ioc]
      rw [htv]
      refine ⟨⟨?_, ?_⟩, (mod_eq_iff_dvd_sub hmn).mpr ⟨t, by rw [hh]; ring⟩⟩
      · by_contra hc
        have : t * h ≤ t * M := Nat.mul_le_mul_left t (by omega)
        have : M * t = t * M := Nat.mul_comm M t
        omega
      · by_contra hc
        have : t * (2 * M) < t * h := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        have : 2 * M * t = t * (2 * M) := by ring
        omega
    · intro h hh
      simp only [mem_coe, mem_filter, mem_Ioc] at hh
      have hd := (mod_eq_iff_dvd_sub hn.2).mp hh.2
      exact Nat.div_div_self hd (by omega)
    · intro t ht
      simp only [mem_coe, mem_filter, mem_Icc] at ht
      obtain ⟨⟨ht1, _⟩, hlo, hhi, hmod⟩ := ht
      have hmn : m < n := by omega
      exact Nat.div_div_self ((mod_eq_iff_dvd_sub hmn).mp hmod) (by omega)
  · intro t n
    simp only [mem_filter, mem_Icc]
    omega
  · intro h n
    simp only [mem_filter, mem_Ioc, mem_Icc]
    omega
theorem inner_eq (f : ℕ → ℝ) (N M m t : ℕ) :
    inner f N M m t =
      resSum f (min (m + 2 * M * t) N) t (m % t) - resSum f (min (m + M * t) N) t (m % t) := by
  unfold inner resSum
  have h2 : 2 * M * t = M * t + M * t := by ring
  rw [h2]
  rw [eq_sub_iff_add_eq]
  rw [← sum_filter_add_sum_filter_not ((Icc 1 (min (m + (M * t + M * t)) N)).filter
    (fun n => n % t = m % t)) (fun n => n ≤ min (m + M * t) N)]
  rw [add_comm]
  congr 1
  · apply sum_congr _ (fun _ _ => rfl)
    ext n; simp only [mem_filter, mem_Icc]; omega
  · apply sum_congr _ (fun _ _ => rfl)
    ext n; simp only [mem_filter, mem_Icc]; omega
theorem abs_DeltaQ_le (B K5 x : ℝ) (hB : 0 < B)
    (h5 : ∀ Q : ℝ, 2 ≤ Q → ∀ n : ℕ, 1 ≤ n →
      |LambdaQ Q n| ≤ K5 * (n.divisors.card : ℝ) * Real.log Q ^ 2)
    (hL1 : 1 ≤ Real.log x) (hQ2 : 2 ≤ Real.log x ^ B) (n : ℕ) (hn : 1 ≤ n)
    (hnx : (n : ℝ) ≤ x) :
    |DeltaQ (Real.log x ^ B) n| ≤ (4 * B ^ 2 * |K5| + 1) * Real.log x * (n.divisors.card : ℝ) := by
  set L := Real.log x
  have hL0 : 0 < L := by linarith
  have hd1 : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Finset.card_eq_zero, Nat.divisors_eq_empty]; omega)
  have hlogQ : Real.log (L ^ B) ^ 2 ≤ B ^ 2 * (4 * L) := by
    rw [Real.log_rpow hL0, mul_pow]
    exact mul_le_mul_of_nonneg_left (log_sq_le L hL1) (by positivity)
  have hLQ := h5 _ hQ2 n hn
  have hLam : Λ n ≤ L := by
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    exact Real.log_le_log (by exact_mod_cast hn) hnx
  have hLam0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  unfold DeltaQ
  have hA : |LambdaQ (L ^ B) n| ≤ |K5| * (n.divisors.card : ℝ) * (B ^ 2 * (4 * L)) := by
    refine hLQ.trans ?_
    calc K5 * (n.divisors.card : ℝ) * Real.log (L ^ B) ^ 2
        ≤ |K5| * (n.divisors.card : ℝ) * Real.log (L ^ B) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogQ (by positivity)
  calc |LambdaQ (L ^ B) n - Λ n| ≤ |LambdaQ (L ^ B) n| + |Λ n| := abs_sub _ _
    _ ≤ |K5| * (n.divisors.card : ℝ) * (B ^ 2 * (4 * L)) + L * n.divisors.card := by
        rw [abs_of_nonneg hLam0]
        apply add_le_add hA
        nlinarith
    _ = _ := by ring
set_option maxHeartbeats 1000000 in
theorem abs_inner_le (x Q A K7 : ℝ) (M m t : ℕ)
    (h7 : ∀ y : ℝ, 2 ≤ y → ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ y → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ y →
      |apSum (DeltaQ Q') y k l| ≤
        K7 * (Q' * Real.log y ^ 2 + y * Real.log y / (k * Q') * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ) + y * Real.log y ^ (-A)))
    (hA0 : 0 < A) (hL1 : 1 ≤ Real.log x) (hQ1 : 1 ≤ Q) (hM2 : 2 ≤ M) (hMQ : Q ≤ M)
    (hMx : x ≤ (M : ℝ) ^ 2) (hxM : x ≤ 2 * Q * M) (hQ3 : 2 * Q ^ 3 * Real.log x ≤ x)
    (hA : 2 * Q ^ 2 * (Real.log x / 2) ^ (-A) ≤ Real.log x) (ht : 1 ≤ t) :
    |inner (DeltaQ Q) ⌊x⌋₊ M m t| ≤
      6 * |K7| * (x * Real.log x / (t * Q) * (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ)) := by
  set L := Real.log x with hLdef
  set N := ⌊x⌋₊
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hQ3
  have hQ0 : 0 < Q := by linarith
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith
  have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hg : (1 : ℝ) ≤ Nat.gcd t m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp only [Nat.gcd_zero_right]; exact htR
    · exact_mod_cast Nat.gcd_pos_of_pos_left m (by omega)
  have hd : (1 : ℝ) ≤ t.divisors.card := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, Finset.card_eq_zero, Nat.divisors_eq_empty]; omega)
  set W := x * L / (t * Q) * (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ) with hW
  have hW0 : 0 ≤ W := by positivity
  have hK : 0 ≤ |K7| := abs_nonneg _
  rcases le_or_gt N (m + M * t) with hc | hc
  · rw [inner_eq]
    have h2 : 2 * M * t = M * t + M * t := by ring
    rw [min_eq_right hc, min_eq_right (by omega : N ≤ m + 2 * M * t)]
    simp only [sub_self, abs_zero]
    positivity
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hMt : (M : ℝ) * t < x := by
    have : ((M * t : ℕ) : ℝ) < N := by exact_mod_cast (show M * t < N by omega)
    push_cast at this; linarith
  have ht2Q : (t : ℝ) ≤ 2 * Q := by
    by_contra h; push_neg at h
    have : 2 * Q * M < t * M := by nlinarith
    nlinarith
  have hW1 : x * L / (2 * Q ^ 2) ≤ W := by
    have h1 : x * L / (2 * Q ^ 2) ≤ x * L / (t * Q) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith
    have h2 : x * L / (t * Q) ≤ x * L / (t * Q) * (Nat.gcd t m : ℝ) := le_mul_of_one_le_right
      (by positivity) hg
    have h3 : x * L / (t * Q) * (Nat.gcd t m : ℝ) ≤ W := le_mul_of_one_le_right
      (by positivity) hd
    linarith
  have hres : ∀ y : ℕ, m + M * t ≤ y → y ≤ N →
      |resSum (DeltaQ Q) y t (m % t)| ≤ 3 * |K7| * W := by
    intro y hy1 hy2
    have hyR1 : (M : ℝ) * t ≤ y := by
      have : ((M * t : ℕ) : ℝ) ≤ y := by exact_mod_cast (show M * t ≤ y by omega)
      push_cast at this; exact this
    have hMy : (M : ℝ) ≤ y := by nlinarith
    have hy2' : (2 : ℝ) ≤ y := by linarith
    have hyx : (y : ℝ) ≤ x := le_trans (by exact_mod_cast hy2) hNx
    have hty : (t : ℝ) ≤ y := by nlinarith
    have hy0 : (0 : ℝ) < y := by linarith
    have hlogy : Real.log y ≤ L := Real.log_le_log hy0 hyx
    have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hlogyL : L / 2 ≤ Real.log y := by
      have h1 : Real.log x ≤ Real.log ((M : ℝ) ^ 2) := Real.log_le_log hx0 hMx
      rw [Real.log_pow] at h1
      have h2 : Real.log M ≤ Real.log y := Real.log_le_log (by linarith) hMy
      push_cast at h1
      linarith
    have he : resSum (DeltaQ Q) y t (m % t) = apSum (DeltaQ Q) (y : ℝ) t m := by
      unfold resSum apSum; rw [Nat.floor_natCast]
    rw [he]
    have hb := h7 y hy2' Q hQ1 (by linarith) t m ht hty
    have hpos : 0 ≤ Q * Real.log y ^ 2 + y * Real.log y / (t * Q) * (Nat.gcd t m : ℝ) *
        (t.divisors.card : ℝ) + y * Real.log y ^ (-A) := by positivity
    refine hb.trans ?_
    have e1 : Q * Real.log y ^ 2 ≤ W := by
      have : Q * Real.log y ^ 2 ≤ Q * L ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogy0 hlogy 2) hQ0.le
      refine this.trans (le_trans ?_ hW1)
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have e2 : y * Real.log y / (t * Q) * (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ) ≤ W := by
      rw [hW]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hyx hlogy hlogy0 hx0.le
    have e3 : y * Real.log y ^ (-A) ≤ W := by
      have h1 : Real.log y ^ (-A) ≤ (L / 2) ^ (-A) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlogyL (by linarith)
      have h2 : (L / 2) ^ (-A) ≤ L / (2 * Q ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc y * Real.log y ^ (-A) ≤ x * (L / (2 * Q ^ 2)) :=
            mul_le_mul hyx (h1.trans h2) (by positivity) hx0.le
        _ = x * L / (2 * Q ^ 2) := by ring
        _ ≤ W := hW1
    calc K7 * (Q * Real.log y ^ 2 + y * Real.log y / (t * Q) * (Nat.gcd t m : ℝ) *
          (t.divisors.card : ℝ) + y * Real.log y ^ (-A))
        ≤ |K7| * (Q * Real.log y ^ 2 + y * Real.log y / (t * Q) * (Nat.gcd t m : ℝ) *
          (t.divisors.card : ℝ) + y * Real.log y ^ (-A)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hpos
      _ ≤ |K7| * (W + W + W) := mul_le_mul_of_nonneg_left (by linarith) hK
      _ = 3 * |K7| * W := by ring
  rw [inner_eq]
  have hy1 := hres (min (m + M * t) N) (by omega) (min_le_right _ _)
  have hy2 := hres (min (m + 2 * M * t) N) (by
    have : 2 * M * t = M * t + M * t := by ring
    omega) (min_le_right _ _)
  calc _ ≤ |resSum (DeltaQ Q) (min (m + 2 * M * t) N) t (m % t)| +
        |resSum (DeltaQ Q) (min (m + M * t) N) t (m % t)| := abs_sub _ _
    _ ≤ 3 * |K7| * W + 3 * |K7| * W := add_le_add hy2 hy1
    _ = _ := by ring
theorem S_bound (x Q A K7 c5 c2 c3 : ℝ) (M : ℕ)
    (h7 : ∀ y : ℝ, 2 ≤ y → ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ y → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ y →
      |apSum (DeltaQ Q') y k l| ≤
        K7 * (Q' * Real.log y ^ 2 + y * Real.log y / (k * Q') * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ) + y * Real.log y ^ (-A)))
    (hA0 : 0 < A) (hL1 : 1 ≤ Real.log x) (hQ1 : 1 ≤ Q) (hM2 : 2 ≤ M) (hMQ : Q ≤ M)
    (hMx : x ≤ (M : ℝ) ^ 2) (hxM : x ≤ 2 * Q * M) (hQ3 : 2 * Q ^ 3 * Real.log x ≤ x)
    (hA : 2 * Q ^ 2 * (Real.log x / 2) ^ (-A) ≤ Real.log x)
    (hc5 : 0 ≤ c5)
    (hD : ∀ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n| ≤ c5 * Real.log x * (n.divisors.card : ℝ))
    (hN1 : 1 ≤ ⌊x⌋₊)
    (hc2 : ∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2 ≤
      c2 * ⌊x⌋₊ * (1 + Real.log ⌊x⌋₊) ^ 3)
    (hc3 : ∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 3 ≤
      c3 * ⌊x⌋₊ * (1 + Real.log ⌊x⌋₊) ^ 7) :
    ∑ h ∈ Ioc M (2 * M), delta2 (DeltaQ Q) ⌊x⌋₊ h ≤
      M * (c5 ^ 2 * Real.log x ^ 2 * (c2 * ⌊x⌋₊ * (1 + Real.log ⌊x⌋₊) ^ 3)) +
      2 * (c5 * Real.log x * (6 * |K7| * (x * Real.log x / Q)) * (1 + Real.log ⌊x⌋₊) ^ 2 *
        (c3 * ⌊x⌋₊ * (1 + Real.log ⌊x⌋₊) ^ 7)) := by
  set L := Real.log x
  set N := ⌊x⌋₊
  set D := DeltaQ Q
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hQ3
  have hQ0 : 0 < Q := by linarith
  have hlogN : 0 ≤ 1 + Real.log N := by
    have := Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N); linarith
  have e : ∑ h ∈ Ioc M (2 * M), delta2 D N h =
      M * ∑ m ∈ Icc 1 N, D m ^ 2 + 2 * ∑ m ∈ Icc 1 N, D m * ∑ t ∈ Icc 1 N, inner D N M m t := by
    rw [sum_congr rfl (fun h hh => delta2_expand D N h (by simp only [mem_Ioc] at hh; omega))]
    rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, ← mul_sum]
    congr 2
    · rw [show 2 * M - M = M by omega]
    · rw [sum_comm]
      apply sum_congr rfl; intro m _
      rw [← mul_sum, sum_up_eq]
  rw [e]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ∑ m ∈ Icc 1 N, D m ^ 2 ≤ ∑ m ∈ Icc 1 N, (c5 * L * (m.divisors.card : ℝ)) ^ 2 := by
          apply sum_le_sum; intro m hm
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hD m hm) 2
      _ = c5 ^ 2 * L ^ 2 * ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ 2 := by
          rw [mul_sum]; apply sum_congr rfl; intro m _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc2 (by positivity)
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hK : 0 ≤ 6 * |K7| * (x * L / Q) := by positivity
    calc ∑ m ∈ Icc 1 N, D m * ∑ t ∈ Icc 1 N, inner D N M m t
        ≤ ∑ m ∈ Icc 1 N, |D m| * ∑ t ∈ Icc 1 N, |inner D N M m t| := by
          apply sum_le_sum; intro m _
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (abs_nonneg _)
      _ ≤ ∑ m ∈ Icc 1 N, (c5 * L * (m.divisors.card : ℝ)) * (6 * |K7| * (x * L / Q) *
            ((m.divisors.card : ℝ) ^ 2 * (1 + Real.log N) ^ 2)) := by
          apply sum_le_sum; intro m hm
          have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
          apply mul_le_mul (hD m hm) _ (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
          calc ∑ t ∈ Icc 1 N, |inner D N M m t|
              ≤ ∑ t ∈ Icc 1 N, 6 * |K7| * (x * L / (t * Q) * (Nat.gcd t m : ℝ) *
                  (t.divisors.card : ℝ)) := by
                apply sum_le_sum; intro t ht
                exact abs_inner_le x Q A K7 M m t h7 hA0 hL1 hQ1 hM2 hMQ hMx hxM hQ3 hA
                  (mem_Icc.mp ht).1
            _ = 6 * |K7| * (x * L / Q) * ∑ t ∈ Icc 1 N,
                  (Nat.gcd t m : ℝ) * (t.divisors.card : ℝ) / t := by
                rw [mul_sum]; apply sum_congr rfl; intro t ht
                have : (0 : ℝ) < t := by exact_mod_cast (mem_Icc.mp ht).1
                field_simp
            _ ≤ _ := mul_le_mul_of_nonneg_left (sum_gcd_divisors_div_le m N hm1) hK
      _ = c5 * L * (6 * |K7| * (x * L / Q)) * (1 + Real.log N) ^ 2 *
            ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ 3 := by
          rw [mul_sum]; apply sum_congr rfl; intro m _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hc3 (by positivity)
theorem sq_le_to_le (T C x L Q : ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C) (hx : 0 ≤ x) (hL : 0 ≤ L)
    (hQ : 0 < Q) (h : T ^ 2 ≤ C * x ^ 2 * L ^ 14 / Q) :
    T ≤ Real.sqrt C * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 := by
  have hq : Q ^ (-(1 : ℝ) / 2) = (Real.sqrt Q)⁻¹ := by
    rw [show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg hQ.le, Real.sqrt_eq_rpow]
  rw [hq]
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hR : 0 ≤ Real.sqrt C * x * (Real.sqrt Q)⁻¹ * L ^ 7 := by positivity
  apply le_of_pow_le_pow_left₀ two_ne_zero hR
  refine h.trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC, inv_pow, Real.sq_sqrt hQ.le]
  ring
theorem lemma2_big (B A K7 K5 c2 c3 : ℝ) (hB : 0 < B) (hA0 : 0 < A)
    (h7 : ∀ y : ℝ, 2 ≤ y → ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ y → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ y →
      |apSum (DeltaQ Q') y k l| ≤
        K7 * (Q' * Real.log y ^ 2 + y * Real.log y / (k * Q') * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ) + y * Real.log y ^ (-A)))
    (h5 : ∀ Q : ℝ, 2 ≤ Q → ∀ n : ℕ, 1 ≤ n →
      |LambdaQ Q n| ≤ K5 * (n.divisors.card : ℝ) * Real.log Q ^ 2)
    (hc2 : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 ≤ c2 * N * (1 + Real.log N) ^ 3)
    (hc3 : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 3 ≤ c3 * N * (1 + Real.log N) ^ 7)
    (x : ℝ) (hL1 : 1 ≤ Real.log x) (hQ2 : 2 ≤ Real.log x ^ B)
    (hQ3 : 2 * (Real.log x ^ B) ^ 3 * Real.log x ≤ x)
    (hA : 2 * (Real.log x ^ B) ^ 2 * (Real.log x / 2) ^ (-A) ≤ Real.log x) :
    ∑ k ∈ Icc 1 ⌊x / Real.log x ^ B⌋₊, delta1 x k (Real.log x ^ B) / k ≤
      Real.sqrt (128 * c2 * (8 * (4 * B ^ 2 * |K5| + 1) ^ 2 * c2 +
        6144 * (4 * B ^ 2 * |K5| + 1) * |K7| * c3)) *
        x * (Real.log x ^ B) ^ (-(1 : ℝ) / 2) * Real.log x ^ 7 := by
  set L := Real.log x with hLdef
  set Q := L ^ B with hQdef
  set c5 := 4 * B ^ 2 * |K5| + 1 with hc5def
  have hc5 : 0 ≤ c5 := by positivity
  have hL0 : 0 < L := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hQ3
  have hxQ3 : 2 * Q ^ 3 ≤ x := by nlinarith [pow_pos hQ0 3]
  have hx2 : 2 ≤ x := by nlinarith [pow_pos hQ0 3]
  have hc2_1 : 1 ≤ c2 := by have := hc2 1 le_rfl; simpa using this
  have hc3_1 : 1 ≤ c3 := by have := hc3 1 le_rfl; simpa using this
  set M := ⌊x / Q⌋₊ with hMdef
  have hMle : (M : ℝ) ≤ x / Q := Nat.floor_le (by positivity)
  have hMge : x / Q - 1 < M := by have := Nat.lt_floor_add_one (x / Q); linarith
  have hxQ : 2 * Q ^ 2 ≤ x / Q := by
    rw [le_div_iff₀ hQ0]; nlinarith
  have hMR2 : (2 : ℝ) ≤ M := by nlinarith
  have hM2 : 2 ≤ M := by exact_mod_cast hMR2
  have hMQ : Q ≤ M := by nlinarith
  have hxM : x ≤ 2 * Q * M := by
    have : x / Q * Q = x := div_mul_cancel₀ x hQ0.ne'
    nlinarith
  have hMx : x ≤ (M : ℝ) ^ 2 := by
    have h1 : x / (2 * Q) ≤ M := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : x ≤ (x / (2 * Q)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith [div_nonneg hx0.le (by positivity : (0:ℝ) ≤ 2 * Q)]
  set N := ⌊x⌋₊ with hNdef
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hP : 1 + Real.log N ≤ 2 * L := by
    have : Real.log N ≤ L := Real.log_le_log (by exact_mod_cast hN1) hNx
    linarith
  have hP0 : 0 ≤ 1 + Real.log N := by
    have := Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N); linarith
  have hD : ∀ n ∈ Icc 1 N, |DeltaQ Q n| ≤ c5 * L * (n.divisors.card : ℝ) := by
    intro n hn
    have hn1 := (mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hn).2) hNx
    exact abs_DeltaQ_le B K5 x hB h5 hL1 hQ2 n hn1 hnx
  have hS := S_bound x Q A K7 c5 c2 c3 M h7 hA0 hL1 hQ1 hM2 hMQ hMx hxM hQ3 hA hc5 hD hN1
    (hc2 N hN1) (hc3 N hN1)
  set S := ∑ h ∈ Ioc M (2 * M), delta2 (DeltaQ Q) N h
  have hS' : S ≤ x ^ 2 / Q * L ^ 11 * (8 * c5 ^ 2 * c2 + 6144 * c5 * |K7| * c3) := by
    refine hS.trans ?_
    have hK : 0 ≤ |K7| := abs_nonneg _
    have hL5 : L ^ 5 ≤ L ^ 11 := pow_le_pow_right₀ hL1 (by norm_num)
    have e1 : (M : ℝ) * (c5 ^ 2 * L ^ 2 * (c2 * N * (1 + Real.log N) ^ 3)) ≤
        x / Q * (c5 ^ 2 * L ^ 2 * (c2 * x * (2 * L) ^ 3)) := by gcongr
    have e2 : 2 * (c5 * L * (6 * |K7| * (x * L / Q)) * (1 + Real.log N) ^ 2 *
        (c3 * N * (1 + Real.log N) ^ 7)) ≤
        2 * (c5 * L * (6 * |K7| * (x * L / Q)) * (2 * L) ^ 2 * (c3 * x * (2 * L) ^ 7)) := by
      gcongr
    have e3 : x / Q * (c5 ^ 2 * L ^ 2 * (c2 * x * (2 * L) ^ 3)) =
        x ^ 2 / Q * L ^ 5 * (8 * c5 ^ 2 * c2) := by ring
    have e4 : 2 * (c5 * L * (6 * |K7| * (x * L / Q)) * (2 * L) ^ 2 * (c3 * x * (2 * L) ^ 7)) =
        x ^ 2 / Q * L ^ 11 * (6144 * c5 * |K7| * c3) := by ring
    have e5 : x ^ 2 / Q * L ^ 5 * (8 * c5 ^ 2 * c2) ≤ x ^ 2 / Q * L ^ 11 * (8 * c5 ^ 2 * c2) := by
      gcongr
    refine (add_le_add e1 e2).trans ?_
    rw [e3, e4]
    have e6 : x ^ 2 / Q * L ^ 11 * (8 * c5 ^ 2 * c2 + 6144 * c5 * |K7| * c3) =
        x ^ 2 / Q * L ^ 11 * (8 * c5 ^ 2 * c2) + x ^ 2 / Q * L ^ 11 * (6144 * c5 * |K7| * c3) := by
      ring
    linarith
  have hW : ∑ h ∈ Ioc M (2 * M), (h.divisors.card : ℝ) ^ 2 ≤
      c2 * (2 * M : ℕ) * (1 + Real.log (2 * M : ℕ)) ^ 3 := by
    refine le_trans ?_ (hc2 (2 * M) (by omega))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro h hh; simp only [mem_Ioc] at hh; simp only [mem_Icc]; omega
  have hC := cauchy_main x Q M (by omega) _ hW
  have h2M : (1 + Real.log (2 * M : ℕ)) ≤ 2 * L := by
    have h1 : ((2 * M : ℕ) : ℝ) ≤ x := by
      push_cast
      have : x / Q ≤ x / 2 := div_le_div_of_nonneg_left hx0.le (by norm_num) hQ2
      linarith
    have : Real.log (2 * M : ℕ) ≤ L := Real.log_le_log (by positivity) h1
    linarith
  have h2M0 : 0 ≤ 1 + Real.log (2 * M : ℕ) := by
    have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * M by omega) : (1 : ℝ) ≤ (2 * M : ℕ))
    linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hS0 : 0 ≤ S := sum_nonneg (fun _ _ => delta2_nonneg _ _ _)
  set T := ∑ k ∈ Icc 1 M, delta1 x k Q / k
  have hT2 : T ^ 2 ≤ 128 * c2 * (8 * c5 ^ 2 * c2 + 6144 * c5 * |K7| * c3) * x ^ 2 * L ^ 14 / Q := by
    refine hC.trans ?_
    have e : (4 / (M : ℝ) ^ 2) * (c2 * ((2 * M : ℕ) : ℝ) * (1 + Real.log (2 * M : ℕ)) ^ 3) *
        (2 * M * S) = 16 * c2 * (1 + Real.log (2 * M : ℕ)) ^ 3 * S := by
      push_cast; field_simp; ring
    rw [e]
    have hc0 : 0 ≤ 16 * c2 := by linarith
    calc 16 * c2 * (1 + Real.log (2 * M : ℕ)) ^ 3 * S ≤ 16 * c2 * (2 * L) ^ 3 *
          (x ^ 2 / Q * L ^ 11 * (8 * c5 ^ 2 * c2 + 6144 * c5 * |K7| * c3)) := by
          gcongr
      _ = _ := by ring
  have hT0 : 0 ≤ T := sum_nonneg (fun k _ => div_nonneg (delta1_nonneg _ _ _) (by positivity))
  have hsub : ∑ k ∈ Icc 1 M, delta1 x k Q / k = T := rfl
  have hfin := sq_le_to_le T _ x L Q hT0 (by positivity) hx0.le hL0.le hQ0 hT2
  calc _ = T := rfl
    _ ≤ _ := by
      refine hfin.trans (le_of_eq ?_)
      congr 3
theorem abs_LambdaQ_le_cube (Q : ℝ) (hQ : 0 ≤ Q) (n : ℕ) : |LambdaQ Q n| ≤ Q ^ 3 := by
  unfold LambdaQ
  set F := ⌊Q⌋₊
  have hF : (F : ℝ) ≤ Q := Nat.floor_le hQ
  have hterm : ∀ q ∈ Icc 1 F, |((μ q : ℝ) ^ 2 / (Nat.totient q : ℝ)) *
      ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| ≤ (F : ℝ) ^ 2 := by
    intro q hq
    have hq1 := (mem_Icc.mp hq).1
    have hqF := (mem_Icc.mp hq).2
    have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hμ : (μ q : ℝ) ^ 2 ≤ 1 := by
      have h := ArithmeticFunction.abs_moebius_le_one (n := q)
      have h' : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast h
      nlinarith [abs_nonneg (μ q : ℝ), sq_abs (μ q : ℝ)]
    have hc : 0 ≤ (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) := by positivity
    have hc1 : (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hg : n.gcd q ≤ q := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n q)
    have hsum : |∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| ≤ (F : ℝ) ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ d ∈ (n.gcd q).divisors, |(d : ℝ) * (μ d : ℝ)|
          ≤ ∑ d ∈ (n.gcd q).divisors, (F : ℝ) := by
            apply sum_le_sum; intro d hd
            rw [abs_mul, Nat.abs_cast]
            have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
            have h2 : (d : ℝ) ≤ F := by
              exact_mod_cast (Nat.divisor_le hd).trans (hg.trans hqF)
            nlinarith [abs_nonneg (μ d : ℝ), (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
        _ = ((n.gcd q).divisors.card : ℝ) * F := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (F : ℝ) * F := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (Nat.card_divisors_le_self _).trans (hg.trans hqF)
        _ = _ := by ring
    rw [abs_mul, abs_of_nonneg hc]
    calc _ ≤ 1 * (F : ℝ) ^ 2 := mul_le_mul hc1 hsum (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc _ ≤ ∑ q ∈ Icc 1 F, |((μ q : ℝ) ^ 2 / (Nat.totient q : ℝ)) *
        ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Icc 1 F, (F : ℝ) ^ 2 := sum_le_sum hterm
    _ = (F : ℝ) ^ 3 := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
    _ ≤ Q ^ 3 := pow_le_pow_left₀ (by positivity) hF 3
theorem delta1_div_le (x Q : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    delta1 x k Q / k ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n| := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hkR]
  unfold delta1 apSum
  calc ∑ l ∈ Icc 1 k, |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), DeltaQ Q n|
      ≤ ∑ l ∈ Icc 1 k, ∑ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n| := by
        apply sum_le_sum; intro l _
        refine (abs_sum_le_sum_abs _ _).trans ?_
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
theorem lemma2_small (B : ℝ) (hB : 0 < B) (X0 : ℝ) : ∃ Cs : ℝ, ∀ x : ℝ, 2 ≤ x → x ≤ X0 →
    ∀ K : ℝ, K ≤ x / Real.log x ^ B →
      ∑ k ∈ Icc 1 ⌊K⌋₊, delta1 x k (Real.log x ^ B) / k ≤
        Cs * x * (Real.log x ^ B) ^ (-(1 : ℝ) / 2) * Real.log x ^ 7 := by
  set X := max X0 2
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  set LX := Real.log X
  have hLX : l2 ≤ LX := Real.log_le_log (by norm_num) (le_max_right _ _)
  have hX0 : (0 : ℝ) < X := by positivity
  set QX := LX ^ B
  have hQX : 0 < QX := Real.rpow_pos_of_pos (by linarith) _
  have hLX0 : 0 < LX := by linarith
  have hA0 : 0 ≤ QX ^ 3 + LX := by have := pow_pos hQX 3; linarith
  set bound := X / l2 ^ B * (X * (QX ^ 3 + LX))
  set low := 2 * QX ^ (-(1 : ℝ) / 2) * l2 ^ 7
  have hlow : 0 < low := by positivity
  refine ⟨bound / low, ?_⟩
  intro x hx2 hxX K hK
  have hx0 : 0 < x := by linarith
  have hxM : x ≤ X := le_trans hxX (le_max_left _ _)
  set L := Real.log x
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx2
  have hL0 : 0 < L := by linarith
  have hLLX : L ≤ LX := Real.log_le_log hx0 hxM
  set Q := L ^ B
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hL0 _
  have hQQX : Q ≤ QX := Real.rpow_le_rpow hL0.le hLLX hB.le
  have hQl : l2 ^ B ≤ Q := Real.rpow_le_rpow hl2.le hL2 hB.le
  have hl2B : 0 < l2 ^ B := Real.rpow_pos_of_pos hl2 _
  have hDn : ∀ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n| ≤ QX ^ 3 + LX := by
    intro n hn
    have hn1 := (mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hn).2) (Nat.floor_le hx0.le)
    unfold DeltaQ
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact (abs_LambdaQ_le_cube Q hQ0.le n).trans (pow_le_pow_left₀ hQ0.le hQQX 3)
    · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      exact (Real.log_le_log (by exact_mod_cast hn1) hnx).trans hLLX
  have hsumD : ∑ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n| ≤ X * (QX ^ 3 + LX) := by
    calc _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (QX ^ 3 + LX) := sum_le_sum hDn
      _ = (⌊x⌋₊ : ℝ) * (QX ^ 3 + LX) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ X * (QX ^ 3 + LX) := by
          apply mul_le_mul_of_nonneg_right _ hA0
          exact (Nat.floor_le hx0.le).trans hxM
  have hKfl : (⌊K⌋₊ : ℝ) ≤ X / l2 ^ B := by
    rcases le_or_gt K 0 with h | h
    · rw [Nat.floor_of_nonpos h]; simp; positivity
    · refine (Nat.floor_le h.le).trans (hK.trans ?_)
      exact div_le_div₀ (by positivity) hxM hl2B hQl
  have hLHS : ∑ k ∈ Icc 1 ⌊K⌋₊, delta1 x k Q / k ≤ bound := by
    calc _ ≤ ∑ k ∈ Icc 1 ⌊K⌋₊, X * (QX ^ 3 + LX) := by
          apply sum_le_sum; intro k hk
          exact (delta1_div_le x Q k (mem_Icc.mp hk).1).trans hsumD
      _ = (⌊K⌋₊ : ℝ) * (X * (QX ^ 3 + LX)) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ bound := mul_le_mul_of_nonneg_right hKfl (mul_nonneg hX0.le hA0)
  have hRHS : low ≤ x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 := by
    have h1 : QX ^ (-(1 : ℝ) / 2) ≤ Q ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hQ0 hQQX (by norm_num)
    have h2 : l2 ^ 7 ≤ L ^ 7 := pow_le_pow_left₀ hl2.le hL2 7
    have h3 : 0 ≤ QX ^ (-(1 : ℝ) / 2) := by positivity
    calc low = 2 * QX ^ (-(1 : ℝ) / 2) * l2 ^ 7 := rfl
      _ ≤ x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 := by gcongr
  have hb0 : 0 ≤ bound := mul_nonneg (div_nonneg hX0.le hl2B.le) (mul_nonneg hX0.le hA0)
  refine hLHS.trans ?_
  calc bound = bound / low * low := by field_simp
    _ ≤ bound / low * (x * Q ^ (-(1 : ℝ) / 2) * L ^ 7) :=
        mul_le_mul_of_nonneg_left hRHS (by positivity)
    _ = _ := by ring
theorem eventually_conditions (B : ℝ) (hB : 0 < B) : ∃ X1 : ℝ, ∀ x : ℝ, X1 ≤ x →
    1 ≤ Real.log x ∧ 2 ≤ Real.log x ^ B ∧ 2 * (Real.log x ^ B) ^ 3 * Real.log x ≤ x ∧
    2 * (Real.log x ^ B) ^ 2 * (Real.log x / 2) ^ (-(2 * B + 2)) ≤ Real.log x := by
  set Lc := max (max 1 ((2 : ℝ) ^ (1 / B))) ((2 : ℝ) ^ ((2 * B + 3) / 3))
  have ev1 := Real.tendsto_log_atTop.eventually_ge_atTop Lc
  have ev2 := (isLittleO_log_rpow_rpow_atTop (3 * B + 1) one_pos).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  have ev3 := eventually_gt_atTop (0 : ℝ)
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (ev1.and (ev2.and ev3))
  refine ⟨X1, fun x hx => ?_⟩
  obtain ⟨hLc, hbig, hx0⟩ := hX1 x hx
  set L := Real.log x
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLc
  have hL0 : 0 < L := by linarith
  have hLB : (2 : ℝ) ^ (1 / B) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLc
  have hL3 : (2 : ℝ) ^ ((2 * B + 3) / 3) ≤ L := le_trans (le_max_right _ _) hLc
  refine ⟨hL1, ?_, ?_, ?_⟩
  · calc (2 : ℝ) = ((2 : ℝ) ^ (1 / B)) ^ B := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hB.ne', Real.rpow_one]
      _ ≤ L ^ B := Real.rpow_le_rpow (by positivity) hLB hB.le
  · have e : (L ^ B) ^ 3 * L = L ^ (3 * B + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, Real.rpow_add hL0, Real.rpow_one]
      congr 2; push_cast; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_of_pos hx0,
      abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hbig
    rw [mul_assoc, e]; linarith
  · have e1 : (L / 2) ^ (-(2 * B + 2)) = L ^ (-(2 * B + 2)) * (2 : ℝ) ^ (2 * B + 2) := by
      rw [Real.div_rpow hL0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
    have e2 : (L ^ B) ^ 2 * L ^ (-(2 * B + 2)) = L ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
      congr 1; push_cast; ring
    have e3 : L ^ (-(2 : ℝ)) = 1 / L ^ 2 := by
      rw [Real.rpow_neg hL0.le, one_div]; norm_cast
    have h3 : (2 : ℝ) ^ (2 * B + 3) ≤ L ^ 3 := by
      calc (2 : ℝ) ^ (2 * B + 3) = ((2 : ℝ) ^ ((2 * B + 3) / 3)) ^ (3 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
        _ ≤ L ^ 3 := pow_le_pow_left₀ (by positivity) hL3 3
    have e4 : (2 : ℝ) ^ (2 * B + 3) = 2 * (2 : ℝ) ^ (2 * B + 2) := by
      rw [show 2 * B + 3 = (2 * B + 2) + 1 by ring, Real.rpow_add_one (by norm_num)]; ring
    calc 2 * (L ^ B) ^ 2 * (L / 2) ^ (-(2 * B + 2))
        = 2 * (2 : ℝ) ^ (2 * B + 2) * ((L ^ B) ^ 2 * L ^ (-(2 * B + 2))) := by rw [e1]; ring
      _ = (2 : ℝ) ^ (2 * B + 3) / L ^ 2 := by rw [e2, e3, e4]; ring
      _ ≤ L ^ 3 / L ^ 2 := div_le_div_of_nonneg_right h3 (by positivity)
      _ = L := by field_simp
theorem lemma2_of (h7 : Lemma1_7) (h5 : Bound2_5) (hd2 : DivMoment2) (hd3 : DivMoment3) :
    Lemma2 := by
  intro B hB
  obtain ⟨K7, hK7⟩ := h7 (2 * B + 2) (by positivity)
  obtain ⟨K5, hK5⟩ := h5
  obtain ⟨c2, hc2⟩ := hd2
  obtain ⟨c3, hc3⟩ := hd3
  obtain ⟨X1, hX1⟩ := eventually_conditions B hB
  set X0 := max X1 2
  obtain ⟨Cs, hCs⟩ := lemma2_small B hB X0
  set Cb := Real.sqrt (128 * c2 * (8 * (4 * B ^ 2 * |K5| + 1) ^ 2 * c2 +
        6144 * (4 * B ^ 2 * |K5| + 1) * |K7| * c3))
  refine ⟨max Cs Cb, ?_⟩
  intro x hx2 K hK
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hpos : 0 ≤ x * (Real.log x ^ B) ^ (-(1 : ℝ) / 2) * Real.log x ^ 7 := by positivity
  have key : ∀ c, c ≤ max Cs Cb → c * x * (Real.log x ^ B) ^ (-(1 : ℝ) / 2) * Real.log x ^ 7 ≤
      max Cs Cb * x * (Real.log x ^ B) ^ (-(1 : ℝ) / 2) * Real.log x ^ 7 := by
    intro c hc
    calc c * x * (Real.log x ^ B) ^ (-(1 : ℝ) / 2) * Real.log x ^ 7
        = c * (x * (Real.log x ^ B) ^ (-(1 : ℝ) / 2) * Real.log x ^ 7) := by ring
      _ ≤ max Cs Cb * (x * (Real.log x ^ B) ^ (-(1 : ℝ) / 2) * Real.log x ^ 7) :=
          mul_le_mul_of_nonneg_right hc hpos
      _ = _ := by ring
  rcases le_or_gt x X0 with hx | hx
  · exact (hCs x hx2 hx K hK).trans (key Cs (le_max_left _ _))
  · obtain ⟨hL1, hQ2, hQ3, hA⟩ := hX1 x (le_trans (le_max_left _ _) hx.le)
    have hbig := lemma2_big B (2 * B + 2) K7 K5 c2 c3 hB (by positivity) hK7 hK5 hc2 hc3 x
      hL1 hQ2 hQ3 hA
    have hQ0 : 0 < Real.log x ^ B := by linarith
    have hsub : ∑ k ∈ Icc 1 ⌊K⌋₊, delta1 x k (Real.log x ^ B) / k ≤
        ∑ k ∈ Icc 1 ⌊x / Real.log x ^ B⌋₊, delta1 x k (Real.log x ^ B) / k := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_Icc] at hk ⊢
        exact ⟨hk.1, hk.2.trans (Nat.floor_le_floor hK)⟩
      · intro k _ _; exact div_nonneg (delta1_nonneg _ _ _) (by positivity)
    exact hsub.trans (hbig.trans (key Cb (le_max_right _ _)))
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.DivMoments
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped Classical
def Hn (N : ℕ) : ℝ := ∑ j ∈ Icc 1 N, (j : ℝ)⁻¹
theorem Hn_nonneg (N : ℕ) : 0 ≤ Hn N := sum_nonneg (fun _ _ => by positivity)
theorem Hn_le (N : ℕ) : Hn N ≤ 1 + Real.log N := sum_inv_Icc_le_log N
theorem sum_inv_multiples_le (N g : ℕ) (hg : 1 ≤ g) :
    ∑ x ∈ (Icc 1 N).filter (g ∣ ·), (x : ℝ)⁻¹ ≤ Hn N / g := by
  have hsub : (Icc 1 N).filter (g ∣ ·) ⊆ (Icc 1 N).image (g * ·) := by
    intro k hk
    simp only [mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk1, hkN⟩, b, rfl⟩ := hk
    simp only [mem_image, mem_Icc]
    refine ⟨b, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos b with h | h
      · subst h; simp at hk1
      · exact h
    · exact le_trans (Nat.le_mul_of_pos_left b (by omega)) hkN
  calc _ ≤ ∑ x ∈ (Icc 1 N).image (g * ·), (x : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ b ∈ Icc 1 N, ((g * b : ℕ) : ℝ)⁻¹ := by
        rw [sum_image]; intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
    _ = Hn N / g := by
        unfold Hn; rw [sum_div]; apply sum_congr rfl; intro b _
        push_cast; rw [mul_inv, div_eq_mul_inv]; ring
theorem card_multiples_le (N g : ℕ) (hg : 1 ≤ g) :
    (((Icc 1 N).filter (g ∣ ·)).card : ℝ) ≤ N / g := by
  have h : ((Icc 1 N).filter (g ∣ ·)).card ≤ N / g := by
    have : ((Icc 1 N).filter (g ∣ ·)).card ≤ (Icc 1 (N / g)).card := by
      apply card_le_card_of_injOn (fun n => n / g)
      · intro n hn
        simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at hn
        simp only [coe_Icc, Set.mem_Icc]
        obtain ⟨⟨h1, h2⟩, b, rfl⟩ := hn
        rw [Nat.mul_div_cancel_left b (by omega)]
        constructor
        · rcases Nat.eq_zero_or_pos b with h | h
          · subst h; simp at h1
          · exact h
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [Nat.mul_comm g b])
      · intro a ha b hb hab
        simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at ha hb
        simp only at hab
        obtain ⟨_, a', rfl⟩ := ha
        obtain ⟨_, b', rfl⟩ := hb
        rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)] at hab
        rw [hab]
    simpa using this
  calc (((Icc 1 N).filter (g ∣ ·)).card : ℝ) ≤ ((N / g : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ N / g := Nat.cast_div_le
theorem sum_inv_lcm_le (N : ℕ) :
    ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ((Nat.lcm x y : ℕ) : ℝ)⁻¹ ≤ Hn N ^ 3 := by
  have hpt : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, ((Nat.lcm x y : ℕ) : ℝ)⁻¹ ≤
      ∑ g ∈ (Icc 1 N).filter (fun g => g ∣ x ∧ g ∣ y), (g : ℝ) * ((x : ℝ)⁻¹ * (y : ℝ)⁻¹) := by
    intro x hx y hy
    have hx1 := (mem_Icc.mp hx).1
    have hy1 := (mem_Icc.mp hy).1
    have hgl : (Nat.gcd x y : ℝ) * (Nat.lcm x y : ℝ) = x * y := by exact_mod_cast Nat.gcd_mul_lcm x y
    have hl0 : (0 : ℝ) < Nat.lcm x y := by exact_mod_cast Nat.lcm_pos (by omega) (by omega)
    have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
    have hy0 : (0 : ℝ) < y := by exact_mod_cast hy1
    have e : ((Nat.lcm x y : ℕ) : ℝ)⁻¹ = (Nat.gcd x y : ℝ) * ((x : ℝ)⁻¹ * (y : ℝ)⁻¹) := by
      field_simp; linarith
    rw [e]
    have hmem : Nat.gcd x y ∈ (Icc 1 N).filter (fun g => g ∣ x ∧ g ∣ y) := by
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨Nat.gcd_pos_of_pos_left y (by omega), ?_⟩, Nat.gcd_dvd_left x y,
        Nat.gcd_dvd_right x y⟩
      exact (Nat.gcd_le_left y (by omega)).trans (mem_Icc.mp hx).2
    exact single_le_sum (f := fun g : ℕ => (g : ℝ) * ((x : ℝ)⁻¹ * (y : ℝ)⁻¹))
      (fun _ _ => by positivity) hmem
  calc _ ≤ ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ g ∈ (Icc 1 N).filter (fun g => g ∣ x ∧ g ∣ y),
        (g : ℝ) * ((x : ℝ)⁻¹ * (y : ℝ)⁻¹) := by
        apply sum_le_sum; intro x hx; apply sum_le_sum; intro y hy; exact hpt x hx y hy
    _ = ∑ g ∈ Icc 1 N, (g : ℝ) * ((∑ x ∈ (Icc 1 N).filter (g ∣ ·), (x : ℝ)⁻¹) *
          (∑ y ∈ (Icc 1 N).filter (g ∣ ·), (y : ℝ)⁻¹)) := by
        have hg : ∀ g : ℕ, ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
            (if g ∣ x ∧ g ∣ y then (g : ℝ) * ((x : ℝ)⁻¹ * (y : ℝ)⁻¹) else 0) =
            (g : ℝ) * ((∑ x ∈ Icc 1 N, if g ∣ x then (x : ℝ)⁻¹ else 0) *
              (∑ y ∈ Icc 1 N, if g ∣ y then (y : ℝ)⁻¹ else 0)) := by
          intro g
          rw [sum_mul_sum, mul_sum]
          apply sum_congr rfl; intro x _
          rw [mul_sum]
          apply sum_congr rfl; intro y _
          by_cases h1 : g ∣ x <;> by_cases h2 : g ∣ y <;> simp [h1, h2]
        simp_rw [sum_filter]
        rw [sum_congr rfl (fun x _ => sum_comm)]
        rw [sum_comm]
        exact sum_congr rfl (fun g _ => hg g)
    _ ≤ ∑ g ∈ Icc 1 N, (g : ℝ) * ((Hn N / g) * (Hn N / g)) := by
        apply sum_le_sum; intro g hg
        have hg1 := (mem_Icc.mp hg).1
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := sum_inv_multiples_le N g hg1
        exact mul_le_mul h h (sum_nonneg (fun _ _ => by positivity)) (by
          have := Hn_nonneg N; positivity)
    _ = Hn N ^ 2 * Hn N := by
        unfold Hn
        rw [mul_sum]; apply sum_congr rfl; intro g hg
        have : (0 : ℝ) < g := by exact_mod_cast (mem_Icc.mp hg).1
        field_simp
    _ = Hn N ^ 3 := by ring
theorem divisors_eq_filter (N n : ℕ) (hn : n ∈ Icc 1 N) :
    n.divisors = (Icc 1 N).filter (· ∣ n) := by
  have h1 := (mem_Icc.mp hn).1
  have h2 := (mem_Icc.mp hn).2
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hd, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans h2⟩, hd⟩
  · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
theorem sum_w_sq_le (N : ℕ) (w : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hG : ∀ L : ℕ, 1 ≤ L → ∑ n ∈ (Icc 1 N).filter (L ∣ ·), w n ≤ c / L) :
    ∑ n ∈ Icc 1 N, w n * (n.divisors.card : ℝ) ^ 2 ≤ c * Hn N ^ 3 := by
  have e1 : ∑ n ∈ Icc 1 N, w n * (n.divisors.card : ℝ) ^ 2 =
      ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (Nat.lcm x y ∣ ·), w n := by
    have : ∀ n ∈ Icc 1 N, w n * (n.divisors.card : ℝ) ^ 2 =
        ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, if x ∣ n ∧ y ∣ n then w n else 0 := by
      intro n hn
      rw [divisors_eq_filter N n hn, card_filter]
      push_cast
      rw [sq, sum_mul_sum, mul_sum]
      apply sum_congr rfl; intro x _
      rw [mul_sum]
      apply sum_congr rfl; intro y _
      by_cases h1 : x ∣ n <;> by_cases h2 : y ∣ n <;> simp [h1, h2]
    rw [sum_congr rfl this, sum_comm]
    apply sum_congr rfl; intro x _
    rw [sum_comm]
    apply sum_congr rfl; intro y _
    rw [sum_filter]
    apply sum_congr rfl; intro n _
    simp only [Nat.lcm_dvd_iff]
  rw [e1]
  calc _ ≤ ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, c * ((Nat.lcm x y : ℕ) : ℝ)⁻¹ := by
        apply sum_le_sum; intro x hx; apply sum_le_sum; intro y hy
        have hl : 1 ≤ Nat.lcm x y :=
          Nat.lcm_pos (mem_Icc.mp hx).1 (mem_Icc.mp hy).1
        refine (hG _ hl).trans (le_of_eq ?_)
        rw [div_eq_mul_inv]
    _ = c * ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, ((Nat.lcm x y : ℕ) : ℝ)⁻¹ := by
        rw [mul_sum]; apply sum_congr rfl; intro x _; rw [mul_sum]
    _ ≤ c * Hn N ^ 3 := mul_le_mul_of_nonneg_left (sum_inv_lcm_le N) hc
theorem sum_sq_divisors_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 ≤ N * Hn N ^ 3 := by
  have := sum_w_sq_le N (fun _ => 1) N (by positivity) (fun L hL => by
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact card_multiples_le N L hL)
  simpa using this
theorem sum_sq_divisors_div_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 2 / n ≤ Hn N ^ 4 := by
  have := sum_w_sq_le N (fun n => (n : ℝ)⁻¹) (Hn N) (Hn_nonneg N) (fun L hL =>
    sum_inv_multiples_le N L hL)
  calc _ = ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ * (n.divisors.card : ℝ) ^ 2 := by
        apply sum_congr rfl; intro n _; ring
    _ ≤ Hn N * Hn N ^ 3 := this
    _ = _ := by ring
theorem divMoment2 : DivMoment2 := by
  refine ⟨1, fun N _ => ?_⟩
  refine (sum_sq_divisors_le N).trans ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Hn_nonneg N) (Hn_le N) 3) (by positivity)
theorem sum_cube_divisors_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 3 ≤ N * Hn N ^ 3 * Hn N ^ 4 := by
  have e1 : ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 3 =
      ∑ a ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (a ∣ ·), (n.divisors.card : ℝ) ^ 2 := by
    have : ∀ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ 3 =
        ∑ a ∈ Icc 1 N, if a ∣ n then (n.divisors.card : ℝ) ^ 2 else 0 := by
      intro n hn
      rw [← sum_filter, ← divisors_eq_filter N n hn, sum_const, nsmul_eq_mul]; ring
    rw [sum_congr rfl this, sum_comm]
    apply sum_congr rfl; intro a _; rw [sum_filter]
  rw [e1]
  have hH := Hn_nonneg N
  calc _ ≤ ∑ a ∈ Icc 1 N, (a.divisors.card : ℝ) ^ 2 * ((N : ℝ) / a * Hn N ^ 3) := by
        apply sum_le_sum; intro a ha
        have ha1 := (mem_Icc.mp ha).1
        have hsub : (Icc 1 N).filter (a ∣ ·) ⊆ (Icc 1 (N / a)).image (a * ·) := by
          intro k hk
          simp only [mem_filter, mem_Icc] at hk
          obtain ⟨⟨hk1, hkN⟩, b, rfl⟩ := hk
          simp only [mem_image, mem_Icc]
          refine ⟨b, ⟨?_, ?_⟩, rfl⟩
          · rcases Nat.eq_zero_or_pos b with h | h
            · subst h; simp at hk1
            · exact h
          · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [Nat.mul_comm a b])
        calc ∑ n ∈ (Icc 1 N).filter (a ∣ ·), (n.divisors.card : ℝ) ^ 2
            ≤ ∑ n ∈ (Icc 1 (N / a)).image (a * ·), (n.divisors.card : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ b ∈ Icc 1 (N / a), ((a * b).divisors.card : ℝ) ^ 2 := by
              rw [sum_image]; intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
          _ ≤ ∑ b ∈ Icc 1 (N / a), (a.divisors.card : ℝ) ^ 2 * (b.divisors.card : ℝ) ^ 2 := by
              apply sum_le_sum; intro b _
              rw [← mul_pow]
              apply pow_le_pow_left₀ (by positivity)
              exact_mod_cast card_divisors_mul_le a b
          _ = (a.divisors.card : ℝ) ^ 2 * ∑ b ∈ Icc 1 (N / a), (b.divisors.card : ℝ) ^ 2 := by
              rw [mul_sum]
          _ ≤ (a.divisors.card : ℝ) ^ 2 * ((N / a : ℕ) * Hn (N / a) ^ 3) :=
              mul_le_mul_of_nonneg_left (sum_sq_divisors_le _) (by positivity)
          _ ≤ (a.divisors.card : ℝ) ^ 2 * ((N : ℝ) / a * Hn N ^ 3) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply mul_le_mul Nat.cast_div_le _ (by have := Hn_nonneg (N / a); positivity)
                (by positivity)
              apply pow_le_pow_left₀ (Hn_nonneg _)
              unfold Hn
              apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
              intro j hj; simp only [mem_Icc] at hj ⊢
              exact ⟨hj.1, hj.2.trans (Nat.div_le_self N a)⟩
    _ = N * Hn N ^ 3 * ∑ a ∈ Icc 1 N, (a.divisors.card : ℝ) ^ 2 / a := by
        rw [mul_sum]; apply sum_congr rfl; intro a _; ring
    _ ≤ N * Hn N ^ 3 * Hn N ^ 4 :=
        mul_le_mul_of_nonneg_left (sum_sq_divisors_div_le N) (by positivity)
theorem divMoment3 : DivMoment3 := by
  refine ⟨1, fun N _ => ?_⟩
  refine (sum_cube_divisors_le N).trans ?_
  have h3 := pow_le_pow_left₀ (Hn_nonneg N) (Hn_le N) 3
  have h4 := pow_le_pow_left₀ (Hn_nonneg N) (Hn_le N) 4
  have hP : 0 ≤ Hn N ^ 4 := by have := Hn_nonneg N; positivity
  calc (N : ℝ) * Hn N ^ 3 * Hn N ^ 4 ≤ N * (1 + Real.log N) ^ 3 * (1 + Real.log N) ^ 4 := by
        gcongr
    _ = 1 * N * (1 + Real.log N) ^ 7 := by ring
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Theorem2
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset Filter
open scoped ArithmeticFunction.vonMangoldt
open scoped Classical
theorem apSum_DeltaQ (Q x : ℝ) (k l : ℕ) :
    apSum (DeltaQ Q) x k l = apSum (LambdaQ Q) x k l - psi x k l := by
  unfold apSum DeltaQ psi; rw [sum_sub_distrib]
theorem inner_bound (x Q K1 : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (h6 : ∀ l : ℕ, Nat.Coprime l k →
      |apSum (LambdaQ Q) x k l - x / (Nat.totient k : ℝ)| ≤
        K1 * (Q * Real.log x ^ 2 + x * Real.log x / (k * Q) * (k.divisors.card : ℝ))) :
    ∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k), |psi x k l - x / (Nat.totient k : ℝ)|
      ≤ delta1 x k Q + k * (K1 * (Q * Real.log x ^ 2 +
          x * Real.log x / (k * Q) * (k.divisors.card : ℝ))) := by
  set R := K1 * (Q * Real.log x ^ 2 + x * Real.log x / (k * Q) * (k.divisors.card : ℝ))
  have hR : 0 ≤ R := (abs_nonneg _).trans (h6 1 (Nat.coprime_one_left k))
  have step : ∀ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k),
      |psi x k l - x / (Nat.totient k : ℝ)| ≤ |apSum (DeltaQ Q) x k l| + R := by
    intro l hl
    have hc := (mem_filter.mp hl).2
    have e : psi x k l - x / (Nat.totient k : ℝ) =
        -(apSum (DeltaQ Q) x k l) + (apSum (LambdaQ Q) x k l - x / (Nat.totient k : ℝ)) := by
      rw [apSum_DeltaQ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add le_rfl (h6 l hc)
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  apply add_le_add
  · unfold delta1
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  · apply mul_le_mul_of_nonneg_right _ hR
    have := card_filter_le (Icc 1 k) (fun l => Nat.Coprime l k)
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    exact_mod_cast this
theorem one_le_log_of_three_le (x : ℝ) (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith
theorem final_algebra (x L C C2 K1 : ℝ) (hx : 0 < x) (hL : 1 ≤ L) (hC : 0 < C) :
    Mpt * x * L * (C2 * x * (L ^ (2 * C / 3)) ^ (-(1 : ℝ) / 2) * L ^ 7 +
      |K1| * (x * L ^ (-C) * L ^ (2 * C / 3) * L ^ 2 + x * L / L ^ (2 * C / 3) * (4 * L ^ 2)))
    ≤ Mpt * (|C2| + 5 * |K1|) * x ^ 2 * L ^ (8 - C / 3) := by
  have hL0 : 0 < L := by linarith
  have hM := Mpt_pos
  have r7 : L ^ 7 = L ^ (7 : ℝ) := (rpow_natCast L 7).symm
  have r2 : L ^ 2 = L ^ (2 : ℝ) := (rpow_natCast L 2).symm
  have rQ : (L ^ (2 * C / 3)) ^ (-(1 : ℝ) / 2) = L ^ (-(C / 3)) := by
    rw [← rpow_mul hL0.le]; congr 1; ring
  have rinv : x * L / L ^ (2 * C / 3) = x * L * L ^ (-(2 * C / 3)) := by
    rw [rpow_neg hL0.le, div_eq_mul_inv]
  have e1 : L * (L ^ (-(C / 3)) * L ^ (7 : ℝ)) = L ^ (8 - C / 3) := by
    calc L * (L ^ (-(C / 3)) * L ^ (7 : ℝ)) = L ^ (1 : ℝ) * L ^ (-(C / 3)) * L ^ (7 : ℝ) := by
          rw [rpow_one]; ring
      _ = L ^ ((1 : ℝ) + -(C / 3) + 7) := by rw [rpow_add hL0, rpow_add hL0]
      _ = _ := by congr 1; ring
  have e2 : L * (L ^ (-C) * L ^ (2 * C / 3) * L ^ (2 : ℝ)) = L ^ (3 - C / 3) := by
    calc L * (L ^ (-C) * L ^ (2 * C / 3) * L ^ (2 : ℝ))
          = L ^ (1 : ℝ) * L ^ (-C) * L ^ (2 * C / 3) * L ^ (2 : ℝ) := by rw [rpow_one]; ring
      _ = L ^ ((1 : ℝ) + -C + 2 * C / 3 + 2) := by
          rw [rpow_add hL0, rpow_add hL0, rpow_add hL0]
      _ = _ := by congr 1; ring
  have e3 : L * (L * L ^ (-(2 * C / 3)) * L ^ (2 : ℝ)) = L ^ (4 - 2 * C / 3) := by
    calc L * (L * L ^ (-(2 * C / 3)) * L ^ (2 : ℝ))
          = L ^ (1 : ℝ) * L ^ (1 : ℝ) * L ^ (-(2 * C / 3)) * L ^ (2 : ℝ) := by
          rw [rpow_one]; ring
      _ = L ^ ((1 : ℝ) + 1 + -(2 * C / 3) + 2) := by
          rw [rpow_add hL0, rpow_add hL0, rpow_add hL0]
      _ = _ := by congr 1; ring
  have m1 : L ^ (3 - C / 3) ≤ L ^ (8 - C / 3) := rpow_le_rpow_of_exponent_le hL (by linarith)
  have m2 : L ^ (4 - 2 * C / 3) ≤ L ^ (8 - C / 3) := rpow_le_rpow_of_exponent_le hL (by linarith)
  have hP : 0 ≤ L ^ (8 - C / 3) := (rpow_pos_of_pos hL0 _).le
  have hK : 0 ≤ |K1| := abs_nonneg _
  have expand : Mpt * x * L * (C2 * x * (L ^ (2 * C / 3)) ^ (-(1 : ℝ) / 2) * L ^ 7 +
      |K1| * (x * L ^ (-C) * L ^ (2 * C / 3) * L ^ 2 + x * L / L ^ (2 * C / 3) * (4 * L ^ 2)))
      = Mpt * x ^ 2 * (C2 * (L * (L ^ (-(C / 3)) * L ^ (7 : ℝ))) +
        |K1| * (L * (L ^ (-C) * L ^ (2 * C / 3) * L ^ (2 : ℝ))) +
        4 * |K1| * (L * (L * L ^ (-(2 * C / 3)) * L ^ (2 : ℝ)))) := by
    rw [rQ, rinv, r7, r2]; ring
  rw [expand, e1, e2, e3]
  have hC2 : C2 * L ^ (8 - C / 3) ≤ |C2| * L ^ (8 - C / 3) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hP
  have hx2 : 0 ≤ Mpt * x ^ 2 := by positivity
  calc Mpt * x ^ 2 * (C2 * L ^ (8 - C / 3) + |K1| * L ^ (3 - C / 3) + 4 * |K1| * L ^ (4 - 2 * C / 3))
      ≤ Mpt * x ^ 2 * (|C2| * L ^ (8 - C / 3) + |K1| * L ^ (8 - C / 3) +
          4 * |K1| * L ^ (8 - C / 3)) := by
        apply mul_le_mul_of_nonneg_left _ hx2
        have := mul_le_mul_of_nonneg_left m1 hK
        have := mul_le_mul_of_nonneg_left m2 hK
        linarith
    _ = _ := by ring
theorem big_range (C : ℝ) (hC : 0 < C) (C2 K1 : ℝ)
    (hL2 : ∀ x : ℝ, 2 ≤ x → ∀ K : ℝ, K ≤ x / Real.log x ^ (2 * C / 3) →
      ∑ k ∈ Icc 1 ⌊K⌋₊, delta1 x k (Real.log x ^ (2 * C / 3)) / k ≤
        C2 * x * (Real.log x ^ (2 * C / 3)) ^ (-(1 : ℝ) / 2) * Real.log x ^ 7)
    (hL6 : ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      Nat.Coprime l k →
        |apSum (LambdaQ Q) x k l - x / (Nat.totient k : ℝ)| ≤
          K1 * (Q * Real.log x ^ 2 + x * Real.log x / (k * Q) * (k.divisors.card : ℝ)))
    (x : ℝ) (hx3 : 3 ≤ x) (hQx : Real.log x ^ (2 * C / 3) ≤ x) :
    ∑ k ∈ Icc 1 ⌊x * Real.log x ^ (-C)⌋₊, ∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k),
      (psi x k l - x / (Nat.totient k : ℝ)) ^ 2
      ≤ Mpt * (|C2| + 5 * |K1|) * x ^ 2 * Real.log x ^ (8 - C / 3) := by
  have hx0 : 0 < x := by linarith
  have hL1 := one_le_log_of_three_le x hx3
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  set Q := L ^ (2 * C / 3) with hQdef
  have hQ1 : 1 ≤ Q := one_le_rpow hL1 (by positivity)
  have hQ0 : 0 < Q := by linarith
  set Kr := x * L ^ (-C) with hKrdef
  have hLC : L ^ (-C) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hKr0 : 0 ≤ Kr := by positivity
  have hKrx : Kr ≤ x := by
    calc Kr = x * L ^ (-C) := rfl
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left hLC hx0.le
      _ = x := mul_one x
  have hKrQ : Kr ≤ x / Q := by
    rw [hQdef, div_eq_mul_inv, ← rpow_neg hL0.le]
    apply mul_le_mul_of_nonneg_left _ hx0.le
    exact rpow_le_rpow_of_exponent_le hL1 (by linarith)
  set N := ⌊Kr⌋₊ with hNdef
  have hkx : ∀ k ∈ Icc 1 N, (k : ℝ) ≤ x := by
    intro k hk
    have := (mem_Icc.mp hk).2
    exact (Nat.cast_le.mpr this).trans ((Nat.floor_le hKr0).trans hKrx)
  have hsq : ∀ k ∈ Icc 1 N, ∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k),
      (psi x k l - x / (Nat.totient k : ℝ)) ^ 2 ≤ Mpt * x * L / k *
      ∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k), |psi x k l - x / (Nat.totient k : ℝ)| := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    rw [mul_sum]
    apply sum_le_sum
    intro l _
    have hb := abs_err_le x hL1 k l hk1 (hkx k hk)
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have hin : ∀ k ∈ Icc 1 N, (∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k),
      |psi x k l - x / (Nat.totient k : ℝ)|) / k ≤ delta1 x k Q / k +
      |K1| * (Q * L ^ 2 + x * L / Q * ((k.divisors.card : ℝ) / k)) := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hb := inner_bound x Q K1 k hk1 (fun l hl => hL6 x (by linarith) Q hQ1 hQx k l hk1 (hkx k hk) hl)
    have hpos : 0 ≤ Q * L ^ 2 + x * L / (k * Q) * (k.divisors.card : ℝ) := by positivity
    have hK : K1 * (Q * L ^ 2 + x * L / (k * Q) * (k.divisors.card : ℝ)) ≤
        |K1| * (Q * L ^ 2 + x * L / (k * Q) * (k.divisors.card : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hpos
    rw [div_le_iff₀ hkpos]
    have e : (delta1 x k Q / k + |K1| * (Q * L ^ 2 + x * L / Q * ((k.divisors.card : ℝ) / k))) * k
        = delta1 x k Q + k * (|K1| * (Q * L ^ 2 + x * L / (k * Q) * (k.divisors.card : ℝ))) := by
      field_simp
    rw [e]
    nlinarith
  have hdiv : ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) / k ≤ 4 * L ^ 2 := by
    refine (sum_divisors_div_le_log N).trans ?_
    have hlogN : Real.log N ≤ L := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h]; simp; linarith
      · exact Real.log_le_log (by exact_mod_cast h) ((Nat.floor_le hKr0).trans hKrx)
    have : 0 ≤ 1 + Real.log N := by
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [h]; simp
      · have := Real.log_nonneg (by exact_mod_cast h : (1 : ℝ) ≤ N); linarith
    nlinarith
  have hNle : (N : ℝ) ≤ Kr := Nat.floor_le hKr0
  have hL2' := hL2 x (by linarith) Kr hKrQ
  have hT : ∑ k ∈ Icc 1 N, (∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k),
      |psi x k l - x / (Nat.totient k : ℝ)|) / k ≤
      C2 * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 +
      |K1| * (Kr * Q * L ^ 2 + x * L / Q * (4 * L ^ 2)) := by
    refine (sum_le_sum hin).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    apply add_le_add hL2'
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have h1 : (#(Icc 1 N) : ℝ) * (Q * L ^ 2) ≤ Kr * Q * L ^ 2 := by
      simp only [Nat.card_Icc, add_tsub_cancel_right]
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hNle (by positivity)
    have h2 : x * L / Q * ∑ k ∈ Icc 1 N, (k.divisors.card : ℝ) / k ≤ x * L / Q * (4 * L ^ 2) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    linarith
  calc _ ≤ ∑ k ∈ Icc 1 N, Mpt * x * L / k *
        ∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k), |psi x k l - x / (Nat.totient k : ℝ)| :=
          sum_le_sum hsq
    _ = Mpt * x * L * ∑ k ∈ Icc 1 N, (∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k),
          |psi x k l - x / (Nat.totient k : ℝ)|) / k := by
          rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    _ ≤ Mpt * x * L * (C2 * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 +
          |K1| * (Kr * Q * L ^ 2 + x * L / Q * (4 * L ^ 2))) :=
          mul_le_mul_of_nonneg_left hT (by have := Mpt_pos; positivity)
    _ ≤ _ := final_algebra x L C C2 K1 hx0 hL1 hC
theorem small_range (C : ℝ) (hC : 0 < C) (X0 : ℝ) : ∃ Ks : ℝ, ∀ x : ℝ, 2 ≤ x → x ≤ X0 →
    ∑ k ∈ Icc 1 ⌊x * Real.log x ^ (-C)⌋₊, ∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k),
      (psi x k l - x / (Nat.totient k : ℝ)) ^ 2 ≤ Ks * x ^ 2 * Real.log x ^ (8 - C / 3) := by
  set e := 8 - C / 3
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  set LX := Real.log (max X0 2)
  have hLX : l2 ≤ LX := Real.log_le_log (by norm_num) (le_max_right _ _)
  have hLX0 : 0 < LX := by linarith
  set A := LX * (max X0 2 + 1) + max X0 2
  set Nb := max X0 2 * l2 ^ (-C)
  set m := min (l2 ^ e) (LX ^ e)
  have hm : 0 < m := lt_min (rpow_pos_of_pos hl2 _) (rpow_pos_of_pos hLX0 _)
  refine ⟨Nb ^ 2 * A ^ 2 / (4 * m), ?_⟩
  intro x hx2 hxX
  have hx0 : 0 < x := by linarith
  have hxM : x ≤ max X0 2 := le_trans hxX (le_max_left _ _)
  set L := Real.log x
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx2
  have hL0 : 0 < L := by linarith
  have hLLX : L ≤ LX := Real.log_le_log hx0 hxM
  have hA0 : 0 ≤ A := by positivity
  have hNb0 : 0 ≤ Nb := by positivity
  set N := ⌊x * L ^ (-C)⌋₊
  have hN : (N : ℝ) ≤ Nb := by
    have h1 : (N : ℝ) ≤ x * L ^ (-C) := Nat.floor_le (by positivity)
    refine h1.trans ?_
    apply mul_le_mul hxM (rpow_le_rpow_of_nonpos hl2 hL2 (by linarith)) (by positivity)
      (by positivity)
  have hterm : ∀ k ∈ Icc 1 N, ∀ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k),
      (psi x k l - x / (Nat.totient k : ℝ)) ^ 2 ≤ A ^ 2 := by
    intro k hk l _
    have hk1 := (mem_Icc.mp hk).1
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hφ : (1 : ℝ) ≤ Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hψ0 := psi_nonneg x k l
    have hψ := psi_le x (by linarith) k l hk1
    have hxk : x / k ≤ x := div_le_self hx0.le hkR
    have hxφ : x / (Nat.totient k : ℝ) ≤ x := div_le_self hx0.le hφ
    have hxφ0 : 0 ≤ x / (Nat.totient k : ℝ) := by positivity
    have hψA : psi x k l ≤ LX * (max X0 2 + 1) := by
      refine hψ.trans ?_
      apply mul_le_mul hLLX (by linarith) (by positivity) hLX0.le
    have habs : |psi x k l - x / (Nat.totient k : ℝ)| ≤ A := by
      rw [abs_le]; constructor <;> linarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcount : ∑ k ∈ Icc 1 N, ∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k),
      (psi x k l - x / (Nat.totient k : ℝ)) ^ 2 ≤ (N : ℝ) * ((N : ℝ) * A ^ 2) := by
    have : ∀ k ∈ Icc 1 N, ∑ l ∈ (Icc 1 k).filter (fun l => Nat.Coprime l k),
        (psi x k l - x / (Nat.totient k : ℝ)) ^ 2 ≤ (N : ℝ) * A ^ 2 := by
      intro k hk
      refine (sum_le_sum (hterm k hk)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h1 := card_filter_le (Icc 1 k) (fun l => Nat.Coprime l k)
      simp only [Nat.card_Icc, add_tsub_cancel_right] at h1
      have h2 := (mem_Icc.mp hk).2
      exact_mod_cast h1.trans h2
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]; simp
  have hLe : m ≤ L ^ e := by
    rcases le_or_gt 0 e with he | he
    · exact (min_le_left _ _).trans (rpow_le_rpow hl2.le hL2 he)
    · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos hL0 hLLX he.le)
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hNN : (N : ℝ) * ((N : ℝ) * A ^ 2) ≤ Nb ^ 2 * A ^ 2 := by
    have := mul_le_mul hN hN hN0 hNb0
    nlinarith [sq_nonneg A]
  refine hcount.trans (hNN.trans ?_)
  have hx4 : 4 ≤ x ^ 2 := by nlinarith
  have hK0 : 0 ≤ Nb ^ 2 * A ^ 2 / (4 * m) := by positivity
  calc Nb ^ 2 * A ^ 2 = Nb ^ 2 * A ^ 2 / (4 * m) * (4 * m) := by field_simp
    _ ≤ Nb ^ 2 * A ^ 2 / (4 * m) * (x ^ 2 * L ^ e) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        exact mul_le_mul hx4 hLe hm.le (by positivity)
    _ = _ := by ring
theorem theorem2_of (h6 : Lemma1_6) (h2 : Lemma2) : Theorem2 := by
  intro C hC
  obtain ⟨C2, hC2⟩ := h2 (2 * C / 3) (by positivity)
  obtain ⟨K1, hK1⟩ := h6
  have hev := (isLittleO_log_rpow_rpow_atTop (2 * C / 3) one_pos).bound one_pos
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp hev
  set X0 := max X1 3
  obtain ⟨Ks, hKs⟩ := small_range C hC X0
  refine ⟨max Ks (Mpt * (|C2| + 5 * |K1|)), ?_⟩
  intro x hx2
  have hpos : 0 ≤ x ^ 2 * Real.log x ^ (8 - C / 3) := by
    have := Real.log_pos (by linarith : (1 : ℝ) < x)
    positivity
  rcases le_or_gt x X0 with hx | hx
  · refine (hKs x hx2 hx).trans ?_
    rw [mul_assoc, mul_assoc (max _ _)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  · have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx.le
    have hxX1 : X1 ≤ x := le_trans (le_max_left _ _) hx.le
    have hQx : Real.log x ^ (2 * C / 3) ≤ x := by
      have := hX1 x hxX1
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, rpow_one, abs_of_pos (by linarith : (0:ℝ) < x)] at this
      exact (le_abs_self _).trans this
    refine (big_range C hC C2 K1 hC2 hK1 x hx3 hQx).trans ?_
    rw [mul_assoc, mul_assoc (max _ _)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Bound25
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.Moebius
open scoped Classical
theorem divisors_gcd_eq (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    (n.gcd q).divisors = n.divisors.filter (· ∣ q) := by
  ext d
  simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left q (by omega)).ne'⟩
theorem inv_totient_le (Q : ℝ) (q : ℕ) (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Q) :
    (Nat.totient q : ℝ)⁻¹ ≤ Real.exp 1 * (1 + Real.log Q / Real.log 2) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hl2 := Real.log_pos one_lt_two
  have h1 := div_totient_le q hq
  have hω : (q.primeFactors.card : ℝ) ≤ Real.log Q / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    exact (card_primeFactors_mul_log_two_le q hq).trans (Real.log_le_log hqR hqQ)
  have h2 : (q : ℝ) / Nat.totient q ≤ Real.exp 1 * (1 + Real.log Q / Real.log 2) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le)
  rw [le_div_iff₀ hqR]
  calc (Nat.totient q : ℝ)⁻¹ * q = q / Nat.totient q := by field_simp
    _ ≤ _ := h2
theorem bound2_5 : Bound2_5 := by
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  refine ⟨2 * Real.exp 1 * (1 + 1 / l2) / l2, ?_⟩
  intro Q hQ n hn
  set F := ⌊Q⌋₊
  set ℓ := Real.log Q
  have hℓ : l2 ≤ ℓ := Real.log_le_log (by norm_num) hQ
  have hℓ0 : 0 < ℓ := by linarith
  set E := Real.exp 1 * (1 + ℓ / l2)
  have hE : 0 ≤ E := by positivity
  have hF : (F : ℝ) ≤ Q := Nat.floor_le (by linarith)
  unfold LambdaQ
  have hterm : ∀ q ∈ Icc 1 F, |((μ q : ℝ) ^ 2 / (Nat.totient q : ℝ)) *
      ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| ≤
      ∑ d ∈ n.divisors.filter (· ∣ q), (d : ℝ) * (E / q) := by
    intro q hq
    have hq1 := (mem_Icc.mp hq).1
    have hqQ : (q : ℝ) ≤ Q := le_trans (by exact_mod_cast (mem_Icc.mp hq).2) hF
    have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hμ : (μ q : ℝ) ^ 2 ≤ 1 := by
      have h' : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      nlinarith [abs_nonneg (μ q : ℝ), sq_abs (μ q : ℝ)]
    have hc : 0 ≤ (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) := by positivity
    have hc1 : (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) ≤ E / q := by
      calc (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) ≤ 1 / (Nat.totient q : ℝ) :=
            div_le_div_of_nonneg_right hμ hφ.le
        _ = (Nat.totient q : ℝ)⁻¹ := one_div _
        _ ≤ E / q := inv_totient_le Q q hq1 hqQ
    have hsum : |∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| ≤
        ∑ d ∈ n.divisors.filter (· ∣ q), (d : ℝ) := by
      rw [divisors_gcd_eq n q hn hq1]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d _ => ?_))
      rw [abs_mul, Nat.abs_cast]
      have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      nlinarith [abs_nonneg (μ d : ℝ), (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    rw [abs_mul, abs_of_nonneg hc, ← sum_mul]
    rw [mul_comm]
    exact mul_le_mul hsum hc1 hc (sum_nonneg (fun _ _ => by positivity))
  calc _ ≤ ∑ q ∈ Icc 1 F, |((μ q : ℝ) ^ 2 / (Nat.totient q : ℝ)) *
        ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Icc 1 F, ∑ d ∈ n.divisors.filter (· ∣ q), (d : ℝ) * (E / q) := sum_le_sum hterm
    _ = ∑ d ∈ n.divisors, (d : ℝ) * (E * ∑ q ∈ (Icc 1 F).filter (d ∣ ·), (q : ℝ)⁻¹) := by
        rw [Finset.sum_comm' (t' := n.divisors) (s' := fun d => (Icc 1 F).filter (d ∣ ·))]
        · apply sum_congr rfl; intro d _
          rw [mul_sum, mul_sum]; apply sum_congr rfl; intro q _; ring
        · intro q d; simp only [mem_filter]; tauto
    _ ≤ ∑ d ∈ n.divisors, (d : ℝ) * (E * (Hn F / d)) := by
        apply sum_le_sum; intro d hd
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (sum_inv_multiples_le F d hd1) hE
    _ = (n.divisors.card : ℝ) * (E * Hn F) := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_mul]
        apply sum_congr rfl; intro d hd
        have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
        field_simp
        push_cast; ring
    _ ≤ (n.divisors.card : ℝ) * (E * (1 + ℓ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hE
        refine (Hn_le F).trans ?_
        have : Real.log F ≤ ℓ := by
          rcases Nat.eq_zero_or_pos F with h | h
          · rw [h]; simp; linarith
          · exact Real.log_le_log (by exact_mod_cast h) hF
        linarith
    _ ≤ (n.divisors.card : ℝ) * (2 * Real.exp 1 * (1 + 1 / l2) / l2 * ℓ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 : 1 + ℓ / l2 ≤ 2 * ℓ / l2 := by
          have : 1 ≤ ℓ / l2 := by rw [le_div_iff₀ hl2]; linarith
          have e : 2 * ℓ / l2 = ℓ / l2 + ℓ / l2 := by ring
          linarith
        have h2 : 1 + ℓ ≤ (1 + 1 / l2) * ℓ := by
          have : 1 ≤ ℓ / l2 := by rw [le_div_iff₀ hl2]; linarith
          have e : (1 + 1 / l2) * ℓ = ℓ + ℓ / l2 := by field_simp
          linarith
        have he := Real.exp_pos 1
        calc E * (1 + ℓ) ≤ (Real.exp 1 * (2 * ℓ / l2)) * ((1 + 1 / l2) * ℓ) := by
              apply mul_le_mul _ h2 (by linarith) (by positivity)
              exact mul_le_mul_of_nonneg_left h1 he.le
          _ = _ := by field_simp
    _ = _ := by ring
theorem theorem2_of_lemma1_only (h6 : Lemma1_6) (h7 : Lemma1_7) : Theorem2 :=
  theorem2_of h6 (lemma2_of h7 bound2_5 divMoment2 divMoment3)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Lemma1
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem modEq_lcm_iff {a b m n : ℕ} :
    a ≡ b [MOD m] ∧ a ≡ b [MOD n] ↔ a ≡ b [MOD Nat.lcm m n] := by
  rcases le_total a b with h | h
  · rw [Nat.modEq_iff_dvd' h, Nat.modEq_iff_dvd' h, Nat.modEq_iff_dvd' h, Nat.lcm_dvd_iff]
  · rw [Nat.ModEq.comm (n := m), Nat.ModEq.comm (n := n), Nat.ModEq.comm (n := Nat.lcm m n),
      Nat.modEq_iff_dvd' h, Nat.modEq_iff_dvd' h, Nat.modEq_iff_dvd' h, Nat.lcm_dvd_iff]
theorem card_residue_ge (N m r : ℕ) (hm : 1 ≤ m) :
    N / m ≤ ((Icc 1 N).filter (fun n => n % m = r % m)).card := by
  set r' := if r % m = 0 then m else r % m
  have hr'1 : 1 ≤ r' := by
    simp only [r']; split_ifs with h <;> omega
  have hr'm : r' ≤ m := by
    simp only [r']; split_ifs with h
    · exact le_rfl
    · exact (Nat.mod_lt r (by omega)).le
  have hr'mod : r' % m = r % m := by
    simp only [r']; split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_mod r m
  have : (Icc 1 (N / m)).card ≤ ((Icc 1 N).filter (fun n => n % m = r % m)).card := by
    apply card_le_card_of_injOn (fun j => m * (j - 1) + r')
    · intro j hj
      simp only [coe_Icc, Set.mem_Icc] at hj
      simp only [coe_filter, mem_Icc, Set.mem_setOf_eq]
      have h1 : m * (j - 1) + r' ≤ m * j := by
        have : m * j = m * (j - 1) + m := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      have h2 : m * j ≤ N := by
        have := Nat.mul_div_le N m
        calc m * j ≤ m * (N / m) := Nat.mul_le_mul_left _ hj.2
          _ ≤ N := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self N m
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.mul_add_mod, hr'mod]
    · intro a ha b hb hab
      simp only [coe_Icc, Set.mem_Icc] at ha hb
      simp only at hab
      have := Nat.eq_of_mul_eq_mul_left (show 0 < m by omega) (by omega : m * (a - 1) = m * (b - 1))
      omega
  simpa using this
def cnt (x : ℝ) (k l d : ℕ) : ℕ :=
  ((Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k ∧ d ∣ n)).card
theorem cnt_eq_zero (x : ℝ) (k l d : ℕ) (h : ¬ Nat.gcd d k ∣ l) : cnt x k l d = 0 := by
  unfold cnt
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro n _ ⟨h1, h2⟩
  apply h
  have hg1 : Nat.gcd d k ∣ n := (Nat.gcd_dvd_left d k).trans h2
  have hmod : n ≡ l [MOD Nat.gcd d k] := Nat.ModEq.of_dvd (Nat.gcd_dvd_right d k) h1
  exact (Nat.dvd_iff_mod_eq_zero.mpr ((Nat.mod_eq_zero_of_dvd hg1).symm.trans hmod).symm)
theorem abs_cnt_sub_le (x : ℝ) (hx : 1 ≤ x) (k l d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (h : Nat.gcd d k ∣ l) :
    |(cnt x k l d : ℝ) - x * Nat.gcd d k / (d * k)| ≤ 2 := by
  set m := Nat.lcm d k
  have hm1 : 1 ≤ m := Nat.lcm_pos hd hk
  have hcr : 0 ≡ l [MOD Nat.gcd d k] := by
    rw [Nat.ModEq, Nat.zero_mod, eq_comm]; exact Nat.mod_eq_zero_of_dvd h
  obtain ⟨n0, hn0d, hn0k⟩ := Nat.chineseRemainder' hcr
  have hiff : ∀ n, (n % k = l % k ∧ d ∣ n) ↔ n % m = n0 % m := by
    intro n
    have e1 : (n % k = l % k) ↔ n ≡ n0 [MOD k] := by
      constructor
      · intro h1; exact (h1 : n ≡ l [MOD k]).trans hn0k.symm
      · intro h1; exact h1.trans hn0k
    have e2 : d ∣ n ↔ n ≡ n0 [MOD d] := by
      constructor
      · intro h1; exact ((Nat.modEq_zero_iff_dvd.mpr h1)).trans hn0d.symm
      · intro h1; exact Nat.modEq_zero_iff_dvd.mp (h1.trans hn0d)
    rw [e1, e2, and_comm]
    exact modEq_lcm_iff
  have hc : cnt x k l d = ((Icc 1 ⌊x⌋₊).filter (fun n => n % m = n0 % m)).card := by
    unfold cnt; congr 1; ext n; simp only [mem_filter]; rw [hiff]
  have hup := card_residue_le ⌊x⌋₊ m (n0 % m) hm1
  have hlo := card_residue_ge ⌊x⌋₊ m n0 hm1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hgl : (Nat.gcd d k : ℝ) * m = d * k := by exact_mod_cast Nat.gcd_mul_lcm d k
  have hdk : x * Nat.gcd d k / (d * k) = x / m := by
    have : (d : ℝ) * k ≠ 0 := by positivity
    rw [← hgl]; field_simp
  rw [hdk, hc]
  have hfl1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hfl2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hq1 : ((⌊x⌋₊ / m : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / m := Nat.cast_div_le
  have hq2 : (⌊x⌋₊ : ℝ) / m - 1 < ((⌊x⌋₊ / m : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := ⌊x⌋₊) hm1
    have h' : (⌊x⌋₊ : ℝ) < ((⌊x⌋₊ / m : ℕ) : ℝ) * m + m := by exact_mod_cast this
    rw [div_sub_one hmR.ne', div_lt_iff₀ hmR]; linarith
  have hxm1 : x / m - (⌊x⌋₊ : ℝ) / m ≤ 1 := by
    rw [← sub_div, div_le_one hmR]
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  have hxm0 : (⌊x⌋₊ : ℝ) / m ≤ x / m := div_le_div_of_nonneg_right hfl1 hmR.le
  have hupR : (((Icc 1 ⌊x⌋₊).filter (fun n => n % m = n0 % m)).card : ℝ) ≤
      ((⌊x⌋₊ / m : ℕ) : ℝ) + 1 := by exact_mod_cast hup
  have hloR : ((⌊x⌋₊ / m : ℕ) : ℝ) ≤
      (((Icc 1 ⌊x⌋₊).filter (fun n => n % m = n0 % m)).card : ℝ) := by exact_mod_cast hlo
  rw [abs_le]; constructor <;> linarith
def hfun (k l : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d = 0 then 0 else if Nat.gcd d k ∣ l then (Nat.gcd d k : ℝ) else 0, by simp⟩
theorem hfun_apply (k l d : ℕ) (hd : d ≠ 0) :
    hfun k l d = if Nat.gcd d k ∣ l then (Nat.gcd d k : ℝ) else 0 := by
  simp [hfun, hd]
theorem hfun_mult (k l : ℕ) : (hfun k l).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [hfun], fun {m n} hm hn hmn => ?_⟩
  rw [hfun_apply _ _ _ (mul_ne_zero hm hn), hfun_apply _ _ _ hm, hfun_apply _ _ _ hn]
  have hg : Nat.gcd (m * n) k = Nat.gcd m k * Nat.gcd n k := by
    rw [Nat.gcd_comm, Nat.Coprime.gcd_mul k hmn, Nat.gcd_comm k m, Nat.gcd_comm k n]
  have hcop : Nat.Coprime (Nat.gcd m k) (Nat.gcd n k) :=
    Nat.Coprime.of_dvd (Nat.gcd_dvd_left m k) (Nat.gcd_dvd_left n k) hmn
  rw [hg]
  by_cases h1 : Nat.gcd m k ∣ l <;> by_cases h2 : Nat.gcd n k ∣ l
  · rw [if_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h2), if_pos h1, if_pos h2]; push_cast; ring
  · rw [if_neg (fun h => h2 ((Nat.dvd_mul_left _ _).trans h)), if_pos h1, if_neg h2]; ring
  · rw [if_neg (fun h => h1 ((Nat.dvd_mul_right _ _).trans h)), if_neg h1]; ring
  · rw [if_neg (fun h => h1 ((Nat.dvd_mul_right _ _).trans h)), if_neg h1]; ring
def Gfun (k l q : ℕ) : ℝ := ∑ d ∈ q.divisors, (μ d : ℝ) * hfun k l d
theorem Gfun_eq_prod (k l q : ℕ) (hq : Squarefree q) :
    Gfun k l q = ∏ p ∈ q.primeFactors, (1 - hfun k l p) := by
  unfold Gfun
  rw [(hfun_mult k l).prodPrimeFactors_one_sub_of_squarefree _ hq]
theorem hfun_prime_not_dvd (k l p : ℕ) (hp : p.Prime) (hpk : ¬ p ∣ k) : hfun k l p = 1 := by
  rw [hfun_apply _ _ _ hp.ne_zero]
  have : Nat.gcd p k = 1 := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpk)).symm
    |> fun h => by rw [Nat.gcd_comm]; exact (Nat.Coprime.symm (by
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hpk))
  rw [this]; simp
theorem hfun_prime_dvd (k l p : ℕ) (hp : p.Prime) (hpk : p ∣ k) :
    hfun k l p = if p ∣ l then (p : ℝ) else 0 := by
  rw [hfun_apply _ _ _ hp.ne_zero, Nat.gcd_eq_left hpk]
theorem sum_sqfree_divisors_prod (k : ℕ) (hk : k ≠ 0) (c : ℕ → ℝ) :
    ∑ q ∈ k.divisors.filter Squarefree, ∏ p ∈ q.primeFactors, c p =
      ∏ p ∈ k.primeFactors, (1 + c p) := by
  rw [Nat.sum_divisors_filter_squarefree hk, prod_one_add]
  have e : (UniqueFactorizationMonoid.normalizedFactors k).toFinset = k.primeFactors := by
    rw [Nat.factors_eq]; rfl
  rw [e]
  apply sum_congr rfl
  intro t ht
  rw [mem_powerset] at ht
  have hprime : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (ht hp)
  have : t.val.prod = ∏ p ∈ t, p := by rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  rw [this, Nat.primeFactors_prod hprime]
theorem div_totient_eq_prod (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hP : ∀ p ∈ q.primeFactors, (2 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have keyR : (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) =
      (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors q)
    push_cast at this
    rw [this]; congr 1; apply prod_congr rfl; intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_le
    push_cast [this]; ring
  have hpos : (0 : ℝ) < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) :=
    prod_pos (fun p hp => by linarith [hP p hp])
  rw [prod_div_distrib, div_eq_div_iff hφ.ne' hpos.ne']
  linarith [keyR]
theorem totient_eq_prod_of_squarefree (q : ℕ) (hq : Squarefree q) :
    (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq.ne_zero
  have h1 := div_totient_eq_prod q hq1
  have hP : ∀ p ∈ q.primeFactors, (2 : ℝ) ≤ p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hpos : (0 : ℝ) < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) :=
    prod_pos (fun p hp => by linarith [hP p hp])
  have hqP : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hq)
    push_cast at this; exact this.symm
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  rw [prod_div_distrib, ← hqP, div_eq_div_iff hφ.ne' hpos.ne'] at h1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  nlinarith
def wfun (k l p : ℕ) : ℝ := (1 - hfun k l p) / ((p : ℝ) - 1)
theorem term_eq (k l q : ℕ) (hq : 1 ≤ q) :
    (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) * Gfun k l q =
      if Squarefree q then ∏ p ∈ q.primeFactors, wfun k l p else 0 := by
  split_ifs with hsq
  · rw [Gfun_eq_prod k l q hsq, totient_eq_prod_of_squarefree q hsq,
      ArithmeticFunction.moebius_apply_of_squarefree hsq]
    unfold wfun
    rw [prod_div_distrib]
    push_cast
    rw [← pow_mul, show (ArithmeticFunction.cardFactors q * 2) =
      2 * ArithmeticFunction.cardFactors q by ring, pow_mul]
    simp only [neg_one_sq, one_pow, one_div]
    rw [div_eq_inv_mul]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
theorem prod_wfun_eq_zero (k l q : ℕ) (hk : k ≠ 0) (hq : Squarefree q) (hqk : ¬ q ∣ k) :
    ∏ p ∈ q.primeFactors, wfun k l p = 0 := by
  have : ∃ p ∈ q.primeFactors, ¬ p ∣ k := by
    by_contra h; push_neg at h
    apply hqk
    rw [← Nat.prod_primeFactors_of_squarefree hq]
    exact Finset.prod_primes_dvd k (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h
  obtain ⟨p, hp, hpk⟩ := this
  apply prod_eq_zero hp
  unfold wfun
  rw [hfun_prime_not_dvd k l p (Nat.prime_of_mem_primeFactors hp) hpk]; simp
theorem full_sum (k l : ℕ) (hk : 1 ≤ k) :
    ∑ q ∈ k.divisors.filter Squarefree, ∏ p ∈ q.primeFactors, wfun k l p =
      if Nat.Coprime l k then (k : ℝ) / (Nat.totient k : ℝ) else 0 := by
  rw [sum_sqfree_divisors_prod k (by omega)]
  have hw : ∀ p ∈ k.primeFactors, 1 + wfun k l p =
      if p ∣ l then 0 else (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpk := Nat.dvd_of_mem_primeFactors hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    unfold wfun
    rw [hfun_prime_dvd k l p hpr hpk]
    split_ifs with h
    · field_simp; ring
    · field_simp; ring
  rw [prod_congr rfl hw]
  split_ifs with hc
  · rw [div_totient_eq_prod k hk]
    apply prod_congr rfl; intro p hp
    rw [if_neg]
    intro hpl
    have hpk := Nat.dvd_of_mem_primeFactors hp
    have h1 := Nat.dvd_gcd hpl hpk
    rw [Nat.Coprime.gcd_eq_one hc] at h1
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.mp h1)
  · have : ∃ p ∈ k.primeFactors, p ∣ l := by
      by_contra h; push_neg at h
      apply hc
      apply Nat.coprime_of_dvd
      intro p hp hpl hpk
      exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpk, by omega⟩) hpl
    obtain ⟨p, hp, hpl⟩ := this
    exact prod_eq_zero hp (if_pos hpl)
theorem q_mul_abs_prod_wfun_le (k l q : ℕ) (hk : 1 ≤ k) (hq : Squarefree q) (hqk : q ∣ k) :
    (q : ℝ) * |∏ p ∈ q.primeFactors, wfun k l p| ≤
      (Nat.gcd k l : ℝ) * ((q : ℝ) / (Nat.totient q : ℝ)) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq.ne_zero
  have hqP : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hq)
    push_cast at this; exact this.symm
  have hpk : ∀ p ∈ q.primeFactors, p ∣ k := fun p hp => (Nat.dvd_of_mem_primeFactors hp).trans hqk
  have hval : ∀ p ∈ q.primeFactors, (p : ℝ) * |wfun k l p| =
      if p ∣ l then (p : ℝ) else (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    unfold wfun
    rw [hfun_prime_dvd k l p hpr (hpk p hp)]
    split_ifs with h
    · rw [show (1 - (p : ℝ)) / ((p : ℝ) - 1) = -1 by field_simp; ring]; simp
    · rw [sub_zero, abs_of_pos (by apply div_pos one_pos; linarith)]; field_simp
  have hsplit : (q : ℝ) * |∏ p ∈ q.primeFactors, wfun k l p| =
      ∏ p ∈ q.primeFactors, ((p : ℝ) * |wfun k l p|) := by
    rw [abs_prod, hqP, ← prod_mul_distrib]
  rw [hsplit, prod_congr rfl hval, ← prod_filter_mul_prod_filter_not
    q.primeFactors (fun p => p ∣ l)]
  have hA : ∏ p ∈ q.primeFactors.filter (fun p => p ∣ l),
      (if p ∣ l then (p : ℝ) else (p : ℝ) / ((p : ℝ) - 1)) ≤ Nat.gcd k l := by
    rw [prod_congr rfl (fun p hp => if_pos (mem_filter.mp hp).2)]
    have hd : ∏ p ∈ q.primeFactors.filter (fun p => p ∣ l), p ∣ Nat.gcd k l := by
      apply Finset.prod_primes_dvd
      · intro p hp; exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).prime
      · intro p hp
        exact Nat.dvd_gcd (hpk p (mem_filter.mp hp).1) (mem_filter.mp hp).2
    have hg : 0 < Nat.gcd k l := Nat.gcd_pos_of_pos_left l (by omega)
    have := Nat.le_of_dvd hg hd
    have h' : ((∏ p ∈ q.primeFactors.filter (fun p => p ∣ l), p : ℕ) : ℝ) ≤ Nat.gcd k l := by
      exact_mod_cast this
    push_cast at h'; exact h'
  have hB : ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l),
      (if p ∣ l then (p : ℝ) else (p : ℝ) / ((p : ℝ) - 1)) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by
    rw [prod_congr rfl (fun p hp => if_neg (mem_filter.mp hp).2), div_totient_eq_prod q hq1]
    apply prod_le_prod_of_subset_of_one_le (filter_subset _ _)
    · intro p hp
      have h2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
      apply div_nonneg <;> linarith
    · intro p hp _
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [le_div_iff₀ (by linarith)]; linarith
  have hA0 : 0 ≤ ∏ p ∈ q.primeFactors.filter (fun p => p ∣ l),
      (if p ∣ l then (p : ℝ) else (p : ℝ) / ((p : ℝ) - 1)) := by
    apply prod_nonneg; intro p hp
    have h2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
    split_ifs <;> [linarith; (apply div_nonneg <;> linarith)]
  have hB0 : 0 ≤ ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ l),
      (if p ∣ l then (p : ℝ) else (p : ℝ) / ((p : ℝ) - 1)) := by
    apply prod_nonneg; intro p hp
    have h2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
    split_ifs <;> [linarith; (apply div_nonneg <;> linarith)]
  exact mul_le_mul hA hB hB0 (by positivity)
theorem tail_bound (x Q : ℝ) (hQ : 1 ≤ Q) (k l : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x) :
    |∑ q ∈ (k.divisors.filter Squarefree).filter (fun q => ⌊Q⌋₊ < q),
        ∏ p ∈ q.primeFactors, wfun k l p| ≤
      (k.divisors.card : ℝ) * (Nat.gcd k l : ℝ) *
        (Real.exp 1 * (1 + Real.log x / Real.log 2)) / Q := by
  set E := Real.exp 1 * (1 + Real.log x / Real.log 2)
  have hQ0 : 0 < Q := by linarith
  have hE : ∀ q ∈ k.divisors, (q : ℝ) / (Nat.totient q : ℝ) ≤ E := by
    intro q hq
    have hq1 : 1 ≤ q := Nat.pos_of_mem_divisors hq
    have hqk : (q : ℝ) ≤ k := by exact_mod_cast Nat.divisor_le hq
    have := inv_totient_le x q hq1 (hqk.trans hkx)
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
    rw [div_eq_mul_inv, mul_comm]
    calc (Nat.totient q : ℝ)⁻¹ * q ≤ E / q * q := mul_le_mul_of_nonneg_right this hqR.le
      _ = E := by field_simp
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ q ∈ (k.divisors.filter Squarefree).filter (fun q => ⌊Q⌋₊ < q),
        (Nat.gcd k l : ℝ) * E / Q := by
        apply sum_le_sum; intro q hq
        simp only [mem_filter] at hq
        obtain ⟨⟨hqd, hsq⟩, hqF⟩ := hq
        have hq1 : 1 ≤ q := Nat.pos_of_mem_divisors hqd
        have hqQ : Q < q := by
          have := Nat.lt_floor_add_one Q
          have : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hqF
          push_cast at this; linarith
        have h := q_mul_abs_prod_wfun_le k l q hk hsq (Nat.dvd_of_mem_divisors hqd)
        have hg : (0 : ℝ) ≤ Nat.gcd k l := by positivity
        have h2 : (q : ℝ) * |∏ p ∈ q.primeFactors, wfun k l p| ≤ (Nat.gcd k l : ℝ) * E :=
          h.trans (mul_le_mul_of_nonneg_left (hE q hqd) hg)
        rw [le_div_iff₀ hQ0]
        have h0 := abs_nonneg (∏ p ∈ q.primeFactors, wfun k l p)
        nlinarith
    _ ≤ ∑ q ∈ k.divisors, (Nat.gcd k l : ℝ) * E / Q := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq; exact (mem_filter.mp (mem_filter.mp hq).1).1
        · intro q _ _
          have : 0 ≤ E := by
            have := Real.log_pos one_lt_two
            have h1 : (1 : ℝ) ≤ x := le_trans (by exact_mod_cast hk) hkx
            have := Real.log_nonneg h1
            positivity
          positivity
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
theorem main_T (k l : ℕ) (Q : ℝ) (hk : 1 ≤ k) :
    ∑ q ∈ Icc 1 ⌊Q⌋₊, (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) * Gfun k l q =
      (if Nat.Coprime l k then (k : ℝ) / (Nat.totient k : ℝ) else 0) -
        ∑ q ∈ (k.divisors.filter Squarefree).filter (fun q => ⌊Q⌋₊ < q),
          ∏ p ∈ q.primeFactors, wfun k l p := by
  set F := ⌊Q⌋₊
  rw [← full_sum k l hk, ← sum_filter_add_sum_filter_not (k.divisors.filter Squarefree)
    (fun q => F < q), add_sub_cancel_left]
  rw [sum_congr rfl (fun q hq => term_eq k l q (mem_Icc.mp hq).1), ← sum_filter]
  rw [← sum_filter_of_ne (p := fun q => q ∣ k)]
  · apply sum_congr
    · ext q
      simp only [mem_filter, mem_Icc, Nat.mem_divisors, not_lt]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨⟨h4, by omega⟩, h3⟩, h2⟩
      · rintro ⟨⟨⟨h4, _⟩, h3⟩, h2⟩
        exact ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr h3.ne_zero, h2⟩, h3⟩, h4⟩
    · intro _ _; rfl
  · intro q hq hne
    by_contra h
    exact hne (prod_wfun_eq_zero k l q (by omega) (mem_filter.mp hq).2 h)
theorem sigma_le (q : ℕ) (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, (d : ℝ) ≤ q * (1 + Real.log q) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have e : ∑ d ∈ q.divisors, (d : ℝ) = ∑ d ∈ q.divisors, ((q / d : ℕ) : ℝ) := by
    rw [Nat.sum_div_divisors q (fun d => (d : ℝ))]
  rw [e]
  calc ∑ d ∈ q.divisors, ((q / d : ℕ) : ℝ) = ∑ d ∈ q.divisors, (q : ℝ) * (d : ℝ)⁻¹ := by
        apply sum_congr rfl; intro d hd
        rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by exact_mod_cast
          (Nat.pos_of_mem_divisors hd).ne')]
        ring
    _ = q * ∑ d ∈ q.divisors, (d : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ q * ∑ d ∈ Icc 1 q, (d : ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hqR.le
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
        intro d hd
        simp only [mem_Icc]
        exact ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩
    _ ≤ q * (1 + Real.log q) := mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log q) hqR.le
def ecnt (x : ℝ) (k l d : ℕ) : ℝ :=
  (cnt x k l d : ℝ) - (if Nat.gcd d k ∣ l then x * Nat.gcd d k / (d * k) else 0)
theorem abs_ecnt_le (x : ℝ) (hx : 1 ≤ x) (k l d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    |ecnt x k l d| ≤ 2 := by
  unfold ecnt
  split_ifs with h
  · exact abs_cnt_sub_le x hx k l d hk hd h
  · rw [cnt_eq_zero x k l d h]; simp
theorem apSum_LambdaQ_eq (x Q : ℝ) (k l : ℕ) :
    apSum (LambdaQ Q) x k l = ∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) ^ 2 / (Nat.totient q : ℝ)) *
      ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * (cnt x k l d : ℝ) := by
  unfold apSum LambdaQ
  rw [sum_comm]
  apply sum_congr rfl; intro q hq
  have hq1 := (mem_Icc.mp hq).1
  rw [← mul_sum]; congr 1
  have e1 : ∀ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
      ∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ) =
        ∑ d ∈ q.divisors.filter (· ∣ n), (d : ℝ) * (μ d : ℝ) := by
    intro n hn
    have hn1 := (mem_Icc.mp (mem_filter.mp hn).1).1
    rw [Nat.gcd_comm, divisors_gcd_eq q n hq1 hn1]
  rw [sum_congr rfl e1]
  rw [Finset.sum_comm' (t' := q.divisors)
    (s' := fun d => ((Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k)).filter (d ∣ ·))]
  · apply sum_congr rfl; intro d _
    rw [sum_const, nsmul_eq_mul, cnt, filter_filter]; ring
  · intro n d; simp only [mem_filter]; tauto
theorem apSum_LambdaQ_decomp (x Q : ℝ) (k l : ℕ) (hk : 1 ≤ k) :
    apSum (LambdaQ Q) x k l = x / k * ∑ q ∈ Icc 1 ⌊Q⌋₊,
        (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) * Gfun k l q +
      ∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) ^ 2 / (Nat.totient q : ℝ)) *
        ∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) * ecnt x k l d := by
  rw [apSum_LambdaQ_eq, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro q _
  unfold Gfun
  rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro d hd
  have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [hfun_apply k l d (by omega)]
  unfold ecnt
  split_ifs with h
  · field_simp; ring
  · ring
theorem abs_err_decomp_le (x Q : ℝ) (hx : 1 ≤ x) (k l : ℕ) (hk : 1 ≤ k) :
    |∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) ^ 2 / (Nat.totient q : ℝ)) *
        ∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) * ecnt x k l d| ≤
      2 * ∑ q ∈ Icc 1 ⌊Q⌋₊, (∑ d ∈ q.divisors, (d : ℝ)) / (Nat.totient q : ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum; intro q hq
  have hq1 := (mem_Icc.mp hq).1
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hμ : (μ q : ℝ) ^ 2 ≤ 1 := by
    have h' : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    nlinarith [abs_nonneg (μ q : ℝ), sq_abs (μ q : ℝ)]
  have hc0 : 0 ≤ (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) := by positivity
  have hc1 : (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) ≤ 1 / (Nat.totient q : ℝ) :=
    div_le_div_of_nonneg_right hμ (by linarith)
  have hin : |∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) * ecnt x k l d| ≤
      2 * ∑ d ∈ q.divisors, (d : ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]; apply sum_le_sum; intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [abs_mul, abs_mul, Nat.abs_cast]
    have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h2 := abs_ecnt_le x hx k l d hk hd1
    have h3 : (0 : ℝ) ≤ d := by positivity
    calc |(μ d : ℝ)| * (d : ℝ) * |ecnt x k l d| ≤ 1 * (d : ℝ) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 h3) h2 (abs_nonneg _) (by positivity)
      _ = 2 * (d : ℝ) := by ring
  rw [abs_mul, abs_of_nonneg hc0]
  calc (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) * |∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) * ecnt x k l d|
      ≤ 1 / (Nat.totient q : ℝ) * (2 * ∑ d ∈ q.divisors, (d : ℝ)) :=
        mul_le_mul hc1 hin (abs_nonneg _) (by positivity)
    _ = 2 * ((∑ d ∈ q.divisors, (d : ℝ)) / (Nat.totient q : ℝ)) := by ring
def Kc : ℝ := 4 * Real.exp 1 * (1 + 1 / Real.log 2) / Real.log 2 + 2 * Real.exp 1 / Real.log 2
theorem core (x Q : ℝ) (hx2 : 2 ≤ x) (hQ1 : 1 ≤ Q) (hQx : Q ≤ x) (k l : ℕ) (hk : 1 ≤ k)
    (hkx : (k : ℝ) ≤ x) :
    |apSum (LambdaQ Q) x k l - (if Nat.Coprime l k then x / (Nat.totient k : ℝ) else 0)| ≤
      Kc * (Q * Real.log x ^ 2 +
        x * Real.log x / (k * Q) * (Nat.gcd k l : ℝ) * (k.divisors.card : ℝ)) := by
  set L := Real.log x
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx2
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ0 : 0 < Q := by linarith
  set E := Real.exp 1 * (1 + L / l2)
  have he := Real.exp_pos 1
  have hE : E ≤ 2 * Real.exp 1 * L / l2 := by
    have : 1 ≤ L / l2 := by rw [le_div_iff₀ hl2]; linarith
    have e : 2 * Real.exp 1 * L / l2 = Real.exp 1 * (L / l2 + L / l2) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) he.le
  have hE0 : 0 ≤ E := by positivity
  have hdec := apSum_LambdaQ_decomp x Q k l hk
  rw [main_T k l Q hk] at hdec
  set F := ⌊Q⌋₊
  have hF : (F : ℝ) ≤ Q := Nat.floor_le hQ0.le
  set tail := ∑ q ∈ (k.divisors.filter Squarefree).filter (fun q => F < q),
    ∏ p ∈ q.primeFactors, wfun k l p
  set Err := ∑ q ∈ Icc 1 F, ((μ q : ℝ) ^ 2 / (Nat.totient q : ℝ)) *
    ∑ d ∈ q.divisors, (μ d : ℝ) * (d : ℝ) * ecnt x k l d
  have hmain : apSum (LambdaQ Q) x k l -
      (if Nat.Coprime l k then x / (Nat.totient k : ℝ) else 0) = -(x / k * tail) + Err := by
    rw [hdec]
    split_ifs with hc
    · have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      field_simp; ring
    · ring
  rw [hmain]
  have htail := tail_bound x Q hQ1 k l hk hkx
  have herr := abs_err_decomp_le x Q (by linarith) k l hk
  have hsig : ∑ q ∈ Icc 1 F, (∑ d ∈ q.divisors, (d : ℝ)) / (Nat.totient q : ℝ) ≤
      Q * ((1 + L) * E) := by
    calc _ ≤ ∑ q ∈ Icc 1 F, (1 + L) * E := by
          apply sum_le_sum; intro q hq
          have hq1 := (mem_Icc.mp hq).1
          have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
          have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hq).2) (hF.trans hQx)
          have h1 := sigma_le q hq1
          have h2 := inv_totient_le x q hq1 hqx
          have hlq : Real.log q ≤ L := Real.log_le_log hqR hqx
          have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1)
          rw [div_eq_mul_inv]
          calc (∑ d ∈ q.divisors, (d : ℝ)) * (Nat.totient q : ℝ)⁻¹
              ≤ (q * (1 + Real.log q)) * (E / q) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = (1 + Real.log q) * E := by field_simp
            _ ≤ (1 + L) * E := mul_le_mul_of_nonneg_right (by linarith) hE0
      _ = (F : ℝ) * ((1 + L) * E) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ Q * ((1 + L) * E) := mul_le_mul_of_nonneg_right hF (by positivity)
  have h1L : 1 + L ≤ (1 + 1 / l2) * L := by
    have : 1 ≤ L / l2 := by rw [le_div_iff₀ hl2]; linarith
    have e : (1 + 1 / l2) * L = L + L / l2 := by field_simp
    linarith
  have hErr : |Err| ≤ 4 * Real.exp 1 * (1 + 1 / l2) / l2 * (Q * L ^ 2) := by
    refine herr.trans ?_
    calc 2 * ∑ q ∈ Icc 1 F, (∑ d ∈ q.divisors, (d : ℝ)) / (Nat.totient q : ℝ)
        ≤ 2 * (Q * ((1 + L) * E)) := by linarith
      _ ≤ 2 * (Q * (((1 + 1 / l2) * L) * (2 * Real.exp 1 * L / l2))) := by
          gcongr
      _ = _ := by ring
  have hT : |x / k * tail| ≤ 2 * Real.exp 1 / l2 *
      (x * L / (k * Q) * (Nat.gcd k l : ℝ) * (k.divisors.card : ℝ)) := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < x / k)]
    calc x / k * |tail| ≤ x / k * ((k.divisors.card : ℝ) * (Nat.gcd k l : ℝ) * E / Q) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ x / k * ((k.divisors.card : ℝ) * (Nat.gcd k l : ℝ) * (2 * Real.exp 1 * L / l2) / Q) := by
          gcongr
      _ = _ := by field_simp
  calc |-(x / k * tail) + Err| ≤ |x / k * tail| + |Err| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_neg]
    _ ≤ 2 * Real.exp 1 / l2 * (x * L / (k * Q) * (Nat.gcd k l : ℝ) * (k.divisors.card : ℝ)) +
        4 * Real.exp 1 * (1 + 1 / l2) / l2 * (Q * L ^ 2) := add_le_add hT hErr
    _ ≤ Kc * (Q * L ^ 2 + x * L / (k * Q) * (Nat.gcd k l : ℝ) * (k.divisors.card : ℝ)) := by
        unfold Kc
        have hA : 0 ≤ 4 * Real.exp 1 * (1 + 1 / l2) / l2 := by positivity
        have hB : 0 ≤ 2 * Real.exp 1 / l2 := by positivity
        have hX : 0 ≤ Q * L ^ 2 := by positivity
        have hY : 0 ≤ x * L / (k * Q) * (Nat.gcd k l : ℝ) * (k.divisors.card : ℝ) := by positivity
        nlinarith
theorem lemma1_6 : Lemma1_6 := by
  refine ⟨Kc, fun x hx Q hQ1 hQx k l hk hkx hcop => ?_⟩
  have h := core x Q hx hQ1 hQx k l hk hkx
  rw [if_pos hcop, Nat.Coprime.gcd_eq_one hcop.symm] at h
  simpa using h
def Bound2_4 : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
    |psi x k l - (if Nat.Coprime l k then x / (Nat.totient k : ℝ) else 0)| ≤
      K * x * Real.log x ^ (-A)
theorem lemma1_7_of (h4 : Bound2_4) : Lemma1_7 := by
  intro A hA
  obtain ⟨K4, hK4⟩ := h4 A hA
  refine ⟨Kc + |K4|, fun x hx Q hQ1 hQx k l hk hkx => ?_⟩
  have h1 := core x Q hx hQ1 hQx k l hk hkx
  have h2 := hK4 x hx k l hk hkx
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hKc : 0 ≤ Kc := by unfold Kc; have := Real.log_pos one_lt_two; positivity
  have e : apSum (DeltaQ Q) x k l = (apSum (LambdaQ Q) x k l -
      (if Nat.Coprime l k then x / (Nat.totient k : ℝ) else 0)) -
      (psi x k l - (if Nat.Coprime l k then x / (Nat.totient k : ℝ) else 0)) := by
    rw [apSum_DeltaQ]; ring
  rw [e]
  have hX : 0 ≤ Q * Real.log x ^ 2 + x * Real.log x / (k * Q) * (Nat.gcd k l : ℝ) *
      (k.divisors.card : ℝ) := by positivity
  have hY : 0 ≤ x * Real.log x ^ (-A) := by positivity
  have h2' : |psi x k l - (if Nat.Coprime l k then x / (Nat.totient k : ℝ) else 0)| ≤
      |K4| * (x * Real.log x ^ (-A)) := by
    refine h2.trans ?_
    calc K4 * x * Real.log x ^ (-A) = K4 * (x * Real.log x ^ (-A)) := by ring
      _ ≤ |K4| * (x * Real.log x ^ (-A)) := mul_le_mul_of_nonneg_right (le_abs_self _) hY
  calc _ ≤ _ := abs_sub _ _
    _ ≤ Kc * (Q * Real.log x ^ 2 + x * Real.log x / (k * Q) * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ)) + |K4| * (x * Real.log x ^ (-A)) := add_le_add h1 h2'
    _ ≤ _ := by
        have hK4 := abs_nonneg K4
        nlinarith
theorem theorem2_of_bound2_4 (h4 : Bound2_4) : Theorem2 :=
  theorem2_of_lemma1_only lemma1_6 (lemma1_7_of h4)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Bound24
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt Nat
open scoped Classical
theorem log_rpow_le (x B : ℝ) (hx : 1 ≤ x) (hB : 0 < B) : Real.log x ^ B ≤ B ^ B * x := by
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h := Real.log_le_rpow_div (by linarith : (0:ℝ) ≤ x) (by positivity : (0:ℝ) < 1 / B)
  rw [div_eq_mul_inv, one_div, inv_inv] at h
  have h2 : Real.log x ≤ B * x ^ B⁻¹ := by linarith [mul_comm (x ^ B⁻¹) B]
  calc Real.log x ^ B ≤ (B * x ^ B⁻¹) ^ B := Real.rpow_le_rpow hL0 h2 hB.le
    _ = B ^ B * x := by
        rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_mul (by linarith),
          inv_mul_cancel₀ hB.ne', Real.rpow_one]
theorem rpow_le_exp_sqrt (A c : ℝ) (hA : 0 < A) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 ≤ L →
    L ^ A ≤ C * Real.exp (c * Real.sqrt L) := by
  set N := ⌈2 * A⌉₊
  refine ⟨max 1 (N ! / c ^ N), by positivity, fun L hL => ?_⟩
  have he : 0 < Real.exp (c * Real.sqrt L) := Real.exp_pos _
  rcases le_or_gt L 1 with h1 | h1
  · have : L ^ A ≤ 1 := Real.rpow_le_one hL h1 hA.le
    have : 1 ≤ Real.exp (c * Real.sqrt L) := Real.one_le_exp (by positivity)
    calc L ^ A ≤ 1 * 1 := by linarith
      _ ≤ max 1 (N ! / c ^ N) * Real.exp (c * Real.sqrt L) :=
          mul_le_mul (le_max_left _ _) (by linarith) zero_le_one (by positivity)
  · have hs : 0 ≤ c * Real.sqrt L := by positivity
    have hf := Real.pow_div_factorial_le_exp (c * Real.sqrt L) hs N
    have hN : 2 * A ≤ N := Nat.le_ceil _
    have hLA : L ^ A ≤ L ^ ((N : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    have hsq : (Real.sqrt L) ^ N = L ^ ((N : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL]; congr 1; ring
    have hcN : 0 < c ^ N := by positivity
    have hfac : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos N
    rw [mul_pow, hsq] at hf
    calc L ^ A ≤ L ^ ((N : ℝ) / 2) := hLA
      _ = (N ! / c ^ N) * (c ^ N * L ^ ((N : ℝ) / 2) / N !) := by field_simp
      _ ≤ (N ! / c ^ N) * Real.exp (c * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left hf (by positivity)
      _ ≤ max 1 (N ! / c ^ N) * Real.exp (c * Real.sqrt L) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) he.le
theorem psi_noncoprime_le (x : ℝ) (hx : 2 ≤ x) (k l : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x)
    (hc : ¬ Nat.Coprime l k) :
    psi x k l ≤ Real.log x ^ 3 / Real.log 2 ^ 2 := by
  set L := Real.log x
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  have hx0 : 0 < x := by linarith
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx
  set E := ⌊L / l2⌋₊
  set S := ((Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k)).filter (fun n => Λ n ≠ 0)
  have hsub : S ⊆ (k.primeFactors ×ˢ Icc 1 E).image (fun pe => pe.1 ^ pe.2) := by
    intro n hn
    simp only [S, mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hmod⟩, hΛ⟩ := hn
    obtain ⟨p, e, hp, he, rfl⟩ := (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    have hp' := hp.nat_prime
    simp only [mem_image, mem_product, mem_Icc, Prod.exists]
    refine ⟨p, e, ⟨?_, he, ?_⟩, rfl⟩
    · 
      have hg : Nat.gcd (p ^ e) k = Nat.gcd l k := by
        rw [Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec, Nat.gcd_comm]
      by_contra hpk
      have hpk' : ¬ p ∣ k := fun h => hpk (Nat.mem_primeFactors.mpr ⟨hp', h, by omega⟩)
      have : Nat.Coprime (p ^ e) k :=
        Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp').mpr hpk')
      exact hc (by rw [Nat.Coprime, ← hg]; exact this)
    · 
      have h2e : (2 : ℝ) ^ e ≤ x := by
        have : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp'.two_le e
        have h' : ((p ^ e : ℕ) : ℝ) ≤ x := le_trans (by exact_mod_cast hnN) (Nat.floor_le hx0.le)
        calc (2 : ℝ) ^ e = ((2 ^ e : ℕ) : ℝ) := by push_cast; ring
          _ ≤ ((p ^ e : ℕ) : ℝ) := by exact_mod_cast this
          _ ≤ x := h'
      have := Real.log_le_log (by positivity) h2e
      rw [Real.log_pow] at this
      apply Nat.le_floor
      rw [le_div_iff₀ hl2]; exact this
  have hcard : (S.card : ℝ) ≤ (L / l2) * (L / l2) := by
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := k.primeFactors ×ˢ Icc 1 E) (f := fun pe => pe.1 ^ pe.2)
    rw [card_product, Nat.card_Icc, add_tsub_cancel_right] at h2
    have hω : (k.primeFactors.card : ℝ) ≤ L / l2 := by
      rw [le_div_iff₀ hl2]
      exact (card_primeFactors_mul_log_two_le k hk).trans
        (Real.log_le_log (by exact_mod_cast hk) hkx)
    have hLl : 0 ≤ L / l2 := div_nonneg (by linarith) hl2.le
    have hE : (E : ℝ) ≤ L / l2 := Nat.floor_le hLl
    calc (S.card : ℝ) ≤ (k.primeFactors.card * E : ℕ) := by exact_mod_cast h1.trans h2
      _ = (k.primeFactors.card : ℝ) * E := by push_cast; ring
      _ ≤ (L / l2) * (L / l2) := mul_le_mul hω hE (by positivity) hLl
  unfold psi
  rw [← sum_filter_ne_zero]
  calc ∑ n ∈ S, Λ n ≤ ∑ n ∈ S, L := by
        apply sum_le_sum; intro n hn
        simp only [S, mem_filter, mem_Icc] at hn
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        exact Real.log_le_log (by exact_mod_cast hn.1.1.1) (le_trans
          (by exact_mod_cast hn.1.1.2) (Nat.floor_le hx0.le))
    _ = S.card * L := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (L / l2) * (L / l2) * L := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = L ^ 3 / l2 ^ 2 := by field_simp
theorem abs_err_le' (x : ℝ) (hx : 2 ≤ x) (k l : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x) :
    |psi x k l - x / (Nat.totient k : ℝ)| ≤
      (2 + 2 * Real.exp 1 / Real.log 2) * x * Real.log x / k := by
  set L := Real.log x
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hφ : (0 : ℝ) < Nat.totient k := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hψ0 := psi_nonneg x k l
  have hψ := psi_le x (by linarith) k l hk
  have hxk : 1 ≤ x / k := by rw [le_div_iff₀ hkR]; linarith
  have hω : (k.primeFactors.card : ℝ) ≤ L / l2 := by
    rw [le_div_iff₀ hl2]
    exact (card_primeFactors_mul_log_two_le k hk).trans (Real.log_le_log hkR hkx)
  have h1 : 1 ≤ L / l2 := by rw [le_div_iff₀ hl2]; linarith
  have hdt := div_totient_le k hk
  have hxφ : x / (Nat.totient k : ℝ) = (x / k) * ((k : ℝ) / Nat.totient k) := by field_simp
  have he := Real.exp_pos 1
  have hxφ_le : x / (Nat.totient k : ℝ) ≤ (x / k) * (2 * Real.exp 1 / l2 * L) := by
    rw [hxφ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine hdt.trans ?_
    have e : 2 * Real.exp 1 / l2 * L = Real.exp 1 * (L / l2 + L / l2) := by ring
    rw [e]; apply mul_le_mul_of_nonneg_left _ he.le; linarith
  have habs : |psi x k l - x / (Nat.totient k : ℝ)| ≤ psi x k l + x / (Nat.totient k : ℝ) := by
    rw [abs_le]; constructor <;> nlinarith [div_nonneg hx0.le hφ.le]
  have hψ2 : psi x k l ≤ 2 * L * (x / k) := by nlinarith
  calc _ ≤ _ := habs
    _ ≤ 2 * L * (x / k) + (x / k) * (2 * Real.exp 1 / l2 * L) := add_le_add hψ2 hxφ_le
    _ = _ := by field_simp
theorem bound2_4_of (hSW : SiegelWalfisz) : Bound2_4 := by
  intro A hA
  obtain ⟨K, hK⟩ := hSW A (A + 1) hA (by linarith)
  obtain ⟨C1, hC1, hC1e⟩ : ∃ C1 : ℝ, 0 < C1 ∧ C1 = 1 := ⟨1, one_pos, rfl⟩
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  set C2 := 2 + 2 * Real.exp 1 / l2
  set C3 := (A + 3) ^ (A + 3) / l2 ^ 2
  have hC2 : 0 ≤ C2 := by positivity
  have hC3 : 0 ≤ C3 := by positivity
  refine ⟨|K| * C1 + C2 + C3, fun x hx k l hk hkx => ?_⟩
  set L := Real.log x
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  set R := x * L ^ (-A)
  have hR : 0 < R := by positivity
  have hKC : 0 ≤ |K| * C1 := by positivity
  have hfin : ∀ b, b ≤ |K| * C1 * R ∨ b ≤ C2 * R ∨ b ≤ C3 * R →
      b ≤ (|K| * C1 + C2 + C3) * x * L ^ (-A) := by
    intro b hb
    have e : (|K| * C1 + C2 + C3) * x * L ^ (-A) = |K| * C1 * R + C2 * R + C3 * R := by ring
    rw [e]
    have h1 : 0 ≤ |K| * C1 * R := by positivity
    have h2 : 0 ≤ C2 * R := by positivity
    have h3 : 0 ≤ C3 * R := by positivity
    rcases hb with hb | hb | hb <;> linarith
  apply hfin
  split_ifs with hcop
  · rcases le_or_gt (k : ℝ) (L ^ (A + 1)) with hsmall | hbig
    · left
      have h1 := hK x hx k l hk hcop hsmall
      calc _ ≤ K * x * L ^ (-A) := h1
        _ ≤ |K| * x * L ^ (-A) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (le_abs_self _) hx0.le
        _ = |K| * C1 * R := by rw [hC1e]; ring
    · right; left
      have h1 := abs_err_le' x hx k l hk hkx
      refine h1.trans ?_
      rw [div_le_iff₀ hkR]
      have hpos : 0 ≤ C2 * x * L ^ (-A) := by positivity
      calc C2 * x * L = C2 * x * (L ^ (A + 1) * L ^ (-A)) := by
            rw [← Real.rpow_add hL0]; simp
        _ = C2 * x * L ^ (-A) * L ^ (A + 1) := by ring
        _ ≤ C2 * x * L ^ (-A) * k := mul_le_mul_of_nonneg_left hbig.le hpos
        _ = C2 * R * k := by ring
  · right; right
    rw [sub_zero, abs_of_nonneg (psi_nonneg x k l)]
    refine (psi_noncoprime_le x hx k l hk hkx hcop).trans ?_
    have hb := log_rpow_le x (A + 3) (by linarith) (by linarith)
    have e1 : L ^ 3 = L ^ (A + 3) * L ^ (-A) := by
      rw [← Real.rpow_add hL0, show A + 3 + -A = (3 : ℕ) by push_cast; ring, Real.rpow_natCast]
    rw [e1, div_le_iff₀ (by positivity)]
    have hLA : 0 < L ^ (-A) := by positivity
    calc L ^ (A + 3) * L ^ (-A) ≤ (A + 3) ^ (A + 3) * x * L ^ (-A) :=
          mul_le_mul_of_nonneg_right hb hLA.le
      _ = C3 * R * l2 ^ 2 := by simp only [C3, R]; field_simp
theorem theorem2_of_siegelWalfisz (hSW : SiegelWalfisz) : Theorem2 :=
  theorem2_of_bound2_4 (bound2_4_of hSW)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma2
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem abs_ck_le (U V k : ℕ) : |ck U V k| ≤ Real.log k := by
  rw [← ck_eq, ArithmeticFunction.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x ∈ k.divisorsAntidiagonal, |muLe U x.1 * lamLe V x.2|
      ≤ ∑ x ∈ k.divisorsAntidiagonal, Λ x.2 := by
        apply sum_le_sum; intro x _
        simp only [muLe, lamLe, ArithmeticFunction.coe_mk]
        have h0 : 0 ≤ Λ x.2 := ArithmeticFunction.vonMangoldt_nonneg
        have h1 : |(μ x.1 : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        split_ifs <;> simp [abs_mul, abs_of_nonneg h0] <;> nlinarith [abs_nonneg (μ x.1 : ℝ)]
    _ = ∑ d ∈ k.divisors, Λ d := by
        rw [Nat.sum_divisorsAntidiagonal' (fun _ b => Λ b)]
    _ = Real.log k := ArithmeticFunction.vonMangoldt_sum
theorem inner_S2_eq (x Q : ℝ) (hx : 1 ≤ x) (m k : ℕ) (hk : 1 ≤ k) (hm : m ∈ mRange x) :
    ∑ r ∈ Icc 1 (⌊3 * x⌋₊ / k), fm x Q m (k * r) = resSum (DeltaQ Q) ⌊x⌋₊ k (m % k) := by
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨hm1, hm3⟩, hm2⟩ := hm
  have hx0 : 0 < x := by linarith
  have hfx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
  have hfxm : ⌊x⌋₊ < m := by
    have : (⌊x⌋₊ : ℝ) < m := by linarith
    exact_mod_cast this
  unfold resSum
  rw [← sum_filter_ne_zero]
  symm; rw [← sum_filter_ne_zero]; symm
  apply Finset.sum_nbij' (fun r => m - k * r) (fun n => (m - n) / k)
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr ⊢
    obtain ⟨⟨hr1, hrN⟩, hne⟩ := hr
    unfold fm at hne
    split_ifs at hne with hc
    · obtain ⟨h1, h2⟩ := hc
      have hkrR : ((k * r : ℕ) : ℝ) ≥ (m : ℝ) - x := h1
      refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, hne⟩
      · have : ((m - k * r : ℕ) : ℝ) ≤ x := by push_cast [h2.le] at h1 ⊢; linarith
        exact Nat.le_floor this
      · have h3 : m - k * r + k * r = m := Nat.sub_add_cancel h2.le
        have : (m - k * r) % k = m % k := by
          conv_rhs => rw [← h3]
          rw [Nat.add_mul_mod_self_left]
        exact this
    · exact absurd rfl hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨⟨hn1, hnx⟩, hmod⟩, hne⟩ := hn
    have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnx) hfx
    have hlt : n < m := by omega
    have hdvd : k ∣ m - n := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    obtain ⟨r, hr⟩ := hdvd
    have hrv : (m - n) / k = r := by rw [hr]; exact Nat.mul_div_cancel_left r (by omega)
    rw [hrv]
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h, mul_zero] at hr; omega
      · exact h
    have hkr : k * r = m - n := hr.symm
    have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (Nat.floor_le (by linarith))
    refine ⟨⟨hr1, ?_⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le hk]
      have : k * r ≤ m := by omega
      linarith [Nat.mul_comm r k]
    · unfold fm
      have hsubR : ((k * r : ℕ) : ℝ) = (m : ℝ) - n := by rw [hkr]; push_cast [hlt.le]; ring
      rw [if_pos ⟨by rw [hsubR]; linarith, by omega⟩]
      rw [hkr, Nat.sub_sub_self hlt.le]; exact hne
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr
    obtain ⟨_, hne⟩ := hr
    unfold fm at hne
    split_ifs at hne with hc
    · have h2 := hc.2
      rw [Nat.sub_sub_self h2.le]; exact Nat.mul_div_cancel_left r (by omega)
    · exact absurd rfl hne
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnx⟩, hmod⟩, _⟩ := hn
    have hlt : n < m := by omega
    have hdvd : k ∣ m - n := (Nat.modEq_iff_dvd' hlt.le).mp hmod
    rw [Nat.mul_div_cancel' hdvd]; omega
  · intro r hr
    simp only [mem_filter, mem_Icc] at hr
    obtain ⟨_, hne⟩ := hr
    unfold fm at hne ⊢
    split_ifs at hne with hc
    · have h2 := hc.2
      rw [if_pos hc]
    · exact absurd rfl hne
theorem card_mRange_mod_le (x : ℝ) (hx : 1 ≤ x) (k r : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x) :
    (((mRange x).filter (fun m => m % k = r)).card : ℝ) ≤ 2 * x / k := by
  set a := ⌊2 * x⌋₊ + 1
  set b := ⌊3 * x⌋₊
  have hx0 : 0 < x := by linarith
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsub : ((mRange x).filter (fun m => m % k = r)).card ≤ ((b - a) / k + 1) := by
    have : ((mRange x).filter (fun m => m % k = r)).card ≤ (range ((b - a) / k + 1)).card := by
      apply card_le_card_of_injOn (fun m => (m - a) / k)
      · intro m hm
        simp only [coe_filter, mRange, mem_filter, mem_Icc, Set.mem_setOf_eq] at hm
        simp only [coe_range, Set.mem_Iio]
        have : m - a ≤ b - a := Nat.sub_le_sub_right hm.1.1.2 a
        exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
      · intro m hm m' hm' h
        simp only [coe_filter, mRange, mem_filter, mem_Icc, Set.mem_setOf_eq] at hm hm'
        simp only at h
        have ha : a ≤ m := by
          have : (⌊2 * x⌋₊ : ℝ) < m := lt_of_le_of_lt (Nat.floor_le (by linarith)) hm.1.2
          have : ⌊2 * x⌋₊ < m := by exact_mod_cast this
          omega
        have ha' : a ≤ m' := by
          have : (⌊2 * x⌋₊ : ℝ) < m' := lt_of_le_of_lt (Nat.floor_le (by linarith)) hm'.1.2
          have : ⌊2 * x⌋₊ < m' := by exact_mod_cast this
          omega
        have hmod : (m - a) % k = (m' - a) % k := by
          have e1 : (m - a + a) % k = (m' - a + a) % k := by
            rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel ha', hm.2, hm'.2]
          have := Nat.ModEq.add_right_cancel' a e1
          exact this
        have : m - a = m' - a := by
          rw [← Nat.div_add_mod (m - a) k, ← Nat.div_add_mod (m' - a) k, h, hmod]
        omega
    simpa using this
  have hba : ((b - a : ℕ) : ℝ) ≤ x := by
    rcases le_or_gt a b with h | h
    · rw [Nat.cast_sub h]
      have h1 : (b : ℝ) ≤ 3 * x := Nat.floor_le (by linarith)
      have h2 : 2 * x < (a : ℝ) := by
        have := Nat.lt_floor_add_one (2 * x)
        simp only [a]; push_cast; linarith
      linarith
    · rw [Nat.sub_eq_zero_of_le h.le]; simp; linarith
  calc (((mRange x).filter (fun m => m % k = r)).card : ℝ) ≤ (((b - a) / k + 1 : ℕ) : ℝ) := by
        exact_mod_cast hsub
    _ ≤ x / k + 1 := by
        push_cast
        have : (((b - a) / k : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / k := Nat.cast_div_le
        have : ((b - a : ℕ) : ℝ) / k ≤ x / k := div_le_div_of_nonneg_right hba hkR.le
        linarith
    _ ≤ 2 * x / k := by
        have : 1 ≤ x / k := by rw [le_div_iff₀ hkR]; linarith
        have e : 2 * x / k = x / k + x / k := by ring
        linarith
theorem sum_m_resSum_le (x Q : ℝ) (hx : 1 ≤ x) (k : ℕ) (hk : 1 ≤ k) (hkx : (k : ℝ) ≤ x) :
    ∑ m ∈ mRange x, |resSum (DeltaQ Q) ⌊x⌋₊ k (m % k)| ≤ 2 * x / k * delta1 x k Q := by
  rw [delta1_eq x k Q hk]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => m % k) (t := range k)
    (fun m _ => by simp only [mem_range]; exact Nat.mod_lt _ (by omega))]
  rw [mul_sum]
  apply sum_le_sum; intro r _
  rw [sum_congr rfl (fun m hm => by rw [(mem_filter.mp hm).2]), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_mRange_mod_le x hx k r hk hkx) (abs_nonneg _)
theorem boundSigma2_of (h2 : Lemma2) : BoundSigma2 := by
  intro B hB
  obtain ⟨C, hC⟩ := h2 B hB
  refine ⟨2 * |C|, fun x hx => ?_⟩
  set L := Real.log x
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hx0 : 0 < x := by linarith
  set Q := L ^ B
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hL0 _
  set U := ⌊Q⌋₊
  set V := ⌊x / Q ^ 2⌋₊
  have hUV : ((U * V : ℕ) : ℝ) ≤ x / Q := by
    push_cast
    have hU : (U : ℝ) ≤ Q := Nat.floor_le hQ0.le
    have hV : (V : ℝ) ≤ x / Q ^ 2 := Nat.floor_le (by positivity)
    calc (U : ℝ) * V ≤ Q * (x / Q ^ 2) := mul_le_mul hU hV (by positivity) hQ0.le
      _ = x / Q := by field_simp
  have hUVx : ((U * V : ℕ) : ℝ) ≤ x := by
    rcases le_or_gt 1 Q with h | h
    · exact hUV.trans (div_le_self hx0.le h)
    · have : U = 0 := Nat.floor_eq_zero.mpr h
      rw [this]; simp; linarith
  have hstep : ∀ m ∈ mRange x, |S2 U V ⌊3 * x⌋₊ (fm x Q m)| ≤
      ∑ k ∈ Icc 1 (U * V), L * |resSum (DeltaQ Q) ⌊x⌋₊ k (m % k)| := by
    intro m hm
    unfold S2
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k hk => ?_))
    have hk1 := (mem_Icc.mp hk).1
    have hkx : (k : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hk).2) hUVx
    rw [abs_mul, inner_S2_eq x Q (by linarith) m k hk1 hm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_ck_le U V k).trans (Real.log_le_log (by exact_mod_cast hk1) hkx)
  have hsum : Sigma2 x Q ≤ 2 * L * x * ∑ k ∈ Icc 1 (U * V), delta1 x k Q / k := by
    unfold Sigma2
    refine (sum_le_sum hstep).trans ?_
    rw [sum_comm]
    rw [mul_sum]
    apply sum_le_sum; intro k hk
    have hk1 := (mem_Icc.mp hk).1
    have hkx : (k : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hk).2) hUVx
    rw [← mul_sum]
    have h := sum_m_resSum_le x Q (by linarith) k hk1 hkx
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk1
    calc L * ∑ m ∈ mRange x, |resSum (DeltaQ Q) ⌊x⌋₊ k (m % k)| ≤ L * (2 * x / k * delta1 x k Q) :=
          mul_le_mul_of_nonneg_left h hL0.le
      _ = 2 * L * x * (delta1 x k Q / k) := by field_simp
  have hL2 := hC x hx ((U * V : ℕ) : ℝ) hUV
  rw [Nat.floor_natCast] at hL2
  refine hsum.trans ?_
  have hP : 0 ≤ x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 := by positivity
  calc 2 * L * x * ∑ k ∈ Icc 1 (U * V), delta1 x k Q / k
      ≤ 2 * L * x * (C * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7) :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
    _ ≤ 2 * L * x * (|C| * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have e1 : C * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 = C * (x * Q ^ (-(1 : ℝ) / 2) * L ^ 7) := by ring
        have e2 : |C| * x * Q ^ (-(1 : ℝ) / 2) * L ^ 7 =
            |C| * (x * Q ^ (-(1 : ℝ) / 2) * L ^ 7) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hP
    _ = 2 * |C| * x ^ 2 * Q ^ (-(1 : ℝ) / 2) * L ^ 8 := by ring
theorem boundSigma2_of_siegelWalfisz (hSW : SiegelWalfisz) : BoundSigma2 :=
  boundSigma2_of (lemma2_of (lemma1_7_of (bound2_4_of hSW)) bound2_5 divMoment2 divMoment3)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma1
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset Filter
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem abs_DeltaQ_le_cube_log (Q : ℝ) (hQ : 0 ≤ Q) (n : ℕ) :
    |DeltaQ Q n| ≤ Q ^ 3 + Real.log n := by
  unfold DeltaQ
  refine (abs_sub _ _).trans (add_le_add (abs_LambdaQ_le_cube Q hQ n) ?_)
  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact ArithmeticFunction.vonMangoldt_le_log
theorem abs_apSum_crude (Q : ℝ) (hQ : 0 ≤ Q) (t c m : ℕ) :
    |apSum (DeltaQ Q) (t : ℝ) c m| ≤ t * (Q ^ 3 + Real.log t) := by
  unfold apSum; rw [Nat.floor_natCast]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ n ∈ Icc 1 t, |DeltaQ Q n| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ n ∈ Icc 1 t, (Q ^ 3 + Real.log t) := by
        apply sum_le_sum; intro n hn
        have hn1 := (mem_Icc.mp hn).1
        refine (abs_DeltaQ_le_cube_log Q hQ n).trans ?_
        have : Real.log n ≤ Real.log t :=
          Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast (mem_Icc.mp hn).2)
        linarith
    _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
theorem gcd_le_sum_divisors (c m : ℕ) (hc : 1 ≤ c) :
    (Nat.gcd c m : ℝ) ≤ ∑ a ∈ c.divisors.filter (fun a => m % a = 0), (a : ℝ) := by
  have hmem : Nat.gcd c m ∈ c.divisors.filter (fun a => m % a = 0) := by
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨⟨Nat.gcd_dvd_left c m, by omega⟩, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right c m)⟩
  exact single_le_sum (f := fun a : ℕ => (a : ℝ)) (fun _ _ => by positivity) hmem
theorem sum_gcd_mRange_le (x : ℝ) (hx : 1 ≤ x) (c : ℕ) (hc : 1 ≤ c) (hcx : (c : ℝ) ≤ x) :
    ∑ m ∈ mRange x, (Nat.gcd c m : ℝ) ≤ 2 * x * (c.divisors.card : ℝ) := by
  calc ∑ m ∈ mRange x, (Nat.gcd c m : ℝ)
      ≤ ∑ m ∈ mRange x, ∑ a ∈ c.divisors.filter (fun a => m % a = 0), (a : ℝ) :=
        sum_le_sum (fun m _ => gcd_le_sum_divisors c m hc)
    _ = ∑ a ∈ c.divisors, ∑ m ∈ (mRange x).filter (fun m => m % a = 0), (a : ℝ) := by
        rw [Finset.sum_comm' (t' := c.divisors)
          (s' := fun a => (mRange x).filter (fun m => m % a = 0))]
        intro m a
        simp only [mem_filter]
        tauto
    _ ≤ ∑ a ∈ c.divisors, 2 * x := by
        apply sum_le_sum; intro a ha
        have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
        have hac : a ≤ c := Nat.divisor_le ha
        have haR : (0 : ℝ) < a := by exact_mod_cast ha1
        rw [sum_const, nsmul_eq_mul]
        have h := card_mRange_mod_le x hx a 0 ha1 (le_trans (by exact_mod_cast hac) hcx)
        calc _ ≤ 2 * x / a * a := mul_le_mul_of_nonneg_right h haR.le
          _ = 2 * x := by field_simp
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
theorem apSum_bound (A K7 : ℝ) (hA : 0 < A)
    (hK7 : ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, 1 ≤ Q → Q ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      |apSum (DeltaQ Q) x k l| ≤
        K7 * (Q * Real.log x ^ 2 + x * Real.log x / (k * Q) * (Nat.gcd k l : ℝ) *
          (k.divisors.card : ℝ) + x * Real.log x ^ (-A)))
    (x Q : ℝ) (hx4 : 4 ≤ x) (hQ1 : 1 ≤ Q) (hQs : Q ≤ Real.sqrt x)
    (c m : ℕ) (hc : 1 ≤ c) (hcQ : (c : ℝ) ≤ Q) (t : ℕ) (ht : 1 ≤ t) (htx : t ≤ ⌊x⌋₊) :
    |apSum (DeltaQ Q) (t : ℝ) c m| ≤
      (|K7| * (Q * Real.log x ^ 2 + x * (Real.log x / 2) ^ (-A)) +
        Real.sqrt x * (Q ^ 3 + Real.log x)) +
      |K7| * x * Real.log x * (c.divisors.card : ℝ) / (c * Q) * (Nat.gcd c m : ℝ) := by
  set L := Real.log x
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hQ0 : 0 < Q := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hsx : 2 ≤ Real.sqrt x := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx4
  have htR : (t : ℝ) ≤ x := le_trans (by exact_mod_cast htx) (Nat.floor_le hx0.le)
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlt : Real.log t ≤ L := Real.log_le_log (by linarith) htR
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hP0 : 0 ≤ |K7| * (Q * L ^ 2 + x * (L / 2) ^ (-A)) := by positivity
  have hS0 : 0 ≤ Real.sqrt x * (Q ^ 3 + L) := by positivity
  have hR0 : 0 ≤ |K7| * x * L * (c.divisors.card : ℝ) / (c * Q) * (Nat.gcd c m : ℝ) := by
    positivity
  rcases le_or_gt (t : ℝ) (Real.sqrt x) with h | h
  · have h1 := abs_apSum_crude Q hQ0.le t c m
    have h2 : (t : ℝ) * (Q ^ 3 + Real.log t) ≤ Real.sqrt x * (Q ^ 3 + L) :=
      mul_le_mul h (by linarith) (by positivity) (by positivity)
    linarith
  · have hlt2 : L / 2 ≤ Real.log t := by
      rw [← Real.log_sqrt hx0.le]
      exact Real.log_le_log (by linarith) h.le
    have ht2 : (2 : ℝ) ≤ t := by linarith
    have hQt : Q ≤ t := by linarith
    have hct : (c : ℝ) ≤ t := by linarith
    have hk := hK7 t ht2 Q hQ1 hQt c m hc hct
    set g := (Nat.gcd c m : ℝ)
    set d := (c.divisors.card : ℝ)
    have hg0 : 0 ≤ g := by positivity
    have hd0 : 0 ≤ d := by positivity
    have p1 : Q * Real.log t ^ 2 ≤ Q * L ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlt0 hlt 2) hQ0.le
    have p2 : (t : ℝ) * Real.log t / (c * Q) * g * d ≤ x * L / (c * Q) * g * d := by
      have := mul_le_mul htR hlt hlt0 hx0.le
      apply mul_le_mul_of_nonneg_right _ hd0
      apply mul_le_mul_of_nonneg_right _ hg0
      exact div_le_div_of_nonneg_right this (by positivity)
    have p3 : (t : ℝ) * Real.log t ^ (-A) ≤ x * (L / 2) ^ (-A) :=
      mul_le_mul htR (Real.rpow_le_rpow_of_nonpos (by positivity) hlt2 (by linarith))
        (by positivity) hx0.le
    have hX0 : 0 ≤ Q * Real.log t ^ 2 + (t : ℝ) * Real.log t / (c * Q) * g * d +
        (t : ℝ) * Real.log t ^ (-A) := by positivity
    have hX : Q * Real.log t ^ 2 + (t : ℝ) * Real.log t / (c * Q) * g * d +
        (t : ℝ) * Real.log t ^ (-A) ≤ Q * L ^ 2 + x * L / (c * Q) * g * d + x * (L / 2) ^ (-A) := by
      linarith
    have hk2 : K7 * (Q * Real.log t ^ 2 + (t : ℝ) * Real.log t / (c * Q) * g * d +
        (t : ℝ) * Real.log t ^ (-A)) ≤
        |K7| * (Q * L ^ 2 + x * L / (c * Q) * g * d + x * (L / 2) ^ (-A)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self K7) hX0).trans
        (mul_le_mul_of_nonneg_left hX (abs_nonneg _))
    have e : |K7| * (Q * L ^ 2 + x * L / (c * Q) * g * d + x * (L / 2) ^ (-A)) =
        |K7| * (Q * L ^ 2 + x * (L / 2) ^ (-A)) + |K7| * x * L * d / (c * Q) * g := by ring
    linarith
theorem abs_S1_le (x Q : ℝ) (hx : 1 ≤ x) (hQ0 : 0 ≤ Q) (hQx : Q ≤ x) (m : ℕ) (hm : m ∈ mRange x)
    (P : ℝ) (R : ℕ → ℝ)
    (hB : ∀ c : ℕ, 1 ≤ c → (c : ℝ) ≤ Q → ∀ t : ℕ, 1 ≤ t → t ≤ ⌊x⌋₊ →
      |apSum (DeltaQ Q) (t : ℝ) c m| ≤ P + R c * (Nat.gcd c m : ℝ)) :
    |S1 ⌊Q⌋₊ ⌊3 * x⌋₊ (fm x Q m)| ≤
      ∑ c ∈ Icc 1 ⌊Q⌋₊, (P + R c * (Nat.gcd c m : ℝ)) * Real.log (3 * x) := by
  unfold S1
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun c hc => ?_))
  have hc1 := (mem_Icc.mp hc).1
  have hcQ : (c : ℝ) ≤ Q := le_trans (by exact_mod_cast (mem_Icc.mp hc).2) (Nat.floor_le hQ0)
  have hμ : |(μ c : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hin := abs_inner_S1_le x Q hx m c hc1 (hcQ.trans hQx) hm _ (hB c hc1 hcQ)
  rw [abs_mul]
  calc |(μ c : ℝ)| * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hin
theorem sigma1_le_sum (x Q : ℝ) (hx : 1 ≤ x) (hQ0 : 0 ≤ Q) (hQx : Q ≤ x)
    (P : ℝ) (hP : 0 ≤ P) (R : ℕ → ℝ) (hR : ∀ c, 0 ≤ R c)
    (hB : ∀ m ∈ mRange x, ∀ c : ℕ, 1 ≤ c → (c : ℝ) ≤ Q → ∀ t : ℕ, 1 ≤ t → t ≤ ⌊x⌋₊ →
      |apSum (DeltaQ Q) (t : ℝ) c m| ≤ P + R c * (Nat.gcd c m : ℝ)) :
    Sigma1 x Q ≤ Real.log (3 * x) *
      (2 * x * Q * P + ∑ c ∈ Icc 1 ⌊Q⌋₊, R c * (2 * x * (c.divisors.card : ℝ))) := by
  have hl3 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hcard : ((mRange x).card : ℝ) ≤ 2 * x := by
    have h := card_mRange_mod_le x hx 1 0 le_rfl (by simpa using hx)
    have e : (mRange x).filter (fun m => m % 1 = 0) = mRange x := by
      apply filter_true_of_mem; intro m _; exact Nat.mod_one m
    rw [e] at h; simpa using h
  unfold Sigma1
  refine (sum_le_sum (fun m hm => abs_S1_le x Q hx hQ0 hQx m hm P R (hB m hm))).trans ?_
  rw [sum_comm]
  have hterm : ∀ c ∈ Icc 1 ⌊Q⌋₊, ∑ m ∈ mRange x, (P + R c * (Nat.gcd c m : ℝ)) * Real.log (3 * x)
      ≤ Real.log (3 * x) * (2 * x * P + R c * (2 * x * (c.divisors.card : ℝ))) := by
    intro c hc
    have hc1 := (mem_Icc.mp hc).1
    have hcQ : (c : ℝ) ≤ Q := le_trans (by exact_mod_cast (mem_Icc.mp hc).2) (Nat.floor_le hQ0)
    rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl3
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hcard hP
    · exact mul_le_mul_of_nonneg_left (sum_gcd_mRange_le x hx c hc1 (hcQ.trans hQx)) (hR c)
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ hl3
  have hU : ((⌊Q⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ Q := by simpa using Nat.floor_le hQ0
  have : ((⌊Q⌋₊ + 1 - 1 : ℕ) : ℝ) * (2 * x * P) ≤ Q * (2 * x * P) :=
    mul_le_mul_of_nonneg_right hU (by positivity)
  linarith
theorem sigma1_crude (x Q : ℝ) (hx : 1 ≤ x) (hQ : 0 ≤ Q) :
    Sigma1 x Q ≤ 27 * x ^ 3 * Q * (Q ^ 3 + 3 * x) := by
  have hx0 : 0 < x := by linarith
  set N := ⌊3 * x⌋₊
  have hN : (N : ℝ) ≤ 3 * x := Nat.floor_le (by linarith)
  set E := 3 * x * (Q ^ 3 + 3 * x)
  have hE0 : 0 ≤ E := by positivity
  have hm : ∀ m ∈ mRange x, |S1 ⌊Q⌋₊ N (fm x Q m)| ≤ Q * (3 * x * E) := by
    intro m hm
    simp only [mRange, mem_filter, mem_Icc] at hm
    have hmN : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm.1.2) hN
    have hf : ∀ n, |fm x Q m n| ≤ Q ^ 3 + 3 * x := by
      intro n
      unfold fm
      split_ifs with h
      · refine (abs_DeltaQ_le_cube_log Q hQ _).trans ?_
        have hlt : n < m := h.2
        have h1 : Real.log ((m - n : ℕ) : ℝ) ≤ ((m - n : ℕ) : ℝ) :=
          (Real.log_le_sub_one_of_pos (by exact_mod_cast (show 0 < m - n by omega))).trans
            (by linarith)
        have h2 : ((m - n : ℕ) : ℝ) ≤ 3 * x :=
          le_trans (by exact_mod_cast Nat.sub_le m n) hmN
        linarith
      · simp; positivity
    unfold S1
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ c ∈ Icc 1 ⌊Q⌋₊, 3 * x * E := by
          apply sum_le_sum; intro c hc
          have hc1 := (mem_Icc.mp hc).1
          rw [abs_mul]
          have hμ : |(μ c : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          refine (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans ?_
          rw [one_mul]
          refine (abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ r ∈ Icc 1 (N / c), E := by
                apply sum_le_sum; intro r hr
                have hr1 := (mem_Icc.mp hr).1
                have hrN : (r : ℝ) ≤ 3 * x := by
                  have : r ≤ N := (mem_Icc.mp hr).2.trans (Nat.div_le_self N c)
                  exact le_trans (by exact_mod_cast this) hN
                have hr1R : (1 : ℝ) ≤ r := by exact_mod_cast hr1
                rw [abs_mul, abs_of_nonneg (Real.log_nonneg hr1R)]
                have hlr : Real.log r ≤ 3 * x :=
                  (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
                exact mul_le_mul hlr (hf _) (abs_nonneg _) (by positivity)
            _ = ((N / c : ℕ) : ℝ) * E := by
                rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
            _ ≤ 3 * x * E := by
                apply mul_le_mul_of_nonneg_right _ hE0
                exact le_trans (by exact_mod_cast Nat.div_le_self N c) hN
      _ = ((⌊Q⌋₊ : ℕ) : ℝ) * (3 * x * E) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ Q * (3 * x * E) := mul_le_mul_of_nonneg_right (Nat.floor_le hQ) (by positivity)
  unfold Sigma1
  refine (sum_le_sum hm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : ((mRange x).card : ℝ) ≤ 3 * x := by
    have : (mRange x).card ≤ N := by
      unfold mRange
      refine (card_filter_le _ _).trans ?_
      simp
      exact le_rfl
    exact le_trans (by exact_mod_cast this) hN
  calc _ ≤ 3 * x * (Q * (3 * x * E)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by simp only [E]; ring
theorem ev_sigma1 (B : ℝ) (hB : 0 < B) : ∃ X1 : ℝ, ∀ x : ℝ, X1 ≤ x →
    4 ≤ x ∧ 1 ≤ Real.log x ∧
      (Real.log x ^ B) ^ 2 * (Real.log x * ((Real.log x ^ B) ^ 3 + Real.log x)) ≤
        Real.sqrt x := by
  have ev1 := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  have ev2 := (isLittleO_log_rpow_rpow_atTop (5 * B + 2) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  have ev3 := eventually_ge_atTop (4 : ℝ)
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp (ev1.and (ev2.and ev3))
  refine ⟨X1, fun x hx => ?_⟩
  obtain ⟨hL1, hbig, hx4⟩ := hX1 x hx
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := by linarith
  have hQ1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB.le
  refine ⟨hx4, hL1, ?_⟩
  have e : (Real.log x ^ B) ^ 5 * Real.log x ^ 2 = Real.log x ^ (5 * B + 2) := by
    rw [← Real.rpow_natCast (Real.log x ^ B) 5, ← Real.rpow_mul hL0.le,
      ← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add hL0]
    congr 1; push_cast; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx0 _),
    abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hbig
  rw [Real.sqrt_eq_rpow]
  set L := Real.log x
  set Q := L ^ B
  have a1 : Q ^ 5 * L ≤ Q ^ 5 * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have a2 : Q ^ 2 ≤ Q ^ 5 := pow_le_pow_right₀ hQ1 (by norm_num)
  have a3 : Q ^ 2 * L ^ 2 ≤ Q ^ 5 * L ^ 2 := mul_le_mul_of_nonneg_right a2 (by positivity)
  calc Q ^ 2 * (L * (Q ^ 3 + L)) = Q ^ 5 * L + Q ^ 2 * L ^ 2 := by ring
    _ ≤ 2 * (Q ^ 5 * L ^ 2) := by linarith
    _ ≤ x ^ (1 / 2 : ℝ) := by rw [e]; linarith
theorem bound3_2_of (h7 : Lemma1_7) : Bound3_2 := by
  intro B hB
  obtain ⟨K7, hK7⟩ := h7 (2 * B + 5) (by positivity)
  obtain ⟨X1, hX1⟩ := ev_sigma1 B hB
  set A := 2 * B + 5 with hAdef
  set X := max X1 2
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  set LX := Real.log X
  have hLX : l2 ≤ LX := Real.log_le_log (by norm_num) (le_max_right _ _)
  have hX2 : (2 : ℝ) ≤ X := le_max_right _ _
  set QX := LX ^ B
  have hQX : 0 < QX := Real.rpow_pos_of_pos (by linarith) _
  set bnd := 27 * X ^ 3 * QX * (QX ^ 3 + 3 * X)
  set low := 4 * l2 ^ 6 / QX
  have hlow : 0 < low := by positivity
  set K := |K7|
  have hK : 0 ≤ K := abs_nonneg _
  set Kb := 6 * K + 6 * K * 2 ^ A + 6 + 96 * K
  refine ⟨max (bnd / low) Kb, fun x hx2 => ?_⟩
  have hx0 : 0 < x := by linarith
  set L := Real.log x
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx2
  have hL0 : 0 < L := by linarith
  set Q := L ^ B
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hL0 _
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = x ^ 2 * L ^ 6 / Q := ⟨_, rfl⟩
  have hT0 : 0 < T := by rw [hT]; positivity
  have eR : max (bnd / low) Kb * x ^ 2 * L ^ 6 / Q = max (bnd / low) Kb * T := by
    rw [hT]; ring
  rw [eR]
  rcases le_or_gt x X with hxX | hxX
  · have hLLX : L ≤ LX := Real.log_le_log hx0 hxX
    have hQQX : Q ≤ QX := Real.rpow_le_rpow hL0.le hLLX hB.le
    have h1 := sigma1_crude x Q (by linarith) hQ0.le
    have h2 : 27 * x ^ 3 * Q * (Q ^ 3 + 3 * x) ≤ bnd := by
      simp only [bnd]; gcongr
    have h3 : low ≤ T := by
      rw [hT]
      apply div_le_div₀ (by positivity) _ hQ0 hQQX
      have h4 : (2 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx2 2
      have h5 : l2 ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ hl2.le hL2 6
      calc 4 * l2 ^ 6 = 2 ^ 2 * l2 ^ 6 := by norm_num
        _ ≤ x ^ 2 * L ^ 6 := mul_le_mul h4 h5 (by positivity) (by positivity)
    calc Sigma1 x Q ≤ bnd := h1.trans h2
      _ = bnd / low * low := by field_simp
      _ ≤ bnd / low * T := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ max (bnd / low) Kb * T := mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le
  · obtain ⟨hx4, hL1, hE⟩ := hX1 x (le_trans (le_max_left _ _) hxX.le)
    have hE' : Q ^ 2 * (L * (Q ^ 3 + L)) ≤ Real.sqrt x := hE
    have hQ1 : 1 ≤ Q := Real.one_le_rpow hL1 hB.le
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hsx2 : 2 ≤ Real.sqrt x := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hx4
    have hsxx : Real.sqrt x ≤ x := by nlinarith
    have hQ3 : 1 ≤ Q ^ 3 := one_le_pow₀ hQ1
    have hQQ3 : Q ≤ Q ^ 3 := by
      calc Q = Q ^ 1 := (pow_one Q).symm
        _ ≤ Q ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
    have hQL : Q ≤ L * (Q ^ 3 + L) := by nlinarith
    have h1LQ : 1 ≤ L * (Q ^ 3 + L) := by linarith
    have hQ2 : 0 < Q ^ 2 := by positivity
    have hQs : Q ≤ Real.sqrt x := by
      calc Q ≤ Q ^ 2 := by nlinarith
        _ ≤ Q ^ 2 * (L * (Q ^ 3 + L)) := le_mul_of_one_le_right hQ2.le h1LQ
        _ ≤ _ := hE'
    have hQ3x : Q ^ 3 ≤ x := by
      calc Q ^ 3 = Q ^ 2 * Q := by ring
        _ ≤ Q ^ 2 * (L * (Q ^ 3 + L)) := mul_le_mul_of_nonneg_left hQL hQ2.le
        _ ≤ x := hE'.trans hsxx
    have hQx : Q ≤ x := hQs.trans hsxx
    set P := K * (Q * L ^ 2 + x * (L / 2) ^ (-A)) + Real.sqrt x * (Q ^ 3 + L) with hPdef
    set R : ℕ → ℝ := fun c => K * x * L * (c.divisors.card : ℝ) / (c * Q) with hRdef
    have hP0 : 0 ≤ P := by rw [hPdef]; positivity
    have hR0 : ∀ c, 0 ≤ R c := fun c => by rw [hRdef]; positivity
    have hB' : ∀ m ∈ mRange x, ∀ c : ℕ, 1 ≤ c → (c : ℝ) ≤ Q → ∀ t : ℕ, 1 ≤ t → t ≤ ⌊x⌋₊ →
        |apSum (DeltaQ Q) (t : ℝ) c m| ≤ P + R c * (Nat.gcd c m : ℝ) :=
      fun m _ c hc hcQ t ht htx =>
        apSum_bound A K7 (by positivity) hK7 x Q hx4 hQ1 hQs c m hc hcQ t ht htx
    have hS := sigma1_le_sum x Q (by linarith) hQ0.le hQx P hP0 R hR0 hB'
    set U := ⌊Q⌋₊
    obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ∑ c ∈ Icc 1 U, (c.divisors.card : ℝ) ^ 2 / c := ⟨_, rfl⟩
    have hH0 : 0 ≤ H := by rw [hH]; exact sum_nonneg (fun _ _ => by positivity)
    have hsumR : ∑ c ∈ Icc 1 U, R c * (2 * x * (c.divisors.card : ℝ)) =
        2 * K * x ^ 2 * L / Q * H := by
      rw [hH, mul_sum]; apply sum_congr rfl; intro c hc
      have hc0 : (c : ℝ) ≠ 0 := by
        have : (0 : ℝ) < c := by exact_mod_cast (mem_Icc.mp hc).1
        exact this.ne'
      rw [hRdef]; field_simp
    have hlogU : Real.log U ≤ L := by
      rcases Nat.eq_zero_or_pos U with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; exact hL0.le
      · exact Real.log_le_log (by exact_mod_cast h) ((Nat.floor_le hQ0.le).trans hQx)
    have hHle : H ≤ (2 * L) ^ 4 := by
      rw [hH]
      refine (sum_sq_divisors_div_le U).trans (pow_le_pow_left₀ (Hn_nonneg U) ?_ 4)
      exact (Hn_le U).trans (by linarith)
    have hl3 : Real.log (3 * x) ≤ 3 * L := by
      rw [Real.log_mul (by norm_num) hx0.ne']
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    rw [hsumR] at hS
    have hW0 : 0 ≤ 2 * x * Q * P + 2 * K * x ^ 2 * L / Q * H := by positivity
    have hS2 : Sigma1 x Q ≤ 3 * L * (2 * x * Q * P + 2 * K * x ^ 2 * L / Q * (16 * L ^ 4)) := by
      refine hS.trans ?_
      apply mul_le_mul hl3 _ hW0 (by positivity)
      have : 2 * K * x ^ 2 * L / Q * H ≤ 2 * K * x ^ 2 * L / Q * (16 * L ^ 4) :=
        mul_le_mul_of_nonneg_left (hHle.trans (le_of_eq (by ring))) (by positivity)
      linarith
    have i1 : x * Q * (Q * L ^ 2) * L ≤ T := by
      rw [hT, le_div_iff₀ hQ0]
      have hxL : Q ^ 3 ≤ x * L ^ 3 :=
        hQ3x.trans (le_mul_of_one_le_right hx0.le (one_le_pow₀ hL1))
      calc x * Q * (Q * L ^ 2) * L * Q = (x * L ^ 3) * Q ^ 3 := by ring
        _ ≤ (x * L ^ 3) * (x * L ^ 3) := mul_le_mul_of_nonneg_left hxL (by positivity)
        _ = x ^ 2 * L ^ 6 := by ring
    have i3 : x * Q * (Real.sqrt x * (Q ^ 3 + L)) * L ≤ T := by
      rw [hT, le_div_iff₀ hQ0]
      calc x * Q * (Real.sqrt x * (Q ^ 3 + L)) * L * Q =
            (x * Real.sqrt x) * (Q ^ 2 * (L * (Q ^ 3 + L))) := by ring
        _ ≤ (x * Real.sqrt x) * Real.sqrt x := mul_le_mul_of_nonneg_left hE' (by positivity)
        _ = x ^ 2 := by rw [mul_assoc, hsq]; ring
        _ ≤ x ^ 2 * L ^ 6 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1)
    have i2 : x * Q * (x * (L / 2) ^ (-A)) * L ≤ 2 ^ A * T := by
      have e1 : (L / 2) ^ (-A) = L ^ (-A) * (2 : ℝ) ^ A := by
        rw [Real.div_rpow hL0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp
      have e2 : Q * L * L ^ (-A) = L ^ (B + 1 + -A) := by
        rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
      have e3 : L ^ 6 / Q = L ^ ((6 : ℝ) - B) := by
        rw [Real.rpow_sub hL0, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hle : L ^ (B + 1 + -A) ≤ L ^ ((6 : ℝ) - B) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hAdef]; linarith)
      calc x * Q * (x * (L / 2) ^ (-A)) * L = 2 ^ A * x ^ 2 * (Q * L * L ^ (-A)) := by
            rw [e1]; ring
        _ = 2 ^ A * x ^ 2 * L ^ (B + 1 + -A) := by rw [e2]
        _ ≤ 2 ^ A * x ^ 2 * L ^ ((6 : ℝ) - B) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 ^ A * T := by rw [hT, ← e3]; ring
    have eW : 3 * L * (2 * x * Q * P + 2 * K * x ^ 2 * L / Q * (16 * L ^ 4)) =
        6 * K * (x * Q * (Q * L ^ 2) * L) + 6 * K * (x * Q * (x * (L / 2) ^ (-A)) * L) +
          6 * (x * Q * (Real.sqrt x * (Q ^ 3 + L)) * L) + 96 * K * T := by
      rw [hPdef, hT]; ring
    have j1 := mul_le_mul_of_nonneg_left i1 (by positivity : (0 : ℝ) ≤ 6 * K)
    have j2 := mul_le_mul_of_nonneg_left i2 (by positivity : (0 : ℝ) ≤ 6 * K)
    have j3 := mul_le_mul_of_nonneg_left i3 (by norm_num : (0 : ℝ) ≤ 6)
    have hKb : Kb * T = 6 * K * T + 6 * K * (2 ^ A * T) + 6 * T + 96 * K * T := by
      simp only [Kb]; ring
    calc Sigma1 x Q ≤ _ := hS2
      _ = _ := eW
      _ ≤ Kb * T := by rw [hKb]; linarith
      _ ≤ max (bnd / low) Kb * T := mul_le_mul_of_nonneg_right (le_max_right _ _) hT0.le
theorem bound3_2_of_siegelWalfisz (hSW : SiegelWalfisz) : Bound3_2 :=
  bound3_2_of (lemma1_7_of (bound2_4_of hSW))
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Theorem1Chain
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset Filter
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def BoundSigma3 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    Sigma3 x (Real.log x ^ B) ^ 2 ≤ K * x ^ 4 * Real.log x ^ 13 / Real.log x ^ B
def MainTerm4 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (Real.log x ^ B) n * Λ (m - n) - x * singular m|
      ≤ K * x ^ 2 * Real.log x ^ 4 / Real.log x ^ B
def Bound3_9 : Prop :=
  ∀ B : ℝ, 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    Sigma x (Real.log x ^ B) ≤ K * x ^ 2 * (Real.log x ^ B) ^ (-(1 : ℝ) / 2) * Real.log x ^ 8
theorem sigma_crude (x Q : ℝ) (hx : 1 ≤ x) (hQ : 0 ≤ Q) :
    Sigma x Q ≤ 3 * x * (x * (Q ^ 3 + Real.log x) * Real.log (3 * x)) := by
  have hx0 : 0 < x := by linarith
  have hl3 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hper : ∀ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n)| ≤
      x * (Q ^ 3 + Real.log x) * Real.log (3 * x) := by
    intro m hm
    simp only [mRange, mem_filter, mem_Icc] at hm
    have hmR : (m : ℝ) ≤ 3 * x :=
      le_trans (by exact_mod_cast hm.1.2) (Nat.floor_le (by linarith))
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q n * Λ (m - n)| ≤
        (Q ^ 3 + Real.log x) * Real.log (3 * x) := by
      intro n hn
      have hn1 := (mem_Icc.mp hn).1
      have hnR : (n : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hn).2) (Nat.floor_le hx0.le)
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have h1 : |DeltaQ Q n| ≤ Q ^ 3 + Real.log x :=
        (abs_DeltaQ_le_cube_log Q hQ n).trans
          (by gcongr)
      have h2 : Λ (m - n) ≤ Real.log (3 * x) := vonMangoldt_le_log_of_le _ _ (by linarith)
        (le_trans (by exact_mod_cast Nat.sub_le m n) hmR)
      exact mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    refine (sum_le_sum hpt).trans ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le)
      (by positivity)) hl3
  unfold Sigma
  refine (sum_le_sum hper).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_mRange_le x hx0.le) (by positivity)
theorem bound3_9_of (h1 : Bound3_2) (h2 : BoundSigma2) (h3 : BoundSigma3) : Bound3_9 := by
  intro B hB
  obtain ⟨K1, hK1⟩ := h1 B hB
  obtain ⟨K2, hK2⟩ := h2 B hB
  obtain ⟨K3, hK3⟩ := h3 B hB
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  set S0 := (l2 ^ B) ^ (-(1 : ℝ) / 2)
  have hS0 : 0 < S0 := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hl2 _) _
  set c := Real.sqrt (|K3| / l2 ^ 3)
  set Km := |K1| * S0 / l2 ^ 2 + |K2| + c
  refine ⟨max Km (18 / l2 ^ 8), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set L := Real.log x
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx
  have hL0 : 0 < L := by linarith
  set Q := L ^ B
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hL0 _
  set s := Q ^ (-(1 : ℝ) / 2)
  have hs0 : 0 < s := Real.rpow_pos_of_pos hQ0 _
  set P := x ^ 2 * s * L ^ 8
  have hP0 : 0 < P := by positivity
  have eR : max Km (18 / l2 ^ 8) * x ^ 2 * s * L ^ 8 = max Km (18 / l2 ^ 8) * P := by ring
  rw [eR]
  have hSig0 : 0 ≤ Sigma x Q := sum_nonneg (fun _ _ => abs_nonneg _)
  rcases lt_or_ge Q 1 with hQ1 | hQ1
  · 
    have hL1 : L < 1 := by
      by_contra h
      exact absurd (Real.one_le_rpow (not_lt.mp h) hB.le) (not_le.mpr hQ1)
    have hs1 : 1 ≤ s := by
      have := Real.rpow_le_rpow_of_nonpos hQ0 hQ1.le (by norm_num : -(1 : ℝ) / 2 ≤ 0)
      rwa [Real.one_rpow] at this
    have hcr := sigma_crude x Q (by linarith) hQ0.le
    have hl3 : Real.log (3 * x) ≤ 3 := by
      rw [Real.log_mul (by norm_num) hx0.ne']
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hQ3 : Q ^ 3 ≤ 1 := pow_le_one₀ hQ0.le hQ1.le
    have hl30 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
    have hsm : Sigma x Q ≤ 18 * x ^ 2 := by
      refine hcr.trans ?_
      have : (Q ^ 3 + L) * Real.log (3 * x) ≤ 2 * 3 :=
        mul_le_mul (by linarith) hl3 hl30 (by norm_num)
      nlinarith
    have hL8 : l2 ^ 8 ≤ L ^ 8 := pow_le_pow_left₀ hl2.le hL2 8
    have hP : 18 * x ^ 2 ≤ 18 / l2 ^ 8 * P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : x ^ 2 * l2 ^ 8 ≤ x ^ 2 * s * L ^ 8 := by
        calc x ^ 2 * l2 ^ 8 = x ^ 2 * 1 * l2 ^ 8 := by ring
          _ ≤ x ^ 2 * s * L ^ 8 := by gcongr
      simp only [P]; linarith
    exact hsm.trans (hP.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hP0.le))
  · have hsplit := Sigma_le_sum x Q (by linarith) hQ1
    have hQinv : Q⁻¹ = s * s := by
      rw [← Real.rpow_add hQ0, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by norm_num,
        Real.rpow_neg_one]
    have hsS : s ≤ S0 :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hl2 _)
        (Real.rpow_le_rpow hl2.le hL2 hB.le) (by norm_num)
    have hS1 : Sigma1 x Q ≤ |K1| * S0 / l2 ^ 2 * P := by
      have a := hK1 x hx
      have a0 : 0 ≤ x ^ 2 * L ^ 6 / Q := by positivity
      have b : x ^ 2 * L ^ 6 / Q ≤ S0 / l2 ^ 2 * P := by
        rw [div_eq_mul_inv, hQinv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have hL6 : L ^ 6 * l2 ^ 2 ≤ L ^ 8 := by
          have : l2 ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hl2.le hL2 2
          calc L ^ 6 * l2 ^ 2 ≤ L ^ 6 * L ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = L ^ 8 := by ring
        have := mul_le_mul hL6 hsS hs0.le (by positivity)
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ x ^ 2 * s)
        calc x ^ 2 * L ^ 6 * (s * s) * l2 ^ 2 = x ^ 2 * s * (L ^ 6 * l2 ^ 2 * s) := by ring
          _ ≤ x ^ 2 * s * (L ^ 8 * S0) := this
          _ = S0 * P := by simp only [P]; ring
      calc Sigma1 x Q ≤ K1 * x ^ 2 * L ^ 6 / Q := a
        _ = K1 * (x ^ 2 * L ^ 6 / Q) := by ring
        _ ≤ |K1| * (x ^ 2 * L ^ 6 / Q) := mul_le_mul_of_nonneg_right (le_abs_self _) a0
        _ ≤ |K1| * (S0 / l2 ^ 2 * P) := mul_le_mul_of_nonneg_left b (abs_nonneg _)
        _ = _ := by ring
    have hS2 : Sigma2 x Q ≤ |K2| * P := by
      have a := hK2 x hx
      calc Sigma2 x Q ≤ K2 * x ^ 2 * s * L ^ 8 := a
        _ = K2 * P := by simp only [P]; ring
        _ ≤ |K2| * P := mul_le_mul_of_nonneg_right (le_abs_self _) hP0.le
    have hS3 : Sigma3 x Q ≤ c * P := by
      have a := hK3 x hx
      have h30 : 0 ≤ Sigma3 x Q := sum_nonneg (fun _ _ => abs_nonneg _)
      have hc2 : c ^ 2 = |K3| / l2 ^ 3 := Real.sq_sqrt (by positivity)
      have hsq : Sigma3 x Q ^ 2 ≤ (c * P) ^ 2 := by
        refine a.trans ?_
        have hL13 : L ^ 13 * l2 ^ 3 ≤ L ^ 16 := by
          have : l2 ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hl2.le hL2 3
          calc L ^ 13 * l2 ^ 3 ≤ L ^ 13 * L ^ 3 := mul_le_mul_of_nonneg_left this (by positivity)
            _ = L ^ 16 := by ring
        rw [mul_pow, hc2, div_eq_mul_inv _ Q, hQinv]
        have e : (|K3| / l2 ^ 3) * P ^ 2 = |K3| * (x ^ 4 * L ^ 16 * (s * s)) / l2 ^ 3 := by
          simp only [P]; ring
        rw [e, le_div_iff₀ (by positivity)]
        have hss : 0 ≤ x ^ 4 * (s * s) := by positivity
        have := mul_le_mul_of_nonneg_left hL13 hss
        calc K3 * x ^ 4 * L ^ 13 * (s * s) * l2 ^ 3 = K3 * (x ^ 4 * (s * s) * (L ^ 13 * l2 ^ 3)) := by
              ring
          _ ≤ |K3| * (x ^ 4 * (s * s) * (L ^ 13 * l2 ^ 3)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |K3| * (x ^ 4 * (s * s) * L ^ 16) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
          _ = _ := by ring
      have hcP : 0 ≤ c * P := mul_nonneg (Real.sqrt_nonneg _) hP0.le
      nlinarith
    calc Sigma x Q ≤ Sigma1 x Q + Sigma2 x Q + Sigma3 x Q := hsplit
      _ ≤ |K1| * S0 / l2 ^ 2 * P + |K2| * P + c * P := by linarith
      _ = Km * P := by simp only [Km]; ring
      _ ≤ max Km (18 / l2 ^ 8) * P := mul_le_mul_of_nonneg_right (le_max_left _ _) hP0.le
theorem log_rpow_le_sqrt (a : ℝ) (ha : 0 ≤ a) : ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    Real.log x ^ a ≤ K * Real.sqrt x := by
  have ev := (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp ev
  set X := max X0 2
  have hX2 : (2 : ℝ) ≤ X := le_max_right _ _
  refine ⟨1 + Real.log X ^ a, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsx : 1 ≤ Real.sqrt x := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hLX0 : 0 ≤ Real.log X ^ a := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  rcases le_or_gt x X with h | h
  · have : Real.log x ^ a ≤ Real.log X ^ a :=
      Real.rpow_le_rpow hL0 (Real.log_le_log hx0 h) ha
    nlinarith
  · have hb := hX0 x (le_trans (le_max_left _ _) h.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0 _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul, ← Real.sqrt_eq_rpow] at hb
    nlinarith
theorem rpow_le_of_ge {l L : ℝ} (hl : 0 < l) (hlL : l ≤ L) {a b : ℝ} (hab : a ≤ b) :
    L ^ a ≤ l ^ (a - b) * L ^ b := by
  have hL : 0 < L := lt_of_lt_of_le hl hlL
  have e : L ^ a = L ^ (a - b) * L ^ b := by rw [← Real.rpow_add hL]; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hl hlL (by linarith)) (Real.rpow_nonneg hL.le _)
theorem theorem1_range_eq (x : ℝ) (hx : 0 ≤ x) :
    (range (⌊3 * x⌋₊ + 1)).filter (fun m : ℕ => 2 * x < (m : ℝ)) = mRange x := by
  ext m
  simp only [mRange, mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have : 0 < m := by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this
    exact ⟨⟨by omega, by omega⟩, h2⟩
  · rintro ⟨⟨_, h1⟩, h2⟩
    exact ⟨by omega, h2⟩
theorem abs_N2_sub_le (x Q : ℝ) (m : ℕ) :
    |N2 x m - x * singular m| ≤
      |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) - x * singular m| +
      |∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n)| +
      |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) - N2 x m| := by
  have e : ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) - ∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n) := by
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro n _; unfold DeltaQ; ring
  set A := ∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n)
  set D := ∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ Q n * Λ (m - n)
  set E := ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n)
  have : N2 x m - x * singular m = (A - x * singular m) - D - (E - N2 x m) := by rw [e]; ring
  rw [this]
  calc |A - x * singular m - D - (E - N2 x m)| ≤ |A - x * singular m - D| + |E - N2 x m| :=
        abs_sub _ _
    _ ≤ |A - x * singular m| + |D| + |E - N2 x m| := by
        have := abs_sub (A - x * singular m) D
        linarith
theorem theorem1_of_bound3_9 (h9 : Bound3_9) (h4 : MainTerm4) : Theorem1 := by
  intro C hC
  set B := 2 * C + 16 with hBdef
  have hB : 0 < B := by positivity
  obtain ⟨K4, hK4⟩ := h4 B hB
  obtain ⟨K9, hK9⟩ := h9 B hB
  obtain ⟨KP, hKP⟩ := log_rpow_le_sqrt (3 + C) (by linarith)
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  refine ⟨|K4| * l2 ^ ((4 - B) - -C) + |K9| + 1296 * KP, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set L := Real.log x
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx
  have hL0 : 0 < L := by linarith
  set T := x ^ 2 * L ^ (-C)
  have hT0 : 0 < T := by positivity
  rw [theorem1_range_eq x hx0.le]
  have hsum := sum_le_sum (fun m (_ : m ∈ mRange x) => abs_N2_sub_le x (L ^ B) m)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  have hM : ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (L ^ B) n * Λ (m - n) - x * singular m|
      ≤ |K4| * l2 ^ ((4 - B) - -C) * T := by
    refine (hK4 x hx).trans ?_
    have e : L ^ 4 / L ^ B = L ^ (4 - B) := by
      rw [Real.rpow_sub hL0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h := rpow_le_of_ge hl2 hL2 (show 4 - B ≤ -C by rw [hBdef]; linarith)
    have hp : 0 ≤ x ^ 2 * L ^ (4 - B) := by positivity
    calc K4 * x ^ 2 * L ^ 4 / L ^ B = K4 * (x ^ 2 * L ^ (4 - B)) := by rw [← e]; ring
      _ ≤ |K4| * (x ^ 2 * L ^ (4 - B)) := mul_le_mul_of_nonneg_right (le_abs_self _) hp
      _ ≤ |K4| * (x ^ 2 * (l2 ^ ((4 - B) - -C) * L ^ (-C))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (abs_nonneg _)
      _ = _ := by simp only [T]; ring
  have hS : Sigma x (L ^ B) ≤ |K9| * T := by
    refine (hK9 x hx).trans ?_
    have e : (L ^ B) ^ (-(1 : ℝ) / 2) * L ^ 8 = L ^ (-C) := by
      rw [← Real.rpow_mul hL0.le, ← Real.rpow_natCast L 8, ← Real.rpow_add hL0]
      congr 1; rw [hBdef]; push_cast; ring
    have hp : 0 ≤ x ^ 2 * L ^ (-C) := by positivity
    calc K9 * x ^ 2 * (L ^ B) ^ (-(1 : ℝ) / 2) * L ^ 8
        = K9 * (x ^ 2 * ((L ^ B) ^ (-(1 : ℝ) / 2) * L ^ 8)) := by ring
      _ = K9 * T := by rw [e]
      _ ≤ |K9| * T := mul_le_mul_of_nonneg_right (le_abs_self _) hT0.le
  have hP : ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, Λ n * Λ (m - n) - N2 x m| ≤ 1296 * KP * T := by
    refine (sum_ppErr_le x hx).trans ?_
    have e : L ^ 3 = L ^ (3 + C) * L ^ (-C) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_natCast L 3]
      congr 1; push_cast; ring
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have h := hKP x hx
    have hp : 0 ≤ x * Real.sqrt x * L ^ (-C) := by positivity
    calc 1296 * x * Real.sqrt x * L ^ 3 = 1296 * (x * Real.sqrt x * L ^ (-C)) * L ^ (3 + C) := by
          rw [e]; ring
      _ ≤ 1296 * (x * Real.sqrt x * L ^ (-C)) * (KP * Real.sqrt x) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1296 * KP * (x ^ 2 * L ^ (-C)) := by
          rw [show x ^ 2 = Real.sqrt x * Real.sqrt x * x by rw [hsq]; ring]; ring
  have hSig : ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, DeltaQ (L ^ B) n * Λ (m - n)| =
      Sigma x (L ^ B) := rfl
  rw [hSig] at hsum
  calc _ ≤ _ := hsum
    _ ≤ |K4| * l2 ^ ((4 - B) - -C) * T + |K9| * T + 1296 * KP * T := by linarith
    _ = _ := by simp only [T]; ring
theorem theorem1_of (h3 : BoundSigma3) (h4 : MainTerm4) (hSW : SiegelWalfisz) : Theorem1 :=
  theorem1_of_bound3_9
    (bound3_9_of (bound3_2_of_siegelWalfisz hSW) (boundSigma2_of_siegelWalfisz hSW) h3) h4
theorem theorem1_of_cited (h3 : BoundSigma3) (h4 : MainTerm4) (hSW : SiegelWalfisz) :
    Theorem1 :=
  theorem1_of h3 h4 hSW
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.DivisorEps
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset Filter Topology
open scoped ArithmeticFunction.Moebius
theorem abs_dr_le (U r : ℕ) : |dr U r| ≤ (r.divisors.card : ℝ) := by
  unfold dr
  calc |∑ c ∈ r.divisors.filter (· ≤ U), (μ c : ℝ)|
      ≤ ∑ c ∈ r.divisors.filter (· ≤ U), |(μ c : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ c ∈ r.divisors.filter (· ≤ U), (1 : ℝ) := by
        apply sum_le_sum
        intro c _
        have h := ArithmeticFunction.abs_moebius_le_one (n := c)
        rw [← Int.cast_abs]
        exact_mod_cast h
    _ = ((r.divisors.filter (· ≤ U)).card : ℝ) := by simp
    _ ≤ (r.divisors.card : ℝ) := by exact_mod_cast card_filter_le _ _
theorem exists_pow_le_two_pow (k : ℕ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ a : ℕ, ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) one_lt_two
  have ht' : Tendsto (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ k / 2 ^ (a + 1)) atTop (𝓝 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  obtain ⟨S, hS⟩ := ht'.bddAbove_range
  refine ⟨max 1 (2 * S), le_max_left _ _, fun a => ?_⟩
  have h1 : ((a + 1 : ℕ) : ℝ) ^ k / 2 ^ (a + 1) ≤ S := hS ⟨a, rfl⟩
  have h2 : (0 : ℝ) < 2 ^ (a + 1) := by positivity
  rw [div_le_iff₀ h2] at h1
  push_cast at h1
  have h3 : (0 : ℝ) < 2 ^ a := by positivity
  calc ((a : ℝ) + 1) ^ k ≤ S * 2 ^ (a + 1) := h1
    _ = (2 * S) * 2 ^ a := by ring
    _ ≤ max 1 (2 * S) * 2 ^ a := by gcongr; exact le_max_right _ _
theorem prime_pow_factor_le (k : ℕ) (M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ a : ℕ, ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a) (p a : ℕ) (hp : 2 ≤ p) :
    ((a : ℝ) + 1) ^ k ≤ (if p < 2 ^ k then M else 1) * (p : ℝ) ^ a := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  split_ifs with h
  · calc ((a : ℝ) + 1) ^ k ≤ M * 2 ^ a := hM a
      _ ≤ M * (p : ℝ) ^ a := by gcongr
  · push Not at h
    have ha : (a : ℝ) + 1 ≤ 2 ^ a := by
      have := Nat.lt_two_pow_self (n := a)
      exact_mod_cast this
    have hpk : ((2 : ℝ) ^ k) ≤ p := by exact_mod_cast h
    calc ((a : ℝ) + 1) ^ k ≤ ((2 : ℝ) ^ a) ^ k := by gcongr
      _ = ((2 : ℝ) ^ k) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (p : ℝ) ^ a := by gcongr
      _ = 1 * (p : ℝ) ^ a := by ring
theorem card_divisors_pow_le (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ k ≤ C * n := by
  obtain ⟨M, hM1, hM⟩ := exists_pow_le_two_pow k
  refine ⟨M ^ (2 ^ k), one_le_pow₀ hM1, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0]
  push_cast
  rw [← prod_pow]
  have hg : ∀ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ^ k ≤
      (if p < 2 ^ k then M else 1) * (p : ℝ) ^ n.factorization p := by
    intro p hp
    exact prime_pow_factor_le k M hM1 hM p _ (Nat.prime_of_mem_primeFactors hp).two_le
  calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) ^ k
      ≤ ∏ p ∈ n.primeFactors, ((if p < 2 ^ k then M else 1) * (p : ℝ) ^ n.factorization p) :=
        prod_le_prod (fun p _ => by positivity) hg
    _ = (∏ p ∈ n.primeFactors, (if p < 2 ^ k then M else 1)) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := prod_mul_distrib
    _ ≤ M ^ (2 ^ k) * n := by
        have hn' : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
          conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
          push_cast; rfl
        rw [← hn']
        gcongr
        rw [← prod_filter, prod_const]
        apply pow_le_pow_right₀ hM1
        calc (n.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
              apply card_le_card
              intro p hp
              simp only [mem_filter] at hp
              simpa using hp.2
          _ = 2 ^ k := card_range _
theorem card_divisors_le_rpow (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ((k : ℝ)⁻¹) := by
  obtain ⟨C, hC1, hC⟩ := card_divisors_pow_le k
  refine ⟨C ^ ((k : ℝ)⁻¹), by positivity, fun n hn => ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hd0 : (0 : ℝ) ≤ n.divisors.card := by positivity
  calc (n.divisors.card : ℝ) = ((n.divisors.card : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast hd0 hk0).symm
    _ ≤ (C * n) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) (hC n hn) (by positivity)
    _ = C ^ ((k : ℝ)⁻¹) * (n : ℝ) ^ ((k : ℝ)⁻¹) :=
        Real.mul_rpow (by linarith) (by positivity)
theorem rpow_le_div_log_two (L e : ℝ) (hL : Real.log 2 ≤ L) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    L ^ e ≤ L / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hL0 : 0 < L := lt_of_lt_of_le hl2 hL
  have hdiv : L ≤ L / Real.log 2 := by
    rw [le_div_iff₀ hl2]; nlinarith
  rcases le_or_gt L 1 with h | h
  · calc L ^ e ≤ 1 := Real.rpow_le_one hL0.le h he0
      _ ≤ L / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
  · calc L ^ e ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le he1
      _ = L := Real.rpow_one L
      _ ≤ L / Real.log 2 := hdiv
theorem card_divisors_le_log (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x → ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ 3 * (Real.log x ^ B) ^ 2 → (r.divisors.card : ℝ) ≤ K * Real.log x := by
  set k : ℕ := ⌈2 * B⌉₊ + 1 with hk
  have hk1 : 1 ≤ k := by omega
  obtain ⟨C, hC, hCd⟩ := card_divisors_le_rpow k hk1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  refine ⟨C * 3 ^ ((k : ℝ)⁻¹) / Real.log 2, by positivity, fun x hx r hr hrx => ?_⟩
  have hL : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hL0 : 0 < Real.log x := lt_of_lt_of_le hl2 hL
  have hQ : (Real.log x ^ B) ^ 2 = Real.log x ^ (2 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; push_cast; ring_nf
  have he0 : 0 ≤ 2 * B / k := by positivity
  have he1 : 2 * B / k ≤ 1 := by
    rw [div_le_one hkpos]
    have := Nat.le_ceil (2 * B)
    have : ((⌈2 * B⌉₊ : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [hk]; push_cast; ring
    linarith
  have h1 := hCd r hr
  have h2 : (r : ℝ) ^ ((k : ℝ)⁻¹) ≤ (3 * Real.log x ^ (2 * B)) ^ ((k : ℝ)⁻¹) := by
    rw [← hQ]; exact Real.rpow_le_rpow (by positivity) hrx (by positivity)
  have h3 : (3 * Real.log x ^ (2 * B)) ^ ((k : ℝ)⁻¹) =
      3 ^ ((k : ℝ)⁻¹) * Real.log x ^ (2 * B / k) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hL0.le]
    rfl
  have h4 := rpow_le_div_log_two (Real.log x) (2 * B / k) hL he0 he1
  calc (r.divisors.card : ℝ) ≤ C * (r : ℝ) ^ ((k : ℝ)⁻¹) := h1
    _ ≤ C * (3 ^ ((k : ℝ)⁻¹) * Real.log x ^ (2 * B / k)) := by rw [← h3]; gcongr
    _ ≤ C * (3 ^ ((k : ℝ)⁻¹) * (Real.log x / Real.log 2)) := by gcongr
    _ = C * 3 ^ ((k : ℝ)⁻¹) / Real.log 2 * Real.log x := by ring
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma3
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem log_natCast_le_of_le (k : ℕ) (y : ℝ) (hy : 1 ≤ y) (hk : (k : ℝ) ≤ y) :
    Real.log k ≤ Real.log y := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_nonneg hy
  · exact Real.log_le_log (by exact_mod_cast h) hk
theorem sigma3_crude (x Q : ℝ) (hx : 1 ≤ x) (hQ : 0 ≤ Q) :
    Sigma3 x Q ≤
      3 * x * ((3 * x) ^ 2 * (3 * x * Real.log (3 * x) * (Q ^ 3 + Real.log (3 * x)))) := by
  have hx0 : 0 < x := by linarith
  have h3x : 1 ≤ 3 * x := by linarith
  have hl3 : 0 ≤ Real.log (3 * x) := Real.log_nonneg h3x
  set N := ⌊3 * x⌋₊ with hN
  have hNR : (N : ℝ) ≤ 3 * x := Nat.floor_le (by linarith)
  set T := 3 * x * Real.log (3 * x) * (Q ^ 3 + Real.log (3 * x)) with hT
  have hT0 : 0 ≤ T := by positivity
  have hper : ∀ m ∈ mRange x, |S3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ N (fm x Q m)| ≤ (3 * x) ^ 2 * T := by
    intro m hm
    simp only [mRange, mem_filter, mem_Icc] at hm
    have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm.1.2) hNR
    unfold S3
    have hpt : ∀ r ∈ Icc 1 N, ∀ n ∈ Icc 1 N,
        |(if ⌊Q⌋₊ < r ∧ ⌊x / Q ^ 2⌋₊ < n ∧ r * n ≤ N then
          dr ⌊Q⌋₊ r * Λ n * fm x Q m (r * n) else 0)| ≤ T := by
      intro r hr n hn
      have hrR : (r : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast (mem_Icc.mp hr).2) hNR
      have hnR : (n : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast (mem_Icc.mp hn).2) hNR
      split_ifs
      · rw [abs_mul, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 : |dr ⌊Q⌋₊ r| ≤ 3 * x := (abs_dr_le _ r).trans
          (le_trans (by exact_mod_cast Nat.card_divisors_le_self r) hrR)
        have h2 : Λ n ≤ Real.log (3 * x) := vonMangoldt_le_log_of_le n _ h3x hnR
        have h3 : |fm x Q m (r * n)| ≤ Q ^ 3 + Real.log (3 * x) := by
          unfold fm
          split_ifs
          · refine (abs_DeltaQ_le_cube_log Q hQ _).trans ?_
            exact add_le_add le_rfl (log_natCast_le_of_le _ _ h3x
              (le_trans (by exact_mod_cast Nat.sub_le m (r * n)) hmR))
          · simp only [abs_zero]; positivity
        rw [hT]
        have := mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        exact mul_le_mul this h3 (abs_nonneg _) (by positivity)
      · simp only [abs_zero]; exact hT0
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hin : ∀ r ∈ Icc 1 N, |∑ n ∈ Icc 1 N,
        (if ⌊Q⌋₊ < r ∧ ⌊x / Q ^ 2⌋₊ < n ∧ r * n ≤ N then
          dr ⌊Q⌋₊ r * Λ n * fm x Q m (r * n) else 0)| ≤ 3 * x * T := by
      intro r hr
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (hpt r hr)).trans ?_
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right hNR hT0
    refine (sum_le_sum hin).trans ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    calc (N : ℝ) * (3 * x * T) ≤ 3 * x * (3 * x * T) :=
          mul_le_mul_of_nonneg_right hNR (by positivity)
      _ = (3 * x) ^ 2 * T := by ring
  unfold Sigma3
  refine (sum_le_sum hper).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_mRange_le x hx0.le) (by positivity)
theorem S3_term_support (x Q : ℝ) (hx : 0 < x) (hQ : 0 < Q) (r n : ℕ)
    (hn : ⌊x / Q ^ 2⌋₊ < n) (hrn : r * n ≤ ⌊3 * x⌋₊) : (r : ℝ) < 3 * Q ^ 2 := by
  have hn' : x / Q ^ 2 < n := Nat.lt_of_floor_lt hn
  have hrn' : (r : ℝ) * n ≤ 3 * x :=
    le_trans (by exact_mod_cast hrn) (Nat.floor_le (by linarith))
  have hQ2 : 0 < Q ^ 2 := by positivity
  have hxn : x < n * Q ^ 2 := by rwa [div_lt_iff₀ hQ2] at hn'
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn'
  by_contra h
  push Not at h
  have : 3 * x < (r : ℝ) * n := by nlinarith
  linarith
theorem boundSigma3_of_eventually
    (h : ∀ B : ℝ, 0 < B → ∃ K X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      Sigma3 x (Real.log x ^ B) ^ 2 ≤ K * x ^ 4 * Real.log x ^ 13 / Real.log x ^ B) :
    BoundSigma3 := by
  intro B hB
  obtain ⟨K, X0, hK⟩ := h B hB
  set X1 := max X0 2
  have hX1 : 2 ≤ X1 := le_max_right _ _
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  set E := Real.log X1 ^ B
  have hlX1 : l2 ≤ Real.log X1 := Real.log_le_log (by norm_num) hX1
  have hE : 0 < E := Real.rpow_pos_of_pos (by linarith) _
  set D := 3 * X1 * ((3 * X1) ^ 2 * (3 * X1 * Real.log (3 * X1) *
      (E ^ 3 + Real.log (3 * X1))))
  have hl3X1 : 0 ≤ Real.log (3 * X1) := Real.log_nonneg (by linarith)
  have hD : 0 ≤ D := by positivity
  refine ⟨max |K| (D ^ 2 * E / (16 * l2 ^ 13)), fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set L := Real.log x
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have eR : max |K| (D ^ 2 * E / (16 * l2 ^ 13)) * x ^ 4 * L ^ 13 / L ^ B =
      max |K| (D ^ 2 * E / (16 * l2 ^ 13)) * (x ^ 4 * L ^ 13 / L ^ B) := by ring
  rw [eR]
  have hF : 0 ≤ x ^ 4 * L ^ 13 / L ^ B := by positivity
  rcases le_or_gt X1 x with hxX | hxX
  · have h1 := hK x (le_trans (le_max_left _ _) hxX)
    have eK : K * x ^ 4 * L ^ 13 / L ^ B = K * (x ^ 4 * L ^ 13 / L ^ B) := by ring
    rw [eK] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hF)
    exact (le_abs_self K).trans (le_max_left _ _)
  · 
    have hLX : L ≤ Real.log X1 := Real.log_le_log hx0 hxX.le
    have hQE : L ^ B ≤ E := Real.rpow_le_rpow hL0.le hLX hB.le
    have hl3 : Real.log (3 * x) ≤ Real.log (3 * X1) := Real.log_le_log (by linarith) (by linarith)
    have hl30 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
    have hcr := sigma3_crude x (L ^ B) (by linarith) hLB.le
    have hSD : Sigma3 x (L ^ B) ≤ D := by
      refine hcr.trans ?_
      have hA : (L ^ B) ^ 3 + Real.log (3 * x) ≤ E ^ 3 + Real.log (3 * X1) := by
        gcongr
      have hB3 : 3 * x * Real.log (3 * x) ≤ 3 * X1 * Real.log (3 * X1) := by
        gcongr
      have hC := mul_le_mul hB3 hA (by positivity) (by positivity)
      have hC2 : (3 * x) ^ 2 ≤ (3 * X1) ^ 2 := by gcongr
      have hC3 := mul_le_mul hC2 hC (by positivity) (by positivity)
      exact mul_le_mul (by linarith) hC3 (by positivity) (by positivity)
    have hS0 : 0 ≤ Sigma3 x (L ^ B) := sum_nonneg (fun _ _ => abs_nonneg _)
    have hsq : Sigma3 x (L ^ B) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hS0 hSD 2
    refine hsq.trans ?_
    have hx4 : 16 ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - 4), sq_nonneg x]
    have hL13 : l2 ^ 13 ≤ L ^ 13 := pow_le_pow_left₀ hl2.le hL2 13
    have hF' : 16 * l2 ^ 13 / E ≤ x ^ 4 * L ^ 13 / L ^ B := by
      rw [div_le_div_iff₀ hE hLB]
      have := mul_le_mul hx4 hL13 (by positivity) (by positivity)
      calc 16 * l2 ^ 13 * L ^ B ≤ x ^ 4 * L ^ 13 * L ^ B :=
            mul_le_mul_of_nonneg_right this hLB.le
        _ ≤ x ^ 4 * L ^ 13 * E := by gcongr
    calc D ^ 2 = D ^ 2 * E / (16 * l2 ^ 13) * (16 * l2 ^ 13 / E) := by
          field_simp
      _ ≤ max |K| (D ^ 2 * E / (16 * l2 ^ 13)) * (x ^ 4 * L ^ 13 / L ^ B) :=
          mul_le_mul (le_max_right _ _) hF' (by positivity) (by positivity)
theorem cauchy_abs {ι : Type*} (s : Finset ι) (w a : ι → ℝ) :
    (∑ i ∈ s, w i * |a i|) ^ 2 ≤ (∑ i ∈ s, w i ^ 2) * ∑ i ∈ s, a i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s w (fun i => |a i|)
  simpa only [sq_abs] using h
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma3Cauchy
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def T3 (U V N : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ Icc 1 N, if U < r ∧ V < n ∧ r * n ≤ N then dr U r * f (r * n) else 0
theorem abs_S3_le (U V N : ℕ) (f : ℕ → ℝ) :
    |S3 U V N f| ≤ ∑ n ∈ Icc 1 N, Λ n * |T3 U V N f n| := by
  unfold S3
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  have e : ∑ r ∈ Icc 1 N, (if U < r ∧ V < n ∧ r * n ≤ N then dr U r * Λ n * f (r * n) else 0) =
      Λ n * T3 U V N f n := by
    unfold T3
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    split_ifs <;> ring
  rw [e, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
theorem sigma3_sq_le_cauchy (x Q : ℝ) :
    Sigma3 x Q ^ 2 ≤
      (∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, Λ n ^ 2) *
        ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
          T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n ^ 2 := by
  set N := ⌊3 * x⌋₊
  set T := fun p : ℕ × ℕ => T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ N (fm x Q p.1) p.2
  have h1 : Sigma3 x Q ≤ ∑ p ∈ mRange x ×ˢ Icc 1 N, Λ p.2 * |T p| := by
    rw [sum_product]
    unfold Sigma3
    exact sum_le_sum fun m _ => abs_S3_le _ _ _ _
  have h0 : 0 ≤ Sigma3 x Q := sum_nonneg (fun _ _ => abs_nonneg _)
  have h2 := cauchy_abs (mRange x ×ˢ Icc 1 N) (fun p => Λ p.2) T
  rw [sum_product, sum_product] at h2
  exact (pow_le_pow_left₀ h0 h1 2).trans (by rw [sum_product] at *; exact h2)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma3Diag
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped Classical
theorem diag_inner_le (x : ℝ) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (r N m : ℕ) (hr : 1 ≤ r) :
    ∑ n ∈ Icc 1 N, (if (m : ℝ) - x ≤ ((r * n : ℕ) : ℝ) ∧ r * n < m then
        g (m - r * n) else 0) ≤
      ∑ k ∈ (Icc 1 ⌊x⌋₊).filter (fun k => k % r = m % r), g k := by
  rw [← sum_filter]
  set F := (Icc 1 N).filter
    (fun n => (m : ℝ) - x ≤ ((r * n : ℕ) : ℝ) ∧ r * n < m)
  have hlt : ∀ n ∈ F, r * n < m := by
    intro n hn
    exact (mem_filter.mp hn).2.2
  have hinj : Set.InjOn (fun n => m - r * n) (F : Set ℕ) := by
    intro n₁ h₁ n₂ h₂ h
    have a1 := hlt n₁ h₁
    have a2 := hlt n₂ h₂
    have : r * n₁ = r * n₂ := by simp only at h; omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have himg := sum_image (f := g) hinj
  rw [← himg]
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    have hl := hlt n hn
    have hc := (mem_filter.mp hn).2.1
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · apply Nat.le_floor
      rw [Nat.cast_sub hl.le]
      linarith
    · have e : m = (m - r * n) + r * n := by omega
      conv_rhs => rw [e]
      rw [Nat.add_mul_mod_self_left]
  · intro k _ _; exact hg k
theorem diag_sum_le (x : ℝ) (hx : 1 ≤ x) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (r N : ℕ)
    (hr : 1 ≤ r) (hrx : (r : ℝ) ≤ x) :
    ∑ m ∈ mRange x, ∑ n ∈ Icc 1 N,
        (if (m : ℝ) - x ≤ ((r * n : ℕ) : ℝ) ∧ r * n < m then g (m - r * n) else 0) ≤
      2 * x / r * ∑ k ∈ Icc 1 ⌊x⌋₊, g k := by
  refine (sum_le_sum (fun m _ => diag_inner_le x g hg r N m hr)).trans ?_
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro k _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, mul_comm (2 * x / (r : ℝ)) (g k)]
  apply mul_le_mul_of_nonneg_left _ (hg k)
  have := card_mRange_mod_le x hx r (k % r) hr hrx
  have e : (mRange x).filter (fun m => k % r = m % r) = (mRange x).filter (fun m => m % r = k % r) := by
    ext m; simp only [mem_filter]; constructor <;> (rintro ⟨a, b⟩; exact ⟨a, b.symm⟩)
  rw [e]; exact this
theorem diag_fm_sq_le (x Q : ℝ) (hx : 1 ≤ x) (r N : ℕ) (hr : 1 ≤ r) (hrx : (r : ℝ) ≤ x) :
    ∑ m ∈ mRange x, ∑ n ∈ Icc 1 N, fm x Q m (r * n) ^ 2 ≤
      2 * x / r * ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2 := by
  have e : ∀ m n, fm x Q m (r * n) ^ 2 =
      (if (m : ℝ) - x ≤ ((r * n : ℕ) : ℝ) ∧ r * n < m then
        DeltaQ Q (m - r * n) ^ 2 else 0) := by
    intro m n; unfold fm
    by_cases h : (m : ℝ) - x ≤ ((r * n : ℕ) : ℝ) ∧ r * n < m
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; ring
  simp_rw [e]
  exact diag_sum_le x hx (fun k => DeltaQ Q k ^ 2) (fun k => sq_nonneg _) r N hr hrx
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma3Off
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped Classical
theorem sum_Ioc_class_eq (f : ℕ → ℝ) (j r a b : ℕ) (hr : 1 ≤ r) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, f (j + r * n) =
      apSum f ((j + r * b : ℕ) : ℝ) r j - apSum f ((j + r * a : ℕ) : ℝ) r j := by
  simp only [apSum, Nat.floor_natCast]
  have e : ∀ N : ℕ, Icc 1 N = Ioc 0 N := fun N => by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [e, e, sum_filter, sum_filter]
  have hle : j + r * a ≤ j + r * b := by have := Nat.mul_le_mul_left r hab; omega
  rw [← sum_Ioc_consecutive _ (Nat.zero_le (j + r * a)) hle, add_sub_cancel_left,
    ← sum_filter]
  have himg : (Ioc (j + r * a) (j + r * b)).filter (fun k => k % r = j % r) =
      (Ioc a b).image (fun n => j + r * n) := by
    ext k
    simp only [mem_filter, mem_Ioc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hjk : j ≤ k := by omega
      have hd : r ∣ k - j := (Nat.modEq_iff_dvd' hjk).mp h3.symm
      obtain ⟨n, hn⟩ := hd
      refine ⟨n, ⟨?_, ?_⟩, by omega⟩
      · by_contra hc
        push Not at hc
        have := Nat.mul_le_mul_left r hc
        omega
      · by_contra hc
        push Not at hc
        have := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hc)
        rw [Nat.mul_succ] at this
        omega
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have := Nat.mul_le_mul_left r (Nat.succ_le_of_lt h1); rw [Nat.mul_succ] at this; omega
      · have := Nat.mul_le_mul_left r h2; omega
      · simp [Nat.add_mul_mod_self_left]
  rw [himg, sum_image]
  intro n₁ _ n₂ _ h
  have : r * n₁ = r * n₂ := by simpa using h
  exact Nat.eq_of_mul_eq_mul_left (by omega) this
def lemma17Err (K A Q : ℝ) (y : ℝ) (k l : ℕ) : ℝ :=
  K * (Q * Real.log y ^ 2 + y * Real.log y / (k * Q) * (Nat.gcd k l : ℝ) *
    (k.divisors.card : ℝ) + y * Real.log y ^ (-A))
theorem abs_sum_Ioc_DeltaQ_le (h7 : Lemma1_7) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, ∀ Q : ℝ, 1 ≤ Q → ∀ j r a b : ℕ, 1 ≤ r → a ≤ b →
      (2 : ℝ) ≤ (j + r * a : ℕ) → Q ≤ (j + r * a : ℕ) → (r : ℝ) ≤ (j + r * a : ℕ) →
      |∑ n ∈ Ioc a b, DeltaQ Q (j + r * n)| ≤
        lemma17Err K A Q ((j + r * b : ℕ) : ℝ) r j + lemma17Err K A Q ((j + r * a : ℕ) : ℝ) r j := by
  obtain ⟨K, hK⟩ := h7 A hA
  refine ⟨K, fun Q hQ j r a b hr hab h2 hQy hry => ?_⟩
  have hle : ((j + r * a : ℕ) : ℝ) ≤ ((j + r * b : ℕ) : ℝ) := by
    have := Nat.mul_le_mul_left r hab; exact_mod_cast (by omega : j + r * a ≤ j + r * b)
  rw [sum_Ioc_class_eq _ j r a b hr hab]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact hK _ (h2.trans hle) Q hQ (hQy.trans hle) r j hr (hry.trans hle)
  · exact hK _ h2 Q hQ hQy r j hr hry
end LeanLab.HeathBrown1985
end

-- module LeanLab.ChenExplicit.Reductions
open Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega
noncomputable section
namespace LeanLab.ChenExplicit
lemma summable_inv_sub_one_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) := by
  rw [← summable_nat_add_iff 2]
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine this.congr fun n => ?_
  push_cast; ring_nf
theorem twinC_pos : 0 < twinC := by
  set f : {p : ℕ // p.Prime ∧ 2 < p} → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2 with hf
  have hge : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, (2 : ℝ) ≤ (p : ℝ) - 1 := by
    intro p
    have : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.2
    linarith
  have hpos : ∀ p, 0 < f p := by
    intro p
    have h2 := hge p
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    simp only [hf]; linarith
  have hs : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => -(1 / ((p : ℝ) - 1) ^ 2)) :=
    (summable_inv_sub_one_sq.subtype _).neg
  have hlog : Summable (fun p => Real.log (f p)) := by
    have := Real.summable_log_one_add_of_summable hs
    refine this.congr fun p => ?_
    simp only [hf]; ring_nf
  have := Real.rexp_tsum_eq_tprod hpos hlog
  unfold twinC
  rw [← this]
  exact Real.exp_pos _
theorem twinC_multipliable :
    Multipliable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have hs : Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => -(1 / ((p : ℝ) - 1) ^ 2)) :=
    (summable_inv_sub_one_sq.subtype _).neg
  exact (Real.multipliable_one_add_of_summable hs).congr fun p => by ring
lemma one_le_oddFactor (N : ℕ) :
    1 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  apply Finset.one_le_prod
  intro p hp
  simp only [mem_filter] at hp
  have : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
  rw [le_div_iff₀ (by linarith)]; linarith
theorem U_pos (N : ℕ) : 0 < U N := by
  unfold U
  have := twinC_pos
  have := one_le_oddFactor N
  positivity
lemma chenAbove_of_count {T : ℝ} (c : ℝ) (hc : 0 < c)
    (h : ∀ N : ℕ, Even N → T < N → c * U N * N / Real.log N ^ 2 < chenCount N) :
    ChenAbove T := by
  intro N hN hT
  have h1 := h N hN hT
  have h0 : 0 ≤ c * U N * N / Real.log N ^ 2 := by have := U_pos N; positivity
  have hpos : 0 < chenCount N := by exact_mod_cast h0.trans_lt h1
  unfold chenCount at hpos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  simp only [mem_filter, mem_range] at hp
  exact ⟨p, N - p, hp.2.1, by omega, hp.2.2⟩
theorem chenAbove_of_yamada (h : Yamada) : ChenAbove (Real.exp (Real.exp 36)) :=
  chenAbove_of_count _ (by norm_num) h
theorem chenAbove_of_BJS3 (h : BJS3) : ChenAbove (Real.exp (Real.exp (327 / 10))) :=
  chenAbove_of_count _ (by norm_num) h
lemma isAtMostAlmostPrime_two_of_squarefree {m : ℕ} (hm : Squarefree m) (h : ω m ≤ 2) :
    Nat.IsAtMostAlmostPrime 2 m := by
  have hm0 : m ≠ 0 := hm.ne_zero
  refine ⟨hm0, ?_⟩
  rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree hm0).mpr hm]
  exact h
theorem chenAbove_of_BJS4 (h : BJS4) : ChenAbove (Real.exp (Real.exp (327 / 10))) := by
  intro N hN hT
  obtain ⟨p, m, hp, hNm, hsq, hω⟩ := h N hN hT
  exact ⟨p, m, hp, hNm, isAtMostAlmostPrime_two_of_squarefree hsq hω⟩
theorem BJS4_of_strong (h : BJS4strong) : BJS4 := by
  intro N hN hT
  obtain ⟨p, m, hp, hNm, _, hsq, hω⟩ := h N hN hT
  exact ⟨p, m, hp, hNm, hsq, hω⟩
theorem BJS5_large_of_BJS4 (h : BJS4) :
    ∀ N : ℕ, Even N → Real.exp (Real.exp (327 / 10)) < N →
      ∃ p m : ℕ, p.Prime ∧ N = p + m ∧ m ≠ 0 ∧ (Ω m : ℝ) ≤ Real.exp (293 / 10) := by
  intro N hN hT
  obtain ⟨p, m, hp, hNm, hsq, hω⟩ := h N hN hT
  obtain ⟨hm0, hΩ⟩ := isAtMostAlmostPrime_two_of_squarefree hsq hω
  refine ⟨p, m, hp, hNm, hm0, ?_⟩
  have h2 : (Ω m : ℝ) ≤ 2 := by exact_mod_cast hΩ
  have : (2 : ℝ) ≤ Real.exp (293 / 10) := by
    have := Real.add_one_le_exp (293 / 10 : ℝ); linarith
  linarith
lemma yamada_const_gt_BJS3_const : (2 / 10000 : ℝ) < 7 / 1000 := by norm_num
end LeanLab.ChenExplicit
end

-- module LeanLab.HeathBrown1985.SingularSeries
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def Ecop (d m : ℕ) : ℝ := if Nat.Coprime m d then 1 else 0
def vloc (m p : ℕ) : ℝ := (1 - (p : ℝ) * Ecop p m / ((p : ℝ) - 1)) / ((p : ℝ) - 1)
def gm (m q : ℕ) : ℝ :=
  (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) *
    ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Ecop d m / (Nat.totient d : ℝ)
def fE (m : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (d : ℝ) * Ecop d m / (Nat.totient d : ℝ), by simp⟩
theorem fE_apply (m d : ℕ) : fE m d = (d : ℝ) * Ecop d m / (Nat.totient d : ℝ) := rfl
theorem fE_mult (m : ℕ) : (fE m).IsMultiplicative := by
  refine ⟨by simp [fE_apply, Ecop], fun {a b} hab => ?_⟩
  simp only [fE_apply, Ecop]
  rw [Nat.totient_mul hab]
  push_cast
  by_cases ha : Nat.Coprime m a <;> by_cases hb : Nat.Coprime m b
  · rw [if_pos (Nat.coprime_mul_iff_right.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb]; ring
  · rw [if_neg (fun h => hb (Nat.coprime_mul_iff_right.mp h).2), if_neg hb]; ring
  · rw [if_neg (fun h => ha (Nat.coprime_mul_iff_right.mp h).1), if_neg ha]; ring
  · rw [if_neg (fun h => ha (Nat.coprime_mul_iff_right.mp h).1), if_neg ha]; ring
theorem totient_prime_real {p : ℕ} (hp : p.Prime) : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
theorem gm_eq (m q : ℕ) :
    gm m q = if Squarefree q then ∏ p ∈ q.primeFactors, vloc m p else 0 := by
  split_ifs with hsq
  · unfold gm
    have hin : ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Ecop d m / (Nat.totient d : ℝ) =
        ∑ d ∈ q.divisors, (μ d : ℝ) * fE m d := by
      apply sum_congr rfl; intro d _; rw [fE_apply]; ring
    rw [hin, ← (fE_mult m).prodPrimeFactors_one_sub_of_squarefree _ hsq,
      totient_eq_prod_of_squarefree q hsq, ArithmeticFunction.moebius_apply_of_squarefree hsq]
    unfold vloc
    rw [prod_div_distrib]
    push_cast
    rw [← pow_mul, show (ArithmeticFunction.cardFactors q * 2) =
      2 * ArithmeticFunction.cardFactors q by ring, pow_mul]
    simp only [neg_one_sq, one_pow]
    rw [div_mul_eq_mul_div, one_mul]
    congr 1
    apply prod_congr rfl; intro p hp
    rw [fE_apply, totient_prime_real (Nat.prime_of_mem_primeFactors hp)]
  · unfold gm
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
theorem gm_zero (m : ℕ) : gm m 0 = 0 := by
  rw [gm_eq, if_neg (by simp)]
theorem gm_one (m : ℕ) : gm m 1 = 1 := by
  rw [gm_eq, if_pos squarefree_one]; simp
theorem gm_mul (m : ℕ) {a b : ℕ} (hab : Nat.Coprime a b) : gm m (a * b) = gm m a * gm m b := by
  rw [gm_eq, gm_eq, gm_eq]
  by_cases ha : Squarefree a <;> by_cases hb : Squarefree b
  · rw [if_pos (Nat.squarefree_mul_iff.mpr ⟨hab, ha, hb⟩), if_pos ha, if_pos hb,
      Nat.Coprime.primeFactors_mul hab, prod_union hab.disjoint_primeFactors]
  · rw [if_neg (fun h => hb (Nat.squarefree_mul_iff.mp h).2.2), if_neg hb]; ring
  · rw [if_neg (fun h => ha (Nat.squarefree_mul_iff.mp h).2.1), if_neg ha]; ring
  · rw [if_neg (fun h => ha (Nat.squarefree_mul_iff.mp h).2.1), if_neg ha]; ring
theorem vloc_dvd {m p : ℕ} (hp : p.Prime) (h : p ∣ m) : vloc m p = 1 / ((p : ℝ) - 1) := by
  unfold vloc Ecop
  have : ¬ Nat.Coprime m p := fun hc =>
    hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc.symm h)
  rw [if_neg this]; simp
theorem vloc_not_dvd {m p : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) :
    vloc m p = -1 / ((p : ℝ) - 1) ^ 2 := by
  unfold vloc Ecop
  have : Nat.Coprime m p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
  rw [if_pos this]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp; ring
theorem abs_vloc_le_one {m p : ℕ} (hp : p.Prime) : |vloc m p| ≤ 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  by_cases h : p ∣ m
  · rw [vloc_dvd hp h, abs_of_pos (by apply div_pos one_pos; linarith), div_le_one (by linarith)]
    linarith
  · have hp1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    rw [vloc_not_dvd hp h, abs_div, abs_neg, abs_one, abs_of_pos hp1, div_le_one hp1]
    nlinarith
theorem abs_gm_le_one (m q : ℕ) : |gm m q| ≤ 1 := by
  rw [gm_eq]
  split_ifs
  · rw [abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _)
      (fun p hp => abs_vloc_le_one (Nat.prime_of_mem_primeFactors hp))
  · simp
theorem two_pow_le_card_divisors (q : ℕ) (hq : 1 ≤ q) :
    (2 : ℝ) ^ q.primeFactors.card ≤ (q.divisors.card : ℝ) := by
  have h := sum_sqfree_divisors_prod q (by omega) (fun _ => 1)
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at h
  have e : ∏ p ∈ q.primeFactors, (1 + (1 : ℝ)) = 2 ^ q.primeFactors.card := by
    rw [prod_const]; norm_num
  rw [← e, ← h]
  exact_mod_cast card_le_card (filter_subset _ _)
theorem prod_filter_dvd_le_gcd (q m : ℕ) (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors.filter (· ∣ m), (p : ℝ)) ≤ (Nat.gcd q m : ℝ) := by
  have hd : ∏ p ∈ q.primeFactors.filter (· ∣ m), p ∣ Nat.gcd q m := by
    apply Finset.prod_primes_dvd
    · intro p hp; exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).prime
    · intro p hp
      exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have hg : 0 < Nat.gcd q m := Nat.gcd_pos_of_pos_left m (by omega)
  have := Nat.le_of_dvd hg hd
  have h' : ((∏ p ∈ q.primeFactors.filter (· ∣ m), p : ℕ) : ℝ) ≤ Nat.gcd q m := by
    exact_mod_cast this
  push_cast at h'; exact h'
def bp (p : ℕ) : ℝ := if p ≤ 3 then 2 else 1
theorem prod_bp_le (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) : ∏ p ∈ s, bp p ≤ 4 := by
  unfold bp
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  have hc : (s.filter (· ≤ 3)).card ≤ 2 := by
    have : s.filter (· ≤ 3) ⊆ Icc 2 3 := by
      intro p hp
      simp only [mem_filter] at hp
      simp only [mem_Icc]; exact ⟨hs p hp.1, hp.2⟩
    have := card_le_card this
    simpa using this
  calc (2 : ℝ) ^ (s.filter (· ≤ 3)).card ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hc
    _ = 4 := by norm_num
theorem abs_vloc_le' {m p : ℕ} (hp : p.Prime) :
    |vloc m p| ≤ (if p ∣ m then (p : ℝ) else 1) * (2 * bp p) / (p : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hb1 : 1 ≤ bp p := by unfold bp; split_ifs <;> norm_num
  have hp0 : (0 : ℝ) < p := by linarith
  by_cases h : p ∣ m
  · rw [vloc_dvd hp h, abs_of_pos (by apply div_pos one_pos; linarith), if_pos h,
      div_le_div_iff₀ (by linarith) (by positivity)]
    have h1 : (p : ℝ) ≤ 2 * bp p * ((p : ℝ) - 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le]
  · have hp1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    rw [vloc_not_dvd hp h, abs_div, abs_neg, abs_one, abs_of_pos hp1, if_neg h,
      div_le_div_iff₀ hp1 (by positivity)]
    unfold bp
    split_ifs with h3
    · nlinarith
    · have h4 : (4 : ℝ) ≤ p := by
        have : 4 ≤ p := by omega
        exact_mod_cast this
      nlinarith
theorem abs_gm_le (m q : ℕ) (hq : 1 ≤ q) :
    |gm m q| ≤ 4 * (Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2 := by
  rw [gm_eq]
  split_ifs with hsq
  · have hP : ∀ p ∈ q.primeFactors, (2 : ℝ) ≤ p := fun p hp => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    rw [abs_prod]
    refine (Finset.prod_le_prod (fun _ _ => abs_nonneg _)
      (fun p hp => abs_vloc_le' (m := m) (Nat.prime_of_mem_primeFactors hp))).trans ?_
    rw [prod_div_distrib, prod_mul_distrib, prod_mul_distrib, prod_pow]
    have hqP : (∏ p ∈ q.primeFactors, (p : ℝ)) = q := by
      have := congrArg (fun n : ℕ => (n : ℝ)) (Nat.prod_primeFactors_of_squarefree hsq)
      push_cast at this; exact this
    rw [hqP]
    have hA : ∏ p ∈ q.primeFactors, (if p ∣ m then (p : ℝ) else 1) ≤ Nat.gcd q m := by
      rw [prod_ite, prod_const_one, mul_one]; exact prod_filter_dvd_le_gcd q m hq
    have hA0 : 0 ≤ ∏ p ∈ q.primeFactors, (if p ∣ m then (p : ℝ) else 1) :=
      prod_nonneg (fun p hp => by have := hP p hp; split_ifs <;> linarith)
    have h2 : ∏ p ∈ q.primeFactors, (2 : ℝ) ≤ q.divisors.card := by
      rw [prod_const]; exact two_pow_le_card_divisors q hq
    have hb := prod_bp_le q.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have hb0 : 0 ≤ ∏ p ∈ q.primeFactors, bp p :=
      prod_nonneg (fun p _ => by unfold bp; split_ifs <;> norm_num)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff_of_pos_right hq0]
    have h20 : 0 ≤ ∏ p ∈ q.primeFactors, (2 : ℝ) := prod_nonneg (fun _ _ => by norm_num)
    have := mul_le_mul hA (mul_le_mul h2 hb hb0 (by positivity)) (by positivity)
      (by positivity : (0 : ℝ) ≤ Nat.gcd q m)
    nlinarith
  · simp only [abs_zero]
    positivity
theorem sum_Ico_inv_sq_le (V : ℕ) (hV : 1 ≤ V) (k : ℕ) :
    ∑ w ∈ Ico V (V + k), ((w : ℝ) ^ 2)⁻¹ ≤ 2 / (V : ℝ) - 2 / ((V + k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, sum_Ico_succ_top (by omega)]
    have hw : (1 : ℝ) ≤ ((V + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ V + k)
    have e : ((V + k + 1 : ℕ) : ℝ) = ((V + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e]
    set w : ℝ := ((V + k : ℕ) : ℝ)
    have : (w ^ 2)⁻¹ ≤ 2 / w - 2 / (w + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
theorem sum_Icc_inv_sq_le (V M : ℕ) (hV : 1 ≤ V) :
    ∑ w ∈ Icc V M, ((w : ℝ) ^ 2)⁻¹ ≤ 2 / (V : ℝ) := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  rcases lt_or_ge M V with h | h
  · rw [Icc_eq_empty (by omega)]; simp; positivity
  · have e : Icc V M = Ico V (V + (M + 1 - V)) := by
      ext w; simp only [mem_Icc, mem_Ico]; omega
    rw [e]
    refine (sum_Ico_inv_sq_le V hV _).trans ?_
    have : (0 : ℝ) ≤ 2 / ((V + (M + 1 - V) : ℕ) : ℝ) := by positivity
    linarith
theorem sum_multiples_inv_sq_le (R M ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ q ∈ (Ioc R M).filter (ℓ ∣ ·), ((q : ℝ) ^ 2)⁻¹ ≤
      2 / ((ℓ : ℝ) ^ 2 * ((R / ℓ + 1 : ℕ) : ℝ)) := by
  set V := R / ℓ + 1
  have hsub : (Ioc R M).filter (ℓ ∣ ·) ⊆ (Icc V M).image (ℓ * ·) := by
    intro q hq
    simp only [mem_filter, mem_Ioc] at hq
    obtain ⟨⟨h1, h2⟩, ⟨w, rfl⟩⟩ := hq
    simp only [mem_image, mem_Icc]
    refine ⟨w, ⟨?_, ?_⟩, rfl⟩
    · have : R / ℓ < w := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact h1)
      omega
    · exact le_trans (Nat.le_mul_of_pos_left w (by omega)) h2
  have hinj : Set.InjOn (ℓ * ·) (Icc V M : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left (by omega) hab
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  calc _ ≤ ∑ q ∈ (Icc V M).image (ℓ * ·), ((q : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ w ∈ Icc V M, (((ℓ * w : ℕ) : ℝ) ^ 2)⁻¹ := sum_image hinj
    _ = ((ℓ : ℝ) ^ 2)⁻¹ * ∑ w ∈ Icc V M, ((w : ℝ) ^ 2)⁻¹ := by
        rw [mul_sum]; apply sum_congr rfl; intro w _; push_cast; rw [mul_pow, mul_inv]
    _ ≤ ((ℓ : ℝ) ^ 2)⁻¹ * (2 / (V : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le V M (Nat.le_add_left 1 _)) (by positivity)
    _ = _ := by field_simp
theorem sum_multiples_inv_sq_le_sq (R M ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∑ q ∈ (Ioc R M).filter (ℓ ∣ ·), ((q : ℝ) ^ 2)⁻¹ ≤ 2 / (ℓ : ℝ) ^ 2 := by
  refine (sum_multiples_inv_sq_le R M ℓ hℓ).trans ?_
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hV : (1 : ℝ) ≤ ((R / ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (R / ℓ)
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  nlinarith [sq_nonneg (ℓ : ℝ)]
theorem sum_multiples_inv_sq_le_mul (R M ℓ : ℕ) (hℓ : 1 ≤ ℓ) (hR : 1 ≤ R) :
    ∑ q ∈ (Ioc R M).filter (ℓ ∣ ·), ((q : ℝ) ^ 2)⁻¹ ≤ 2 / ((ℓ : ℝ) * R) := by
  refine (sum_multiples_inv_sq_le R M ℓ hℓ).trans ?_
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR
  have hn : R ≤ ℓ * (R / ℓ + 1) := by
    have h1 := Nat.div_add_mod R ℓ
    have h2 := Nat.mod_lt R (show ℓ > 0 by omega)
    rw [Nat.mul_succ]; omega
  have hV : (R : ℝ) ≤ ℓ * ((R / ℓ + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  calc (ℓ : ℝ) * R ≤ ℓ * (ℓ * ((R / ℓ + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hV hℓR.le
    _ = _ := by ring
theorem sum_gcd_mul_le (a : ℕ) (ha : 1 ≤ a) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ u ∈ S, 0 ≤ w u) :
    ∑ u ∈ S, (Nat.gcd a u : ℝ) * w u ≤
      ∑ e ∈ a.divisors, (e : ℝ) * ∑ u ∈ S.filter (e ∣ ·), w u := by
  have hg : ∀ u, (Nat.gcd a u : ℝ) ≤ ∑ e ∈ a.divisors.filter (· ∣ u), (e : ℝ) := by
    intro u
    have hmem : Nat.gcd a u ∈ a.divisors.filter (· ∣ u) := by
      simp only [mem_filter, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_left a u, by omega⟩, Nat.gcd_dvd_right a u⟩
    exact single_le_sum (f := fun e : ℕ => (e : ℝ)) (fun _ _ => by positivity) hmem
  calc ∑ u ∈ S, (Nat.gcd a u : ℝ) * w u
      ≤ ∑ u ∈ S, (∑ e ∈ a.divisors.filter (· ∣ u), (e : ℝ)) * w u :=
        sum_le_sum (fun u hu => mul_le_mul_of_nonneg_right (hg u) (hw u hu))
    _ = ∑ u ∈ S, ∑ e ∈ a.divisors.filter (· ∣ u), (e : ℝ) * w u := by
        apply sum_congr rfl; intro u _; rw [sum_mul]
    _ = ∑ e ∈ a.divisors, ∑ u ∈ S.filter (e ∣ ·), (e : ℝ) * w u := by
        rw [Finset.sum_comm' (t' := a.divisors) (s' := fun e => S.filter (e ∣ ·))]
        intro u e; simp only [mem_filter]; tauto
    _ = _ := by apply sum_congr rfl; intro e _; rw [mul_sum]
def wF (F u : ℕ) : ℝ := if u ≤ F then ((u : ℝ) * F)⁻¹ else ((u : ℝ) ^ 2)⁻¹
theorem wF_nonneg (F u : ℕ) : 0 ≤ wF F u := by unfold wF; split_ifs <;> positivity
theorem pair_le (F M a u : ℕ) (hF : 1 ≤ F) (ha : 1 ≤ a) (hu : 1 ≤ u) :
    (a : ℝ) * ∑ q ∈ (Ioc F M).filter (Nat.lcm a u ∣ ·), ((q : ℝ) ^ 2)⁻¹ ≤
      2 * (Nat.gcd a u : ℝ) * wF F u := by
  set ℓ := Nat.lcm a u
  have hℓ : 1 ≤ ℓ := Nat.lcm_pos ha hu
  have hgl : (Nat.gcd a u : ℝ) * ℓ = a * u := by exact_mod_cast Nat.gcd_mul_lcm a u
  have huℓ : (u : ℝ) ≤ ℓ := by exact_mod_cast Nat.le_of_dvd (by omega) (Nat.dvd_lcm_right a u)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF
  have hg0 : (0 : ℝ) ≤ Nat.gcd a u := by positivity
  unfold wF
  split_ifs with h
  · have hs := sum_multiples_inv_sq_le_mul F M ℓ hℓ hF
    calc (a : ℝ) * _ ≤ a * (2 / ((ℓ : ℝ) * F)) := mul_le_mul_of_nonneg_left hs haR.le
      _ = 2 * (Nat.gcd a u : ℝ) * ((u : ℝ) * F)⁻¹ := by
          field_simp
          linear_combination (-1 : ℝ) * hgl
  · have hs := sum_multiples_inv_sq_le_sq F M ℓ hℓ
    calc (a : ℝ) * _ ≤ a * (2 / (ℓ : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hs haR.le
      _ ≤ 2 * (Nat.gcd a u : ℝ) * ((u : ℝ) ^ 2)⁻¹ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity), inv_eq_one_div, mul_one_div,
            div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have : (a : ℝ) * u * u ≤ Nat.gcd a u * ℓ * ℓ := by
            rw [hgl]; exact mul_le_mul_of_nonneg_left huℓ (by positivity)
          nlinarith
theorem sum_wF_le (F M e : ℕ) (hF : 1 ≤ F) (he : 1 ≤ e) :
    (e : ℝ) * ∑ u ∈ (Icc 1 M).filter (e ∣ ·), wF F u ≤ (Hn F + 2) / F := by
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF
  have heR : (0 : ℝ) < e := by exact_mod_cast he
  rw [← sum_filter_add_sum_filter_not _ (fun u => u ≤ F)]
  have h1 : ∑ u ∈ ((Icc 1 M).filter (e ∣ ·)).filter (fun u => u ≤ F), wF F u ≤ Hn F / e / F := by
    calc _ = ∑ u ∈ ((Icc 1 M).filter (e ∣ ·)).filter (fun u => u ≤ F), (u : ℝ)⁻¹ * (F : ℝ)⁻¹ := by
          apply sum_congr rfl; intro u hu
          unfold wF; rw [if_pos (mem_filter.mp hu).2, mul_inv]
      _ ≤ ∑ u ∈ (Icc 1 F).filter (e ∣ ·), (u : ℝ)⁻¹ * (F : ℝ)⁻¹ := by
          apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
          intro u hu
          simp only [mem_filter, mem_Icc] at hu ⊢
          exact ⟨⟨hu.1.1.1, hu.2⟩, hu.1.2⟩
      _ = (∑ u ∈ (Icc 1 F).filter (e ∣ ·), (u : ℝ)⁻¹) * (F : ℝ)⁻¹ := by rw [sum_mul]
      _ ≤ Hn F / e * (F : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (sum_inv_multiples_le F e he) (by positivity)
      _ = Hn F / e / F := by rw [div_eq_mul_inv _ (F : ℝ)]
  have h2 : ∑ u ∈ ((Icc 1 M).filter (e ∣ ·)).filter (fun u => ¬ u ≤ F), wF F u ≤ 2 / (e * F) := by
    calc _ = ∑ u ∈ (Ioc F M).filter (e ∣ ·), ((u : ℝ) ^ 2)⁻¹ := by
          apply sum_congr
          · ext u; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
          · intro u hu
            unfold wF; rw [if_neg]
            simp only [mem_filter, mem_Ioc] at hu; omega
      _ ≤ _ := sum_multiples_inv_sq_le_mul F M e he hF
  calc (e : ℝ) * (_ + _) ≤ e * (Hn F / e / F + 2 / (e * F)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) heR.le
    _ = (Hn F + 2) / F := by field_simp
theorem tail_gcd_le (m F M : ℕ) (hm : 1 ≤ m) (hF : 1 ≤ F) :
    ∑ q ∈ Ioc F M, (Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2 ≤
      (6 + 2 * Real.log F) * (m.divisors.card : ℝ) ^ 2 / F := by
  have hFR : (0 : ℝ) < F := by exact_mod_cast hF
  set W : ℕ → ℝ := fun q => (q.divisors.card : ℝ) / (q : ℝ) ^ 2
  have hA : ∑ q ∈ Ioc F M, (Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2 ≤
      ∑ a ∈ m.divisors, (a : ℝ) * ∑ q ∈ (Ioc F M).filter (a ∣ ·), W q := by
    have := sum_gcd_mul_le m hm (Ioc F M) W (fun _ _ => by simp only [W]; positivity)
    refine le_trans (le_of_eq ?_) this
    apply sum_congr rfl; intro q _; simp only [W]; rw [Nat.gcd_comm]; ring
  have hB : ∀ a ∈ m.divisors, (a : ℝ) * ∑ q ∈ (Ioc F M).filter (a ∣ ·), W q ≤
      2 * (Hn F + 2) / F * (a.divisors.card : ℝ) := by
    intro a ha
    have ha1 : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have hd : ∀ q ∈ (Ioc F M).filter (a ∣ ·), W q =
        ∑ u ∈ Icc 1 M, if u ∣ q then ((q : ℝ) ^ 2)⁻¹ else 0 := by
      intro q hq
      simp only [mem_filter, mem_Ioc] at hq
      simp only [W]
      rw [divisors_eq_filter M q (mem_Icc.mpr ⟨by omega, hq.1.2⟩), card_filter]
      push_cast
      rw [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl; intro u _; split_ifs <;> simp
    rw [sum_congr rfl hd, sum_comm]
    have he : ∀ u ∈ Icc 1 M, ∑ q ∈ (Ioc F M).filter (a ∣ ·),
        (if u ∣ q then ((q : ℝ) ^ 2)⁻¹ else 0) =
        ∑ q ∈ (Ioc F M).filter (Nat.lcm a u ∣ ·), ((q : ℝ) ^ 2)⁻¹ := by
      intro u _
      rw [← sum_filter, filter_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext q; simp only [mem_filter, Nat.lcm_dvd_iff]
    rw [sum_congr rfl he, mul_sum]
    calc ∑ u ∈ Icc 1 M, (a : ℝ) * ∑ q ∈ (Ioc F M).filter (Nat.lcm a u ∣ ·), ((q : ℝ) ^ 2)⁻¹
        ≤ ∑ u ∈ Icc 1 M, 2 * ((Nat.gcd a u : ℝ) * wF F u) := by
          apply sum_le_sum; intro u hu
          rw [← mul_assoc]; exact pair_le F M a u hF ha1 (mem_Icc.mp hu).1
      _ = 2 * ∑ u ∈ Icc 1 M, (Nat.gcd a u : ℝ) * wF F u := by rw [mul_sum]
      _ ≤ 2 * ∑ e ∈ a.divisors, (e : ℝ) * ∑ u ∈ (Icc 1 M).filter (e ∣ ·), wF F u :=
          mul_le_mul_of_nonneg_left
            (sum_gcd_mul_le a ha1 (Icc 1 M) (wF F) (fun u _ => wF_nonneg F u)) (by norm_num)
      _ ≤ 2 * ∑ e ∈ a.divisors, (Hn F + 2) / F := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum; intro e he
          exact sum_wF_le F M e hF (Nat.pos_of_mem_divisors he)
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  have hH := Hn_le F
  have hH0 := Hn_nonneg F
  calc _ ≤ _ := hA
    _ ≤ ∑ a ∈ m.divisors, 2 * (Hn F + 2) / F * (a.divisors.card : ℝ) := sum_le_sum hB
    _ = 2 * (Hn F + 2) / F * ∑ a ∈ m.divisors, (a.divisors.card : ℝ) := by rw [mul_sum]
    _ ≤ 2 * (Hn F + 2) / F * (m.divisors.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_card_divisors_divisors_le m hm) (by positivity)
    _ ≤ (6 + 2 * Real.log F) / F * (m.divisors.card : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ hFR.le
        linarith
    _ = _ := by ring
theorem sum_abs_gm_Ioc_le (m F M : ℕ) (hm : 1 ≤ m) (hF : 1 ≤ F) :
    ∑ q ∈ Ioc F M, |gm m q| ≤ 4 * ((6 + 2 * Real.log F) * (m.divisors.card : ℝ) ^ 2 / F) := by
  calc ∑ q ∈ Ioc F M, |gm m q|
      ≤ ∑ q ∈ Ioc F M, 4 * ((Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2) := by
        apply sum_le_sum; intro q hq
        have := abs_gm_le m q (by have := (mem_Ioc.mp hq).1; omega)
        linarith [show 4 * (Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2 =
          4 * ((Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2) by ring]
    _ = 4 * ∑ q ∈ Ioc F M, (Nat.gcd q m : ℝ) * (q.divisors.card : ℝ) / (q : ℝ) ^ 2 := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (tail_gcd_le m F M hm hF) (by norm_num)
theorem summable_abs_gm (m : ℕ) (hm : 1 ≤ m) : Summable (fun q => ‖gm m q‖) := by
  apply summable_of_sum_range_le (c := 2 + 4 * ((6 + 2 * Real.log 1) *
    (m.divisors.card : ℝ) ^ 2 / 1)) (fun _ => norm_nonneg _)
  intro n
  have hsub : range n ⊆ range 2 ∪ Ioc 1 n := by
    intro q hq; simp only [mem_range, mem_union, mem_Ioc] at hq ⊢; omega
  calc ∑ i ∈ range n, ‖gm m i‖ ≤ ∑ i ∈ range 2 ∪ Ioc 1 n, ‖gm m i‖ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = ∑ i ∈ range 2, ‖gm m i‖ + ∑ i ∈ Ioc 1 n, ‖gm m i‖ := by
        apply sum_union
        rw [disjoint_left]; intro a ha hb; simp only [mem_range, mem_Ioc] at ha hb; omega
    _ ≤ 2 + 4 * ((6 + 2 * Real.log 1) * (m.divisors.card : ℝ) ^ 2 / 1) := by
        apply add_le_add
        · simp only [Real.norm_eq_abs]
          rw [sum_range_succ, sum_range_succ, sum_range_zero]
          have h0 := abs_gm_le_one m 0
          have h1 := abs_gm_le_one m 1
          linarith
        · simp only [Real.norm_eq_abs]
          have := sum_abs_gm_Ioc_le m 1 n hm le_rfl
          simpa using this
theorem gm_prime_pow_tsum (m p : ℕ) (hp : p.Prime) :
    ∑' e, gm m (p ^ e) = 1 + vloc m p := by
  rw [tsum_eq_sum (s := range 2)]
  · rw [sum_range_succ, sum_range_succ, sum_range_zero, pow_zero, pow_one, gm_one, zero_add,
      gm_eq, if_pos hp.prime.squarefree, Nat.Prime.primeFactors hp, prod_singleton]
  · intro e he
    simp only [mem_range, not_lt] at he
    rw [gm_eq, if_neg]
    intro hsq
    have hd : p * p ∣ p ^ e := by
      rw [← pow_two]; exact pow_dvd_pow p he
    exact hp.not_isUnit (hsq p hd)
def Cf (n : ℕ) : ℝ := if n.Prime ∧ 2 < n then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1
def Df (m n : ℕ) : ℝ := if n = 2 then (if Even m then 2 else 0) else 1
def Wf (m n : ℕ) : ℝ :=
  if n ∈ m.primeFactors.filter (2 < ·) then ((n : ℝ) - 1) / ((n : ℝ) - 2) else 1
theorem euler_factor_eq (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    Set.mulIndicator {p | Nat.Prime p} (fun p => ∑' e, gm m (p ^ e)) n =
      Cf n * Df m n * Wf m n := by
  by_cases hn : n.Prime
  · rw [Set.mulIndicator_of_mem (show n ∈ {p | Nat.Prime p} from hn), gm_prime_pow_tsum m n hn]
    rcases eq_or_lt_of_le hn.two_le with h2 | h2
    · subst h2
      unfold Cf Df Wf
      simp only [lt_irrefl, and_false, if_false, if_true, mem_filter]
      by_cases he : Even m
      · rw [vloc_dvd Nat.prime_two (even_iff_two_dvd.mp he), if_pos he]; norm_num
      · rw [vloc_not_dvd Nat.prime_two (fun h => he (even_iff_two_dvd.mpr h)), if_neg he]
        norm_num
    · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h2
      unfold Cf Df Wf
      rw [if_pos ⟨hn, h2⟩, if_neg (by omega), mul_one]
      by_cases hd : n ∣ m
      · rw [vloc_dvd hn hd, if_pos (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hn, hd, by omega⟩, h2⟩)]
        have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
        have h2' : (n : ℝ) - 2 ≠ 0 := by linarith
        field_simp; ring
      · rw [vloc_not_dvd hn hd, if_neg (fun h => hd (Nat.dvd_of_mem_primeFactors
          (mem_filter.mp h).1)), mul_one]
        ring
  · rw [Set.mulIndicator_of_notMem (show n ∉ {p | Nat.Prime p} from hn)]
    unfold Cf Df Wf
    rw [if_neg (fun h => hn h.1), if_neg (fun h => hn (by rw [h]; exact Nat.prime_two)),
      if_neg (fun h => hn (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1))]
    ring
theorem hasProd_Cf : HasProd Cf ChenExplicit.twinC := by
  have h : HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 - 1 / ((p : ℝ) - 1) ^ 2)
      ChenExplicit.twinC := ChenExplicit.twinC_multipliable.hasProd
  have e : (fun p : {p : ℕ // p.Prime ∧ 2 < p} => 1 - 1 / ((p : ℝ) - 1) ^ 2) =
      Cf ∘ Subtype.val := by
    funext p; simp only [Function.comp, Cf]; rw [if_pos p.2]
  rw [e] at h
  rw [Subtype.val_injective.hasProd_iff] at h
  · exact h
  · intro n hn
    unfold Cf
    rw [if_neg]
    intro h'
    exact hn ⟨⟨n, h'⟩, rfl⟩
theorem hasSum_gm (m : ℕ) (hm : 1 ≤ m) : HasSum (gm m) (singular m) := by
  have hs := summable_abs_gm m hm
  have hE := EulerProduct.eulerProduct_hasProd_mulIndicator (f := gm m) (gm_one m)
    (fun hab => gm_mul m hab) hs (gm_zero m)
  have e : Set.mulIndicator {p | Nat.Prime p} (fun p => ∑' e, gm m (p ^ e)) =
      fun n => Cf n * Df m n * Wf m n := by
    funext n; exact euler_factor_eq m hm n
  rw [e] at hE
  have hD : HasProd (Df m) (if Even m then 2 else 0) := by
    have := hasProd_ite_eq 2 (if Even m then (2 : ℝ) else 0)
    convert this using 1
    funext b; simp only [Df]
  have hW : HasProd (Wf m) (∏ p ∈ m.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    have := hasProd_prod_of_ne_finset_one (f := Wf m) (s := m.primeFactors.filter (2 < ·))
      (L := SummationFilter.unconditional ℕ)
      (fun b hb => by unfold Wf; rw [if_neg hb])
    convert this using 1
    apply prod_congr rfl; intro p hp; unfold Wf; rw [if_pos hp]
  have hP := (hasProd_Cf.mul hD).mul hW
  have hu := hE.unique hP
  have hval : ChenExplicit.twinC * (if Even m then 2 else 0) *
      ∏ p ∈ m.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) = singular m := by
    unfold singular
    split_ifs <;> ring
  rw [← hval, ← hu]
  exact hs.of_norm.hasSum
theorem abs_singular_sub_le (m F : ℕ) (hm : 1 ≤ m) (hF : 1 ≤ F) :
    |singular m - ∑ q ∈ Icc 1 F, gm m q| ≤
      4 * ((6 + 2 * Real.log F) * (m.divisors.card : ℝ) ^ 2 / F) := by
  have hs := summable_abs_gm m hm
  have hsum := (hasSum_gm m hm).tsum_eq
  have hsplit := hs.of_norm.sum_add_tsum_nat_add (F + 1)
  have hfin : ∑ q ∈ range (F + 1), gm m q = ∑ q ∈ Icc 1 F, gm m q := by
    symm
    apply sum_subset
    · intro q hq; simp only [mem_Icc, mem_range] at hq ⊢; omega
    · intro q hq1 hq
      simp only [mem_range] at hq1
      simp only [mem_Icc, not_and, not_le] at hq
      have : q = 0 := by
        by_contra h
        have := hq (by omega)
        omega
      rw [this, gm_zero]
  rw [← hsum, ← hsplit, hfin, add_sub_cancel_left]
  have hs' : Summable (fun i => ‖gm m (i + (F + 1))‖) :=
    (summable_nat_add_iff (f := fun i => ‖gm m i‖) (F + 1)).mpr hs
  refine (norm_tsum_le_tsum_norm hs').trans ?_
  apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
  intro n
  have e : ∑ i ∈ range n, ‖gm m (i + (F + 1))‖ = ∑ q ∈ Ioc F (F + n), |gm m q| := by
    have h1 : Ioc F (F + n) = Ico (F + 1) (F + 1 + n) := by ext q; simp only [mem_Ioc, mem_Ico]; omega
    rw [h1, sum_Ico_eq_sum_range, show F + 1 + n - (F + 1) = n by omega]
    apply sum_congr rfl; intro i _; rw [Real.norm_eq_abs, add_comm]
  rw [e]
  exact sum_abs_gm_Ioc_le m F (F + n) hm hF
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.MainTermLocal
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def Td (x : ℝ) (d m : ℕ) : ℝ := ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (d ∣ ·), Λ (m - n)
theorem sum_LambdaQ_mul_eq (x Q : ℝ) (m : ℕ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) =
      ∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) ^ 2 / (Nat.totient q : ℝ)) *
        ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Td x d m := by
  unfold LambdaQ Td
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro q hq
  have hq1 := (mem_Icc.mp hq).1
  have e1 : ∀ n ∈ Icc 1 ⌊x⌋₊, (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) *
      (∑ d ∈ (n.gcd q).divisors, (d : ℝ) * (μ d : ℝ)) * Λ (m - n) =
      (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) *
        ∑ d ∈ q.divisors.filter (· ∣ n), (d : ℝ) * (μ d : ℝ) * Λ (m - n) := by
    intro n hn
    have hn1 := (mem_Icc.mp hn).1
    rw [Nat.gcd_comm, divisors_gcd_eq q n hq1 hn1, mul_assoc, sum_mul]
  rw [sum_congr rfl e1, ← mul_sum]; congr 1
  rw [Finset.sum_comm' (t' := q.divisors) (s' := fun d => (Icc 1 ⌊x⌋₊).filter (d ∣ ·))]
  · apply sum_congr rfl; intro d _
    rw [mul_sum]
  · intro n d; simp only [mem_filter]; tauto
theorem Td_eq (x : ℝ) (d m : ℕ) (hm : ⌊x⌋₊ < m) :
    Td x d m = psi ((m - 1 : ℕ) : ℝ) d m - psi ((m - 1 - ⌊x⌋₊ : ℕ) : ℝ) d m := by
  set N := ⌊x⌋₊
  unfold psi Td
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hsplit : (Icc 1 (m - 1)).filter (fun n => n % d = m % d) =
      (Icc 1 (m - 1 - N)).filter (fun n => n % d = m % d) ∪
        (Icc (m - N) (m - 1)).filter (fun n => n % d = m % d) := by
    rw [← filter_union]; congr 1
    ext k; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint ((Icc 1 (m - 1 - N)).filter (fun n => n % d = m % d))
      ((Icc (m - N) (m - 1)).filter (fun n => n % d = m % d)) := by
    rw [disjoint_left]; intro k h1 h2
    simp only [mem_filter, mem_Icc] at h1 h2; omega
  rw [hsplit, sum_union hdisj, add_sub_cancel_left]
  apply Finset.sum_nbij' (fun n => m - n) (fun k => m - k)
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hlt : m - n < m := by omega
    rw [eq_comm, mod_eq_iff_dvd_sub hlt, Nat.sub_sub_self (by omega)]
    exact h3
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hk
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hlt : k < m := by omega
    rw [eq_comm, mod_eq_iff_dvd_sub hlt] at h3
    exact h3
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn
    omega
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    omega
  · intro n _; rfl
theorem half_log_le (x y : ℝ) (hx : 3 ≤ x) (hy : x - 1 ≤ y) : Real.log x / 2 ≤ Real.log y := by
  have h1 : x ≤ (x - 1) ^ 2 := by nlinarith
  have h2 : Real.log x ≤ 2 * Real.log (x - 1) := by
    have e := Real.log_pow (x - 1) 2
    push_cast at e
    rw [← e]; exact Real.log_le_log (by linarith) h1
  have h3 : Real.log (x - 1) ≤ Real.log y := Real.log_le_log (by linarith) hy
  linarith
theorem abs_Td_sub_le (A K4 : ℝ) (hA : 0 < A)
    (hK4 : ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      |psi x k l - (if Nat.Coprime l k then x / (Nat.totient k : ℝ) else 0)| ≤
        K4 * x * Real.log x ^ (-A))
    (x : ℝ) (hx : 3 ≤ x) (m : ℕ) (hm : m ∈ mRange x) (d : ℕ) (hd : 1 ≤ d)
    (hdx : (d : ℝ) ≤ x - 1) :
    |Td x d m - Ecop d m * ⌊x⌋₊ / (Nat.totient d : ℝ)| ≤
      2 * (|K4| * (3 * x) * (Real.log x / 2) ^ (-A)) := by
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨hm1, hm3⟩, hm2⟩ := hm
  set N := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hN : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (Nat.floor_le (by linarith))
  have hNm : N < m := by
    have : (N : ℝ) < m := by linarith
    exact_mod_cast this
  rw [Td_eq x d m hNm]
  set y1 : ℝ := ((m - 1 : ℕ) : ℝ)
  set y0 : ℝ := ((m - 1 - N : ℕ) : ℝ)
  have hy1 : y1 = (m : ℝ) - 1 := by simp only [y1]; push_cast [show 1 ≤ m by omega]; ring
  have hy0 : y0 = (m : ℝ) - 1 - N := by
    simp only [y0]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hy0lo : x - 1 ≤ y0 := by rw [hy0]; linarith
  have hy1lo : x - 1 ≤ y1 := by rw [hy1]; linarith
  have hy1hi : y1 ≤ 3 * x := by rw [hy1]; linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hy0hi : y0 ≤ 3 * x := by rw [hy0]; linarith
  have hL : 0 < Real.log x / 2 := by have := Real.log_pos (by linarith : (1 : ℝ) < x); linarith
  have hbound : ∀ y : ℝ, x - 1 ≤ y → y ≤ 3 * x →
      |psi y d m - (if Nat.Coprime m d then y / (Nat.totient d : ℝ) else 0)| ≤
        |K4| * (3 * x) * (Real.log x / 2) ^ (-A) := by
    intro y hylo hyhi
    have h := hK4 y (by linarith) d m hd (by linarith)
    have hly : Real.log x / 2 ≤ Real.log y := half_log_le x y hx hylo
    have hr : Real.log y ^ (-A) ≤ (Real.log x / 2) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hL hly (by linarith)
    have hy0' : 0 ≤ y := by linarith
    refine h.trans ?_
    calc K4 * y * Real.log y ^ (-A) ≤ |K4| * y * Real.log y ^ (-A) := by
          have : 0 ≤ y * Real.log y ^ (-A) := mul_nonneg hy0' (Real.rpow_nonneg (by linarith) _)
          nlinarith [le_abs_self K4]
      _ ≤ |K4| * (3 * x) * (Real.log x / 2) ^ (-A) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hyhi (abs_nonneg _)) hr
            (Real.rpow_nonneg (by linarith) _) (by positivity)
  have b1 := hbound y1 hy1lo hy1hi
  have b0 := hbound y0 hy0lo hy0hi
  have hdiff : y1 - y0 = N := by rw [hy1, hy0]; ring
  have e : psi y1 d m - psi y0 d m - Ecop d m * N / (Nat.totient d : ℝ) =
      (psi y1 d m - (if Nat.Coprime m d then y1 / (Nat.totient d : ℝ) else 0)) -
      (psi y0 d m - (if Nat.Coprime m d then y0 / (Nat.totient d : ℝ) else 0)) := by
    unfold Ecop
    split_ifs
    · rw [← hdiff]; ring
    · ring
  rw [e]
  exact (abs_sub _ _).trans (by linarith)
theorem sum_sigma_div_totient_le (x Q : ℝ) (hx : 2 ≤ x) (hQ0 : 0 ≤ Q) (hQx : Q ≤ x) :
    ∑ q ∈ Icc 1 ⌊Q⌋₊, (∑ d ∈ q.divisors, (d : ℝ)) / (Nat.totient q : ℝ) ≤
      Q * ((1 + Real.log x) * (Real.exp 1 * (1 + Real.log x / Real.log 2))) := by
  set L := Real.log x
  set E := Real.exp 1 * (1 + L / Real.log 2)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hE0 : 0 ≤ E := by have := Real.log_pos one_lt_two; positivity
  have hF : (⌊Q⌋₊ : ℝ) ≤ Q := Nat.floor_le hQ0
  calc _ ≤ ∑ q ∈ Icc 1 ⌊Q⌋₊, (1 + L) * E := by
        apply sum_le_sum; intro q hq
        have hq1 := (mem_Icc.mp hq).1
        have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
        have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast (mem_Icc.mp hq).2) (hF.trans hQx)
        have h1 := sigma_le q hq1
        have h2 := inv_totient_le x q hq1 hqx
        have hlq : Real.log q ≤ L := Real.log_le_log hqR hqx
        have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq1)
        rw [div_eq_mul_inv]
        calc (∑ d ∈ q.divisors, (d : ℝ)) * (Nat.totient q : ℝ)⁻¹
            ≤ (q * (1 + Real.log q)) * (E / q) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (1 + Real.log q) * E := by field_simp
          _ ≤ (1 + L) * E := mul_le_mul_of_nonneg_right (by linarith) hE0
    _ = (⌊Q⌋₊ : ℝ) * ((1 + L) * E) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
    _ ≤ Q * ((1 + L) * E) := mul_le_mul_of_nonneg_right hF (by positivity)
theorem local_expansion (A K4 : ℝ) (hA : 0 < A)
    (hK4 : ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      |psi x k l - (if Nat.Coprime l k then x / (Nat.totient k : ℝ) else 0)| ≤
        K4 * x * Real.log x ^ (-A))
    (x : ℝ) (hx : 3 ≤ x) (Q : ℝ) (hQ1 : 1 ≤ Q) (hQx : Q ≤ x - 1) (m : ℕ) (hm : m ∈ mRange x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) - ⌊x⌋₊ * ∑ q ∈ Icc 1 ⌊Q⌋₊, gm m q| ≤
      2 * (|K4| * (3 * x) * (Real.log x / 2) ^ (-A)) *
        (Q * ((1 + Real.log x) * (Real.exp 1 * (1 + Real.log x / Real.log 2)))) := by
  set δ := 2 * (|K4| * (3 * x) * (Real.log x / 2) ^ (-A))
  have hδ : 0 ≤ δ := by
    have : 0 ≤ (Real.log x / 2) ^ (-A) :=
      Real.rpow_nonneg (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x); linarith) _
    have : 0 ≤ x := by linarith
    positivity
  set F := ⌊Q⌋₊
  have hF : (F : ℝ) ≤ Q := Nat.floor_le (by linarith)
  rw [sum_LambdaQ_mul_eq, mul_sum, ← sum_sub_distrib]
  have hterm : ∀ q ∈ Icc 1 F,
      |(μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) * ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Td x d m -
        ⌊x⌋₊ * gm m q| ≤ δ * ((∑ d ∈ q.divisors, (d : ℝ)) / (Nat.totient q : ℝ)) := by
    intro q hq
    have hq1 := (mem_Icc.mp hq).1
    have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hμ : (μ q : ℝ) ^ 2 ≤ 1 := by
      have h' : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      nlinarith [abs_nonneg (μ q : ℝ), sq_abs (μ q : ℝ)]
    have hc0 : 0 ≤ (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) := by positivity
    have hc1 : (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) ≤ 1 / (Nat.totient q : ℝ) :=
      div_le_div_of_nonneg_right hμ (by linarith)
    have e : (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) * ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Td x d m -
        ⌊x⌋₊ * gm m q = (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) * ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) *
          (Td x d m - Ecop d m * ⌊x⌋₊ / (Nat.totient d : ℝ)) := by
      unfold gm
      have : ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) *
          (Td x d m - Ecop d m * ⌊x⌋₊ / (Nat.totient d : ℝ)) =
          ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Td x d m - ⌊x⌋₊ *
            ∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) * Ecop d m / (Nat.totient d : ℝ) := by
        rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro d _; ring
      rw [this]; ring
    rw [e, abs_mul, abs_of_nonneg hc0]
    have hin : |∑ d ∈ q.divisors, (d : ℝ) * (μ d : ℝ) *
        (Td x d m - Ecop d m * ⌊x⌋₊ / (Nat.totient d : ℝ))| ≤ δ * ∑ d ∈ q.divisors, (d : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [mul_sum]; apply sum_le_sum; intro d hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hdx : (d : ℝ) ≤ x - 1 := by
        have : (d : ℝ) ≤ q := by exact_mod_cast Nat.divisor_le hd
        have : (q : ℝ) ≤ F := by exact_mod_cast (mem_Icc.mp hq).2
        linarith
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have h1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have h2 := abs_Td_sub_le A K4 hA hK4 x hx m hm d hd1 hdx
      have h3 : (0 : ℝ) ≤ d := by positivity
      calc (d : ℝ) * |(μ d : ℝ)| * |Td x d m - Ecop d m * ⌊x⌋₊ / (Nat.totient d : ℝ)|
          ≤ (d : ℝ) * 1 * δ := mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (abs_nonneg _)
            (by positivity)
        _ = δ * d := by ring
    calc (μ q : ℝ) ^ 2 / (Nat.totient q : ℝ) * |_| ≤ 1 / (Nat.totient q : ℝ) *
          (δ * ∑ d ∈ q.divisors, (d : ℝ)) := mul_le_mul hc1 hin (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_sigma_div_totient_le x Q (by linarith) (by linarith)
    (by linarith)) hδ
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.MainTerm
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem per_m_bound (A K4 : ℝ) (hA : 0 < A)
    (hK4 : ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      |psi x k l - (if Nat.Coprime l k then x / (Nat.totient k : ℝ) else 0)| ≤
        K4 * x * Real.log x ^ (-A))
    (x : ℝ) (hx : 3 ≤ x) (Q : ℝ) (hQ1 : 1 ≤ Q) (hQx : Q ≤ x - 1) (m : ℕ) (hm : m ∈ mRange x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) - x * singular m| ≤
      2 * (|K4| * (3 * x) * (Real.log x / 2) ^ (-A)) *
        (Q * ((1 + Real.log x) * (Real.exp 1 * (1 + Real.log x / Real.log 2)))) + Q +
      x * (4 * ((6 + 2 * Real.log ⌊Q⌋₊) * (m.divisors.card : ℝ) ^ 2 / ⌊Q⌋₊)) := by
  have hloc := local_expansion A K4 hA hK4 x hx Q hQ1 hQx m hm
  have hm1 : 1 ≤ m := by simp only [mRange, mem_filter, mem_Icc] at hm; exact hm.1.1
  set F := ⌊Q⌋₊
  have hF1 : 1 ≤ F := Nat.le_floor (by exact_mod_cast hQ1)
  have hF : (F : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have htail := abs_singular_sub_le m F hm1 hF1
  set S := ∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n)
  set Mf := ∑ q ∈ Icc 1 F, gm m q
  have hMf : |Mf| ≤ Q := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (fun q _ => abs_gm_le_one m q)).trans ?_
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
    exact hF
  have hx0 : 0 < x := by linarith
  have hN1 : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := by
    rw [abs_le]
    constructor
    · linarith [Nat.lt_floor_add_one x]
    · linarith [Nat.floor_le hx0.le]
  have e : S - x * singular m = (S - ⌊x⌋₊ * Mf) + ((⌊x⌋₊ : ℝ) - x) * Mf +
      x * -(singular m - Mf) := by ring
  rw [e]
  have h2 : |((⌊x⌋₊ : ℝ) - x) * Mf| ≤ Q := by
    rw [abs_mul]
    calc |(⌊x⌋₊ : ℝ) - x| * |Mf| ≤ 1 * Q :=
          mul_le_mul hN1 hMf (abs_nonneg _) zero_le_one
      _ = Q := one_mul Q
  have h3 : |x * -(singular m - Mf)| ≤
      x * (4 * ((6 + 2 * Real.log F) * (m.divisors.card : ℝ) ^ 2 / F)) := by
    rw [abs_mul, abs_neg, abs_of_pos hx0]
    exact mul_le_mul_of_nonneg_left htail hx0.le
  calc _ ≤ |S - ⌊x⌋₊ * Mf + ((⌊x⌋₊ : ℝ) - x) * Mf| + |x * -(singular m - Mf)| := abs_add_le _ _
    _ ≤ |S - ⌊x⌋₊ * Mf| + |((⌊x⌋₊ : ℝ) - x) * Mf| + |x * -(singular m - Mf)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith
theorem sum_dsq_mRange_le (x : ℝ) (hx : 2 ≤ x) :
    ∑ m ∈ mRange x, (m.divisors.card : ℝ) ^ 2 ≤ 648 * x * Real.log x ^ 3 := by
  have hx0 : 0 < x := by linarith
  set N := ⌊3 * x⌋₊
  have hN : (N : ℝ) ≤ 3 * x := Nat.floor_le (by linarith)
  have hN1 : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hl2 := Real.log_two_gt_d9
  have hL2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hH : Hn N ≤ 6 * Real.log x := by
    refine (Hn_le N).trans ?_
    have : Real.log N ≤ Real.log 3 + Real.log x := by
      rw [← Real.log_mul (by norm_num) hx0.ne']
      exact Real.log_le_log (by linarith) hN
    linarith
  calc ∑ m ∈ mRange x, (m.divisors.card : ℝ) ^ 2 ≤ ∑ m ∈ Icc 1 N, (m.divisors.card : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ N * Hn N ^ 3 := sum_sq_divisors_le N
    _ ≤ (3 * x) * (6 * Real.log x) ^ 3 :=
        mul_le_mul hN (pow_le_pow_left₀ (Hn_nonneg N) hH 3) (pow_nonneg (Hn_nonneg N) 3) (by positivity)
    _ = 648 * x * Real.log x ^ 3 := by ring
theorem delta_le (A B K4 x : ℝ) (hAB : A = 2 * B + 2) (hx : 2 ≤ x) :
    2 * (|K4| * (3 * x) * (Real.log x / 2) ^ (-A)) *
        (Real.log x ^ B * ((1 + Real.log x) * (Real.exp 1 * (1 + Real.log x / Real.log 2)))) ≤
      6 * |K4| * 2 ^ A * ((1 + 1 / Real.log 2) * (2 * Real.exp 1 / Real.log 2)) * x /
        Real.log x ^ B := by
  set L := Real.log x
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have he := Real.exp_pos 1
  have e1 : (L / 2) ^ (-A) = 2 ^ A * L ^ (-A) := by
    rw [Real.div_rpow hL0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
  have e2 : L ^ (-A) * L ^ B * L ^ 2 = (L ^ B)⁻¹ := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_neg hL0.le]
    congr 1; rw [hAB]; push_cast; ring
  have h1L : 1 + L ≤ (1 + 1 / l2) * L := by
    have : 1 ≤ L / l2 := by rw [le_div_iff₀ hl2]; linarith
    have e : (1 + 1 / l2) * L = L + L / l2 := by field_simp
    linarith
  have hE : Real.exp 1 * (1 + L / l2) ≤ 2 * Real.exp 1 / l2 * L := by
    have : 1 ≤ L / l2 := by rw [le_div_iff₀ hl2]; linarith
    have e : 2 * Real.exp 1 / l2 * L = Real.exp 1 * (L / l2 + L / l2) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) he.le
  have hprod : (1 + L) * (Real.exp 1 * (1 + L / l2)) ≤
      ((1 + 1 / l2) * (2 * Real.exp 1 / l2)) * L ^ 2 := by
    have := mul_le_mul h1L hE (by positivity) (by positivity)
    calc _ ≤ (1 + 1 / l2) * L * (2 * Real.exp 1 / l2 * L) := this
      _ = _ := by ring
  have hQ0 : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hc : 0 ≤ 2 * (|K4| * (3 * x) * (2 ^ A * L ^ (-A))) * L ^ B := by positivity
  rw [e1]
  calc 2 * (|K4| * (3 * x) * (2 ^ A * L ^ (-A))) *
        (L ^ B * ((1 + L) * (Real.exp 1 * (1 + L / l2))))
      = 2 * (|K4| * (3 * x) * (2 ^ A * L ^ (-A))) * L ^ B *
        ((1 + L) * (Real.exp 1 * (1 + L / l2))) := by ring
    _ ≤ 2 * (|K4| * (3 * x) * (2 ^ A * L ^ (-A))) * L ^ B *
        (((1 + 1 / l2) * (2 * Real.exp 1 / l2)) * L ^ 2) := mul_le_mul_of_nonneg_left hprod hc
    _ = 6 * |K4| * 2 ^ A * ((1 + 1 / l2) * (2 * Real.exp 1 / l2)) * x *
        (L ^ (-A) * L ^ B * L ^ 2) := by ring
    _ = _ := by rw [e2]; ring
theorem tailterm_le (B x : ℝ) (hB : 0 < B) (hx : 2 ≤ x) (hQ1 : 1 ≤ Real.log x ^ B) (D : ℝ)
    (hD : 0 ≤ D) :
    x * (4 * ((6 + 2 * Real.log ⌊Real.log x ^ B⌋₊) * D / ⌊Real.log x ^ B⌋₊)) ≤
      8 * (6 / Real.log 2 + 2 * B) * x * Real.log x * D / Real.log x ^ B := by
  set L := Real.log x
  set Q := L ^ B
  set F := ⌊Q⌋₊
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hF1 : 1 ≤ F := Nat.le_floor (by exact_mod_cast hQ1)
  have hFR : (1 : ℝ) ≤ F := by exact_mod_cast hF1
  have hFQ : (F : ℝ) ≤ Q := Nat.floor_le hQ0.le
  have hQF : Q ≤ 2 * F := by
    have := Nat.lt_floor_add_one Q
    linarith
  have hlogF : Real.log F ≤ B * L := by
    have h1 : Real.log F ≤ Real.log Q := Real.log_le_log (by linarith) hFQ
    have h2 : Real.log Q = B * Real.log L := Real.log_rpow hL0 B
    have h3 : Real.log L ≤ L := by have := Real.log_le_sub_one_of_pos hL0; linarith
    have : B * Real.log L ≤ B * L := mul_le_mul_of_nonneg_left h3 hB.le
    linarith
  have hlogF0 : 0 ≤ Real.log F := Real.log_nonneg hFR
  have h6 : 6 + 2 * Real.log F ≤ (6 / l2 + 2 * B) * L := by
    have : 6 ≤ 6 / l2 * L := by rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; nlinarith
    nlinarith
  have hA0 : 0 ≤ (6 + 2 * Real.log F) * D := by positivity
  have hstep : (6 + 2 * Real.log F) * D / F ≤ 2 * ((6 / l2 + 2 * B) * L * D) / Q := by
    rw [div_le_div_iff₀ (by linarith) hQ0]
    have := mul_le_mul_of_nonneg_right h6 hD
    nlinarith
  calc x * (4 * ((6 + 2 * Real.log F) * D / F))
      ≤ x * (4 * (2 * ((6 / l2 + 2 * B) * L * D) / Q)) := by gcongr
    _ = _ := by ring
theorem mainTerm_large (B : ℝ) (hB : 0 < B) (K4 : ℝ)
    (hK4 : ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k → (k : ℝ) ≤ x →
      |psi x k l - (if Nat.Coprime l k then x / (Nat.totient k : ℝ) else 0)| ≤
        K4 * x * Real.log x ^ (-(2 * B + 2))) :
    ∃ K : ℝ, ∀ x : ℝ, 3 ≤ x → 1 ≤ Real.log x → (Real.log x ^ B) ^ 2 ≤ x →
      ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (Real.log x ^ B) n * Λ (m - n) -
        x * singular m| ≤ K * x ^ 2 * Real.log x ^ 4 / Real.log x ^ B := by
  set c1 := 6 * |K4| * 2 ^ (2 * B + 2) * ((1 + 1 / Real.log 2) * (2 * Real.exp 1 / Real.log 2))
  set c3 := 8 * (6 / Real.log 2 + 2 * B)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc1 : 0 ≤ c1 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  refine ⟨3 * (c1 + 1) + 648 * c3, fun x hx hL1 hQx => ?_⟩
  set L := Real.log x
  set Q := L ^ B
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hQ1 : 1 ≤ Q := Real.one_le_rpow hL1 hB.le
  have hQ0 : 0 < Q := by linarith
  have hQx1 : Q ≤ x - 1 := by
    by_contra h
    have h' : x - 1 < Q := lt_of_not_ge h
    nlinarith
  have hQxQ : Q ≤ x / Q := by rw [le_div_iff₀ hQ0]; nlinarith
  have hper : ∀ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n) - x * singular m| ≤
      (c1 + 1) * (x / Q) + c3 * x * L / Q * (m.divisors.card : ℝ) ^ 2 := by
    intro m hm
    have h := per_m_bound (2 * B + 2) K4 (by linarith) hK4 x hx Q hQ1 hQx1 m hm
    have hd := delta_le (2 * B + 2) B K4 x rfl (by linarith)
    have ht := tailterm_le B x hB (by linarith) hQ1 ((m.divisors.card : ℝ) ^ 2) (by positivity)
    have e1 : c1 * x / Q = c1 * (x / Q) := by ring
    have e3 : c3 * x * L * (m.divisors.card : ℝ) ^ 2 / Q =
        c3 * x * L / Q * (m.divisors.card : ℝ) ^ 2 := by ring
    linarith
  refine (sum_le_sum hper).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have hcard := card_mRange_le x hx0.le
  have hdsq := sum_dsq_mRange_le x (by linarith)
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have hxQ : 0 ≤ x / Q := by positivity
  have hcx : 0 ≤ c3 * x * L / Q := by positivity
  calc (#(mRange x) : ℝ) * ((c1 + 1) * (x / Q)) + c3 * x * L / Q *
        ∑ m ∈ mRange x, (m.divisors.card : ℝ) ^ 2
      ≤ 3 * x * ((c1 + 1) * (x / Q)) + c3 * x * L / Q * (648 * x * L ^ 3) := by
        gcongr
    _ = (3 * (c1 + 1) * 1 + 648 * c3 * L ^ 4) * (x ^ 2 / Q) := by ring
    _ ≤ (3 * (c1 + 1) * L ^ 4 + 648 * c3 * L ^ 4) * (x ^ 2 / Q) := by
        gcongr
    _ = _ := by ring
theorem abs_singular_le (m : ℕ) (hm : 1 ≤ m) :
    |singular m| ≤ 1 + 24 * (m.divisors.card : ℝ) ^ 2 := by
  have h := abs_singular_sub_le m 1 hm le_rfl
  have e : ∑ q ∈ Icc 1 1, gm m q = 1 := by simp [gm_one]
  rw [e] at h
  simp only [Nat.cast_one, Real.log_one, div_one] at h
  have := abs_sub_abs_le_abs_sub (singular m) 1
  rw [abs_one] at this
  nlinarith
theorem per_m_crude (B x : ℝ) (hx : 2 ≤ x) (m : ℕ) (hm : m ∈ mRange x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (Real.log x ^ B) n * Λ (m - n) - x * singular m| ≤
      x * (Real.log x ^ B) ^ 3 * Real.log (3 * x) + x * (1 + 216 * x ^ 2) := by
  simp only [mRange, mem_filter, mem_Icc] at hm
  obtain ⟨⟨hm1, hm3⟩, _⟩ := hm
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set Q := Real.log x ^ B
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg hL0 _
  have hmR : (m : ℝ) ≤ 3 * x := le_trans (by exact_mod_cast hm3) (Nat.floor_le (by linarith))
  have hl3 : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
  have hS : |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n)| ≤ x * Q ^ 3 * Real.log (3 * x) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ n ∈ Icc 1 ⌊x⌋₊, |LambdaQ Q n * Λ (m - n)| ≤ Q ^ 3 * Real.log (3 * x) := by
      intro n _
      rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_mul (abs_LambdaQ_le_cube Q hQ0 n)
        (vonMangoldt_le_log_of_le _ _ (by linarith)
          (le_trans (by exact_mod_cast Nat.sub_le m n) hmR))
        ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    refine (sum_le_sum hpt).trans ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.floor_le hx0.le)
      (by positivity)) hl3
  have hsing := abs_singular_le m hm1
  have hd : (m.divisors.card : ℝ) ≤ 3 * x :=
    le_trans (by exact_mod_cast Nat.card_divisors_le_self m) hmR
  have hd0 : (0 : ℝ) ≤ m.divisors.card := by positivity
  have hsing' : |singular m| ≤ 1 + 216 * x ^ 2 := by nlinarith
  calc _ ≤ |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ Q n * Λ (m - n)| + |x * singular m| := abs_sub _ _
    _ ≤ _ := by
        rw [abs_mul, abs_of_pos hx0]
        have := mul_le_mul_of_nonneg_left hsing' hx0.le
        linarith
theorem mainTerm_small (B : ℝ) (hB : 0 < B) (X1 : ℝ) (hX1 : 3 ≤ X1) :
    ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → x ≤ X1 →
      ∑ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (Real.log x ^ B) n * Λ (m - n) -
        x * singular m| ≤ K * x ^ 2 * Real.log x ^ 4 / Real.log x ^ B := by
  set LX := Real.log X1
  set l2 := Real.log 2
  have hl2 : 0 < l2 := Real.log_pos one_lt_two
  have hLX : l2 ≤ LX := Real.log_le_log (by norm_num) (by linarith)
  have hLX0 : 0 < LX := by linarith
  set C0 := X1 * (LX ^ B) ^ 3 * Real.log (3 * X1) + X1 * (1 + 216 * X1 ^ 2)
  have hC0 : 0 ≤ C0 := by
    have : 0 ≤ Real.log (3 * X1) := Real.log_nonneg (by linarith)
    have : 0 ≤ LX ^ B := Real.rpow_nonneg hLX0.le _
    positivity
  have hLXB : 0 < LX ^ B := Real.rpow_pos_of_pos hLX0 _
  refine ⟨3 * X1 * C0 * LX ^ B / (4 * l2 ^ 4), fun x hx hxX => ?_⟩
  have hx0 : 0 < x := by linarith
  set L := Real.log x
  have hL2 : l2 ≤ L := Real.log_le_log (by norm_num) hx
  have hL0 : 0 < L := by linarith
  have hLLX : L ≤ LX := Real.log_le_log hx0 hxX
  have hQ : L ^ B ≤ LX ^ B := Real.rpow_le_rpow hL0.le hLLX hB.le
  have hQ0 : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hper : ∀ m ∈ mRange x, |∑ n ∈ Icc 1 ⌊x⌋₊, LambdaQ (L ^ B) n * Λ (m - n) -
      x * singular m| ≤ C0 := by
    intro m hm
    refine (per_m_crude B x hx m hm).trans ?_
    have h3 : Real.log (3 * x) ≤ Real.log (3 * X1) := Real.log_le_log (by linarith) (by linarith)
    have h3' : 0 ≤ Real.log (3 * x) := Real.log_nonneg (by linarith)
    have hQ3 : (L ^ B) ^ 3 ≤ (LX ^ B) ^ 3 := pow_le_pow_left₀ hQ0.le hQ 3
    have a1 : x * (L ^ B) ^ 3 * Real.log (3 * x) ≤ X1 * (LX ^ B) ^ 3 * Real.log (3 * X1) := by
      apply mul_le_mul (mul_le_mul hxX hQ3 (by positivity) (by linarith)) h3 h3'
        (by positivity)
    have a2 : x * (1 + 216 * x ^ 2) ≤ X1 * (1 + 216 * X1 ^ 2) := by
      apply mul_le_mul hxX _ (by positivity) (by linarith)
      nlinarith
    simp only [C0]; linarith
  refine (sum_le_sum hper).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard := card_mRange_le x hx0.le
  have h1 : (#(mRange x) : ℝ) * C0 ≤ 3 * X1 * C0 :=
    mul_le_mul_of_nonneg_right (hcard.trans (by linarith)) hC0
  refine h1.trans ?_
  have hL4 : l2 ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hl2.le hL2 4
  have hfac : 1 ≤ LX ^ B / (4 * l2 ^ 4) * (x ^ 2 * L ^ 4 / L ^ B) := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity), one_mul]
    have hx2 : 4 ≤ x ^ 2 := by nlinarith
    have := mul_le_mul hx2 hL4 (by positivity) (by positivity)
    calc 4 * l2 ^ 4 * L ^ B ≤ x ^ 2 * L ^ 4 * L ^ B :=
          mul_le_mul_of_nonneg_right (by linarith) hQ0.le
      _ ≤ x ^ 2 * L ^ 4 * LX ^ B := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = LX ^ B * (x ^ 2 * L ^ 4) := by ring
  have h3X : 0 ≤ 3 * X1 * C0 := by positivity
  calc 3 * X1 * C0 = 3 * X1 * C0 * 1 := by ring
    _ ≤ 3 * X1 * C0 * (LX ^ B / (4 * l2 ^ 4) * (x ^ 2 * L ^ 4 / L ^ B)) :=
        mul_le_mul_of_nonneg_left hfac h3X
    _ = _ := by ring
theorem mainTerm4_of_bound2_4 (h4 : Bound2_4) : MainTerm4 := by
  intro B hB
  obtain ⟨K4, hK4⟩ := h4 (2 * B + 2) (by linarith)
  obtain ⟨Kl, hKl⟩ := mainTerm_large B hB K4 hK4
  obtain ⟨KP, hKP⟩ := log_rpow_le_sqrt (2 * B) (by linarith)
  set X1 := max 3 (KP ^ 2)
  have hX1 : 3 ≤ X1 := le_max_left _ _
  obtain ⟨Ks, hKs⟩ := mainTerm_small B hB X1 hX1
  refine ⟨max Kl Ks, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hR0 : 0 ≤ x ^ 2 * Real.log x ^ 4 / Real.log x ^ B := by
    have := Real.rpow_pos_of_pos hL0 B
    positivity
  rcases le_or_gt X1 x with h | h
  · have hx3 : 3 ≤ x := hX1.trans h
    have hL1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
    have hQx : (Real.log x ^ B) ^ 2 ≤ x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      have h1 := hKP x hx
      have hKPx : KP ≤ Real.sqrt x :=
        (le_abs_self KP).trans (Real.abs_le_sqrt ((le_max_right _ _).trans h))
      have hs0 := Real.sqrt_nonneg x
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      have e : B * ((2 : ℕ) : ℝ) = 2 * B := by push_cast; ring
      rw [e]
      nlinarith
    refine (hKl x hx3 hL1 hQx).trans ?_
    have : Kl * x ^ 2 * Real.log x ^ 4 / Real.log x ^ B =
        Kl * (x ^ 2 * Real.log x ^ 4 / Real.log x ^ B) := by ring
    rw [this, show max Kl Ks * x ^ 2 * Real.log x ^ 4 / Real.log x ^ B =
        max Kl Ks * (x ^ 2 * Real.log x ^ 4 / Real.log x ^ B) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hR0
  · refine (hKs x hx h.le).trans ?_
    have : Ks * x ^ 2 * Real.log x ^ 4 / Real.log x ^ B =
        Ks * (x ^ 2 * Real.log x ^ 4 / Real.log x ^ B) := by ring
    rw [this, show max Kl Ks * x ^ 2 * Real.log x ^ 4 / Real.log x ^ B =
        max Kl Ks * (x ^ 2 * Real.log x ^ 4 / Real.log x ^ B) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hR0
theorem mainTerm4_of_siegelWalfisz (hSW : SiegelWalfisz) : MainTerm4 :=
  mainTerm4_of_bound2_4 (bound2_4_of hSW)
theorem theorem1_of_sigma3 (h3 : BoundSigma3) (hSW : SiegelWalfisz) : Theorem1 :=
  theorem1_of h3 (mainTerm4_of_siegelWalfisz hSW) hSW
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.Sigma3Weighted
noncomputable section
namespace LeanLab.HeathBrown1985
open Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem abel_identity (c : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (n : ℝ) * c n =
      b * ∑ n ∈ Ioc a b, c n - ∑ t ∈ Ico a b, ∑ n ∈ Ioc a t, c n := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ioc_succ_top (by omega), sum_Ioc_succ_top (by omega), sum_Ico_succ_top hab, ih]
    push_cast
    ring
theorem abel_bound (c : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) (E : ℝ)
    (hE : ∀ t, a ≤ t → t ≤ b → |∑ n ∈ Ioc a t, c n| ≤ E) :
    |∑ n ∈ Ioc a b, (n : ℝ) * c n| ≤ 2 * b * E := by
  rw [abel_identity c a b hab]
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE a le_rfl hab)
  have h1 : |(b : ℝ) * ∑ n ∈ Ioc a b, c n| ≤ b * E := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hE b hab le_rfl) (by positivity)
  have h2 : |∑ t ∈ Ico a b, ∑ n ∈ Ioc a t, c n| ≤ b * E := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Ico a b, |∑ n ∈ Ioc a t, c n| ≤ ∑ t ∈ Ico a b, E :=
          sum_le_sum fun t ht => by
            rw [mem_Ico] at ht; exact hE t ht.1 ht.2.le
      _ = (b - a : ℕ) * E := by simp
      _ ≤ b * E := by
          apply mul_le_mul_of_nonneg_right _ hE0
          exact_mod_cast Nat.sub_le b a
  calc _ ≤ |(b : ℝ) * ∑ n ∈ Ioc a b, c n| + |∑ t ∈ Ico a b, ∑ n ∈ Ioc a t, c n| :=
        abs_sub _ _
    _ ≤ b * E + b * E := add_le_add h1 h2
    _ = 2 * b * E := by ring
theorem convex_eq_Ioc (S : Finset ℕ) (hne : S.Nonempty) (h0 : ∀ n ∈ S, 1 ≤ n)
    (hconv : ∀ n₁ ∈ S, ∀ n₃ ∈ S, ∀ n₂, n₁ ≤ n₂ → n₂ ≤ n₃ → n₂ ∈ S) :
    S = Ioc (S.min' hne - 1) (S.max' hne) := by
  have hmin1 := h0 _ (S.min'_mem hne)
  ext n
  rw [mem_Ioc]
  constructor
  · intro hn
    have := S.min'_le n hn
    exact ⟨by omega, S.le_max' n hn⟩
  · rintro ⟨h1, h2⟩
    exact hconv _ (S.min'_mem hne) _ (S.max'_mem hne) n (by omega) h2
theorem sigma3_sq_le_weighted (x Q : ℝ) :
    Sigma3 x Q ^ 2 ≤
      (∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, Λ n ^ 2 / n) *
        ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
          (n : ℝ) * T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n ^ 2 := by
  set N := ⌊3 * x⌋₊
  set T := fun p : ℕ × ℕ => T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ N (fm x Q p.1) p.2
  have h1 : Sigma3 x Q ≤ ∑ p ∈ mRange x ×ˢ Icc 1 N, Λ p.2 * |T p| := by
    rw [sum_product]
    unfold Sigma3
    exact sum_le_sum fun m _ => abs_S3_le _ _ _ _
  have h0 : 0 ≤ Sigma3 x Q := sum_nonneg (fun _ _ => abs_nonneg _)
  have hrw : ∑ p ∈ mRange x ×ˢ Icc 1 N, Λ p.2 * |T p| =
      ∑ p ∈ mRange x ×ˢ Icc 1 N, (Λ p.2 / √(p.2 : ℝ)) * |√(p.2 : ℝ) * T p| := by
    apply sum_congr rfl
    intro p hp
    have hn : (1 : ℝ) ≤ p.2 := by
      have := (mem_Icc.mp (mem_product.mp hp).2).1; exact_mod_cast this
    have hs : 0 < √(p.2 : ℝ) := Real.sqrt_pos.mpr (by linarith)
    rw [abs_mul, abs_of_pos hs]
    field_simp
  have h2 := cauchy_abs (mRange x ×ˢ Icc 1 N) (fun p => Λ p.2 / √(p.2 : ℝ))
    (fun p => √(p.2 : ℝ) * T p)
  have e1 : ∑ p ∈ mRange x ×ˢ Icc 1 N, (Λ p.2 / √(p.2 : ℝ)) ^ 2 =
      ∑ p ∈ mRange x ×ˢ Icc 1 N, Λ p.2 ^ 2 / p.2 := by
    apply sum_congr rfl
    intro p _
    rw [div_pow, Real.sq_sqrt (by positivity)]
  have e2 : ∑ p ∈ mRange x ×ˢ Icc 1 N, (√(p.2 : ℝ) * T p) ^ 2 =
      ∑ p ∈ mRange x ×ˢ Icc 1 N, (p.2 : ℝ) * T p ^ 2 := by
    apply sum_congr rfl
    intro p _
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [e1, e2] at h2
  rw [hrw] at h1
  have := (pow_le_pow_left₀ h0 h1 2).trans h2
  rw [sum_product, sum_product] at this
  exact this
theorem card_mRange_le_floor (x : ℝ) : ((mRange x).card : ℝ) ≤ ⌊3 * x⌋₊ := by
  have : (mRange x).card ≤ ⌊3 * x⌋₊ := (card_filter_le _ _).trans (by simp)
  exact_mod_cast this
theorem lambda_factor_le (x : ℝ) :
    ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, Λ n ^ 2 / n ≤
      ⌊3 * x⌋₊ * (Real.log ⌊3 * x⌋₊ ^ 2 * (1 + Real.log ⌊3 * x⌋₊)) := by
  set N := ⌊3 * x⌋₊
  have hinner : ∑ n ∈ Icc 1 N, Λ n ^ 2 / n ≤ Real.log N ^ 2 * (1 + Real.log N) := by
    calc ∑ n ∈ Icc 1 N, Λ n ^ 2 / n ≤ ∑ n ∈ Icc 1 N, Real.log N ^ 2 * (n : ℝ)⁻¹ := by
          apply sum_le_sum
          intro n hn
          rw [mem_Icc] at hn
          have hl : Λ n ≤ Real.log N :=
            ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2))
          have hl0 : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
          rw [div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact pow_le_pow_left₀ hl0 hl 2
      _ = Real.log N ^ 2 * ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ Real.log N ^ 2 * (1 + Real.log N) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log N) (by positivity)
  calc ∑ m ∈ mRange x, ∑ n ∈ Icc 1 N, Λ n ^ 2 / n
      ≤ ∑ m ∈ mRange x, Real.log N ^ 2 * (1 + Real.log N) := sum_le_sum fun _ _ => hinner
    _ = (mRange x).card * (Real.log N ^ 2 * (1 + Real.log N)) := by simp
    _ ≤ N * (Real.log N ^ 2 * (1 + Real.log N)) := by
        apply mul_le_mul_of_nonneg_right (card_mRange_le_floor x)
        have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
        positivity
def gT (U V N : ℕ) (f : ℕ → ℝ) (n r : ℕ) : ℝ :=
  if U < r ∧ V < n ∧ r * n ≤ N then dr U r * f (r * n) else 0
def Xr (x Q : ℝ) (r₁ r₂ : ℕ) : ℝ :=
  ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
    (n : ℝ) * gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r₁ *
      gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r₂
theorem swap4 {α β γ δ : Type*} (s : Finset α) (t : Finset β) (u : Finset γ) (v : Finset δ)
    (F : α → β → γ → δ → ℝ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, F a b c d =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, F a b c d := by
  calc ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, F a b c d
      = ∑ a ∈ s, ∑ c ∈ u, ∑ d ∈ v, ∑ b ∈ t, F a b c d :=
        sum_congr rfl fun a _ => (sum_comm).trans (sum_congr rfl fun c _ => sum_comm)
    _ = ∑ c ∈ u, ∑ a ∈ s, ∑ d ∈ v, ∑ b ∈ t, F a b c d := sum_comm
    _ = ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, F a b c d :=
        sum_congr rfl fun c _ => sum_comm
theorem sum_nT_sq_eq (x Q : ℝ) :
    ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
        (n : ℝ) * T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n ^ 2 =
      ∑ r₁ ∈ Icc 1 ⌊3 * x⌋₊, ∑ r₂ ∈ Icc 1 ⌊3 * x⌋₊, Xr x Q r₁ r₂ := by
  have hT : ∀ m n, T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n =
      ∑ r ∈ Icc 1 ⌊3 * x⌋₊, gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r := fun m n => rfl
  simp_rw [hT, sq, sum_mul_sum, mul_sum]
  unfold Xr
  rw [swap4]
  apply sum_congr rfl; intro r₁ _
  apply sum_congr rfl; intro r₂ _
  apply sum_congr rfl; intro m _
  apply sum_congr rfl; intro n _
  ring
theorem Xr_eq_zero (x Q : ℝ) (hx : 0 < x) (hQ : 0 < Q) (r₁ r₂ : ℕ)
    (h : ¬ ((⌊Q⌋₊ < r₁ ∧ (r₁ : ℝ) < 3 * Q ^ 2) ∧ (⌊Q⌋₊ < r₂ ∧ (r₂ : ℝ) < 3 * Q ^ 2))) :
    Xr x Q r₁ r₂ = 0 := by
  unfold Xr
  apply sum_eq_zero; intro m _
  apply sum_eq_zero; intro n _
  unfold gT
  by_cases h1 : ⌊Q⌋₊ < r₁ ∧ ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊
  · by_cases h2 : ⌊Q⌋₊ < r₂ ∧ ⌊x / Q ^ 2⌋₊ < n ∧ r₂ * n ≤ ⌊3 * x⌋₊
    · exfalso; apply h
      exact ⟨⟨h1.1, S3_term_support x Q hx hQ r₁ n h1.2.1 h1.2.2⟩,
        ⟨h2.1, S3_term_support x Q hx hQ r₂ n h2.2.1 h2.2.2⟩⟩
    · rw [if_neg h2]; ring
  · rw [if_neg h1]; ring
theorem Xr_symm (x Q : ℝ) (r₁ r₂ : ℕ) : Xr x Q r₁ r₂ = Xr x Q r₂ r₁ := by
  unfold Xr
  apply sum_congr rfl; intro m _
  apply sum_congr rfl; intro n _
  ring
theorem fm_ne_zero_lt {x Q : ℝ} {m k : ℕ} (h : fm x Q m k ≠ 0) (hm : m ∈ mRange x) :
    (k : ℝ) < 3 * x := by
  unfold fm at h
  split_ifs at h with hc
  · have hm' := (mem_filter.mp hm).1
    rw [mem_Icc] at hm'
    have hx : (0 : ℝ) ≤ 3 * x := by
      by_contra hneg; push Not at hneg
      have : ⌊3 * x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    have : (m : ℝ) ≤ 3 * x := (Nat.cast_le.mpr hm'.2).trans (Nat.floor_le hx)
    have : (k : ℝ) < m := by exact_mod_cast hc.2
    linarith
  · exact absurd rfl h
theorem Xr_diag_le (x Q : ℝ) (hx : 1 ≤ x) (r : ℕ) (hr : 1 ≤ r) (hrx : (r : ℝ) ≤ x) :
    Xr x Q r r ≤ dr ⌊Q⌋₊ r ^ 2 * (3 * x / r) * (2 * x / r * ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hterm : ∀ m ∈ mRange x, ∀ n ∈ Icc 1 ⌊3 * x⌋₊,
      (n : ℝ) * gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r *
        gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r ≤
      dr ⌊Q⌋₊ r ^ 2 * (3 * x / r) * fm x Q m (r * n) ^ 2 := by
    intro m hm n _
    unfold gT
    split_ifs with h
    · by_cases hf : fm x Q m (r * n) = 0
      · rw [hf]; simp
      · have hlt := fm_ne_zero_lt hf hm
        push_cast at hlt
        have hn : (n : ℝ) ≤ 3 * x / r := by
          rw [le_div_iff₀ hrpos]; linarith
        have e : (n : ℝ) * (dr ⌊Q⌋₊ r * fm x Q m (r * n)) * (dr ⌊Q⌋₊ r * fm x Q m (r * n)) =
            n * (dr ⌊Q⌋₊ r ^ 2 * fm x Q m (r * n) ^ 2) := by ring
        rw [e]
        have h0 : 0 ≤ dr ⌊Q⌋₊ r ^ 2 * fm x Q m (r * n) ^ 2 := by positivity
        nlinarith
    · simp only [mul_zero, zero_mul]
      positivity
  calc Xr x Q r r ≤ ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
        dr ⌊Q⌋₊ r ^ 2 * (3 * x / r) * fm x Q m (r * n) ^ 2 :=
        sum_le_sum fun m hm => sum_le_sum fun n hn => hterm m hm n hn
    _ = dr ⌊Q⌋₊ r ^ 2 * (3 * x / r) *
        ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, fm x Q m (r * n) ^ 2 := by
        rw [mul_sum]; simp_rw [mul_sum]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (diag_fm_sq_le x Q hx r _ hr hrx)
        have : 0 ≤ 3 * x / r := by positivity
        positivity
def Sk (x Q : ℝ) (r₁ r₂ k : ℕ) : Finset ℕ :=
  (Icc 1 ⌊3 * x⌋₊).filter (fun n => ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊ ∧
    k + r₁ * n ∈ mRange x ∧ ((k + r₁ * n : ℕ) : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ))
theorem gT_mul_gT (x Q : ℝ) (r₁ r₂ m n : ℕ) (h21 : r₂ < r₁) (hU : ⌊Q⌋₊ < r₂) :
    (n : ℝ) * gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r₁ *
        gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r₂ =
      dr ⌊Q⌋₊ r₁ * dr ⌊Q⌋₊ r₂ *
        (if ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊ then (n : ℝ) *
          (if (m : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) ∧ r₁ * n < m then
            DeltaQ Q (m - r₁ * n) * DeltaQ Q (m - r₂ * n) else 0) else 0) := by
  have hle : r₂ * n ≤ r₁ * n := Nat.mul_le_mul_right n h21.le
  have hlec : ((r₂ * n : ℕ) : ℝ) ≤ ((r₁ * n : ℕ) : ℝ) := by exact_mod_cast hle
  unfold gT
  by_cases hn : ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊
  · rw [if_pos ⟨by omega, hn.1, hn.2⟩, if_pos ⟨hU, hn.1, by omega⟩, if_pos hn]
    unfold fm
    by_cases hc : (m : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) ∧ r₁ * n < m
    · rw [if_pos hc, if_pos ⟨by linarith [hc.1], hc.2⟩, if_pos ⟨hc.1, by omega⟩]
      ring
    · rw [if_neg hc]
      by_cases h1 : (m : ℝ) - x ≤ ((r₁ * n : ℕ) : ℝ) ∧ r₁ * n < m
      · by_cases h2 : (m : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) ∧ r₂ * n < m
        · exact absurd ⟨h2.1, h1.2⟩ hc
        · rw [if_neg h2]; ring
      · rw [if_neg h1]; ring
  · rw [if_neg hn]
    by_cases h1 : ⌊Q⌋₊ < r₁ ∧ ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊
    · exact absurd ⟨h1.2.1, h1.2.2⟩ hn
    · rw [if_neg h1]; ring
theorem reindex_m (x Q : ℝ) (r₁ r₂ n : ℕ) (h21 : r₂ < r₁) :
    ∑ m ∈ mRange x, (if (m : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) ∧ r₁ * n < m then
        DeltaQ Q (m - r₁ * n) * DeltaQ Q (m - r₂ * n) else 0) =
      ∑ k ∈ Icc 1 ⌊x⌋₊, (if k + r₁ * n ∈ mRange x ∧
          ((k + r₁ * n : ℕ) : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) then
        DeltaQ Q k * DeltaQ Q (k + (r₁ - r₂) * n) else 0) := by
  have hle : r₂ * n ≤ r₁ * n := Nat.mul_le_mul_right n h21.le
  have hsub : (r₁ - r₂) * n = r₁ * n - r₂ * n := Nat.sub_mul r₁ r₂ n
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun m _ => m - r₁ * n) (fun k _ => k + r₁ * n) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [mem_filter] at hm ⊢
    obtain ⟨hmR, hc1, hc2⟩ := hm
    have hcast : ((m - r₁ * n : ℕ) : ℝ) = (m : ℝ) - ((r₁ * n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hc2.le]
    have hlec : ((r₂ * n : ℕ) : ℝ) ≤ ((r₁ * n : ℕ) : ℝ) := by exact_mod_cast hle
    have hkx : ((m - r₁ * n : ℕ) : ℝ) ≤ x := by rw [hcast]; linarith
    have hx0 : 0 ≤ x := by
      have : (0 : ℝ) ≤ ((m - r₁ * n : ℕ) : ℝ) := Nat.cast_nonneg _
      by_contra h; push Not at h
      have : (1 : ℝ) ≤ ((m - r₁ * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - r₁ * n)
      linarith
    refine ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor hkx⟩, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hc2.le]; exact hmR
    · rw [Nat.sub_add_cancel hc2.le]; exact hc1
  · intro k hk
    rw [mem_filter] at hk ⊢
    obtain ⟨hkI, hk1, hk2⟩ := hk
    have := (mem_Icc.mp hkI).1
    exact ⟨hk1, by exact_mod_cast hk2, by omega⟩
  · intro m hm
    have := (mem_filter.mp hm).2.2
    omega
  · intro k _
    omega
  · intro m hm
    have h2 := (mem_filter.mp hm).2.2
    congr 2
    omega
theorem Xr_offdiag_eq (x Q : ℝ) (r₁ r₂ : ℕ) (h21 : r₂ < r₁) (hU : ⌊Q⌋₊ < r₂) :
    Xr x Q r₁ r₂ = dr ⌊Q⌋₊ r₁ * dr ⌊Q⌋₊ r₂ *
      ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k *
        ∑ n ∈ Sk x Q r₁ r₂ k, (n : ℝ) * DeltaQ Q (k + (r₁ - r₂) * n) := by
  unfold Xr
  simp_rw [gT_mul_gT x Q r₁ r₂ _ _ h21 hU]
  rw [sum_comm]
  simp_rw [← mul_sum]
  congr 1
  have e : ∀ n ∈ Icc 1 ⌊3 * x⌋₊, ∑ m ∈ mRange x,
      (if ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊ then (n : ℝ) *
        (if (m : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) ∧ r₁ * n < m then
          DeltaQ Q (m - r₁ * n) * DeltaQ Q (m - r₂ * n) else 0) else 0) =
      ∑ k ∈ Icc 1 ⌊x⌋₊, (if ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊ ∧ k + r₁ * n ∈ mRange x ∧
          ((k + r₁ * n : ℕ) : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ) then
        DeltaQ Q k * ((n : ℝ) * DeltaQ Q (k + (r₁ - r₂) * n)) else 0) := by
    intro n _
    by_cases hn : ⌊x / Q ^ 2⌋₊ < n ∧ r₁ * n ≤ ⌊3 * x⌋₊
    · simp_rw [if_pos hn]
      rw [← mul_sum, reindex_m x Q r₁ r₂ n h21, mul_sum]
      apply sum_congr rfl; intro k _
      by_cases hk : k + r₁ * n ∈ mRange x ∧ ((k + r₁ * n : ℕ) : ℝ) - x ≤ ((r₂ * n : ℕ) : ℝ)
      · rw [if_pos hk, if_pos ⟨hn.1, hn.2, hk⟩]; ring
      · rw [if_neg hk, if_neg (fun h => hk ⟨h.2.2.1, h.2.2.2⟩)]; ring
    · simp_rw [if_neg hn]
      rw [sum_const_zero]
      symm; apply sum_eq_zero; intro k _
      rw [if_neg (fun h => hn ⟨h.1, h.2.1⟩)]
  rw [sum_congr rfl e, sum_comm]
  apply sum_congr rfl; intro k _
  unfold Sk
  rw [sum_filter, mul_sum]
  apply sum_congr rfl; intro n _
  split_ifs <;> ring
theorem err_le (K A Q x y : ℝ) (δ k : ℕ) (hK : 0 ≤ K) (hA : 0 < A) (hδ : 1 ≤ δ) (hQ : 1 ≤ Q)
    (hy2 : 2 ≤ y) (hyx : y ≤ x) (hlog : Real.log x / 2 ≤ Real.log y) :
    lemma17Err K A Q y δ k ≤
      K * (Q * Real.log x ^ 2 + x * Real.log x / (δ * Q) * (Nat.gcd δ k : ℝ) *
        (δ.divisors.card : ℝ) + 2 ^ A * (x * Real.log x ^ (-A))) := by
  unfold lemma17Err
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlyx : Real.log y ≤ Real.log x := Real.log_le_log hy0 hyx
  have hlx2 : 0 < Real.log x / 2 := by linarith
  apply mul_le_mul_of_nonneg_left _ hK
  have hδQ : 0 < (δ : ℝ) * Q := by
    have : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    positivity
  have hg : (0 : ℝ) ≤ (Nat.gcd δ k : ℝ) * (δ.divisors.card : ℝ) := by positivity
  have t1 : Q * Real.log y ^ 2 ≤ Q * Real.log x ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact pow_le_pow_left₀ hly.le hlyx 2
  have t2 : y * Real.log y / (δ * Q) * (Nat.gcd δ k : ℝ) * (δ.divisors.card : ℝ) ≤
      x * Real.log x / (δ * Q) * (Nat.gcd δ k : ℝ) * (δ.divisors.card : ℝ) := by
    rw [mul_assoc, mul_assoc (x * Real.log x / (δ * Q))]
    apply mul_le_mul_of_nonneg_right _ hg
    apply div_le_div_of_nonneg_right _ hδQ.le
    exact mul_le_mul hyx hlyx hly.le (by linarith)
  have t3 : y * Real.log y ^ (-A) ≤ 2 ^ A * (x * Real.log x ^ (-A)) := by
    have h1 : Real.log y ^ (-A) ≤ (Real.log x / 2) ^ (-A) :=
      Real.rpow_le_rpow_of_nonpos hlx2 hlog (by linarith)
    have h2 : (Real.log x / 2) ^ (-A) = 2 ^ A * Real.log x ^ (-A) := by
      rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
    calc y * Real.log y ^ (-A) ≤ x * (2 ^ A * Real.log x ^ (-A)) := by
          rw [← h2]
          exact mul_le_mul hyx h1 (by positivity) (by linarith)
      _ = _ := by ring
  linarith
def Ebd (K A Q x : ℝ) (δ k : ℕ) : ℝ :=
  K * (Q * Real.log x ^ 2 + x * Real.log x / (δ * Q) * (Nat.gcd δ k : ℝ) *
    (δ.divisors.card : ℝ) + 2 ^ A * (x * Real.log x ^ (-A)))
theorem Ebd_nonneg {K A Q x : ℝ} (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hx : 1 ≤ x) (δ k : ℕ) :
    0 ≤ Ebd K A Q x δ k := by
  unfold Ebd
  have : 0 ≤ Real.log x := Real.log_nonneg hx
  have : 0 ≤ x := by linarith
  have : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (by assumption) _
  positivity
theorem lemma17Err_le_abs (K A Q y : ℝ) (k l : ℕ) (hQ : 0 ≤ Q) (hy : 1 ≤ y) :
    lemma17Err K A Q y k l ≤ lemma17Err |K| A Q y k l := by
  unfold lemma17Err
  have : 0 ≤ Real.log y := Real.log_nonneg hy
  have : 0 ≤ y := by linarith
  have : 0 ≤ Real.log y ^ (-A) := Real.rpow_nonneg (by assumption) _
  apply mul_le_mul_of_nonneg_right (le_abs_self K)
  positivity
theorem Sk_convex (x Q : ℝ) (r₁ r₂ k : ℕ) (h21 : r₂ < r₁) :
    ∀ n₁ ∈ Sk x Q r₁ r₂ k, ∀ n₃ ∈ Sk x Q r₁ r₂ k, ∀ n₂, n₁ ≤ n₂ → n₂ ≤ n₃ →
      n₂ ∈ Sk x Q r₁ r₂ k := by
  intro n₁ h₁ n₃ h₃ n₂ h12 h23
  unfold Sk at *
  rw [mem_filter, mem_Icc] at h₁ h₃ ⊢
  obtain ⟨⟨a1, b1⟩, c1, d1, e1, f1⟩ := h₁
  obtain ⟨⟨a3, b3⟩, c3, d3, e3, f3⟩ := h₃
  unfold mRange at e1 e3 ⊢
  rw [mem_filter, mem_Icc] at e1 e3 ⊢
  have hm1 : r₁ * n₁ ≤ r₁ * n₂ := Nat.mul_le_mul_left r₁ h12
  have hm3 : r₁ * n₂ ≤ r₁ * n₃ := Nat.mul_le_mul_left r₁ h23
  refine ⟨⟨by omega, by omega⟩, by omega, by omega, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
  · have : ((k + r₁ * n₁ : ℕ) : ℝ) ≤ ((k + r₁ * n₂ : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith [e1.2]
  · push_cast at f3 ⊢
    have hr : (r₂ : ℝ) ≤ r₁ := by exact_mod_cast h21.le
    have hn : (n₂ : ℝ) ≤ n₃ := by exact_mod_cast h23
    nlinarith
theorem offdiag_inner_bound (h7 : Lemma1_7) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Q → ∀ r₁ r₂ k : ℕ, r₂ < r₁ → 1 ≤ k →
      (2 : ℝ) ≤ ⌊x / Q ^ 2⌋₊ → Q ≤ ⌊x / Q ^ 2⌋₊ → (r₁ : ℝ) ≤ ⌊x / Q ^ 2⌋₊ →
      Real.log x / 2 ≤ Real.log ⌊x / Q ^ 2⌋₊ →
      |∑ n ∈ Sk x Q r₁ r₂ k, (n : ℝ) * DeltaQ Q (k + (r₁ - r₂) * n)| ≤
        2 * (3 * x / r₁) * (2 * Ebd K A Q x (r₁ - r₂) k) := by
  obtain ⟨K0, hK0⟩ := abs_sum_Ioc_DeltaQ_le h7 A hA
  refine ⟨|K0|, abs_nonneg _, ?_⟩
  intro x Q hx hQ r₁ r₂ k h21 hk hV2 hVQ hVr hlogV
  set V : ℕ := ⌊x / Q ^ 2⌋₊ with hVdef
  set δ : ℕ := r₁ - r₂ with hδ
  have hδ1 : 1 ≤ δ := by omega
  have hr1 : (0 : ℝ) < r₁ := by exact_mod_cast (show 0 < r₁ by omega)
  have hE0 : 0 ≤ Ebd |K0| A Q x δ k := Ebd_nonneg (abs_nonneg _) (by linarith) (by linarith) δ k
  set S := Sk x Q r₁ r₂ k with hSdef
  by_cases hS : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hS, sum_empty, abs_zero]
    positivity
  have h0 : ∀ n ∈ S, 1 ≤ n := fun n hn => (mem_Icc.mp (mem_filter.mp hn).1).1
  rw [convex_eq_Ioc S hS h0 (Sk_convex x Q r₁ r₂ k h21)]
  set a := S.min' hS - 1 with ha
  set b := S.max' hS with hb
  have hminS := S.min'_mem hS
  have hbS : b ∈ S := S.max'_mem hS
  have hab : a ≤ b := by have := S.min'_le_max' hS; omega
  have hminV : V < S.min' hS := (mem_filter.mp hminS).2.1
  have haV : V ≤ a := by omega
  obtain ⟨-, -, hb1, -, hb2⟩ := mem_filter.mp hbS
  have hb3 : (b : ℝ) ≤ 3 * x / r₁ := by
    rw [le_div_iff₀ hr1]
    have : ((r₁ * b : ℕ) : ℝ) ≤ 3 * x :=
      (Nat.cast_le.mpr hb1).trans (Nat.floor_le (by linarith))
    push_cast at this; linarith
  have hsubb : ((k + δ * b : ℕ) : ℝ) = ((k + r₁ * b : ℕ) : ℝ) - ((r₂ * b : ℕ) : ℝ) := by
    have : r₂ * b ≤ r₁ * b := Nat.mul_le_mul_right b h21.le
    rw [hδ, Nat.sub_mul]
    rw [← Nat.cast_sub (by omega)]
    congr 1; omega
  have hkb : ((k + δ * b : ℕ) : ℝ) ≤ x := by rw [hsubb]; linarith
  have hVr' : (V : ℝ) ≤ ((k + δ * a : ℕ) : ℝ) := by
    have : V ≤ k + δ * a := by
      have : a ≤ δ * a := Nat.le_mul_of_pos_left a (by omega)
      omega
    exact_mod_cast this
  have hδV : (δ : ℝ) ≤ V := by
    have : (δ : ℝ) ≤ r₁ := by exact_mod_cast (show δ ≤ r₁ by omega)
    linarith
  have hloga : Real.log x / 2 ≤ Real.log ((k + δ * a : ℕ) : ℝ) :=
    hlogV.trans (Real.log_le_log (by linarith) hVr')
  have hpart : ∀ t, a ≤ t → t ≤ b →
      |∑ n ∈ Ioc a t, DeltaQ Q (k + δ * n)| ≤ 2 * Ebd |K0| A Q x δ k := by
    intro t hat htb
    have hyt : ((k + δ * a : ℕ) : ℝ) ≤ ((k + δ * t : ℕ) : ℝ) := by
      have := Nat.mul_le_mul_left δ hat; exact_mod_cast (by omega)
    have hytx : ((k + δ * t : ℕ) : ℝ) ≤ x := by
      have := Nat.mul_le_mul_left δ htb
      have : ((k + δ * t : ℕ) : ℝ) ≤ ((k + δ * b : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    have h := hK0 Q hQ k δ a t hδ1 hat (by linarith) (by linarith) (by linarith)
    have e1 := (lemma17Err_le_abs K0 A Q _ δ k (by linarith) (by linarith)).trans
      (err_le |K0| A Q x _ δ k (abs_nonneg _) hA hδ1 hQ (by linarith) hytx
        (hloga.trans (Real.log_le_log (by linarith) hyt)))
    have e2 := (lemma17Err_le_abs K0 A Q _ δ k (by linarith) (by linarith)).trans
      (err_le |K0| A Q x _ δ k (abs_nonneg _) hA hδ1 hQ (by linarith) (by linarith) hloga)
    unfold Ebd
    linarith
  have := abel_bound (fun n => DeltaQ Q (k + δ * n)) a b hab _ hpart
  refine this.trans ?_
  have : 0 ≤ 2 * Ebd |K0| A Q x δ k := by linarith
  have := mul_le_mul_of_nonneg_right hb3 this
  linarith
theorem sum_gcd_d_le (δ N : ℕ) (hδ : 1 ≤ δ) :
    ∑ k ∈ Icc 1 N, (Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ) ≤
      N * ((δ.divisors.card : ℝ) ^ 2 * (1 + Real.log N) ^ 2) := by
  have h := sum_gcd_divisors_div_le δ N hδ
  calc ∑ k ∈ Icc 1 N, (Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ)
      = ∑ k ∈ Icc 1 N, (k : ℝ) * ((Nat.gcd k δ : ℝ) * (k.divisors.card : ℝ) / k) := by
        apply sum_congr rfl; intro k hk
        have : (k : ℝ) ≠ 0 := by have := (mem_Icc.mp hk).1; positivity
        rw [Nat.gcd_comm]; field_simp
    _ ≤ ∑ k ∈ Icc 1 N, (N : ℝ) * ((Nat.gcd k δ : ℝ) * (k.divisors.card : ℝ) / k) := by
        apply sum_le_sum; intro k hk
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (mem_Icc.mp hk).2
    _ = N * ∑ k ∈ Icc 1 N, (Nat.gcd k δ : ℝ) * (k.divisors.card : ℝ) / k := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
theorem sum_absDelta_Ebd_le (K A Q x c : ℝ) (δ : ℕ) (hK : 0 ≤ K) (hQ : 1 ≤ Q) (hx : 1 ≤ x)
    (hc : 0 ≤ c) (hδ : 1 ≤ δ)
    (hΔ : ∀ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| ≤ c * Real.log x * (k.divisors.card : ℝ)) :
    ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K A Q x δ k ≤
      c * Real.log x * K * (x * ((δ.divisors.card : ℝ) ^ 2 * (1 + Real.log x) ^ 2)) *
        (Q * Real.log x ^ 2 + 2 ^ A * (x * Real.log x ^ (-A)) +
          x * Real.log x / (δ * Q) * (δ.divisors.card : ℝ)) := by
  set L := Real.log x
  have hL : 0 ≤ L := Real.log_nonneg hx
  have hδQ : 0 < (δ : ℝ) * Q := by
    have : (1 : ℝ) ≤ δ := by exact_mod_cast hδ
    positivity
  set P := Q * L ^ 2 + 2 ^ A * (x * L ^ (-A)) + x * L / (δ * Q) * (δ.divisors.card : ℝ)
  have hP : 0 ≤ P := by
    have : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL _
    have : 0 ≤ x := by linarith
    positivity
  have hterm : ∀ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K A Q x δ k ≤
      c * L * K * P * ((Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hg : (1 : ℝ) ≤ Nat.gcd δ k := by
      exact_mod_cast Nat.pos_of_ne_zero (by
        intro h; rw [Nat.gcd_eq_zero_iff] at h; omega)
    have hE : Ebd K A Q x δ k ≤ K * (P * Nat.gcd δ k) := by
      have e1 : Ebd K A Q x δ k = K * (Q * L ^ 2 + x * L / (δ * Q) * (Nat.gcd δ k : ℝ) *
          (δ.divisors.card : ℝ) + 2 ^ A * (x * L ^ (-A))) := rfl
      rw [e1]
      apply mul_le_mul_of_nonneg_left _ hK
      have hx0 : 0 ≤ x := by linarith
      have h0 : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL _
      have h1 : 0 ≤ Q * L ^ 2 := by positivity
      have h2 : 0 ≤ 2 ^ A * (x * L ^ (-A)) := by positivity
      have i1 := le_mul_of_one_le_right h1 hg
      have i2 := le_mul_of_one_le_right h2 hg
      have e : P * Nat.gcd δ k = Q * L ^ 2 * Nat.gcd δ k + 2 ^ A * (x * L ^ (-A)) * Nat.gcd δ k +
          x * L / (δ * Q) * (Nat.gcd δ k : ℝ) * (δ.divisors.card : ℝ) := by
        simp only [P]; ring
      rw [e]
      linarith
    have hE0 : 0 ≤ Ebd K A Q x δ k := Ebd_nonneg hK (by linarith) hx δ k
    calc |DeltaQ Q k| * Ebd K A Q x δ k ≤ (c * L * (k.divisors.card : ℝ)) * (K * (P * Nat.gcd δ k)) :=
          mul_le_mul (hΔ k hk) hE hE0 (by positivity)
      _ = c * L * K * P * ((Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ)) := by ring
  have hN : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlogN : Real.log ⌊x⌋₊ ≤ L := by
    rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h | h
    · rw [h]; simp [hL]
    · exact Real.log_le_log (by exact_mod_cast h) hN
  have hlogN0 : 0 ≤ Real.log ⌊x⌋₊ := Real.log_natCast_nonneg _
  have hsum := sum_gcd_d_le δ ⌊x⌋₊ hδ
  have hsum' : ∑ k ∈ Icc 1 ⌊x⌋₊, (Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ) ≤
      x * ((δ.divisors.card : ℝ) ^ 2 * (1 + L) ^ 2) := by
    refine hsum.trans ?_
    apply mul_le_mul hN _ (by positivity) (by linarith)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  calc ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K A Q x δ k
      ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, c * L * K * P * ((Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ)) :=
        sum_le_sum hterm
    _ = c * L * K * P * ∑ k ∈ Icc 1 ⌊x⌋₊, (Nat.gcd δ k : ℝ) * (k.divisors.card : ℝ) := by
        rw [mul_sum]
    _ ≤ c * L * K * P * (x * ((δ.divisors.card : ℝ) ^ 2 * (1 + L) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ = _ := by ring
theorem Xr_off_le (h7 : Lemma1_7) (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Q →
      (2 : ℝ) ≤ ⌊x / Q ^ 2⌋₊ → Q ≤ ⌊x / Q ^ 2⌋₊ →
      Real.log x / 2 ≤ Real.log ⌊x / Q ^ 2⌋₊ → ∀ r₁ r₂ : ℕ, r₂ < r₁ → ⌊Q⌋₊ < r₂ →
      (r₁ : ℝ) ≤ ⌊x / Q ^ 2⌋₊ →
      |Xr x Q r₁ r₂| ≤ |dr ⌊Q⌋₊ r₁| * |dr ⌊Q⌋₊ r₂| *
        ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * (2 * (3 * x / r₁) * (2 * Ebd K A Q x (r₁ - r₂) k)) := by
  obtain ⟨K, hK, hb⟩ := offdiag_inner_bound h7 A hA
  refine ⟨K, hK, ?_⟩
  intro x Q hx hQ hV2 hVQ hlogV r₁ r₂ h21 hU hVr
  rw [Xr_offdiag_eq x Q r₁ r₂ h21 hU, abs_mul, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact hb x Q hx hQ r₁ r₂ k h21 (mem_Icc.mp hk).1 hV2 hVQ hVr hlogV
theorem sum_inv_le_of_subset (R : Finset ℕ) (M : ℝ) (hM : 1 ≤ M)
    (hR : ∀ r ∈ R, 1 ≤ r ∧ (r : ℝ) ≤ M) :
    ∑ r ∈ R, (r : ℝ)⁻¹ ≤ 1 + Real.log M := by
  have hsub : R ⊆ Icc 1 ⌊M⌋₊ := fun r hr =>
    mem_Icc.mpr ⟨(hR r hr).1, Nat.le_floor (hR r hr).2⟩
  calc ∑ r ∈ R, (r : ℝ)⁻¹ ≤ ∑ r ∈ Icc 1 ⌊M⌋₊, (r : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 + Real.log ⌊M⌋₊ := sum_inv_Icc_le_log _
    _ ≤ 1 + Real.log M := by
        have h1 : (1 : ℝ) ≤ ⌊M⌋₊ := by
          have : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by simpa using hM)
          exact_mod_cast this
        have := Real.log_le_log (by linarith) (Nat.floor_le (by linarith : (0:ℝ) ≤ M))
        linarith
theorem sum_inv_sub_le (R : Finset ℕ) (r₁ : ℕ) :
    ∑ r₂ ∈ R.filter (· < r₁), ((r₁ - r₂ : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log r₁ := by
  have himg : (R.filter (· < r₁)).image (fun r₂ => r₁ - r₂) ⊆ Icc 1 r₁ := by
    intro j hj
    obtain ⟨r₂, hr₂, rfl⟩ := mem_image.mp hj
    have := (mem_filter.mp hr₂).2
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn (fun r₂ => r₁ - r₂) ↑(R.filter (· < r₁)) := by
    intro a ha b hb hab
    have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2
    simp only at hab; omega
  rw [← sum_image (f := fun j : ℕ => (j : ℝ)⁻¹) hinj]
  calc _ ≤ ∑ j ∈ Icc 1 r₁, (j : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    _ ≤ _ := sum_inv_Icc_le_log _
theorem sum_abs_pairs_le (R : Finset ℕ) (X : ℕ → ℕ → ℝ) (hsym : ∀ a b, X a b = X b a)
    (α β γ M : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hM : 1 ≤ M)
    (hR : ∀ r ∈ R, 1 ≤ r ∧ (r : ℝ) ≤ M)
    (hdiag : ∀ r ∈ R, |X r r| ≤ γ / r)
    (hoff : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₂ < r₁ →
      |X r₁ r₂| ≤ α / r₁ + β / (r₁ * ((r₁ - r₂ : ℕ) : ℝ))) :
    ∑ r₁ ∈ R, ∑ r₂ ∈ R, |X r₁ r₂| ≤
      γ * (1 + Real.log M) + 2 * (α * M + β * (1 + Real.log M) ^ 2) := by
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
  have hsplit : ∀ r₁ ∈ R, ∑ r₂ ∈ R, |X r₁ r₂| =
      ∑ r₂ ∈ R.filter (· < r₁), |X r₁ r₂| + |X r₁ r₁| + ∑ r₂ ∈ R.filter (r₁ < ·), |X r₁ r₂| := by
    intro r₁ hr₁
    rw [← sum_filter_add_sum_filter_not R (· < r₁)]
    have : R.filter (fun r₂ => ¬ r₂ < r₁) = insert r₁ (R.filter (r₁ < ·)) := by
      ext r; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩; rcases Nat.eq_or_lt_of_le (not_lt.mp h2) with h | h
        · left; exact h.symm
        · right; exact ⟨h1, h⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hr₁, lt_irrefl _⟩
        · exact ⟨h1, by omega⟩
    rw [this, sum_insert (by simp)]
    ring
  have hupper : ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (r₁ < ·), |X r₁ r₂| =
      ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (· < r₁), |X r₁ r₂| := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    rw [hsym]
  have hlow : ∑ r₁ ∈ R, ∑ r₂ ∈ R.filter (· < r₁), |X r₁ r₂| ≤ α * M + β * (1 + Real.log M) ^ 2 := by
    have h1 : ∀ r₁ ∈ R, ∑ r₂ ∈ R.filter (· < r₁), |X r₁ r₂| ≤
        α * ((R.filter (· < r₁)).card / r₁) + β / r₁ * (1 + Real.log M) := by
      intro r₁ hr₁
      have hr1 : (1 : ℝ) ≤ r₁ := by exact_mod_cast (hR r₁ hr₁).1
      calc ∑ r₂ ∈ R.filter (· < r₁), |X r₁ r₂|
          ≤ ∑ r₂ ∈ R.filter (· < r₁), (α / r₁ + β / r₁ * ((r₁ - r₂ : ℕ) : ℝ)⁻¹) := by
            apply sum_le_sum; intro r₂ hr₂
            have := hoff r₁ hr₁ r₂ (mem_filter.mp hr₂).1 (mem_filter.mp hr₂).2
            calc |X r₁ r₂| ≤ _ := this
              _ = _ := by rw [div_mul_eq_div_div]; ring
        _ = α * ((R.filter (· < r₁)).card / r₁) +
            β / r₁ * ∑ r₂ ∈ R.filter (· < r₁), ((r₁ - r₂ : ℕ) : ℝ)⁻¹ := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := by
            apply add_le_add le_rfl
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine (sum_inv_sub_le R r₁).trans ?_
            have := Real.log_le_log (by linarith) (hR r₁ hr₁).2
            linarith
    have h2 : ∀ r₁ ∈ R, ((R.filter (· < r₁)).card : ℝ) / r₁ ≤ 1 := by
      intro r₁ hr₁
      have hr1 : (0 : ℝ) < r₁ := by exact_mod_cast (hR r₁ hr₁).1
      rw [div_le_one hr1]
      have : (R.filter (· < r₁)).card ≤ r₁ := by
        calc (R.filter (· < r₁)).card ≤ (range r₁).card :=
              card_le_card (fun r hr => mem_range.mpr (mem_filter.mp hr).2)
          _ = r₁ := card_range r₁
      exact_mod_cast this
    have hcardR : (R.card : ℝ) ≤ M := by
      have hsub : R ⊆ Icc 1 ⌊M⌋₊ := fun r hr =>
        mem_Icc.mpr ⟨(hR r hr).1, Nat.le_floor (hR r hr).2⟩
      have := card_le_card hsub
      simp at this
      calc (R.card : ℝ) ≤ ⌊M⌋₊ := by exact_mod_cast this
        _ ≤ M := Nat.floor_le (by linarith)
    calc _ ≤ ∑ r₁ ∈ R, (α * ((R.filter (· < r₁)).card / r₁) + β / r₁ * (1 + Real.log M)) :=
          sum_le_sum h1
      _ ≤ ∑ r₁ ∈ R, (α * 1 + β * (1 + Real.log M) * (r₁ : ℝ)⁻¹) := by
          apply sum_le_sum; intro r₁ hr₁
          have := mul_le_mul_of_nonneg_left (h2 r₁ hr₁) hα
          have e : β / r₁ * (1 + Real.log M) = β * (1 + Real.log M) * (r₁ : ℝ)⁻¹ := by ring
          linarith
      _ = α * R.card + β * (1 + Real.log M) * ∑ r₁ ∈ R, (r₁ : ℝ)⁻¹ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
      _ ≤ α * M + β * (1 + Real.log M) * (1 + Real.log M) := by
          apply add_le_add (mul_le_mul_of_nonneg_left hcardR hα)
          exact mul_le_mul_of_nonneg_left (sum_inv_le_of_subset R M hM hR) (by positivity)
      _ = _ := by ring
  have hd : ∑ r₁ ∈ R, |X r₁ r₁| ≤ γ * (1 + Real.log M) := by
    calc ∑ r₁ ∈ R, |X r₁ r₁| ≤ ∑ r₁ ∈ R, γ * (r₁ : ℝ)⁻¹ :=
          sum_le_sum fun r hr => (hdiag r hr).trans (by rw [div_eq_mul_inv])
      _ = γ * ∑ r₁ ∈ R, (r₁ : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_inv_le_of_subset R M hM hR) hγ
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, hupper]
  linarith
theorem eventually_big (B : ℝ) (hB : 0 < B) (C : ℝ) : ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    3 ≤ x ∧ 1 ≤ Real.log x ∧ 2 ≤ Real.log x ^ B ∧ C * (Real.log x ^ B) ^ 4 ≤ x := by
  set ε : ℝ := 1 / (8 * B) with hε
  have hε0 : 0 < ε := by positivity
  set c : ℝ := |C| / ε ^ (4 * B) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨max (max 3 (Real.exp (2 ^ (1 / B)) + Real.exp 1)) (c ^ 2 + 1), ?_⟩
  intro x hx
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hx
  have hxe : Real.exp (2 ^ (1 / B)) + Real.exp 1 ≤ x :=
    le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hx
  have hxc : c ^ 2 + 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : 0 < Real.exp (2 ^ (1 / B)) := Real.exp_pos _
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log he1 (by linarith)
  have hL0 : 0 ≤ Real.log x := by linarith
  refine ⟨hx3, hL1, ?_, ?_⟩
  · have h1 : 2 ^ (1 / B) ≤ Real.log x := by
      rw [← Real.log_exp (2 ^ (1 / B))]; exact Real.log_le_log he2 (by linarith)
    calc (2 : ℝ) = (2 ^ (1 / B)) ^ B := by
          rw [← Real.rpow_mul (by norm_num)]; field_simp; simp
      _ ≤ Real.log x ^ B := Real.rpow_le_rpow (by positivity) h1 hB.le
  · have hlog : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hε0
    have h4 : (Real.log x ^ B) ^ 4 = Real.log x ^ (4 * B) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]; ring_nf
    have h5 : Real.log x ^ (4 * B) ≤ (x ^ ε / ε) ^ (4 * B) :=
      Real.rpow_le_rpow hL0 hlog (by positivity)
    have h6 : (x ^ ε / ε) ^ (4 * B) = √x / ε ^ (4 * B) := by
      rw [Real.div_rpow (by positivity) hε0.le, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
      congr 2; rw [hε]; field_simp; ring
    have hsq : c ≤ √x := by
      rw [Real.le_sqrt hc0 hx0.le]; linarith
    have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
    have hsx : √x * √x = x := Real.mul_self_sqrt hx0.le
    calc C * (Real.log x ^ B) ^ 4 ≤ |C| * (Real.log x ^ B) ^ 4 := by
          apply mul_le_mul_of_nonneg_right (le_abs_self C); positivity
      _ ≤ |C| * (√x / ε ^ (4 * B)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
          rw [h4, ← h6]; exact h5
      _ = c * √x := by rw [hc]; ring
      _ ≤ √x * √x := mul_le_mul_of_nonneg_right hsq hs0
      _ = x := hsx
theorem Xr_self_nonneg (x Q : ℝ) (r : ℕ) : 0 ≤ Xr x Q r r := by
  unfold Xr
  apply sum_nonneg; intro m _
  apply sum_nonneg; intro n _
  have : (n : ℝ) * gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r *
      gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r =
      (n : ℝ) * (gT ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n r) ^ 2 := by ring
  rw [this]; positivity
theorem S2_pairs (B A K7 Kd cΔ : ℝ) (hK7 : 0 ≤ K7) (hKd : 0 < Kd) (hcΔ : 0 ≤ cΔ)
    (hoffb : ∀ x Q : ℝ, 2 ≤ x → 1 ≤ Q →
      (2 : ℝ) ≤ ⌊x / Q ^ 2⌋₊ → Q ≤ ⌊x / Q ^ 2⌋₊ →
      Real.log x / 2 ≤ Real.log ⌊x / Q ^ 2⌋₊ → ∀ r₁ r₂ : ℕ, r₂ < r₁ → ⌊Q⌋₊ < r₂ →
      (r₁ : ℝ) ≤ ⌊x / Q ^ 2⌋₊ →
      |Xr x Q r₁ r₂| ≤ |dr ⌊Q⌋₊ r₁| * |dr ⌊Q⌋₊ r₂| *
        ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * (2 * (3 * x / r₁) * (2 * Ebd K7 A Q x (r₁ - r₂) k)))
    (hdiv : ∀ x : ℝ, 2 ≤ x → ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ 3 * (Real.log x ^ B) ^ 2 → (r.divisors.card : ℝ) ≤ Kd * Real.log x)
    (x : ℝ) (hx3 : 3 ≤ x) (hL1 : 1 ≤ Real.log x) (hQ2 : 2 ≤ Real.log x ^ B)
    (hV2 : (2 : ℝ) ≤ ⌊x / (Real.log x ^ B) ^ 2⌋₊)
    (hVM : 3 * (Real.log x ^ B) ^ 2 ≤ ⌊x / (Real.log x ^ B) ^ 2⌋₊)
    (hlogV : Real.log x / 2 ≤ Real.log ⌊x / (Real.log x ^ B) ^ 2⌋₊)
    (hΔ : ∀ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ (Real.log x ^ B) k| ≤ cΔ * Real.log x * (k.divisors.card : ℝ)) :
    ∑ r₁ ∈ Icc 1 ⌊3 * x⌋₊, ∑ r₂ ∈ Icc 1 ⌊3 * x⌋₊, |Xr x (Real.log x ^ B) r₁ r₂| ≤
      (48 * Kd ^ 2 * cΔ ^ 2 * x ^ 3 * Real.log x ^ 7 / Real.log x ^ B) *
          (1 + Real.log (3 * (Real.log x ^ B) ^ 2)) +
        2 * ((48 * Kd ^ 4 * cΔ * K7 * x ^ 2 * Real.log x ^ 7 *
            (Real.log x ^ B * Real.log x ^ 2 + 2 ^ A * (x * Real.log x ^ (-A)))) *
              (3 * (Real.log x ^ B) ^ 2) +
          (48 * Kd ^ 5 * cΔ * K7 * x ^ 3 * Real.log x ^ 9 / Real.log x ^ B) *
            (1 + Real.log (3 * (Real.log x ^ B) ^ 2)) ^ 2) := by
  set L := Real.log x with hLdef
  set Q := L ^ B with hQdef
  set N := ⌊3 * x⌋₊
  set M : ℝ := 3 * Q ^ 2 with hM
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hM1 : 1 ≤ M := by nlinarith
  have hL0 : 0 ≤ L := by linarith
  set R := (Icc 1 N).filter (fun r => ⌊Q⌋₊ < r ∧ (r : ℝ) < M) with hR
  have hRsub : R ⊆ Icc 1 N := filter_subset _ _
  have hVx : ((⌊x / Q ^ 2⌋₊ : ℕ) : ℝ) ≤ x := by
    refine (Nat.floor_le (by positivity)).trans ?_
    have hQs : 1 ≤ Q ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hzero : ∀ r₁ r₂ : ℕ, ¬ (r₁ ∈ R ∧ r₂ ∈ R) → r₁ ∈ Icc 1 N → r₂ ∈ Icc 1 N →
      |Xr x Q r₁ r₂| = 0 := by
    intro r₁ r₂ h h1 h2
    rw [abs_eq_zero]
    apply Xr_eq_zero x Q hx0 hQ0
    intro hc
    exact h ⟨mem_filter.mpr ⟨h1, hc.1.1, hc.1.2⟩, mem_filter.mpr ⟨h2, hc.2.1, hc.2.2⟩⟩
  have hred : ∑ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, |Xr x Q r₁ r₂| =
      ∑ r₁ ∈ R, ∑ r₂ ∈ R, |Xr x Q r₁ r₂| := by
    have inner : ∀ r₁ ∈ Icc 1 N, ∑ r₂ ∈ Icc 1 N, |Xr x Q r₁ r₂| = ∑ r₂ ∈ R, |Xr x Q r₁ r₂| := by
      intro r₁ h1
      symm
      apply sum_subset hRsub
      intro r₂ h2 hn
      exact hzero r₁ r₂ (fun h => hn h.2) h1 h2
    rw [sum_congr rfl inner]
    symm
    apply sum_subset hRsub
    intro r₁ h1 hn
    apply sum_eq_zero; intro r₂ h2
    exact hzero r₁ r₂ (fun h => hn h.1) h1 (hRsub h2)
  rw [hred]
  have hRprop : ∀ r ∈ R, 1 ≤ r ∧ (r : ℝ) ≤ M := by
    intro r hr
    obtain ⟨h1, -, h3⟩ := mem_filter.mp hr
    exact ⟨(mem_Icc.mp h1).1, h3.le⟩
  have hRQ : ∀ r ∈ R, Q < r := by
    intro r hr
    have := (mem_filter.mp hr).2.1
    have : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast this
    push_cast at this
    linarith [Nat.lt_floor_add_one Q]
  have hdR : ∀ r ∈ R, |dr ⌊Q⌋₊ r| ≤ Kd * L := fun r hr =>
    (abs_dr_le _ r).trans (hdiv x (by linarith) r (hRprop r hr).1 (hRprop r hr).2)
  have hD : ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2 ≤ cΔ ^ 2 * (8 * x * L ^ 5) := by
    have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
    have h1 : ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2 ≤
        ∑ k ∈ Icc 1 ⌊x⌋₊, cΔ ^ 2 * L ^ 2 * (k.divisors.card : ℝ) ^ 2 := by
      apply sum_le_sum; intro k hk
      have := hΔ k hk
      have h0 : 0 ≤ |DeltaQ Q k| := abs_nonneg _
      calc DeltaQ Q k ^ 2 = |DeltaQ Q k| ^ 2 := (sq_abs _).symm
        _ ≤ (cΔ * L * (k.divisors.card : ℝ)) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = _ := by ring
    have h2 : ∑ n ∈ Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ) ^ 2 ≤
        ⌊x⌋₊ * (1 + Real.log ⌊x⌋₊) ^ 3 :=
      (sum_sq_divisors_le ⌊x⌋₊).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Hn_nonneg _) (Hn_le _) 3) (by positivity))
    have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have hlN : Real.log ⌊x⌋₊ ≤ L := Real.log_le_log (by exact_mod_cast hN1) hNx
    have hlN0 : 0 ≤ Real.log ⌊x⌋₊ := Real.log_natCast_nonneg _
    have h3 : (⌊x⌋₊ : ℝ) * (1 + Real.log ⌊x⌋₊) ^ 3 ≤ x * (8 * L ^ 3) := by
      apply mul_le_mul hNx _ (by positivity) hx0.le
      calc (1 + Real.log ⌊x⌋₊) ^ 3 ≤ (2 * L) ^ 3 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = 8 * L ^ 3 := by ring
    rw [← mul_sum] at h1
    calc _ ≤ _ := h1
      _ ≤ cΔ ^ 2 * L ^ 2 * (x * (8 * L ^ 3)) := by
          apply mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = _ := by ring
  have hdiag : ∀ r ∈ R, |Xr x Q r r| ≤
      (48 * Kd ^ 2 * cΔ ^ 2 * x ^ 3 * L ^ 7 / Q) / r := by
    intro r hr
    have hr1 := (hRprop r hr).1
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
    have hrx : (r : ℝ) ≤ x := by linarith [(hRprop r hr).2, hVM, hVx]
    rw [abs_of_nonneg (Xr_self_nonneg x Q r)]
    refine (Xr_diag_le x Q (by linarith) r hr1 hrx).trans ?_
    have hd2 : dr ⌊Q⌋₊ r ^ 2 ≤ (Kd * L) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdR r hr) 2
    have hrQ := hRQ r hr
    have hDn : 0 ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    calc dr ⌊Q⌋₊ r ^ 2 * (3 * x / r) * (2 * x / r * ∑ k ∈ Icc 1 ⌊x⌋₊, DeltaQ Q k ^ 2)
        ≤ (Kd * L) ^ 2 * (3 * x / r) * (2 * x / r * (cΔ ^ 2 * (8 * x * L ^ 5))) := by
          gcongr
      _ = 48 * Kd ^ 2 * cΔ ^ 2 * x ^ 3 * L ^ 7 / (r * r) := by field_simp; ring
      _ ≤ 48 * Kd ^ 2 * cΔ ^ 2 * x ^ 3 * L ^ 7 / (Q * r) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hrQ.le hrpos.le
      _ = _ := by field_simp
  have hoff : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₂ < r₁ →
      |Xr x Q r₁ r₂| ≤ (48 * Kd ^ 4 * cΔ * K7 * x ^ 2 * L ^ 7 *
            (Q * L ^ 2 + 2 ^ A * (x * L ^ (-A)))) / r₁ +
          (48 * Kd ^ 5 * cΔ * K7 * x ^ 3 * L ^ 9 / Q) / (r₁ * ((r₁ - r₂ : ℕ) : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h21
    have hr1pos : (0 : ℝ) < r₁ := by exact_mod_cast (hRprop r₁ hr₁).1
    have hδ1 : 1 ≤ r₁ - r₂ := by omega
    have hδpos : (0 : ℝ) < ((r₁ - r₂ : ℕ) : ℝ) := by exact_mod_cast hδ1
    have hVr : (r₁ : ℝ) ≤ ⌊x / Q ^ 2⌋₊ := by linarith [(hRprop r₁ hr₁).2]
    have hb := hoffb x Q (by linarith) hQ1 hV2 (by nlinarith) hlogV r₁ r₂ h21
      (mem_filter.mp hr₂).2.1 hVr
    have hdδ : (((r₁ - r₂).divisors.card : ℕ) : ℝ) ≤ Kd * L :=
      hdiv x (by linarith) _ hδ1 (by
        have : ((r₁ - r₂ : ℕ) : ℝ) ≤ r₁ := by exact_mod_cast Nat.sub_le r₁ r₂
        linarith [(hRprop r₁ hr₁).2])
    have hsumE := sum_absDelta_Ebd_le K7 A Q x cΔ (r₁ - r₂) hK7 hQ1 (by linarith) hcΔ hδ1 hΔ
    have e1 : ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * (2 * (3 * x / r₁) * (2 * Ebd K7 A Q x (r₁ - r₂) k)) =
        12 * x / r₁ * ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K7 A Q x (r₁ - r₂) k := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [e1] at hb
    set dδ := (((r₁ - r₂).divisors.card : ℕ) : ℝ)
    have hdδ0 : 0 ≤ dδ := by positivity
    have hLA : 0 ≤ L ^ (-A) := Real.rpow_nonneg hL0 _
    have hW : ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K7 A Q x (r₁ - r₂) k ≤
        cΔ * L * K7 * (x * ((Kd * L) ^ 2 * (4 * L ^ 2))) *
          (Q * L ^ 2 + 2 ^ A * (x * L ^ (-A)) +
            x * L / (((r₁ - r₂ : ℕ) : ℝ) * Q) * (Kd * L)) := by
      refine hsumE.trans ?_
      have h1L : (1 + L) ^ 2 ≤ 4 * L ^ 2 := by nlinarith
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hx0.le
        apply mul_le_mul (pow_le_pow_left₀ hdδ0 hdδ 2) h1L (by positivity) (by positivity)
      · apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left hdδ (by positivity)
    have hd12 : |dr ⌊Q⌋₊ r₁| * |dr ⌊Q⌋₊ r₂| ≤ (Kd * L) * (Kd * L) :=
      mul_le_mul (hdR r₁ hr₁) (hdR r₂ hr₂) (abs_nonneg _) (by positivity)
    have hW0 : 0 ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| * Ebd K7 A Q x (r₁ - r₂) k :=
      sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Ebd_nonneg hK7 hQ0.le (by linarith) _ _)
    calc |Xr x Q r₁ r₂| ≤ _ := hb
      _ ≤ (Kd * L) * (Kd * L) * (12 * x / r₁ * (cΔ * L * K7 * (x * ((Kd * L) ^ 2 * (4 * L ^ 2))) *
          (Q * L ^ 2 + 2 ^ A * (x * L ^ (-A)) +
            x * L / (((r₁ - r₂ : ℕ) : ℝ) * Q) * (Kd * L)))) := by
          apply mul_le_mul hd12 _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by field_simp; ring
  have := sum_abs_pairs_le R (Xr x Q) (Xr_symm x Q) _ _ _ M
    (by positivity) (by positivity) (by positivity) hM1 hRprop hdiag hoff
  refine this.trans (le_of_eq ?_)
  rw [hM]
theorem final_arith (a b c cM P L Q x ℓ X2 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hP : 0 ≤ P) (hL1 : 1 ≤ L) (hQ2 : 2 ≤ Q) (hx : 16 * Q ^ 4 ≤ x) (hx0 : 0 < x)
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ^ 2 ≤ cM * L) (hX2 : 0 ≤ X2) (hQX : Q ^ 2 * X2 = 1 / Q) :
    a * x ^ 3 * L ^ 7 / Q * ℓ +
        2 * (b * x ^ 2 * L ^ 7 * (Q * L ^ 2 + P * (x * X2)) * (3 * Q ^ 2) +
          c * x ^ 3 * L ^ 9 / Q * ℓ ^ 2) ≤
      (a * cM + 6 * b * (1 + P) + 2 * c * cM) * x ^ 3 * L ^ 10 / Q := by
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < L := by linarith
  have hℓ : ℓ ≤ cM * L := by nlinarith
  have hL8 : L ^ 8 ≤ L ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL9 : L ^ 9 ≤ L ^ 10 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  have hx3 : 0 ≤ x ^ 3 := by positivity
  have t1 : a * x ^ 3 * L ^ 7 / Q * ℓ ≤ a * cM * x ^ 3 * L ^ 10 / Q := by
    calc a * x ^ 3 * L ^ 7 / Q * ℓ ≤ a * x ^ 3 * L ^ 7 / Q * (cM * L) :=
          mul_le_mul_of_nonneg_left hℓ (by positivity)
      _ = a * cM * x ^ 3 * L ^ 8 / Q := by ring
      _ ≤ a * cM * x ^ 3 * L ^ 10 / Q := by
          apply div_le_div_of_nonneg_right _ hQ0.le
          have hcM : 0 ≤ cM := by nlinarith
          exact mul_le_mul_of_nonneg_left hL8 (by positivity)
  have t3 : 2 * (c * x ^ 3 * L ^ 9 / Q * ℓ ^ 2) ≤ 2 * c * cM * x ^ 3 * L ^ 10 / Q := by
    calc 2 * (c * x ^ 3 * L ^ 9 / Q * ℓ ^ 2) ≤ 2 * (c * x ^ 3 * L ^ 9 / Q * (cM * L)) := by
          gcongr
      _ = _ := by ring
  have hQ3 : Q ^ 3 * L ^ 2 ≤ x * L ^ 2 / Q := by
    rw [le_div_iff₀ hQ0]
    have : Q ^ 3 * L ^ 2 * Q = Q ^ 4 * L ^ 2 := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [pow_pos hQ0 4]
  have e2 : b * x ^ 2 * L ^ 7 * (Q * L ^ 2 + P * (x * X2)) * (3 * Q ^ 2) =
      3 * b * x ^ 2 * L ^ 7 * (Q ^ 3 * L ^ 2 + P * x * (Q ^ 2 * X2)) := by ring
  have t2 : 2 * (b * x ^ 2 * L ^ 7 * (Q * L ^ 2 + P * (x * X2)) * (3 * Q ^ 2)) ≤
      6 * b * (1 + P) * x ^ 3 * L ^ 10 / Q := by
    rw [e2, hQX]
    have h1 : Q ^ 3 * L ^ 2 + P * x * (1 / Q) ≤ x * L ^ 2 * (1 + P) / Q := by
      have : P * x * (1 / Q) ≤ P * x * L ^ 2 / Q := by
        rw [mul_one_div]
        apply div_le_div_of_nonneg_right _ hQ0.le
        nlinarith [mul_nonneg hP hx0.le]
      have e : x * L ^ 2 * (1 + P) / Q = x * L ^ 2 / Q + P * x * L ^ 2 / Q := by ring
      rw [e]; linarith
    calc 2 * (3 * b * x ^ 2 * L ^ 7 * (Q ^ 3 * L ^ 2 + P * x * (1 / Q)))
        ≤ 2 * (3 * b * x ^ 2 * L ^ 7 * (x * L ^ 2 * (1 + P) / Q)) := by gcongr
      _ = 6 * b * (1 + P) * x ^ 3 * L ^ 9 / Q := by ring
      _ ≤ 6 * b * (1 + P) * x ^ 3 * L ^ 10 / Q := by
          apply div_le_div_of_nonneg_right _ hQ0.le
          exact mul_le_mul_of_nonneg_left hL9 (by positivity)
  have e : (a * cM + 6 * b * (1 + P) + 2 * c * cM) * x ^ 3 * L ^ 10 / Q =
      a * cM * x ^ 3 * L ^ 10 / Q + 6 * b * (1 + P) * x ^ 3 * L ^ 10 / Q +
        2 * c * cM * x ^ 3 * L ^ 10 / Q := by ring
  rw [e]
  have : 2 * (b * x ^ 2 * L ^ 7 * (Q * L ^ 2 + P * (x * X2)) * (3 * Q ^ 2) +
      c * x ^ 3 * L ^ 9 / Q * ℓ ^ 2) =
      2 * (b * x ^ 2 * L ^ 7 * (Q * L ^ 2 + P * (x * X2)) * (3 * Q ^ 2)) +
        2 * (c * x ^ 3 * L ^ 9 / Q * ℓ ^ 2) := by ring
  rw [this]
  linarith
set_option maxHeartbeats 1000000 in
theorem sigma3_eventually_weighted (hSW : SiegelWalfisz) :
    ∀ B : ℝ, 0 < B → ∃ K X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      Sigma3 x (Real.log x ^ B) ^ 2 ≤ K * x ^ 4 * Real.log x ^ 13 / Real.log x ^ B := by
  intro B hB
  set A : ℝ := 3 * B with hAdef
  have h7 := lemma1_7_of (bound2_4_of hSW)
  obtain ⟨K7, hK7, hoffb⟩ := Xr_off_le h7 A (by positivity)
  obtain ⟨Kd, hKd, hdiv⟩ := card_divisors_le_log B hB
  obtain ⟨K5, hK5⟩ := bound2_5
  set cΔ : ℝ := 4 * B ^ 2 * |K5| + 1 with hcΔdef
  have hcΔ : 0 ≤ cΔ := by positivity
  set cM : ℝ := 18 + 32 * B ^ 2 with hcMdef
  set Ctot : ℝ := (48 * Kd ^ 2 * cΔ ^ 2) * cM + 6 * (48 * Kd ^ 4 * cΔ * K7) * (1 + 2 ^ A) +
    2 * (48 * Kd ^ 5 * cΔ * K7) * cM with hCtot
  obtain ⟨X0, hX0⟩ := eventually_big B hB 16
  refine ⟨36 * Ctot, X0, fun x hx => ?_⟩
  obtain ⟨hx3, hL1, hQ2, hQ4⟩ := hX0 x hx
  set L := Real.log x with hLdef
  set Q := L ^ B with hQdef
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith
  have hL0 : 0 < L := by linarith
  have hQs : 4 ≤ Q ^ 2 := by nlinarith
  have hxQ : 16 * Q ^ 2 ≤ x / Q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hVlow : x / Q ^ 2 - 1 ≤ (⌊x / Q ^ 2⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (x / Q ^ 2); linarith
  have hV2 : (2 : ℝ) ≤ ⌊x / Q ^ 2⌋₊ := by linarith
  have hVM : 3 * Q ^ 2 ≤ ⌊x / Q ^ 2⌋₊ := by linarith
  have hlogV : L / 2 ≤ Real.log ⌊x / Q ^ 2⌋₊ := by
    have h1 : x / (2 * Q ^ 2) ≤ (⌊x / Q ^ 2⌋₊ : ℝ) := by
      have : x / (2 * Q ^ 2) = (x / Q ^ 2) / 2 := by field_simp
      rw [this]; linarith
    have h2 : 2 * Q ^ 2 ≤ √x := by
      rw [Real.le_sqrt (by positivity) hx0.le]; nlinarith
    have hs : 0 < √x := Real.sqrt_pos.mpr hx0
    have h3 : √x ≤ x / (2 * Q ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have : √x * √x = x := Real.mul_self_sqrt hx0.le
      nlinarith
    have := Real.log_le_log hs (h3.trans h1)
    rw [Real.log_sqrt hx0.le] at this
    exact this
  have hΔ : ∀ k ∈ Icc 1 ⌊x⌋₊, |DeltaQ Q k| ≤ cΔ * L * (k.divisors.card : ℝ) := by
    intro k hk
    have hk' := mem_Icc.mp hk
    exact abs_DeltaQ_le B K5 x hB hK5 hL1 hQ2 k hk'.1
      ((Nat.cast_le.mpr hk'.2).trans (Nat.floor_le hx0.le))
  have hS2 := S2_pairs B A K7 Kd cΔ hK7 hKd hcΔ hoffb hdiv x hx3 hL1 hQ2 hV2 hVM hlogV hΔ
  set ℓ : ℝ := 1 + Real.log (3 * Q ^ 2) with hℓdef
  have hlogQ : Real.log Q = B * Real.log L := Real.log_rpow hL0 B
  have hlog3Q : Real.log (3 * Q ^ 2) = Real.log 3 + 2 * (B * Real.log L) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hlogQ]; push_cast; ring
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have hlog30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlL2 : Real.log L ^ 2 ≤ 4 * L := log_sq_le L hL1
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef, hlog3Q]; nlinarith [mul_nonneg hB.le hlL]
  have hℓ2 : ℓ ^ 2 ≤ cM * L := by
    rw [hℓdef, hlog3Q, hcMdef]
    have hu : 1 + (Real.log 3 + 2 * (B * Real.log L)) ≤ 3 + 2 * B * Real.log L := by linarith
    have hu0 : 0 ≤ 1 + (Real.log 3 + 2 * (B * Real.log L)) := by
      nlinarith [mul_nonneg hB.le hlL]
    calc (1 + (Real.log 3 + 2 * (B * Real.log L))) ^ 2 ≤ (3 + 2 * B * Real.log L) ^ 2 :=
          pow_le_pow_left₀ hu0 hu 2
      _ ≤ 2 * 3 ^ 2 + 2 * (2 * B * Real.log L) ^ 2 := by
          nlinarith [sq_nonneg (3 - 2 * B * Real.log L)]
      _ = 18 + 8 * B ^ 2 * Real.log L ^ 2 := by ring
      _ ≤ 18 + 8 * B ^ 2 * (4 * L) := by gcongr
      _ ≤ (18 + 32 * B ^ 2) * L := by nlinarith
  have hQX : Q ^ 2 * L ^ (-A) = 1 / Q := by
    rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0, hAdef,
      one_div, ← Real.rpow_neg hL0.le]
    congr 1; push_cast; ring
  have hfin := final_arith (48 * Kd ^ 2 * cΔ ^ 2) (48 * Kd ^ 4 * cΔ * K7) (48 * Kd ^ 5 * cΔ * K7)
    cM (2 ^ A) L Q x ℓ (L ^ (-A)) (by positivity) (by positivity) (by positivity)
    (by positivity) hL1 hQ2 (by linarith) hx0 hℓ1 hℓ2 (Real.rpow_nonneg hL0.le _) hQX
  have hS2eq := sum_nT_sq_eq x Q
  have hS2le : ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
      (n : ℝ) * T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n ^ 2 ≤ Ctot * x ^ 3 * L ^ 10 / Q := by
    rw [hS2eq]
    refine (sum_le_sum fun r₁ _ => sum_le_sum fun r₂ _ => le_abs_self (Xr x Q r₁ r₂)).trans ?_
    refine hS2.trans ?_
    exact hfin
  have hS20 : 0 ≤ ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊,
      (n : ℝ) * T3 ⌊Q⌋₊ ⌊x / Q ^ 2⌋₊ ⌊3 * x⌋₊ (fm x Q m) n ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hLF := lambda_factor_le x
  have hN1 : 1 ≤ ⌊3 * x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN : (⌊3 * x⌋₊ : ℝ) ≤ 3 * x := Nat.floor_le (by linarith)
  have hlN : Real.log ⌊3 * x⌋₊ ≤ 2 * L := by
    have h1 : Real.log ⌊3 * x⌋₊ ≤ Real.log (x ^ 2) :=
      Real.log_le_log (by exact_mod_cast hN1) (hN.trans (by nlinarith))
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlN0 : 0 ≤ Real.log ⌊3 * x⌋₊ := Real.log_natCast_nonneg _
  have hLF' : ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, Λ n ^ 2 / n ≤ 36 * x * L ^ 3 := by
    refine hLF.trans ?_
    calc (⌊3 * x⌋₊ : ℝ) * (Real.log ⌊3 * x⌋₊ ^ 2 * (1 + Real.log ⌊3 * x⌋₊))
        ≤ (3 * x) * ((2 * L) ^ 2 * (1 + 2 * L)) := by
          apply mul_le_mul hN _ (by positivity) (by positivity)
          apply mul_le_mul (pow_le_pow_left₀ hlN0 hlN 2) (by linarith) (by positivity)
            (by positivity)
      _ ≤ (3 * x) * ((2 * L) ^ 2 * (3 * L)) := by gcongr; linarith
      _ = 36 * x * L ^ 3 := by ring
  have hLF0 : 0 ≤ ∑ m ∈ mRange x, ∑ n ∈ Icc 1 ⌊3 * x⌋₊, Λ n ^ 2 / n :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have hmain := sigma3_sq_le_weighted x Q
  calc Sigma3 x Q ^ 2 ≤ _ := hmain
    _ ≤ (36 * x * L ^ 3) * (Ctot * x ^ 3 * L ^ 10 / Q) :=
        mul_le_mul hLF' hS2le hS20 (by positivity)
    _ = 36 * Ctot * x ^ 4 * L ^ 13 / Q := by ring
theorem boundSigma3_of_siegelWalfisz' (hSW : SiegelWalfisz) : BoundSigma3 :=
  boundSigma3_of_eventually (sigma3_eventually_weighted hSW)
theorem theorem1_of_siegelWalfisz (hSW : SiegelWalfisz) : Theorem1 :=
  theorem1_of_sigma3 (boundSigma3_of_siegelWalfisz' hSW) hSW
end LeanLab.HeathBrown1985
end

-- module LeanLab.ChenExplicit.Bridge
open Finset
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega Classical
noncomputable section
namespace LeanLab.ChenExplicit
def kCount (z y : ℝ) (m : ℕ) : ℕ := #(m.primeFactors.filter fun q : ℕ => z ≤ (q : ℝ) ∧ (q : ℝ) < y)
def IsChenTriple (z y : ℝ) (m : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ z ≤ p₁ ∧ (p₁ : ℝ) < y ∧ y ≤ p₂ ∧
    p₂ ≤ p₃ ∧ m = p₁ * p₂ * p₃
lemma card_big_le_two {y : ℝ} {m : ℕ} (hsq : Squarefree m) (hy : (m : ℝ) < y ^ 3) :
    #(m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) ≤ 2 := by
  by_contra h
  push Not at h
  set B := (m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ))
  have hm0 : m ≠ 0 := hsq.ne_zero
  have hy1 : 1 < y := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    by_contra hc; push Not at hc
    have : y ^ 3 ≤ 1 := by
      rcases le_or_gt 0 y with h0 | h0
      · exact pow_le_one₀ h0 hc
      · nlinarith [sq_nonneg y]
    linarith
  have hdvd : (∏ q ∈ B, q : ℕ) ∣ m := by
    conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  have hle : ((∏ q ∈ B, q : ℕ) : ℝ) ≤ m := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  have hge : y ^ #B ≤ ((∏ q ∈ B, q : ℕ) : ℝ) := by
    push_cast
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by linarith) (fun q hq => (mem_filter.mp hq).2)
  have : y ^ 3 ≤ y ^ #B := pow_le_pow_right₀ hy1.le h
  linarith
theorem chen_weight (z y : ℝ) (m : ℕ) (hm0 : m ≠ 0) (hz : ∀ q ∈ m.primeFactors, z ≤ (q : ℝ))
    (hy : (m : ℝ) < y ^ 3) :
    1 - (kCount z y m : ℝ) / 2 - (if IsChenTriple z y m then 1 else 0) / 2 ≤
      (if Ω m ≤ 2 then 1 else 0) + (if Squarefree m then 0 else 1) := by
  have hj0 : (0 : ℝ) ≤ (if IsChenTriple z y m then 1 else 0) := by split_ifs <;> norm_num
  have hk0 : (0 : ℝ) ≤ kCount z y m := by positivity
  by_cases hsq : Squarefree m
  swap
  · simp only [hsq, ite_false]; split_ifs <;> linarith
  simp only [hsq, ite_true, add_zero]
  by_cases hΩ : Ω m ≤ 2
  · simp only [hΩ, ite_true]; linarith
  simp only [hΩ, ite_false]
  have hωΩ : ω m = Ω m := (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
    hm0).mpr hsq
  have hcard : #m.primeFactors = ω m := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  have h3 : 3 ≤ #m.primeFactors := by omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := m.primeFactors) (fun q : ℕ => (q : ℝ) < y)
  have hbig := card_big_le_two (y := y) hsq hy
  have hbig' : #(m.primeFactors.filter fun q : ℕ => ¬ (q : ℝ) < y) = #(m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) := by
    congr 1; ext q; simp [not_lt]
  have hk : kCount z y m = #(m.primeFactors.filter fun q : ℕ => (q : ℝ) < y) := by
    unfold kCount; congr 1; ext q
    simp only [mem_filter, and_congr_right_iff, and_iff_right_iff_imp]
    intro hq _; exact hz q hq
  rcases Nat.lt_or_ge (kCount z y m) 2 with hk2 | hk2
  swap
  · have : (2 : ℝ) ≤ kCount z y m := by exact_mod_cast hk2
    linarith
  have hk1 : kCount z y m = 1 := by omega
  have hb2 : #(m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) = 2 := by omega
  have htr : IsChenTriple z y m := by
    rw [hk] at hk1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hk1
    obtain ⟨b, c, hbc, hBc⟩ := Finset.card_eq_two.mp hb2
    have haF : a ∈ (m.primeFactors.filter fun q : ℕ => (q : ℝ) < y) := ha ▸ mem_singleton_self a
    have haS : a ∈ m.primeFactors := (mem_filter.mp haF).1
    have hay : (a : ℝ) < y := (mem_filter.mp haF).2
    have hbS : b ∈ (m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) := hBc ▸ by simp
    have hcS : c ∈ (m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) := hBc ▸ by simp
    simp only [mem_filter] at hbS hcS
    have hS : m.primeFactors = insert a {b, c} := by
      have hfe : (m.primeFactors.filter fun q : ℕ => ¬ (q : ℝ) < y) =
          (m.primeFactors.filter fun q : ℕ => y ≤ (q : ℝ)) := by
        ext q; simp [not_lt]
      rw [← Finset.filter_union_filter_not_eq (fun q : ℕ => (q : ℝ) < y) m.primeFactors, ha,
        hfe, hBc]
      rfl
    have hab : a ∉ ({b, c} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton, not_or]
      constructor <;> rintro rfl <;> linarith
    have hm : m = a * (b * c) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq, hS]
      rw [Finset.prod_insert hab, Finset.prod_pair hbc]
    rcases le_total b c with hle | hle
    · exact ⟨a, b, c, Nat.prime_of_mem_primeFactors haS, Nat.prime_of_mem_primeFactors hbS.1,
        Nat.prime_of_mem_primeFactors hcS.1, hz a haS, hay, hbS.2, hle, by rw [hm, mul_assoc]⟩
    · exact ⟨a, c, b, Nat.prime_of_mem_primeFactors haS, Nat.prime_of_mem_primeFactors hcS.1,
        Nat.prime_of_mem_primeFactors hbS.1, hz a haS, hay, hcS.2, hle, by rw [hm]; ring⟩
  simp only [htr, ite_true, hk1]; norm_num
def SiftedBy (N : ℕ) (w : ℝ) (n : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → (r : ℝ) < w → ¬ r ∣ N → ¬ r ∣ n
def idxA (N : ℕ) (z : ℝ) : Finset ℕ :=
  (range N).filter fun p => p.Prime ∧ ¬ p ∣ N ∧ SiftedBy N z (N - p)
def SA (N : ℕ) (z : ℝ) : ℕ := #(idxA N z)
def qSet (N : ℕ) (z y : ℝ) : Finset ℕ :=
  (range ⌈y⌉₊).filter fun q => q.Prime ∧ z ≤ (q : ℝ) ∧ ¬ q ∣ N
def SAq (N : ℕ) (z : ℝ) (q : ℕ) : ℕ := #((idxA N z).filter fun p => q ∣ N - p)
def sumSAq (N : ℕ) (z y : ℝ) : ℕ := ∑ q ∈ qSet N z y, SAq N z q
def InB (N : ℕ) (z y : ℝ) (b : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ z ≤ p₁ ∧ (p₁ : ℝ) < y ∧ y ≤ p₂ ∧ p₂ ≤ p₃ ∧
    p₁ * p₂ * p₃ < N ∧ Nat.Coprime (p₁ * p₂ * p₃) N ∧ b = N - p₁ * p₂ * p₃
def BSet (N : ℕ) (z y : ℝ) : Finset ℕ := (range N).filter (InB N z y)
def SB (N : ℕ) (z y : ℝ) : ℕ := #((BSet N z y).filter (SiftedBy N y))
lemma not_dvd_N_of_dvd_sub {N p q : ℕ} (hp : p.Prime) (hpN : p < N) (hndvd : ¬ p ∣ N)
    (hq : q.Prime) (hqd : q ∣ N - p) : ¬ q ∣ N := by
  intro hqN
  have : q ∣ p := by
    have := Nat.dvd_sub hqN hqd
    rwa [Nat.sub_sub_self hpN.le] at this
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp this
  exact hndvd (hqp ▸ hqN)
lemma mem_idxA {N : ℕ} {z : ℝ} {p : ℕ} :
    p ∈ idxA N z ↔ p < N ∧ p.Prime ∧ ¬ p ∣ N ∧ SiftedBy N z (N - p) := by
  simp [idxA]
lemma factors_ge_of_mem_idxA {N : ℕ} {z : ℝ} {p : ℕ} (h : p ∈ idxA N z) :
    ∀ q ∈ (N - p).primeFactors, z ≤ (q : ℝ) := by
  obtain ⟨hpN, hp, hnd, hs⟩ := mem_idxA.mp h
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  by_contra hlt; push Not at hlt
  exact hs q hqp hlt (not_dvd_N_of_dvd_sub hp hpN hnd hqp hqd) hqd
lemma sumSAq_eq (N : ℕ) (z y : ℝ) :
    sumSAq N z y = ∑ p ∈ idxA N z, kCount z y (N - p) := by
  unfold sumSAq SAq
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.card_filter]
  unfold kCount
  obtain ⟨hpN, hpp, hnd, _⟩ := mem_idxA.mp hp
  congr 1
  ext q
  simp only [qSet, mem_filter, mem_range, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨hqc, hq, hzq, _⟩, hqd⟩
    exact ⟨⟨hq, hqd, by omega⟩, hzq, Nat.lt_ceil.mp hqc⟩
  · rintro ⟨⟨hq, hqd, _⟩, hzq, hqy⟩
    exact ⟨⟨Nat.lt_ceil.mpr hqy, hq, hzq, not_dvd_N_of_dvd_sub hpp hpN hnd hq hqd⟩, hqd⟩
lemma sum_inv_sq_Ico_le (a : ℕ) (ha : 2 ≤ a) (n : ℕ) :
    ∑ m ∈ Ico a (a + n), 1 / ((m : ℝ) * m) ≤ 1 / ((a : ℝ) - 1) - 1 / ((a : ℝ) + n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega)]
    have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have key : 1 / (((a + n : ℕ) : ℝ) * ((a + n : ℕ) : ℝ)) ≤
        1 / ((a : ℝ) + n - 1) - 1 / ((a : ℝ) + (n + 1 : ℕ) - 1) := by
      push_cast
      have hn0 : (0 : ℝ) ≤ n := by positivity
      have h1 : (0 : ℝ) < (a : ℝ) + n - 1 := by linarith
      have h2 : (0 : ℝ) < (a : ℝ) + n := by linarith
      rw [show (a : ℝ) + (n + 1) - 1 = a + n by ring, div_sub_div _ _ h1.ne' h2.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
lemma sum_inv_sq_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ m ∈ Ico a b, 1 / ((m : ℝ) * m) ≤ 1 / ((a : ℝ) - 1) := by
  have hsub : Ico a b ⊆ Ico a (a + b) := Finset.Ico_subset_Ico_right (by omega)
  have h := sum_inv_sq_Ico_le a ha b
  have h0 : 0 ≤ 1 / ((a : ℝ) + b - 1) := by
    have : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have : (0 : ℝ) ≤ b := by positivity
    apply div_nonneg zero_le_one; linarith
  calc ∑ m ∈ Ico a b, 1 / ((m : ℝ) * m) ≤ ∑ m ∈ Ico a (a + b), 1 / ((m : ℝ) * m) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by linarith
lemma card_nonsqf_le (N : ℕ) (z : ℝ) (hz : 2 ≤ z) :
    (#((idxA N z).filter fun p => ¬ Squarefree (N - p)) : ℝ) ≤ 2 * N / z := by
  set a := ⌈z⌉₊ with ha
  have haz : z ≤ a := Nat.le_ceil z
  have ha2 : 2 ≤ a := by
    have : (2 : ℝ) ≤ a := le_trans hz haz
    exact_mod_cast this
  set Qs := (Ico a (N + 1)).filter Nat.Prime
  set T := Qs.biUnion fun q => (Ioc 0 N).filter fun n => q * q ∣ n
  have hmaps : ∀ p ∈ (idxA N z).filter (fun p => ¬ Squarefree (N - p)), N - p ∈ T := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpA, hsq⟩ := hp
    have hpN := (mem_idxA.mp hpA).1
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨q, hq, hqq⟩ := hsq
    have hn0 : N - p ≠ 0 := by omega
    have hqd : q ∣ N - p := Dvd.dvd.trans (Dvd.intro q rfl) hqq
    have hzq := factors_ge_of_mem_idxA hpA q (Nat.mem_primeFactors.mpr ⟨hq, hqd, hn0⟩)
    have hqle : q * q ≤ N - p := Nat.le_of_dvd (by omega) hqq
    have hq1 : q ≤ q * q := Nat.le_mul_self q
    simp only [T, Qs, mem_biUnion, mem_filter, mem_Ico, mem_Ioc]
    exact ⟨q, ⟨⟨Nat.ceil_le.mpr hzq, by omega⟩, hq⟩, ⟨by omega, by omega⟩, hqq⟩
  have hinj : Set.InjOn (fun p => N - p) ((idxA N z).filter (fun p => ¬ Squarefree (N - p))) := by
    intro p₁ h₁ p₂ h₂ he
    have := (mem_idxA.mp (mem_filter.mp h₁).1).1
    have := (mem_idxA.mp (mem_filter.mp h₂).1).1
    simp only at he; omega
  have hcard1 : #((idxA N z).filter fun p => ¬ Squarefree (N - p)) ≤ #T := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (fun n hn => by
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      exact hmaps p hp)
  have hcard2 : #T ≤ ∑ q ∈ Qs, N / (q * q) := by
    refine (Finset.card_biUnion_le).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun q _ => ?_
    exact Nat.Ioc_filter_dvd_card_eq_div N (q * q)
  have hz1 : (0 : ℝ) < z - 1 := by linarith
  have hz0 : (0 : ℝ) < z := by linarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  calc (#((idxA N z).filter fun p => ¬ Squarefree (N - p)) : ℝ)
      ≤ ((∑ q ∈ Qs, N / (q * q) : ℕ) : ℝ) := by exact_mod_cast hcard1.trans hcard2
    _ ≤ ∑ q ∈ Qs, (N : ℝ) * (1 / ((q : ℝ) * q)) := by
        push_cast
        refine Finset.sum_le_sum fun q _ => ?_
        rw [mul_one_div]
        exact_mod_cast Nat.cast_div_le
    _ ≤ ∑ q ∈ Ico a (N + 1), (N : ℝ) * (1 / ((q : ℝ) * q)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (N : ℝ) * ∑ q ∈ Ico a (N + 1), 1 / ((q : ℝ) * q) := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * (1 / ((a : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le a (N + 1) ha2) hN0
    _ ≤ (N : ℝ) * (1 / (z - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hN0
        exact one_div_le_one_div_of_le hz1 (by linarith)
    _ ≤ 2 * N / z := by
        rw [mul_one_div, div_le_div_iff₀ hz1 hz0]
        nlinarith
lemma card_triple_lt (N : ℕ) (z y : ℝ) (hy : 0 < y) :
    (#((idxA N z).filter fun p => IsChenTriple z y (N - p)) : ℝ) < SB N z y + y := by
  have hsub : (idxA N z).filter (fun p => IsChenTriple z y (N - p)) ⊆
      ((BSet N z y).filter (SiftedBy N y)) ∪ (range ⌈y⌉₊).filter Nat.Prime := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpA, p₁, p₂, p₃, h1, h2, h3, hz1, hy1, hy2, h23, he⟩ := hp
    obtain ⟨hpN, hpp, hnd, _⟩ := mem_idxA.mp hpA
    rw [mem_union]
    by_cases hpy : (p : ℝ) < y
    · right; simp only [mem_filter, mem_range]; exact ⟨Nat.lt_ceil.mpr hpy, hpp⟩
    left
    push Not at hpy
    have hpos : 0 < p := hpp.pos
    simp only [BSet, mem_filter, mem_range]
    refine ⟨⟨hpN, p₁, p₂, p₃, h1, h2, h3, hz1, hy1, hy2, h23, by omega, ?_, by omega⟩, ?_⟩
    · rw [← he]
      exact Nat.coprime_of_dvd fun k hk hk1 hk2 =>
        not_dvd_N_of_dvd_sub hpp hpN hnd hk hk1 hk2
    · intro r hr hry _ hrp
      have := (Nat.prime_dvd_prime_iff_eq hr hpp).mp hrp
      subst this; linarith
  have hprimes : (#((range ⌈y⌉₊).filter Nat.Prime) : ℝ) < y := by
    have hs : (range ⌈y⌉₊).filter Nat.Prime ⊆ (range ⌈y⌉₊).erase 0 := by
      intro p hp
      rw [mem_filter] at hp
      exact mem_erase.mpr ⟨hp.2.ne_zero, hp.1⟩
    have hc := Finset.card_le_card hs
    rcases Nat.eq_zero_or_pos ⌈y⌉₊ with h0 | h0
    · rw [h0]; simpa using hy
    rw [Finset.card_erase_of_mem (by simp [h0]), card_range] at hc
    have hlt := Nat.ceil_lt_add_one hy.le
    have : ((#((range ⌈y⌉₊).filter Nat.Prime) : ℕ) : ℝ) ≤ ((⌈y⌉₊ - 1 : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  have := Finset.card_le_card hsub
  have h2 := (this.trans (Finset.card_union_le _ _))
  have h3 : (#((idxA N z).filter fun p => IsChenTriple z y (N - p)) : ℝ) ≤
      (SB N z y : ℝ) + #((range ⌈y⌉₊).filter Nat.Prime) := by
    unfold SB; exact_mod_cast h2
  linarith
lemma card_omega_le_chenCount (N : ℕ) (z : ℝ) :
    #((idxA N z).filter fun p => Ω (N - p) ≤ 2) ≤ chenCount N := by
  unfold chenCount
  apply Finset.card_le_card
  intro p hp
  simp only [mem_filter, mem_range] at hp ⊢
  obtain ⟨hpA, hΩ⟩ := hp
  obtain ⟨hpN, hpp, _, _⟩ := mem_idxA.mp hpA
  exact ⟨hpN, hpp, by omega, hΩ⟩
theorem chen_inequality (N : ℕ) (z y : ℝ) (hz : 2 ≤ z) (hy : 0 < y) (hNy : (N : ℝ) ≤ y ^ 3) :
    (SA N z : ℝ) - (sumSAq N z y : ℝ) / 2 - (SB N z y : ℝ) / 2 - 2 * N / z - y <
      chenCount N := by
  set I := idxA N z
  have hpt : ∀ p ∈ I, 1 - (kCount z y (N - p) : ℝ) / 2 -
      (if IsChenTriple z y (N - p) then 1 else 0) / 2 ≤
      (if Ω (N - p) ≤ 2 then 1 else 0) + (if Squarefree (N - p) then 0 else 1) := by
    intro p hp
    have hpN := (mem_idxA.mp hp).1
    have hp0 := (mem_idxA.mp hp).2.1.pos
    apply chen_weight z y (N - p) (by omega) (factors_ge_of_mem_idxA hp)
    have : ((N - p : ℕ) : ℝ) < N := by exact_mod_cast (show N - p < N by omega)
    linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Finset.sum_div] at hsum
  have e1 : ∑ p ∈ I, (if Ω (N - p) ≤ 2 then (1 : ℝ) else 0) =
      #(I.filter fun p => Ω (N - p) ≤ 2) := Finset.sum_boole _ _
  have e2 : ∑ p ∈ I, (if Squarefree (N - p) then (0 : ℝ) else 1) =
      #(I.filter fun p => ¬ Squarefree (N - p)) := by
    rw [← Finset.sum_boole]; refine Finset.sum_congr rfl fun p _ => ?_; split_ifs <;> simp_all
  have e3 : ∑ p ∈ I, (if IsChenTriple z y (N - p) then (1 : ℝ) else 0) =
      #(I.filter fun p => IsChenTriple z y (N - p)) := Finset.sum_boole _ _
  have e4 : ∑ p ∈ I, (kCount z y (N - p) : ℝ) = sumSAq N z y := by
    rw [sumSAq_eq]; push_cast; rfl
  rw [e1, e2, e3, e4] at hsum
  have h1 : (#(I.filter fun p => Ω (N - p) ≤ 2) : ℝ) ≤ chenCount N := by
    exact_mod_cast card_omega_le_chenCount N z
  have h2 := card_nonsqf_le N z hz
  have h3 := card_triple_lt N z y hy
  have hSA : (SA N z : ℝ) = #I := rfl
  rw [hSA]
  linarith
lemma rpow_256_eighth : (256 : ℝ) ^ ((1 : ℝ) / 8) = 2 := by
  rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num
theorem lemma37 (N : ℕ) (hN : 256 ≤ N) :
    (SA N ((N : ℝ) ^ ((1 : ℝ) / 8)) : ℝ)
      - (sumSAq N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
      - (SB N ((N : ℝ) ^ ((1 : ℝ) / 8)) ((N : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / 2
      - 2 * (N : ℝ) ^ ((7 : ℝ) / 8) - (N : ℝ) ^ ((1 : ℝ) / 3) < chenCount N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hz : 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [← rpow_256_eighth]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN) (by norm_num)
  have hy : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN0 _
  have hy3 : (N : ℝ) ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have h78 : 2 * (N : ℝ) ^ ((7 : ℝ) / 8) = 2 * N / (N : ℝ) ^ ((1 : ℝ) / 8) := by
    rw [show (7 : ℝ) / 8 = 1 - 1 / 8 by norm_num, Real.rpow_sub hN0, Real.rpow_one, mul_div_assoc]
  rw [h78]
  exact chen_inequality N _ _ hz hy hy3
end LeanLab.ChenExplicit
end

-- module LeanLab.ChenExplicit.Assembly
open Finset Real
open scoped ArithmeticFunction.Omega ArithmeticFunction.omega
noncomputable section
namespace LeanLab.ChenExplicit
lemma tsum_inv_sub_one_sq_le :
    ∑' n : ℕ, 1 / ((n : ℝ) - 1) ^ 2 ≤ 3 := by
  have hs := summable_inv_sub_one_sq
  rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
  have hz := hasSum_zeta_two
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hz
    simpa using this
  have h2 : ∑' n : ℕ, (1 : ℝ) / (((n + 1 + 1 : ℕ) : ℝ) - 1) ^ 2 = π ^ 2 / 6 := by
    rw [← h1.tsum_eq]; congr 1; ext n; push_cast; ring_nf
  simp only [Nat.cast_zero, Nat.cast_one, zero_add] at h2 ⊢
  rw [h2]
  have := pi_lt_d2
  have := pi_pos
  norm_num
  nlinarith
theorem twinC_ge : exp (-6) ≤ twinC := by
  set f : {p : ℕ // p.Prime ∧ 2 < p} → ℝ := fun p => 1 - 1 / ((p : ℝ) - 1) ^ 2 with hf
  set x : {p : ℕ // p.Prime ∧ 2 < p} → ℝ := fun p => 1 / ((p : ℝ) - 1) ^ 2 with hx
  have hge : ∀ p : {p : ℕ // p.Prime ∧ 2 < p}, (2 : ℝ) ≤ (p : ℝ) - 1 := by
    intro p
    have : (3 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.2.2
    linarith
  have hx4 : ∀ p, x p ≤ 1 / 4 := by
    intro p
    have h2 := hge p
    simp only [hx]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hx0 : ∀ p, 0 ≤ x p := fun p => by simp only [hx]; positivity
  have hpos : ∀ p, 0 < f p := by
    intro p; have := hx4 p; simp only [hf]; simp only [hx] at this; linarith
  have hs : Summable x := summable_inv_sub_one_sq.subtype _
  have hlog : Summable (fun p => Real.log (f p)) := by
    have := Real.summable_log_one_add_of_summable hs.neg
    refine this.congr fun p => ?_
    simp only [hf, hx]; ring_nf
  have hpt : ∀ p, -2 * x p ≤ Real.log (f p) := by
    intro p
    have h1 := Real.one_sub_inv_le_log_of_pos (hpos p)
    have hxp := hx4 p
    have hx0p := hx0 p
    have hfp : f p = 1 - x p := rfl
    rw [hfp] at h1 ⊢
    have h3 : (1 - x p)⁻¹ ≤ 1 + 2 * x p := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have hsum1 : ∑' p, -2 * x p ≤ ∑' p, Real.log (f p) :=
    Summable.tsum_le_tsum hpt (hs.mul_left (-2)) hlog
  rw [tsum_mul_left] at hsum1
  have hsub : ∑' p, x p ≤ ∑' n : ℕ, 1 / ((n : ℝ) - 1) ^ 2 :=
    Summable.tsum_subtype_le (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) {p | p.Prime ∧ 2 < p}
      (fun n => by positivity) summable_inv_sub_one_sq
  have h3 := tsum_inv_sub_one_sq_le
  have hT : twinC = exp (∑' p, Real.log (f p)) := by
    rw [Real.rexp_tsum_eq_tprod hpos hlog]; rfl
  rw [hT]
  exact exp_le_exp.mpr (by linarith)
theorem U_ge (N : ℕ) : (1 : ℝ) / 1000 ≤ U N := by
  unfold U
  have h1 := one_le_oddFactor N
  have h2 := twinC_ge
  have hγ := eulerMascheroniConstant_lt_two_thirds
  have h3 : exp (-1) ≤ exp (-eulerMascheroniConstant) := exp_le_exp.mpr (by linarith)
  have h7 : exp 7 ≤ 2000 := by
    have := exp_one_lt_d9
    have e : exp 7 = exp 1 ^ 7 := by rw [exp_one_pow]; norm_num
    rw [e]
    calc exp 1 ^ 7 ≤ (2.7182818286 : ℝ) ^ 7 := pow_le_pow_left₀ (exp_pos 1).le this.le 7
      _ ≤ 2000 := by norm_num
  have h4 : (1 : ℝ) / 1000 ≤ 2 * exp (-1) * exp (-6) := by
    rw [mul_assoc, ← exp_add]
    have : exp (-1 + -6) = (exp 7)⁻¹ := by rw [← exp_neg]; norm_num
    rw [this]
    have := exp_pos 7
    rw [show 2 * (exp 7)⁻¹ = 2 / exp 7 by ring, le_div_iff₀ this]
    linarith
  calc (1 : ℝ) / 1000 ≤ 2 * exp (-1) * exp (-6) * 1 := by linarith
    _ ≤ _ := by
      apply mul_le_mul _ h1 zero_le_one (by have := twinC_pos; positivity)
      apply mul_le_mul _ h2 (by positivity) (by positivity)
      linarith
lemma exp_32_7_gt : (6 * 10 ^ 13 : ℝ) ≤ exp (327 / 10) := by
  have := exp_one_gt_d9
  have e : exp 32 = exp 1 ^ 32 := by rw [exp_one_pow]; norm_num
  have h1 : exp 32 ≤ exp (327 / 10) := exp_le_exp.mpr (by norm_num)
  have h2 : (2.7182818283 : ℝ) ^ 32 ≤ exp 1 ^ 32 := pow_le_pow_left₀ (by norm_num) this.le 32
  have h3 : (6 * 10 ^ 13 : ℝ) ≤ (2.7182818283 : ℝ) ^ 32 := by norm_num
  linarith
lemma big_exp (L : ℝ) (hL : exp (327 / 10) ≤ L) : 3 * 10 ^ 15 * L ^ 2 ≤ exp (L / 8) := by
  have hL6 := exp_32_7_gt
  have hL0 : 0 ≤ L / 8 := by linarith
  have h := Real.pow_div_factorial_le_exp (L / 8) hL0 4
  have hf : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h
  have hL2 : (36 * 10 ^ 26 : ℝ) ≤ L ^ 2 := by nlinarith
  have : 3 * 10 ^ 15 * L ^ 2 ≤ (L / 8) ^ 4 / 24 := by
    have : (L / 8) ^ 4 / 24 = L ^ 2 * L ^ 2 / 98304 := by ring
    rw [this, le_div_iff₀ (by norm_num)]
    nlinarith [sq_nonneg L]
  linarith
abbrev zN (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 8)
abbrev yN (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
abbrev mainTerm (N : ℕ) : ℝ := U N * N / Real.log N ^ 2
def Thm44Bound (cA : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, Even N → exp (exp (327 / 10)) < N → cA N * mainTerm N < SA N (zN N)
def Thm50Bound (cQ : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, Even N → exp (exp (327 / 10)) < N → (sumSAq N (zN N) (yN N) : ℝ) < cQ N * mainTerm N
def Thm51Bound (cB : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, Even N → exp (exp (327 / 10)) < N → (SB N (zN N) (yN N) : ℝ) < cB N * mainTerm N
def Section9Margin (cA cQ cB : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, Even N → exp (exp (327 / 10)) < N →
    2 / 10000 + 1 / 10 ^ 12 ≤ cA N - cQ N / 2 - cB N / 2
theorem BJS3_of_sieveBounds (cA cQ cB : ℕ → ℝ) (hA : Thm44Bound cA) (hQ : Thm50Bound cQ)
    (hB : Thm51Bound cB) (hm : Section9Margin cA cQ cB) : BJS3 := by
  intro N hEven hN
  have hpos : (0 : ℝ) < N := lt_trans (exp_pos _) hN
  set L := Real.log N with hLdef
  have hL : exp (327 / 10) < L := (Real.lt_log_iff_exp_lt hpos).mpr hN
  have hL6 := exp_32_7_gt
  have hL0 : 0 < L := by linarith
  have hNe : (N : ℝ) = exp L := (exp_log hpos).symm
  have hz : zN N = exp (L / 8) := by
    simp only [zN]; rw [rpow_def_of_pos hpos, ← hLdef]; ring_nf
  have hy : yN N = exp (L / 3) := by
    simp only [yN]; rw [rpow_def_of_pos hpos, ← hLdef]; ring_nf
  have hz2 : 2 ≤ zN N := by
    rw [hz]; have := add_one_le_exp (L / 8); linarith
  have hy0 : 0 < yN N := by rw [hy]; exact exp_pos _
  have hy3 : (N : ℝ) ≤ yN N ^ 3 := by
    rw [hy, ← exp_nat_mul, hNe]; apply exp_le_exp.mpr; push_cast; linarith
  have hchen := chen_inequality N (zN N) (yN N) hz2 hy0 hy3
  have h1 := hA N hEven hN
  have h2 := hQ N hEven hN
  have h3 := hB N hEven hN
  have hmN := hm N hEven hN
  have hU := U_ge N
  have hL2 : 0 < L ^ 2 := by positivity
  have hM0 : 0 < mainTerm N := by
    have := U_pos N
    simp only [mainTerm]; positivity
  have hE : 2 * (N : ℝ) / zN N + yN N ≤ 1 / 10 ^ 12 * mainTerm N := by
    have hbig := big_exp L hL.le
    have e1 : 2 * (N : ℝ) / zN N = 2 * exp (7 * L / 8) := by
      rw [hz, hNe, mul_div_assoc, ← exp_sub]; ring_nf
    have e2 : yN N ≤ exp (7 * L / 8) := by rw [hy]; exact exp_le_exp.mpr (by linarith)
    have e3 : exp L = exp (7 * L / 8) * exp (L / 8) := by rw [← exp_add]; ring_nf
    have hM : 1 / 1000 * exp L / L ^ 2 ≤ mainTerm N := by
      simp only [mainTerm]; rw [← hLdef, ← hNe]
      apply div_le_div_of_nonneg_right _ hL2.le
      rw [hNe]; exact mul_le_mul_of_nonneg_right hU (exp_pos _).le
    have h7 := exp_pos (7 * L / 8)
    have : 3 * exp (7 * L / 8) ≤ 1 / 10 ^ 12 * (1 / 1000 * exp L / L ^ 2) := by
      rw [e3, show 1 / 10 ^ 12 * (1 / 1000 * (exp (7 * L / 8) * exp (L / 8)) / L ^ 2) =
        exp (7 * L / 8) * exp (L / 8) / (10 ^ 15 * L ^ 2) by ring, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hbig h7.le]
    linarith
  have hfin := mul_le_mul_of_nonneg_right hmN hM0.le
  have hgoal : (2 / 10000 : ℝ) * U N * N / Real.log N ^ 2 = 2 / 10000 * mainTerm N := by
    simp only [mainTerm]; ring
  rw [hgoal]
  nlinarith
end LeanLab.ChenExplicit
end

-- module LeanLab.ExceptionalSet.Statements
namespace LeanLab.ExceptionalSet
open Real Filter Topology
open scoped Classical
noncomputable def E (X : ℕ) : ℕ :=
  ((Finset.Icc 4 X).filter (fun n => Even n ∧ ¬ IsGoldbachSum n)).card
theorem E_le (X : ℕ) : E X ≤ X := by
  unfold E
  refine (Finset.card_filter_le _ _).trans ?_
  simp only [Nat.card_Icc]; omega
theorem E_eq_zero_of_upTo {N : ℕ} (h : EvenGoldbachUpTo N) (X : ℕ) (hX : X ≤ N) : E X = 0 := by
  unfold E
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn ⟨he, hng⟩
  simp only [Finset.mem_Icc] at hn
  exact hng (h n he hn.1 (hn.2.trans hX))
theorem binaryGoldbach_iff : BinaryGoldbach ↔ ∀ X, E X = 0 := by
  constructor
  · intro h X
    exact E_eq_zero_of_upTo (N := X) (fun n he h4 _ => h n he h4) X le_rfl
  · intro h n he h4
    by_contra hng
    have : 0 < E n := by
      unfold E
      apply Finset.card_pos.mpr
      exact ⟨n, by simp [Finset.mem_Icc, h4, he, hng]⟩
    rw [h n] at this; exact lt_irrefl 0 this
def DensityZero : Prop := Tendsto (fun X : ℕ => (E X : ℝ) / X) atTop (𝓝 0)
def LogPowerSaving : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ X : ℕ, 2 ≤ X → (E X : ℝ) ≤ C * X / Real.log X ^ A
def PowerBound (θ : ℝ) : Prop := ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X → (E X : ℝ) ≤ C * (X : ℝ) ^ θ
def PowerSaving : Prop := ∃ δ : ℝ, 0 < δ ∧ PowerBound (1 - δ)
def EventuallyBelow (θ : ℝ) : Prop := ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → (E X : ℝ) < (X : ℝ) ^ θ
def vanDerCorput_stmt : Prop := DensityZero
def chudakov_stmt : Prop := DensityZero
def vanDerCorput_chudakov_strong_stmt : Prop := LogPowerSaving
def estermann_stmt : Prop := LogPowerSaving
theorem powerBound_mono {θ θ' : ℝ} (hθ : θ ≤ θ') (h : PowerBound θ) : PowerBound θ' := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  calc (E X : ℝ) ≤ C * (X : ℝ) ^ θ := hC X hX
    _ ≤ max C 0 * (X : ℝ) ^ θ := by
        gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (X : ℝ) ^ θ' :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hθ) (le_max_right _ _)
theorem powerBound_of_eventuallyBelow {θ : ℝ} (hθ : 0 ≤ θ) (h : EventuallyBelow θ) :
    PowerBound θ := by
  obtain ⟨X0, hX0⟩ := h
  refine ⟨X0 + 1, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hpow : (1 : ℝ) ≤ (X : ℝ) ^ θ := Real.one_le_rpow hX1 hθ
  rcases Nat.lt_or_ge X X0 with hlt | hge
  · have hE : (E X : ℝ) ≤ X := by exact_mod_cast E_le X
    have : (X : ℝ) ≤ X0 := by exact_mod_cast hlt.le
    nlinarith
  · have := hX0 X hge
    nlinarith
theorem eventuallyBelow_of_powerBound {θ θ' : ℝ} (hθ : θ < θ') (h : PowerBound θ) :
    EventuallyBelow θ' := by
  obtain ⟨C, hC⟩ := h
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (θ' - θ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨X0, hX0⟩ := (ht.eventually_gt_atTop (max C 0)).exists_forall_of_atTop
  refine ⟨max X0 1, fun X hX => ?_⟩
  have hX1 : (1 : ℕ) ≤ X := le_of_max_le_right hX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hbig := hX0 X (le_of_max_le_left hX)
  have hpos : (0 : ℝ) < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hXpos θ
  calc (E X : ℝ) ≤ C * (X : ℝ) ^ θ := hC X hX1
    _ ≤ max C 0 * (X : ℝ) ^ θ := by gcongr; exact le_max_left _ _
    _ < (X : ℝ) ^ (θ' - θ) * (X : ℝ) ^ θ := by gcongr
    _ = (X : ℝ) ^ θ' := by rw [← Real.rpow_add hXpos]; ring_nf
theorem logPowerSaving_of_powerBound {θ : ℝ} (hθ : θ < 1) (h : PowerBound θ) :
    LogPowerSaving := by
  obtain ⟨C, hC⟩ := h
  intro A hA
  set ε : ℝ := (1 - θ) / A with hε
  have hεpos : 0 < ε := div_pos (by linarith) hA
  refine ⟨max C 0 * (1 / ε ^ A), fun X hX => ?_⟩
  have hX1 : (1 : ℕ) ≤ X := by omega
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hlogpos A
  have hlog : Real.log X ≤ (X : ℝ) ^ ε / ε := Real.log_le_rpow_div hXpos.le hεpos
  have hkey : Real.log X ^ A ≤ (X : ℝ) ^ (1 - θ) / ε ^ A := by
    calc Real.log X ^ A ≤ ((X : ℝ) ^ ε / ε) ^ A :=
          Real.rpow_le_rpow hlogpos.le hlog hA.le
      _ = (X : ℝ) ^ (1 - θ) / ε ^ A := by
          rw [Real.div_rpow (Real.rpow_nonneg hXpos.le _) hεpos.le, ← Real.rpow_mul hXpos.le]
          congr 2
          rw [hε]; field_simp
  have hEX := hC X hX1
  have hC0 : (E X : ℝ) ≤ max C 0 * (X : ℝ) ^ θ :=
    hEX.trans (by gcongr; exact le_max_left _ _)
  rw [le_div_iff₀ hlogA]
  have hM : 0 ≤ max C 0 := le_max_right _ _
  have hθpos : 0 < (X : ℝ) ^ θ := Real.rpow_pos_of_pos hXpos θ
  calc (E X : ℝ) * Real.log X ^ A ≤ max C 0 * (X : ℝ) ^ θ * ((X : ℝ) ^ (1 - θ) / ε ^ A) := by
        apply mul_le_mul hC0 hkey hlogA.le (by positivity)
    _ = max C 0 * (1 / ε ^ A) * ((X : ℝ) ^ θ * (X : ℝ) ^ (1 - θ)) := by ring
    _ = max C 0 * (1 / ε ^ A) * X := by
        rw [← Real.rpow_add hXpos]; norm_num
theorem densityZero_of_logPowerSaving (h : LogPowerSaving) : DensityZero := by
  obtain ⟨C, hC⟩ := h 1 one_pos
  have hlog : Tendsto (fun X : ℕ => C / Real.log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog ?_ ?_
  · exact Eventually.of_forall fun X => by positivity
  · filter_upwards [eventually_ge_atTop 2] with X hX
    have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
    have hXpos : (0 : ℝ) < X := by linarith
    have hlogpos : 0 < Real.log X := Real.log_pos (by linarith)
    have := hC X hX
    rw [Real.rpow_one] at this
    rw [div_le_div_iff₀ hXpos hlogpos]
    calc (E X : ℝ) * Real.log X ≤ (C * X / Real.log X) * Real.log X := by gcongr
      _ = C * X := by field_simp
theorem pintz_of_zhao (h : PowerBound (7 / 10)) : EventuallyBelow 0.72 :=
  eventuallyBelow_of_powerBound (by norm_num) h
theorem lu_of_pintz (h : EventuallyBelow 0.72) : PowerBound 0.879 :=
  powerBound_mono (by norm_num) (powerBound_of_eventuallyBelow (by norm_num) h)
theorem li_of_lu (h : PowerBound 0.879) : PowerBound 0.914 := powerBound_mono (by norm_num) h
theorem montgomeryVaughan_of_li (h : PowerBound 0.914) : PowerSaving :=
  ⟨0.086, by norm_num, by convert h using 1; norm_num⟩
theorem montgomeryVaughan_of_lu (h : PowerBound 0.879) : PowerSaving :=
  ⟨0.121, by norm_num, by convert h using 1; norm_num⟩
theorem estermann_of_montgomeryVaughan (h : PowerSaving) : LogPowerSaving := by
  obtain ⟨δ, hδ, hb⟩ := h
  exact logPowerSaving_of_powerBound (by linarith) hb
theorem densityZero_of_estermann (h : LogPowerSaving) : DensityZero :=
  densityZero_of_logPowerSaving h
theorem vanDerCorput_of_strong (h : LogPowerSaving) : DensityZero :=
  densityZero_of_logPowerSaving h
theorem all_of_zhao (h : PowerBound (7 / 10)) :
    EventuallyBelow 0.72 ∧ PowerBound 0.879 ∧ PowerSaving ∧ LogPowerSaving ∧ DensityZero := by
  have h1 := pintz_of_zhao h
  have h2 := lu_of_pintz h1
  have h3 := montgomeryVaughan_of_lu h2
  have h4 := estermann_of_montgomeryVaughan h3
  exact ⟨h1, h2, h3, h4, densityZero_of_estermann h4⟩
theorem zhao_of_binaryGoldbach (h : BinaryGoldbach) : PowerBound (7 / 10) :=
  ⟨0, fun X _ => by simp [binaryGoldbach_iff.mp h X]⟩
end LeanLab.ExceptionalSet

-- module LeanLab.HeathBrown1985.Bridge
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
theorem moebius_identity {q d : ℕ} (hd : d ∣ q) :
    (μ q : ℝ) ^ 2 * (μ d : ℝ) = (μ q : ℝ) * (μ (q / d) : ℝ) := by
  by_cases hq : μ q = 0
  · simp [hq]
  · have hsq : Squarefree q := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hq
    obtain ⟨e, rfl⟩ := hd
    have hq0 : 0 < d * e := Nat.pos_of_ne_zero (Squarefree.ne_zero hsq)
    have hd0 : 0 < d := Nat.pos_of_mul_pos_right hq0
    have he : d * e / d = e := Nat.mul_div_cancel_left e hd0
    rw [he]
    have hcop : d.Coprime e := Nat.coprime_of_squarefree_mul hsq
    have hmul : μ (d * e) = μ d * μ e :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    have hsd : Squarefree d := Squarefree.of_mul_left hsq
    have hse : Squarefree e := Squarefree.of_mul_right hsq
    have h1 : (μ d : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsd
    have h2 : (μ e : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hse
    have hm : (μ (d * e) : ℝ) = (μ d : ℝ) * (μ e : ℝ) := by exact_mod_cast hmul
    rw [hm]
    linear_combination ((μ d : ℝ) * (μ e : ℝ) ^ 2) * h1
theorem lambdaQ_eq_ramanujan (Q : ℝ) (n : ℕ) :
    LambdaQ Q n = ∑ q ∈ Icc 1 ⌊Q⌋₊, ((μ q : ℝ) / (Nat.totient q : ℝ)) * ramanujan q n := by
  unfold LambdaQ ramanujan
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdq : d ∣ q := (Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)).2
  have := moebius_identity (q := q) (d := d) hdq
  by_cases hφ : (Nat.totient q : ℝ) = 0
  · simp [hφ]
  · field_simp
    linear_combination (d : ℝ) * this
theorem singular_ge {m : ℕ} (hm : Even m) : 2 * exp (-6) ≤ singular m := by
  unfold singular
  rw [if_pos hm]
  have hprod : (1 : ℝ) ≤ ∏ p ∈ m.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    apply Finset.one_le_prod
    intro p hp
    simp only [Finset.mem_filter] at hp
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have ht := ChenExplicit.twinC_ge
  have he : 0 < exp (-6 : ℝ) := exp_pos _
  calc 2 * exp (-6) ≤ 2 * ChenExplicit.twinC := by linarith
    _ = 2 * ChenExplicit.twinC * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by linarith)
theorem N2_eq_zero {x : ℝ} {m : ℕ} (h : ¬ IsGoldbachSum m) : N2 x m = 0 := by
  unfold N2
  apply Finset.sum_eq_zero
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  exact absurd ⟨p, m - p, hp.2.1, hp.2.2.1, by omega⟩ h
theorem block_bound (hT : Theorem1) (C : ℝ) (hC : 0 < C) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    (excCount (2 * x) (3 * x) : ℝ) ≤ K * x * Real.log x ^ (-C) := by
  obtain ⟨K, hK⟩ := hT C hC
  have he : 0 < 2 * exp (-6 : ℝ) := by positivity
  refine ⟨max K 0 / (2 * exp (-6)), div_nonneg (le_max_right _ _) he.le, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set S := (range (⌊3 * x⌋₊ + 1)).filter (fun m : ℕ => 2 * x < (m : ℝ)) with hS
  set T := (range (⌊3 * x⌋₊ + 1)).filter
    (fun m : ℕ => 2 * x < ((m : ℕ) : ℝ) ∧ Even m ∧ ¬ IsGoldbachSum m) with hT'
  have hTS : T ⊆ S := by
    intro m hm
    simp only [hT', hS, Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.1⟩
  have h1 : (T.card : ℝ) * (x * (2 * exp (-6))) ≤ ∑ m ∈ S, |N2 x m - x * singular m| := by
    calc (T.card : ℝ) * (x * (2 * exp (-6))) = ∑ _m ∈ T, x * (2 * exp (-6)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ T, |N2 x m - x * singular m| := by
          apply Finset.sum_le_sum
          intro m hm
          simp only [hT', Finset.mem_filter] at hm
          rw [N2_eq_zero hm.2.2.2, zero_sub, abs_neg]
          have hs := singular_ge hm.2.2.1
          rw [abs_of_nonneg (mul_nonneg hx0.le (by linarith))]
          exact mul_le_mul_of_nonneg_left hs hx0.le
      _ ≤ ∑ m ∈ S, |N2 x m - x * singular m| :=
          Finset.sum_le_sum_of_subset_of_nonneg hTS (fun _ _ _ => abs_nonneg _)
  have h2 := hK x hx
  have hL : 0 ≤ Real.log x ^ (-C) := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have h3 : K * x ^ 2 * Real.log x ^ (-C) ≤ max K 0 * x ^ 2 * Real.log x ^ (-C) := by
    gcongr; exact le_max_left _ _
  have hcount : excCount (2 * x) (3 * x) = T.card := rfl
  rw [hcount]
  have hpos : 0 < x * (2 * exp (-6 : ℝ)) := mul_pos hx0 he
  have key : (T.card : ℝ) * (x * (2 * exp (-6))) ≤
      (max K 0 / (2 * exp (-6)) * x * Real.log x ^ (-C)) * (x * (2 * exp (-6))) := by
    have : (max K 0 / (2 * exp (-6)) * x * Real.log x ^ (-C)) * (x * (2 * exp (-6))) =
        max K 0 * x ^ 2 * Real.log x ^ (-C) := by
      field_simp
    rw [this]; linarith
  exact le_of_mul_le_mul_right key hpos
theorem excCount_split (a b c : ℝ) : excCount a c ≤ excCount a b + excCount b c := by
  unfold excCount
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hm ⊢
  by_cases hb : (m : ℝ) ≤ b
  · left
    have : m ≤ ⌊b⌋₊ := Nat.le_floor hb
    exact ⟨by omega, hm.2⟩
  · right
    exact ⟨hm.1, lt_of_not_ge hb, hm.2.2⟩
theorem excCount_zero_le (y : ℝ) (hy : 0 ≤ y) : (excCount 0 y : ℝ) ≤ y := by
  have h : excCount 0 y ≤ ⌊y⌋₊ := by
    unfold excCount
    calc #{m ∈ range (⌊y⌋₊ + 1) | (0 : ℝ) < ((m : ℕ) : ℝ) ∧ Even m ∧ ¬ IsGoldbachSum m}
        ≤ #((range (⌊y⌋₊ + 1)).erase 0) := by
          apply Finset.card_le_card
          intro m hm
          simp only [Finset.mem_filter] at hm
          refine Finset.mem_erase.mpr ⟨?_, hm.1⟩
          rintro rfl; simp at hm
      _ = ⌊y⌋₊ := by rw [Finset.card_erase_of_mem (by simp)]; simp
  calc (excCount 0 y : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h
    _ ≤ y := Nat.floor_le hy
def yj (X : ℝ) (j : ℕ) : ℝ := X / 3 * (2 / 3) ^ j
theorem chain (X : ℝ) : ∀ J : ℕ, excCount 0 X ≤ excCount 0 (3 * yj X J) +
    ∑ j ∈ range J, excCount (2 * yj X j) (3 * yj X j) := by
  intro J
  induction J with
  | zero =>
    have : 3 * yj X 0 = X := by unfold yj; ring
    simp [this]
  | succ J ih =>
    have h3 : 3 * yj X (J + 1) = 2 * yj X J := by unfold yj; ring
    have hs := excCount_split 0 (2 * yj X J) (3 * yj X J)
    rw [Finset.sum_range_succ, h3]
    omega
theorem sum_yj_le (X : ℝ) (hX : 0 ≤ X) (J : ℕ) : ∑ j ∈ range J, yj X j ≤ X := by
  unfold yj
  rw [← Finset.mul_sum]
  have hg : (∑ j ∈ range J, (2 / 3 : ℝ) ^ j) * ((2 / 3 : ℝ) - 1) = (2 / 3) ^ J - 1 :=
    geom_sum_mul _ _
  have hp : 0 ≤ (2 / 3 : ℝ) ^ J := by positivity
  have hs : ∑ j ∈ range J, (2 / 3 : ℝ) ^ j ≤ 3 := by nlinarith
  calc X / 3 * ∑ j ∈ range J, (2 / 3 : ℝ) ^ j ≤ X / 3 * 3 := by gcongr
    _ = X := by ring
theorem corollary1_of_theorem1 (hT : Theorem1) : Corollary1 := by
  intro C hC
  obtain ⟨A, hA0, hA⟩ := block_bound hT C hC
  set ε : ℝ := 1 / (2 * C) with hε
  have hεpos : 0 < ε := by positivity
  refine ⟨A * 2 ^ C + 3 / ε ^ C + Real.log 4 ^ C, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hLC : 0 < Real.log X ^ (-C) := Real.rpow_pos_of_pos hL _
  have hpos1 : 0 ≤ A * 2 ^ C := by positivity
  have hpos2 : 0 ≤ 3 / ε ^ C := by positivity
  have hpos3 : 0 ≤ Real.log 4 ^ C := by positivity
  have hLL : Real.log X ^ C * Real.log X ^ (-C) = 1 := by
    rw [← Real.rpow_add hL]; simp
  rcases lt_or_ge X 4 with hX4 | hX4
  · have h1 := excCount_zero_le X hX0.le
    have hl4 : Real.log X ≤ Real.log 4 := Real.log_le_log hX0 hX4.le
    have hk : Real.log 4 ^ (-C) ≤ Real.log X ^ (-C) :=
      Real.rpow_le_rpow_of_nonpos hL hl4 (by linarith)
    have hone : Real.log 4 ^ C * Real.log 4 ^ (-C) = 1 := by
      rw [← Real.rpow_add (Real.log_pos (by norm_num))]; simp
    calc (excCount 0 X : ℝ) ≤ X := h1
      _ = Real.log 4 ^ C * Real.log 4 ^ (-C) * X := by rw [hone, one_mul]
      _ ≤ Real.log 4 ^ C * Real.log X ^ (-C) * X := by gcongr
      _ = Real.log 4 ^ C * X * Real.log X ^ (-C) := by ring
      _ ≤ (A * 2 ^ C + 3 / ε ^ C + Real.log 4 ^ C) * X * Real.log X ^ (-C) := by
          gcongr; linarith
  · set s := Real.sqrt X with hsdef
    have hs2 : 2 ≤ s := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq]; norm_num]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs0 : 0 < s := by linarith
    have hss : s * s = X := Real.mul_self_sqrt hX0.le
    have hex : ∃ j, yj X j < s := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < s / (X / 3) by positivity)
        (show (2 / 3 : ℝ) < 1 by norm_num)
      refine ⟨n, ?_⟩
      rw [lt_div_iff₀ (by positivity)] at hn
      unfold yj; linarith [mul_comm ((2 / 3 : ℝ) ^ n) (X / 3)]
    classical
    set J := Nat.find hex with hJdef
    have hJ : yj X J < s := Nat.find_spec hex
    have hbig : ∀ j < J, s ≤ yj X j := fun j hj => not_lt.mp (Nat.find_min hex hj)
    have hch : (excCount 0 X : ℝ) ≤ (excCount 0 (3 * yj X J) : ℝ) +
        ∑ j ∈ range J, (excCount (2 * yj X j) (3 * yj X j) : ℝ) := by
      exact_mod_cast chain X J
    have hy0 : 0 ≤ yj X J := by unfold yj; positivity
    have ht1 : (excCount 0 (3 * yj X J) : ℝ) ≤ 3 * s := by
      have := excCount_zero_le (3 * yj X J) (by linarith)
      linarith
    have hlogle : Real.log X ≤ X ^ ε / ε := Real.log_le_rpow_div hX0.le hεpos
    have hLCle : Real.log X ^ C ≤ s / ε ^ C := by
      calc Real.log X ^ C ≤ (X ^ ε / ε) ^ C := Real.rpow_le_rpow hL.le hlogle hC.le
        _ = X ^ (ε * C) / ε ^ C := by
            rw [Real.div_rpow (Real.rpow_nonneg hX0.le _) hεpos.le, ← Real.rpow_mul hX0.le]
        _ = s / ε ^ C := by
            congr 1
            rw [show ε * C = 1 / 2 by rw [hε]; field_simp, hsdef, Real.sqrt_eq_rpow]
    have ht1' : 3 * s ≤ 3 / ε ^ C * X * Real.log X ^ (-C) := by
      have hεC : 0 < ε ^ C := Real.rpow_pos_of_pos hεpos C
      calc 3 * s = 3 * s * (Real.log X ^ C * Real.log X ^ (-C)) := by rw [hLL, mul_one]
        _ = 3 * (s * Real.log X ^ C) * Real.log X ^ (-C) := by ring
        _ ≤ 3 * (s * (s / ε ^ C)) * Real.log X ^ (-C) := by gcongr
        _ = 3 / ε ^ C * X * Real.log X ^ (-C) := by rw [← hss]; field_simp
    have hblock : ∀ j ∈ range J, (excCount (2 * yj X j) (3 * yj X j) : ℝ) ≤
        A * 2 ^ C * Real.log X ^ (-C) * yj X j := by
      intro j hj
      have hjJ := hbig j (Finset.mem_range.mp hj)
      have hy2 : 2 ≤ yj X j := le_trans hs2 hjJ
      have hb := hA (yj X j) hy2
      have hly : Real.log X / 2 ≤ Real.log (yj X j) := by
        rw [← Real.log_sqrt hX0.le]; exact Real.log_le_log hs0 hjJ
      have hL2 : 0 < Real.log X / 2 := by positivity
      have hpow : Real.log (yj X j) ^ (-C) ≤ (Real.log X / 2) ^ (-C) :=
        Real.rpow_le_rpow_of_nonpos hL2 hly (by linarith)
      have hpow2 : (Real.log X / 2) ^ (-C) = 2 ^ C * Real.log X ^ (-C) := by
        rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp
      calc (excCount (2 * yj X j) (3 * yj X j) : ℝ)
          ≤ A * yj X j * Real.log (yj X j) ^ (-C) := hb
        _ ≤ A * yj X j * (Real.log X / 2) ^ (-C) := by gcongr
        _ = A * 2 ^ C * Real.log X ^ (-C) * yj X j := by rw [hpow2]; ring
    have hsum : ∑ j ∈ range J, (excCount (2 * yj X j) (3 * yj X j) : ℝ) ≤
        A * 2 ^ C * X * Real.log X ^ (-C) := by
      calc ∑ j ∈ range J, (excCount (2 * yj X j) (3 * yj X j) : ℝ)
          ≤ ∑ j ∈ range J, A * 2 ^ C * Real.log X ^ (-C) * yj X j := Finset.sum_le_sum hblock
        _ = A * 2 ^ C * Real.log X ^ (-C) * ∑ j ∈ range J, yj X j := by rw [Finset.mul_sum]
        _ ≤ A * 2 ^ C * Real.log X ^ (-C) * X := by
            gcongr; exact sum_yj_le X hX0.le J
        _ = A * 2 ^ C * X * Real.log X ^ (-C) := by ring
    have hXL : 0 ≤ X * Real.log X ^ (-C) := by positivity
    calc (excCount 0 X : ℝ) ≤ 3 * s + A * 2 ^ C * X * Real.log X ^ (-C) := by linarith
      _ ≤ 3 / ε ^ C * X * Real.log X ^ (-C) + A * 2 ^ C * X * Real.log X ^ (-C) := by linarith
      _ ≤ (A * 2 ^ C + 3 / ε ^ C + Real.log 4 ^ C) * X * Real.log X ^ (-C) := by
          nlinarith [mul_nonneg hpos3 hXL]
theorem E_le_excCount (X : ℕ) : ExceptionalSet.E X ≤ excCount 0 X := by
  unfold ExceptionalSet.E excCount
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range, Nat.floor_natCast] at hm ⊢
  refine ⟨by omega, ?_, hm.2.1, ?_⟩
  · have : (4 : ℝ) ≤ m := by exact_mod_cast hm.1.1
    linarith
  · convert hm.2.2
theorem logPowerSaving_of_corollary1 (h : Corollary1) : ExceptionalSet.LogPowerSaving := by
  intro A hA
  obtain ⟨K, hK⟩ := h A hA
  refine ⟨K, fun X hX => ?_⟩
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have h1 : (ExceptionalSet.E X : ℝ) ≤ excCount 0 X := by exact_mod_cast E_le_excCount X
  calc (ExceptionalSet.E X : ℝ) ≤ excCount 0 X := h1
    _ ≤ K * X * Real.log X ^ (-A) := hK X hXr
    _ = K * X / Real.log X ^ A := by rw [Real.rpow_neg hL.le]; ring
theorem logPowerSaving_of_theorem1 (hT : Theorem1) : ExceptionalSet.LogPowerSaving :=
  logPowerSaving_of_corollary1 (corollary1_of_theorem1 hT)
end LeanLab.HeathBrown1985
end

-- module LeanLab.HeathBrown1985.FromSiegelWalfisz
namespace LeanLab.HeathBrown1985
theorem corollary1_of_siegelWalfisz (hSW : SiegelWalfisz) : Corollary1 :=
  corollary1_of_theorem1 (theorem1_of_siegelWalfisz hSW)
end LeanLab.HeathBrown1985

namespace MSE5042058H2
open LeanLab.HeathBrown1985

/-- Interface bridge: the H1 form is GoldbachLean's (patched, log-power) `SiegelWalfisz`. -/
lemma sw_of (h : ∀ A B : ℝ, 0 < A → 0 < B → ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ B →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
          (ArithmeticFunction.vonMangoldt n : ℝ)) - x / (Nat.totient k : ℝ)|
        ≤ K * x * Real.log x ^ (-A)) : SiegelWalfisz := by
  intro A B hA hB
  obtain ⟨K, hK⟩ := h A B hA hB
  refine ⟨K, fun x hx k l hk hkl hkB => ?_⟩
  have := hK x hx k l hk hkl hkB
  unfold psi
  convert this using 4

/-- Our exceptional set is contained in GoldbachLean's `excCount 0 x`. -/
lemma ncard_le (x : ℕ) :
    (({n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
        ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q}.ncard : ℕ) : ℝ) ≤ (excCount 0 (x : ℝ) : ℝ) := by
  unfold excCount
  have hsub : {n : ℕ | n ≤ x ∧ Even n ∧ 4 ≤ n ∧
      ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p + q} ⊆
      ↑((Finset.range (⌊(x : ℝ)⌋₊ + 1)).filter
        (fun m => (0 : ℝ) < ((m : ℕ) : ℝ) ∧ Even m ∧ ¬ LeanLab.IsGoldbachSum m)) := by
    rintro n ⟨hnx, he, h4, hng⟩
    simp only [Finset.coe_filter, Finset.mem_range, Nat.floor_natCast, Set.mem_setOf_eq]
    refine ⟨by omega, by exact_mod_cast (by omega : 0 < n), he, ?_⟩
    rintro ⟨p, q, hp, hq, hpq⟩
    exact hng ⟨p, q, hp, hq, hpq.symm⟩
  have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h
  exact_mod_cast h

end MSE5042058H2

theorem OMA.solution : OMA.R_mse_5042058_R2.H2 := by
  intro h C hC
  obtain ⟨K, hK⟩ := LeanLab.HeathBrown1985.corollary1_of_siegelWalfisz (MSE5042058H2.sw_of h) C hC
  exact ⟨K, fun x hx => (MSE5042058H2.ncard_le x).trans (hK x (by exact_mod_cast hx))⟩

