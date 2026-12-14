import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R1_H3_R1
import Mathlib

/-!
Residue sieve for `Erdos1135.erdos_1135.R2.H2.R1.H3.R1.H1`. Write `n = 256 q + r` with `q ≥ 32`.
While the coefficient of `q` stays even, `T` maps the affine family `a q + b` to another affine
family (`step`), so `T^[j] n = a_j q + b_j` for `j ≤ 8`. A kernel `decide` table shows that for every
residue `r ≡ 3 (mod 4)` outside the excluded list some `j ∈ [1, 8]` has `a_j < 256` and
`b_j < (256 - a_j) * 32 + r`, which gives `T^[j] n < n` for all `q ≥ 32`.
-/

namespace OMA.Erdos1135ResidueSieve

/-- The accelerated Collatz map of `H1`. -/
def T (v : ℕ) : ℕ := if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

/-- `T` on the affine family `a * q + b` (valid when `a` is even). -/
def step : ℕ × ℕ → ℕ × ℕ
  | (a, b) => if b % 2 = 0 then (a / 2, b / 2) else (3 * a / 2, (3 * b + 1) / 2)

theorem T_affine (q : ℕ) (p : ℕ × ℕ) (hp : p.1 % 2 = 0) :
    T (p.1 * q + p.2) = (step p).1 * q + (step p).2 := by
  obtain ⟨a, b⟩ := p
  dsimp only at hp ⊢
  obtain ⟨c, rfl⟩ : ∃ c, a = 2 * c := ⟨a / 2, by omega⟩
  have e1 : 2 * c / 2 = c := by omega
  have e2 : 3 * (2 * c) / 2 = 3 * c := by omega
  have hm : 2 * c * q = 2 * (c * q) := by ring
  have hm3 : 3 * c * q = 3 * (c * q) := by ring
  by_cases hb : b % 2 = 0
  · have hs : step (2 * c, b) = (c, b / 2) := by simp only [step, if_pos hb, e1]
    have h : (2 * c * q + b) % 2 = 0 := by omega
    rw [hs]
    dsimp only
    unfold T
    rw [if_pos h]
    omega
  · have hs : step (2 * c, b) = (3 * c, (3 * b + 1) / 2) := by simp only [step, if_neg hb, e2]
    have h : ¬ (2 * c * q + b) % 2 = 0 := by omega
    rw [hs]
    dsimp only
    unfold T
    rw [if_neg h]
    omega

theorem iterate_affine (q : ℕ) : ∀ (j : ℕ) (p : ℕ × ℕ), (∀ i < j, (step^[i] p).1 % 2 = 0) →
    T^[j] (p.1 * q + p.2) = (step^[j] p).1 * q + (step^[j] p).2 := by
  intro j
  induction j with
  | zero => intro p _; rfl
  | succ j ih =>
    intro p hp
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h0 : p.1 % 2 = 0 := hp 0 (Nat.succ_pos _)
    rw [T_affine q p h0]
    apply ih (step p)
    intro i hi
    have := hp (i + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

theorem lin (a b r q : ℕ) (ha : a < 256) (hb : b < (256 - a) * 32 + r) (hq : 32 ≤ q) :
    a * q + b < 256 * q + r := by
  have h1 : (256 - a) * 32 ≤ (256 - a) * q := Nat.mul_le_mul_left _ hq
  have h2 : a * q + (256 - a) * q = 256 * q := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' ha.le]
  omega

/-- The residues excluded in `H1`. -/
abbrev L : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255]

/-- The first `j` coefficients of `q` stay even. -/
def evB (r j : ℕ) : Bool := (List.range j).all fun i => (step^[i] (256, r)).1 % 2 == 0

/-- Residue `r` descends below its start after `j` steps, uniformly for `q ≥ 32`. -/
def goodB (r j : ℕ) : Bool :=
  decide (1 ≤ j) && decide (j ≤ 8) && evB r j && decide ((step^[j] (256, r)).1 < 256) &&
    decide ((step^[j] (256, r)).2 < (256 - (step^[j] (256, r)).1) * 32 + r)

def tableB : Bool :=
  (List.range 256).all fun r => decide (r % 4 ≠ 3) || decide (r ∈ L) || (List.range 9).any (goodB r)

theorem tableB_eq : tableB = true := by decide +kernel

theorem table (r : ℕ) (hr : r < 256) (h4 : r % 4 = 3) (hL : r ∉ L) :
    ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ (∀ i < j, (step^[i] (256, r)).1 % 2 = 0) ∧
      (step^[j] (256, r)).1 < 256 ∧
      (step^[j] (256, r)).2 < (256 - (step^[j] (256, r)).1) * 32 + r := by
  have h := List.all_eq_true.mp tableB_eq r (List.mem_range.mpr hr)
  have e1 : decide (r % 4 ≠ 3) = false := decide_eq_false (by omega)
  have e2 : decide (r ∈ L) = false := decide_eq_false hL
  simp only [e1, e2, Bool.false_or] at h
  obtain ⟨j, -, hg⟩ := List.any_eq_true.mp h
  unfold goodB at hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨h1, h8⟩, hev⟩, ha⟩, hb⟩ := hg
  refine ⟨j, h1, h8, ?_, ha, hb⟩
  intro i hi
  have := List.all_eq_true.mp hev i (List.mem_range.mpr hi)
  exact beq_iff_eq.mp this

end OMA.Erdos1135ResidueSieve

open OMA.Erdos1135ResidueSieve in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H3_R1.H1 := by
  show ∀ n : ℕ, 8192 < n → n % 4 = 3 → n % 256 ∉ L → ∃ j : ℕ, 1 ≤ j ∧ j ≤ 8 ∧ T^[j] n < n
  intro n hn h4 hL
  have hr : n % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h4' : n % 256 % 4 = 3 := by omega
  obtain ⟨j, h1, h8, hev, ha, hb⟩ := table (n % 256) hr h4' hL
  refine ⟨j, h1, h8, ?_⟩
  have hn' : n = (256, n % 256).1 * (n / 256) + (256, n % 256).2 := by dsimp only; omega
  rw [hn', iterate_affine (n / 256) j (256, n % 256) hev]
  exact lin _ _ _ _ ha hb (by omega)
