import OMAStatements.S_oeis_a365468

/-!
STATUS: NEW

# Four-row binomial minors for Hardinian square arrays

R. H. Hardin introduced these arrays. Robert Dougherty-Bliss and Manuel
Kauers conjectured the asymptotic in the Electronic Journal of Combinatorics
31(2) (2024), Section 3.
The finite reindexing below proves the order-four instance of de Bruijn's
Pfaffian summation formula. Binomial convolution reduces each entry to one
short q47. The second-order expansion, a Wallis limit, and q104
finite-difference bounds prove the full local hypothesis of the parent.
Dougherty-Bliss and Kauers give the path-determinant count in Section 3.
The proof formalizes that count using diagonal level thresholds in the literal
registered arrays, an q24 north/east walk transfer and binomial minors.
It then proves the unconditioned four-defect asymptotic.
The finite algebra and q134 signs are proved directly. General Cauchy–Binet
and Jacobi formalizations also appear in the Grinberg Algebraic Combinatorics
project (https://faabian.github.io/algebraic-combinatorics/). The original registration is OEIS A365468.
See https://arxiv.org/abs/2309.00487 and the accompanying fixed-r proof.
-/
namespace Hardinian
open Filter Topology BigOperators Polynomial

theorem q0 (P : ℝ[X]) {q : ℝ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => P.eval (n : ℝ) * q^n := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq' => simpa only [Polynomial.eval_add, add_mul] using hp.add hq'
  | monomial k a =>
    simpa only [Polynomial.eval_monomial, mul_assoc] using
      (summable_pow_mul_geometric_of_norm_lt_one k hq).mul_left a

private theorem q1 (P : ℝ[X]) {f : ℕ → ℝ} {q : ℝ} (hq : ‖q‖ < 1)
    (he : ∀ n : ℕ, f n = P.eval (n:ℝ) - q * P.eval ((n:ℝ)+1)) :
    HasSum (fun n : ℕ => f n * q^n) (P.eval 0) := by
  let g : ℕ → ℝ := fun n => P.eval (n:ℝ) * q^n
  have h : Summable g := q0 P hq
  have h' := (summable_nat_add_iff 1).2 h
  have hv : (∑' n, g n) - (∑' n, g (n+1)) = P.eval 0 := by
    rw [h.tsum_eq_zero_add]
    simp [g]
  rw [← hv]
  apply (h.hasSum.sub h'.hasSum).congr_fun
  intro n
  simp only [he, g, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

private theorem q2 {α β : Type} {f : α × β → ℝ} {g : α → ℝ} {v : ℝ}
    (hf : 0 ≤ f) (hx : ∀ a, HasSum (fun b => f (a,b)) (g a)) (hg : HasSum g v) :
    HasSum f v := by
  have he : ∀ a, ∑' b, f (a,b) = g a := fun a => (hx a).tsum_eq
  have hs : Summable f := (summable_prod_of_nonneg hf).2
    ⟨fun a => (hx a).summable, by simpa only [he] using hg.summable⟩
  rw [← hg.tsum_eq, ← funext he, ← hs.tsum_prod]
  exact hs.hasSum


private abbrev q3 := ℕ × ℕ × ℕ × ℕ

/-- Vandermonde of the four q24 q17 x, x+y+1, x+y+z+2, x+y+z+w+3. -/
private def q4 (y z w : ℝ) : ℝ :=
  (y+1)*(z+1)*(w+1)*(y+z+2)*(z+w+2)*(y+z+w+3)

private noncomputable def q5 (g : q3) : ℝ :=
  (1/4:ℝ)^6 * (1/256:ℝ)^g.1 * (1/64:ℝ)^g.2.1 *
    (1/16:ℝ)^g.2.2.1 * (1/4:ℝ)^g.2.2.2

private noncomputable def q6 (g : q3) : ℝ := q4 g.2.1 g.2.2.1 g.2.2.2

private noncomputable def q7 (y z : ℝ) : ℝ[X] :=
  C ((4 / 3) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2)) * X^6 + C ((8 / 3) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * (y + (2 * z) + 7)) * X^5 + C ((4 / 9) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((3 * (y ^ 2)) + (18 * y * z) + (64 * y) + (18 * (z ^ 2)) + (134 * z) + 259)) * X^4 + C ((8 / 27) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((9 * (y ^ 2) * z) + (33 * (y ^ 2)) + (27 * y * (z ^ 2)) + (216 * y * z) + (437 * y) + (18 * (z ^ 3)) + (225 * (z ^ 2)) + (949 * z) + 1406)) * X^3 + C ((4 / 27) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((9 * (y ^ 2) * (z ^ 2)) + (90 * (y ^ 2) * z) + (201 * (y ^ 2)) + (18 * y * (z ^ 3)) + (288 * y * (z ^ 2)) + (1386 * y * z) + (2236 * y) + (9 * (z ^ 4)) + (198 * (z ^ 3)) + (1485 * (z ^ 2)) + (4964 * z) + 6568)) * X^2 + C ((32 / 81) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((9 * (y ^ 2) * (z ^ 2)) + (63 * (y ^ 2) * z) + (120 * (y ^ 2)) + (18 * y * (z ^ 3)) + (207 * y * (z ^ 2)) + (846 * y * z) + (1264 * y) + (9 * (z ^ 4)) + (144 * (z ^ 3)) + (918 * (z ^ 2)) + (2831 * z) + 3616)) * X^1 + C ((16 / 243) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((45 * (y ^ 2) * (z ^ 2)) + (288 * (y ^ 2) * z) + (528 * (y ^ 2)) + (90 * y * (z ^ 3)) + (954 * y * (z ^ 2)) + (3744 * y * z) + (5504 * y) + (45 * (z ^ 4)) + (666 * (z ^ 3)) + (4077 * (z ^ 2)) + (12352 * z) + 15680)) * X^0

private noncomputable def q8 (y z : ℝ) : ℝ :=
  ((16 / 243) * ((y + 1) ^ 2) * ((z + 1) ^ 2) * ((y + z + 2) ^ 2) * ((45 * (y ^ 2) * (z ^ 2)) + (288 * (y ^ 2) * z) + (528 * (y ^ 2)) + (90 * y * (z ^ 3)) + (954 * y * (z ^ 2)) + (3744 * y * z) + (5504 * y) + (45 * (z ^ 4)) + (666 * (z ^ 3)) + (4077 * (z ^ 2)) + (12352 * z) + 15680))

private theorem q9 (y z : ℝ) :
    HasSum (fun w : ℕ => ((q4 y z w)^2) * (1/4:ℝ)^w) (q8 y z) := by
  have h := q1 (q7 y z) (f := fun w : ℕ => (q4 y z w)^2) (q := 1/4)
    (by norm_num) (by
      intro w
      simp [q7, q4]
      ring)
  convert h using 1
  simp [q7, q8]

private noncomputable def q10 (y : ℝ) : ℝ[X] :=
  C ((256 / 81) * ((y + 1) ^ 2)) * X^8 + C ((1024 / 243) * ((y + 1) ^ 2) * ((3 * y) + 16)) * X^7 + C ((512 / 729) * ((y + 1) ^ 2) * ((27 * (y ^ 2)) + (327 * y) + 919)) * X^6 + C ((512 / 729) * ((y + 1) ^ 2) * ((18 * (y ^ 3)) + (405 * (y ^ 2)) + (2613 * y) + 5120)) * X^5 + C ((256 / 2187) * ((y + 1) ^ 2) * ((27 * (y ^ 4)) + (1278 * (y ^ 3)) + (15561 * (y ^ 2)) + (70806 * y) + 107803)) * X^4 + C ((512 / 6561) * ((y + 1) ^ 2) * ((351 * (y ^ 4)) + (9216 * (y ^ 3)) + (80514 * (y ^ 2)) + (288705 * y) + 362656)) * X^3 + C ((256 / 6561) * ((y + 1) ^ 2) * ((2241 * (y ^ 4)) + (43650 * (y ^ 3)) + (308673 * (y ^ 2)) + (932160 * y) + 1018048)) * X^2 + C ((16384 / 19683) * ((y + 1) ^ 2) * ((135 * (y ^ 4)) + (2286 * (y ^ 3)) + (14373 * (y ^ 2)) + (38982 * y) + 39040)) * X^1 + C ((16384 / 59049) * ((y + 1) ^ 2) * ((189 * (y ^ 4)) + (3006 * (y ^ 3)) + (17865 * (y ^ 2)) + (45888 * y) + 44096)) * X^0

private noncomputable def q11 (y : ℝ) : ℝ :=
  ((16384 / 59049) * ((y + 1) ^ 2) * ((189 * (y ^ 4)) + (3006 * (y ^ 3)) + (17865 * (y ^ 2)) + (45888 * y) + 44096))

private theorem q12 (y : ℝ) :
    HasSum (fun z : ℕ => (q8 y z) * (1/16:ℝ)^z) (q11 y) := by
  have h := q1 (q10 y) (f := fun z : ℕ => q8 y z) (q := 1/16)
    (by norm_num) (by
      intro z
      simp [q10, q8]
      ring)
  convert h using 1
  simp [q10, q11]

private noncomputable def q13  : ℝ[X] :=
  C (1048576 / 19683) * X^6 + C (2097152 / 2187) * X^5 + C (45088768 / 6561) * X^4 + C (4332716032 / 177147) * X^3 + C (2675965952 / 59049) * X^2 + C (268435456 / 6561) * X^1 + C (22817013760 / 1594323) * X^0

private noncomputable def q14  : ℝ :=
  (22817013760 / 1594323)

private theorem q15  :
    HasSum (fun y : ℕ => (q11 y) * (1/64:ℝ)^y) (q14 ) := by
  have h := q1 (q13 ) (f := fun y : ℕ => q11 y) (q := 1/64)
    (by norm_num) (by
      intro y
      simp [q13, q11]
      ring)
  convert h using 1
  simp [q13, q14]

theorem q16 :
    HasSum (fun g : q3 => q5 g * q6 g ^ 2)
      (144 * 4^10 / 3^16 : ℝ) := by
  let F (y z w : ℕ) : ℝ := q4 y z w ^ 2 * (1/4:ℝ)^w
  let G (y : ℕ) (zw : ℕ × ℕ) : ℝ := F y zw.1 zw.2 * (1/16:ℝ)^zw.1
  let H (g : ℕ × ℕ × ℕ) : ℝ := G g.1 g.2 * (1/64:ℝ)^g.1
  have sz (y : ℕ) : HasSum (G y) (q11 y) := by
    apply q2 (g := fun z : ℕ => q8 y z * (1/16:ℝ)^z) _ _ (q12 y)
    · intro a
      dsimp [G,F]
      positivity
    · intro z
      exact (q9 y z).mul_right _
  have sy : HasSum H q14 := by
    apply q2 (g := fun y : ℕ => q11 y * (1/64:ℝ)^y) _ _ q15
    · intro a
      dsimp [H,G,F]
      positivity
    · intro y
      exact (sz y).mul_right _
  have sx := hasSum_geometric_of_lt_one (r := (1/256:ℝ)) (by norm_num) (by norm_num)
  have st := sx.mul_left ((1/4:ℝ)^6 * q14)
  have hex : HasSum (fun g : q3 => H g.2 * ((1/4:ℝ)^6*(1/256:ℝ)^g.1))
      (((1/4:ℝ)^6 * q14) * (1-1/256)⁻¹) := by
    apply q2 (g := fun x : ℕ => ((1/4:ℝ)^6 * q14) * (1/256:ℝ)^x) _ _ st
    · intro g
      dsimp [H,G,F]
      positivity
    · intro x
      rw [show ((1/4:ℝ)^6 * q14) * (1/256:ℝ)^x = q14 * ((1/4:ℝ)^6*(1/256:ℝ)^x) by ring]
      exact sy.mul_right _
  convert hex using 1
  · ext g
    dsimp [q5,q6,H,G,F]
    ring
  · norm_num [q14]

end Hardinian


namespace Hardinian
open Filter Topology BigOperators

private def q17 (g : q3) : Fin 4 → ℕ :=
  ![g.1+g.2.1+g.2.2.1+g.2.2.2+3, g.1+g.2.1+g.2.2.1+2, g.1+g.2.1+1, g.1]

private noncomputable def q18 (k i : ℕ) : ℝ := (k.choose i : ℝ) / 2^k

private noncomputable def q19 (N : ℕ) (g : q3) : ℝ := by
  classical
  exact if q17 g 0 ≤ N then
    ∑ i ∈ (Finset.univ : Finset (Fin 4 → Fin (N+1))).filter StrictMono,
      Matrix.det (fun a b : Fin 4 => q18 (N-q17 g a) (i b).val)
    else 0

end Hardinian

namespace Hardinian
open Filter Topology BigOperators

private noncomputable def q20 (g : q3) : ℝ :=
  ((g.1:ℝ)+1)^16 * ((g.2.1:ℝ)+1)^16 * ((g.2.2.1:ℝ)+1)^16 * ((g.2.2.2:ℝ)+1)^16

private theorem q21 (C : ℝ) :
    Summable fun g : q3 => q5 g * (C * q20 g)^2 := by
  let F (q : ℝ) (j : ℕ) := ((j:ℝ)+1)^32 * q^j
  have hf {q : ℝ} (hq : ‖q‖ < 1) : Summable (F q) := by
    apply (q0 ((Polynomial.X + 1)^32) hq).congr
    intro n
    dsimp only [F]
    rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have nn {q : ℝ} (h : 0 ≤ q) : 0 ≤ F q := by intro i; dsimp [F]; positivity
  have s := (hf (q := 1/256) (by norm_num)).mul_of_nonneg
    ((hf (q := 1/64) (by norm_num)).mul_of_nonneg
      ((hf (q := 1/16) (by norm_num)).mul_of_nonneg (hf (q := 1/4) (by norm_num))
        (nn (by norm_num)) (nn (by norm_num)))
      (nn (by norm_num)) (fun u => mul_nonneg (nn (by norm_num) _) (nn (by norm_num) _)))
    (nn (by norm_num)) (fun u => mul_nonneg (nn (by norm_num) _)
      (mul_nonneg (nn (by norm_num) _) (nn (by norm_num) _)))
  apply (s.mul_left ((1/4:ℝ)^6*C^2)).congr
  intro g
  dsimp only [F, q20, q5]
  simp only [mul_pow, ← pow_mul, show 16 * 2 = 32 by decide]
  generalize (g.1:ℝ) + 1 = a
  generalize (g.2.1:ℝ) + 1 = b
  generalize (g.2.2.1:ℝ) + 1 = c
  generalize (g.2.2.2:ℝ) + 1 = d
  ring

end Hardinian

namespace OMA.R_oeis_a365468_R1
open Hardinian Filter Topology

/-- Path enumeration of the source in terms of sums of Pascal minors. -/
def q22 : Prop := ∀ n : ℕ, 6 ≤ n →
    (OMA.S_oeis_a365468.a n : ℝ) = (256:ℝ)^n / 4^8 *
      ∑' g : q3, q5 g * q19 (n-2) g ^ 2

/-- The local binomial-minor limit and a q104 degree bound for q24 row q17. -/
def q23 : Prop :=
  (∀ g : q3, Tendsto (fun n : ℕ => (n:ℝ)^3 * q19 (n-2) g) atTop
    (𝓝 (q6 g / (24*Real.pi)))) ∧
  (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 6 ≤ n → ∀ g : q3,
    |(n:ℝ)^3 * q19 (n-2) g| ≤ C*q20 g)

theorem main : q22 → q23 → type_of% @OMA.S_oeis_a365468.main := by
  intro h₁ h₂
  rcases h₂ with ⟨point, C, hc, env⟩
  let f (n : ℕ) (g : q3) := q5 g * ((n:ℝ)^3 * q19 (n-2) g)^2
  have hd := tendsto_tsum_of_dominated_convergence (f := f) (Hardinian.q21 C)
    (fun g => tendsto_const_nhds.mul ((point g).pow 2)) (by
      filter_upwards [eventually_ge_atTop 6] with n hn
      intro g
      have hw : 0 ≤ q5 g := by dsimp [q5]; positivity
      have ne := env n hn g
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans ne)).mpr ne
        |> (by simpa only [sq_abs] using ·)) hw)
  have normalize : (∑' g : q3, q5 g * (q6 g / (24*Real.pi))^2) =
      (144 * 4^10 / 3^16 : ℝ) / (24*Real.pi)^2 := by
    simp_rw [div_pow, ← mul_div_assoc]
    rw [tsum_div_const, q16.tsum_eq]
  rw [normalize] at hd
  let L : ℝ := (144 * 4^10 / 3^16 : ℝ) / (24*Real.pi)^2
  have hL : L ≠ 0 := by dsimp [L]; positivity
  change Tendsto (fun n => ∑' g, f n g) atTop (𝓝 L) at hd
  have hquot : Tendsto (fun n => (∑' g, f n g) / L) atTop (𝓝 1) := by
    simpa only [div_self hL] using (hd.div_const L)
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply hquot.congr'
  filter_upwards [eventually_ge_atTop 6] with n hn
  change (∑' g, f n g) / L = (OMA.S_oeis_a365468.a n : ℝ) /
    ((2^2 / (3^16 * Real.pi^2)) * (256:ℝ)^n / (n:ℝ)^6)
  have hr : ∀ g, f n g = (n:ℝ)^6 * (q5 g * q19 (n-2) g^2) := by
    intro g; dsimp [f]; ring
  simp_rw [hr]
  rw [tsum_mul_left, h₁ n hn]
  have hpos : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp [L]
  field_simp [Real.pi_ne_zero,hpos]
  ring

end OMA.R_oeis_a365468_R1

namespace Hardinian.Four
open Finset
private def q24 {α : Type*} [LinearOrder α] (x : Fin 4 → α) : Bool :=
  decide (x 0 < x 1 ∧ x 1 < x 2 ∧ x 2 < x 3)

theorem q25 {α : Type*} [LinearOrder α] (x : Fin 4 → α) :
    q24 x = true ↔ StrictMono x := by
  simp only [q24, decide_eq_true_eq]
  constructor
  · intro ⟨a,b,c⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h (by decide), h (by decide), h (by decide)⟩

private def q26 {α : Type*} [LinearOrder α] (a b : α) : ℤ :=
  if a < b then 1 else if b < a then -1 else 0

private def q27 {α : Type*} [LinearOrder α] (x : Fin 4 → α) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 4), if q24 (x ∘ σ) then (Equiv.Perm.sign σ : ℤ) else 0

private def q28 {R : Type*} [Ring R] (b : Fin 4 → Fin 4 → R) :=
  b 0 1 * b 2 3 - b 0 2 * b 1 3 + b 0 3 * b 1 2

private def q29 {α : Type*} [LinearOrder α] (x : Fin 4 → α) (a : Fin 4) : Fin 4 :=
  ⟨(univ.filter (fun i => x i < x a)).card, by
    have : (univ.filter (fun i => x i < x a)) ⊂ univ := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp, ?_⟩
      intro he
      have : a ∈ univ.filter (fun i => x i < x a) := by rw [he]; exact mem_univ _
      simp at this
    simpa using card_lt_card this⟩

private theorem q30 {α : Type*} [LinearOrder α] (x : Fin 4 → α) (a b) :
    q29 x a < q29 x b ↔ x a < x b := by
  have mono : ∀ i j, x i < x j → q29 x i < q29 x j := by
    intro i j h
    change (univ.filter (fun k => x k < x i)).card < (univ.filter (fun k => x k < x j)).card
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro k hk
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans h⟩
    · intro eq
      have hi : i ∈ univ.filter (fun k => x k < x j) := by simp [h]
      rw [← eq] at hi
      simp at hi
  refine ⟨fun h => ?_, mono _ _⟩
  rcases lt_trichotomy (x a) (x b) with h'|h'|h'
  · exact h'
  · have he : q29 x a = q29 x b := by unfold q29; ext; simp [h']
    exact False.elim ((ne_of_lt h) he)
  · exact False.elim (asymm h (mono _ _ h'))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem q31 : ∀ x : Fin 4 → Fin 4,
    q27 x = q28 (fun i j => q26 (x i) (x j)) := by decide +kernel

theorem q32 {α : Type*} [LinearOrder α] (x : Fin 4 → α) :
    q27 x = q28 (fun i j => q26 (x i) (x j)) := by
  simpa only [q27, q24, Function.comp_apply, q30, q28, q26, decide_eq_true_eq]
    using q31 (q29 x)

end Hardinian.Four

namespace Hardinian.Four
open Finset

theorem q33 {α : Type*} [LinearOrder α] [Fintype α] (f : Fin 4 → α → ℝ) :
    (∑ i ∈ (univ : Finset (Fin 4 → α)).filter (fun i => q24 i),
      Matrix.det (Matrix.of fun a b : Fin 4 => f a (i b))) =
      ∑ x : Fin 4 → α, (q27 x : ℝ) * ∏ a, f a (x a) := by
  classical
  simp_rw [Finset.sum_filter, Matrix.det_apply, q27, Int.cast_sum, Finset.sum_mul]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  symm
  apply Fintype.sum_equiv (σ.arrowCongr (Equiv.refl α))
  intro x
  have hid : ((σ.arrowCongr (Equiv.refl α)) x ∘ σ) = x := by ext i; simp
  rw [hid]
  by_cases hx : q24 x = true
  · simp only [hx, if_true, Units.smul_def, zsmul_eq_mul]
    congr 1
    apply Fintype.prod_equiv σ
    intro i
    simp
  · simp [hx]

private def q34 (α : Type*) : (α × α × α × α) ≃ (Fin 4 → α) where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
  invFun f := (f 0,f 1,f 2,f 3)
  left_inv p := by rfl
  right_inv f := by ext i; fin_cases i <;> rfl

theorem q35 {α : Type*} [Fintype α] (F : (Fin 4 → α) → ℝ) :
    ∑ x : Fin 4 → α, F x = ∑ a, ∑ b, ∑ c, ∑ d, F ![a,b,c,d] := by
  rw [← (q34 α).sum_comp F]
  simp only [Fintype.sum_prod_type]
  rfl
end Hardinian.Four

namespace Hardinian.Four
open Finset
private noncomputable def q36 {α : Type*} [Fintype α] [LinearOrder α] (f h : α → ℝ) : ℝ :=
  ∑ a, ∑ b, (q26 a b : ℝ) * (f a * h b)

private theorem q37 {α : Type*} [Fintype α] [LinearOrder α] (f : Fin 4 → α → ℝ) :
    (∑ x : Fin 4 → α, ((q26 (x 0) (x 1) : ℝ) * q26 (x 2) (x 3)) * ∏ a, f a (x a)) =
    q36 (f 0) (f 1) * q36 (f 2) (f 3) := by
  rw [q35]
  rw [mul_comm (q36 (f 0) (f 1))]
  simp only [q36, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  simp [Fin.prod_univ_succ]
  ring

private theorem q38 {α : Type*} [Fintype α] [LinearOrder α] (f : Fin 4 → α → ℝ)
    (σ : Equiv.Perm (Fin 4)) :
    (∑ x : Fin 4 → α, ((q26 (x (σ 0)) (x (σ 1)) : ℝ) * q26 (x (σ 2)) (x (σ 3))) *
       ∏ a, f a (x a)) = q36 (f (σ 0)) (f (σ 1)) * q36 (f (σ 2)) (f (σ 3)) := by
  rw [← q37 (fun i => f (σ i))]
  apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl α))
  intro x
  simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_symm, Equiv.refl_apply]
  rw [← Equiv.prod_comp σ (fun a => f a (x a))]

theorem q39 {α : Type*} [Fintype α] [LinearOrder α] (f : Fin 4 → α → ℝ) :
    (∑ i ∈ (univ : Finset (Fin 4 → α)).filter (fun i => q24 i),
      Matrix.det (Matrix.of fun a b : Fin 4 => f a (i b))) = q28 (fun a b => q36 (f a) (f b)) := by
  rw [q33]
  simp_rw [q32, q28, Int.cast_add, Int.cast_sub, Int.cast_mul, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have e1 := q38 f (Equiv.refl _)
  have e2 := q38 f (Equiv.swap (1 : Fin 4) 2)
  have e3 := q38 f ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap (1 : Fin 4) 2))
  simp [Equiv.swap_apply_def] at e1 e2 e3
  rw [e1,e2,e3]

end Hardinian.Four

namespace Hardinian.Four
open Finset

private noncomputable def q40 (n : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n+1), (n.choose i:ℝ) * F i

theorem q41 (n : ℕ) (F : ℕ → ℝ) :
    q40 (n+1) F = q40 n F + q40 n (fun i => F (i+1)) := by
  exact Finset.sum_choose_succ_mul (fun i _ => F i) n

theorem q42 (u v : ℕ) (F : ℕ → ℝ) :
    q40 u (fun i => q40 v (fun j => F (i+j))) = q40 (u+v) F := by
  induction u generalizing F with
  | zero => simp [q40]
  | succ u ih =>
    rw [q41, Nat.succ_add, q41, ih]
    congr 1
    simpa only [Nat.succ_add, Nat.succ_eq_add_one] using ih (fun s => F (s+1))

theorem q43 (n : ℕ) (F : ℕ → ℝ) :
    q40 n F = q40 n (fun i => F (n-i)) := by
  unfold q40
  rw [← sum_range_reflect (fun i => (n.choose i:ℝ) * F i)]
  apply sum_congr rfl
  intro i hi
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_symm (by simpa using mem_range.mp hi : i ≤ n)]

theorem q44 (u v : ℕ) :
    q40 u (fun i => q40 v (fun j => (q26 i j : ℝ))) =
      q40 (u+v) (fun s => (q26 u s : ℝ)) := by
  rw [q43 u, ← q42]
  unfold q40
  apply sum_congr rfl
  intro i hi
  obtain hi : i ≤ u := Nat.le_of_lt_succ (mem_range.mp hi)
  congr 1
  apply sum_congr rfl
  intro j _
  have h1 : u-i < j ↔ u < i+j := by omega
  have h2 : j < u-i ↔ i+j < u := by omega
  simp [q26,h1,h2]

/-- The signed q36 comparison for two different row lengths equals a single
central binomial q47. -/
theorem q45 (u v : ℕ) (huv : u ≤ v) :
    q40 u (fun i => q40 v (fun j => (q26 i j : ℝ))) =
      ∑ s ∈ Ioc u v, ((u+v).choose s : ℝ) := by
  rw [q44]
  let p := u+v
  have his (s : ℕ) : (q26 u s : ℝ) =
      (if u < s then (1:ℝ) else 0) - (if s < u then 1 else 0) := by
    rcases lt_trichotomy u s with h|h|h
    · simp [q26,h,not_lt_of_gt h]
    · simp [q26,h]
    · simp [q26,h,not_lt_of_gt h]
  simp_rw [his,q40,mul_sub,Finset.sum_sub_distrib]
  have ref := q43 p (fun s => if s < u then (1:ℝ) else 0)
  change _ = _ at ref
  unfold q40 at ref
  rw [ref]
  rw [← sum_sub_distrib]
  have eq1 : ∀ s ∈ range (p+1), p-s < u ↔ v < s := by
    intro s hs
    have hle : s ≤ p := Nat.le_of_lt_succ (mem_range.mp hs)
    dsimp [p] at *
    omega
  have eq2 : Ioc u v = (range (p+1)).filter (fun s => u < s ∧ s ≤ v) := by
    ext s
    simp [p]
    omega
  rw [eq2, sum_filter]
  apply sum_congr rfl
  intro s hs
  change _ - ((p.choose s:ℝ) * if p-s < u then 1 else 0) = _
  simp only [eq1 s hs]
  by_cases h : u < s <;> by_cases k : v < s <;> simp [p,h,k,show (s ≤ v) ↔ ¬ v < s by omega]
  omega

end Hardinian.Four

namespace Hardinian.Four
open Finset

private theorem q46 (k N : ℕ) (hk : k ≤ N) (F : ℕ → ℝ) :
    ∑ i : Fin (N+1), q18 k i.val * F i.val = q40 k F / 2^k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => q18 k i * F i)]
  rw [← Finset.sum_subset (f := fun i => q18 k i * F i)
       (range_mono (show k+1 ≤ N+1 by omega)) (by
         intro i _ hi
         simp only [mem_range, not_lt] at hi
         simp [q18,Nat.choose_eq_zero_of_lt (show k < i by omega)])]
  unfold q40
  rw [Finset.sum_div]
  exact sum_congr rfl (fun i _ => by unfold q18; ring)

private noncomputable def q47 (u v : ℕ) : ℝ :=
  (∑ s ∈ Ioc u v, ((u+v).choose s:ℝ)) / 2^(u+v)

theorem q48 (u v N : ℕ) (huv : u ≤ v) (hv : v ≤ N) :
    q36 (fun i : Fin (N+1) => q18 u i.val)
      (fun i : Fin (N+1) => q18 v i.val) = q47 u v := by
  unfold q36
  have hs (a b : Fin (N+1)) : q26 a b = q26 a.val b.val := by rfl
  simp_rw [hs]
  calc
    _ = ∑ a : Fin (N+1), q18 u a.val *
        (∑ b : Fin (N+1), q18 v b.val * (q26 a.val b.val : ℝ)) := by
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      exact sum_congr rfl (fun b _ => by ring)
    _ = ∑ a : Fin (N+1), (q18 u a.val *
        q40 v (fun j => (q26 a.val j : ℝ))) / 2^v := by
      apply sum_congr rfl
      intro a _
      rw [q46 v N hv (fun j => (q26 a.val j : ℝ))]
      ring
    _ = _ := by
      rw [← Finset.sum_div, q46 u N (huv.trans hv) (fun i => q40 v (fun j => (q26 i j:ℝ))), q45 u v huv]
      simp [q47,pow_add,div_div]

theorem q49 {N : ℕ} (g : q3) (hg : q17 g 0 ≤ N) :
    q19 N g = q28 (fun a b => q47 (N-q17 g a) (N-q17 g b)) := by
  classical
  unfold q19
  rw [if_pos hg]
  have ho : (univ : Finset (Fin 4 → Fin (N+1))).filter StrictMono =
      univ.filter (fun i => q24 i) := by ext i; simp [q25]
  rw [ho]
  change (∑ i ∈ (univ : Finset (Fin 4 → Fin (N+1))).filter (fun i => q24 i),
      Matrix.det (Matrix.of fun a b : Fin 4 => q18 (N-q17 g a) (i b).val)) = _
  rw [q39 (fun a (i : Fin (N+1)) => q18 (N-q17 g a) i.val)]
  unfold q28
  dsimp only
  have hp (a b : Fin 4) (hb : q17 g b ≤ q17 g a) :=
    q48 (N-q17 g a) (N-q17 g b) N (Nat.sub_le_sub_left hb N) (Nat.sub_le _ _)
  rw [hp 0 1 (by simp [q17]; omega), hp 2 3 (by simp [q17]; omega),
      hp 0 2 (by simp [q17]; omega), hp 1 3 (by simp [q17]; omega),
      hp 0 3 (by simp [q17]; omega), hp 1 2 (by simp [q17]; omega)]

end Hardinian.Four

namespace Hardinian.Four
open Filter Topology

private noncomputable def q50 (n : ℕ) := q18 (2*n) n

theorem q51 (p q : ℕ) :
    q18 (p+q) p = ((p+q).factorial:ℝ) /
      ((p.factorial:ℝ)*q.factorial * 2^(p+q)) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show p ≤ p+q by omega)
  rw [show p+q-p=q by omega] at h
  have eq : (((p+q).choose p : ℕ):ℝ)*p.factorial*q.factorial = (p+q).factorial := by
    exact_mod_cast h
  unfold q18
  rw [← eq]
  field_simp

theorem q52 (n : ℕ) :
    q50 n = ((2*n).factorial:ℝ) / ((n.factorial:ℝ)^2 * 2^(2*n)) := by
  unfold q50
  rw [two_mul, q51]
  ring

theorem q53 : Tendsto (fun n : ℕ => (n:ℝ) * q50 n ^ 2) atTop (𝓝 (1/Real.pi)) := by
  have h := Stirling.tendsto_self_div_two_mul_self_add_one.div Real.Wallis.tendsto_W_nhds_pi_div_two
    (show Real.pi/2 ≠ 0 by positivity)
  have hv : (1/2:ℝ)/(Real.pi/2) = 1/Real.pi := by ring
  rw [hv] at h
  apply h.congr
  intro n
  change ((n:ℝ)/(2*n+1)) / Real.Wallis.W n = _
  rw [q52, Real.Wallis.W_eq_factorial_ratio, show 4*n = (2*n)*2 by omega, pow_mul]
  field_simp
end Hardinian.Four

namespace Hardinian.Jets
open Filter Topology

/-- A Taylor expansion through degree two, with a locally continuous remainder. -/
private def q54 (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ h : ℝ → ℝ, ContinuousAt h 0 ∧
    ∀ᶠ x in 𝓝 (0:ℝ), f x = a+b*x+c*x^2+h x*x^3

theorem q55 (a : ℝ) : q54 (fun _ => a) a 0 0 := by
  refine ⟨fun _ => 0, continuousAt_const, ?_⟩
  filter_upwards with x
  ring

theorem q56 (a b : ℝ) : q54 (fun x => a+b*x) a b 0 := by
  refine ⟨fun _ => 0, continuousAt_const, ?_⟩
  filter_upwards with x
  ring

theorem q57 {f g a b c d e v} (hf : q54 f a b c) (hg : q54 g d e v) :
    q54 (fun x => f x+g x) (a+d) (b+e) (c+v) := by
  obtain ⟨h,hh,eh⟩ := hf
  obtain ⟨k,hk,ek⟩ := hg
  refine ⟨fun x => h x+k x, hh.add hk, ?_⟩
  filter_upwards [eh,ek] with x hx hy
  rw [hx,hy]
  ring

theorem q58 {f g a b c d e v} (hf : q54 f a b c) (hg : q54 g d e v) :
    q54 (fun x => f x-g x) (a-d) (b-e) (c-v) := by
  obtain ⟨h,hh,eh⟩ := hf
  obtain ⟨k,hk,ek⟩ := hg
  refine ⟨fun x => h x-k x, hh.sub hk, ?_⟩
  filter_upwards [eh,ek] with x hx hy
  rw [hx,hy]
  ring

theorem q59 {f g a b c d e v} (hf : q54 f a b c) (hg : q54 g d e v) :
    q54 (fun x => f x*g x) (a*d) (b*d+a*e) (c*d+b*e+a*v) := by
  obtain ⟨h,hh,eh⟩ := hf
  obtain ⟨k,hk,ek⟩ := hg
  refine ⟨fun x => b*v+c*e+c*v*x+
    h x*(d+e*x+v*x^2)+k x*(a+b*x+c*x^2)+h x*k x*x^3, ?_, ?_⟩
  · fun_prop
  · filter_upwards [eh,ek] with x hx hy
    rw [hx,hy]
    ring

theorem q60 (b : ℝ) : q54 (fun x => (1+b*x)⁻¹) 1 (-b) (b^2) := by
  refine ⟨fun x => -b^3 / (1+b*x), ?_, ?_⟩
  · fun_prop (disch := simp)
  · have h : ContinuousAt (fun x : ℝ => 1+b*x) 0 := by fun_prop
    filter_upwards [h.eventually_ne (show (1+b*(0:ℝ)) ≠ 0 by simp)] with x hx
    field_simp
    ring

theorem q61 {f c} (h : q54 f 0 0 c) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * f ((n:ℝ)⁻¹)) atTop (𝓝 c) := by
  obtain ⟨r,hr,e⟩ := h
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hl := (hr.tendsto.comp hi).mul hi
  rw [mul_zero] at hl
  have hv := tendsto_const_nhds (x := c) |>.add hl
  rw [add_zero] at hv
  apply hv.congr'
  filter_upwards [hi.eventually e,eventually_ge_atTop 1] with n hn hpos
  dsimp only [Function.comp_apply,Pi.add_apply,Pi.mul_apply]
  rw [hn]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp
  ring
end Hardinian.Jets

namespace Hardinian.Four
open Hardinian.Jets

private noncomputable def q62 (a b : ℕ) (x : ℝ) := (1+((a:ℝ)+b+1)/2*x) * (1+((a:ℝ)+1)*x)⁻¹
private noncomputable def q63 : ℕ → ℝ → ℝ
  | 0,_ => 1
  | b+1,x => q63 b x * q62 b 0 x
private noncomputable def q64 : ℕ → ℕ → ℝ → ℝ
  | 0,b,x => q63 b x
  | a+1,b,x => q64 a b x * q62 a b x

private noncomputable def q65 (a b : ℝ) := -((a-b)^2 + a+b)/4
private noncomputable def q66 (z : ℝ) := z*(z+1)*(2*z+1)/6
private noncomputable def q67 (a b : ℝ) := q65 a b ^ 2 / 2 - q66 (a+b)/8 + (q66 a+q66 b)/2

private theorem q68 (a b : ℕ) (f : ℝ → ℝ) (h : q54 f 1 (q65 a b) (q67 a b)) :
    q54 (fun x => f x * q62 a b x) 1 (q65 ((a:ℝ)+1) b) (q67 ((a:ℝ)+1) b) := by
  have r := Jets.q59 (q56 1 (((a:ℝ)+b+1)/2)) (q60 ((a:ℝ)+1))
  have q := Jets.q59 h r
  convert q using 1 <;> first | rfl | (simp [q67,q65,q66]; ring) | ring

private theorem q69 (b : ℕ) : q54 (q63 b) 1 (q65 b 0) (q67 b 0) := by
  induction b with
  | zero => simpa [q63,q65,q67,q66] using (q55 (1:ℝ))
  | succ b ih => simpa only [Nat.cast_succ,Nat.cast_zero, q63] using q68 b 0 (q63 b) (by simpa using ih)

theorem q70 (a b : ℕ) : q54 (q64 a b) 1 (q65 a b) (q67 a b) := by
  induction a with
  | zero =>
    convert q69 b using 1 <;> simp [q64,q65,q67,q66]
  | succ a ih => simpa only [Nat.cast_succ,q64] using q68 a b (q64 a b) ih

private theorem q71 (t a b : ℕ) (ht : 0 < t) :
    q18 ((t+(a+1))+(t+b)) (t+(a+1)) =
      q18 ((t+a)+(t+b)) (t+a) * q62 a b (t:ℝ)⁻¹ := by
  rw [q51, q51]
  rw [show t+(a+1)+(t+b) = (t+a+(t+b))+1 by omega,
    show t+(a+1) = (t+a)+1 by omega]
  simp only [Nat.factorial_succ, pow_succ, Nat.cast_add, Nat.cast_mul,Nat.cast_one,q62]
  have hn : (t:ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem q72 (t b : ℕ) (ht : 0 < t) :
    q18 ((t+b)+t) (t+b) = q50 t * q63 b (t:ℝ)⁻¹ := by
  induction b with
  | zero => simp [q63,q50,two_mul]
  | succ b ih =>
    simpa [q63,←mul_assoc,←ih] using q71 t b 0 ht

theorem q73 (t a b : ℕ) (ht : 0 < t) :
    q18 ((t+a)+(t+b)) (t+a) = q50 t * q64 a b (t:ℝ)⁻¹ := by
  induction a with
  | zero =>
    simp only [Nat.add_zero,q64]
    rw [Nat.add_comm t (t+b)]
    have he : q18 (t+b+t) t = q18 (t+b+t) (t+b) := by
      unfold q18
      rw [Nat.choose_symm_of_eq_add (show t+b+t = t+(t+b) by omega)]
    rw [he, q72 t b ht]
  | succ a ih =>
    rw [q71 t a b ht, ih]
    simp [q64,mul_assoc]
end Hardinian.Four

namespace Hardinian.Four
open Hardinian.Jets Finset Filter Topology

private noncomputable def kernel (a b : ℕ) (x : ℝ) := ∑ j ∈ Ioc a b, q64 j (a+b-j) x

theorem q74 (a b t : ℕ) (ht : 0 < t) :
    q47 (t+a) (t+b) = q50 t * kernel a b (t:ℝ)⁻¹ := by
  unfold q47 kernel
  rw [Finset.sum_div,mul_sum]
  symm
  refine sum_nbij' (·+t) (·-t) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simp only [mem_Ioc] at *; omega
  · intro x hx; simp only [mem_Ioc] at *; omega
  · intro x _; omega
  · intro x hx; simp only [mem_Ioc] at hx; omega
  · intro j hj
    simp only [mem_Ioc] at hj
    rw [← q73 t j (a+b-j) ht]
    change q18 _ _ = q18 _ _
    congr 1 <;> omega

private theorem q75 {s : Finset ℕ} {F : ℕ → ℝ → ℝ} {A B : ℕ → ℝ}
    (h : ∀ j ∈ s, q54 (F j) 1 (A j) (B j)) :
    q54 (fun x => ∑ j ∈ s, F j x) s.card (∑ j ∈ s, A j) (∑ j ∈ s, B j) := by
  induction s using Finset.induction_on with
  | empty => simpa using q55 (0:ℝ)
  | @insert j s hj ih =>
    have E := Jets.q57 (h j (by simp)) (ih (fun k hk => h k (by simp [hk])))
    simpa [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,add_comm (1:ℝ)]
      using E

private theorem q76 (P : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    ∑ j ∈ Ioc a b, (P j-P (j-1)) = P b-P a := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have he : Ioc a (b+1) = insert (b+1) (Ioc a b) := by ext j; simp only [mem_Ioc, mem_insert]; omega
    rw [he, Finset.sum_insert (by simp), ih]
    simp

private noncomputable def q77 (h j : ℝ) : ℝ :=
  -j*(3*h^2-6*h*j-3*h+4*j^2+6*j+2)/12
private noncomputable def q78 (h j : ℝ) : ℝ :=
  j*(15*h^4-60*h^3*j+30*h^3+120*h^2*j^2-15*h^2-120*h*j^3-120*h*j^2-60*h*j-30*h+
    48*j^4+120*j^3+160*j^2+120*j+32)/480
private noncomputable def q79 (a b : ℝ) := q77 (a+b) b-q77 (a+b) a
private noncomputable def q80 (a b : ℝ) := q78 (a+b) b-q78 (a+b) a

theorem q81 (a b : ℕ) (hab : a ≤ b) :
    q54 (kernel a b) ((b:ℝ)-a) (q79 a b) (q80 a b) := by
  have h := q75 (s := Ioc a b) (F := fun j => q64 j (a+b-j))
    (A := fun j => q65 j (a+b-j:ℕ)) (B := fun j => q67 j (a+b-j:ℕ))
    (fun j _ => q70 j (a+b-j))
  have h1 (j : ℕ) (hj : j ∈ Ioc a b) :
      q65 j (a+b-j:ℕ) = q77 (a+b) j - q77 (a+b) (j-1:ℕ) := by
    obtain ⟨hja,hjb⟩ := mem_Ioc.mp hj
    rw [Nat.cast_sub (by omega : j ≤ a+b),Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    unfold q77 q65
    ring
  have h2 (j : ℕ) (hj : j ∈ Ioc a b) :
      q67 j (a+b-j:ℕ) = q78 (a+b) j - q78 (a+b) (j-1:ℕ) := by
    obtain ⟨hja,hjb⟩ := mem_Ioc.mp hj
    rw [Nat.cast_sub (by omega : j ≤ a+b),Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    unfold q78 q67 q65 q66
    ring
  rw [sum_congr rfl h1, sum_congr rfl h2, q76 (fun j => q77 (a+b) j) a b hab,
    q76 (fun j => q78 (a+b) j) a b hab] at h
  change q54 (fun x => ∑ j ∈ Ioc a b, q64 j (a+b-j) x) _ _ _
  simpa [q79,q80,Nat.cast_sub hab] using h

private noncomputable def q82 (a b c d : ℕ) (x : ℝ) :=
  kernel a b x * kernel c d x - kernel a c x * kernel b d x + kernel a d x * kernel b c x

set_option maxHeartbeats 2500000 in
theorem q83 (a b c d : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    q54 (q82 a b c d) 0 0
      (((b:ℝ)-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)/24) := by
  have h := Jets.q57 (Jets.q58
    (Jets.q59 (q81 a b hab) (q81 c d hcd))
    (Jets.q59 (q81 a c (hab.trans hbc)) (q81 b d (hbc.trans hcd))))
    (Jets.q59 (q81 a d ((hab.trans hbc).trans hcd)) (q81 b c hbc))
  convert h using 1 <;> first | rfl | (dsimp only [q79,q80,q77,q78]; ring) | ring


theorem q84 (a b : ℝ) : q79 a b = (a-b)*((a-b)^2+3*(a+b)+2)/12 := by
  unfold q79 q77
  ring

theorem q85 (a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Ioc a b, q65 j (a+b-j:ℕ)) = q79 a b := by
  have h1 (j : ℕ) (hj : j ∈ Ioc a b) :
      q65 j (a+b-j:ℕ) = q77 (a+b) j - q77 (a+b) (j-1:ℕ) := by
    obtain ⟨hja,hjb⟩ := mem_Ioc.mp hj
    rw [Nat.cast_sub (by omega : j ≤ a+b),Nat.cast_sub (by omega : 1 ≤ j)]
    push_cast
    unfold q77 q65
    ring
  rw [sum_congr rfl h1, q76 (fun j => q77 (a+b) j) a b hab]
  rfl

end Hardinian.Four

namespace Hardinian.Four
open Filter Topology

/-- The q86 half of the registered four-row binomial-minor asymptotic. -/
theorem q86 (g : q3) :
    Tendsto (fun n : ℕ => (n:ℝ)^3 * q19 (n-2) g) atTop
      (𝓝 (q6 g / (24*Real.pi))) := by
  obtain ⟨x,y,z,w⟩ := g
  let g : q3 := (x,y,z,w)
  let D := x+y+z+w+3
  let a := w+1
  let b := w+z+2
  let c := w+z+y+3
  have hjet := q83 0 a b c (by omega) (by dsimp [a,b]; omega) (by dsimp [b,c]; omega)
  have hc : (((a:ℝ)-0)*(b-0)*(c-0)*(b-a)*(c-a)*(c-b)/24) = q6 g/24 := by
    dsimp [a,b,c,q6,q4,g]
    push_cast
    ring
  have hj := Jets.q61 hjet
  rw [Nat.cast_zero, hc] at hj
  have hcombined := q53.mul hj
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hr := (tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := ((D+2:ℕ):ℝ))).mul hi)
  have hl := (hr.pow 3).mul hcombined
  convert (tendsto_add_atTop_iff_nat (D+2)).mp (hl.congr' ?_) using 1
  · simp; ring
  filter_upwards [eventually_ge_atTop 1] with t ht
  have tm : (t:ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  change (1+((D+2:ℕ):ℝ)*(t:ℝ)⁻¹)^3 *
    (((t:ℝ)*q50 t^2)*(t^2 * q82 0 a b c (t:ℝ)⁻¹)) =
      ((t+(D+2):ℕ):ℝ)^3 * q19 (t+(D+2)-2) g
  rw [show t+(D+2)-2=t+D by omega, q49 g (by dsimp [D,g,q17]; omega)]
  dsimp only [q28,q82]
  have h0 : t+D-q17 g 0=t+0 := by dsimp [D,g,q17]; omega
  have h1 : t+D-q17 g 1=t+a := by dsimp [D,g,q17,a]; omega
  have h2 : t+D-q17 g 2=t+b := by dsimp [D,g,q17,b]; omega
  have h3 : t+D-q17 g 3=t+c := by dsimp [D,g,q17,c]; omega
  rw [h0,h1,h2,h3]
  simp_rw [q74 _ _ _ ht]
  push_cast
  field_simp

end Hardinian.Four

namespace Hardinian.Four

theorem q87 (t : ℕ) : 0 < q50 t := by
  rw [q52]
  positivity

theorem q88 (n i : ℕ) : 0 ≤ q18 n i := by unfold q18; positivity

theorem q89 (t k j : ℕ) : q18 (2*t+k) j ≤ q50 t := by
  induction k generalizing j with
  | zero =>
    simp only [Nat.add_zero]
    unfold q18 q50
    unfold q18
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_centralBinom j t
  | succ k ih =>
    change q18 ((2*t+k)+1) j ≤ _
    cases j with
    | zero =>
      calc
        q18 ((2*t+k)+1) 0 = q18 (2*t+k) 0 / 2 := by
          simp [q18,pow_succ]; ring
        _ ≤ q18 (2*t+k) 0 := by linarith [q88 (2*t+k) 0]
        _ ≤ _ := ih 0
    | succ j =>
      have eq : q18 ((2*t+k)+1) (j+1) =
          (q18 (2*t+k) j + q18 (2*t+k) (j+1))/2 := by
        unfold q18
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      rw [eq]
      linarith [ih j,ih (j+1)]

theorem q90 (t a b : ℕ) (ht : 0 < t) : |q64 a b (t:ℝ)⁻¹| ≤ 1 := by
  have he := q73 t a b ht
  have hm := q89 t (a+b) (t+a)
  rw [show 2*t+(a+b)=(t+a)+(t+b) by omega, he] at hm
  have hpos := q87 t
  have hn := q88 ((t+a)+(t+b)) (t+a)
  rw [he] at hn
  have h : 0 ≤ q64 a b (t:ℝ)⁻¹ := nonneg_of_mul_nonneg_right hn hpos
  rw [abs_of_nonneg h]
  nlinarith
end Hardinian.Four

namespace Hardinian.Four

private def q91 (t f p k h : ℝ) : Prop :=
  |t*(f-1)| ≤ k*h ∧ |t^2*(f-1)-t*p| ≤ k*(h^3+h^2)

private theorem q92 {t f r p s k h : ℝ} (h0 : q91 t f p k h)
    (hf : |f| ≤ 1) (_hh : 0 ≤ h) (hk : k ≤ h)
    (hr : |t*(r-1)| ≤ h) (hr' : |t^2*(r-1)-t*s| ≤ h^2) :
    q91 t (f*r) (p+s) (k+1) h := by
  obtain ⟨h1,h2⟩ := h0
  constructor
  · rw [show t*(f*r-1)=t*(f-1)+f*(t*(r-1)) by ring]
    calc
      _ ≤ |t*(f-1)| + |f| * |t*(r-1)| := by
        rw [← abs_mul]
        exact abs_add_le _ _
      _ ≤ k*h + 1*h := add_le_add h1 (mul_le_mul hf hr (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  · rw [show t^2*(f*r-1)-t*(p+s) = (t^2*(f-1)-t*p) + (t*(f-1))*(t*(r-1)) +
        (t^2*(r-1)-t*s) by ring]
    calc
      _ ≤ (|t^2*(f-1)-t*p| + |t*(f-1)| *|t*(r-1)|) + |t^2*(r-1)-t*s| := by
        grw [abs_add_le, abs_add_le]
        rw [abs_mul]
      _ ≤ (k*(h^3+h^2)+(k*h)*h)+h^2 := by
        exact add_le_add (add_le_add h2 (mul_le_mul h1 hr (abs_nonneg _)
          ((abs_nonneg _).trans h1))) hr'
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg h)]

private theorem q93 (t a b : ℕ) (ht : 0<t) (H : ℝ) (hH : (a:ℝ)+b+1 ≤ H) :
    let s := ((b:ℝ)-a-1)/2
    |(t:ℝ)*(q62 a b (t:ℝ)⁻¹-1)| ≤ H ∧
      |(t:ℝ)^2*(q62 a b (t:ℝ)⁻¹-1)-t*s| ≤ H^2 := by
  dsimp only
  let d : ℝ := a+1
  let s : ℝ := ((b:ℝ)-a-1)/2
  let T : ℝ := t
  have ht' : 0 < T := by dsimp [T]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have htd : 0 < T+d := by positivity
  have hT : |T/(T+d)| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact (div_le_one htd).mpr (by linarith)
  have hs : |s| ≤ H := by dsimp [s]; apply abs_le.mpr; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have hdH : |d| ≤ H := by rw [abs_of_pos hd]; dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) b]
  have h : q62 a b T⁻¹ = 1+s/(T+d) := by
    unfold q62
    dsimp [s,d,T] at *
    field_simp
    ring
  constructor
  · change |T*(q62 a b T⁻¹-1)| ≤ H
    rw [h, show T*(1+s/(T+d)-1) = s*(T/(T+d)) by ring, abs_mul]
    simpa using mul_le_mul hs hT (abs_nonneg _) ((abs_nonneg _).trans hs)
  · change |T^2*(q62 a b T⁻¹-1)-T*s| ≤ H^2
    rw [h, show T^2*(1+s/(T+d)-1)-T*s = -(s*d)*(T/(T+d)) by field_simp; ring,
      abs_mul, abs_neg, abs_mul]
    have hH0 := (abs_nonneg _).trans hs
    simpa [pow_two] using mul_le_mul (mul_le_mul hs hdH (abs_nonneg _) hH0) hT (abs_nonneg _) (mul_nonneg hH0 hH0)

private theorem q94 (t a b : ℕ) (H : ℝ) (ht : 0<t) (hh : (a:ℝ)+b+1 ≤ H)
    (h : q91 t (q64 a b (t:ℝ)⁻¹) (q65 a b) (a+b) H) :
    q91 t (q64 (a+1) b (t:ℝ)⁻¹) (q65 ((a:ℝ)+1) b) (a+b+1) H := by
  obtain ⟨h1,h2⟩ := q93 t a b ht H hh
  have p := q92 h (q90 t a b ht) (by linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b] : 0 ≤ H)
    (by linarith : (a:ℝ)+b ≤ H) h1 h2
  convert p using 1 <;> first | rfl | (unfold q65; ring)

private theorem q95 (t a : ℕ) (ht : 0<t) : q64 0 a (t:ℝ)⁻¹ = q64 a 0 (t:ℝ)⁻¹ := by
  apply mul_left_cancel₀ (q87 t).ne'
  rw [←q73 t 0 a ht,←q73 t a 0 ht]
  simp only [Nat.add_zero]
  unfold q18
  rw [Nat.add_comm t (t+a),Nat.choose_symm_of_eq_add (show t+a+t = t+(t+a) by omega)]

theorem q96 (t a b : ℕ) (H : ℝ) (ht : 0<t) (hh : (a:ℝ)+b+1 ≤ H) :
    |(t:ℝ)*(q64 a b (t:ℝ)⁻¹-1)| ≤ (a+b:ℝ)*H ∧
    |(t:ℝ)^2*(q64 a b (t:ℝ)⁻¹-1)-t*q65 a b| ≤ (a+b:ℝ)*(H^3+H^2) := by
  change q91 _ _ _ _ _
  have base (u : ℕ) (hu : (u:ℝ)+1 ≤ H) :
      q91 t (q64 u 0 (t:ℝ)⁻¹) (q65 u 0) u H := by
    induction u with
    | zero => simp [q91,q65,q64,q63]
    | succ u ih =>
      simpa using q94 t u 0 H ht (by push_cast at hu; simp; linarith)
        (by simpa using ih (by push_cast at hu; linarith))
  induction a with
  | zero =>
    rw [q95 _ _ ht]
    simpa [q65] using base b (by simpa using hh)
  | succ a ih =>
    have hh' : (a:ℝ)+b+1 ≤ H := by push_cast at hh; linarith
    simpa [add_assoc,add_comm,add_left_comm] using q94 t a b H ht hh' (ih hh')

end Hardinian.Four

namespace Hardinian.Four
open Finset

private theorem q97 (a b : ℕ) (hab : a ≤ b) (f : ℕ → ℝ) (Z : ℝ)
    (h : ∀ j ∈ Ioc a b, |f j| ≤ Z) :
    |∑ j ∈ Ioc a b, f j| ≤ ((b:ℝ)-a)*Z := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [nsmul_eq_mul,Nat.cast_sub hab] using
    (Ioc a b).sum_le_card_nsmul (fun j => |f j|) Z h

theorem q98 (t a b : ℕ) (ht : 0<t) (hab : a ≤ b) (H : ℝ)
    (hH : (a:ℝ)+b+1 ≤ H) :
    |(t:ℝ)*(kernel a b (t:ℝ)⁻¹-((b:ℝ)-a))| ≤ H^3 ∧
    |(t:ℝ)^2*(kernel a b (t:ℝ)⁻¹-((b:ℝ)-a)) - t*q79 a b| ≤ 2*H^5 := by
  let S := Ioc a b
  let F (j : ℕ) := q64 j (a+b-j) (t:ℝ)⁻¹
  let p (j : ℕ) := q65 j (a+b-j:ℕ)
  have hv : (∑ _j ∈ S, (1:ℝ)) = (b:ℝ)-a := by simp [S,Nat.cast_sub hab]
  have hd : kernel a b (t:ℝ)⁻¹ - ((b:ℝ)-a) = ∑ j ∈ S, (F j-1) := by
    rw [sum_sub_distrib,hv]; rfl
  have h0 : 1 ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]
  have hl : (b:ℝ)-a ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) a]
  have hbnd (j : ℕ) (hj : j ∈ S) :
      |(t:ℝ)*(F j-1)| ≤ H^2 ∧ |(t:ℝ)^2*(F j-1)-t*p j| ≤ 2*H^4 := by
    have Hjb := (mem_Ioc.mp hj).2
    have e : (j:ℝ)+(a+b-j:ℕ) = (a:ℝ)+b := by push_cast [Nat.cast_sub (by omega : j ≤ a+b)]; ring
    have bs := q96 t j (a+b-j) H ht (by rw [e]; exact hH)
    rw [e] at bs
    constructor
    · apply bs.1.trans
      calc
        _ ≤ H*H := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        _ = _ := by ring
    · apply bs.2.trans
      calc
        _ ≤ H*(H^3+H^2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (show 0≤H-1 by linarith) (show 0≤H^3 by positivity)]
  constructor
  · rw [hd,mul_sum]
    apply (q97 a b hab _ (H^2) (fun j hj => (hbnd j hj).1)).trans
    calc
      _ ≤ H*H^2 := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring
  · rw [hd,← q85 a b hab, mul_sum, mul_sum, ← sum_sub_distrib]
    apply (q97 a b hab _ (2*H^4) (fun j hj => (hbnd j hj).2)).trans
    calc
      _ ≤ H*(2*H^4) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by ring

end Hardinian.Four

namespace Hardinian.Four

private theorem q99 {t f g a b p q H : ℝ}
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hH : 0 ≤ H)
    (e1 : |t*(f-a)| ≤ H^3) (e2 : |t*(g-b)| ≤ H^3)
    (e3 : |t^2*(f-a)-t*p| ≤ 2*H^5) (e4 : |t^2*(g-b)-t*q| ≤ 2*H^5) :
    |t^2*(f*g-a*b)-t*(a*q+b*p)| ≤ 5*H^6 := by
  have he : t^2*(f*g-a*b)-t*(a*q+b*p) =
      (t*(f-a))*(t*(g-b)) + a*(t^2*(g-b)-t*q) + b*(t^2*(f-a)-t*p) := by ring
  rw [he]
  calc
    _ ≤ (|t*(f-a)| * |t*(g-b)| + |a| * |t^2*(g-b)-t*q|) + |b| * |t^2*(f-a)-t*p| := by
      grw [abs_add_le, abs_add_le]
      simp only [abs_mul, le_refl]
    _ ≤ (H^3*H^3 + H*(2*H^5)) + H*(2*H^5) := by
      exact add_le_add (add_le_add
        (mul_le_mul e1 e2 (abs_nonneg _) (by positivity))
        (mul_le_mul ha e4 (abs_nonneg _) hH))
        (mul_le_mul hb e3 (abs_nonneg _) hH)
    _ = _ := by ring

theorem q100 (t a b c d : ℕ) (ht : 0<t) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (H : ℝ) (hH : 2*(d:ℝ)+1 ≤ H) :
    |(t:ℝ)^2 * q82 a b c d (t:ℝ)⁻¹| ≤ 15 * H^6 := by
  let K (i j : ℕ) := kernel i j (t:ℝ)⁻¹
  let E (i j k l : ℕ) := (t:ℝ)^2*(K i j*K k l - ((j:ℝ)-i)*(l-k)) -
      t*(((j:ℝ)-i)*q79 k l + ((l:ℝ)-k)*q79 i j)
  have bound (i j k l : ℕ) (hij : i ≤ j) (hkl : k ≤ l) (hjd : j ≤ d) (hld : l ≤ d) :
      |E i j k l| ≤ 5*H^6 := by
    have hi : (i:ℝ) ≤ j := by exact_mod_cast hij
    have hk : (k:ℝ) ≤ l := by exact_mod_cast hkl
    have hj : (j:ℝ) ≤ d := by exact_mod_cast hjd
    have hl : (l:ℝ) ≤ d := by exact_mod_cast hld
    have f := q98 t i j ht hij H (by linarith)
    have g := q98 t k l ht hkl H (by linarith)
    apply q99 _ _ (by linarith [Nat.cast_nonneg (α:=ℝ) d]) f.1 g.1 f.2 g.2
    · rw [abs_of_nonneg (by linarith)]; linarith [Nat.cast_nonneg (α:=ℝ) i]
    · rw [abs_of_nonneg (by linarith)]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have decomp : (t:ℝ)^2 * q82 a b c d (t:ℝ)⁻¹ = E a b c d - E a c b d + E a d b c := by
    dsimp [E,K,q82]
    simp only [q84]
    ring
  rw [decomp]
  calc
    _ ≤ (|E a b c d| + |E a c b d|) + |E a d b c| := by
      have h : |E a b c d - E a c b d| ≤ |E a b c d| + |E a c b d| := by simpa [sub_eq_add_neg] using abs_add_le (E a b c d) (-E a c b d)
      exact (abs_add_le _ _).trans (add_le_add_left h _)
    _ ≤ (5*H^6+5*H^6)+5*H^6 :=
      add_le_add (add_le_add (bound a b c d hab hcd (hbc.trans hcd) le_rfl)
        (bound a c b d (hab.trans hbc) (hbc.trans hcd) hcd le_rfl))
        (bound a d b c ((hab.trans hbc).trans hcd) hbc le_rfl hcd)
    _ = _ := by ring
end Hardinian.Four

namespace Hardinian.Four

private theorem q101 (u v : ℕ) : |q47 u v| ≤ 1 := by
  unfold q47
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
  exact_mod_cast (show ∑ s ∈ Finset.Ioc u v, (u+v).choose s ≤ 2^(u+v) by
    rw [← Nat.sum_range_choose]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_Ioc] at hi
      simp only [Finset.mem_range]
      omega
    · intros; positivity)

private theorem q102 (N : ℕ) (g : q3) : |q19 N g| ≤ 3 := by
  by_cases hg : q17 g 0 ≤ N
  · rw [q49 g hg]
    let A (i j : Fin 4) := q47 (N-q17 g i) (N-q17 g j)
    change |A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2| ≤ 3
    have h (i j k l : Fin 4) : |A i j * A k l| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (q101 (N-q17 g i) (N-q17 g j))
        (q101 (N-q17 g k) (N-q17 g l)) (abs_nonneg _) zero_le_one
    linarith [abs_add_le (A 0 1 * A 2 3 - A 0 2 * A 1 3) (A 0 3 * A 1 2),
      abs_sub (A 0 1 * A 2 3) (A 0 2 * A 1 3), h 0 1 2 3, h 0 2 1 3, h 0 3 1 2]
  · simp [q19, hg]

private theorem q103 (x y z w t : ℕ) (ht : 0<t) :
    q19 (t+(x+y+z+w+3)) (x,y,z,w) =
      q50 t ^ 2 * q82 0 (w+1) (w+z+2) (w+z+y+3) (t:ℝ)⁻¹ := by
  let D := x+y+z+w+3
  let g : q3 := (x,y,z,w)
  change q19 (t+D) g = _
  rw [q49 g (by dsimp [D,g,q17]; omega)]
  dsimp only [q28,q82]
  have h0 : t+D-q17 g 0=t+0 := by dsimp [D,g,q17]; omega
  have h1 : t+D-q17 g 1=t+(w+1) := by dsimp [D,g,q17]; omega
  have h2 : t+D-q17 g 2=t+(w+z+2) := by dsimp [D,g,q17]; omega
  have h3 : t+D-q17 g 3=t+(w+z+y+3) := by dsimp [D,g,q17]; omega
  rw [h0,h1,h2,h3]
  simp_rw [q74 _ _ _ ht]
  ring

set_option maxHeartbeats 500000 in
theorem q104 : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 6 ≤ n → ∀ g : q3,
    |(n:ℝ)^3 * q19 (n-2) g| ≤ C*q20 g := by
  obtain ⟨L,hL⟩ := q53.bddAbove_range
  have hbound (t : ℕ) : (t:ℝ)*q50 t ^ 2 ≤ L := hL (Set.mem_range_self t)
  have hL0 : 0 ≤ L := by simpa using hbound 0
  refine ⟨10^10*(L+1), by positivity, ?_⟩
  intro n hn g
  obtain ⟨x,y,z,w⟩ := g
  let D := x+y+z+w+3
  let P := ((x:ℝ)+1)*(y+1)*(z+1)*(w+1)
  have hp : (x+y+z+w+1:ℕ) ≤ (x+1)*(y+1)*(z+1)*(w+1) := by
    ring_nf
    omega
  have hpr : (x:ℝ)+y+z+w+1 ≤ P := by dsimp [P]; exact_mod_cast hp
  have hP : 1 ≤ P := by
    linarith only [hpr,Nat.cast_nonneg (α:=ℝ) x,Nat.cast_nonneg (α:=ℝ) y,
      Nat.cast_nonneg (α:=ℝ) z,Nat.cast_nonneg (α:=ℝ) w]
  have hheight : q20 (x,y,z,w) = P^16 := by simp [P,q20,mul_pow]
  rw [hheight]
  by_cases hs : n ≤ 2*(D+2)
  · have hn' : (n:ℝ) ≤ 10*P := by
      dsimp [D] at hs
      have h : (n:ℝ) ≤ 2*((x:ℝ)+y+z+w+3+2) := by exact_mod_cast hs
      linarith only [h,hpr,hP]
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ)^3 by positivity)]
    calc
      _ ≤ (10*P)^3 * 3 := mul_le_mul (by gcongr) (q102 _ _) (abs_nonneg _) (by positivity)
      _ = 3000*P^3 := by generalize P = a; ring
      _ ≤ (10^10*(L+1))*P^16 :=
        mul_le_mul (by linarith only [hL0]) (pow_le_pow_right₀ hP (by decide)) (by positivity) (by positivity)
  · let t := n-2-D
    have ht : 0<t := by dsimp [t]; omega
    have hnt : n-2=t+D := by dsimp [t]; omega
    have hn2 : (n:ℝ) ≤ 2*t := by exact_mod_cast (show n ≤ 2*t by dsimp [t]; omega)
    let F := q82 0 (w+1) (w+z+2) (w+z+y+3) (t:ℝ)⁻¹
    have hf : |(t:ℝ)^2*F| ≤ 15*(10*P)^6 := by
      apply q100 _ _ _ _ _ ht (by omega) (by omega) (by omega)
      push_cast
      linarith only [hpr,hP,Nat.cast_nonneg (α:=ℝ) x]
    rw [hnt, q103 _ _ _ _ _ ht]
    change |(n:ℝ)^3 * (q50 t^2 * F)| ≤ _
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ)^3 by positivity)]
    calc
      _ ≤ (2*(t:ℝ))^3 * |q50 t^2 * F| := by gcongr
      _ = 8 * ((t:ℝ)*q50 t^2) * |(t:ℝ)^2*F| := by
        simp only [abs_mul, abs_of_nonneg (sq_nonneg (q50 t)), abs_of_nonneg (sq_nonneg (t:ℝ))]
        generalize (t:ℝ) = u
        generalize q50 t = v
        generalize |F| = c
        ring
      _ ≤ (8*L)*(15*(10*P)^6) :=
        mul_le_mul (by linarith only [hbound t]) hf (abs_nonneg _) (by positivity)
      _ = (120000000*L)*P^6 := by generalize P = a; ring
      _ ≤ (10^10*(L+1))*P^16 :=
        mul_le_mul (by linarith only [hL0]) (pow_le_pow_right₀ hP (by decide)) (by positivity) (by positivity)
end Hardinian.Four

/-- The registered limit follows from the exact weighted array enumeration alone. -/
theorem Hardinian.limit_of_enumeration (h : OMA.R_oeis_a365468_R1.q22) :
    type_of% @OMA.S_oeis_a365468.main :=
  OMA.R_oeis_a365468_R1.main h ⟨Hardinian.Four.q86, Hardinian.Four.q104⟩


namespace Hardinian.Enumeration
open Finset
abbrev q105 (N : ℕ) := {k : Fin 4 → Fin (N+1) // StrictMono k}
abbrev q106 (N : ℕ) := {g : q3 // q17 g 0 ≤ N}

def q107 (N : ℕ) (g : q106 N) : q105 N := by
  let k (i : Fin 4) : Fin (N+1) := ⟨N-q17 g.val i, by omega⟩
  refine ⟨k,Fin.strictMono_iff_lt_succ.mpr ?_⟩
  obtain ⟨⟨x,y,z,w⟩,hg⟩ := g
  intro i
  dsimp [q17] at hg
  fin_cases i <;> change N - _ < N - _ <;> dsimp [q17] <;> omega

def q108 (N : ℕ) (k : q105 N) : q106 N := by
  let t := k.val
  have h0 : (t 0).val < (t 1).val := k.property (by decide : (0:Fin 4)<1)
  have h1 : (t 1).val < (t 2).val := k.property (by decide : (1:Fin 4)<2)
  have h2 : (t 2).val < (t 3).val := k.property (by decide : (2:Fin 4)<3)
  have hn := (t 3).isLt
  refine ⟨(N-(t 3).val,(t 3).val-(t 2).val-1,(t 2).val-(t 1).val-1,(t 1).val-(t 0).val-1),?_⟩
  dsimp [q17]
  omega

def q109 (N : ℕ) : q106 N ≃ q105 N where
  toFun := q107 N
  invFun := q108 N
  left_inv := by
    rintro ⟨⟨x,y,z,w⟩,hg⟩
    apply Subtype.ext
    dsimp [q17] at hg
    dsimp [q108,q107,q17]
    apply Prod.ext <;> dsimp
    · omega
    apply Prod.ext <;> dsimp
    · omega
    apply Prod.ext <;> dsimp <;> omega
  right_inv := by
    intro k
    have a : (k.val 0).val < (k.val 1).val := k.property (by decide : (0:Fin 4)<1)
    have b : (k.val 1).val < (k.val 2).val := k.property (by decide : (1:Fin 4)<2)
    have c : (k.val 2).val < (k.val 3).val := k.property (by decide : (2:Fin 4)<3)
    have h := (k.val 3).isLt
    apply Subtype.ext
    funext i
    apply Fin.ext
    fin_cases i <;> dsimp [q108,q107,q17] <;> omega

noncomputable def q110 (N : ℕ) (k : q105 N) : ℝ :=
  ∑ i ∈ (univ : Finset (Fin 4 → Fin (N+1))).filter StrictMono,
    (Matrix.of fun a b : Fin 4 => (((k.val a).val.choose (i b).val):ℝ)).det

theorem q111 (N : ℕ) (g : q106 N) :
    q110 N (q107 N g) = (2:ℝ)^(∑ a, ((q107 N g).val a).val) * q19 N g := by
  unfold q110 q19
  rw [if_pos g.property, mul_sum]
  apply sum_congr rfl
  intro i _
  let k := (q107 N g).val
  let A := Matrix.of fun a b : Fin 4 => q18 (k a).val (i b).val
  have H := Matrix.det_mul_column (fun a => (2:ℝ)^(k a).val) A
  rw [prod_pow_eq_pow_sum] at H
  change _ = (2:ℝ)^(∑ a, (k a).val) * A.det
  rw [← H]
  congr 1
  ext a b
  dsimp [A,k,Matrix.of_apply,q18,q107]
  field_simp

end Hardinian.Enumeration

namespace Hardinian.Enumeration
open Finset

private def q112 (g : q3) := 4*g.1+3*g.2.1+2*g.2.2.1+g.2.2.2+6

private theorem q113 (g : q3) : q5 g = (4^(q112 g):ℝ)⁻¹ := by
  obtain ⟨x,y,z,w⟩ := g
  dsimp [q5, q112]
  rw [show (1/256:ℝ) = (4⁻¹:ℝ)^4 by norm_num,
      show (1/64:ℝ) = (4⁻¹:ℝ)^3 by norm_num,
      show (1/16:ℝ) = (4⁻¹:ℝ)^2 by norm_num, one_div]
  simp only [←pow_mul]
  rw [←pow_add, ←pow_add, ←pow_add, ←pow_add, inv_pow]
  congr 2
  omega

private theorem q114 (N : ℕ) (g : q106 N) :
    (∑ i, ((q107 N g).val i).val) + q112 g.val = 4*N := by
  obtain ⟨⟨x,y,z,w⟩,hg⟩ := g
  dsimp [q17] at hg
  rw [Fin.sum_univ_four]
  dsimp [q107,q17,q112]
  omega

private theorem q115 (N : ℕ) (g : q106 N) :
    q110 N (q107 N g)^2 = (256:ℝ)^N * (q5 g.val * q19 N g.val^2) := by
  let s := ∑ i, ((q107 N g).val i).val
  have hh : (4:ℝ)^s * 4^q112 g.val = 256^N := by
    rw [←pow_add, q114, pow_mul]; norm_num
  rw [q111, mul_pow, q113, ← hh]
  change ((2:ℝ)^s)^2 * _ = _
  rw [←pow_mul, Nat.mul_comm s 2, pow_mul]
  norm_num
  field_simp

noncomputable def q116 (N : ℕ) : ℝ := ∑ k : q105 N, q110 N k^2

/-- The unweighted finite square-sum matches the infinite normalized four-gap formula exactly. -/
theorem q117 (N : ℕ) : q116 N =
    (256:ℝ)^N * ∑' g : q3, q5 g * q19 N g^2 := by
  classical
  let F (g : q3) := q5 g * q19 N g^2
  have hs : Function.support F ⊆ {g | q17 g 0 ≤ N} := by
    intro g hg
    by_contra h
    exact hg (by simp [F,q19,show ¬ q17 g 0 ≤ N from h])
  calc
    q116 N = ∑' k : q105 N, q110 N k^2 := (tsum_fintype _).symm
    _ = ∑' g : q106 N, q110 N ((q109 N) g)^2 := ((q109 N).tsum_eq _).symm
    _ = ∑' g : q106 N, (256:ℝ)^N * F g.val := tsum_congr (q115 N)
    _ = (256:ℝ)^N * ∑' g : q106 N, F g.val := tsum_mul_left
    _ = _ := congrArg (fun z : ℝ => (256:ℝ)^N*z) (tsum_subtype_eq_of_support_subset hs)

theorem q118 (h : ∀ n : ℕ, 6 ≤ n → (OMA.S_oeis_a365468.a n:ℝ) = q116 (n-2)) :
    OMA.R_oeis_a365468_R1.q22 := by
  intro n hn
  rw [h n hn, q117]
  congr 1
  rw [eq_div_iff (by positivity)]
  rw [show (4:ℝ)^8 = 256^2 by norm_num, ←pow_add, Nat.sub_add_cancel (by omega)]

end Hardinian.Enumeration


namespace Hardinian.Enumeration
open Finset Matrix

private noncomputable def q119 (N : ℕ) :
    q105 N × Equiv.Perm (Fin 4) ≃ {x : Fin 4 → Fin (N+1) // Function.Injective x} where
  toFun t := ⟨t.1.val ∘ t.2, t.1.property.injective.comp t.2.injective⟩
  invFun x := (⟨x.val ∘ Tuple.sort x.val, (Tuple.monotone_sort x.val).strictMono_of_injective
      (x.property.comp (Tuple.sort x.val).injective)⟩, (Tuple.sort x.val).symm)
  left_inv := by
    rintro ⟨k,σ⟩
    have he : σ.symm = Tuple.sort (k.val ∘ σ) := by
      apply Tuple.eq_sort_iff.mpr
      refine ⟨?_,?_⟩
      · simpa [Function.comp_def] using k.property.monotone
      · intro i j hij h
        simp at h
        exact (hij.ne (k.property.injective h)).elim
    simp only [← he, Equiv.symm_symm, Prod.mk.injEq, and_true]
    ext i
    simp
  right_inv := by
    intro x
    apply Subtype.ext
    funext i
    simp

private theorem q120 {N : ℕ} (A : Matrix (Fin 4) (Fin (N+1)) ℝ)
    (B : Matrix (Fin (N+1)) (Fin 4) ℝ) :
    (A*B).det = ∑ k : Fin 4 → Fin (N+1), (∏ i, A i (k i))*(B.submatrix k id).det := by
  let D := (Matrix.detRowAlternating : (Fin 4 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℝ).toMultilinearMap
  have h : A*B = fun i => ∑ j, A i j • B j := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [h]
  change D (fun i => ∑ j, A i j • B j) = _
  rw [D.map_sum]
  apply sum_congr rfl
  intro k _
  exact D.map_smul_univ _ _

theorem q121 {N : ℕ} (A : Matrix (Fin 4) (Fin (N+1)) ℝ)
    (B : Matrix (Fin (N+1)) (Fin 4) ℝ) :
    (A*B).det = ∑ k : q105 N, (A.submatrix id k.val).det * (B.submatrix k.val id).det := by
  classical
  let T (x : Fin 4 → Fin (N+1)) := (∏ i, A i (x i))*(B.submatrix x id).det
  have hz (x : Fin 4 → Fin (N+1)) (hx : ¬ Function.Injective x) : T x = 0 := by
    obtain ⟨i,j,he,hn⟩ : ∃ i j, x i=x j ∧ i ≠ j := by simpa [Function.Injective] using hx
    simp only [T, Matrix.det_zero_of_row_eq hn (show (B.submatrix x id) i=(B.submatrix x id) j by
      funext l; simp [he]), mul_zero]
  rw [q120]
  change ∑ x, T x = _
  rw [← Finset.sum_filter_of_ne (p:=Function.Injective) (fun x _ h => not_imp_comm.mp (hz x) h)]
  rw [Finset.sum_subtype _ (fun x => by simp : ∀ x, x ∈ filter Function.Injective univ ↔ Function.Injective x)]
  rw [← (q119 N).sum_comp (fun x => T x.val), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  rw [← det_transpose (A.submatrix id k.val), det_apply', sum_mul]
  apply sum_congr rfl
  intro σ _
  let M := B.submatrix k.val id
  change (∏ i, A i (k.val (σ i))) * (M.submatrix σ id).det = _
  rw [det_permute]
  dsimp [M,Matrix.transpose_apply,Matrix.submatrix_apply]
  ring
end Hardinian.Enumeration

namespace Hardinian.Enumeration
open Matrix Finset
def q122 (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  Matrix.of fun i j => ((i.val.choose j.val):ℝ)

noncomputable def q123 (N : ℕ) : ℝ := ∑ i : q105 N, ∑ j : q105 N,
  (((q122 N).transpose * q122 N).submatrix i.val j.val).det

theorem q124 (N : ℕ) : q123 N = q116 N := by
  classical
  let P := q122 N
  let V (k i : q105 N) := (P.submatrix k.val i.val).det
  have q36 (i j : q105 N) : ((P.transpose * P).submatrix i.val j.val).det =
      ∑ k : q105 N, V k i * V k j := by
    let A := P.transpose.submatrix i.val id
    let B := P.submatrix id j.val
    have he : (P.transpose*P).submatrix i.val j.val = A*B := by
      ext a b; simp [mul_apply,A,B]
    rw [he,q121]
    apply sum_congr rfl
    intro k _
    change (P.submatrix k.val i.val).transpose.det * _ = _
    rw [det_transpose]
    rfl
  have raw (k : q105 N) : q110 N k = ∑ i : q105 N, V k i := by
    unfold q110
    rw [Finset.sum_subtype _ (fun x => by simp : ∀ x, x ∈ filter StrictMono univ ↔ StrictMono x)]
    rfl
  unfold q123 q116
  change (∑ i : q105 N, ∑ j : q105 N, ((P.transpose*P).submatrix i.val j.val).det) = _
  simp_rw [q36,raw]
  conv_lhs => rhs; intro i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]

theorem q125 (h : ∀ n : ℕ, 6 ≤ n →
    (OMA.S_oeis_a365468.a n:ℝ) = q123 (n-2)) : OMA.R_oeis_a365468_R1.q22 := by
  apply q118
  intro n hn
  rw [h n hn, q124]

end Hardinian.Enumeration

namespace Hardinian.Enumeration
open Matrix

/-- Complementary minors in split coordinates, including a singular complementary block. -/
theorem q126 {m r : Type*} [DecidableEq m] [DecidableEq r] [Fintype m] [Fintype r]
    (A B : Matrix (r ⊕ m) (r ⊕ m) ℝ) (h : A*B=1) :
    A.toBlocks₂₂.det * B.det = B.toBlocks₁₁.det := by
  let T := Matrix.fromBlocks (1 : Matrix r r ℝ) (0 : Matrix r m ℝ) A.toBlocks₂₁ A.toBlocks₂₂
  have ht : T*B = Matrix.fromBlocks B.toBlocks₁₁ B.toBlocks₁₂ (0 : Matrix m r ℝ) 1 := by
    have h21 := congrArg Matrix.toBlocks₂₁ h
    have h22 := congrArg Matrix.toBlocks₂₂ h
    rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B, fromBlocks_multiply] at h21 h22
    simp only [toBlocks_fromBlocks₂₁,toBlocks_fromBlocks₂₂] at h21 h22
    change Matrix.fromBlocks _ _ _ _ * B = _
    rw [← fromBlocks_toBlocks B, fromBlocks_multiply]
    simp [h21,h22]
    constructor <;> ext i j <;> simp [toBlocks₂₁,toBlocks₂₂,one_apply]
  have H := congrArg Matrix.det ht
  simpa only [Matrix.det_mul,T,Matrix.det_fromBlocks_zero₁₂,Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one,one_mul,mul_one] using H
end Hardinian.Enumeration


namespace Hardinian.Enumeration
open Equiv Equiv.Perm

private def q127 {n : ℕ} (s : Perm (Fin n)) : Perm (Fin (n+1)) :=
  decomposeFin.symm (0,s)

private def q128 {n : ℕ} (i : Fin (n+1)) (s : Perm (Fin n)) : Perm (Fin (n+1)) :=
  i.cycleRange.symm * q127 s

private theorem q129 {n} (i : Fin (n+1)) (s : Perm (Fin n)) :
    sign (q128 i s) = (-1)^i.val * sign s := by
  simp [q128,q127,Fin.sign_cycleRange]
private theorem q130 {n} (i : Fin (n+1)) (s : Perm (Fin n)) : q128 i s 0 = i := by
  simp [q128,q127]
private theorem q131 {n} (i : Fin (n+1)) (s : Perm (Fin n)) (j : Fin n) :
    q128 i s j.succ = i.succAbove (s j) := by
  simp [q128,q127,Fin.cycleRange_symm_succ]

abbrev q132 (m : ℕ) := {k : Fin 4 → Fin (m+4) // StrictMono k}

private def q133 {m} (k : q132 m) (i : Fin 4) : Fin (m+i.val+1) := by
  have a : (k.val 0).val < (k.val 1).val := k.property (by decide : (0:Fin 4)<1)
  have b : (k.val 1).val < (k.val 2).val := k.property (by decide : (1:Fin 4)<2)
  have c : (k.val 2).val < (k.val 3).val := k.property (by decide : (2:Fin 4)<3)
  have d := (k.val 3).isLt
  refine ⟨(k.val i).val,?_⟩
  fin_cases i <;> dsimp <;> omega

def q134 {m} (k : q132 m) : Perm (Fin (m+4)) :=
  q128 (q133 k 3) (q128 (q133 k 2) (q128 (q133 k 1) (q128 (q133 k 0) 1)))

theorem q135 {m} (k : q132 m) : sign (q134 k) = (-1)^(∑ i, (k.val i).val) := by
  rw [Fin.sum_univ_four]
  simp only [q134,q129,q133,map_one,mul_one,pow_add]
  ac_rfl

private theorem q136 {n} (i : Fin (n+1)) (j : Fin n) (h : j.val < i.val) :
    (i.succAbove j).val = j.val := by rw [Fin.succAbove_of_castSucc_lt _ _ h]; rfl

def q137 {m} (i : Fin 4) : Fin (m+4) := ⟨i.val,by omega⟩
def q138 {m} (i : Fin m) : Fin (m+4) := ⟨i.val+4,by omega⟩

theorem q139 {m} (k : q132 m) (i : Fin 4) :
    q134 k (q137 i) = k.val i.rev := by
  have a : (k.val 0).val < (k.val 1).val := k.property (by decide : (0:Fin 4)<1)
  have b : (k.val 1).val < (k.val 2).val := k.property (by decide : (1:Fin 4)<2)
  have c : (k.val 2).val < (k.val 3).val := k.property (by decide : (2:Fin 4)<3)
  have h0 : q137 (m:=m) 0 = 0 := rfl
  have h1 : q137 (m:=m) 1 = (0 : Fin (m+3)).succ := rfl
  have h2 : q137 (m:=m) 2 = (0 : Fin (m+2)).succ.succ := rfl
  have h3 : q137 (m:=m) 3 = (0 : Fin (m+1)).succ.succ.succ := rfl
  fin_cases i
  · change q134 k (q137 0) = k.val 3
    rw [h0,q134,q130]; rfl
  · change q134 k (q137 1) = k.val 2
    apply Fin.ext
    simp only [h1,q134,q131,q130]
    exact q136 (q133 k 3) (q133 k 2) c
  · change q134 k (q137 2) = k.val 1
    apply Fin.ext
    simp only [h2,q134,q131,q130]
    have h12 := q136 (q133 k 2) (q133 k 1) b
    rw [q136 (q133 k 3) _ (by rw [h12]; exact b.trans c), h12]
    rfl
  · change q134 k (q137 3) = k.val 0
    apply Fin.ext
    simp only [h3,q134,q131,q130]
    have h01 := q136 (q133 k 1) (q133 k 0) a
    have h012 := q136 (q133 k 2) ((q133 k 1).succAbove (q133 k 0)) (by rw [h01]; exact a.trans b)
    rw [q136 (q133 k 3) _ (by rw [h012,h01]; exact (a.trans b).trans c), h012,h01]
    rfl

theorem q140 {m} (k : q132 m) : StrictMono (fun i => q134 k (q138 i)) := by
  have he (i : Fin m) : q138 i = i.succ.succ.succ.succ := rfl
  simp only [he,q134,q131,one_apply]
  exact (Fin.strictMono_succAbove _).comp ((Fin.strictMono_succAbove _).comp
    ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _)))

end Hardinian.Enumeration

namespace Hardinian.Enumeration
open Matrix Finset

def q141 (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  Matrix.of fun i j => (-1)^(i.val-j.val) * ((i.val.choose j.val):ℝ)

theorem q142 (N : ℕ) : q122 N * q141 N = 1 := by
  ext i j
  let u := i.val
  let v := j.val
  let f (s : ℕ) : ℤ := (u.choose s:ℤ) * ((-1)^(s-v) * (s.choose v:ℤ))
  have hb (s : ℕ) (hs : s ∉ Ico v (u+1)) : f s = 0 := by
    simp only [mem_Ico,not_and_or,not_le,not_lt] at hs
    rcases hs with h|h
    · simp [f,Nat.choose_eq_zero_of_lt h]
    · simp [f,Nat.choose_eq_zero_of_lt (show u<s by omega)]
  have h := sum_subset (s₁:=Ico v (u+1)) (s₂:=range (N+1)) (f:=f)
    (by intro s h; simp only [mem_Ico] at h; simp only [mem_range]; exact lt_of_lt_of_le h.2 (by dsimp [u]; omega))
    (fun s _ hs => hb s hs)
  have eval : (∑ s ∈ range (N+1), f s) = if u=v then 1 else 0 := by
    rw [← h,sum_Ico_eq_sum_range]
    by_cases le : v ≤ u
    · rw [show u+1-v=u-v+1 by omega]
      have term (s : ℕ) : f (v+s) = (u.choose v : ℤ) * ((-1)^s * ((u-v).choose s:ℤ)) := by
        have x := Nat.choose_mul (n:=u) (k:=v+s) (show v≤v+s by omega)
        simp only [Nat.add_sub_cancel_left] at x
        have y : (u.choose (v+s):ℤ) * ((v+s).choose v:ℤ) =
            (u.choose v:ℤ)*((u-v).choose s:ℤ) := by exact_mod_cast x
        dsimp [f]
        rw [Nat.add_sub_cancel_left]
        linear_combination (-1:ℤ)^s * y
      simp_rw [term]
      rw [←mul_sum, Int.alternating_sum_range_choose]
      by_cases e : u=v
      · simp [e]
      · simp [e, show u-v≠0 by omega]
    · simp [show u+1-v=0 by omega, show u ≠ v by omega]
  rw [mul_apply]
  change (∑ l : Fin (N+1), (u.choose l.val:ℝ)*((-1:ℝ)^(l.val-v)*(l.val.choose v:ℝ))) = _
  rw [Fin.sum_univ_eq_sum_range (fun s => (u.choose s:ℝ)*((-1:ℝ)^(s-v)*(s.choose v:ℝ)))]
  rw [one_apply]
  have hi : (i=j) ↔ u=v := Fin.ext_iff
  simp only [hi]
  dsimp [f] at eval
  exact_mod_cast eval

theorem q143 (N : ℕ) : (q122 N).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [q122]
  · intro i j hij
    change i.val < j.val at hij
    simp [q122,Nat.choose_eq_zero_of_lt hij]

theorem q144 (N : ℕ) (i j : Fin (N+1)) :
    (q122 N * (q122 N).transpose) i j = ((i.val+j.val).choose i.val:ℝ) := by
  have t := Nat.add_choose_eq j.val i.val i.val
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at t
  have H : (∑ s ∈ range (N+1), i.val.choose s * j.val.choose s) = (i.val+j.val).choose i.val := by
    rw [Nat.add_comm i.val j.val,t]
    rw [←sum_subset (s₁:=range (i.val+1)) (s₂:=range (N+1)) (range_mono (by omega))
      (f:= fun s => i.val.choose s*j.val.choose s)
      (fun s _ hs => by simp only [mem_range,not_lt] at hs; simp [Nat.choose_eq_zero_of_lt (show i.val<s by omega)])]
    apply sum_congr rfl
    intro s hs
    simp only [mem_range] at hs
    rw [Nat.choose_symm (show s ≤ i.val by omega),Nat.mul_comm]
  rw [mul_apply]
  change (∑ k : Fin (N+1), (i.val.choose k.val:ℝ)*(j.val.choose k.val:ℝ)) = _
  rw [Fin.sum_univ_eq_sum_range (fun s => (i.val.choose s:ℝ)*(j.val.choose s:ℝ))]
  exact_mod_cast H

end Hardinian.Enumeration

namespace Hardinian.Enumeration
open Equiv Matrix

def q145 (m : ℕ) : (Fin 4 ⊕ Fin m) ≃ Fin (m+4) :=
  finSumFinEquiv.trans (finCongr (by omega))

def q146 {m} (k : q132 m) := (q145 m).trans (q134 k)
def q147 {m} (k : q132 m) (j : Fin m) := q134 k (q138 j)

theorem q148 {m} (k : q132 m) (i : Fin 4) : q146 k (.inl i) = k.val i.rev := by
  exact q139 k i

theorem q149 {m} (k : q132 m) (i : Fin m) : q146 k (.inr i) = q147 k i := by
  change q134 k _ = q134 k _
  congr 1
  apply Fin.ext
  change 4+i.val=i.val+4
  omega

theorem q150 {m} (k : q132 m) : Set.range (q147 k) = (Set.range k.val)ᶜ := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩ ⟨j,hj⟩
    have h : q146 k (.inl j.rev) = q146 k (.inr i) := by simpa [q148,q149] using hj
    exact Sum.inl_ne_inr ((q146 k).injective h)
  · intro ha
    obtain ⟨q,hq⟩ := (q146 k).surjective a
    cases q with
    | inl i => exact False.elim (ha ⟨i.rev, (q148 k i).symm.trans hq⟩)
    | inr j => exact ⟨j, (q149 k j).symm.trans hq⟩

private theorem q151 {m} (A : Matrix (Fin (m+4)) (Fin (m+4)) ℝ) (i j : q132 m) :
    (A.submatrix (q146 j) (q146 i)).det =
      (-1)^(∑ a, (i.val a).val) * (-1)^(∑ a, (j.val a).val) * A.det := by
  change (((A.submatrix (q134 j) (q134 i)).submatrix (q145 m) (q145 m))).det = _
  rw [det_submatrix_equiv_self]
  change (((A.submatrix (q134 j) id).submatrix id (q134 i))).det = _
  rw [det_permute',det_permute,q135,q135]
  push_cast
  ring

/-- Signed Jacobi identity for four deleted rows and columns. The maps q147 i,q147 j
list their literal complements in increasing order. -/
theorem q152 {m} (A B : Matrix (Fin (m+4)) (Fin (m+4)) ℝ) (h : A*B=1)
    (hdet : B.det=1) (i j : q132 m) :
    (A.submatrix (q147 i) (q147 j)).det *
        ((-1)^(∑ a, (i.val a).val) * (-1)^(∑ a, (j.val a).val)) =
      (B.submatrix j.val i.val).det := by
  let S := A.submatrix (q146 i) (q146 j)
  let T := B.submatrix (q146 j) (q146 i)
  have hp : S*T=1 := by
    rw [show S*T=(A*B).submatrix (q146 i) (q146 i) from
      submatrix_mul_equiv A B (q146 i) (q146 j) (q146 i),h,submatrix_one_equiv]
  have hB := q126 S T hp
  have h22 : S.toBlocks₂₂ = A.submatrix (q147 i) (q147 j) := by
    ext a b; change A (q146 i (.inr a)) (q146 j (.inr b)) = _; rw [q149,q149]; rfl
  have h11 : T.toBlocks₁₁ = (B.submatrix j.val i.val).submatrix Fin.revPerm Fin.revPerm := by
    ext a b; change B (q146 j (.inl a)) (q146 i (.inl b)) = _; rw [q148,q148]; rfl
  rw [h22,h11,det_submatrix_equiv_self,show T.det = _ from q151 B i j,hdet,mul_one] at hB
  exact hB
end Hardinian.Enumeration

namespace Hardinian.Enumeration
open Matrix Finset

def q153 (N : ℕ) := diagonal (fun i : Fin (N+1) => (-1:ℝ)^i.val)

private theorem q154 (s : ℕ) : (-1:ℝ)^s * (-1)^s = 1 := by rw [←mul_pow]; norm_num

theorem q155 (N : ℕ) : q141 N = q153 N * q122 N * q153 N := by
  ext i j
  simp only [q153,mul_diagonal,diagonal_mul,q141,q122,of_apply]
  by_cases h : j.val ≤ i.val
  · have he : (-1:ℝ)^i.val = (-1)^(i.val-j.val) * (-1)^j.val := by rw [←pow_add,Nat.sub_add_cancel h]
    rw [he]
    linear_combination -( (-1:ℝ)^(i.val-j.val) * (i.val.choose j.val:ℝ)) * q154 j.val
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem q156 (N : ℕ) : q141 N * q122 N = 1 :=
  mul_eq_one_comm.mp (q142 N)

theorem q157 (N : ℕ) :
    (q122 N * (q122 N).transpose) *
    ((q141 N).transpose * q141 N) = 1 := by
  let P := q122 N
  let Q := q141 N
  change (P*P.transpose)*(Q.transpose*Q)=1
  calc
    _ = P * ((Q*P).transpose * Q) := by rw [transpose_mul]; noncomm_ring
    _ = _ := by rw [show Q*P=1 from q156 N,transpose_one,one_mul,q142]

theorem q158 (N : ℕ) : ((q141 N).transpose * q141 N).det = 1 := by
  have he := congrArg Matrix.det (q142 N)
  simp only [det_mul, q143,one_mul,det_one] at he
  rw [det_mul,det_transpose,he,one_mul]

theorem q159 (N : ℕ) : (q141 N).transpose * q141 N =
    q153 N * ((q122 N).transpose * q122 N) * q153 N := by
  let J := q153 N
  let P := q122 N
  have js : J.transpose=J := by simp [J,q153]
  have jj : J*J=1 := by
    dsimp [J,q153]
    rw [diagonal_mul_diagonal]
    simp only [q154]
    exact diagonal_one
  rw [q155]
  change (J*P*J).transpose*(J*P*J)=J*(P.transpose*P)*J
  simp only [transpose_mul, js]
  calc
    _ = J*(P.transpose*((J*J)*P))*J := by noncomm_ring
    _ = _ := by rw [jj,one_mul]

theorem q160 {N} (G : Matrix (Fin (N+1)) (Fin (N+1)) ℝ)
    (i j : Fin 4 → Fin (N+1)) :
    ((q153 N * G * q153 N).submatrix j i).det =
        ((-1:ℝ)^(∑ a, (i a).val) * (-1)^(∑ a, (j a).val)) * (G.submatrix j i).det := by
  let V := G.submatrix j i
  let T := Matrix.of (fun a b => (-1:ℝ)^(i b).val * V a b)
  have he : (q153 N * G * q153 N).submatrix j i =
    Matrix.of fun a b => (-1:ℝ)^(j a).val*T a b := by
    ext a b
    dsimp [V,T,q153,submatrix_apply]
    rw [mul_diagonal,diagonal_mul]
    ring
  rw [he,det_mul_column,show T.det = _ from det_mul_row _ V]
  simp only [prod_pow_eq_pow_sum]
  ring
end Hardinian.Enumeration

namespace Hardinian.Enumeration
open Matrix

def q161 (m : ℕ) : Matrix (Fin (m+4)) (Fin (m+4)) ℝ :=
  Matrix.of fun i j => ((i.val+j.val).choose i.val : ℝ)

theorem q162 {m} (i j : q132 m) :
    ((q161 m).submatrix (q147 i) (q147 j)).det =
      (((q122 (m+3)).transpose * q122 (m+3)).submatrix j.val i.val).det := by
  let N := m+3
  let P := q122 N
  let Q := q141 N
  have eq : q161 m = P*P.transpose := by ext a b; exact (q144 N a b).symm
  have hj := q152 (P*P.transpose) (Q.transpose*Q) (q157 N) (q158 N) i j
  rw [show Q.transpose*Q= _ from q159 N, q160] at hj
  let s := (-1:ℝ)^(∑ a, (i.val a).val) * (-1)^(∑ a, (j.val a).val)
  have hsign : s ≠ 0 := by dsimp [s]; positivity
  rw [eq]
  apply mul_right_cancel₀ hsign
  change _ * s = s * _ at hj
  rw [mul_comm s _] at hj
  exact hj

/-- Dougherty-Bliss–Kauers' sum over four deleted rows and four deleted columns of
the Pascal path matrix. Each complement is enumerated in its original increasing order. -/
noncomputable def q163 (m : ℕ) : ℝ :=
  ∑ i : q132 m, ∑ j : q132 m, ((q161 m).submatrix (q147 i) (q147 j)).det

theorem q164 (m : ℕ) : q163 m = q123 (m+3) := by
  unfold q163 q123
  simp_rw [q162]
  rw [Finset.sum_comm]

theorem q165 (h : ∀ m : ℕ, 1 ≤ m →
    (OMA.S_oeis_a365468.a (m+5):ℝ) = q163 m) : OMA.R_oeis_a365468_R1.q22 := by
  apply q125
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
  rw [h m (by omega),q164]
  rfl

end Hardinian.Enumeration

namespace Hardinian.Enumeration
open Finset
abbrev q166 (m : ℕ) := {k : Fin m → Fin (m+4) // StrictMono k}

private noncomputable def q167 (m : ℕ) : q132 m ≃ q166 m := by
  classical
  let f (k : q132 m) : q166 m := ⟨q147 k,q140 k⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    apply Subtype.ext
    apply (i.property.range_inj j.property).mp
    have hr : Set.range (q147 i) = Set.range (q147 j) := congrArg (fun b : q166 m => Set.range b.val) hij
    simpa [q150] using hr
  · intro k
    let s := (univ.image k.val)ᶜ
    have hc : s.card = 4 := by
      simp [s,Finset.card_compl,card_image_of_injective _ k.property.injective]
    let e := s.orderEmbOfFin hc
    let i : q132 m := ⟨e,e.strictMono⟩
    refine ⟨i,Subtype.ext ?_⟩
    apply ((q140 i).range_inj k.property).mp
    change Set.range (q147 i) = Set.range k.val
    rw [q150]
    change (Set.range (s.orderEmbOfFin hc))ᶜ = Set.range k.val
    rw [Finset.range_orderEmbOfFin]
    simp [s]

/-- The published finite path determinant from Hardinian Arrays, Section 3. -/
noncomputable def q168 (m : ℕ) : ℝ := ∑ r : q166 m, ∑ c : q166 m,
  (Matrix.of fun i j : Fin m =>
    (((r.val i).val + (c.val j).val).choose (r.val i).val : ℝ)).det

theorem q169 (m : ℕ) : q168 m = q163 m := by
  unfold q168 q163
  rw [← (q167 m).sum_comp (fun r : q166 m => ∑ c : q166 m,
      (Matrix.of fun i j : Fin m =>
        (((r.val i).val+(c.val j).val).choose (r.val i).val:ℝ)).det)]
  apply sum_congr rfl
  intro r _
  rw [← (q167 m).sum_comp (fun c : q166 m => (Matrix.of fun i j : Fin m =>
    (((((q167 m) r).val i).val+(c.val j).val).choose (((q167 m) r).val i).val:ℝ)).det)]
  rfl

theorem q170 (h : ∀ m : ℕ, 1 ≤ m → (OMA.S_oeis_a365468.a (m+5):ℝ) = q168 m) :
    OMA.R_oeis_a365468_R1.q22 := by
  apply q165
  intro m hm
  rw [h m hm,q169]

end Hardinian.Enumeration

/-- From the published finite determinant which sums over all possible increasing
start and end sets, this is the registered A365468 asymptotic. The board size is
m+5, the matching has m paths, and each boundary offers m+4 endpoint positions. -/
theorem Hardinian.limit_of_path_formula
    (h : ∀ m : ℕ, 1 ≤ m →
      (OMA.S_oeis_a365468.a (m+5):ℝ) =
        ∑ r : {r : Fin m → Fin (m+4) // StrictMono r},
        ∑ c : {c : Fin m → Fin (m+4) // StrictMono c},
          (Matrix.of fun i j : Fin m =>
            (((r.val i).val + (c.val j).val).choose (r.val i).val : ℝ)).det) :
    type_of% @OMA.S_oeis_a365468.main :=
  Hardinian.limit_of_enumeration (Hardinian.Enumeration.q170 h)


namespace Hardinian.Geometry

abbrev q63 (m : ℕ) := m+4
abbrev q171 (m : ℕ) := Fin (q63 m+1)
def q172 {m : ℕ} (f : q171 m → q171 m → ℕ) : Prop :=
    (∀ i j : q171 m, i.val=0 → j.val=0 → f i j=0) ∧
    (∀ i j : q171 m, i.val+1=m+5 → j.val+1=m+5 → (f i j:ℤ)=(m+5:ℕ)-5) ∧
    (∀ i j : q171 m, |(f i j:ℤ)-(max i.val j.val:ℕ)| ≤ 4) ∧
    (∀ i j i' j' : q171 m,
      ((i'.val=i.val ∧ j'.val=j.val+1) ∨ (i'.val=i.val+1 ∧ j'.val=j.val+1) ∨
       (i'.val=i.val+1 ∧ j'.val=j.val)) → f i j ≤ f i' j' ∧ f i' j' ≤ f i j+1)

abbrev q173 (m : ℕ) := {f : q171 m → q171 m → ℕ // q172 f}

theorem q174 (m : ℕ) : Nat.card (q173 m) = OMA.S_oeis_a365468.a (m+5) := by
  exact Nat.card_coe_set_eq _

structure Grid (m : ℕ) where
  value : ℕ → ℕ → ℕ
  origin : value 0 0=0
  edge : ∀ i j, q63 m ≤ i ∨ q63 m ≤ j → value i j=m
  mono : ∀ {i j u v}, i ≤ u → j ≤ v → value i j ≤ value u v
  diag : ∀ i j, value (i+1) (j+1)  ≤  value i j+1

theorem Grid.ext_value {m} {F G : Grid m} (h : F.value=G.value) : F=G := by
  cases F; cases G; simp_all

def q175 (m i : ℕ) : q171 m := ⟨min i (q63 m), by omega⟩
private theorem q176 {m i j} (h : i ≤ j) : q175 m i ≤ q175 m j :=
  min_le_min_right _ h
private theorem q177 (m i : ℕ) :
    (q175 m (i+1)).val=(q175 m i).val ∨ (q175 m (i+1)).val=(q175 m i).val+1 := by
  dsimp [q175]; omega

private theorem q178 {m} {f : q171 m → q171 m → ℕ} (h : q172 f)
    {i j u v : q171 m} (hi : i ≤ u) (hj : j ≤ v) : f i j ≤ f u v := by
  have hr (s : q171 m) : Monotone (fun t => f s t) :=
    Fin.monotone_iff_le_succ.mpr fun t => (h.2.2.2 s t.castSucc s t.succ (Or.inl ⟨rfl,rfl⟩)).1
  have hc (s : q171 m) : Monotone (fun t => f t s) :=
    Fin.monotone_iff_le_succ.mpr fun t => (h.2.2.2 t.castSucc s t.succ s (Or.inr (.inr ⟨rfl,rfl⟩))).1
  exact (hc j hi).trans (hr u hj)

def q179 {m : ℕ} (f : q173 m) : Grid m where
  value i j := f.val (q175 m i) (q175 m j)
  origin := f.property.1 _ _ rfl rfl
  edge i j hij := by
    let last := Fin.last (q63 m)
    have hE := f.property.2.1 last last rfl rfl
    have hu := q178 f.property (u:=last) (v:=last) (Fin.le_last (q175 m i)) (Fin.le_last (q175 m j))
    have hL := (abs_le.mp (f.property.2.2.1 (q175 m i) (q175 m j))).1
    have hm : max (q175 m i).val (q175 m j).val = q63 m := by dsimp [q175]; omega
    rw [hm] at hL
    dsimp [q63] at hL
    omega
  mono a b := q178 f.property (q176 a) (q176 b)
  diag i j := by
    rcases q177 m i with hi|hi <;> rcases q177 m j with hj|hj
    · rw [Fin.ext hi,Fin.ext hj]; omega
    · exact (f.property.2.2.2 _ _ _ _ (.inl ⟨hi,hj⟩)).2
    · exact (f.property.2.2.2 _ _ _ _ (.inr (.inr ⟨hi,hj⟩))).2
    · exact (f.property.2.2.2 _ _ _ _ (.inr (.inl ⟨hi,hj⟩))).2

theorem Grid.diag_iter {m} (G : Grid m) (i j k : ℕ) :
    G.value (i+k) (j+k)  ≤  G.value i j+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := G.diag (i+k) (j+k)
    simp only [←Nat.add_assoc] at ⊢
    omega

theorem Grid.bound {m} (G : Grid m) (i j : ℕ) : G.value i j  ≤  m := by
  have h := G.mono (Nat.le_add_right i (q63 m)) (le_refl j)
  rw [G.edge (i+q63 m) j (Or.inl (by omega))] at h
  exact h

def q180 {m} (G : Grid m) : q173 m := by
  refine ⟨fun i j => G.value i.val j.val, ?_, ?_, ?_, ?_⟩
  · intro i j hi hj; dsimp; rw [hi,hj,G.origin]
  · intro i j hi hj
    dsimp
    rw [G.edge _ _ (Or.inl (by dsimp [q63]; omega))]
    omega
  · intro i j
    dsimp
    have hlo := G.mono (le_max_left i.val j.val) (le_max_right i.val j.val)
    have hup : G.value (max i.val j.val) (max i.val j.val) ≤ G.value 0 0 + max i.val j.val := by simpa only [zero_add] using G.diag_iter 0 0 (max i.val j.val)
    simp only [zero_add,G.origin] at hup
    let d := q63 m - max i.val j.val
    have hd := G.diag_iter i.val j.val d
    rw [G.edge _ _ (by dsimp [d]; omega)] at hd
    have hmax : max i.val j.val  ≤  q63 m := by have := i.isLt; have := j.isLt; omega
    apply abs_le.mpr
    dsimp [d,q63] at hd hmax
    omega
  · intro i j u v h
    have h' : i.val ≤ u.val ∧ j.val ≤ v.val ∧ u.val ≤ i.val+1 ∧ v.val ≤ j.val+1 := by rcases h with h|h|h <;> omega
    exact ⟨G.mono h'.1 h'.2.1, (G.mono h'.2.2.1 h'.2.2.2).trans (G.diag i j)⟩

def q181 (m : ℕ) : q173 m ≃ Grid m where
  toFun := q179
  invFun := q180
  left_inv f := by
    apply Subtype.ext
    funext i j
    have hi : q175 m i.val=i := Fin.ext (min_eq_left (by have := i.isLt; omega))
    have hj : q175 m j.val=j := Fin.ext (min_eq_left (by have := j.isLt; omega))
    change f.val _ _ = _
    rw [hi,hj]
  right_inv G := by
    apply Grid.ext_value
    funext i j
    change G.value (min i (q63 m)) (min j (q63 m)) = _
    by_cases hi : q63 m  ≤  i
    · rw [G.edge _ _ (Or.inl (by omega)),G.edge _ _ (Or.inl hi)]
    by_cases hj : q63 m  ≤  j
    · rw [G.edge _ _ (Or.inr (by omega)),G.edge _ _ (Or.inr hj)]
    rw [min_eq_left (by omega),min_eq_left (by omega)]
end Hardinian.Geometry

namespace Hardinian.q166
/-- Doubled-q222 lattice coordinates: t=actual_time+N, x=actual_column+N. -/
def q182 (N t x y : ℕ) : Prop := (y=x ∨ y=x+1) ∧ (x<N → y=x+1) ∧ (x<t → y=x)
abbrev q183 (N m : ℕ) := {e : Fin m → Fin (N+1) // StrictMono e}
abbrev q184 (N m : ℕ) := {x : Fin m → Fin (2*N+1) // StrictMono x}
/-- An q24 family of disjoint paths from r to c; starts/ends are padded to common diagonals. -/
def q185 {N m : ℕ} (r c : q183 N m) := {v : Fin (2*N+1) → q184 N m //
  (∀ i, ((v 0).val i).val=(r.val i).val) ∧
  (∀ i, ((v (Fin.last (2*N))).val i).val=N+(c.val i).val) ∧
  ∀ t : Fin (2*N), ∀ i, q182 N t.val ((v t.castSucc).val i).val ((v t.succ).val i).val}
end Hardinian.q166

namespace Hardinian.Geometry
open Finset
abbrev q186 (m : ℕ) := m+3
structure Tracks (m : ℕ) where
  pos : ℕ → Fin m → ℕ
  q24 : ∀ t, StrictMono (pos t)
  high : ∀ t s, pos t s ≤ 2*q186 m
  start : ∀ s, pos 0 s ≤ q186 m
  finish : ∀ s, q186 m ≤ pos (2*q186 m) s
  move : ∀ t s, Hardinian.q166.q182 (q186 m) t (pos t s) (pos (t+1) s)
  hold : ∀ t s, 2*q186 m ≤ t → pos t s=pos (2*q186 m) s

theorem Tracks.ext_pos {m} {p q : Tracks m} (h : p.pos=q.pos) : p=q := by cases p; cases q; simp_all

def q187 {m} (G : Grid m) (t x : ℕ) := G.value (x-t) (x-q186 m)

theorem q188 {m} (G : Grid m) (t : ℕ) : Monotone (q187 G t) := by
  intro x y h
  exact G.mono (by omega) (by omega)

theorem q189 {m} (G : Grid m) (t x : ℕ) (h : 2*q186 m < x ∨ t+q186 m<x) : q187 G t x=m := by
  apply G.edge
  dsimp [q63,q186] at *
  omega

def q190 {m} (G : Grid m) (t : ℕ) (s : Fin m) :=
  ((range (2*q186 m+1)).filter (fun x => q187 G t x ≤ s.val)).sup id

theorem q191 {m} (G : Grid m) (t x : ℕ) (s : Fin m) :
    x ≤ q190 G t s ↔ q187 G t x ≤ s.val := by
  let S := (range (2*q186 m+1)).filter (fun x => q187 G t x ≤ s.val)
  have hz : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by simp [q187,G.origin]⟩
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.sup_mem_of_nonempty (f:=id) (show S.Nonempty from ⟨0,hz⟩)
    change y=q190 G t s at he
    exact ((q188 G t) (h.trans he.ge)).trans (mem_filter.mp hy).2
  · intro h
    have hx : x < 2*q186 m+1 := by
      by_contra! hf
      rw [q189 G t x (Or.inl (by omega))] at h
      exact (not_le_of_gt s.isLt) h
    apply Finset.le_sup (f:=id) (s:=S)
    exact mem_filter.mpr ⟨mem_range.mpr hx,h⟩

private theorem q192 {m} (G : Grid m) (t : ℕ) (s : Fin m) :
    q187 G t (q190 G t s) ≤ s.val := (q191 ..).mp le_rfl
private theorem q193 {m} (G : Grid m) (t : ℕ) (s : Fin m) :
    s.val < q187 G t (q190 G t s+1) := by
  exact lt_of_not_ge (fun h => Nat.not_succ_le_self _ ((q191 ..).mpr h))

theorem q194 {m} (G : Grid m) (t : ℕ) (s : Fin m) :
    q190 G t s ≤ 2*q186 m ∧ q190 G t s ≤ t+q186 m := by
  have h := q192 G t s
  by_contra! hf
  have hu : 2*q186 m < q190 G t s ∨ t+q186 m < q190 G t s := by omega
  rw [q189 G _ _ hu] at h
  exact s.isLt.not_ge h

private theorem q195 {m} (G : Grid m) (t : ℕ) (s : Fin m) :
    Hardinian.q166.q182 (q186 m) t (q190 G t s) (q190 G (t+1) s) := by
  let x := q190 G t s
  let y := q190 G (t+1) s
  have h0 := q192 G t s
  have h1 := q193 G t s
  have h2 := q192 G (t+1) s
  change q187 G t x ≤ _ at h0
  change _ < q187 G t (x+1) at h1
  change q187 G (t+1) y ≤ _ at h2
  have hxy : x ≤ y := (q191 ..).mpr ((G.mono (by omega : x-(t+1) ≤ x-t) le_rfl).trans h0)
  have hyx : y ≤ x+1 := by
    by_contra! h
    have h' : q187 G t (x+1) ≤ q187 G (t+1) y := G.mono (by omega) (by omega)
    omega
  refine ⟨by change y=x ∨ y=x+1; omega, ?_, ?_⟩
  · intro hx
    change x < q186 m at hx
    have h : x+1 ≤ y := (q191 ..).mpr (by
      simpa [q187,Nat.sub_eq_zero_of_le (by omega : x+1 ≤ q186 m),Nat.sub_eq_zero_of_le hx.le] using h0)
    change y=x+1
    omega
  · intro hx
    change x<t at hx
    by_contra! h
    have he : y=x+1 := by change y≠x at h; omega
    rw [he] at h2
    dsimp [q187] at h1 h2
    rw [Nat.sub_eq_zero_of_le (by omega : x+1 ≤ t)] at h1
    rw [Nat.sub_eq_zero_of_le (by omega : x+1 ≤ t+1)] at h2
    omega

def q196 {m} (G : Grid m) : Tracks m where
  pos := q190 G
  q24 t := by
    intro i j hij
    let x := q190 G t i
    have h := q192 G t i
    have d := G.diag (x-t) (x-q186 m)
    have z : q187 G t (x+1) ≤ G.value ((x-t)+1) ((x-q186 m)+1) := G.mono (by omega) (by omega)
    have : x+1 ≤ q190 G t j := (q191 ..).mpr (by
      change q187 G t x ≤ i.val at h
      dsimp only [q187] at h
      have hij' : i.val < j.val := hij
      omega)
    exact this
  high t s := (q194 G t s).1
  start s := by simpa using (q194 G 0 s).2
  finish s := (q191 ..).mpr (by simp [q187,G.origin])
  move := q195 G
  hold t s ht := by
    apply le_antisymm
    · apply (q191 ..).mpr
      have h := q192 G t s
      have le := (q194 G t s).1
      simpa only [q187,Nat.sub_eq_zero_of_le (le.trans ht),Nat.sub_eq_zero_of_le le] using h
    · apply (q191 ..).mpr
      have h := q192 G (2*q186 m) s
      have le := (q194 G (2*q186 m) s).1
      simpa only [q187,Nat.sub_eq_zero_of_le le,Nat.sub_eq_zero_of_le (le.trans ht)] using h
end Hardinian.Geometry

namespace Hardinian.Geometry
open Finset

def q197 {m} (p : Tracks m) (t x : ℕ) := (univ.filter (fun s => p.pos t s<x)).card

theorem q198 {m} (p : Tracks m) (t x : ℕ) : q197 p t x ≤ m := by
  simpa [q197] using (card_filter_le (s:=univ) (fun s => p.pos t s<x))

theorem q199 {m} (p : Tracks m) (t x : ℕ) (s : Fin m) :
    q197 p t x ≤ s.val ↔ x ≤ p.pos t s := by
  constructor
  · intro h
    by_contra! hf
    have q58 : Iic s ⊆ univ.filter (fun i => p.pos t i<x) := by
      intro a ha; exact mem_filter.mpr ⟨mem_univ _, ((p.q24 t).monotone (mem_Iic.mp ha)).trans_lt hf⟩
    have hc := card_le_card q58
    rw [Fin.card_Iic] at hc
    change _ ≤ (univ.filter (fun i => p.pos t i<x)).card at hc
    dsimp [q197] at h
    omega
  · intro h
    have q58 : univ.filter (fun i => p.pos t i<x) ⊆ Iio s := by
      intro i hi; exact mem_Iio.mpr ((p.q24 t).lt_iff_lt.mp ((mem_filter.mp hi).2.trans_le h))
    simpa only [q197,Fin.card_Iio] using card_le_card q58

private theorem q200 {m a b : ℕ} (hm : b ≤ m) (ha : a ≤ m)
    (h : ∀ s : Fin m, b ≤ s.val → a ≤ s.val) : a ≤ b := by
  by_cases hb : b < m
  · exact h ⟨b,hb⟩ le_rfl
  · omega

private theorem q201 {m} (p : Tracks m) (t : ℕ) (s : Fin m) :
    p.pos t s ≤ p.pos (t+1) s ∧ p.pos (t+1) s ≤ p.pos t s+1 := by
  rcases (p.move t s).1 with h|h <;> omega

theorem q202 {m} (p : Tracks m) (t : ℕ) (s : Fin m) :
    min t (q186 m) ≤ p.pos t s ∧ p.pos t s ≤ t+q186 m := by
  induction t with
  | zero => simpa using p.start s
  | succ t ih =>
    have h := q201 p t s
    by_cases hw : p.pos t s < q186 m
    · have he := (p.move t s).2.1 hw
      omega
    · omega

theorem q203 {m} (p : Tracks m) {t x : ℕ} (ht : x ≤ t) (hn : x ≤ q186 m) : q197 p t x=0 := by
  apply Nat.eq_zero_of_le_zero
  apply q200 (Nat.zero_le _) (q198 ..)
  intro s _
  apply (q199 ..).mpr
  exact (le_min ht hn).trans (q202 p t s).1

theorem q204 {m} (p : Tracks m) {t x : ℕ} (h : 2*q186 m<x ∨ t+q186 m<x) : q197 p t x=m := by
  have hh (s : Fin m) : p.pos t s<x := by have := p.high t s; have := (q202 p t s).2; omega
  simp [q197,hh]

theorem q205 {m} (p : Tracks m) (t x : ℕ) : q197 p t (x+1) ≤ q197 p t x+1 := by
  let A := univ.filter (fun s => p.pos t s < x)
  let B := univ.filter (fun s => p.pos t s < x+1)
  have q58 : A ⊆ B := by intro s hs; apply mem_filter.mpr; exact ⟨mem_univ _,(mem_filter.mp hs).2.trans_le (Nat.le_succ _)⟩
  have hcard : (B \ A).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hi' := mem_sdiff.mp hi
    have hj' := mem_sdiff.mp hj
    simp [A,B] at hi' hj'
    apply (p.q24 t).injective
    omega
  have := card_sdiff_add_card_eq_card q58
  change B.card ≤ A.card+1
  omega

theorem q206 {m} (p : Tracks m) (t x : ℕ) :
    q197 p (t+1) x ≤ q197 p t x ∧ q197 p t x ≤ q197 p (t+1) (x+1) := by
  constructor
  · apply q200 (q198 ..) (q198 ..)
    intro s hs
    exact (q199 ..).mpr (((q199 ..).mp hs).trans (q201 p t s).1)
  · apply q200 (q198 ..) (q198 ..)
    intro s hs
    apply (q199 ..).mpr
    have := (q199 ..).mp hs
    have := (q201 p t s).2
    omega

theorem q207 {m} (p : Tracks m) {t x : ℕ} (hx : x<q186 m) :
    q197 p (t+1) (x+1) = q197 p t x := by
  apply le_antisymm _ (q206 p t x).2
  apply q200 (q198 ..) (q198 ..)
  intro s hs
  apply (q199 ..).mpr
  have h := (q199 ..).mp hs
  by_cases hl : p.pos t s<q186 m
  · rw [(p.move t s).2.1 hl]; omega
  · have := (q201 p t s).1; omega

theorem q208 {m} (p : Tracks m) {t x : ℕ} (hx : x ≤ t) :
    q197 p (t+1) x = q197 p t x := by
  apply le_antisymm (q206 p t x).1
  apply q200 (q198 ..) (q198 ..)
  intro s hs
  apply (q199 ..).mpr
  have h := (q199 ..).mp hs
  by_contra! hf
  have := (p.move t s).2.2 (show p.pos t s<t by omega)
  omega

theorem q209 {m} (p : Tracks m) (t x d : ℕ) (h : x+d ≤ q186 m) :
    q197 p (t+d) (x+d) = q197 p t x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show t+(d+1)=(t+d)+1 by omega,show x+(d+1)=(x+d)+1 by omega,q207 p (by omega)]
    exact ih (by omega)

theorem q210 {m} (p : Tracks m) (t x d : ℕ) (h : x ≤ t) :
    q197 p (t+d) x = q197 p t x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show t+(d+1)=(t+d)+1 by omega,q208 p (by omega)]
    exact ih

end Hardinian.Geometry

namespace Hardinian.Geometry
open Finset

def q211 {m} (p : Tracks m) (i j : ℕ) :=
  if i ≤ q186 m ∧ j ≤ q186 m then q197 p (q186 m+j-i) (q186 m+j) else m

private theorem q212 {m} (p : Tracks m) (i j : ℕ) : q211 p i j ≤ m := by
  unfold q211; split <;> first | exact q198 .. | exact le_rfl

theorem q213 {m} (p : Tracks m) (t x : ℕ) :
    q211 p (x-t) (x-q186 m) = q197 p t x := by
  unfold q211
  split_ifs with h
  · rcases le_total t x with ht|ht <;> rcases le_total (q186 m) x with hx|hx
    · simp only [show q186 m+(x-q186 m)=x by omega,show x-(x-t)=t by omega]
    · rw [Nat.sub_eq_zero_of_le hx,Nat.add_zero]
      have he := q209 p t x (q186 m-x) (by omega)
      simpa only [show t+(q186 m-x) = q186 m-(x-t) by omega, show x+(q186 m-x)=q186 m by omega] using he
    · rw [Nat.sub_eq_zero_of_le ht,Nat.sub_zero,show q186 m+(x-q186 m)=x by omega]
      simpa only [show x+(t-x)=t by omega] using (q210 p x x (t-x) le_rfl).symm
    · rw [Nat.sub_eq_zero_of_le ht,Nat.sub_eq_zero_of_le hx,Nat.add_zero,Nat.sub_zero,
        q203 p le_rfl le_rfl,q203 p ht hx]
  · rw [q204 p (by omega)]

theorem q214 {m} (p : Tracks m) (i j : ℕ) (hi : i ≤ q186 m+j) :
    q211 p i j = q197 p (q186 m+j-i) (q186 m+j) := by
  have he := q213 p (q186 m+j-i) (q186 m+j)
  simpa only [show q186 m+j-(q186 m+j-i)=i by omega,Nat.add_sub_cancel_left] using he

def q215 {m} (p : Tracks m) : Grid m where
  value := q211 p
  origin := by rw [q214 p 0 0 (by omega)]; simp [q203]
  edge i j h := by apply if_neg; dsimp [q186,q63] at *; omega
  mono := by
    have row (i : ℕ) : Monotone (q211 p i) := by
      apply monotone_nat_of_le_succ
      intro j
      by_cases hi : i ≤ q186 m
      · rw [q214 p i j (by omega),q214 p i (j+1) (by omega)]
        simpa only [show q186 m+j+1-i=(q186 m+j-i)+1 by omega, show q186 m+(j+1)=(q186 m+j)+1 by omega]
          using (q206 p (q186 m+j-i) (q186 m+j)).2
      · simp [q211,hi]
    have col (j : ℕ) : Monotone (fun i => q211 p i j) := by
      apply monotone_nat_of_le_succ
      intro i
      by_cases hi : i+1 ≤ q186 m
      · rw [q214 p i j (by omega),q214 p (i+1) j (by omega)]
        simpa only [show q186 m+j-(i+1)+1=q186 m+j-i by omega] using
          (q206 p (q186 m+j-(i+1)) (q186 m+j)).1
      · change q211 p i j ≤ q211 p (i+1) j
        rw [show q211 p (i+1) j=m by simp [q211,hi]]
        apply q212
    intro i j u v h1 h2
    exact ((col j) h1).trans ((row u) h2)
  diag i j := by
    by_cases h : i ≤ q186 m+j
    · rw [q214 p i j h,q214 p (i+1) (j+1) (by omega)]
      simpa only [show q186 m+j+1-(i+1)=q186 m+j-i by omega,show q186 m+(j+1)=q186 m+j+1 by omega] using
        (q205 p (q186 m+j-i) (q186 m+j))
    · have hi : ¬i ≤ q186 m := by omega
      simp [q211,hi,show ¬ i+1 ≤ q186 m by omega]

private theorem q216 {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (he : ∀ s : Fin m, a ≤ s.val ↔ b ≤ s.val) : a=b := by
  rcases lt_trichotomy a b with h|h|h
  · have hh := (he ⟨a,by omega⟩).mp le_rfl; change b ≤ a at hh; omega
  · exact h
  · have hh := (he ⟨b,by omega⟩).mpr le_rfl; change a ≤ b at hh; omega

def q217 (m : ℕ) : Grid m ≃ Tracks m where
  toFun := q196
  invFun := q215
  left_inv G := by
    apply Grid.ext_value
    funext i j
    change q211 (q196 G) i j=G.value i j
    by_cases h : i ≤ q186 m+j
    · rw [q214 _ _ _ h]
      apply q216 (q198 ..) (G.bound ..)
      intro s
      rw [q199]
      change _ ≤ q190 G _ s ↔ _
      rw [q191]
      simp only [q187,show q186 m+j-(q186 m+j-i)=i by omega,Nat.add_sub_cancel_left]
    · have hi : ¬i ≤ q186 m := by omega
      rw [G.edge _ _ (Or.inl (by dsimp [q63,q186] at *; omega))]
      simp [q211,hi]
  right_inv p := by
    apply Tracks.ext_pos
    funext t s
    change q190 (q215 p) t s = p.pos t s
    apply Nat.le_antisymm
    · apply (q199 p t _ s).mp
      rw [←q213]
      exact (q191 (q215 p) t _ s).mp le_rfl
    · apply (q191 ..).mpr
      change q211 p _ _ ≤ _
      rw [q213]
      exact (q199 ..).mpr le_rfl

end Hardinian.Geometry

namespace Hardinian.Geometry
open Hardinian.q166

abbrev q218 (m : ℕ) := (r : q183 (q186 m) m) × (c : q183 (q186 m) m) × q185 r c

private def q219 {m} (p : Tracks m) : q183 (q186 m) m :=
  ⟨fun i => ⟨p.pos 0 i, Nat.lt_succ_of_le (p.start i)⟩,fun _ _ h => p.q24 _ h⟩
private def q220 {m} (p : Tracks m) : q183 (q186 m) m :=
  ⟨fun i => ⟨p.pos (2*q186 m) i-q186 m, by have := p.high (2*q186 m) i; omega⟩,
    fun i j h => by
      have h' : p.pos (2*q186 m) i < p.pos (2*q186 m) j := p.q24 _ h
      have h0 := p.finish i
      change p.pos (2*q186 m) i-q186 m < p.pos (2*q186 m) j-q186 m
      omega⟩

def q221 {m} (p : Tracks m) : q218 m := by
  let v (t : Fin (2*q186 m+1)) : q184 (q186 m) m :=
    ⟨fun i => ⟨p.pos t.val i,by have := p.high t.val i; omega⟩,fun _ _ h => p.q24 t.val h⟩
  refine ⟨q219 p,q220 p,v,fun _ => rfl,?_,fun t s => p.move _ s⟩
  intro i
  change p.pos (2*q186 m) i = q186 m+(p.pos (2*q186 m) i-q186 m)
  have := p.finish i
  omega

private def q222 {m : ℕ} (t : ℕ) : Fin (2*q186 m+1) := ⟨min t (2*q186 m),by omega⟩
def q223 {m} (z : q218 m) : Tracks m where
  pos t i := ((z.2.2.val (q222 t)).val i).val
  q24 t := fun _ _ h => (z.2.2.val (q222 t)).property h
  high t i := by have := ((z.2.2.val (q222 t)).val i).isLt; omega
  start i := by
    change ((z.2.2.val 0).val i).val ≤ _
    rw [z.2.2.property.1]
    exact Nat.le_of_lt_succ (z.1.val i).isLt
  finish i := by
    have he : q222 (m:=m) (2*q186 m) = Fin.last (2*q186 m) := Fin.ext (min_self _)
    rw [he,z.2.2.property.2.1]
    omega
  move t i := by
    by_cases h : t < 2*q186 m
    · let t' : Fin (2*q186 m) := ⟨t,h⟩
      have e0 : q222 t=t'.castSucc := Fin.ext (min_eq_left h.le)
      have e1 : q222 (t+1)=t'.succ := Fin.ext (min_eq_left (by omega))
      rw [e0,e1]
      exact z.2.2.property.2.2 _ _
    · have e0 : q222 (m:=m) t=Fin.last (2*q186 m) := Fin.ext (min_eq_right (by omega))
      have e1 : q222 (m:=m) (t+1)=Fin.last (2*q186 m) := Fin.ext (min_eq_right (by omega))
      rw [e0,e1,z.2.2.property.2.1]
      exact ⟨Or.inl rfl,by omega,fun _ => rfl⟩
  hold t i ht := by
    have he : q222 (m:=m) t = q222 (2*q186 m) := Fin.ext (by dsimp [q222]; omega)
    rw [he]

private theorem q224 {m} {a b : q218 m} (hr : a.1=b.1) (hc : a.2.1=b.2.1)
    (hv : ∀ t i, ((a.2.2.val t).val i).val=((b.2.2.val t).val i).val) : a=b := by
  obtain ⟨r,c,v⟩ := a
  obtain ⟨r',c',w⟩ := b
  dsimp at hr hc
  subst r' c'
  have h : v=w := by
    apply Subtype.ext; funext t; apply Subtype.ext; funext i; exact Fin.ext (hv t i)
  rw [h]

def q225 (m : ℕ) : Tracks m ≃ q218 m where
  toFun := q221
  invFun := q223
  left_inv p := by
    apply Tracks.ext_pos
    funext t i
    change p.pos (min t (2*q186 m)) i = p.pos t i
    rcases le_total t (2*q186 m) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,p.hold t i h]
  right_inv z := by
    obtain ⟨r,c,v⟩ := z
    have hr : q219 (q223 ⟨r,c,v⟩)=r := by
      apply Subtype.ext; funext i; apply Fin.ext
      exact v.property.1 _
    have hc : q220 (q223 ⟨r,c,v⟩)=c := by
      apply Subtype.ext; funext i; apply Fin.ext
      change ((v.val (q222 (2*q186 m))).val i).val - q186 m = _
      have he : q222 (m:=m) (2*q186 m)=Fin.last (2*q186 m) := Fin.ext (min_self _)
      rw [he,v.property.2.1]; omega
    apply q224 hr hc
    intro t i
    change ((v.val (q222 t.val)).val i).val = _
    have he : q222 (m:=m) t.val=t := Fin.ext (min_eq_left (by have := t.isLt; omega))
    rw [he]

end Hardinian.Geometry

namespace Hardinian.Geometry
open Hardinian.q166

/-- The original Hardinian board is in bijection with the q24 family of padded
north/east paths. Both endpoint sets are part of the output. -/
def q226 (m : ℕ) : q173 m ≃ q218 m :=
  ((q181 m).trans (q217 m)).trans (q225 m)

theorem q227 (m : ℕ) : OMA.S_oeis_a365468.a (m+5) =
    ∑ r : q183 (q186 m) m, ∑ c : q183 (q186 m) m, Nat.card (q185 r c) := by
  classical
  let (r c : q183 (q186 m) m) : Finite (q185 r c) :=
    Subtype.finite
  rw [←q174,Nat.card_congr (q226 m)]
  change Nat.card ((r : q183 (q186 m) m) × (c : q183 (q186 m) m) × q185 r c) = _
  simp_rw [Nat.card_sigma]

theorem q228 (h : ∀ (m : ℕ) (r c : q183 (q186 m) m),
    (Nat.card (q185 r c) : ℝ) = (Matrix.of fun i j : Fin m =>
      (((r.val i).val+(c.val j).val).choose (r.val i).val:ℝ)).det) :
    ∀ m : ℕ, 1 ≤ m → (OMA.S_oeis_a365468.a (m+5):ℝ) = Hardinian.Enumeration.q168 m := by
  intro m _
  rw [q227]
  push_cast
  simp_rw [h]
  rfl

end Hardinian.Geometry

namespace Hardinian.q166
/-- The number of partial paths ending at the shifted column x at q222 t. -/
def q229 (N r t x : ℕ) : ℕ :=
  if x<N then if x=r+t then 1 else 0
  else if r+t<N then 0 else (min t x+r-N).choose (x-N)

@[simp] theorem step_hold (N t x : ℕ) : q182 N t x x ↔ N ≤ x := by unfold q182; omega
@[simp] theorem step_add (N t x : ℕ) : q182 N t x (x+1) ↔ t ≤ x := by unfold q182; omega

theorem q230 (N r x : ℕ) (hr : r ≤ N) : q229 N r 0 x = if x=r then 1 else 0 := by
  unfold q229
  split_ifs <;> simp_all <;> try omega
  all_goals apply Nat.choose_eq_zero_of_lt; omega

theorem q231 (N r c : ℕ) (hc : c≤N) : q229 N r (2*N) (N+c)=(r+c).choose r := by
  unfold q229
  rw [if_neg (by omega),if_neg (by omega),min_eq_right (by omega),show N+c+r-N=r+c by omega,
    show N+c-N=c by omega]
  simpa using (Nat.choose_symm (show c≤r+c by omega)).symm

theorem q232 (N r t : ℕ) : q229 N r (t+1) 0 = if N≤0 then q229 N r t 0 else 0 := by
  by_cases h : N=0
  · subst N;simp [q229]
  · simp [q229,show 0<N by omega,show ¬N≤0 by omega]

theorem q233 (N r t x : ℕ) : q229 N r (t+1) (x+1) =
    (if N≤x+1 then q229 N r t (x+1) else 0) + (if t≤x then q229 N r t x else 0) := by
  by_cases hi : x+1<N
  · have h := show x<N by omega
    simp only [q229,if_pos hi,if_pos h,if_neg (by omega : ¬N≤x+1),zero_add]
    split_ifs <;> omega
  by_cases he : x+1=N
  · subst N
    simp only [q229,lt_self_iff_false,↓reduceIte,le_refl,Nat.sub_self,Nat.choose_zero_right,
      Nat.lt_succ_self]
    split_ifs <;> omega
  have hx : N≤x := by omega
  have hxx : N≤x+1 := by omega
  simp only [q229,if_neg (by omega : ¬ x+1<N),if_neg (by omega : ¬x<N),if_pos hxx]
  by_cases ht : t≤x
  · simp only [if_pos ht,min_eq_left ht,min_eq_left (show t≤x+1 by omega),
      min_eq_left (show t+1≤x+1 by omega)]
    by_cases hs : r+t<N
    · rw [if_pos hs,if_pos hs,zero_add]
      split_ifs with h
      · rfl
      apply Nat.choose_eq_zero_of_lt
      omega
    · rw [if_neg hs,if_neg hs,if_neg (by omega : ¬r+(t+1)<N)]
      rw [show t+1+r-N=(t+r-N)+1 by omega,show x+1-N=(x-N)+1 by omega,Nat.choose_succ_succ']
      omega
  · have htx : x+1≤t := by omega
    simp only [if_neg ht,add_zero,min_eq_right htx,min_eq_right (show x+1≤t+1 by omega)]
    rw [if_neg (by omega : ¬ r+t<N),if_neg (by omega : ¬ r+(t+1)<N)]
end Hardinian.q166

namespace Hardinian.q166
open Finset Classical
/-- The q229 formula solves the one-particle transition on every column. -/
theorem q234 (N r t : ℕ) (y : Fin (2*N+1)) :
    (q229 N r (t+1) y.val:ℝ) = ∑ x : Fin (2*N+1),
      (q229 N r t x.val:ℝ) * (if q182 N t x.val y.val then 1 else 0) := by
  classical
  have split (x : Fin (2*N+1)) : (q229 N r t x.val:ℝ) * (if q182 N t x.val y.val then 1 else 0) =
      (if x=y then if N≤y.val then (q229 N r t y.val:ℝ) else 0 else 0) +
      (if x.val+1=y.val then if t≤x.val then (q229 N r t x.val:ℝ) else 0 else 0) := by
    by_cases same : x=y
    · subst x; simp [step_hold]
    by_cases near : x.val+1=y.val
    · have ns : x.val≠y.val := fun eq => same (Fin.ext eq)
      rw [if_neg same,if_pos near,←near,step_add]
      split_ifs <;> ring
    · have ns : x.val≠y.val := fun eq => same (Fin.ext eq)
      have no : ¬q182 N t x.val y.val := fun h => h.1.elim (fun h => ns h.symm) (fun h => near h.symm)
      simp [no,same,near]
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rcases y with ⟨y,hy⟩
  cases y with
  | zero => simp [q232]
  | succ z =>
    let a : Fin (2*N+1) := ⟨z,by omega⟩
    have eq (x:Fin (2*N+1)) : (x.val+1=z+1) ↔ x=a := by simp [a,Fin.ext_iff]
    simp only [eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [q233]
    push_cast
    split_ifs <;> rfl
end Hardinian.q166

namespace Hardinian.q166
open Finset Classical
private noncomputable def q235 (N t x y : ℕ) : ℝ := if q182 N t x y then 1 else 0
private noncomputable def q236 {m : ℕ} {X : Type} (A : Fin m → X → ℝ) (v : Fin m → X) :=
  (Matrix.of fun i j => A i (v j)).det

private theorem q237 {m : ℕ} {X : Type} [Fintype X] (A : Fin m → X → ℝ) (W : X → Fin m → ℝ) :
    (Matrix.of fun i j => ∑ x, A i x*W x j).det =
      ∑ v : Fin m → X, q236 A v * ∏ j, W (v j) j := by
  classical
  simp only [Matrix.det_apply',q236,Matrix.of_apply,Finset.sum_mul]
  have exp (a : Fin m → X → ℝ) : (∏ i, ∑ x, a i x) = ∑ v : Fin m → X, ∏ i, a i (v i) := by
    simpa using Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset X)) a
  simp_rw [exp]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro v _
  apply sum_congr rfl; intro σ _
  rw [Finset.prod_mul_distrib]; ring

private theorem q238 {m N t : ℕ} {y : q184 N m} {x : Fin m → Fin (2*N+1)}
    (h : ∀ i, q182 N t (x i).val (y.val i).val) : Monotone x := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hlt|rfl
  · have hi := (h i).1
    have hj := (h j).1
    have ht : (y.val i).val < (y.val j).val := y.property hlt
    change (x i).val ≤ (x j).val
    omega
  · rfl

private theorem q239 {m N t : ℕ} (x : Fin m → Fin (2*N+1)) (y : q184 N m) :
    (∏ i, q235 N t (x i).val (y.val i).val) = if ∀ i, q182 N t (x i).val (y.val i).val then 1 else 0 := by
  classical
  split_ifs with h
  · simp [q235,h]
  · push Not at h
    obtain ⟨j,hj⟩ := h
    apply prod_eq_zero (Finset.mem_univ j)
    simp [q235,hj]

/-- One diagonal of the square grid: sorted predecessor vectors give the
full alternating determinant expansion; colliding predecessor columns vanish. -/
theorem q240 {m N t : ℕ} (A : Fin m → Fin (2*N+1) → ℝ) (y : q184 N m) :
    (Matrix.of fun i j => ∑ x : Fin (2*N+1), A i x*(if q182 N t x.val (y.val j).val then 1 else 0)).det =
      ∑ x : q184 N m, if ∀ i, q182 N t (x.val i).val (y.val i).val then
        (Matrix.of fun i j => A i (x.val j)).det else 0 := by
  classical
  change (Matrix.of fun i j => ∑ x : Fin (2*N+1), A i x*q235 N t x.val (y.val j).val).det = _
  rw [q237]
  simp_rw [q239]
  let valid (x : Fin m → Fin (2*N+1)) := ∀ i, q182 N t (x i).val (y.val i).val
  let F (x : Fin m → Fin (2*N+1)) := if valid x then q236 A x else 0
  have eq := Finset.sum_subtype (F := (inferInstance : Fintype (q184 N m))) (p := fun x : Fin m → Fin (2*N+1) => StrictMono x)
    (univ.filter (fun x => StrictMono x)) (by simp) F
  change _ = ∑ x : q184 N m, F x.val
  rw [←eq,Finset.sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : valid x
  · change (q236 A x * (if valid x then 1 else 0)) = _
    simp only [if_pos h,mul_one]
    by_cases hs : StrictMono x
    · simp [hs,F,h]
    · rw [if_neg hs]
      have hn : ¬Function.Injective x := fun hi => hs ((q238 (y:=y) h).strictMono_of_injective hi)
      obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hn
      exact Matrix.det_zero_of_column_eq hne fun k => by simp [he]
  · change (q236 A x * (if valid x then 1 else 0)) = _
    simp [F,h]
end Hardinian.q166

namespace Hardinian.q166
open Finset
open Classical in
def q241 {R : Type*} (rel : ℕ → R → R → Prop) (s : R) (t : ℕ) (y : R) :=
  {v : Fin (t+1) → R // v 0=s ∧ v (Fin.last t)=y ∧
    ∀ i : Fin t, rel i.val (v i.castSucc) (v i.succ)}

private def q242 {R : Type*} {rel : ℕ → R → R → Prop} {s y : R} {t : ℕ}
    (v : q241 rel s (t+1) y) :
    (x : {x : R // rel t x y}) × q241 rel s t x.val := by
  let u (i : Fin (t+1)) := v.val i.castSucc
  have h := v.property.2.2 (Fin.last t)
  have he : rel t (u (Fin.last t)) y := by simpa [u,v.property.2.1] using h
  refine ⟨⟨_,he⟩,u,v.property.1,rfl,?_⟩
  intro i
  exact v.property.2.2 i.castSucc

private def q243 {R : Type*} {rel : ℕ → R → R → Prop} {s y : R} {t : ℕ}
    (z : (x : {x : R // rel t x y}) × q241 rel s t x.val) :
    q241 rel s (t+1) y := by
  obtain ⟨x,u⟩ := z
  refine ⟨Fin.snoc (α:=fun _ : Fin (t+2) => R) u.val y,by simp [u.property.1],by simp,?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [u.property.2.1] using x.property
  · change rel j.val (Fin.snoc (α:=fun _ : Fin (t+2) => R) u.val y (j.castSucc.castSucc)) (Fin.snoc (α:=fun _ : Fin (t+2) => R) u.val y j.succ.castSucc)
    simp only [Fin.snoc_castSucc]
    exact u.property.2.2 j

private def q244 {R : Type*} (rel : ℕ → R → R → Prop) (s : R) (t : ℕ) (y : R) :
    q241 rel s (t+1) y ≃ ((x : {x : R // rel t x y}) × q241 rel s t x.val) where
  toFun := q242
  invFun := q243
  left_inv v := by
    apply Subtype.ext
    change Fin.snoc (Fin.init v.val) y=v.val
    exact (congrArg (fun a => Fin.snoc (α:=fun _ : Fin (t+2) => R) (Fin.init v.val) a) v.property.2.1.symm).trans (Fin.snoc_init_self v.val)
  right_inv z := by
    obtain ⟨x,v⟩ := z
    have he : (q242 (q243 ⟨x,v⟩)).1=x := by
      apply Subtype.ext
      change Fin.snoc (α:=fun _ : Fin (t+2) => R) v.val y (Fin.last t).castSucc = x.val
      rw [Fin.snoc_castSucc,v.property.2.1]
    apply Sigma.ext he
    apply (Subtype.heq_iff_coe_eq ?_).mpr
    · funext i
      change Fin.snoc (α:=fun _ : Fin (t+2) => R) v.val y i.castSucc = v.val i
      rw [Fin.snoc_castSucc]
    · rw [he]
      exact fun _ => Iff.rfl

open Classical in
theorem q245 {R : Type*} (rel : ℕ → R → R → Prop) (s y : R) :
    Nat.card (q241 rel s 0 y) = if s=y then 1 else 0 := by
  by_cases e : s=y
  · subst y
    let z : q241 rel s 0 s := ⟨fun _ => s,rfl,rfl,fun i => Fin.elim0 i⟩
    have : Unique (q241 rel s 0 s) := ⟨⟨z⟩,fun v => by
      apply Subtype.ext; funext i
      have hi : i=0 := Fin.ext (by have := i.isLt; omega)
      rw [hi]; exact v.property.1⟩
    simp
  · have : IsEmpty (q241 rel s 0 y) := ⟨fun z => e (z.property.1.symm.trans z.property.2.1)⟩
    simp [e]

open Classical in
theorem q246 {R : Type*} [Fintype R] (rel : ℕ → R → R → Prop) (s : R) (t : ℕ) (y : R) :
    Nat.card (q241 rel s (t+1) y) = ∑ x : R, if rel t x y then Nat.card (q241 rel s t x) else 0 := by
  classical
  let (x : {x : R // rel t x y}) : Finite (q241 rel s t x.val) := Subtype.finite
  rw [Nat.card_congr (q244 rel s t y),Nat.card_sigma,← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp : ∀ x, x ∈ filter (fun w => rel t w y) univ ↔ rel t x y) (fun x => Nat.card (q241 rel s t x))).symm

end Hardinian.q166

namespace Hardinian.q166
open Finset Classical
def q247 {N m : ℕ} (r : q183 N m) : q184 N m :=
  ⟨fun i => ⟨(r.val i).val,by have := (r.val i).isLt; omega⟩,fun _ _ h => r.property h⟩

def q248 {N m : ℕ} (c : q183 N m) : q184 N m :=
  ⟨fun i => ⟨N+(c.val i).val,by have := (c.val i).isLt; omega⟩,by
    intro i j hij
    change N+(c.val i).val<N+(c.val j).val
    exact Nat.add_lt_add_left (c.property hij) N⟩

theorem q249 {N m : ℕ} (s y : q184 N m) :
    (Matrix.of fun i j => (if y.val j=s.val i then 1 else 0 : ℝ)).det =
      if s=y then 1 else 0 := by
  classical
  by_cases h : s=y
  · subst y
    rw [if_pos rfl]
    have eq : (Matrix.of fun i j => (if s.val j=s.val i then 1 else 0 : ℝ)) = 1 := by
      ext i j
      by_cases he : i=j
      · subst j; simp
      · simp [s.property.injective.eq_iff,he,Ne.symm he]
    rw [eq,Matrix.det_one]
  · rw [if_neg h,Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    have missing : ∃ j, y.val j ≠ s.val (σ j) := by
      by_contra! all
      have mono : StrictMono (⇑σ) := by
        intro i j hij
        apply s.property.lt_iff_lt.mp
        rw [←all i,←all j]
        exact y.property hij
      have hi := mono.eq_id
      apply h
      apply Subtype.ext
      funext j
      simpa using (show s.val ((id : Fin m → Fin m) j) = y.val j by rw [←hi]; exact (all j).symm)
    obtain ⟨j,hj⟩ := missing
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])]
    simp

theorem q250 {N m : ℕ} (r : q183 N m) (y : q184 N m) :
    (Matrix.of fun i j => (q229 N (r.val i).val 0 (y.val j).val : ℝ)).det =
      if q247 r=y then 1 else 0 := by
  classical
  rw [←q249]
  congr 1
  ext i j
  have h := (r.val i).isLt
  simp [q230 N _ _ (by omega : (r.val i).val ≤ N),q247,Fin.ext_iff]

end Hardinian.q166

namespace Hardinian.q166
open Finset Classical

private def q251 {N m : ℕ} (t : ℕ) (x y : q184 N m) : Prop :=
  ∀ i, q182 N t (x.val i).val (y.val i).val

private theorem q252 {N m : ℕ} (r : q183 N m) (t : ℕ) (y : q184 N m) :
    (Nat.card (q241 q251 (q247 r) t y) : ℝ) =
      (Matrix.of fun i j => (q229 N (r.val i).val t (y.val j).val : ℝ)).det := by
  classical
  induction t generalizing y with
  | zero => rw [q245,q250]; split_ifs <;> norm_num
  | succ t ih =>
    rw [q246]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
    have eq : (Matrix.of fun i j => (q229 N (r.val i).val (t+1) (y.val j).val : ℝ)) =
        (Matrix.of fun i j => ∑ x : Fin (2*N+1), (q229 N (r.val i).val t x.val : ℝ) *
          (if q182 N t x.val (y.val j).val then 1 else 0)) := by
      ext i j
      exact q234 N _ _ _
    rw [eq,q240]
    simp_rw [ih]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : q251 t x y <;> simp_all only [q251]

private def q253 {N m : ℕ} (r c : q183 N m) :
    q185 r c ≃ q241 q251 (q247 r) (2*N) (q248 c) where
  toFun v := ⟨v.val,Subtype.ext (funext fun i => Fin.ext (v.property.1 i)),
    Subtype.ext (funext fun i => Fin.ext (v.property.2.1 i)),v.property.2.2⟩
  invFun v := ⟨v.val,fun i => by rw [v.property.1]; rfl,
    fun i => by rw [v.property.2.1]; rfl,v.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite, padded nonintersecting paths are counted by the binomial minor. -/
theorem q254 {N m : ℕ} (r c : q183 N m) :
    (Nat.card (q185 r c) : ℝ) =
      (Matrix.of fun i j : Fin m => (((r.val i).val+(c.val j).val).choose (r.val i).val : ℝ)).det := by
  classical
  rw [Nat.card_congr (q253 r c),q252]
  congr 1
  ext i j
  change (q229 N (r.val i).val (2*N) (N+(c.val j).val) : ℝ) = _
  rw [q231 N _ _ (by have := (c.val j).isLt; omega)]
  rfl

end Hardinian.q166

theorem OMA.solution : type_of% @OMA.S_oeis_a365468.main :=
  Hardinian.limit_of_path_formula (Hardinian.Geometry.q228
    (fun _ r c => Hardinian.q166.q254 r c))
