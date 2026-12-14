import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R1_H1_R2
import Mathlib

-- Ported from Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R4.H1.R1.lean to the matching R6 target.
-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R4.H1.

/-! An initial prime-interval patch and a prime-interval gain-squaring theorem suffice
for the amplified structured source of PR 36701. The proof constructs the resource
schedule, extends a prime rule to intervals, translates the indicator by one, and
checks the selected logarithmic gain.

OpenAI supplied the progression mathematics and Lean source, revision
3344da59991ed94f9ba711217b29c1d760badfa6. Thomas Fredrickson with Codex
ported and assembled these arguments. @YevhenDiachenko0 supplied the target in
PR 36701 and @mucoucah supplied the original R3 reduction. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R1_H1_R2_H1_R1
open Real Filter MvPolynomial Set
open scoped NNReal BigOperators Topology Classical

/-- Initial single-prime patch for a progression-free weight. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  let rule := fun (x a b : ℝ) (D : ℕ) (pr : ℕ → Prop) =>
    ∀ (N : ℕ) (f : ℕ → ℝ), pr N → exp x ≤ N →
    (∀ i < N, f i ∈ Icc 0 1) →
    (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0) →
    a ≤ 𝔼 i : Fin N, f i.val → ∃ (d M u v : ℕ) (g : ℕ → ℝ),
      patch d (x-d) g ∧ d ≤ D ∧ 0 < v ∧ (∀ i < M, u+v*i < N) ∧
      exp (-x)*N ≤ M ∧ exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∃ (H : ℝ) (C : ℕ), 1 < H ∧ 1 ≤ C ∧ ∀ p ≥ (2 : ℝ), ∀ a ≥ exp (-p),
    rule ((2+p)^C) a (H*a) ⌊(2+p)^C⌋₊ Nat.Prime

/-- Two prime-interval estimates compose to square the gain. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  let rule := fun (x a b : ℝ) (D : ℕ) (pr : ℕ → Prop) =>
    ∀ (N : ℕ) (f : ℕ → ℝ), pr N → exp x ≤ N →
    (∀ i < N, f i ∈ Icc 0 1) →
    (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0) →
    a ≤ 𝔼 i : Fin N, f i.val → ∃ (d M u v : ℕ) (g : ℕ → ℝ),
      patch d (x-d) g ∧ d ≤ D ∧ 0 < v ∧ (∀ i < M, u+v*i < N) ∧
      exp (-x)*N ≤ M ∧ exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ H > (1:ℝ), ∃ κ : ℝ, ∃ E : ℕ, 0 < κ ∧ κ < 1 ∧ 1 ≤ κ^2*H ∧ 2 ≤ E ∧
  ∀ (x a G : ℝ) (d : ℕ), 2 ≤ x → exp (-x) ≤ a → 1 < G → G^2*a ≤ 1 →
    rule x a (G*a) d Nat.Prime → rule x (G*a) (G^2*a) d Nat.Prime →
    rule ((2+x)^E) a (κ*G^2*a) ((k-1)*d) Nat.Prime

/- Prime subinterval selection for the one-dimensional relative patch base. -/
namespace Erdos142Lifting

open scoped BigOperators

lemma sum_blocks (f : ℕ → ℝ) (P t : ℕ) :
    (∑ x ∈ Finset.range (t * P), f x) =
      ∑ b ∈ Finset.range t, ∑ j ∈ Finset.range P, f (b * P + j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem exists_dense_block {N P : ℕ} {a δ : ℝ}
    (ha : 0 ≤ a) (f : ℕ → ℝ) (hf : ∀ i < N, f i ≤ 1)
    (hmean : (a + δ) * N ≤ ∑ i ∈ Finset.range N, f i)
    (hrem : (N % P : ℕ) < δ * (N : ℝ)) :
    ∃ b : ℕ, (b + 1) * P ≤ N ∧ a * P ≤ ∑ j ∈ Finset.range P, f (b * P + j) := by
  let t := N / P
  have hN : t * P + N % P = N := by simpa [t, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div N P
  by_contra! h
  have hb : ∀ b ∈ Finset.range t, (∑ j ∈ Finset.range P, f (b * P + j)) ≤ a * P := by
    intro b hb
    apply le_of_lt (h b ?_)
    exact (Nat.mul_le_mul_right P (Finset.mem_range.mp hb)).trans (by omega)
  have hblocks := Finset.sum_le_sum hb
  rw [← sum_blocks, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hblocks
  have htail : (∑ j ∈ Finset.range (N % P), f (t * P + j)) ≤ ((N % P : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (N % P), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        apply hf
        have := Finset.mem_range.mp hj
        omega
      _ = _ := by simp
  have hsum := Finset.sum_range_add f (t * P) (N % P)
  rw [hN] at hsum
  have hle : (t : ℝ) * P ≤ N := by exact_mod_cast (show t * P ≤ N by omega)
  nlinarith [mul_le_mul_of_nonneg_left hle ha]

lemma sixteen_le_exp_four : (16 : ℝ) ≤ Real.exp 4 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
       _ ≤ Real.exp 1 ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) h _
       _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num

/-- The prime has sufficient side length for the absolute rule, leaves less than
the available surplus in an incomplete final block, and keeps enough relative length
to compose with an absolute slice of cost p. -/
theorem exists_prime_block_size {p : ℝ} (hp : 2 ≤ p) {N : ℕ}
    (hN : Real.exp ((p + 2) ^ 2) ≤ (N : ℝ)) :
    ∃ P : ℕ, Nat.Prime P ∧ Real.exp p ≤ P ∧
      (N % P : ℕ) < Real.exp (-p) * (N : ℝ) ∧
      Real.exp (-((p + 2) ^ 2)) * (N : ℝ) ≤ Real.exp (-p) * (P : ℝ) := by
  let x := Real.exp (-p) * (N : ℝ) / 4
  have h4 : 2*p + 4 ≤ (p+2)^2 := by nlinarith [sq_nonneg p]
  have hsize : 16 * Real.exp p * Real.exp p ≤ (N : ℝ) := by
    calc
      _ ≤ Real.exp 4 * Real.exp p * Real.exp p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sixteen_le_exp_four (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (2*p + 4) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ _ := (Real.exp_le_exp.mpr h4).trans hN
  have hex : Real.exp p * Real.exp (-p) = 1 := by rw [← Real.exp_add]; simp
  have he : 1 ≤ Real.exp p := Real.one_le_exp (by linarith)
  have hxp : 4 * Real.exp p ≤ x := by
    have hl := mul_le_mul_of_nonneg_right hsize (Real.exp_pos (-p)).le
    dsimp [x]
    nlinarith only [hl, congrArg (fun z : ℝ => 16 * Real.exp p * z) hex]
  let m := ⌊x⌋₊
  have hmf : (m : ℝ) ≤ x := Nat.floor_le (by linarith : 0 ≤ x)
  have hfm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm1 : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  obtain ⟨P,hprime,hmP,hPm⟩ := Nat.exists_prime_lt_and_le_two_mul m hm1.ne'
  have hpl : (m : ℝ) < P := by exact_mod_cast hmP
  have hpu : (P : ℝ) ≤ 2*m := by exact_mod_cast hPm
  have hδ : 0 < Real.exp (-p) * (N : ℝ) := by dsimp [x] at hxp; linarith
  refine ⟨P, hprime, by linarith, ?_, ?_⟩
  · have hr : ((N % P : ℕ) : ℝ) < P := by exact_mod_cast Nat.mod_lt N hprime.pos
    dsimp [x] at hmf
    linarith
  · have hfrac : (N : ℝ) ≤ 8 * (P:ℝ) * Real.exp p := by
      have hx2 : x ≤ 2 * (P:ℝ) := by linarith
      dsimp [x] at hx2
      have hl := mul_le_mul_of_nonneg_right hx2 (Real.exp_pos p).le
      nlinarith only [hl, congrArg (fun z : ℝ => (N:ℝ)*z) hex]
    have hcoeff : 8 ≤ Real.exp ((p+2)^2 - 2*p) :=
      (by linarith [sixteen_le_exp_four] : (8:ℝ) ≤ Real.exp 4).trans
        (Real.exp_le_exp.mpr (by linarith))
    have hprod := mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos p).le
    have hfac : 8 * Real.exp p ≤ Real.exp ((p+2)^2 - p) := by
      rw [← Real.exp_add] at hprod
      exact (show (p + 2)^2 - 2*p+p = (p+2)^2-p by ring) ▸ hprod
    have hfinal : (N:ℝ) ≤ (P:ℝ)*Real.exp ((p+2)^2-p) := by nlinarith [mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg P)]
    have hn := mul_le_mul_of_nonneg_left hfinal (Real.exp_pos (-((p+2)^2))).le
    have heq : Real.exp (-((p+2)^2)) * Real.exp ((p+2)^2-p) = Real.exp (-p) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_left_comm, heq, mul_comm] at hn
    simpa only [mul_comm] using hn
end Erdos142Lifting

open Erdos142Lifting Real MvPolynomial Set
open scoped NNReal BigOperators
private theorem extend_to_intervals :
  ∀ k : ℕ, 4 ≤ k →
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  let rule := fun (x a b : ℝ) (D : ℕ) (pr : ℕ → Prop) =>
    ∀ (N : ℕ) (f : ℕ → ℝ), pr N → exp x ≤ N →
    (∀ i < N, f i ∈ Icc 0 1) →
    (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0) →
    a ≤ 𝔼 i : Fin N, f i.val → ∃ (d M u v : ℕ) (g : ℕ → ℝ),
      patch d (x-d) g ∧ d ≤ D ∧ 0 < v ∧ (∀ i < M, u+v*i < N) ∧
      exp (-x)*N ≤ M ∧ exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  ∀ (x a b : ℝ) (d : ℕ), 2 ≤ x → exp (-x) ≤ a →
    rule x a b d Nat.Prime → rule ((2+x)^2) (2*a) b d (fun _ => True) := by
  intro k hk patch rule x a b d hx ha prime N f _ hN hf hfree hfmean
  obtain ⟨P,hP,hsize,hrem,hlen⟩ := exists_prime_block_size hx (by simpa only [add_comm x 2] using hN)
  have hNpos : (0:ℝ) < N := (exp_pos _).trans_le hN
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fin.sum_univ_eq_sum_range] at hfmean
  have hsum : (a+exp (-x))*(N:ℝ) ≤ ∑ i ∈ Finset.range N, f i :=
    (mul_le_mul_of_nonneg_right (by linarith : a+exp (-x) ≤ 2*a) hNpos.le).trans ((le_div_iff₀ hNpos).mp hfmean)
  obtain ⟨m,hm,hdense⟩ := exists_dense_block ((exp_pos _).le.trans ha) f
    (fun i hi => (hf i hi).2) hsum hrem
  have hins (i : ℕ) (hi : i < P) : m*P+i < N := by rw [Nat.add_mul,Nat.one_mul] at hm; omega
  let F := fun i => f (m*P+i)
  have hFp : a ≤ 𝔼 i : Fin P, F i.val := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Fin.sum_univ_eq_sum_range,le_div_iff₀ (Nat.cast_pos.mpr hP.pos)]
    exact hdense
  have hFfree : ¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < P ∧ F (u+j*v) ≠ 0 := by
    rintro ⟨u,v,hv,h⟩
    refine hfree ⟨m*P+u,v,hv,fun j hj => ?_⟩
    rw [Nat.add_assoc]
    exact ⟨hins _ (h j hj).1,(h j hj).2⟩
  obtain ⟨d',M,u,v,g,hpatch,hd,hv,hi,hM,hs⟩ := prime P F hP hsize
    (fun i h => hf _ (hins i h)) hFfree hFp
  obtain ⟨w,Q,φ,L,hw,hwi,hQ,hφ,hsup,hLip,hL,hg⟩ := hpatch
  have hcost : x ≤ (2+x)^2 := by nlinarith [sq_nonneg x]
  refine ⟨d',M,m*P+u,v,g,⟨w,Q,φ,L,hw,hwi,hQ,hφ,hsup,hLip,?_,hg⟩,hd,hv,?_,?_,?_⟩
  · exact hL.trans (exp_le_exp.mpr (sub_le_sub_right hcost _))
  · intro j hj; rw [Nat.add_assoc]; exact hins _ (hi j hj)
  · simpa only [add_comm x 2] using hlen.trans hM
  · apply (exp_le_exp.mpr (neg_le_neg hcost)).trans
    simpa only [F,Nat.add_assoc] using hs

private theorem selected_schedule :
  ∀ (b C E : ℕ) (H κ : ℝ), 1 ≤ b → 1 ≤ C → 2 ≤ E → 1 < H →
  0 < κ → κ < 1 → 1 ≤ κ^2*H →
  let t := 1/(4*log E)
  let β := 1-t*log 2/2
  ∃ B D T : ℝ, 0 < B ∧ 0 < D ∧ 2 ≤ T ∧ ∀ p > T,
    let j := ⌊t*log p⌋₊
    ∃ x G : ℕ → ℝ, x 0 = (2+p)^C ∧ G 0 = H ∧
      (∀ i, x (i+1) = (2+x i)^E ∧ G (i+1) = κ*G i^2) ∧
      (∀ i, p ≤ x i ∧ 1 < G i ∧ 1 ≤ κ^2*G i) ∧
      G j^2*exp (-p) ≤ 1 ∧ (κ*H)^(2^j) ≤ G j ∧
      (∀ d ≤ b^j * ⌊(2+p)^C⌋₊, log ((d:ℝ)+1) ≤ B*log (2+p)) ∧
      let U := (2+x j)^2
      1 ≤ U ∧ log U ≤ D*p^(1/4:ℝ)*log (2+p) ∧
      ∀ N : ℕ, 1 < N → p^β+log 2 ≤ log (log N) → exp U ≤ N := by
  classical
  let amplificationGain (κ H₀ : ℝ) (j : ℕ) : ℝ := Nat.rec H₀ (fun _ g => κ * g ^ 2) j
  have amplificationGain_closed {κ : ℝ} (hκ : κ ≠ 0) (H₀ : ℝ) (j : ℕ) :
      amplificationGain κ H₀ j = κ⁻¹ * (κ * H₀) ^ (2 ^ j) := by
    induction j with
    | zero => simp [amplificationGain, hκ]
    | succ j ih =>
      change κ * amplificationGain κ H₀ j ^ 2 = _
      rw [ih, show (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 from pow_succ 2 j,
        pow_mul]
      field_simp
  have amplificationGain_pos {κ H₀ : ℝ} (hκ : 0 < κ) (hH : 0 < H₀) (j : ℕ) :
      0 < amplificationGain κ H₀ j := by
    rw [amplificationGain_closed hκ.ne']
    positivity
  let amplificationResource (p : ℝ) (D K j : ℕ) : ℝ := Nat.rec ((2 + p) ^ D) (fun _ x => (2 + x) ^ K) j
  have amplificationResource_ge_two {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
      2 ≤ amplificationResource p D K j := by
    induction j with
    | zero =>
      change 2 ≤ (2 + p) ^ D
      have h := pow_le_pow_right₀ (show 1 ≤ 2 + p by linarith) hD
      simp only [pow_one] at h
      linarith
    | succ j ih =>
      change 2 ≤ (2 + amplificationResource p D K j) ^ K
      have h := pow_le_pow_right₀ (show 1 ≤ 2 + amplificationResource p D K j by linarith) hK
      simp only [pow_one] at h
      linarith
  have log_amplificationResource_le {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) (j : ℕ) :
      Real.log (amplificationResource p D K j) ≤
        (K : ℝ) ^ j * (D * Real.log (2 + p) + 2 * Real.log 2) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKreal : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hmain : ∀ j : ℕ, Real.log (amplificationResource p D K j) + 2 * Real.log 2 ≤
        (K : ℝ) ^ j * (D * Real.log (2 + p) + 2 * Real.log 2) := by
      intro j
      induction j with
      | zero => simp [amplificationResource, Real.log_pow]
      | succ j ih =>
        have hx := amplificationResource_ge_two hp hD (by omega : 1 ≤ K) j
        have hlog : Real.log (2 + amplificationResource p D K j) ≤
            Real.log (amplificationResource p D K j) + Real.log 2 := by
          calc
            _ ≤ Real.log (amplificationResource p D K j * 2) :=
              Real.log_le_log (by linarith) (by linarith)
            _ = _ := Real.log_mul (by linarith) (by norm_num)
        have hstep : Real.log (amplificationResource p D K (j + 1)) =
            K * Real.log (2 + amplificationResource p D K j) := by
          change Real.log ((2 + amplificationResource p D K j) ^ K) = _
          rw [Real.log_pow]
        rw [hstep, pow_succ]
        have hlogK := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ K by positivity)
        have hihK := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ K by positivity)
        nlinarith
    exact (by linarith [hmain j])
  have pow_log_exchange {b p : ℝ} (hb : 0 < b) (hp : 0 < p) (t : ℝ) :
      b ^ (t * Real.log p) = p ^ (t * Real.log b) := by
    rw [Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hp]
    congr 1
    ring
  have pow_floor_log_le {b p t : ℝ} (hb : 1 < b) (hp : 1 ≤ p) (ht : 0 ≤ t) :
      b ^ ⌊t * Real.log p⌋₊ ≤ p ^ (t * Real.log b) := by
    rw [← pow_log_exchange (by linarith : 0 < b) (by linarith : 0 < p) t,
      ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hb.le
    exact Nat.floor_le (mul_nonneg ht (Real.log_nonneg hp))
  have div_le_pow_floor_log {b p t : ℝ} (hb : 1 < b) (hp : 0 < p) :
      p ^ (t * Real.log b) / b ≤ b ^ ⌊t * Real.log p⌋₊ := by
    have hb0 : 0 < b := by linarith
    apply (div_le_iff₀ hb0).mpr
    calc
      p ^ (t * Real.log b) = b ^ (t * Real.log p) := (pow_log_exchange hb0 hp t).symm
      _ ≤ b ^ ((⌊t * Real.log p⌋₊ : ℝ) + 1) :=
        Real.rpow_le_rpow_of_exponent_le hb.le (Nat.lt_floor_add_one _).le
      _ = b ^ ⌊t * Real.log p⌋₊ * b := by
        rw [Real.rpow_add hb0, Real.rpow_one, Real.rpow_natCast]
  let levelCoefficient (K : ℝ) : ℝ := 1 / (4 * Real.log K)
  let gainExponent (K : ℝ) : ℝ := levelCoefficient K * Real.log 2
  let potentialExponent (K : ℝ) : ℝ := 1 - gainExponent K / 2
  have levelCoefficient_pos {K : ℝ} (hK : 1 < K) : 0 < levelCoefficient K := by
    unfold levelCoefficient
    exact one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos hK))
  have levelCoefficient_mul_log {K : ℝ} (hK : 1 < K) :
      levelCoefficient K * Real.log K = 1 / 4 := by
    unfold levelCoefficient
    have hlog : Real.log K ≠ 0 := (Real.log_pos hK).ne'
    field_simp
  have gainExponent_pos_le_quarter {K : ℝ} (hK : 2 ≤ K) :
      0 < gainExponent K ∧ gainExponent K ≤ 1 / 4 := by
    have hK1 : 1 < K := by linarith
    have ht := levelCoefficient_pos hK1
    constructor
    · exact mul_pos ht (Real.log_pos (by norm_num))
    · have hlog : Real.log 2 ≤ Real.log K := Real.log_le_log (by norm_num) hK
      have h := mul_le_mul_of_nonneg_left hlog ht.le
      rwa [levelCoefficient_mul_log hK1] at h
  have potentialExponent_bounds {K : ℝ} (hK : 2 ≤ K) :
      1 / 4 < potentialExponent K ∧ potentialExponent K < 1 ∧
        potentialExponent K + gainExponent K - 1 = gainExponent K / 2 := by
    obtain ⟨hν0, hν1⟩ := gainExponent_pos_le_quarter hK
    unfold potentialExponent
    constructor
    · linarith
    constructor
    · linarith
    · ring
  have resource_base_at_selected_level {K p : ℝ} (hK : 1 < K) (hp : 1 ≤ p) :
      K ^ ⌊levelCoefficient K * Real.log p⌋₊ ≤ p ^ (1 / 4 : ℝ) := by
    have h := pow_floor_log_le hK hp (levelCoefficient_pos hK).le
    rwa [levelCoefficient_mul_log hK] at h
  have gain_base_at_selected_level {K p : ℝ} (hK : 1 < K) (hp : 1 ≤ p) :
      p ^ gainExponent K / 2 ≤ (2 : ℝ) ^ ⌊levelCoefficient K * Real.log p⌋₊ ∧
        (2 : ℝ) ^ ⌊levelCoefficient K * Real.log p⌋₊ ≤ p ^ gainExponent K := by
    constructor
    · exact div_le_pow_floor_log (by norm_num) (by linarith)
    · exact pow_floor_log_le (by norm_num) hp (levelCoefficient_pos hK).le
  have amplificationResource_add_two_le_succ {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
      amplificationResource p D K j + 2 ≤ amplificationResource p D K (j + 1) := by
    have hj := amplificationResource_ge_two hp hD hK j
    have hpow := pow_le_pow_right₀
      (show 1 ≤ 2 + amplificationResource p D K j by linarith) hK
    simpa only [pow_one, amplificationResource, add_comm] using hpow
  have amplificationResource_strictMono {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) :
      StrictMono (amplificationResource p D K) := by
    apply strictMono_nat_of_lt_succ
    intro j
    have h := amplificationResource_add_two_le_succ hp hD hK j
    linarith
  have amplificationResource_monotone {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) :
      Monotone (amplificationResource p D K) :=
    (amplificationResource_strictMono hp hD hK).monotone
  have amplificationResource_zero_le {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
      amplificationResource p D K 0 ≤ amplificationResource p D K j :=
    amplificationResource_monotone hp hD hK (Nat.zero_le j)
  have amplificationResource_parameter_le_zero {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) : p ≤ amplificationResource p D K 0 := by
    have hpow := pow_le_pow_right₀ (show 1 ≤ 2 + p by linarith) hD
    simp only [pow_one] at hpow
    change p ≤ (2 + p) ^ D
    linarith
  have amplificationResource_parameter_le {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (j : ℕ) :
      p ≤ amplificationResource p D K j :=
    (amplificationResource_parameter_le_zero (K := K) hp hD).trans
      (amplificationResource_zero_le hp hD hK j)
  have amplificationFinalCost_one_le {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (E j : ℕ) :
      1 ≤ (2 + amplificationResource p D K j) ^ E := by
    apply one_le_pow₀
    have h := amplificationResource_ge_two hp hD hK j
    linarith
  have amplificationFinalCost_add_two_le {p : ℝ} {D K E : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (hE : 1 ≤ E) (j : ℕ) :
      amplificationResource p D K j + 2 ≤ (2 + amplificationResource p D K j) ^ E := by
    have h := amplificationResource_ge_two hp hD hK j
    have hpow := pow_le_pow_right₀
      (show 1 ≤ 2 + amplificationResource p D K j by linarith) hE
    simpa only [pow_one, add_comm] using hpow
  have amplificationFinalCost_resource_le {p : ℝ} {D K E : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (hE : 1 ≤ E) (j : ℕ) :
      amplificationResource p D K j ≤ (2 + amplificationResource p D K j) ^ E := by
    have h := amplificationFinalCost_add_two_le hp hD hK hE j
    linarith
  have amplificationFinalCost_pos {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 1 ≤ K) (E j : ℕ) :
      0 < (2 + amplificationResource p D K j) ^ E :=
    zero_lt_one.trans_le (amplificationFinalCost_one_le hp hD hK E j)
  have eventually_rpow_log_le {μ δ A B : ℝ}
      (hgap : μ < δ) (hA : 0 < A) (hB : 0 < B) :
      ∀ᶠ p : ℝ in atTop, B * p ^ μ * Real.log (2 + p) ≤ A * p ^ δ := by
    have heps : 0 < A / (2 * B) := div_pos hA (by positivity)
    have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr hgap)).bound heps
    filter_upwards [hsmall, eventually_ge_atTop (2 : ℝ)] with p hsmall hp
    have hp0 : 0 < p := by linarith
    have hlog0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hpow0 : 0 ≤ p ^ (δ - μ) := Real.rpow_nonneg hp0.le _
    simp only [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hpow0] at hsmall
    have hlog : Real.log (2 + p) ≤ 2 * Real.log p := by
      rw [show 2 * Real.log p = Real.log (p * p) by rw [Real.log_mul hp0.ne' hp0.ne']; ring]
      apply Real.log_le_log (by linarith)
      nlinarith
    have hco : 0 ≤ B * p ^ μ := mul_nonneg hB.le (Real.rpow_nonneg hp0.le _)
    calc
      B * p ^ μ * Real.log (2 + p) ≤ B * p ^ μ * (2 * Real.log p) :=
        mul_le_mul_of_nonneg_left hlog hco
      _ = (2 * B * p ^ μ) * Real.log p := by ring
      _ ≤ (2 * B * p ^ μ) * (A / (2 * B) * p ^ (δ - μ)) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = A * p ^ δ := by
        have hpow : p ^ μ * p ^ (δ - μ) = p ^ δ := by
          rw [← Real.rpow_add hp0]
          congr 1
          ring
        calc
          _ = A * (p ^ μ * p ^ (δ - μ)) := by field_simp
          _ = _ := by rw [hpow]
  let LowDensityThreshold (H a : ℝ) : Prop := 0 < a ∧ H ^ 2 * a ≤ 1
  have amplificationGain_low_density_parameters {κ H₀ : ℝ}
      (hκ : 0 < κ) (hκ1 : κ < 1) (hH : 1 < H₀) (hκH : 1 ≤ κ ^ 2 * H₀) (j : ℕ) :
      1 < amplificationGain κ H₀ j ∧ 1 ≤ κ ^ 2 * amplificationGain κ H₀ j := by
    induction j with
    | zero => exact ⟨hH, hκH⟩
    | succ j ih =>
      let H := amplificationGain κ H₀ j
      have hH0 : 0 < H := by dsimp only [H]; linarith [ih.1]
      have hkk : κ ^ 2 < κ := by nlinarith
      have hκH' : 1 < κ * H :=
        ih.2.trans_lt (mul_lt_mul_of_pos_right hkk hH0)
      have hgrow : H < κ * H ^ 2 := by
        have h := mul_lt_mul_of_pos_right hκH' hH0
        nlinarith
      constructor
      · exact ih.1.trans hgrow
      · exact ih.2.trans (mul_le_mul_of_nonneg_left hgrow.le (sq_nonneg κ))
  have log_amplificationGain_le {κ H₀ : ℝ}
      (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hH : 0 < H₀) (j : ℕ) :
      Real.log (amplificationGain κ H₀ j) ≤ (2 : ℝ) ^ j * Real.log H₀ := by
    induction j with
    | zero => simp [amplificationGain]
    | succ j ih =>
      have hpos := amplificationGain_pos hκ hH j
      have hlogκ : Real.log κ ≤ 0 := Real.log_nonpos hκ.le hκ1
      change Real.log (κ * amplificationGain κ H₀ j ^ 2) ≤ _
      rw [Real.log_mul hκ.ne' (pow_ne_zero _ hpos.ne'),
        Real.log_pow, pow_succ]
      push_cast
      linarith
  have log_gain_at_selected_level_le {κ H₀ K p : ℝ}
      (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hH : 1 ≤ H₀) (hK : 1 < K) (hp : 1 ≤ p) :
      Real.log (amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊) ≤
        p ^ gainExponent K * Real.log H₀ := by
    exact (log_amplificationGain_le hκ hκ1 (by linarith) _).trans
      (mul_le_mul_of_nonneg_right (gain_base_at_selected_level hK hp).2 (Real.log_nonneg hH))
  have eventually_low_density_at_selected_level {κ H₀ K : ℝ}
      (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hH : 1 ≤ H₀) (hK : 2 ≤ K) :
      ∀ᶠ p : ℝ in atTop,
        LowDensityThreshold (amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊)
          (Real.exp (-p)) := by
    obtain ⟨hν, hνq⟩ := gainExponent_pos_le_quarter hK
    have hν1 : gainExponent K < 1 := by linarith
    have hpow := (tendsto_rpow_atTop (sub_pos.mpr hν1)).eventually_ge_atTop (2 * Real.log H₀)
    filter_upwards [hpow, eventually_ge_atTop (1 : ℝ)] with p hpow hp
    have hp0 : 0 < p := by linarith
    have hlog := log_gain_at_selected_level_le (K := K) hκ hκ1 hH (by linarith) hp
    have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hp0.le (gainExponent K))
    have hid : p ^ (1 - gainExponent K) * p ^ gainExponent K = p := by
      rw [← Real.rpow_add hp0, sub_add_cancel, Real.rpow_one]
    rw [hid] at hmul
    let H := amplificationGain κ H₀ ⌊levelCoefficient K * Real.log p⌋₊
    have hH0 : 0 < H := amplificationGain_pos hκ (by linarith) _
    have hlogbound : 2 * Real.log H - p ≤ 0 := by dsimp only [H]; linarith
    refine ⟨Real.exp_pos _, ?_⟩
    change H ^ 2 * Real.exp (-p) ≤ 1
    calc
      H ^ 2 * Real.exp (-p) = Real.exp (2 * Real.log H - p) := by
        rw [Real.exp_sub, show 2 * Real.log H = Real.log H + Real.log H by ring,
          Real.exp_add, Real.exp_log hH0, Real.exp_neg]
        ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr hlogbound
  have amplificationResource_log_at_selected_level {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) :
      Real.log (amplificationResource p D K ⌊levelCoefficient K * Real.log p⌋₊) ≤
        ((D : ℝ) + 2) * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
    have hp1 : 1 ≤ p := by linarith
    have hK1 : (1 : ℝ) < K := by exact_mod_cast (show 1 < K by omega)
    have hlog : 0 ≤ Real.log (2 + p) := Real.log_nonneg (by linarith)
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2p : Real.log 2 ≤ Real.log (2 + p) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hinner : (D : ℝ) * Real.log (2 + p) + 2 * Real.log 2 ≤
        ((D : ℝ) + 2) * Real.log (2 + p) := by nlinarith
    calc
      _ ≤ (K : ℝ) ^ ⌊levelCoefficient K * Real.log p⌋₊ *
          (D * Real.log (2 + p) + 2 * Real.log 2) :=
        log_amplificationResource_le hp hD hK _
      _ ≤ p ^ (1 / 4 : ℝ) * (D * Real.log (2 + p) + 2 * Real.log 2) :=
        mul_le_mul_of_nonneg_right (resource_base_at_selected_level hK1 hp1) (by positivity)
      _ ≤ p ^ (1 / 4 : ℝ) * (((D : ℝ) + 2) * Real.log (2 + p)) :=
        mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg (by linarith) _)
      _ = _ := by ring
  have amplificationResource_log_add_two_at_selected_level {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) :
      Real.log (2 + amplificationResource p D K ⌊levelCoefficient K * Real.log p⌋₊) ≤
        ((D : ℝ) + 3) * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
    let j := ⌊levelCoefficient (K : ℝ) * Real.log p⌋₊
    have hr := amplificationResource_ge_two hp hD (by omega : 1 ≤ K) j
    have hlog : 0 ≤ Real.log (2 + p) := Real.log_nonneg (by linarith)
    have hq : 1 ≤ p ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hc : Real.log 2 ≤ p ^ (1 / 4 : ℝ) * Real.log (2 + p) :=
      (Real.log_le_log (by norm_num) (by linarith : 2 ≤ 2 + p)).trans
        (le_mul_of_one_le_left hlog hq)
    have hlift : Real.log (2 + amplificationResource p D K j) ≤
        Real.log (amplificationResource p D K j) + Real.log 2 := by
      calc
        _ ≤ Real.log (amplificationResource p D K j * 2) :=
          Real.log_le_log (by linarith) (by linarith)
        _ = _ := Real.log_mul (by linarith) (by norm_num)
    calc
      _ ≤ Real.log (amplificationResource p D K j) + Real.log 2 := hlift
      _ ≤ ((D : ℝ) + 2) * p ^ (1 / 4 : ℝ) * Real.log (2 + p) +
          p ^ (1 / 4 : ℝ) * Real.log (2 + p) :=
        add_le_add (amplificationResource_log_at_selected_level hp hD hK) hc
      _ = _ := by ring
  let amplificationSourceLogCoefficient (D E : ℕ) : ℝ :=
    (E : ℝ) * ((D : ℝ) + 3)
  have amplificationSourceLogCoefficient_pos (D : ℕ) {E : ℕ} (hE : 1 ≤ E) :
      0 < amplificationSourceLogCoefficient D E := by
    unfold amplificationSourceLogCoefficient
    have hE0 : (0 : ℝ) < E := by exact_mod_cast (show 0 < E by omega)
    positivity
  have amplificationSource_final_cost_log_bound {p : ℝ} {D K : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) (E : ℕ) :
      Real.log ((2 + amplificationResource p D K ⌊levelCoefficient K * Real.log p⌋₊) ^ E) ≤
        amplificationSourceLogCoefficient D E * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
    rw [Real.log_pow]
    calc
      _ ≤ (E : ℝ) * (((D : ℝ) + 3) * p ^ (1 / 4 : ℝ) * Real.log (2 + p)) :=
        mul_le_mul_of_nonneg_left (amplificationResource_log_add_two_at_selected_level hp hD hK)
          (Nat.cast_nonneg E)
      _ = _ := by unfold amplificationSourceLogCoefficient; ring
  have amplificationSource_final_cost_spec {p : ℝ} {D K E : ℕ}
      (hp : 2 ≤ p) (hD : 1 ≤ D) (hK : 2 ≤ K) (hE : 1 ≤ E) :
      let j := ⌊levelCoefficient (K : ℝ) * Real.log p⌋₊
      let Pj := amplificationResource p D K j
      let U := (2 + Pj) ^ E
      1 ≤ U ∧ Pj ≤ U ∧ 0 < U ∧
        Real.log U ≤ amplificationSourceLogCoefficient D E *
          p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
    dsimp only
    refine ⟨amplificationFinalCost_one_le hp hD (by omega) E _,
      amplificationFinalCost_resource_le hp hD (by omega) hE _,
      amplificationFinalCost_pos hp hD (by omega) E _,
      amplificationSource_final_cost_log_bound hp hD hK E⟩
  let amplificationSourceRankLogConstant (b C : ℕ) (K : ℝ) : ℝ :=
    1 + levelCoefficient K * Real.log b + C
  have amplificationSourceRankLogConstant_pos {b C : ℕ} {K : ℝ}
      (hb : 1 ≤ b) (hK : 1 < K) :
      0 < amplificationSourceRankLogConstant b C K := by
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hprod := mul_nonneg (levelCoefficient_pos hK).le (Real.log_nonneg hb')
    unfold amplificationSourceRankLogConstant
    have := Nat.cast_nonneg (α := ℝ) C
    linarith
  have log_linear_amplification_rank_le {b C d : ℕ} {K p : ℝ}
      (hb : 1 ≤ b) (hK : 1 < K) (hp : 2 ≤ p)
      (hd : d ≤ b ^ ⌊levelCoefficient K * Real.log p⌋₊ * ⌊(2 + p) ^ C⌋₊) :
      Real.log ((d : ℝ) + 1) ≤
        amplificationSourceRankLogConstant b C K * Real.log (2 + p) := by
    let j := ⌊levelCoefficient K * Real.log p⌋₊
    have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hb0 : (0 : ℝ) < b := by linarith
    have hbase : 1 ≤ (2 : ℝ) + p := by linarith
    have hbase0 : 0 < (2 : ℝ) + p := by linarith
    have hj : (j : ℝ) ≤ levelCoefficient K * Real.log p :=
      Nat.floor_le (mul_nonneg (levelCoefficient_pos hK).le (Real.log_nonneg (by linarith)))
    have hfloor := Nat.floor_le (pow_nonneg hbase0.le C)
    have hd' : (d : ℝ) ≤ (b : ℝ) ^ j * (2 + p) ^ C := by
      have hcast : (d : ℝ) ≤ (b : ℝ) ^ j * (⌊(2 + p) ^ C⌋₊ : ℝ) := by
        exact_mod_cast hd
      exact hcast.trans (mul_le_mul_of_nonneg_left hfloor (pow_nonneg hb0.le _))
    have hone : 1 ≤ (b : ℝ) ^ j * (2 + p) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb') (one_le_pow₀ hbase)
    have hlog := Real.log_le_log (by positivity : 0 < (d : ℝ) + 1)
      (show (d : ℝ) + 1 ≤ 2 * ((b : ℝ) ^ j * (2 + p) ^ C) by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    have hjlog : (j : ℝ) * Real.log b ≤
        (levelCoefficient K * Real.log b) * Real.log (2 + p) := by
      calc
        (j : ℝ) * Real.log b ≤ (levelCoefficient K * Real.log p) * Real.log b :=
          mul_le_mul_of_nonneg_right hj (Real.log_nonneg hb')
        _ = (levelCoefficient K * Real.log b) * Real.log p := by ring
        _ ≤ (levelCoefficient K * Real.log b) * Real.log (2 + p) :=
          mul_le_mul_of_nonneg_left
            (Real.log_le_log (by linarith : 0 < p) (by linarith))
            (mul_nonneg (levelCoefficient_pos hK).le (Real.log_nonneg hb'))
    have htwo : Real.log 2 ≤ Real.log (2 + p) :=
      Real.log_le_log (by norm_num) (by linarith)
    unfold amplificationSourceRankLogConstant
    nlinarith
  have eventually_quarter_resource_paid {β A D : ℝ}
      (hβ : (1 / 4 : ℝ) < β) (hA : 0 < A) (hD : 0 ≤ D) :
      ∀ᶠ p : ℝ in atTop, D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) ≤ A * p ^ β := by
    rcases eq_or_lt_of_le hD with hD | hD
    · have hD0 : D = 0 := hD.symm
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
      rw [hD0, zero_mul, zero_mul]
      exact mul_nonneg hA.le (Real.rpow_nonneg hp β)
    · exact eventually_rpow_log_le hβ hA hD
  have source_scaled_exponential_room {U N L C factor : ℝ}
      (hU : 0 < U) (hN : 1 < N) (hfactor : 0 < factor)
      (hlogU : Real.log U ≤ L) (hroom : L + C ≤ Real.log (Real.log N))
      (hreserve : Real.log factor ≤ C) :
      factor * U ≤ Real.log N ∧ Real.exp (factor * U) ≤ N := by
    have hlogN : 0 < Real.log N := Real.log_pos hN
    have hbound : factor * U ≤ Real.log N := by
      apply (Real.log_le_log_iff (mul_pos hfactor hU) hlogN).mp
      rw [Real.log_mul hfactor.ne' hU.ne']
      linarith
    exact ⟨hbound, (Real.exp_le_exp.mpr hbound).trans_eq (Real.exp_log (by linarith))⟩
  have source_half_log_room {U N L C : ℝ}
      (hU : 0 < U) (hN : 1 < N) (hlogU : Real.log U ≤ L)
      (hroom : L + C ≤ Real.log (Real.log N)) (hreserve : Real.log 2 ≤ C) :
      2 * U ≤ Real.log N ∧ Real.exp U ≤ N ∧ Real.log N / 2 ≤ Real.log N - U := by
    obtain ⟨hbound, _hexp⟩ := source_scaled_exponential_room hU hN (by norm_num : (0 : ℝ) < 2)
      hlogU hroom hreserve
    refine ⟨hbound, ?_, by linarith⟩
    exact (Real.exp_le_exp.mpr (show U ≤ Real.log N by linarith)).trans_eq
      (Real.exp_log (by linarith))
  have eventually_source_exponential_room {β A D : ℝ}
      (hβ : (1 / 4 : ℝ) < β) (hA : 0 < A) (hD : 0 ≤ D) :
      ∀ᶠ p : ℝ in atTop, ∀ U N C : ℝ,
        0 < U → 1 < N → Real.log 2 ≤ C →
        Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) →
        A * p ^ β + C ≤ Real.log (Real.log N) →
        2 * U ≤ Real.log N ∧ Real.exp U ≤ N ∧ Real.log N / 2 ≤ Real.log N - U := by
    filter_upwards [eventually_quarter_resource_paid hβ hA hD] with p hpaid
    intro U N C hU hN hreserve hlogU hinvariant
    exact source_half_log_room hU hN (hlogU.trans hpaid) hinvariant hreserve
  intro b C E H κ hb hC hE hH hκ hκ1 hκH t β
  have hEr : (2:ℝ) ≤ E := by exact_mod_cast hE
  let B := amplificationSourceRankLogConstant b C E
  let D := amplificationSourceLogCoefficient C 2
  have hB : 0 < B := amplificationSourceRankLogConstant_pos hb (by linarith)
  have hD : 0 < D := amplificationSourceLogCoefficient_pos _ (by decide)
  have slow := eventually_low_density_at_selected_level hκ hκ1.le hH.le hEr
  have paid := eventually_source_exponential_room (potentialExponent_bounds hEr).1
    (by norm_num : (0:ℝ)<1) hD.le
  obtain ⟨L,hL⟩ := eventually_atTop.mp (slow.and paid)
  refine ⟨B,D,max 2 L,hB,hD,le_max_left _ _,?_⟩
  intro p hp j
  have hp2 := (le_max_left 2 L).trans hp.le
  obtain ⟨hl,hr⟩ := hL p ((le_max_right 2 L).trans hp.le)
  let x := amplificationResource p C E
  let G := amplificationGain κ H
  obtain ⟨hU,_,hUpos,hlog⟩ := amplificationSource_final_cost_spec (D:=C) (K:=E) (E:=2) hp2 hC hE (by decide)
  refine ⟨x,G,rfl,rfl,fun _=>⟨rfl,rfl⟩,fun i => ⟨amplificationResource_parameter_le hp2 hC (by omega) i,
    amplificationGain_low_density_parameters hκ hκ1 hH hκH i⟩,hl.2,?_,?_,hU,hlog,?_⟩
  · change (κ*H)^(2^j) ≤ amplificationGain κ H j
    rw [amplificationGain_closed hκ.ne']
    exact le_mul_of_one_le_left (by positivity) ((one_le_inv₀ hκ).mpr hκ1.le)
  · intro d hd
    exact log_linear_amplification_rank_le hb (by linarith) hp2 hd
  · intro N hN hroom
    exact (hr _ N (log 2) hUpos (by exact_mod_cast hN) le_rfl hlog
      (by simpa only [one_mul,potentialExponent,gainExponent,levelCoefficient,β,t] using hroom)).2.1

private theorem amplify (seed : H1) (lift : H2) :
  ∀ k : ℕ, 4 ≤ k → 
  let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
    ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
      (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
      (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
        (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
      LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
        φ (fun i => (z i : ℝ) - aeval
          (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
  ∃ A K B D T : ℝ, 1 < A ∧ 2 ≤ K ∧ 0 < B ∧ 0 < D ∧
  ∀ (N : ℕ) (S : Finset ℕ), 
  let α := (S.card : ℝ) / N
  let p := max 2 (log (2*N/(S.card : ℝ)))
  let t := 1/(4*log K)
  let β := 1-t*log 2/2
  1 < N → S.Nonempty → S ⊆ Finset.Icc 1 N →
  (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S) → T < p →
  p^β + log 2 ≤ log (log N) → ∃ (d M a q : ℕ) (U : ℝ) (g : ℕ → ℝ), patch d U g ∧ 0 < q ∧
    (∀ i < M, a+q*i < N) ∧ 1 ≤ U ∧ log N-U ≤ log M ∧
    log (d+1 : ℝ) ≤ B*log (2+p) ∧ log U ≤ D*p^(1/4 : ℝ)*log (2+p) ∧
    exp (-U) ≤ 𝔼 i : Fin M, ((if a+q*i.val+1 ∈ S then 1 else 0) -
      A^(2^⌊t*log p⌋₊)/2*α) * g i.val := by
  intro k hk patch
  obtain ⟨H,C,hH,hC,hs⟩ := seed k hk
  obtain ⟨κ,E,hκ,hκ1,hκH,hE,step⟩ := lift k hk H hH
  have hA : 1 < κ*H := by
    have h := mul_lt_mul_of_pos_right hκ1 (mul_pos hκ (by linarith : 0 < H))
    nlinarith
  obtain ⟨B,D,T,hB,hD,hT,budget⟩ := selected_schedule (k-1) C E H κ (by omega) hC hE hH hκ hκ1 hκH
  refine ⟨κ*H,E,B,D,T,hA,by exact_mod_cast hE,hB,hD,?_⟩
  intro N S α p t β hN hsne hsub hfree hlarge hinv
  have hp : 2 < p := hT.trans_lt hlarge
  let j := ⌊t*log p⌋₊
  obtain ⟨x,G,hx0,hG0,hrec,hparams,hlow,hgain,hrank,hU,hlog,hsize⟩ := budget p hlarge
  let rule := fun (x a b : ℝ) (D : ℕ) (pr : ℕ → Prop) =>
    ∀ (N : ℕ) (f : ℕ → ℝ), pr N → exp x ≤ N →
    (∀ i < N, f i ∈ Icc 0 1) →
    (¬ ∃ u v : ℕ, 0 < v ∧ ∀ j < k, u+j*v < N ∧ f (u+j*v) ≠ 0) →
    a ≤ 𝔼 i : Fin N, f i.val → ∃ (d M u v : ℕ) (g : ℕ → ℝ),
      patch d (x-d) g ∧ d ≤ D ∧ 0 < v ∧ (∀ i < M, u+v*i < N) ∧
      exp (-x)*N ≤ M ∧ exp (-x) ≤ 𝔼 i : Fin M, (f (u+v*i.val)-b)*g i.val
  let R := fun i : ℕ => (k-1)^i * ⌊(2+p)^C⌋₊
  have hall : ∀ i : ℕ, ∀ a : ℝ, exp (-p) ≤ a → (G i)^2*a ≤ 1 →
      rule (x i) a (G i*a) (R i) Nat.Prime := by
    intro i
    induction i with
    | zero =>
      intro a ha _
      simpa only [R,pow_zero,one_mul,hx0,hG0] using hs p hp.le a ha
    | succ i ih =>
      intro a ha hl
      obtain ⟨hpx,hGi,hκGi⟩ := hparams i
      have hapos := (exp_pos (-p)).le.trans ha
      have ham : a ≤ G i*a := by nlinarith [mul_nonneg (sub_nonneg.mpr hGi.le) hapos]
      have h1 : (G i)^2 * (G i*a) ≤ 1 := by
        have ht := mul_le_mul_of_nonneg_right hκGi (mul_nonneg (pow_nonneg (by linarith : 0 ≤ G i) 3) hapos)
        rw [(hrec i).2] at hl
        nlinarith
      have h0 := (mul_le_mul_of_nonneg_left ham (sq_nonneg (G i))).trans h1
      have hsecond := ih (G i*a) (ha.trans ham) h1
      have heq : G i*(G i*a) = (G i)^2*a := by ring
      rw [heq] at hsecond
      have hout := step (x i) a (G i) (R i) (hp.le.trans hpx)
        ((exp_le_exp.mpr (neg_le_neg hpx)).trans ha) hGi h0 (ih a ha h0) hsecond
      have hr : R (i+1) = (k-1)*R i := by dsimp [R]; rw [pow_succ]; ring
      simpa only [(hrec i).1,(hrec i).2,hr] using hout
  have hid : exp (-p) = α/2 := by
    have hmax : 2 < max 2 (log (2*N/(S.card:ℝ))) := hp
    rw [lt_max_iff] at hmax
    have hreal : 2 < log (2*N/(S.card:ℝ)) := hmax.resolve_left (lt_irrefl _)
    change exp (-max 2 (log (2*N/(S.card:ℝ)))) = ((S.card:ℝ)/N)/2
    rw [max_eq_right hreal.le, Real.exp_neg, Real.exp_log (by positivity : 0 < 2*(N:ℝ)/(S.card:ℝ))]
    field_simp
  let f := fun i : ℕ => if i+1 ∈ S then (1:ℝ) else 0
  have hfull := extend_to_intervals k hk (x j) (exp (-p)) (G j*exp (-p)) (R j)
    (hp.le.trans (hparams j).1) (exp_le_exp.mpr (neg_le_neg (hparams j).1)) (hall j _ le_rfl hlow)
  let U := (2+x j)^2
  have hmean : (𝔼 i : Fin N, f i.val) = α := by
    rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
    change (∑ i : Fin N, f i.val) / N = (S.card:ℝ)/N
    congr 1
    rw [Fin.sum_univ_eq_sum_range]
    dsimp [f]
    rw [Finset.sum_boole]
    congr 1
    apply Finset.card_bij (fun i _ => i+1)
    · intro i hi; exact (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; omega
    · intro y hy
      have hh := Finset.mem_Icc.mp (hsub hy)
      exact ⟨y-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [Nat.sub_add_cancel hh.1] using hy⟩,by omega⟩
  obtain ⟨d,M,u,v,g,hpatch,hd,hv,hinside,hlength,hscore⟩ := hfull N f trivial
    (hsize N hN hinv) (fun i _ => by dsimp [f]; split <;> constructor <;> norm_num)
    (by rintro ⟨a,v,hv,ha⟩
        refine hfree ⟨a+1,v,hv,fun i hi => ?_⟩
        have hc := (ha i hi).2
        by_contra hn
        apply hc
        dsimp [f]
        rw [if_neg (by simpa only [Nat.add_right_comm] using hn)])
    (by rw [hmean,hid]; linarith)
  obtain ⟨w,P,φ,L,hw,hwi,hP,hφ,hsup,hLip,hL,hg⟩ := hpatch
  have hN' : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlen' : log (N:ℝ)-U ≤ log M := by
    have h := log_le_log (mul_pos (exp_pos _) hN') hlength
    rw [log_mul (exp_pos _).ne' hN'.ne', log_exp] at h
    linarith only [h]
  refine ⟨d,M,u,v,U,g,⟨w,P,φ,L,hw,hwi,hP,hφ,hsup,hLip,?_,hg⟩,hv,hinside,hU,hlen',hrank d hd,hlog,?_⟩
  · exact hL.trans (exp_le_exp.mpr (sub_le_self _ (Nat.cast_nonneg _)))
  · apply hscore.trans
    apply Finset.expect_le_expect
    intro i _
    have hgg : 0 ≤ g i.val := by rw [hg]; exact tsum_nonneg (fun _ => (hφ _).1)
    apply mul_le_mul_of_nonneg_right _ hgg
    apply sub_le_sub_left
    rw [hid]
    calc (κ*H)^(2^j)/2*α = (κ*H)^(2^j)*(α/2) := by ring
         _ ≤ G j*(α/2) := mul_le_mul_of_nonneg_right hgain (by dsimp [α]; positivity)

private theorem floor_gain {A t : ℝ} (hA : 1 < A) (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℝ in atTop,
      c * p ^ (t * log 2) ≤ log (A ^ (2 ^ ⌊t * log p⌋₊ : ℕ) / 2) := by
  let c := log A / 4
  have hc : 0 < c := div_pos (log_pos hA) (by norm_num)
  have hν := mul_pos ht (log_pos (by norm_num : (1:ℝ)<2))
  refine ⟨c, hc, ?_⟩
  filter_upwards [(tendsto_rpow_atTop hν).eventually_ge_atTop (log 2 / c),
    eventually_gt_atTop (0:ℝ)] with p hlarge hp
  have hex : p ^ (t * log 2) = (2:ℝ) ^ (t * log p) := by
    rw [rpow_def_of_pos hp, rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  have hh : p ^ (t * log 2) ≤ (2:ℝ) ^ ⌊t * log p⌋₊ * 2 := by
    rw [hex]
    calc
      _ ≤ (2:ℝ) ^ ((⌊t * log p⌋₊ : ℝ) + 1) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (Nat.lt_floor_add_one _).le
      _ = _ := by rw [rpow_add (by norm_num : (0:ℝ)<2), rpow_one, rpow_natCast]
  have h₂ := (div_le_iff₀ hc).mp hlarge
  have hprod := mul_le_mul_of_nonneg_right hh (log_pos hA).le
  rw [log_div (pow_ne_zero _ (by linarith) ) (by norm_num), log_pow]
  push_cast
  dsimp [c] at *
  linarith only [h₂,hprod]

private theorem convert_source
    (source : (
    ∀ k : ℕ, 4 ≤ k → 
      let patch := (fun (d : ℕ) (U : ℝ) (g : ℕ → ℝ) =>
        ∃ (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
          (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0), Monotone w ∧ (∀ i, 1 ≤ w i ∧ w i ≤ k-2) ∧
          (∀ i, P i ∈ restrictSupport ℝ {m | Finsupp.weight
            (Sum.elim (fun _ => 1) (fun j : Fin i.val => w (j.castLE i.isLt.le))) m ≤ w i}) ∧
          (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1/4) ∧
          LipschitzWith L φ ∧ (L : ℝ)+1 ≤ exp U ∧ ∀ t, g t = ∑' z : Fin d → ℤ,
            φ (fun i => (z i : ℝ) - aeval
              (Sum.elim (fun _ => (t : ℝ)) (fun j : Fin i.val => (z (j.castLE i.isLt.le) : ℝ))) (P i)))
      ∃ A K B D T : ℝ, 1 < A ∧ 2 ≤ K ∧ 0 < B ∧ 0 < D ∧
      ∀ (N : ℕ) (S : Finset ℕ), 
      let α := (S.card : ℝ) / N
      let p := max 2 (log (2*N/(S.card : ℝ)))
      let t := 1/(4*log K)
      let β := 1-t*log 2/2
      1 < N → S.Nonempty → S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a+i*d ∈ S) → T < p →
      p^β + log 2 ≤ log (log N) → ∃ (d M a q : ℕ) (U : ℝ) (g : ℕ → ℝ), patch d U g ∧ 0 < q ∧
        (∀ i < M, a+q*i < N) ∧ 1 ≤ U ∧ log N-U ≤ log M ∧
        log (d+1 : ℝ) ≤ B*log (2+p) ∧ log U ≤ D*p^(1/4 : ℝ)*log (2+p) ∧
        exp (-U) ≤ 𝔼 i : Fin M, ((if a+q*i.val+1 ∈ S then 1 else 0) -
          A^(2^⌊t*log p⌋₊)/2*α) * g i.val)) :
    OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R1_H1_R2.H1 := by
  classical
  intro k hk
  obtain ⟨A,K,B,D,T,hA,hK,hB,hD,src⟩ := source k hk
  let t := 1/(4 * log K)
  have hlog : 0 < log K := log_pos (by linarith)
  have ht : 0 < t := one_div_pos.mpr (by positivity)
  have hν : 0 < t * log 2 := mul_pos ht (log_pos (by norm_num))
  have hν₁ : t * log 2 < 1 := by
    have hbound := mul_le_mul_of_nonneg_left (log_le_log (by norm_num : (0:ℝ)<2) hK) ht.le
    have he : t * log K = 1/4 := by dsimp [t]; field_simp
    linarith
  obtain ⟨c,hc,hgain⟩ := floor_gain hA ht
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.mp hgain
  refine ⟨k-2,t*log 2,c,B,D,max (T+1) T₁,log 2,hν,hν₁,hc,hB.le,hD.le,?_⟩
  intro N S p hN hS hcard hfree hp hm hbudget
  have hT : T < p := lt_of_lt_of_le (by linarith : T < T+1) ((le_max_left _ _).trans hm)
  obtain ⟨d,M,a,q,U,g,patch,hq,hin,hU,hlen,hd,hcost,hscore⟩ :=
    src N S hN (Finset.card_pos.mp hcard) hS hfree (hp ▸ hT) (hp ▸ hbudget)
  obtain ⟨w,P,Φ,L,hmono,hw,hdeg,hΦ,hsupp,hlip,hL,hval⟩ := patch
  let G := A ^ (2 ^ ⌊t * log p⌋₊ : ℕ) / 2
  have hApos : 0 < A := by linarith
  have hG : 0 < G := div_pos (pow_pos hApos _) (by norm_num)
  refine ⟨d,M,a+1,q,U,G,w,P,Φ,L,hw,hmono,hdeg,hΦ,hsupp,hlip,hq,?_,hU,hlen,hL,
    hp ▸ hd,hp ▸ hcost,hG,hT₁ p ((le_max_right _ _).trans hm),?_⟩
  · intro n hn
    have hh := hin n hn
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · rw [←hp] at hscore
    change exp (-U) ≤ 𝔼 i : Fin M,
      ((if a+q*i.val+1 ∈ S then (1:ℝ) else 0) - G*((S.card : ℝ)/N))*g i.val at hscore
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((if a+q*i+1 ∈ S then (1:ℝ) else 0) - G*((S.card : ℝ)/N))*g i) M] at hscore
    apply hscore.trans_eq
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hval, show a+q*i+1 = a+1+q*i by omega]
    by_cases hx : a+1+q*i ∈ S <;> simp only [hx,if_true,if_false] <;> rfl


theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R1_H1_R2.H1 := by
  intro seed lift
  exact convert_source (amplify seed lift)

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R1_H1_R2_H1_R1

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      'License' shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      'Licensor' shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      'Legal Entity' shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      'control' means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      'You' (or 'Your') shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      'Source' form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      'Object' form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      'Work' shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      'Derivative Works' shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      'Contribution' shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, 'submitted'
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as 'Not a Contribution.'

      'Contributor' shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a 'NOTICE' text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an 'AS IS' BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets '[]'
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same 'printed page' as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the 'License');
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an 'AS IS' BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
