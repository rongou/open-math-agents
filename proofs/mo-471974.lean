import OMAStatements.S_mo_471974
/- References:
Daniele Tampieri, MathOverflow answer on the generating-function identity, 2024, https://mathoverflow.net/questions/471974
-/
open Finset
open OMA.S_mo_471974

namespace OMA.S_mo_471974.Proof

noncomputable def shift (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => f k

lemma binom_nonneg {m j : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    0 ≤ binomPMF m q j := by
  unfold binomPMF
  have : 0 ≤ 1 - q := sub_nonneg.mpr hq'
  split <;> positivity

lemma binom_zero (q : ℝ) (j : ℕ) :
    binomPMF 0 q j = if j = 0 then 1 else 0 := by
  cases j <;> simp [binomPMF]

lemma binom_succ_zero (m : ℕ) (q : ℝ) :
    binomPMF (m + 1) q 0 = (1 - q) * binomPMF m q 0 := by
  simp [binomPMF, pow_succ, mul_comm]

lemma binom_succ_succ (m j : ℕ) (q : ℝ) :
    binomPMF (m + 1) q (j + 1) =
      (1 - q) * binomPMF m q (j + 1) + q * binomPMF m q j := by
  by_cases h : j < m
  · have h₁ : j + 1 ≤ m := h
    have h₂ : j ≤ m := by omega
    have h₃ : m + 1 - (j + 1) = m - j := by omega
    have h₄ : m - j = (m - (j + 1)) + 1 := by omega
    simp only [binomPMF, Nat.succ_le_succ_iff, h₁, h₂, if_true, h₃, Nat.choose_succ_succ,
      Nat.cast_add]
    rw [show (1 - q) ^ (m - j) = (1 - q) ^ (m - (j + 1)) * (1 - q) by rw [← pow_succ, ← h₄]]
    rw [pow_succ q j]
    ring
  · by_cases he : j = m
    · subst j
      simp [binomPMF, pow_succ, mul_comm]
    · have hmj : ¬j ≤ m := by omega
      have hmj' : ¬j + 1 ≤ m := by omega
      simp [binomPMF, hmj, hmj']

lemma row_zero (δ lam : ℝ) (k : ℕ) : kernel δ lam 0 k = poissonPMF lam k := by
  unfold kernel
  simp [binom_zero]

lemma row_one (δ lam : ℝ) : kernel δ lam 1 = kernel δ lam 0 := by
  ext k
  rfl

-- Increasing a positive starting count by one adds a single Bernoulli survivor.
lemma row_succ (δ lam : ℝ) (m k : ℕ) :
    kernel δ lam (m + 2) k =
      δ * kernel δ lam (m + 1) k + (1 - δ) * shift (kernel δ lam (m + 1)) k := by
  cases k with
  | zero =>
    simp [kernel, shift, binom_succ_zero, mul_assoc]
  | succ k =>
    change (∑ j ∈ range (k + 1 + 1), binomPMF (m + 1) (1 - δ) j *
        poissonPMF lam (k + 1 - j)) =
      δ * (∑ j ∈ range (k + 1 + 1), binomPMF m (1 - δ) j *
        poissonPMF lam (k + 1 - j)) +
      (1 - δ) * (∑ j ∈ range (k + 1), binomPMF m (1 - δ) j * poissonPMF lam (k - j))
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs =>
      lhs
      rhs
      rw [Finset.sum_range_succ']
    simp only [binom_succ_zero, binom_succ_succ, sub_sub_cancel, Nat.succ_sub_succ_eq_sub]
    simp_rw [mul_add, Finset.mul_sum, add_mul, ← mul_assoc, Finset.sum_add_distrib]
    ring

end OMA.S_mo_471974.Proof
namespace OMA.S_mo_471974.Proof

lemma hasSum_succ {f : ℕ → ℝ} {a : ℝ} (h : HasSum (fun n => f (n + 1)) a) :
    HasSum f (f 0 + a) := by
  have hf := (summable_nat_add_iff 1).1 h.summable
  rw [show f 0 + a = ∑' n, f n by simpa [h.tsum_eq] using hf.sum_add_tsum_nat_add 1]
  exact hf.hasSum

lemma split_zero {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) :
    HasSum (fun n => f (n + 1)) (a - f 0) := by
  have hs := (summable_nat_add_iff 1).2 h.summable
  have he := (hasSum_succ hs.hasSum).unique h
  rw [show a - f 0 = ∑' n, f (n + 1) by linarith]
  exact hs.hasSum

lemma mix_sum {f : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {b : ℝ}
    (hf : ∀ i j, 0 ≤ f i j) (ha : ∀ i, HasSum (f i) (a i)) (hb : HasSum a b) :
    (∀ j, Summable fun i => f i j) ∧ HasSum (fun j => ∑' i, f i j) b := by
  have h : Summable (Function.uncurry f) :=
    (summable_prod_of_nonneg (fun ij => hf ij.1 ij.2)).2
      ⟨fun i => (ha i).summable, by simpa only [fun i => (ha i).tsum_eq] using hb.summable⟩
  obtain ⟨hc, hs⟩ := (summable_prod_of_nonneg
    (f := fun ji : ℕ × ℕ => f ji.2 ji.1) (fun ji => hf ji.2 ji.1)).1 h.prod_symm
  refine ⟨hc, ?_⟩
  convert hs.hasSum using 1
  rw [h.tsum_comm]
  simpa only [fun i => (ha i).tsum_eq] using hb.tsum_eq.symm

lemma tail_shift {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) :
    HasSum (shift f) a := by
  simpa [shift] using (hasSum_succ (f := shift f) (show HasSum (fun n => shift f (n + 1)) a from h))

lemma poisson_pgf (lam s : ℝ) :
    HasSum (fun k : ℕ => poissonPMF lam k * s ^ k) (Real.exp (-lam * (1 - s))) := by
  have h : HasSum (fun k : ℕ => (lam * s) ^ k / (k.factorial : ℝ)) (Real.exp (lam * s)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).hasSum
  rw [show -lam * (1 - s) = -lam + lam * s by ring, Real.exp_add]
  apply (h.mul_left (Real.exp (-lam))).congr_fun
  intro k
  simp only [poissonPMF, mul_pow, div_eq_mul_inv]
  ring

lemma poisson_mean (lam : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) * poissonPMF lam k) lam := by
  have hp : HasSum (poissonPMF lam) 1 := by simpa using poisson_pgf lam 1
  have h : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * poissonPMF lam (k + 1)) lam := by
    rw [← mul_one lam]
    apply (hp.mul_left lam).congr_fun
    intro k
    simp only [poissonPMF, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  simpa only [Nat.cast_zero, zero_mul, zero_add] using
    (hasSum_succ (f := fun k : ℕ => (k : ℝ) * poissonPMF lam k) h)

lemma row_nonneg {δ lam : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam) (n k : ℕ) :
    0 ≤ kernel δ lam n k := by
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (binom_nonneg (by linarith) (by linarith)) (by unfold poissonPMF; positivity)

lemma shift_pgf (f : ℕ → ℝ) (s a : ℝ) (h : HasSum (fun k => f k * s ^ k) a) :
    HasSum (fun k => shift f k * s ^ k) (s * a) := by
  have hs : HasSum (fun k => shift f (k + 1) * s ^ (k + 1)) (s * a) := by
    apply (h.mul_left s).congr_fun
    intro k
    simp only [shift, pow_succ]
    ring
  simpa only [shift, zero_mul, zero_add] using
    (hasSum_succ (f := fun k => shift f k * s ^ k) hs)

lemma row_pgf (δ lam s : ℝ) (n : ℕ) :
    HasSum (fun k => kernel δ lam n k * s ^ k)
      (Real.exp (-lam * (1 - s)) * (δ + (1 - δ) * s) ^ (n - 1)) := by
  cases n with
  | zero => simpa [row_zero] using poisson_pgf lam s
  | succ n =>
    induction n with
    | zero => simpa [row_one, row_zero] using poisson_pgf lam s
    | succ m hm =>
      simp only [Nat.succ_sub_one] at hm ⊢
      let a := Real.exp (-lam * (1 - s)) * (δ + (1 - δ) * s) ^ m
      rw [show Real.exp (-lam * (1 - s)) * (δ + (1 - δ) * s) ^ (m + 1) =
          δ * a + (1 - δ) * (s * a) by dsimp [a]; rw [pow_succ]; ring]
      apply ((hm.mul_left δ).add ((shift_pgf _ _ _ hm).mul_left (1 - δ))).congr_fun
      intro k
      rw [row_succ]
      ring

lemma row_mass (δ lam : ℝ) (n : ℕ) : HasSum (kernel δ lam n) 1 := by
  simpa using row_pgf δ lam 1 n

lemma shift_mean {f : ℕ → ℝ} {a b : ℝ} (hm : HasSum (fun k : ℕ => (k : ℝ) * f k) a)
    (hf : HasSum f b) : HasSum (fun k : ℕ => (k : ℝ) * shift f k) (a + b) := by
  have h : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * shift f (k + 1)) (a + b) := by
    apply (hm.add hf).congr_fun
    intro k
    simp [shift, Nat.cast_add, add_mul]
  simpa only [Nat.cast_zero, zero_mul, zero_add] using
    (hasSum_succ (f := fun k : ℕ => (k : ℝ) * shift f k) h)

lemma row_mean (δ lam : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => (k : ℝ) * kernel δ lam n k) ((1 - δ) * ((n - 1 : ℕ) : ℝ) + lam) := by
  cases n with
  | zero => simpa [row_zero] using poisson_mean lam
  | succ n =>
    induction n with
    | zero => simpa [row_one, row_zero] using poisson_mean lam
    | succ m hm =>
      simp only [Nat.succ_sub_one] at hm ⊢
      let a := (1 - δ) * (m : ℝ) + lam
      rw [show (1 - δ) * ((m + 1 : ℕ) : ℝ) + lam =
          δ * a + (1 - δ) * (a + 1) by dsimp [a]; push_cast; ring]
      apply ((hm.mul_left δ).add ((shift_mean hm (row_mass δ lam (m + 1))).mul_left (1 - δ))).congr_fun
      intro k
      rw [row_succ]
      ring

end OMA.S_mo_471974.Proof
namespace OMA.S_mo_471974.Proof

variable {δ lam : ℝ}

lemma row_le_one (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam) (n k : ℕ) : kernel δ lam n k ≤ 1 := by
  rw [← (row_mass δ lam n).tsum_eq]
  exact (row_mass δ lam n).summable.le_tsum k fun j _ => row_nonneg hδ hδ' hlam n j

lemma mix_weight (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam) {p w a : ℕ → ℝ} {b : ℝ}
    (hp : ∀ n, 0 ≤ p n) (hw : ∀ n, 0 ≤ w n)
    (ha : ∀ n, HasSum (fun k => kernel δ lam n k * w k) (a n))
    (hb : HasSum (fun n => p n * a n) b) :
    HasSum (fun k => step δ lam p k * w k) b := by
  have h := mix_sum (f := fun n k => (p n * kernel δ lam n k) * w k)
    (fun n k => mul_nonneg (mul_nonneg (hp n) (row_nonneg hδ hδ' hlam n k)) (hw k))
    (fun n => by simpa only [mul_assoc] using (ha n).mul_left (p n)) hb
  refine h.2.congr_fun ?_
  intro k
  simp [step, tsum_mul_right]

lemma step_prob (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam) {p : ℕ → ℝ} (hp : IsProbDist p) : IsProbDist (step δ lam p) := by
  refine ⟨fun k => tsum_nonneg fun n => mul_nonneg (hp.1 n) (row_nonneg hδ hδ' hlam n k), ?_⟩
  simpa only [mul_one] using
    mix_weight hδ hδ' hlam hp.1 (fun _ => zero_le_one)
      (fun n => by simpa only [mul_one] using row_mass δ lam n) (by simpa only [mul_one] using hp.2)

lemma remove_pgf {p : ℕ → ℝ} (hp : IsProbDist p) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    HasSum (fun n => p n * y ^ (n - 1)) (p 0 + (pgf p y - p 0) / y) := by
  have hs : Summable (fun n : ℕ => p n * y ^ n) :=
    hp.2.summable.of_nonneg_of_le (fun n => mul_nonneg (hp.1 n) (pow_nonneg hy.le n))
      (fun n => mul_le_of_le_one_right (hp.1 n) (pow_le_one₀ hy.le hy'))
  have h := (split_zero hs.hasSum).mul_right y⁻¹
  have h' : HasSum (fun n : ℕ => p (n + 1) * y ^ n) ((pgf p y - p 0) / y) := by
    simp only [pgf, div_eq_mul_inv]
    simp only [pow_zero, mul_one] at h
    apply h.congr_fun
    intro n
    simp only [pow_succ, mul_assoc, mul_inv_cancel₀ hy.ne', mul_one]
  simpa using hasSum_succ (f := fun n => p n * y ^ (n - 1)) h'

lemma step_pgf (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam) (hpos : 0 < δ) {p : ℕ → ℝ} (hp : IsProbDist p)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    pgf (step δ lam p) s = Real.exp (-lam * (1 - s)) *
      (p 0 + (pgf p (δ + (1 - δ) * s) - p 0) / (δ + (1 - δ) * s)) := by
  have hr : 0 ≤ 1 - δ := sub_nonneg.mpr hδ'
  have hy : 0 < δ + (1 - δ) * s := by positivity
  have hy' : δ + (1 - δ) * s ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hs')]
  have h := (remove_pgf hp hy hy').mul_left (Real.exp (-lam * (1 - s)))
  exact (mix_weight hδ hδ' hlam hp.1 (fun k => pow_nonneg hs k) (row_pgf δ lam s)
    (by simpa only [mul_left_comm] using h)).tsum_eq

lemma remove_mean {p : ℕ → ℝ} (hp : IsProbDist p) (hm : HasFiniteMean p) :
    HasSum (fun n => ((n - 1 : ℕ) : ℝ) * p n) (expectation p - (1 - p 0)) := by
  have hs := (split_zero hm.hasSum).sub (split_zero hp.2)
  have h : HasSum (fun n : ℕ => (n : ℝ) * p (n + 1)) (expectation p - (1 - p 0)) := by
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hs
    apply hs.congr_fun
    intro n
    push_cast
    ring
  simpa using hasSum_succ (f := fun n => ((n - 1 : ℕ) : ℝ) * p n) h

lemma step_mean (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam) {p : ℕ → ℝ} (hp : IsProbDist p) (hm : HasFiniteMean p) :
    HasFiniteMean (step δ lam p) ∧
      expectation (step δ lam p) = (1 - δ) * (expectation p - (1 - p 0)) + lam := by
  have h : HasSum (fun n => p n * ((1 - δ) * ((n - 1 : ℕ) : ℝ) + lam))
      ((1 - δ) * (expectation p - (1 - p 0)) + lam) := by
    have hh := ((remove_mean hp hm).mul_left (1 - δ)).add (hp.2.mul_right lam)
    simp only [one_mul] at hh
    apply hh.congr_fun
    intro n
    ring
  have hv := mix_weight hδ hδ' hlam hp.1 (fun k => Nat.cast_nonneg k) (fun n => (row_mean δ lam n).congr_fun fun k => mul_comm _ _) h
  have hv' : HasSum (fun k : ℕ => (k : ℝ) * step δ lam p k) _ :=
    hv.congr_fun fun k => mul_comm _ _
  exact ⟨hv'.summable, hv'.tsum_eq⟩

end OMA.S_mo_471974.Proof
namespace OMA.S_mo_471974.Proof

lemma tail_split {p : ℕ → ℝ} (h : Summable p) (m : ℕ) :
    tailProb p m = p (m + 1) + tailProb p (m + 1) := by
  have hs := (summable_nat_add_iff (m + 1)).2 h
  have he := (hs.sum_add_tsum_nat_add 1).symm
  simpa only [Finset.sum_range_one, Nat.zero_add, tailProb, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm] using he

lemma tail_first {p : ℕ → ℝ} (hp : IsProbDist p) : p 0 = 1 - tailProb p 0 := by
  have h := (split_zero hp.2).tsum_eq
  change tailProb p 0 = 1 - p 0 at h
  linarith

lemma tail_nonneg {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (m : ℕ) : 0 ≤ tailProb p m :=
  tsum_nonneg fun _ => hp _

lemma tail_le_one {p : ℕ → ℝ} (hp : IsProbDist p) (m : ℕ) : tailProb p m ≤ 1 := by
  induction m with
  | zero => linarith [tail_first hp, hp.1 0]
  | succ m ih => linarith [tail_split hp.2.summable m, hp.1 (m + 1)]

lemma cut_sum {f : ℕ → ℝ} (hf : Summable f) (m : ℕ) :
    HasSum (fun n => if m < n then f n else 0) (tailProb f m) := by
  let g : ℕ → ℝ := fun n => if m < n then f n else 0
  have he (n : ℕ) : g (n + (m + 1)) = f (n + (m + 1)) := by simp [g]; omega
  have hg : Summable g := (summable_nat_add_iff (m + 1)).1
    (((summable_nat_add_iff (m + 1)).2 hf).congr fun n => (he n).symm)
  have hz : (∑ n ∈ range (m + 1), g n) = 0 :=
    Finset.sum_eq_zero fun n hn => if_neg (by simp only [Finset.mem_range] at hn; omega)
  have h := hg.sum_add_tsum_nat_add (m + 1)
  rw [hz, zero_add] at h
  convert hg.hasSum using 1
  simpa [tailProb, Nat.add_assoc, he] using h

lemma finite_cut_sum (f : ℕ → ℝ) (n : ℕ) :
    HasSum (fun j => if j < n then f j else 0) (∑ j ∈ range n, f j) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hs := hasSum_succ (f := fun j => if j < n + 1 then f j else 0)
      (by simpa only [Nat.succ_lt_succ_iff] using ih (fun j => f (j + 1)))
    simpa only [Nat.zero_lt_succ, if_true, add_comm] using hs

lemma tail_mean {p : ℕ → ℝ} (hp : ∀ n, 0 ≤ p n) (hm : HasFiniteMean p) :
    HasSum (tailProb p) (expectation p) := by
  have h := mix_sum (f := fun n m => if m < n then p n else 0)
    (fun n m => by split <;> simp [hp])
    (fun n => by simpa using finite_cut_sum (fun _ => p n) n)
    (show HasSum (fun n : ℕ => (n : ℝ) * p n) (expectation p) from
      (show Summable (fun n : ℕ => (n : ℝ) * p n) from hm).hasSum)
  apply h.2.congr_fun
  intro m
  have hs : Summable p := (summable_nat_add_iff 1).1 <| by
    apply (summable_nat_add_iff 1).2 (show Summable (fun n : ℕ => (n : ℝ) * p n) from hm)
      |>.of_nonneg_of_le (fun n => hp (n + 1))
    intro n
    exact le_mul_of_one_le_left (hp _) (by exact_mod_cast Nat.succ_pos n)
  exact (cut_sum hs m).tsum_eq.symm

lemma tail_shift_eq {f : ℕ → ℝ} (hf : Summable f) (m : ℕ) :
    tailProb (shift f) m = f m + tailProb f m := by
  have hs := (summable_nat_add_iff m).2 hf
  have he := (hs.sum_add_tsum_nat_add 1).symm
  simpa only [Finset.sum_range_one, Nat.zero_add, Nat.add_zero, tailProb, shift, Nat.add_assoc,
    Nat.add_left_comm, Nat.add_comm] using he

lemma row_tail_rec (δ lam : ℝ) (n m : ℕ) :
    tailProb (kernel δ lam (n + 2)) m =
      tailProb (kernel δ lam (n + 1)) m + (1 - δ) * kernel δ lam (n + 1) m := by
  have h := (row_mass δ lam (n + 1)).summable
  have h₁ := (summable_nat_add_iff (m + 1)).2 h
  have h₂ := (summable_nat_add_iff (m + 1)).2 (tail_shift h.hasSum).summable
  change (∑' j, kernel δ lam (n + 2) (j + (m + 1))) = _
  simp_rw [row_succ δ lam n]
  rw [(h₁.mul_left δ).tsum_add (h₂.mul_left (1 - δ)),
    h₁.tsum_mul_left, h₂.tsum_mul_left]
  change δ * tailProb (kernel δ lam (n+1)) m +
    (1 - δ) * tailProb (shift (kernel δ lam (n+1))) m = _
  rw [tail_shift_eq h]
  ring

lemma row_tail_sum (δ lam : ℝ) (n m : ℕ) :
    tailProb (kernel δ lam n) m = tailProb (kernel δ lam 0) m +
      (∑ j ∈ range (n - 1), (1 - δ) * kernel δ lam (j + 1) m) := by
  cases n with
  | zero => simp
  | succ n =>
    induction n with
    | zero => simp [row_one]
    | succ n ih =>
      rw [row_tail_rec δ lam n, ih]
      simp [Finset.sum_range_succ, add_assoc]

variable {δ lam : ℝ}

lemma mix_tail (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam) {p : ℕ → ℝ} (hp : IsProbDist p) (m : ℕ) :
    tailProb (step δ lam p) m = ∑' n, p n * tailProb (kernel δ lam n) m := by
  have hr n : IsProbDist (kernel δ lam n) := ⟨row_nonneg hδ hδ' hlam n, row_mass δ lam n⟩
  have hs : Summable (fun n => p n * tailProb (kernel δ lam n) m) :=
    hp.2.summable.of_nonneg_of_le (fun n => mul_nonneg (hp.1 n) (tail_nonneg (hr n).1 m))
      (fun n => mul_le_of_le_one_right (hp.1 n) (tail_le_one (hr n) m))
  let w : ℕ → ℝ := fun k => if m < k then 1 else 0
  have hw k : 0 ≤ w k := by dsimp [w]; split <;> norm_num
  have ha n : HasSum (fun k => kernel δ lam n k * w k) (tailProb (kernel δ lam n) m) := by
    apply (cut_sum (hr n).2.summable m).congr_fun
    intro k
    by_cases hk : m < k <;> simp [w, hk]
  have h := (mix_weight hδ hδ' hlam hp.1 hw ha hs.hasSum).tsum_eq
  rw [← h]
  apply ((cut_sum (step_prob hδ hδ' hlam hp).2.summable m).congr_fun _).tsum_eq.symm
  intro k
  by_cases hk : m < k <;> simp [w, hk]

-- Sum the adjacent-row tail increments against the incoming distribution.
lemma tail_affine (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam) {p : ℕ → ℝ} (hp : IsProbDist p) (m : ℕ) :
    tailProb (step δ lam p) m = tailProb (kernel δ lam 0) m +
      ∑' j, tailProb p (j + 1) * ((1 - δ) * kernel δ lam (j + 1) m) := by
  let a : ℕ → ℝ := fun j => (1 - δ) * kernel δ lam (j + 1) m
  let c := tailProb (kernel δ lam 0) m
  let g : ℕ → ℝ := fun n => ∑ j ∈ range (n - 1), a j
  have ha j : 0 ≤ a j := mul_nonneg (sub_nonneg.mpr hδ') (row_nonneg hδ hδ' hlam _ _)
  have hg n : 0 ≤ g n := Finset.sum_nonneg fun j _ => ha j
  have hbound n : g n ≤ 1 := by
    have ht := tail_le_one ⟨row_nonneg hδ hδ' hlam n, row_mass δ lam n⟩ m
    rw [row_tail_sum] at ht
    exact le_trans (le_add_of_nonneg_left (tail_nonneg (row_nonneg hδ hδ' hlam 0) m)) ht
  have hs : Summable (fun n => p n * g n) :=
    hp.2.summable.of_nonneg_of_le (fun n => mul_nonneg (hp.1 n) (hg n))
      (fun n => mul_le_of_le_one_right (hp.1 n) (hbound n))
  have houter := mix_sum (f := fun n j => if j < n - 1 then p n * a j else 0)
    (fun n j => by split <;> simp [mul_nonneg (hp.1 n) (ha j)])
    (fun n => by simpa [g, Finset.mul_sum] using finite_cut_sum (fun j => p n * a j) (n-1))
    hs.hasSum
  have he j : (∑' n, if j < n - 1 then p n * a j else 0) = tailProb p (j + 1) * a j := by
    apply ((cut_sum hp.2.summable (j+1)).mul_right (a j) |>.congr_fun ?_).tsum_eq
    intro n
    have hj : j < n - 1 ↔ j + 1 < n := by omega
    by_cases h : j + 1 < n <;> simp [hj, h]
  rw [mix_tail hδ hδ' hlam hp]
  have hcong n : p n * tailProb (kernel δ lam n) m = p n * c + p n * g n := by
    rw [row_tail_sum δ lam n m]
    exact mul_add _ _ _
  simp_rw [hcong]
  rw [(hp.2.summable.mul_right c).tsum_add hs, hp.2.summable.tsum_mul_right, hp.2.tsum_eq, one_mul]
  rw [← houter.2.tsum_eq]
  simp_rw [he]
  rfl

end OMA.S_mo_471974.Proof
namespace OMA.S_mo_471974.Proof

lemma tail_abs_summable {p q : ℕ → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hmp : HasFiniteMean p) (hmq : HasFiniteMean q) :
    Summable (fun m => |tailProb p m - tailProb q m|) := by
  apply ((tail_mean hp.1 hmp).summable.add (tail_mean hq.1 hmq).summable).of_nonneg_of_le
  · exact fun _ => abs_nonneg _
  · intro m
    simpa only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (tail_nonneg hp.1 m),
      abs_of_nonneg (tail_nonneg hq.1 m)] using abs_sub_le (tailProb p m) 0 (tailProb q m)

lemma finite_tail_mix {δ lam : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam)
    {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (hs : Summable g) :
    (∀ m, Summable (fun j => g j * ((1 - δ) * kernel δ lam (j + 1) m))) ∧
    HasSum (fun m => ∑' j, g j * ((1 - δ) * kernel δ lam (j + 1) m))
      ((1 - δ) * ∑' j, g j) := by
  have hr := sub_nonneg.mpr hδ'
  apply mix_sum (a := fun j => (1 - δ) * g j)
  · intro j m
    exact mul_nonneg (hg j) (mul_nonneg hr (row_nonneg hδ hδ' hlam _ _))
  · intro j
    have h := ((row_mass δ lam (j+1)).mul_left (1 - δ)).mul_left (g j)
    simpa only [mul_one, mul_comm (g j) (1 - δ)] using h
  · exact hs.hasSum.mul_left (1 - δ)

lemma contract {δ lam : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam)
    {p q : ℕ → ℝ} (hp : IsProbDist p) (hmp : HasFiniteMean p)
    (hq : IsProbDist q) (hmq : HasFiniteMean q) :
    w1Dist (step δ lam p) (step δ lam q) ≤ (1 - δ) * w1Dist p q := by
  let d : ℕ → ℝ := fun j => tailProb p j - tailProb q j
  let a : ℕ → ℕ → ℝ := fun j m => (1 - δ) * kernel δ lam (j + 1) m
  have ha j m : 0 ≤ a j m := mul_nonneg (sub_nonneg.mpr hδ') (row_nonneg hδ hδ' hlam _ _)
  have sp := finite_tail_mix hδ hδ' hlam (fun j => tail_nonneg hp.1 (j + 1))
    ((summable_nat_add_iff 1).2 (tail_mean hp.1 hmp).summable)
  have sq := finite_tail_mix hδ hδ' hlam (fun j => tail_nonneg hq.1 (j + 1))
    ((summable_nat_add_iff 1).2 (tail_mean hq.1 hmq).summable)
  have s := tail_abs_summable hp hq hmp hmq
  have sd := finite_tail_mix hδ hδ' hlam (g := fun j => |d (j + 1)|)
    (fun j => abs_nonneg _) ((summable_nat_add_iff 1).2 s)
  have hle m : |tailProb (step δ lam p) m - tailProb (step δ lam q) m| ≤
      ∑' j, |d (j + 1)| * a j m := by
    rw [tail_affine hδ hδ' hlam hp, tail_affine hδ hδ' hlam hq, add_sub_add_left_eq_sub]
    rw [← (sp.1 m).tsum_sub (sq.1 m)]
    simp_rw [← sub_mul]
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha _ _)] using
      (norm_tsum_le_tsum_norm (f := fun j => d (j+1) * a j m) (by
        simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha _ _)] using sd.1 m))
  calc
    _ ≤ ∑' m, ∑' j, |d (j + 1)| * a j m :=
      (sd.2.summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle).tsum_le_tsum hle sd.2.summable
    _ = (1 - δ) * ∑' j, |d (j + 1)| := sd.2.tsum_eq
    _ ≤ (1 - δ) * w1Dist p q := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hδ')
      have ht := s.sum_add_tsum_nat_add 1
      simp only [Finset.sum_range_one] at ht
      exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) ht.le

lemma step_tail_mono {δ lam : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam)
    {p q : ℕ → ℝ} (hp : IsProbDist p) (hmp : HasFiniteMean p)
    (hq : IsProbDist q) (hmq : HasFiniteMean q)
    (h : ∀ m, tailProb p m ≤ tailProb q m) (m : ℕ) :
    tailProb (step δ lam p) m ≤ tailProb (step δ lam q) m := by
  rw [tail_affine hδ hδ' hlam hp, tail_affine hδ hδ' hlam hq]
  apply add_le_add_right
  apply Summable.tsum_le_tsum
  · intro j
    exact mul_le_mul_of_nonneg_right (h (j+1))
      (mul_nonneg (sub_nonneg.mpr hδ') (row_nonneg hδ hδ' hlam _ _))
  · exact (finite_tail_mix hδ hδ' hlam (fun j => tail_nonneg hp.1 (j+1))
      ((summable_nat_add_iff 1).2 (tail_mean hp.1 hmp).summable)).1 m
  · exact (finite_tail_mix hδ hδ' hlam (fun j => tail_nonneg hq.1 (j+1))
      ((summable_nat_add_iff 1).2 (tail_mean hq.1 hmq).summable)).1 m

lemma pmf_bound {p q : ℕ → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (k : ℕ) :
    |p k - q k| ≤ |tailProb p k - tailProb q k| +
      shift (fun m => |tailProb p m - tailProb q m|) k := by
  cases k with
  | zero =>
    simp only [shift, add_zero]
    rw [tail_first hp, tail_first hq, show (1 - tailProb p 0) - (1 - tailProb q 0) =
      -(tailProb p 0 - tailProb q 0) by ring, abs_neg]
  | succ k =>
    have ep := tail_split hp.2.summable k
    have eq := tail_split hq.2.summable k
    rw [show p (k+1) - q (k+1) = (tailProb p k - tailProb q k) -
      (tailProb p (k+1) - tailProb q (k+1)) by linarith]
    simpa only [shift, add_comm, sub_zero, zero_sub, abs_neg] using
      abs_sub_le (tailProb p k - tailProb q k) 0 (tailProb p (k+1) - tailProb q (k+1))

lemma tv_bound {p q : ℕ → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hmp : HasFiniteMean p) (hmq : HasFiniteMean q) :
    (∑' k, |p k - q k|) ≤ 2 * w1Dist p q := by
  have s := tail_abs_summable hp hq hmp hmq
  have h := s.hasSum.add (tail_shift s.hasSum)
  unfold w1Dist
  rw [two_mul, ← h.tsum_eq]
  exact (h.summable.of_nonneg_of_le (fun _ => abs_nonneg _) (pmf_bound hp hq)).tsum_le_tsum
    (pmf_bound hp hq) h.summable

lemma mean_bound {p q : ℕ → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hmp : HasFiniteMean p) (hmq : HasFiniteMean q) :
    |expectation p - expectation q| ≤ w1Dist p q := by
  rw [← ((tail_mean hp.1 hmp).sub (tail_mean hq.1 hmq)).tsum_eq]
  simpa only [Real.norm_eq_abs, w1Dist] using
    (norm_tsum_le_tsum_norm (f := fun m => tailProb p m - tailProb q m) (by
      simpa only [Real.norm_eq_abs] using tail_abs_summable hp hq hmp hmq))

end OMA.S_mo_471974.Proof
open Filter

namespace OMA.S_mo_471974.Proof

-- Above the cap the drift is nonpositive. Below it the row mean controls the drift.
lemma stationary_finite {δ lam : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam)
    {p : ℕ → ℝ} (hp : IsProbDist p) (hfix : step δ lam p = p) : HasFiniteMean p := by
  have hr : 0 ≤ 1 - δ := sub_nonneg.mpr hδ'
  apply summable_of_sum_range_le (c := lam / δ) (fun n => mul_nonneg (Nat.cast_nonneg n) (hp.1 n))
  intro M
  let g : ℕ → ℝ := fun n => min (n : ℝ) (M : ℝ)
  let a : ℕ → ℝ := fun n => ∑' k, kernel δ lam n k * g k
  have hg k : 0 ≤ g k := le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hgM k : g k ≤ (M : ℝ) := min_le_right _ _
  have ha n : HasSum (fun k => kernel δ lam n k * g k) (a n) :=
    ((row_mass δ lam n).summable.mul_right (M : ℝ) |>.of_nonneg_of_le
      (fun k => mul_nonneg (row_nonneg hδ.le hδ' hlam n k) (hg k))
      (fun k => mul_le_mul_of_nonneg_left (hgM k) (row_nonneg hδ.le hδ' hlam n k))).hasSum
  have hale n : a n ≤ (M : ℝ) := by
    simpa only [one_mul] using (ha n).summable.tsum_le_tsum
      (fun k => mul_le_mul_of_nonneg_left (hgM k) (row_nonneg hδ.le hδ' hlam n k))
      ((row_mass δ lam n).mul_right (M : ℝ)).summable |>.trans_eq
        ((row_mass δ lam n).mul_right (M : ℝ)).tsum_eq
  have han n : 0 ≤ a n := tsum_nonneg fun k => mul_nonneg (row_nonneg hδ.le hδ' hlam n k) (hg k)
  have hs {f : ℕ → ℝ} (h1 : ∀ n, 0 ≤ f n) (h2 : ∀ n, f n ≤ (M : ℝ)) :
      Summable (fun n => p n * f n) :=
    (hp.2.summable.mul_right _).of_nonneg_of_le (fun n => mul_nonneg (hp.1 n) (h1 n))
      (fun n => mul_le_mul_of_nonneg_left (h2 n) (hp.1 n))
  have hb := mix_weight hδ.le hδ' hlam hp.1 hg ha (hs han hale).hasSum
  rw [hfix] at hb
  have hd := (hs han hale).hasSum.sub hb
  rw [sub_self] at hd
  have he := hd.summable.sum_add_tsum_nat_add M
  rw [hd.tsum_eq] at he
  have htail : (∑' n, (p (n+M) * a (n+M) - p (n+M) * g (n+M))) ≤ 0 := by
    have hd' := (summable_nat_add_iff M).2 hd.summable
    simpa only [tsum_zero] using hd'.tsum_le_tsum (g := fun _ => 0) (fun n => by
      have hNg : (M : ℝ) ≤ ((n + M : ℕ) : ℝ) := by exact_mod_cast (show M ≤ n + M by omega)
      have hg' : g (n+M) = (M : ℝ) := min_eq_right hNg
      change p (n+M) * a (n+M) - p (n+M) * g (n+M) ≤ 0
      rw [hg']
      exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (hale _) (hp.1 _))) summable_zero
  have hlo : 0 ≤ ∑ n ∈ range M, (p n * a n - p n * g n) := by linarith
  have hup : (∑ n ∈ range M, (p n * a n - p n * g n)) ≤
      ∑ n ∈ range M, (lam * p n - δ * ((n : ℝ) * p n)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hnM : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_range.mp hn).le
    have hgn : g n = (n : ℝ) := min_eq_left hnM
    have hrow := (row_mean δ lam n).congr_fun fun k => mul_comm _ _
    have hane : a n ≤ (1 - δ) * ((n - 1 : ℕ) : ℝ) + lam :=
      ((ha n).summable.tsum_le_tsum
        (fun k => mul_le_mul_of_nonneg_left (min_le_left _ _) (row_nonneg hδ.le hδ' hlam n k))
        hrow.summable).trans_eq hrow.tsum_eq
    have hnsub : ((n-1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.sub_le n 1)
    have hh := mul_le_mul_of_nonneg_left
      (hane.trans (add_le_add_left (mul_le_mul_of_nonneg_left hnsub hr) lam)) (hp.1 n)
    rw [hgn]
    linarith
  have hpM : (∑ n ∈ range M, p n) ≤ 1 := by
    rw [← hp.2.tsum_eq]
    exact hp.2.summable.sum_le_tsum _ (fun n _ => hp.1 n)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hlo hup
  apply (le_div_iff₀ hδ).2
  calc
    _ ≤ lam * (∑ n ∈ range M, p n) := by linarith only [hlo, hup]
    _ ≤ lam := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpM hlam

lemma dirac_prob : IsProbDist dirac0 := by
  refine ⟨fun n => ?_, ?_⟩
  · by_cases h : n = 0 <;> simp [dirac0, h]
  · have h : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    exact h

lemma dirac_mean : HasSum (fun n : ℕ => (n : ℝ) * dirac0 n) 0 := by
  apply (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0).congr_fun
  intro n
  by_cases h : n = 0 <;> simp [dirac0, h]

lemma dirac_tail (m : ℕ) : tailProb dirac0 m = 0 := by
  unfold tailProb
  have he (n : ℕ) : dirac0 (n + m + 1) = 0 := by simp [dirac0]
  simp [he]

lemma iterate_bound {δ lam : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam)
    (t : ℕ) :
    IsProbDist ((step δ lam)^[t] dirac0) ∧
    HasFiniteMean ((step δ lam)^[t] dirac0) ∧
    expectation ((step δ lam)^[t] dirac0) ≤ (lam / δ) * (1 - (1 - δ) ^ t) := by
  induction t with
  | zero =>
    have hd : HasFiniteMean dirac0 := dirac_mean.summable
    have he : expectation dirac0 = 0 := dirac_mean.tsum_eq
    simpa [he] using And.intro dirac_prob hd
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hm := step_mean hδ.le hδ' hlam ih.1 ih.2.1
    refine ⟨step_prob hδ.le hδ' hlam ih.1, hm.1, ?_⟩
    rw [hm.2]
    have hp0 : ((step δ lam)^[t] dirac0) 0 ≤ 1 := by
      rw [tail_first ih.1]
      linarith [tail_nonneg ih.1.1 0]
    have hmul := mul_le_mul_of_nonneg_left ih.2.2 (sub_nonneg.mpr hδ')
    have hmul0 := mul_nonneg (sub_nonneg.mpr hδ') (sub_nonneg.mpr hp0)
    have hid : (1 - δ) * (lam / δ * (1 - (1 - δ) ^ t)) + lam =
        lam / δ * (1 - (1 - δ) ^ (t + 1)) := by
      rw [pow_succ]
      field_simp [hδ.ne']
      ring
    linarith

-- The tails increase from the empty state and their sums stay bounded.
lemma stationary_exists {δ lam : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam) :
    ∃ p : ℕ → ℝ, IsProbDist p ∧ step δ lam p = p := by
  let x : ℕ → ℕ → ℝ := fun t => (step δ lam)^[t] dirac0
  have hx t : x (t + 1) = step δ lam (x t) := Function.iterate_succ_apply' _ _ _
  have hp (t : ℕ) : IsProbDist (x t) := (iterate_bound hδ hδ' hlam t).1
  have hm (t : ℕ) : HasFiniteMean (x t) := (iterate_bound hδ hδ' hlam t).2.1
  have hn (t m : ℕ) : 0 ≤ tailProb (x t) m := tail_nonneg (hp t).1 m
  have hmono (t : ℕ) : ∀ m, tailProb (x t) m ≤ tailProb (x (t + 1)) m := by
    induction t with
    | zero => intro m; simpa only [show x 0 = dirac0 from rfl, dirac_tail] using hn 1 m
    | succ t ih =>
      intro m
      rw [hx (t+1)]
      have h := step_tail_mono hδ.le hδ' hlam (hp t) (hm t) (hp (t+1)) (hm (t+1)) ih m
      exact (congrArg (fun y => tailProb y m) (hx t)).le.trans h
  let T : ℕ → ℝ := fun m => ⨆ t, tailProb (x t) m
  have hbb (m : ℕ) : BddAbove (Set.range (fun t : ℕ => tailProb (x t) m)) :=
    ⟨1, fun _ ⟨t, ht⟩ => ht ▸ tail_le_one (hp t) m⟩
  have hlim m : Tendsto (fun t => tailProb (x t) m) atTop (nhds (T m)) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun t => hmono t m) (hbb m)
  have htbound t m : tailProb (x t) m ≤ T m := le_ciSup (hbb m) t
  have ht0 m : 0 ≤ T m := (hn 0 m).trans (htbound 0 m)
  have hTs : Summable T := by
    apply summable_of_sum_range_le (c := lam / δ) ht0
    intro N
    apply le_of_tendsto (tendsto_finsetSum (range N) fun m _ => hlim m)
    apply Eventually.of_forall
    intro t
    have ht := tail_mean (hp t).1 (hm t)
    refine (ht.summable.sum_le_tsum _ (fun m _ => hn t m)).trans (ht.tsum_eq.trans_le ?_)
    exact (iterate_bound hδ hδ' hlam t).2.2.trans
      (by nlinarith [mul_nonneg (div_nonneg hlam hδ.le) (pow_nonneg (sub_nonneg.mpr hδ') t)])
  let p : ℕ → ℝ
    | 0 => 1 - T 0
    | k + 1 => T k - T (k + 1)
  have hplim k : Tendsto (fun t => x t k) atTop (nhds (p k)) := by
    cases k with
    | zero =>
      apply (tendsto_const_nhds.sub (hlim 0)).congr'
      exact Eventually.of_forall fun t => (tail_first (hp t)).symm
    | succ k =>
      apply ((hlim k).sub (hlim (k+1))).congr'
      exact Eventually.of_forall fun t => by linarith [tail_split (hp t).2.summable k]
  have hp0 k : 0 ≤ p k :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hplim k) (Eventually.of_forall fun t => (hp t).1 k)
  let b : ℕ → ℝ := fun n => dirac0 n + shift T n
  have hb : Summable b := dirac_prob.2.summable.add (tail_shift hTs.hasSum).summable
  have hdom t k : ‖x t k‖ ≤ b k := by
    rw [Real.norm_eq_abs, abs_of_nonneg ((hp t).1 k)]
    cases k with
    | zero =>
      simp only [b, dirac0, shift, if_true, add_zero]
      linarith [tail_first (hp t), hn t 0]
    | succ k =>
      simp only [b, dirac0, shift, Nat.succ_ne_zero, if_false, zero_add]
      linarith [tail_split (hp t).2.summable k, hn t (k+1), htbound t k]
  have hpsum : Summable p := hb.of_nonneg_of_le hp0 fun k => by
    have hh := le_of_tendsto ((hplim k).norm) (Eventually.of_forall fun t => hdom t k)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hp0 k)] using hh
  have hmass := tendsto_tsum_of_dominated_convergence hb hplim (Eventually.of_forall hdom)
  have hmass' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds (∑' k, p k)) :=
    hmass.congr' (Eventually.of_forall fun t => (hp t).2.tsum_eq)
  refine ⟨p, ⟨hp0, ?_⟩, ?_⟩
  · have he := tendsto_nhds_unique hmass' tendsto_const_nhds
    rw [← he]
    exact hpsum.hasSum
  · funext k
    have hd : Tendsto (fun t => step δ lam (x t) k) atTop (nhds (step δ lam p k)) := by
      apply tendsto_tsum_of_dominated_convergence hb
        (fun n => (hplim n).mul_const (kernel δ lam n k))
      apply Eventually.of_forall
      intro t n
      rw [norm_mul, Real.norm_eq_abs (kernel δ lam n k), abs_of_nonneg (row_nonneg hδ.le hδ' hlam n k)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (row_le_one hδ.le hδ' hlam n k)).trans (hdom t n)
    have hl : Tendsto (fun t => step δ lam (x t) k) atTop (nhds (p k)) :=
      ((hplim k).comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun t => congrFun (hx t) k)
    exact tendsto_nhds_unique hd hl

end OMA.S_mo_471974.Proof
namespace OMA.S_mo_471974.Proof

lemma distance_bound {p q : ℕ → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hmp : HasFiniteMean p) (hmq : HasFiniteMean q) (k : ℕ) :
    |p k - q k| ≤ 2 * w1Dist p q := by
  have hcoord m : |tailProb p m - tailProb q m| ≤ w1Dist p q :=
    (tail_abs_summable hp hq hmp hmq).le_tsum m fun _ _ => abs_nonneg _
  have hw : 0 ≤ w1Dist p q := tsum_nonneg fun _ => abs_nonneg _
  have h := pmf_bound hp hq k
  cases k with
  | zero => simp only [shift, add_zero] at h; linarith [hcoord 0]
  | succ k => simp only [shift] at h; linarith [hcoord k, hcoord (k+1)]

lemma stationary_unique {δ lam : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam)
    {p q : ℕ → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hfp : step δ lam p = p) (hfq : step δ lam q = q) : p = q := by
  have hmp := stationary_finite hδ hδ' hlam hp hfp
  have hmq := stationary_finite hδ hδ' hlam hq hfq
  have h := contract hδ.le hδ' hlam hp hmp hq hmq
  rw [hfp, hfq] at h
  have hn : 0 ≤ w1Dist p q := tsum_nonneg fun _ => abs_nonneg _
  have hw : w1Dist p q = 0 := by nlinarith
  funext k
  have hh := distance_bound hp hq hmp hmq k
  rw [hw, mul_zero] at hh
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))

lemma stationary_formula {δ lam : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam)
    {p : ℕ → ℝ} (hp : IsProbDist p) (hfix : step δ lam p = p) (hm : HasFiniteMean p) :
    expectation p = (lam - (1 - δ) * (1 - p 0)) / δ ∧
      (lam - (1 - δ)) / δ ≤ expectation p ∧ expectation p ≤ lam / δ := by
  have h := (step_mean hδ.le hδ' hlam hp hm).2
  rw [hfix] at h
  have hr := sub_nonneg.mpr hδ'
  have hp0 : p 0 ≤ 1 := by linarith [tail_first hp, tail_nonneg hp.1 0]
  have he : expectation p = (lam - (1 - δ) * (1 - p 0)) / δ := by
    apply (eq_div_iff hδ.ne').2
    linarith
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith [mul_nonneg hr (hp.1 0)]
  · rw [he]
    apply div_le_div_of_nonneg_right _ hδ.le
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hp0)]

lemma iterate_dist {δ lam : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hlam : 0 ≤ lam)
    {p : ℕ → ℝ} (hp : IsProbDist p) (hfix : step δ lam p = p) (hm : HasFiniteMean p) (t : ℕ) :
    w1Dist ((step δ lam)^[t] dirac0) p ≤ (lam / δ) * (1 - δ) ^ t := by
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    have he : w1Dist dirac0 p = expectation p := by
      simp only [w1Dist, dirac_tail, zero_sub, abs_neg, abs_of_nonneg (tail_nonneg hp.1 _)]
      exact (tail_mean hp.1 hm).tsum_eq
    rw [he]
    exact (stationary_formula hδ hδ' hlam hp hfix hm).2.2
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hi := iterate_bound hδ hδ' hlam t
    have h := contract hδ.le hδ' hlam hi.1 hi.2.1 hp hm
    rw [hfix] at h
    refine h.trans ?_
    rw [pow_succ, ← mul_assoc, mul_comm (lam / δ * (1 - δ) ^ t)]
    exact mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδ')

end OMA.S_mo_471974.Proof

open OMA.S_mo_471974.Proof

theorem OMA.solution : type_of% @OMA.S_mo_471974.main := by
  intro δ lam hδ hδ' hlam
  have hi := iterate_bound hδ hδ' hlam.le
  obtain ⟨p, hp, hfix⟩ := stationary_exists hδ hδ' hlam.le
  refine ⟨fun q hq => ⟨step_prob hδ.le hδ' hlam.le hq, step_pgf hδ.le hδ' hlam.le hδ hq⟩,
    fun q hq hmq => step_mean hδ.le hδ' hlam.le hq hmq, fun q r hq hmq hr hmr => contract hδ.le hδ' hlam.le hq hmq hr hmr,
    hi, ⟨p, ⟨hp, hfix⟩, fun q hq => stationary_unique hδ hδ' hlam.le hq.1 hp hq.2 hfix⟩, ?_⟩
  intro p hp hfix
  have hm := stationary_finite hδ hδ' hlam.le hp hfix
  have hd := iterate_dist hδ hδ' hlam.le hp hfix hm
  have hf := stationary_formula hδ hδ' hlam.le hp hfix hm
  have hw (t : ℕ) := mean_bound (hi t).1 hp (hi t).2.1 hm |>.trans (hd t)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ') (by linarith : 1 - δ < 1)
  have hlim (c : ℝ) : Tendsto (fun t : ℕ => c * (1 - δ) ^ t) atTop (nhds 0) := by
    simpa only [mul_zero] using hpow.const_mul c
  refine ⟨hm, fun t => ⟨hd t, ?_, hw t⟩, ?_, ?_, ?_, hf.1, hf.2.1, hf.2.2⟩
  · simpa only [mul_assoc] using (tv_bound (hi t).1 hp (hi t).2.1 hm).trans
      (mul_le_mul_of_nonneg_left (hd t) (by norm_num))
  · intro k
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ (hlim (2 * (lam / δ)))
    intro t
    simpa only [Real.norm_eq_abs, mul_assoc] using (distance_bound (hi t).1 hp (hi t).2.1 hm k).trans
      (mul_le_mul_of_nonneg_left (hd t) (by norm_num))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun t => by simpa only [Real.norm_eq_abs] using hw t)
      (hlim (lam / δ))
  · intro s hs hs'
    have h := step_pgf hδ.le hδ' hlam.le hδ hp s hs hs'
    rwa [hfix] at h
