import OMAReductions.R_mo_373240_R1
import Mathlib

/-!
# Parity, single-rank upper bound, and late decorrelation for stable matching noise

This file proves `OMA.R_mo_373240_R1.H4`, establishing all three upper-bound and parity clauses
for the overlap of the proposer-optimal stable matching under the random transposition walk:
1. Uniform parity stability: `overlap (k + 2) (2 * (t / 2)) - δ ≤ overlap (k + 2) t`.
2. Exponential upper bound at scale `c * n * (n - 1)`:
   `overlap (k + 2) (ticks (k + 2) c) ≤ exp (-c) + δ`.
3. Loss of macroscopic overlap on super-relaxation scales:
   `t k / relaxation (k + 2) → ∞ ⟹ overlap (k + 2) (t k) → 0`.

## Proof Strategy

1. **Markov operator properties**: `step` and `tagStep` are symmetric, positive, constant-preserving
   Markov operators obtained by averaging uniformly over `distinctMoves n` of size
   `moveCount n = 2 * n^2 * (n - 1)`. Using positivity of `I - P` and `I + P`, we obtain the
   algebraic parity bound `overlap n (2 * s) - overlap n (2 * s + 1) ≤ n * moment matched (matched - tagStep matched)`.
2. **Single tagged rank evolution**: for fixed `i, j, r₀`, `rankInd i j r₀ - 1 / n` is an exact
   eigenfunction of `step` with eigenvalue `1 - 1 / relaxation n`. Summing over `r₀ < M` yields
   `(step^[t] (smallRank M i j)) x ≤ M / n + (1 - 1 / relaxation n)^t`, which splits `matched`
   at threshold `M = Nat.sqrt n + 1` to give
   `overlap n t ≤ (1 - 1 / relaxation n)^t + M / n + avg (totalProposals) / (n * M)`.
3. **Gale–Shapley, transcript stability, and Coupon Collector**: deterministic McVitie–Wilson
   proposals construct the unique proposer-optimal matching `partner p`, show that any move not
   touching a proposed edge preserves `partner p` (giving Dirichlet energy `≤ 2 * avg totalProposals / (n * (n - 1))`),
   and bound `avg totalProposals ≤ n * H_n ≤ n * (1 + log n)` by well-founded induction over
   compatible partial proposal transcripts.
-/

namespace OMA.Proof_mo_373240_R1_H4

open Filter
open scoped Topology
open OMA.S_mo_373240 OMA.R_mo_373240_R1

private def distinctMoves (n : ℕ) : Finset (Move n) :=
  Finset.univ.filter fun m : Move n => m.2.1 ≠ m.2.2

private lemma card_distinctMoves (n : ℕ) (hn : 2 ≤ n) :
    ((distinctMoves n).card : ℝ) = moveCount n := by
  have h1 : (distinctMoves n).card = 2 * n * (n * (n - 1)) := by
    have hprod : distinctMoves n =
        (Finset.univ : Finset (Bool × Fin n)) ×ˢ
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2) := by
      ext m
      simp [distinctMoves]
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
    congr 1
    have hcomp : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2).card +
        ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card = n * n := by
      have hdisj : Disjoint ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2)
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hun : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2) ∪
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2) = Finset.univ := by
        ext p; by_cases h : p.1 = p.2 <;> simp [h]
      rw [hun, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hdiag : ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card = n := by
      have hbij : (Finset.univ : Finset (Fin n)).card =
          ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = p.2).card := by
        refine Finset.card_bij (fun i _ => (i, i)) ?_ ?_ ?_
        · intro i _; simp
        · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
        · intro p hp
          have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
          exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl heq⟩
      rw [← hbij, Finset.card_univ, Fintype.card_fin]
    have hmul : n * (n - 1) + n = n * n := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
    omega
  rw [h1, moveCount]
  have hn1 : 1 ≤ n := by omega
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn1]
  push_cast
  ring

private lemma moveCount_pos {n : ℕ} (hn : 2 ≤ n) : 0 < moveCount n := by
  unfold moveCount
  have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma relaxation_pos {n : ℕ} (hn : 2 ≤ n) : 0 < relaxation n := by
  unfold relaxation
  have h1 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma swapAt_involutive {n : ℕ} (x : Profile n) (m : Move n) :
    swapAt (swapAt x m) m = x := by
  rcases x with ⟨w, q⟩
  rcases m with ⟨⟨b, i⟩, ⟨a, c⟩⟩
  cases b
  · simp only [swapAt, Bool.false_eq_true, ↓reduceIte, Function.update_idem, Function.update_self]
    congr 1
    ext j u
    by_cases hji : j = i
    · subst hji; simp [Equiv.swap_apply_self]
    · simp [hji]
  · simp only [swapAt, ↓reduceIte, Function.update_idem, Function.update_self]
    congr 1
    ext j u
    by_cases hji : j = i
    · subst hji; simp [Equiv.swap_apply_self]
    · simp [hji]

private lemma swapAt_diag {n : ℕ} (x : Profile n) (m : Move n) (h : m.2.1 = m.2.2) :
    swapAt x m = x := by
  rcases x with ⟨w, q⟩
  rcases m with ⟨⟨b, i⟩, ⟨a, c⟩⟩
  dsimp only at h
  subst h
  cases b <;> simp [swapAt]

private lemma step_eq_avg_distinct {n : ℕ} (hn : 2 ≤ n) (f : Profile n → ℝ) (x : Profile n) :
    step f x = (∑ m ∈ distinctMoves n, f (swapAt x m)) / moveCount n := by
  unfold step
  have hsum : ∑ m : Move n, (f (swapAt x m) - f x) =
      ∑ m ∈ distinctMoves n, (f (swapAt x m) - f x) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
    have hdiag : m.2.1 = m.2.2 := by
      simp only [distinctMoves, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hm
      exact hm
    rw [swapAt_diag x m hdiag, sub_self]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_distinctMoves n hn]
  have hmc : moveCount n ≠ 0 := (moveCount_pos hn).ne'
  field_simp [hmc]
  ring

private lemma tagStep_eq_avg_distinct {n : ℕ} (hn : 2 ≤ n) (f : TaggedState n → ℝ) (x : TaggedState n) :
    tagStep f x = (∑ m ∈ distinctMoves n, f (x.1, swapAt x.2 m)) / moveCount n :=
  step_eq_avg_distinct hn (fun p => f (x.1, p)) x.2

private lemma step_add {n : ℕ} (hn : 2 ≤ n) (f g : Profile n → ℝ) :
    step (fun x => f x + g x) = fun x => step f x + step g x := by
  ext x
  rw [step_eq_avg_distinct hn, step_eq_avg_distinct hn, step_eq_avg_distinct hn,
    Finset.sum_add_distrib, add_div]

private lemma step_smul {n : ℕ} (hn : 2 ≤ n) (a : ℝ) (f : Profile n → ℝ) :
    step (fun x => a * f x) = fun x => a * step f x := by
  ext x
  rw [step_eq_avg_distinct hn, step_eq_avg_distinct hn, ← Finset.mul_sum, mul_div_assoc]

private lemma step_const {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    step (fun _ : Profile n => c) = fun _ => c := by
  ext x
  rw [step_eq_avg_distinct hn, Finset.sum_const, nsmul_eq_mul, card_distinctMoves n hn,
    mul_div_cancel_left₀ _ (moveCount_pos hn).ne']

private lemma step_iter_add {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (f g : Profile n → ℝ) :
    (step^[t]) (fun x => f x + g x) = fun x => (step^[t]) f x + (step^[t]) g x := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply]
    rw [step_add hn, ih]

private lemma step_iter_sum {n : ℕ} (hn : 2 ≤ n) {ι : Type*} (s : Finset ι) (t : ℕ)
    (f : ι → Profile n → ℝ) (x : Profile n) :
    (step^[t]) (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, (step^[t]) (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : ∀ k, (step^[k]) (fun _ : Profile n => (0 : ℝ)) = fun _ => 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk => simp only [Function.iterate_succ_apply, step_const hn, ihk]
    exact congrFun (h0 t) x
  | insert a s ha ih =>
    have heq : (fun y => ∑ i ∈ insert a s, f i y) = fun y => f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [heq, step_iter_add hn t]
    dsimp only
    rw [ih, Finset.sum_insert ha]

private lemma tagStep_add {n : ℕ} (hn : 2 ≤ n) (f g : TaggedState n → ℝ) :
    tagStep (fun x => f x + g x) = fun x => tagStep f x + tagStep g x := by
  ext x
  rw [tagStep_eq_avg_distinct hn, tagStep_eq_avg_distinct hn, tagStep_eq_avg_distinct hn,
    Finset.sum_add_distrib, add_div]

private lemma tagStep_mono {n : ℕ} (hn : 2 ≤ n) {f g : TaggedState n → ℝ} (hfg : ∀ x, f x ≤ g x) :
    ∀ x, tagStep f x ≤ tagStep g x := by
  intro x
  rw [tagStep_eq_avg_distinct hn, tagStep_eq_avg_distinct hn]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => hfg _) (moveCount_pos hn).le

private lemma tagStep_iter_mono {n : ℕ} (hn : 2 ≤ n) (t : ℕ) {f g : TaggedState n → ℝ}
    (hfg : ∀ x, f x ≤ g x) : ∀ x, (tagStep^[t]) f x ≤ (tagStep^[t]) g x := by
  induction t with
  | zero => exact hfg
  | succ t ih =>
    intro x
    simp only [Function.iterate_succ_apply']
    exact tagStep_mono hn ih x

private lemma tagStep_iter_add {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (f g : TaggedState n → ℝ) :
    (tagStep^[t]) (fun x => f x + g x) = fun x => (tagStep^[t]) f x + (tagStep^[t]) g x := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply]
    rw [tagStep_add hn, ih]

private lemma tagStep_iter_eq_step_iter {n : ℕ} (t : ℕ) (f : TaggedState n → ℝ) (x : TaggedState n) :
    (tagStep^[t]) f x = (step^[t]) (fun p => f (x.1, p)) x.2 := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply]
    exact ih (tagStep f)

private lemma avg_swapAt {n : ℕ} (m : Move n) (f : Profile n → ℝ) :
    avg (fun p => f (swapAt p m)) = avg f := by
  unfold avg
  congr 1
  let e : Equiv.Perm (Profile n) :=
    { toFun := fun p => swapAt p m
      invFun := fun p => swapAt p m
      left_inv := fun p => swapAt_involutive p m
      right_inv := fun p => swapAt_involutive p m }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private lemma avg_tagSwapAt {n : ℕ} (m : Move n) (f : TaggedState n → ℝ) :
    avg (fun x : TaggedState n => f (x.1, swapAt x.2 m)) = avg f := by
  unfold avg
  congr 1
  let e : Equiv.Perm (TaggedState n) :=
    { toFun := fun x => (x.1, swapAt x.2 m)
      invFun := fun x => (x.1, swapAt x.2 m)
      left_inv := fun x => Prod.ext rfl (swapAt_involutive x.2 m)
      right_inv := fun x => Prod.ext rfl (swapAt_involutive x.2 m) }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private lemma avg_tagStep {n : ℕ} (hn : 2 ≤ n) (f : TaggedState n → ℝ) :
    avg (tagStep f) = avg f := by
  have h1 : avg (tagStep f) =
      (∑ m ∈ distinctMoves n, avg (fun x : TaggedState n => f (x.1, swapAt x.2 m))) / moveCount n := by
    unfold avg
    simp_rw [tagStep_eq_avg_distinct hn]
    rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm (moveCount n), ← div_div]
    congr 1
    rw [← Finset.sum_div]
  rw [h1]
  simp_rw [avg_tagSwapAt]
  rw [Finset.sum_const, nsmul_eq_mul, card_distinctMoves n hn,
    mul_div_cancel_left₀ _ (moveCount_pos hn).ne']

private lemma avg_tagStep_iter {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (f : TaggedState n → ℝ) :
    avg ((tagStep^[t]) f) = avg f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    rw [avg_tagStep hn, ih]

private lemma moment_tagStep_symm {n : ℕ} (hn : 2 ≤ n) (f g : TaggedState n → ℝ) :
    moment (tagStep f) g = moment f (tagStep g) := by
  unfold moment avg
  simp_rw [tagStep_eq_avg_distinct hn]
  congr 1
  calc ∑ x : TaggedState n, (∑ m ∈ distinctMoves n, f (x.1, swapAt x.2 m)) / moveCount n * g x
      = (∑ m ∈ distinctMoves n, ∑ x : TaggedState n, f (x.1, swapAt x.2 m) * g x) / moveCount n := by
        simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
        rw [← Finset.sum_div, Finset.sum_comm]
    _ = (∑ m ∈ distinctMoves n, ∑ x : TaggedState n, f x * g (x.1, swapAt x.2 m)) / moveCount n := by
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        let e : Equiv.Perm (TaggedState n) :=
          { toFun := fun x => (x.1, swapAt x.2 m)
            invFun := fun x => (x.1, swapAt x.2 m)
            left_inv := fun x => Prod.ext rfl (swapAt_involutive x.2 m)
            right_inv := fun x => Prod.ext rfl (swapAt_involutive x.2 m) }
        exact Fintype.sum_equiv e _ _ fun x => by
          change f (x.1, swapAt x.2 m) * g x = f (x.1, swapAt x.2 m) * g (x.1, swapAt (swapAt x.2 m) m)
          rw [swapAt_involutive]
    _ = ∑ x : TaggedState n, f x * ((∑ m ∈ distinctMoves n, g (x.1, swapAt x.2 m)) / moveCount n) := by
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum, mul_div_assoc]

private lemma moment_tagStep_iter_symm {n : ℕ} (hn : 2 ≤ n) (t : ℕ) (f g : TaggedState n → ℝ) :
    moment ((tagStep^[t]) f) g = moment f ((tagStep^[t]) g) := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    rw [moment_tagStep_symm hn, ih, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

private lemma moment_sub_tagStep_eq {n : ℕ} (hn : 2 ≤ n) (f : TaggedState n → ℝ) :
    moment f (fun x => f x - tagStep f x) =
      (1 / 2 : ℝ) * (∑ m ∈ distinctMoves n, avg fun x => (f (x.1, swapAt x.2 m) - f x) ^ 2) / moveCount n := by
  have h1 : moment f (fun x => f x - tagStep f x) =
      (∑ m ∈ distinctMoves n, avg fun x => f x * (f x - f (x.1, swapAt x.2 m))) / moveCount n := by
    unfold moment avg
    simp_rw [tagStep_eq_avg_distinct hn]
    have hmc : moveCount n ≠ 0 := (moveCount_pos hn).ne'
    have hcard := card_distinctMoves n hn
    have hterm : ∀ x : TaggedState n,
        f x * (f x - (∑ m ∈ distinctMoves n, f (x.1, swapAt x.2 m)) / moveCount n) =
          (∑ m ∈ distinctMoves n, f x * (f x - f (x.1, swapAt x.2 m))) / moveCount n := by
      intro x
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
      field_simp [hmc]
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm (moveCount n), ← div_div]
    congr 1
    rw [← Finset.sum_div]
  have h2 : ∀ m : Move n,
      avg (fun x : TaggedState n => f x * (f x - f (x.1, swapAt x.2 m))) =
        (1 / 2 : ℝ) * avg (fun x => (f (x.1, swapAt x.2 m) - f x) ^ 2) := by
    intro m
    have hsym := avg_tagSwapAt m (fun x : TaggedState n => f x * (f x - f (x.1, swapAt x.2 m)))
    have hsym' : avg (fun x : TaggedState n => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) - f x)) =
        avg (fun x : TaggedState n => f x * (f x - f (x.1, swapAt x.2 m))) := by
      have heq : (fun x : TaggedState n => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) - f x)) =
          (fun x : TaggedState n => f (x.1, swapAt x.2 m) *
            (f (x.1, swapAt x.2 m) - f (x.1, swapAt (swapAt x.2 m) m))) := by
        ext x; rw [swapAt_involutive]
      rw [heq]; exact hsym
    have hadd : avg (fun x : TaggedState n => (f (x.1, swapAt x.2 m) - f x) ^ 2) =
        avg (fun x => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) - f x)) +
          avg (fun x => f x * (f x - f (x.1, swapAt x.2 m))) := by
      unfold avg
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsym'] at hadd
    linarith
  rw [h1]
  simp_rw [h2, ← Finset.mul_sum]

private lemma moment_add_tagStep_nonneg {n : ℕ} (hn : 2 ≤ n) (f : TaggedState n → ℝ) :
    0 ≤ moment f (fun x => f x + tagStep f x) := by
  have h1 : moment f (fun x => f x + tagStep f x) =
      (∑ m ∈ distinctMoves n, avg fun x => f x * (f x + f (x.1, swapAt x.2 m))) / moveCount n := by
    unfold moment avg
    simp_rw [tagStep_eq_avg_distinct hn]
    have hmc : moveCount n ≠ 0 := (moveCount_pos hn).ne'
    have hcard := card_distinctMoves n hn
    have hterm : ∀ x : TaggedState n,
        f x * (f x + (∑ m ∈ distinctMoves n, f (x.1, swapAt x.2 m)) / moveCount n) =
          (∑ m ∈ distinctMoves n, f x * (f x + f (x.1, swapAt x.2 m))) / moveCount n := by
      intro x
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
      field_simp [hmc]
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm (moveCount n), ← div_div]
    congr 1
    rw [← Finset.sum_div]
  have h2 : ∀ m : Move n,
      avg (fun x : TaggedState n => f x * (f x + f (x.1, swapAt x.2 m))) =
        (1 / 2 : ℝ) * avg (fun x => (f (x.1, swapAt x.2 m) + f x) ^ 2) := by
    intro m
    have hsym := avg_tagSwapAt m (fun x : TaggedState n => f x * (f x + f (x.1, swapAt x.2 m)))
    have hsym' : avg (fun x : TaggedState n => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) + f x)) =
        avg (fun x : TaggedState n => f x * (f x + f (x.1, swapAt x.2 m))) := by
      have heq : (fun x : TaggedState n => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) + f x)) =
          (fun x : TaggedState n => f (x.1, swapAt x.2 m) *
            (f (x.1, swapAt x.2 m) + f (x.1, swapAt (swapAt x.2 m) m))) := by
        ext x; rw [swapAt_involutive]
      rw [heq]; exact hsym
    have hadd : avg (fun x : TaggedState n => (f (x.1, swapAt x.2 m) + f x) ^ 2) =
        avg (fun x => f (x.1, swapAt x.2 m) * (f (x.1, swapAt x.2 m) + f x)) +
          avg (fun x => f x * (f x + f (x.1, swapAt x.2 m))) := by
      unfold avg
      rw [← add_div, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsym'] at hadd
    linarith
  rw [h1]
  refine div_nonneg (Finset.sum_nonneg fun m _ => ?_) (moveCount_pos hn).le
  rw [h2 m]
  refine mul_nonneg (by positivity) ?_
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

private lemma dirichlet_tagStep_antitone {n : ℕ} (hn : 2 ≤ n) (g : TaggedState n → ℝ) :
    moment (tagStep g) (fun x => tagStep g x - tagStep (tagStep g) x) ≤
      moment g (fun x => g x - tagStep g x) := by
  let h : TaggedState n → ℝ := fun x => g x - tagStep g x
  have hnonneg : 0 ≤ moment h (fun x => h x + tagStep h x) := moment_add_tagStep_nonneg hn h
  have htag_h : ∀ x, tagStep h x = tagStep g x - tagStep (tagStep g) x := by
    intro x
    have h1 := tagStep_add hn g (fun y => -tagStep g y)
    have hneg : tagStep (fun y => -tagStep g y) x = -tagStep (tagStep g) x := by
      rw [tagStep_eq_avg_distinct hn, tagStep_eq_avg_distinct hn, Finset.sum_neg_distrib, neg_div]
    have hsub : h = fun y => g y + (-tagStep g y) := by ext y; simp [h, sub_eq_add_neg]
    rw [hsub, h1]
    dsimp only
    rw [hneg, ← sub_eq_add_neg]
  have hdiff : moment g (fun x => g x - tagStep g x) -
      moment (tagStep g) (fun x => tagStep g x - tagStep (tagStep g) x) =
      moment h (fun x => h x + tagStep h x) := by
    have h_gg : moment (tagStep g) (tagStep g) = moment g (tagStep (tagStep g)) :=
      moment_tagStep_symm hn g (tagStep g)
    have h_gPg : moment (tagStep g) g = moment g (tagStep g) :=
      moment_tagStep_symm hn g g
    have h_expand1 : moment h (fun x => h x + tagStep h x) =
        moment g g - moment g (tagStep (tagStep g)) - moment (tagStep g) g +
          moment (tagStep g) (tagStep (tagStep g)) := by
      unfold moment avg
      simp_rw [htag_h]
      simp only [h]
      have hsum : ∀ x : TaggedState n,
          (g x - tagStep g x) * (g x - tagStep g x + (tagStep g x - tagStep (tagStep g) x)) =
            g x * g x - g x * tagStep (tagStep g) x - tagStep g x * g x +
              tagStep g x * tagStep (tagStep g) x := fun x => by ring
      simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have h_expand2 : moment g (fun x => g x - tagStep g x) = moment g g - moment g (tagStep g) := by
      unfold moment avg
      simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]
    have h_expand3 : moment (tagStep g) (fun x => tagStep g x - tagStep (tagStep g) x) =
        moment (tagStep g) (tagStep g) - moment (tagStep g) (tagStep (tagStep g)) := by
      unfold moment avg
      simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]
    rw [h_expand1, h_expand2, h_expand3, h_gg, h_gPg]
    ring
  linarith

private lemma overlap_parity_bound {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    overlap n (2 * (t / 2)) - overlap n t ≤
      (n : ℝ) * moment (matched (n := n)) (fun x => matched x - tagStep matched x) := by
  have hdir_nonneg : 0 ≤ moment (matched (n := n)) (fun x => matched x - tagStep matched x) := by
    rw [moment_sub_tagStep_eq hn]
    refine div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_)) (moveCount_pos hn).le
    unfold avg
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  rcases Nat.even_or_odd t with ⟨s, hs⟩ | ⟨s, hs⟩
  · have heq : 2 * (t / 2) = t := by omega
    rw [heq, sub_self]
    exact mul_nonneg (Nat.cast_nonneg n) hdir_nonneg
  · have hdiv : 2 * (t / 2) = 2 * s := by omega
    have ht_eq : t = 2 * s + 1 := by omega
    rw [hdiv, ht_eq]
    unfold overlap
    have hiter_dir : ∀ k : ℕ,
        moment ((tagStep^[k]) (matched (n := n)))
          (fun x => (tagStep^[k]) matched x - tagStep ((tagStep^[k]) matched) x) ≤
        moment (matched (n := n)) (fun x => matched x - tagStep matched x) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        exact (dirichlet_tagStep_antitone hn _).trans ih
    have hsym_diff : moment (matched (n := n)) ((tagStep^[2 * s]) matched) -
        moment (matched (n := n)) ((tagStep^[2 * s + 1]) matched) =
        moment ((tagStep^[s]) (matched (n := n)))
          (fun x => (tagStep^[s]) matched x - tagStep ((tagStep^[s]) matched) x) := by
      have h1 : moment ((tagStep^[s]) (matched (n := n))) ((tagStep^[s]) matched) =
          moment (matched (n := n)) ((tagStep^[2 * s]) matched) := by
        rw [moment_tagStep_iter_symm hn s, ← Function.iterate_add_apply, show s + s = 2 * s by omega]
      have h2 : moment ((tagStep^[s]) (matched (n := n))) (tagStep ((tagStep^[s]) matched)) =
          moment (matched (n := n)) ((tagStep^[2 * s + 1]) matched) := by
        have hsucc : tagStep ((tagStep^[s]) (matched (n := n))) = (tagStep^[s + 1]) matched :=
          (Function.iterate_succ_apply' tagStep s matched).symm
        rw [hsucc, moment_tagStep_iter_symm hn s, ← Function.iterate_add_apply,
          show s + (s + 1) = 2 * s + 1 by omega]
      have hsub : moment ((tagStep^[s]) (matched (n := n)))
          (fun x => (tagStep^[s]) matched x - tagStep ((tagStep^[s]) matched) x) =
          moment ((tagStep^[s]) (matched (n := n))) ((tagStep^[s]) matched) -
          moment ((tagStep^[s]) (matched (n := n))) (tagStep ((tagStep^[s]) matched)) := by
        unfold moment avg
        simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]
      rw [hsub, h1, h2]
    change (n : ℝ) * moment matched ((tagStep^[2 * s]) matched) -
      (n : ℝ) * moment matched ((tagStep^[2 * s + 1]) matched) ≤ _
    rw [← mul_sub, hsym_diff]
    exact mul_le_mul_of_nonneg_left (hiter_dir s) (Nat.cast_nonneg n)

-- Section 2: Single tagged rank evolution

private def rankInd {n : ℕ} (i j r₀ : Fin n) (x : Profile n) : ℝ :=
  if x.1 i j = r₀ then 1 else 0

private lemma step_rankInd {n : ℕ} (hn : 2 ≤ n) (i j r₀ : Fin n) (x : Profile n) :
    step (rankInd i j r₀) x =
      (1 / (n : ℝ)) + (1 - 1 / relaxation n) * (rankInd i j r₀ x - 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmc_eq : moveCount n = 2 * (n : ℝ) * relaxation n := by
    unfold moveCount relaxation; ring
  unfold step
  let hitMoves : Finset (Move n) :=
    Finset.univ.filter fun m : Move n => m.1.1 = true ∧ m.1.2 = i
  have hsum_hit : ∑ m : Move n, (rankInd i j r₀ (swapAt x m) - rankInd i j r₀ x) =
      ∑ p : Fin n × Fin n,
        (rankInd i j r₀ (swapAt x ((true, i), p)) - rankInd i j r₀ x) := by
    have hsub : ∑ m : Move n, (rankInd i j r₀ (swapAt x m) - rankInd i j r₀ x) =
        ∑ m ∈ hitMoves, (rankInd i j r₀ (swapAt x m) - rankInd i j r₀ x) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
      rcases m with ⟨⟨b, u⟩, ⟨a, c⟩⟩
      cases b
      · simp [swapAt, rankInd]
      · have hui : u ≠ i := by
          simp only [hitMoves, Finset.mem_filter, Finset.mem_univ, true_and, true_and] at hm
          exact hm
        simp [swapAt, rankInd, Function.update_of_ne hui.symm]
    rw [hsub]
    refine Finset.sum_bij (fun m _ => m.2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro m₁ hm₁ m₂ hm₂ h
      rcases Finset.mem_filter.mp hm₁ with ⟨_, hb₁, hi₁⟩
      rcases Finset.mem_filter.mp hm₂ with ⟨_, hb₂, hi₂⟩
      rcases m₁ with ⟨⟨b₁, u₁⟩, p₁⟩
      rcases m₂ with ⟨⟨b₂, u₂⟩, p₂⟩
      dsimp only at hb₁ hi₁ hb₂ hi₂ h
      subst hb₁; subst hi₁; subst hb₂; subst hi₂; subst h; rfl
    · intro p _
      exact ⟨((true, i), p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨_, hb, hi⟩
      rcases m with ⟨⟨b, u⟩, p⟩
      dsimp only at hb hi
      subst hb; subst hi; rfl
  rw [hsum_hit]
  have hswap_rank : ∀ p : Fin n × Fin n,
      (swapAt x ((true, i), p)).1 i j = Equiv.swap p.1 p.2 (x.1 i j) := by
    intro p; simp [swapAt]
  by_cases hr : x.1 i j = r₀
  · have hterm : ∀ p : Fin n × Fin n,
        rankInd i j r₀ (swapAt x ((true, i), p)) - rankInd i j r₀ x =
          if (p.1 = r₀ ∧ p.2 ≠ r₀) ∨ (p.1 ≠ r₀ ∧ p.2 = r₀) then (-1 : ℝ) else 0 := by
      rintro ⟨a, b⟩
      simp only [rankInd, hswap_rank (a, b), hr, ↓reduceIte]
      by_cases h1 : a = r₀
      · subst h1
        by_cases h2 : b = a
        · subst h2; simp
        · simp [h2, Equiv.swap_apply_left]
      · by_cases h2 : b = r₀
        · subst h2; simp [h1, Equiv.swap_apply_right]
        · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_p : ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p => (p.1 = r₀ ∧ p.2 ≠ r₀) ∨ (p.1 ≠ r₀ ∧ p.2 = r₀)).card = 2 * (n - 1) := by
      let S1 := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 = r₀ ∧ p.2 ≠ r₀
      let S2 := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ r₀ ∧ p.2 = r₀
      have hun : ((Finset.univ : Finset (Fin n × Fin n)).filter
          fun p => (p.1 = r₀ ∧ p.2 ≠ r₀) ∨ (p.1 ≠ r₀ ∧ p.2 = r₀)) = S1 ∪ S2 := by
        ext p; simp [S1, S2]
      have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun p _ h1 h2 => h2.1 h1.1
      have hc1 : S1.card = n - 1 := by
        have hbij : (Finset.univ.erase r₀ : Finset (Fin n)).card = S1.card := by
          refine Finset.card_bij (fun q _ => (r₀, q)) ?_ ?_ ?_
          · intro q hq; simp [S1, Finset.ne_of_mem_erase hq]
          · intro q₁ _ q₂ _ h; exact (Prod.mk.inj h).2
          · intro p hp
            rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
            exact ⟨p.2, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩, Prod.ext h1.symm rfl⟩
        rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
      have hc2 : S2.card = n - 1 := by
        have hbij : (Finset.univ.erase r₀ : Finset (Fin n)).card = S2.card := by
          refine Finset.card_bij (fun q _ => (q, r₀)) ?_ ?_ ?_
          · intro q hq; simp [S2, Finset.ne_of_mem_erase hq]
          · intro q₁ _ q₂ _ h; exact (Prod.mk.inj h).1
          · intro p hp
            rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
            exact ⟨p.1, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, Prod.ext rfl h2.symm⟩
        rw [← hbij, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
      rw [hun, Finset.card_union_of_disjoint hdisj, hc1, hc2]; omega
    rw [hcard_p]
    have hcast : ((2 * (n - 1) : ℕ) : ℝ) = 2 * ((n : ℝ) - 1) := by
      have : 1 ≤ n := by omega
      rw [Nat.cast_mul, Nat.cast_sub this]; push_cast; ring
    rw [hcast, rankInd, if_pos hr, moveCount, relaxation]
    field_simp [hn_pos.ne', hnm1_pos.ne']
    ring
  · have hterm : ∀ p : Fin n × Fin n,
        rankInd i j r₀ (swapAt x ((true, i), p)) - rankInd i j r₀ x =
          if (p.1 = x.1 i j ∧ p.2 = r₀) ∨ (p.1 = r₀ ∧ p.2 = x.1 i j) then (1 : ℝ) else 0 := by
      rintro ⟨a, b⟩
      simp only [rankInd, hswap_rank (a, b), hr, ↓reduceIte, sub_zero]
      by_cases h1 : a = x.1 i j
      · by_cases h2 : b = r₀
        · subst h1; subst h2; simp [Equiv.swap_apply_left]
        · subst h1; simp [h2, hr, Equiv.swap_apply_left]
      · by_cases h2 : b = x.1 i j
        · by_cases h3 : a = r₀
          · subst h2; subst h3; simp [Equiv.swap_apply_right]
          · subst h2; simp [h3, hr, Equiv.swap_apply_right]
        · simp [h1, h2, hr, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard_p : ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun p => (p.1 = x.1 i j ∧ p.2 = r₀) ∨ (p.1 = r₀ ∧ p.2 = x.1 i j)).card = 2 := by
      have heq : ((Finset.univ : Finset (Fin n × Fin n)).filter
          fun p => (p.1 = x.1 i j ∧ p.2 = r₀) ∨ (p.1 = r₀ ∧ p.2 = x.1 i j)) =
          {(x.1 i j, r₀), (r₀, x.1 i j)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.ext_iff]
      have hne : (x.1 i j, r₀) ≠ (r₀, x.1 i j) := fun h => hr (Prod.mk.inj h).1
      rw [heq, Finset.card_pair hne]
    rw [hcard_p, rankInd, if_neg hr, moveCount, relaxation]
    push_cast
    field_simp [hn_pos.ne', hnm1_pos.ne']
    ring

private lemma step_iter_rankInd {n : ℕ} (hn : 2 ≤ n) (i j r₀ : Fin n) (t : ℕ) (x : Profile n) :
    (step^[t]) (rankInd i j r₀) x =
      (1 / (n : ℝ)) + (1 - 1 / relaxation n) ^ t * (rankInd i j r₀ x - 1 / (n : ℝ)) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    simp only [Function.iterate_succ_apply']
    have hfun : (step^[t]) (rankInd i j r₀) =
        fun y => (1 / (n : ℝ)) + (1 - 1 / relaxation n) ^ t * (rankInd i j r₀ y - 1 / (n : ℝ)) :=
      funext ih
    rw [hfun, step_add hn, step_const hn, step_smul hn]
    dsimp only
    have hsub : step (fun y => rankInd i j r₀ y - 1 / (n : ℝ)) x =
        step (rankInd i j r₀) x - 1 / (n : ℝ) := by
      have heq : (fun y => rankInd i j r₀ y - 1 / (n : ℝ)) = fun y => rankInd i j r₀ y + (-1 / (n : ℝ)) := by
        ext y; ring
      rw [heq, step_add hn, step_const hn]; ring
    rw [hsub, step_rankInd hn i j r₀ x]
    ring

private def smallRank {n : ℕ} (M : ℕ) (i j : Fin n) (x : Profile n) : ℝ :=
  if (x.1 i j).1 < M then 1 else 0

private lemma step_iter_smallRank_le {n : ℕ} (hn : 2 ≤ n) (M : ℕ) (i j : Fin n) (t : ℕ)
    (x : Profile n) :
    (step^[t]) (smallRank M i j) x ≤ (M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t := by
  let Rset : Finset (Fin n) := Finset.univ.filter fun r₀ : Fin n => r₀.1 < M
  have hdecomp : smallRank M i j = fun y => ∑ r₀ ∈ Rset, rankInd i j r₀ y := by
    ext y
    simp only [smallRank, rankInd, Rset]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hdecomp, step_iter_sum hn Rset t]
  simp_rw [step_iter_rankInd hn i j _ t x]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcard_R : Rset.card ≤ M := by
    have hsub : Rset.image Fin.val ⊆ Finset.range M := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨r₀, hr₀, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hr₀).2
    calc Rset.card = (Rset.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ (Finset.range M).card := Finset.card_le_card hsub
      _ = M := Finset.card_range M
  have h1 : ∑ _r₀ ∈ Rset, (1 / (n : ℝ)) ≤ (M : ℝ) / (n : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_R) (Nat.cast_nonneg n)
  have h2 : ∑ r₀ ∈ Rset, (rankInd i j r₀ x - 1 / (n : ℝ)) ≤ 1 := by
    have hle : ∑ r₀ ∈ Rset, (rankInd i j r₀ x - 1 / (n : ℝ)) ≤ ∑ r₀ ∈ Rset, rankInd i j r₀ x :=
      Finset.sum_le_sum fun _ _ => sub_le_self _ (by positivity)
    have hsum1 : ∑ r₀ ∈ Rset, rankInd i j r₀ x = smallRank M i j x :=
      (congrFun hdecomp x).symm
    have hsm : smallRank M i j x ≤ 1 := by
      simp only [smallRank]; split_ifs <;> norm_num
    linarith
  have hlam_nn : 0 ≤ 1 - 1 / relaxation n := by
    have hrel : (2 : ℝ) ≤ relaxation n := by
      unfold relaxation
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    have : 1 / relaxation n ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith
  have hpow_le : (1 - 1 / relaxation n) ^ t * (∑ r₀ ∈ Rset, (rankInd i j r₀ x - 1 / (n : ℝ))) ≤
      (1 - 1 / relaxation n) ^ t := by
    calc (1 - 1 / relaxation n) ^ t * (∑ r₀ ∈ Rset, (rankInd i j r₀ x - 1 / (n : ℝ)))
        ≤ (1 - 1 / relaxation n) ^ t * 1 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hlam_nn t)
      _ = (1 - 1 / relaxation n) ^ t := mul_one _
  linarith

private noncomputable def totalProposals {n : ℕ} (p : Profile n) : ℝ :=
  ∑ i : Fin n, ((p.1 i (partner p i)).1 + 1 : ℝ)

private lemma overlap_upper_master {n : ℕ} (hn : 2 ≤ n) (M : ℕ) (hM : 1 ≤ M) (t : ℕ) :
    overlap n t ≤ (1 - 1 / relaxation n) ^ t + (M : ℝ) / (n : ℝ) +
      avg (totalProposals (n := n)) / ((n : ℝ) * (M : ℝ)) := by
  let gSmall : TaggedState n → ℝ := fun x => smallRank M x.1.1 x.1.2 x.2
  let gLarge : TaggedState n → ℝ := fun x =>
    if M ≤ (x.2.1 x.1.1 x.1.2).1 ∧ partner x.2 x.1.1 = x.1.2 then 1 else 0
  have hpoint : ∀ x : TaggedState n, matched x ≤ gSmall x + gLarge x := by
    intro x
    simp only [matched, gSmall, smallRank, gLarge]
    by_cases hlt : (x.2.1 x.1.1 x.1.2).1 < M
    · split_ifs <;> linarith
    · have hge : M ≤ (x.2.1 x.1.1 x.1.2).1 := by omega
      by_cases hm : partner x.2 x.1.1 = x.1.2
      · simp [hlt, hge, hm]
      · simp [hlt, hm]
  have hmatched_nn : ∀ x : TaggedState n, 0 ≤ matched x := fun x => by
    simp only [matched]; split_ifs <;> norm_num
  have hmatched_le1 : ∀ x : TaggedState n, matched x ≤ 1 := fun x => by
    simp only [matched]; split_ifs <;> norm_num
  have hstep_le : ∀ x : TaggedState n,
      (tagStep^[t]) matched x ≤ (tagStep^[t]) gSmall x + (tagStep^[t]) gLarge x := by
    intro x
    rw [← congrFun (tagStep_iter_add hn t gSmall gLarge) x]
    exact tagStep_iter_mono hn t hpoint x
  have hsplit : overlap n t ≤ (n : ℝ) * moment matched ((tagStep^[t]) gSmall) +
      (n : ℝ) * moment matched ((tagStep^[t]) gLarge) := by
    unfold overlap moment avg
    rw [← mul_add, ← add_div, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)) (Nat.cast_nonneg n)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hstep_le x) (hmatched_nn x)
  have havg_matched : (n : ℝ) * avg (matched (n := n)) = 1 := by
    unfold avg
    have hcard : (Fintype.card (TaggedState n) : ℝ) = (n : ℝ) * (n : ℝ) * (Fintype.card (Profile n) : ℝ) := by
      simp [TaggedState, Fintype.card_prod, Fintype.card_fin, mul_assoc]
    have hsum : ∑ x : TaggedState n, matched x = (n : ℝ) * (Fintype.card (Profile n) : ℝ) := by
      have h1 : ∑ x : TaggedState n, matched x =
          ∑ p : Profile n, ∑ i : Fin n, ∑ j : Fin n, if partner p i = j then (1 : ℝ) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Fintype.sum_prod_type]
        rfl
      rw [h1]
      simp [Finset.sum_ite_eq, mul_comm]
    rw [hsum, hcard]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hp_ne : (Fintype.card (Profile n) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := Profile n)).ne'
    field_simp [hn_ne, hp_ne]
  have hterm1 : (n : ℝ) * moment matched ((tagStep^[t]) gSmall) ≤
      (M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t := by
    have hbound : ∀ x : TaggedState n, (tagStep^[t]) gSmall x ≤
        (M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t := by
      intro x
      rw [tagStep_iter_eq_step_iter t gSmall x]
      exact step_iter_smallRank_le hn M x.1.1 x.1.2 t x.2
    have hmom : moment matched ((tagStep^[t]) gSmall) ≤
        ((M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t) * avg (matched (n := n)) := by
      unfold moment avg
      rw [← mul_div_assoc, Finset.mul_sum]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
      rw [mul_comm _ (matched x)]
      exact mul_le_mul_of_nonneg_left (hbound x) (hmatched_nn x)
    calc (n : ℝ) * moment matched ((tagStep^[t]) gSmall)
        ≤ (n : ℝ) * (((M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t) * avg (matched (n := n))) :=
          mul_le_mul_of_nonneg_left hmom (Nat.cast_nonneg n)
      _ = ((M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t) * ((n : ℝ) * avg (matched (n := n))) := by ring
      _ = (M : ℝ) / (n : ℝ) + (1 - 1 / relaxation n) ^ t := by rw [havg_matched, mul_one]
  have hterm2 : (n : ℝ) * moment matched ((tagStep^[t]) gLarge) ≤
      avg (totalProposals (n := n)) / ((n : ℝ) * (M : ℝ)) := by
    have hgL_nn : ∀ x : TaggedState n, 0 ≤ gLarge x := fun x => by
      simp only [gLarge]; split_ifs <;> norm_num
    have hstep_gL_nn : ∀ x : TaggedState n, 0 ≤ (tagStep^[t]) gLarge x := by
      intro x
      have h0 : ∀ k, (tagStep^[k]) (fun _ : TaggedState n => (0 : ℝ)) = fun _ => 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [Function.iterate_succ_apply]
          have hzero : tagStep (fun _ : TaggedState n => (0 : ℝ)) = fun _ => 0 := by
            ext y; rw [tagStep_eq_avg_distinct hn]; simp
          rw [hzero, ihk]
      have := tagStep_iter_mono hn t hgL_nn x
      rwa [congrFun (h0 t) x] at this
    have hmom_le : moment matched ((tagStep^[t]) gLarge) ≤ avg gLarge := by
      rw [← avg_tagStep_iter hn t gLarge]
      unfold moment avg
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) (Nat.cast_nonneg _)
      calc matched x * (tagStep^[t]) gLarge x
          ≤ 1 * (tagStep^[t]) gLarge x := mul_le_mul_of_nonneg_right (hmatched_le1 x) (hstep_gL_nn x)
        _ = (tagStep^[t]) gLarge x := one_mul _
    have havg_gL : (n : ℝ) * avg gLarge ≤ avg (totalProposals (n := n)) / ((n : ℝ) * (M : ℝ)) := by
      unfold avg
      have hcard : (Fintype.card (TaggedState n) : ℝ) = (n : ℝ) * (n : ℝ) * (Fintype.card (Profile n) : ℝ) := by
        simp [TaggedState, Fintype.card_prod, Fintype.card_fin, mul_assoc]
      have hsum : ∑ x : TaggedState n, gLarge x =
          ∑ p : Profile n, ∑ i : Fin n, if M ≤ (p.1 i (partner p i)).1 then (1 : ℝ) else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : ∑ j : Fin n, gLarge ((i, j), p) =
            if M ≤ (p.1 i (partner p i)).1 then (1 : ℝ) else 0 := by
          rw [Finset.sum_eq_single (partner p i)]
          · simp [gLarge]
          · intro j _ hj; simp [gLarge, Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact hinner
      have hmarkov : ∑ p : Profile n, ∑ i : Fin n, (if M ≤ (p.1 i (partner p i)).1 then (1 : ℝ) else 0) ≤
          (∑ p : Profile n, totalProposals p) / (M : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun p _ => ?_
        unfold totalProposals
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i _ => ?_
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        split_ifs with hge
        · rw [le_div_iff₀ hM_pos, one_mul]
          have : (M : ℝ) ≤ ((p.1 i (partner p i)).1 : ℝ) := by exact_mod_cast hge
          linarith
        · positivity
      rw [hsum, hcard]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hp_pos : (0 : ℝ) < (Fintype.card (Profile n) : ℝ) := by
        exact_mod_cast (Fintype.card_pos (α := Profile n))
      calc (n : ℝ) * ((∑ p : Profile n, ∑ i : Fin n, if M ≤ (p.1 i (partner p i)).1 then (1 : ℝ) else 0) /
              ((n : ℝ) * (n : ℝ) * (Fintype.card (Profile n) : ℝ)))
          ≤ (n : ℝ) * (((∑ p : Profile n, totalProposals p) / (M : ℝ)) /
              ((n : ℝ) * (n : ℝ) * (Fintype.card (Profile n) : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hmarkov (by positivity)) hn_pos.le
        _ = ((∑ p : Profile n, totalProposals p) / (Fintype.card (Profile n) : ℝ)) / ((n : ℝ) * (M : ℝ)) := by
            field_simp [hn_pos.ne', hM_pos.ne', hp_pos.ne']
    exact (mul_le_mul_of_nonneg_left hmom_le (Nat.cast_nonneg n)).trans havg_gL
  linarith

-- Section 3: Deterministic McVitie–Wilson Gale–Shapley, transcript stability, and Coupon Collector

private def isMatched {n : ℕ} (engaged : Fin n → Option (Fin n)) (i : Fin n) : Prop :=
  ∃ j : Fin n, engaged j = some i

private structure GSState (n : ℕ) where
  hist : Fin n → List (Fin n)
  engaged : Fin n → Option (Fin n)

private def compatOne {n : ℕ} (L : List (Fin n)) (π : Matching n) : Prop :=
  ∀ (r : ℕ) (hr : r < L.length) (hrn : r < n), π.symm ⟨r, hrn⟩ = L[r]'hr

private noncomputable def compat {n : ℕ} (hist : Fin n → List (Fin n)) : Finset (Fin n → Matching n) := by
  classical
  exact Finset.univ.filter fun W => ∀ i : Fin n, compatOne (hist i) (W i)

private def validGS {n : ℕ} (M : Fin n → Matching n) (st : GSState n) : Prop :=
  (∀ i, (st.hist i).Nodup) ∧
  (∀ i, (st.hist i).length ≤ n) ∧
  (∀ j i, st.engaged j = some i →
    ∃ hpos : 0 < (st.hist i).length, (st.hist i)[(st.hist i).length - 1]'(by omega) = j) ∧
  (∀ j₁ j₂ i, st.engaged j₁ = some i → st.engaged j₂ = some i → j₁ = j₂) ∧
  (∀ i j, j ∈ st.hist i → ∃ i', st.engaged j = some i' ∧ M j i' ≤ M j i)

private lemma validGS_unmatched_lt {n : ℕ} {M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) {i : Fin n} (hi : ¬ isMatched st.engaged i) :
    (st.hist i).length < n := by
  rcases hv with ⟨hnodup, hlen, -, hinj, hprop⟩
  by_contra hge
  have heq : (st.hist i).length = n := le_antisymm (hlen i) (by omega)
  have hall_mem : ∀ j : Fin n, j ∈ st.hist i := by
    have hcard : (st.hist i).toFinset.card = n := by
      rw [List.toFinset_card_of_nodup (hnodup i), heq]
    have htop : (st.hist i).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rwa [Fintype.card_fin])
    intro j
    exact List.mem_toFinset.mp (htop ▸ Finset.mem_univ j)
  have hall_eng : ∀ j : Fin n, ∃ i', st.engaged j = some i' := fun j =>
    let ⟨i', h1, _⟩ := hprop i j (hall_mem j); ⟨i', h1⟩
  let f : Fin n → Fin n := fun j => (hall_eng j).choose
  have hf_eq : ∀ j, st.engaged j = some (f j) := fun j => (hall_eng j).choose_spec
  have hf_inj : Function.Injective f := fun j₁ j₂ h => hinj j₁ j₂ (f j₁) (hf_eq j₁) (h ▸ hf_eq j₂)
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  obtain ⟨j, hj⟩ := hf_surj i
  exact hi ⟨j, by rw [hf_eq j, hj]⟩

private noncomputable def firstUnmatched {n : ℕ} (engaged : Fin n → Option (Fin n)) : Option (Fin n) := by
  classical
  let U : Finset (Fin n) := Finset.univ.filter fun i => ¬ isMatched engaged i
  exact if h : U.Nonempty then some (U.min' h) else none

private lemma firstUnmatched_none_iff {n : ℕ} (engaged : Fin n → Option (Fin n)) :
    firstUnmatched engaged = none ↔ ∀ i : Fin n, isMatched engaged i := by
  classical
  unfold firstUnmatched
  dsimp only
  split_ifs with h
  · simp only [false_iff]
    rcases h with ⟨i, hi⟩
    push Not
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  · simp only [true_iff]
    intro i
    by_contra hnot
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩⟩

private lemma firstUnmatched_some_not_matched {n : ℕ} {engaged : Fin n → Option (Fin n)} {i : Fin n}
    (h : firstUnmatched engaged = some i) : ¬ isMatched engaged i := by
  classical
  unfold firstUnmatched at h
  dsimp only at h
  split_ifs at h with hne
  have heq : Finset.min' _ hne = i := Option.some.inj h
  have hmem := Finset.min'_mem _ hne
  rw [heq] at hmem
  exact (Finset.mem_filter.mp hmem).2

private def gsNextState {n : ℕ} (M : Fin n → Matching n) (st : GSState n) (i j : Fin n) : GSState n :=
  let hist' := Function.update st.hist i (st.hist i ++ [j])
  let engaged' := match st.engaged j with
    | none => Function.update st.engaged j (some i)
    | some i' => if M j i < M j i' then Function.update st.engaged j (some i) else st.engaged
  ⟨hist', engaged'⟩

private lemma validGS_next {n : ℕ} {M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) {i j : Fin n} (hi : ¬ isMatched st.engaged i) (hj : j ∉ st.hist i) :
    validGS M (gsNextState M st i j) := by
  have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
  rcases hv with ⟨hnodup, hlen, hlast, hinj, hprop⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    dsimp only [gsNextState]
    by_cases hui : u = i
    · subst hui
      rw [Function.update_self, List.nodup_append]
      exact ⟨hnodup u, List.nodup_singleton j, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hj (h ▸ ha)⟩
    · simp [Function.update_of_ne hui, hnodup u]
  · intro u
    dsimp only [gsNextState]
    by_cases hui : u = i
    · subst hui; simp; omega
    · simp [Function.update_of_ne hui, hlen u]
  · intro m u hmu
    dsimp only [gsNextState] at hmu ⊢
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hmu
      dsimp only at hmu
      by_cases hmj : m = j
      · subst hmj
        simp only [Function.update_self, Option.some.injEq] at hmu
        subst hmu
        refine ⟨by simp, ?_⟩
        simp
      · rw [Function.update_of_ne hmj] at hmu
        have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
        obtain ⟨hpos, hl⟩ := hlast m u hmu
        exact ⟨by simpa [Function.update_of_ne hui] using hpos,
          by simpa [Function.update_of_ne hui] using hl⟩
    | some i' =>
      rw [hcur] at hmu
      dsimp only at hmu
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hmu
        by_cases hmj : m = j
        · subst hmj
          simp only [Function.update_self, Option.some.injEq] at hmu
          subst hmu
          refine ⟨by simp, ?_⟩
          simp
        · rw [Function.update_of_ne hmj] at hmu
          have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
          obtain ⟨hpos, hl⟩ := hlast m u hmu
          exact ⟨by simpa [Function.update_of_ne hui] using hpos,
            by simpa [Function.update_of_ne hui] using hl⟩
      · rw [if_neg hpref] at hmu
        have hui : u ≠ i := fun h => hi ⟨m, h ▸ hmu⟩
        obtain ⟨hpos, hl⟩ := hlast m u hmu
        exact ⟨by simpa [Function.update_of_ne hui] using hpos,
          by simpa [Function.update_of_ne hui] using hl⟩
  · intro m₁ m₂ u hm₁ hm₂
    dsimp only [gsNextState] at hm₁ hm₂
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hm₁ hm₂
      dsimp only at hm₁ hm₂
      by_cases h1 : m₁ = j <;> by_cases h2 : m₂ = j
      · exact h1.trans h2.symm
      · subst h1; simp only [Function.update_self, Option.some.injEq] at hm₁
        rw [Function.update_of_ne h2] at hm₂
        exact absurd ⟨m₂, hm₁ ▸ hm₂⟩ hi
      · subst h2; simp only [Function.update_self, Option.some.injEq] at hm₂
        rw [Function.update_of_ne h1] at hm₁
        exact absurd ⟨m₁, hm₂ ▸ hm₁⟩ hi
      · rw [Function.update_of_ne h1] at hm₁
        rw [Function.update_of_ne h2] at hm₂
        exact hinj m₁ m₂ u hm₁ hm₂
    | some i' =>
      rw [hcur] at hm₁ hm₂
      dsimp only at hm₁ hm₂
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hm₁ hm₂
        by_cases h1 : m₁ = j <;> by_cases h2 : m₂ = j
        · exact h1.trans h2.symm
        · subst h1; simp only [Function.update_self, Option.some.injEq] at hm₁
          rw [Function.update_of_ne h2] at hm₂
          exact absurd ⟨m₂, hm₁ ▸ hm₂⟩ hi
        · subst h2; simp only [Function.update_self, Option.some.injEq] at hm₂
          rw [Function.update_of_ne h1] at hm₁
          exact absurd ⟨m₁, hm₂ ▸ hm₁⟩ hi
        · rw [Function.update_of_ne h1] at hm₁
          rw [Function.update_of_ne h2] at hm₂
          exact hinj m₁ m₂ u hm₁ hm₂
      · rw [if_neg hpref] at hm₁ hm₂
        exact hinj m₁ m₂ u hm₁ hm₂
  · intro u m hum
    dsimp only [gsNextState] at hum ⊢
    by_cases hmj : m = j
    · subst hmj
      cases hcur : st.engaged m with
      | none =>
        have hui : u = i := by
          by_contra hne
          rw [Function.update_of_ne hne] at hum
          obtain ⟨i', hi', -⟩ := hprop u m hum
          rw [hcur] at hi'; simp at hi'
        subst hui
        exact ⟨u, by simp, le_rfl⟩
      | some i' =>
        dsimp only
        by_cases hpref : M m i < M m i'
        · rw [if_pos hpref]
          refine ⟨i, by simp, ?_⟩
          by_cases hui : u = i
          · subst hui; exact le_rfl
          · rw [Function.update_of_ne hui] at hum
            obtain ⟨i'', hi'', hle⟩ := hprop u m hum
            rw [hcur] at hi''; cases hi''
            exact le_trans hpref.le hle
        · rw [if_neg hpref]
          refine ⟨i', hcur, ?_⟩
          by_cases hui : u = i
          · subst hui; exact le_of_not_gt hpref
          · rw [Function.update_of_ne hui] at hum
            obtain ⟨i'', hi'', hle⟩ := hprop u m hum
            rw [hcur] at hi''; cases hi''
            exact hle
    · have hum' : m ∈ st.hist u := by
        by_cases hui : u = i
        · subst hui
          simp only [Function.update_self, List.mem_append, List.mem_singleton] at hum
          exact hum.resolve_right hmj
        · rwa [Function.update_of_ne hui] at hum
      obtain ⟨i', hi', hle⟩ := hprop u m hum'
      refine ⟨i', ?_, hle⟩
      cases hcur : st.engaged j with
      | none => simp [Function.update_of_ne hmj, hi']
      | some i'' =>
        by_cases hpref : M j i < M j i''
        · simp [hpref, Function.update_of_ne hmj, hi']
        · simp [hpref, hi']

private def noStableReject {n : ℕ} (W M : Fin n → Matching n) (st : GSState n) : Prop :=
  ∀ m' : Matching n, stable (W, M) m' → ∀ i j : Fin n,
    j ∈ st.hist i → st.engaged j ≠ some i → m' i ≠ j

private lemma noStableReject_next {n : ℕ} {W M : Fin n → Matching n} {st : GSState n}
    (hv : validGS M st) (hcomp : ∀ u, compatOne (st.hist u) (W u))
    (hnr : noStableReject W M st) {i : Fin n} (hi : ¬ isMatched st.engaged i)
    (hlt : (st.hist i).length < n) :
    let j := (W i).symm ⟨(st.hist i).length, hlt⟩
    noStableReject W M (gsNextState M st i j) := by
  intro j m' hm' u m hum hnot_eng hm'_eq
  have hj_not : j ∉ st.hist i := by
    intro hmem
    obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hmem
    have h1 := hcomp i r hr (lt_trans hr hlt)
    have h2 : (W i).symm ⟨r, lt_trans hr hlt⟩ = (W i).symm ⟨(st.hist i).length, hlt⟩ :=
      h1.trans heq
    have h3 := congrArg Fin.val ((W i).symm.injective h2)
    dsimp only at h3
    omega
  -- Helper: if u' is engaged to j, then u' prefers j over any later proposals, and every j' better than j for u' was already proposed
  have hprefer_better : ∀ (v : Fin n) (a : Fin n),
      W v a < W v j → v = i → a ∈ st.hist i := by
    intro v a hwa hvi
    subst hvi
    have hrank : (W v a).1 < (st.hist v).length := by
      have : W v j = ⟨(st.hist v).length, hlt⟩ := (W v).apply_symm_apply _
      rw [this] at hwa
      exact hwa
    have h1 := hcomp v (W v a).1 hrank (W v a).2
    have h2 : (W v).symm ⟨(W v a).1, (W v a).2⟩ = a := by
      simp
    rw [h2] at h1
    rw [h1]
    exact List.getElem_mem hrank
  have hprefer_eng : ∀ (v : Fin n) (a : Fin n), st.engaged j = some v →
      W v a < W v j → a ∈ st.hist v := by
    intro v a hv_eng hwa
    obtain ⟨hpos, hlast⟩ := hv.2.2.1 j v hv_eng
    have hlen_v := hv.2.1 v
    have h1 := hcomp v ((st.hist v).length - 1) (by omega) (by omega)
    rw [hlast] at h1
    have hrank_j : (W v j).1 = (st.hist v).length - 1 := by
      have := congrArg (W v) h1
      rw [(W v).apply_symm_apply] at this
      exact congrArg Fin.val this.symm
    have hrank_a : (W v a).1 < (st.hist v).length := by
      have : (W v a).1 < (W v j).1 := hwa
      omega
    have h2 := hcomp v (W v a).1 hrank_a (W v a).2
    have h3 : (W v).symm ⟨(W v a).1, (W v a).2⟩ = a := by
      simp
    rw [h3] at h2
    rw [h2]
    exact List.getElem_mem hrank_a
  -- Check if (u, m) is newly rejected at this step
  dsimp only [gsNextState] at hum hnot_eng
  by_cases hmj : m = j
  · subst hmj
    cases hcur : st.engaged j with
    | none =>
      rw [hcur] at hnot_eng
      dsimp only at hnot_eng
      have hui : u ≠ i := fun h => hnot_eng (by simp [h])
      rw [Function.update_of_ne hui] at hum
      obtain ⟨i', hi', -⟩ := hv.2.2.2.2 u j hum
      rw [hcur] at hi'; simp at hi'
    | some i' =>
      rw [hcur] at hnot_eng
      dsimp only at hnot_eng
      by_cases hpref : M j i < M j i'
      · rw [if_pos hpref] at hnot_eng
        have hui : u ≠ i := fun h => hnot_eng (by simp [h])
        rw [Function.update_of_ne hui] at hum
        by_cases hui' : u = i'
        · subst hui'
          have hm'_i_gt : W i j < W i (m' i) → False := by
            intro hlt_wi
            have hsym : m'.symm j = u := by rw [← hm'_eq, m'.symm_apply_apply]
            exact hm' i j ⟨hlt_wi, by rw [hsym]; exact hpref⟩
          have hm'_i_ne : m' i ≠ j := fun h => hui (m'.injective (h.trans hm'_eq.symm)).symm
          have hlt_im : W i (m' i) < W i j :=
            lt_of_le_of_ne (le_of_not_gt hm'_i_gt) (fun h => hm'_i_ne ((W i).injective h))
          have hmem_hi : m' i ∈ st.hist i := hprefer_better i (m' i) hlt_im rfl
          have hnot_i_eng : st.engaged (m' i) ≠ some i := fun h => hi ⟨m' i, h⟩
          exact hnr m' hm' i (m' i) hmem_hi hnot_i_eng rfl
        · exact hnr m' hm' u j hum (by rw [hcur]; intro h; exact hui' (Option.some.inj h).symm) hm'_eq
      · rw [if_neg hpref] at hnot_eng
        by_cases hui : u = i
        · subst hui
          have hi'_ne : i' ≠ u := fun h => hi ⟨j, h ▸ hcur⟩
          have hpref' : M j i' < M j u :=
            lt_of_le_of_ne (le_of_not_gt hpref) (fun h => hi'_ne ((M j).injective h))
          have hm'_i'_gt : W i' j < W i' (m' i') → False := by
            intro hlt_wi'
            have hsym : m'.symm j = u := by rw [← hm'_eq, m'.symm_apply_apply]
            exact hm' i' j ⟨hlt_wi', by rw [hsym]; exact hpref'⟩
          have hm'_i'_ne : m' i' ≠ j := fun h => hi'_ne (m'.injective (h.trans hm'_eq.symm))
          have hlt_i'm : W i' (m' i') < W i' j :=
            lt_of_le_of_ne (le_of_not_gt hm'_i'_gt) (fun h => hm'_i'_ne ((W i').injective h))
          have hmem_hi' : m' i' ∈ st.hist i' := hprefer_eng i' (m' i') hcur hlt_i'm
          have hnot_i'_eng : st.engaged (m' i') ≠ some i' := fun h =>
            hm'_i'_ne (hv.2.2.2.1 (m' i') j i' h hcur)
          exact hnr m' hm' i' (m' i') hmem_hi' hnot_i'_eng rfl
        · rw [Function.update_of_ne hui] at hum
          exact hnr m' hm' u j hum hnot_eng hm'_eq
  · have hum' : m ∈ st.hist u := by
      by_cases hui : u = i
      · subst hui
        simp only [Function.update_self, List.mem_append, List.mem_singleton] at hum
        exact hum.resolve_right hmj
      · rwa [Function.update_of_ne hui] at hum
    have hnot_eng' : st.engaged m ≠ some u := by
      cases hcur : st.engaged j with
      | none => simpa [hcur, Function.update_of_ne hmj] using hnot_eng
      | some i' =>
        by_cases hpref : M j i < M j i'
        · simpa [hcur, hpref, Function.update_of_ne hmj] using hnot_eng
        · simpa [hcur, hpref] using hnot_eng
    exact hnr m' hm' u m hum' hnot_eng' hm'_eq

private noncomputable def gsRunAux {n : ℕ} (W M : Fin n → Matching n) :
    ℕ → GSState n → GSState n
  | 0, st => st
  | fuel + 1, st =>
    match firstUnmatched st.engaged with
    | none => st
    | some i =>
      if hlt : (st.hist i).length < n then
        gsRunAux W M fuel (gsNextState M st i ((W i).symm ⟨(st.hist i).length, hlt⟩))
      else st

private def initGS (n : ℕ) : GSState n := ⟨fun _ => [], fun _ => none⟩

private noncomputable def gsRun {n : ℕ} (p : Profile n) : GSState n :=
  gsRunAux p.1 p.2 (n * n) (initGS n)

private lemma gsRunAux_spec {n : ℕ} (W M : Fin n → Matching n) :
    ∀ (fuel : ℕ) (st : GSState n),
      validGS M st →
      (∀ u, compatOne (st.hist u) (W u)) →
      noStableReject W M st →
      n * n - (∑ u : Fin n, (st.hist u).length) ≤ fuel →
      let fin := gsRunAux W M fuel st
      validGS M fin ∧
      (∀ u, compatOne (fin.hist u) (W u)) ∧
      noStableReject W M fin ∧
      (∀ u : Fin n, isMatched fin.engaged u) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hv hcomp hnr hfuel
    dsimp only [gsRunAux]
    refine ⟨hv, hcomp, hnr, fun u => ?_⟩
    by_contra hu
    have hlt := validGS_unmatched_lt hv hu
    have hsum_lt : ∑ v : Fin n, (st.hist v).length < n * n := by
      calc ∑ v : Fin n, (st.hist v).length
          < ∑ _v : Fin n, n := Finset.sum_lt_sum (fun v _ => hv.2.1 v) ⟨u, Finset.mem_univ u, hlt⟩
        _ = n * n := by simp
    omega
  | succ fuel ih =>
    intro st hv hcomp hnr hfuel
    dsimp only [gsRunAux]
    cases hfu : firstUnmatched st.engaged with
    | none =>
      exact ⟨hv, hcomp, hnr, (firstUnmatched_none_iff st.engaged).mp hfu⟩
    | some i =>
      dsimp only
      have hi : ¬ isMatched st.engaged i := firstUnmatched_some_not_matched hfu
      have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
      rw [dif_pos hlt]
      let j := (W i).symm ⟨(st.hist i).length, hlt⟩
      have hj_not : j ∉ st.hist i := by
        intro hmem
        obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hmem
        have h1 := hcomp i r hr (lt_trans hr hlt)
        have h2 : (W i).symm ⟨r, lt_trans hr hlt⟩ = (W i).symm ⟨(st.hist i).length, hlt⟩ :=
          h1.trans heq
        have h3 := congrArg Fin.val ((W i).symm.injective h2)
        dsimp only at h3
        omega
      have hv' : validGS M (gsNextState M st i j) := validGS_next hv hi hj_not
      have hcomp' : ∀ u, compatOne ((gsNextState M st i j).hist u) (W u) := by
        intro u
        dsimp only [gsNextState]
        by_cases hui : u = i
        · subst hui
          rw [Function.update_self]
          intro r hr hrn
          simp only [List.length_append, List.length_singleton] at hr
          by_cases hrl : r < (st.hist u).length
          · rw [List.getElem_append_left hrl]
            exact hcomp u r hrl hrn
          · have hreq : r = (st.hist u).length := by omega
            subst hreq
            simp [j]
        · rw [Function.update_of_ne hui]
          exact hcomp u
      have hnr' : noStableReject W M (gsNextState M st i j) :=
        noStableReject_next hv hcomp hnr hi hlt
      have hsum_inc : ∑ u : Fin n, ((gsNextState M st i j).hist u).length =
          (∑ u : Fin n, (st.hist u).length) + 1 := by
        dsimp only [gsNextState]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun u => (st.hist u).length) (Finset.mem_univ i)]
        simp only [Function.update_self, List.length_append, List.length_singleton]
        have hrest : ∑ u ∈ Finset.univ.erase i, (Function.update st.hist i (st.hist i ++ [j]) u).length =
            ∑ u ∈ Finset.univ.erase i, (st.hist u).length :=
          Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
        rw [hrest]
        omega
      have hsum_le : ∑ u : Fin n, (st.hist u).length < n * n := by
        calc ∑ u : Fin n, (st.hist u).length
            < ∑ _u : Fin n, n := Finset.sum_lt_sum (fun u _ => hv.2.1 u) ⟨i, Finset.mem_univ i, hlt⟩
          _ = n * n := by simp
      exact ih (gsNextState M st i j) hv' hcomp' hnr' (by omega)

private lemma gsRun_proposerOptimal {n : ℕ} (p : Profile n) :
    let fin := gsRun p
    proposerOptimal p (partner p) ∧
    (∀ i : Fin n, fin.engaged (partner p i) = some i) ∧
    (∀ i : Fin n, (fin.hist i).length = (p.1 i (partner p i)).1 + 1) ∧
    (∀ i j : Fin n, j ∈ fin.hist i ↔ (p.1 i j).1 ≤ (p.1 i (partner p i)).1) := by
  have hv0 : validGS p.2 (initGS n) := by
    refine ⟨fun _ => List.nodup_nil, fun _ => Nat.zero_le n, ?_, ?_, ?_⟩ <;> simp [initGS]
  have hcomp0 : ∀ u, compatOne ((initGS n).hist u) (p.1 u) := fun u r hr _ => by simp [initGS] at hr
  have hnr0 : noStableReject p.1 p.2 (initGS n) := fun _ _ _ _ hm _ _ => by simp [initGS] at hm
  let fin := gsRun p
  obtain ⟨hv, hcomp, hnr, hall⟩ :
      validGS p.2 fin ∧
      (∀ u, compatOne (fin.hist u) (p.1 u)) ∧
      noStableReject p.1 p.2 fin ∧
      (∀ u : Fin n, isMatched fin.engaged u) :=
    gsRunAux_spec p.1 p.2 (n * n) (initGS n) hv0 hcomp0 hnr0 (by simp [initGS])
  let f : Fin n → Fin n := fun i => (hall i).choose
  have hf_eng : ∀ i, fin.engaged (f i) = some i := fun i => (hall i).choose_spec
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h
    have h1 := hf_eng i₁
    rw [h, hf_eng i₂] at h1
    exact (Option.some.inj h1).symm
  have hf_bij : Function.Bijective f := ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
  let m : Matching n := Equiv.ofBijective f hf_bij
  have hm_eng : ∀ i, fin.engaged (m i) = some i := fun i => hf_eng i
  have hm_len : ∀ i, (fin.hist i).length = (p.1 i (m i)).1 + 1 := by
    intro i
    obtain ⟨hpos, hlast⟩ := hv.2.2.1 (m i) i (hm_eng i)
    have h1 := hcomp i ((fin.hist i).length - 1) (by omega) (by have := hv.2.1 i; omega)
    rw [hlast] at h1
    have h2 := congrArg (p.1 i) h1
    rw [(p.1 i).apply_symm_apply] at h2
    have h3 := congrArg Fin.val h2
    dsimp only at h3
    omega
  have hm_hist : ∀ i j, j ∈ fin.hist i ↔ (p.1 i j).1 ≤ (p.1 i (m i)).1 := by
    intro i j
    constructor
    · intro hj
      obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hj
      have h1 := hcomp i r hr (lt_of_lt_of_le hr (hv.2.1 i))
      rw [heq] at h1
      have h2 := congrArg (p.1 i) h1
      rw [(p.1 i).apply_symm_apply] at h2
      have h3 := congrArg Fin.val h2
      dsimp only at h3
      have := hm_len i
      omega
    · intro hle
      have hlt : (p.1 i j).1 < (fin.hist i).length := by rw [hm_len i]; omega
      have h1 := hcomp i (p.1 i j).1 hlt (p.1 i j).2
      have h2 : (p.1 i).symm ⟨(p.1 i j).1, (p.1 i j).2⟩ = j := by simp
      rw [h2] at h1
      rw [h1]
      exact List.getElem_mem hlt
  have hm_opt : proposerOptimal p m := by
    refine ⟨?_, ?_⟩
    · intro i j ⟨h1, h2⟩
      have hmem : j ∈ fin.hist i := (hm_hist i j).mpr (le_of_lt h1)
      obtain ⟨i', hi', hle⟩ := hv.2.2.2.2 i j hmem
      have hi'_eq : i' = m.symm j := by
        have h3 := hm_eng (m.symm j)
        rw [m.apply_symm_apply, hi'] at h3
        exact Option.some.inj h3
      subst hi'_eq
      exact not_le_of_gt h2 hle
    · intro m' hm' i
      by_contra hlt
      push Not at hlt
      have hmem : m' i ∈ fin.hist i := (hm_hist i (m' i)).mpr (le_of_lt hlt)
      have hne : m' i ≠ m i := fun h => ne_of_lt hlt (congrArg (p.1 i) h)
      have hnot_eng : fin.engaged (m' i) ≠ some i := fun h => hne (hv.2.2.2.1 (m' i) (m i) i h (hm_eng i))
      exact hnr m' hm' i (m' i) hmem hnot_eng rfl
  have hpartner_eq : partner p = m := by
    unfold partner
    rw [dif_pos ⟨m, hm_opt⟩]
    have hopt' := (⟨m, hm_opt⟩ : ∃ m, proposerOptimal p m).choose_spec
    refine Equiv.ext fun i => ?_
    apply (p.1 i).injective
    exact le_antisymm (hopt'.2 m hm_opt.1 i) (hm_opt.2 _ hopt'.1 i)
  rw [hpartner_eq]
  exact ⟨hm_opt, hm_eng, hm_len, hm_hist⟩

private lemma gsRunAux_eq_of_agree {n : ℕ} (W₁ M₁ W₂ M₂ : Fin n → Matching n) :
    ∀ (fuel : ℕ) (st : GSState n),
      validGS M₁ st →
      (∀ u, compatOne (st.hist u) (W₁ u)) →
      (∀ i r (_hr : r < ((gsRunAux W₁ M₁ fuel st).hist i).length) (hrn : r < n),
        (W₁ i).symm ⟨r, hrn⟩ = (W₂ i).symm ⟨r, hrn⟩) →
      (∀ i j, j ∈ (gsRunAux W₁ M₁ fuel st).hist i → M₁ j i = M₂ j i) →
      gsRunAux W₁ M₁ fuel st = gsRunAux W₂ M₂ fuel st := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ fuel ih =>
    intro st hv hcomp hW hM
    dsimp only [gsRunAux]
    cases hfu : firstUnmatched st.engaged with
    | none => rfl
    | some i =>
      dsimp only
      have hi : ¬ isMatched st.engaged i := firstUnmatched_some_not_matched hfu
      have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
      rw [dif_pos hlt, dif_pos hlt]
      have hmono_hist : ∀ (f : ℕ) (s : GSState n) (u : Fin n),
          (s.hist u).length ≤ ((gsRunAux W₁ M₁ f s).hist u).length ∧
          ∀ a ∈ s.hist u, a ∈ (gsRunAux W₁ M₁ f s).hist u := by
        intro f
        induction f with
        | zero => intro s u; exact ⟨le_rfl, fun _ h => h⟩
        | succ f ihf =>
          intro s u
          dsimp only [gsRunAux]
          cases firstUnmatched s.engaged with
          | none => exact ⟨le_rfl, fun _ h => h⟩
          | some i' =>
            dsimp only
            by_cases hlt' : (s.hist i').length < n
            · rw [dif_pos hlt']
              obtain ⟨h1, h2⟩ := ihf (gsNextState M₁ s i' ((W₁ i').symm ⟨(s.hist i').length, hlt'⟩)) u
              have hstep : (s.hist u).length ≤ ((gsNextState M₁ s i' ((W₁ i').symm ⟨(s.hist i').length, hlt'⟩)).hist u).length ∧
                  ∀ a ∈ s.hist u, a ∈ (gsNextState M₁ s i' ((W₁ i').symm ⟨(s.hist i').length, hlt'⟩)).hist u := by
                dsimp only [gsNextState]
                by_cases hu : u = i'
                · subst hu; simp; exact fun a ha => Or.inl ha
                · simp [Function.update_of_ne hu]
              exact ⟨hstep.1.trans h1, fun a ha => h2 a (hstep.2 a ha)⟩
            · rw [dif_neg hlt']; exact ⟨le_rfl, fun _ h => h⟩
      let j₁ := (W₁ i).symm ⟨(st.hist i).length, hlt⟩
      let st1 := gsNextState M₁ st i j₁
      have hj₁_not : j₁ ∉ st.hist i := by
        intro hmem
        obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hmem
        have h1 := hcomp i r hr (lt_trans hr hlt)
        have h2 : (W₁ i).symm ⟨r, lt_trans hr hlt⟩ = (W₁ i).symm ⟨(st.hist i).length, hlt⟩ := h1.trans heq
        have h3 := congrArg Fin.val ((W₁ i).symm.injective h2)
        dsimp only at h3
        omega
      have hv1 : validGS M₁ st1 := validGS_next hv hi hj₁_not
      have hcomp1 : ∀ u, compatOne (st1.hist u) (W₁ u) := by
        intro u
        dsimp only [st1, gsNextState]
        by_cases hui : u = i
        · subst hui
          rw [Function.update_self]
          intro r hr hrn
          simp only [List.length_append, List.length_singleton] at hr
          by_cases hrl : r < (st.hist u).length
          · rw [List.getElem_append_left hrl]
            exact hcomp u r hrl hrn
          · have hreq : r = (st.hist u).length := by omega
            subst hreq
            simp [j₁]
        · rw [Function.update_of_ne hui]
          exact hcomp u
      have hfin_eq : gsRunAux W₁ M₁ (fuel + 1) st = gsRunAux W₁ M₁ fuel st1 := by
        simp [gsRunAux, hfu, hlt, st1, j₁]
      have hlen_lt : (st.hist i).length < ((gsRunAux W₁ M₁ (fuel + 1) st).hist i).length := by
        rw [hfin_eq]
        have h1 := (hmono_hist fuel st1 i).1
        have h2 : (st1.hist i).length = (st.hist i).length + 1 := by simp [st1, gsNextState]
        omega
      have hj_eq : j₁ = (W₂ i).symm ⟨(st.hist i).length, hlt⟩ :=
        hW i (st.hist i).length hlen_lt hlt
      have hnext_eq : gsNextState M₁ st i j₁ = gsNextState M₂ st i ((W₂ i).symm ⟨(st.hist i).length, hlt⟩) := by
        rw [← hj_eq]
        dsimp only [gsNextState]
        congr 1
        cases hcur : st.engaged j₁ with
        | none => rfl
        | some i' =>
          have hj₁_i : j₁ ∈ (gsRunAux W₁ M₁ (fuel + 1) st).hist i := by
            rw [hfin_eq]
            exact (hmono_hist fuel st1 i).2 j₁ (by simp [st1, gsNextState])
          have hM_i : M₁ j₁ i = M₂ j₁ i := hM i j₁ hj₁_i
          obtain ⟨hpos', hlast'⟩ := hv.2.2.1 j₁ i' hcur
          have hj₁_mem_i' : j₁ ∈ st.hist i' := by
            rw [← hlast']
            exact List.getElem_mem (by omega)
          have hM_i' : M₁ j₁ i' = M₂ j₁ i' := by
            apply hM i' j₁
            rw [hfin_eq]
            apply (hmono_hist fuel st1 i').2
            dsimp only [st1, gsNextState]
            by_cases hu : i' = i
            · subst hu; simp [hj₁_mem_i']
            · simp [Function.update_of_ne hu, hj₁_mem_i']
          dsimp only
          rw [hM_i, hM_i']
      rw [← hnext_eq]
      exact ih st1 hv1 hcomp1 (by rwa [← hfin_eq]) (by rwa [← hfin_eq])

private lemma partner_eq_of_non_touching_move {n : ℕ} (p : Profile n) (m : Move n)
    (hW : m.1.1 = true →
      (p.1 m.1.2 (partner p m.1.2)).1 < m.2.1.1 ∧ (p.1 m.1.2 (partner p m.1.2)).1 < m.2.2.1)
    (hM : m.1.1 = false →
      ∀ i : Fin n, (p.1 i m.1.2).1 ≤ (p.1 i (partner p i)).1 →
        p.2 m.1.2 i ≠ m.2.1 ∧ p.2 m.1.2 i ≠ m.2.2) :
    partner (swapAt p m) = partner p := by
  have hv0 : validGS p.2 (initGS n) := by
    refine ⟨fun _ => List.nodup_nil, fun _ => Nat.zero_le n, ?_, ?_, ?_⟩ <;> simp [initGS]
  have hcomp0 : ∀ u, compatOne ((initGS n).hist u) (p.1 u) := fun u r hr _ => by simp [initGS] at hr
  obtain ⟨-, heng1, hlen1, hhist1⟩ := gsRun_proposerOptimal p
  obtain ⟨-, heng2, -, -⟩ := gsRun_proposerOptimal (swapAt p m)
  have hgs_eq : gsRun p = gsRun (swapAt p m) := by
    unfold gsRun
    refine gsRunAux_eq_of_agree p.1 p.2 (swapAt p m).1 (swapAt p m).2 (n * n) (initGS n) hv0 hcomp0 ?_ ?_
    · intro i r hr hrn
      rcases m with ⟨⟨b, i₀⟩, ⟨a, c⟩⟩
      cases b with
      | false => rfl
      | true =>
        by_cases hii : i = i₀
        · subst hii
          have hlt := hW rfl
          dsimp only at hlt
          have hr_le : r ≤ (p.1 i (partner p i)).1 := by
            have := hlen1 i; dsimp only [gsRun] at this; omega
          have hra : (⟨r, hrn⟩ : Fin n) ≠ a := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          have hrc : (⟨r, hrn⟩ : Fin n) ≠ c := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp only [swapAt, ↓reduceIte, Function.update_self, Equiv.symm_trans_apply, Equiv.symm_swap]
          rw [Equiv.swap_apply_of_ne_of_ne hra hrc]
        · simp [swapAt, Function.update_of_ne hii]
    · intro i j hj
      rcases m with ⟨⟨b, j₀⟩, ⟨a, c⟩⟩
      cases b with
      | true => rfl
      | false =>
        by_cases hjj : j = j₀
        · subst hjj
          have hle : (p.1 i j).1 ≤ (p.1 i (partner p i)).1 := (hhist1 i j).mp hj
          obtain ⟨hna, hnc⟩ := hM rfl i hle
          simp only [swapAt, Bool.false_eq_true, ↓reduceIte, Function.update_self, Equiv.trans_apply]
          rw [Equiv.swap_apply_of_ne_of_ne hna hnc]
        · simp [swapAt, Function.update_of_ne hjj]
  refine Equiv.ext fun i => ?_
  have h1 := heng1 i
  have h2 := heng2 i
  rw [← hgs_eq] at h2
  obtain ⟨hv_fin, -, -, -⟩ := gsRunAux_spec p.1 p.2 (n * n) (initGS n) hv0 hcomp0
    (fun _ _ _ _ hm _ _ => by simp [initGS] at hm) (by simp [initGS])
  exact hv_fin.2.2.2.1 (partner (swapAt p m) i) (partner p i) i h2 h1

private lemma dirichlet_matched_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * moment (matched (n := n)) (fun x => matched x - tagStep matched x) ≤
      2 * avg (totalProposals (n := n)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  rw [moment_sub_tagStep_eq hn]
  have hcard_tag : (Fintype.card (TaggedState n) : ℝ) = (n : ℝ) * (n : ℝ) * (Fintype.card (Profile n) : ℝ) := by
    simp [TaggedState, Fintype.card_prod, Fintype.card_fin, mul_assoc]
  have hinner_diff : ∀ (p : Profile n) (m : Move n),
      (∑ ij : Fin n × Fin n, (matched (ij, swapAt p m) - matched (ij, p)) ^ 2) ≤
        if partner (swapAt p m) = partner p then (0 : ℝ) else 2 * (n : ℝ) := by
    intro p m
    split_ifs with heq
    · have h0 : ∀ ij : Fin n × Fin n, (matched (ij, swapAt p m) - matched (ij, p)) ^ 2 = 0 := by
        intro ij; simp [matched, heq]
      simp [h0]
    · have hle : ∀ ij : Fin n × Fin n,
          (matched (ij, swapAt p m) - matched (ij, p)) ^ 2 ≤
            matched (ij, swapAt p m) + matched (ij, p) := by
        intro ij
        simp only [matched]
        split_ifs <;> norm_num
      calc ∑ ij : Fin n × Fin n, (matched (ij, swapAt p m) - matched (ij, p)) ^ 2
          ≤ ∑ ij : Fin n × Fin n, (matched (ij, swapAt p m) + matched (ij, p)) :=
            Finset.sum_le_sum fun ij _ => hle ij
        _ = (∑ ij : Fin n × Fin n, matched (ij, swapAt p m)) + ∑ ij : Fin n × Fin n, matched (ij, p) :=
            Finset.sum_add_distrib
        _ = (n : ℝ) + (n : ℝ) := by
            have hsum_m : ∀ q : Profile n, ∑ ij : Fin n × Fin n, matched (ij, q) = (n : ℝ) := by
              intro q
              rw [Fintype.sum_prod_type]
              simp [matched, Finset.sum_ite_eq]
            rw [hsum_m, hsum_m]
        _ = 2 * (n : ℝ) := by ring
  have hbad_count : ∀ p : Profile n,
      ((distinctMoves n).filter fun m => partner (swapAt p m) ≠ partner p).card ≤
        4 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) := by
    intro p
    let badW : Finset (Move n) :=
      Finset.univ.filter fun m : Move n => m.1.1 = true ∧
        (m.2.1.1 ≤ (p.1 m.1.2 (partner p m.1.2)).1 ∨ m.2.2.1 ≤ (p.1 m.1.2 (partner p m.1.2)).1)
    let badM : Finset (Move n) :=
      Finset.univ.filter fun m : Move n => m.1.1 = false ∧
        ∃ i : Fin n, (p.1 i m.1.2).1 ≤ (p.1 i (partner p i)).1 ∧
          (p.2 m.1.2 i = m.2.1 ∨ p.2 m.1.2 i = m.2.2)
    have hsub : (distinctMoves n).filter (fun m => partner (swapAt p m) ≠ partner p) ⊆ badW ∪ badM := by
      intro m hm
      have hne : partner (swapAt p m) ≠ partner p := (Finset.mem_filter.mp hm).2
      by_contra hnot
      apply hne
      apply partner_eq_of_non_touching_move p m
      · intro htrue
        by_contra hle
        apply hnot
        refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue, ?_⟩)
        omega
      · intro hfalse i hle
        by_contra hhit
        apply hnot
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfalse, i, hle, ?_⟩)
        tauto
    have hcardW : badW.card ≤ 2 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) := by
      have hbi : badW ⊆ Finset.univ.biUnion fun i : Fin n =>
          ((Finset.univ.filter fun a : Fin n => a.1 ≤ (p.1 i (partner p i)).1) ×ˢ Finset.univ).image
            (fun q => ((true, i), q)) ∪
          (Finset.univ ×ˢ (Finset.univ.filter fun b : Fin n => b.1 ≤ (p.1 i (partner p i)).1)).image
            (fun q => ((true, i), q)) := by
        intro m hm
        rcases m with ⟨⟨b, i⟩, ⟨a, c⟩⟩
        rcases (Finset.mem_filter.mp hm).2 with ⟨hb, h1 | h2⟩
        · dsimp only at hb h1; subst hb
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ ?_⟩
          exact Finset.mem_image.mpr ⟨(a, c), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, Finset.mem_univ _⟩, rfl⟩
        · dsimp only at hb h2; subst hb
          refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ ?_⟩
          exact Finset.mem_image.mpr ⟨(a, c), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩, rfl⟩
      have hfilt_le : ∀ k : ℕ, (Finset.univ.filter fun a : Fin n => a.1 ≤ k).card ≤ k + 1 := by
        intro k
        have hsub' : (Finset.univ.filter fun a : Fin n => a.1 ≤ k).image Fin.val ⊆ Finset.range (k + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2)
        calc (Finset.univ.filter fun a : Fin n => a.1 ≤ k).card
            = ((Finset.univ.filter fun a : Fin n => a.1 ≤ k).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range (k + 1)).card := Finset.card_le_card hsub'
          _ = k + 1 := Finset.card_range (k + 1)
      calc badW.card
          ≤ ∑ i : Fin n, (((Finset.univ.filter fun a : Fin n => a.1 ≤ (p.1 i (partner p i)).1) ×ˢ Finset.univ).image
              (fun q => ((true, i), q)) ∪
            (Finset.univ ×ˢ (Finset.univ.filter fun b : Fin n => b.1 ≤ (p.1 i (partner p i)).1)).image
              (fun q => ((true, i), q))).card :=
            (Finset.card_le_card hbi).trans Finset.card_biUnion_le
        _ ≤ ∑ i : Fin n, (2 * n * ((p.1 i (partner p i)).1 + 1)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            calc _ ≤ (((Finset.univ.filter fun a : Fin n => a.1 ≤ (p.1 i (partner p i)).1) ×ˢ Finset.univ).image
                    (fun q => ((true, i), q))).card +
                  ((Finset.univ ×ˢ (Finset.univ.filter fun b : Fin n => b.1 ≤ (p.1 i (partner p i)).1)).image
                    (fun q => ((true, i), q))).card := Finset.card_union_le _ _
              _ ≤ ((Finset.univ.filter fun a : Fin n => a.1 ≤ (p.1 i (partner p i)).1) ×ˢ (Finset.univ : Finset (Fin n))).card +
                  ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ.filter fun b : Fin n => b.1 ≤ (p.1 i (partner p i)).1)).card :=
                add_le_add Finset.card_image_le Finset.card_image_le
              _ ≤ ((p.1 i (partner p i)).1 + 1) * n + n * ((p.1 i (partner p i)).1 + 1) := by
                rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
                exact add_le_add (Nat.mul_le_mul_right n (hfilt_le _)) (Nat.mul_le_mul_left n (hfilt_le _))
              _ = 2 * n * ((p.1 i (partner p i)).1 + 1) := by ring
        _ = 2 * n * ∑ i : Fin n, ((p.1 i (partner p i)).1 + 1) := by rw [← Finset.mul_sum]
    have hcardM : badM.card ≤ 2 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) := by
      let propPairs : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun ij : Fin n × Fin n => (p.1 ij.1 ij.2).1 ≤ (p.1 ij.1 (partner p ij.1)).1
      have hbi : badM ⊆ propPairs.biUnion fun ij =>
          (Finset.univ.image fun c : Fin n => ((false, ij.2), (p.2 ij.2 ij.1, c))) ∪
          (Finset.univ.image fun a : Fin n => ((false, ij.2), (a, p.2 ij.2 ij.1))) := by
        intro m hm
        rcases m with ⟨⟨b, j⟩, ⟨a, c⟩⟩
        rcases (Finset.mem_filter.mp hm).2 with ⟨hb, i, hle, h1 | h2⟩
        · dsimp only at hb h1; subst hb
          refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩,
            Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, by simp [h1]⟩)⟩
        · dsimp only at hb h2; subst hb
          refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩,
            Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, by simp [h2]⟩)⟩
      have hprop_card : propPairs.card = ∑ i : Fin n, ((p.1 i (partner p i)).1 + 1) := by
        have hfib : propPairs.card = ∑ i : Fin n, (Finset.univ.filter fun j : Fin n =>
            (p.1 i j).1 ≤ (p.1 i (partner p i)).1).card := by
          have hprod : propPairs = Finset.univ.biUnion fun i : Fin n =>
              (Finset.univ.filter fun j : Fin n => (p.1 i j).1 ≤ (p.1 i (partner p i)).1).image (fun j => (i, j)) := by
            ext ⟨i, j⟩
            simp [propPairs]
          rw [hprod, Finset.card_biUnion]
          · refine Finset.sum_congr rfl fun i _ =>
              Finset.card_image_of_injective _ (fun j₁ j₂ h => (Prod.mk.inj h).2)
          · intro i₁ _ i₂ _ hne
            refine Finset.disjoint_left.mpr fun q h1 h2 => hne ?_
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
            exact (Prod.mk.inj h).1.symm
        rw [hfib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hbij : (Finset.univ.filter fun j : Fin n => (p.1 i j).1 ≤ (p.1 i (partner p i)).1).card =
            (Finset.range ((p.1 i (partner p i)).1 + 1)).card := by
          refine Finset.card_bij (fun j _ => (p.1 i j).1) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
          · intro j₁ _ j₂ _ h; exact (p.1 i).injective (Fin.ext h)
          · intro r hr
            have hlt : r < n := lt_of_lt_of_le (Finset.mem_range.mp hr) (p.1 i (partner p i)).2
            refine ⟨(p.1 i).symm ⟨r, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · simp only [Equiv.apply_symm_apply]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            · simp
        rw [hbij, Finset.card_range]
      calc badM.card
          ≤ ∑ ij ∈ propPairs, ((Finset.univ.image fun c : Fin n => ((false, ij.2), (p.2 ij.2 ij.1, c))) ∪
              (Finset.univ.image fun a : Fin n => ((false, ij.2), (a, p.2 ij.2 ij.1)))).card :=
            (Finset.card_le_card hbi).trans Finset.card_biUnion_le
        _ ≤ ∑ _ij ∈ propPairs, (2 * n) := by
            refine Finset.sum_le_sum fun ij _ => ?_
            calc _ ≤ (Finset.univ.image fun c : Fin n => ((false, ij.2), (p.2 ij.2 ij.1, c))).card +
                  (Finset.univ.image fun a : Fin n => ((false, ij.2), (a, p.2 ij.2 ij.1))).card :=
                Finset.card_union_le _ _
              _ ≤ (Finset.univ : Finset (Fin n)).card + (Finset.univ : Finset (Fin n)).card :=
                add_le_add Finset.card_image_le Finset.card_image_le
              _ = 2 * n := by rw [Finset.card_univ, Fintype.card_fin]; omega
        _ = 2 * n * propPairs.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 2 * n * ∑ i : Fin n, ((p.1 i (partner p i)).1 + 1) := by rw [hprop_card]
    calc ((distinctMoves n).filter fun m => partner (swapAt p m) ≠ partner p).card
        ≤ (badW ∪ badM).card := Finset.card_le_card hsub
      _ ≤ badW.card + badM.card := Finset.card_union_le badW badM
      _ ≤ 2 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) +
          2 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) := add_le_add hcardW hcardM
      _ = 4 * n * (∑ i : Fin n, ((p.1 i (partner p i)).1 + 1)) := by ring
  have hsum_le : (∑ m ∈ distinctMoves n, ∑ x : TaggedState n, (matched (x.1, swapAt x.2 m) - matched x) ^ 2) ≤
      8 * (n : ℝ) ^ 2 * ∑ p : Profile n, totalProposals p := by
    calc ∑ m ∈ distinctMoves n, ∑ x : TaggedState n, (matched (x.1, swapAt x.2 m) - matched x) ^ 2
        = ∑ p : Profile n, ∑ m ∈ distinctMoves n, ∑ ij : Fin n × Fin n,
            (matched (ij, swapAt p m) - matched (ij, p)) ^ 2 := by
          have h1 : ∀ m : Move n,
              (∑ x : TaggedState n, (matched (x.1, swapAt x.2 m) - matched x) ^ 2) =
              ∑ p : Profile n, ∑ ij : Fin n × Fin n, (matched (ij, swapAt p m) - matched (ij, p)) ^ 2 := fun m =>
            Fintype.sum_prod_type_right _
          simp_rw [h1]
          exact Finset.sum_comm
      _ ≤ ∑ p : Profile n, ∑ m ∈ distinctMoves n,
            if partner (swapAt p m) = partner p then (0 : ℝ) else 2 * (n : ℝ) :=
          Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun m _ => hinner_diff p m
      _ = ∑ p : Profile n, (((distinctMoves n).filter fun m => partner (swapAt p m) ≠ partner p).card : ℝ) * (2 * (n : ℝ)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p : Profile n, (4 * (n : ℝ) * totalProposals p) * (2 * (n : ℝ)) := by
          refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 := Nat.cast_le (α := ℝ).mpr (hbad_count p)
          simpa [totalProposals] using h1
      _ = 8 * (n : ℝ) ^ 2 * ∑ p : Profile n, totalProposals p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hp_pos : (0 : ℝ) < (Fintype.card (Profile n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Profile n))
  unfold avg
  rw [← Finset.sum_div, hcard_tag]
  have hmc_eq : moveCount n = 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) := rfl
  rw [hmc_eq]
  have hstep : (n : ℝ) * ((1 / 2 : ℝ) *
        ((∑ m ∈ distinctMoves n, ∑ x : TaggedState n, (matched (x.1, swapAt x.2 m) - matched x) ^ 2) /
          ((n : ℝ) * (n : ℝ) * (Fintype.card (Profile n) : ℝ))) /
        (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1))) ≤
      (n : ℝ) * ((1 / 2 : ℝ) *
        ((8 * (n : ℝ) ^ 2 * ∑ p : Profile n, totalProposals p) /
          ((n : ℝ) * (n : ℝ) * (Fintype.card (Profile n) : ℝ))) /
        (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1))) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_le (by positivity)) (by positivity))
      (by positivity)) hn_pos.le
  refine hstep.trans_eq ?_
  field_simp [hn_pos.ne', hnm1_pos.ne', hp_pos.ne']
  ring

-- Coupon collector upper bound on avg totalProposals

private lemma compatOne_append_iff {n : ℕ} {L : List (Fin n)} {j : Fin n} (hlt : L.length < n)
    (π : Matching n) :
    compatOne (L ++ [j]) π ↔ compatOne L π ∧ π.symm ⟨L.length, hlt⟩ = j := by
  constructor
  · intro h
    refine ⟨fun r hr hrn => ?_, ?_⟩
    · have h1 := h r (by simp; omega) hrn
      rwa [List.getElem_append_left hr] at h1
    · have h1 := h L.length (by simp) hlt
      simpa using h1
  · rintro ⟨hL, hj⟩ r hr hrn
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hrl : r < L.length
    · rw [List.getElem_append_left hrl]
      exact hL r hrl hrn
    · have hreq : r = L.length := by omega
      subst hreq
      simpa using hj

private lemma compat_partition_equal {n : ℕ} (hist : Fin n → List (Fin n)) (i₀ : Fin n)
    (hnodup : (hist i₀).Nodup) (hlt : (hist i₀).length < n) :
    let avail : Finset (Fin n) := Finset.univ.filter fun j => j ∉ hist i₀
    avail.card = n - (hist i₀).length ∧
    compat hist = avail.biUnion (fun j => compat (Function.update hist i₀ (hist i₀ ++ [j]))) ∧
    (avail : Set (Fin n)).PairwiseDisjoint (fun j => compat (Function.update hist i₀ (hist i₀ ++ [j]))) ∧
    ∀ j₁ ∈ avail, ∀ j₂ ∈ avail,
      (compat (Function.update hist i₀ (hist i₀ ++ [j₁]))).card =
        (compat (Function.update hist i₀ (hist i₀ ++ [j₂]))).card := by
  classical
  intro avail
  have havail_card : avail.card = n - (hist i₀).length := by
    have hdisj : Disjoint avail (hist i₀).toFinset := by
      refine Finset.disjoint_left.mpr fun j hj1 hj2 => (Finset.mem_filter.mp hj1).2 (List.mem_toFinset.mp hj2)
    have hun : avail ∪ (hist i₀).toFinset = Finset.univ := by
      ext j
      simp only [Finset.mem_union, avail, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_toFinset, iff_true]
      exact (Classical.em (j ∈ hist i₀)).symm
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hnodup] at hsum
    omega
  have hpart : compat hist = avail.biUnion (fun j => compat (Function.update hist i₀ (hist i₀ ++ [j]))) := by
    ext W
    simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, avail]
    constructor
    · intro hW
      let j := (W i₀).symm ⟨(hist i₀).length, hlt⟩
      have hj_not : j ∉ hist i₀ := by
        intro hmem
        obtain ⟨r, hr, heq⟩ := List.getElem_of_mem hmem
        have h1 := hW i₀ r hr (lt_trans hr hlt)
        have h2 : (W i₀).symm ⟨r, lt_trans hr hlt⟩ = (W i₀).symm ⟨(hist i₀).length, hlt⟩ := h1.trans heq
        have h3 := congrArg Fin.val ((W i₀).symm.injective h2)
        dsimp only at h3
        omega
      refine ⟨j, hj_not, fun u => ?_⟩
      by_cases hui : u = i₀
      · subst hui
        rw [Function.update_self, compatOne_append_iff hlt]
        exact ⟨hW u, rfl⟩
      · rw [Function.update_of_ne hui]; exact hW u
    · rintro ⟨j, -, hW⟩ u
      by_cases hui : u = i₀
      · subst hui
        have h1 := hW u
        rw [Function.update_self, compatOne_append_iff hlt] at h1
        exact h1.1
      · have h1 := hW u; rwa [Function.update_of_ne hui] at h1
  have hdisj_bi : (avail : Set (Fin n)).PairwiseDisjoint
      (fun j => compat (Function.update hist i₀ (hist i₀ ++ [j]))) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun W hW1 hW2 => hne ?_
    have h1 := (Finset.mem_filter.mp hW1).2 i₀
    have h2 := (Finset.mem_filter.mp hW2).2 i₀
    rw [Function.update_self, compatOne_append_iff hlt] at h1 h2
    exact h1.2.symm.trans h2.2
  have heq_card : ∀ j₁ ∈ avail, ∀ j₂ ∈ avail,
      (compat (Function.update hist i₀ (hist i₀ ++ [j₁]))).card =
        (compat (Function.update hist i₀ (hist i₀ ++ [j₂]))).card := by
    intro j₁ hj₁ j₂ hj₂
    have hj₁_not : j₁ ∉ hist i₀ := (Finset.mem_filter.mp hj₁).2
    have hj₂_not : j₂ ∉ hist i₀ := (Finset.mem_filter.mp hj₂).2
    let τ : Matching n := Equiv.swap j₁ j₂
    let f : (Fin n → Matching n) → (Fin n → Matching n) :=
      fun W => Function.update W i₀ (τ.trans (W i₀))
    refine Finset.card_bij (fun W _ => f W) ?_ ?_ ?_
    · intro W hW
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => ?_⟩
      by_cases hui : u = i₀
      · subst hui
        have h1 := (Finset.mem_filter.mp hW).2 u
        rw [Function.update_self, compatOne_append_iff hlt] at h1 ⊢
        simp only [f, Function.update_self]
        refine ⟨fun r hr hrn => ?_, ?_⟩
        · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.1 r hr hrn]
          have hmem : (hist u)[r]'hr ∈ hist u := List.getElem_mem hr
          have hne1 : (hist u)[r]'hr ≠ j₁ := fun h => hj₁_not (h ▸ hmem)
          have hne2 : (hist u)[r]'hr ≠ j₂ := fun h => hj₂_not (h ▸ hmem)
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.2, Equiv.swap_apply_left]
      · have h1 := (Finset.mem_filter.mp hW).2 u
        rw [Function.update_of_ne hui] at h1 ⊢
        simpa [f, Function.update_of_ne hui] using h1
    · intro W₁ _ W₂ _ h
      funext u
      refine Equiv.ext fun a => ?_
      by_cases hui : u = i₀
      · subst hui
        have h1 := Equiv.congr_fun (congrFun h u) (τ a)
        simp only [f, Function.update_self, Equiv.trans_apply] at h1
        simpa [τ] using h1
      · have h1 := Equiv.congr_fun (congrFun h u) a
        simpa [f, Function.update_of_ne hui] using h1
    · intro W hW
      refine ⟨f W, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => ?_⟩, ?_⟩
      · by_cases hui : u = i₀
        · subst hui
          have h1 := (Finset.mem_filter.mp hW).2 u
          rw [Function.update_self, compatOne_append_iff hlt] at h1 ⊢
          simp only [f, Function.update_self]
          refine ⟨fun r hr hrn => ?_, ?_⟩
          · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.1 r hr hrn]
            have hmem : (hist u)[r]'hr ∈ hist u := List.getElem_mem hr
            have hne1 : (hist u)[r]'hr ≠ j₁ := fun h => hj₁_not (h ▸ hmem)
            have hne2 : (hist u)[r]'hr ≠ j₂ := fun h => hj₂_not (h ▸ hmem)
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
          · rw [Equiv.symm_trans_apply, Equiv.symm_swap, h1.2, Equiv.swap_apply_right]
        · have h1 := (Finset.mem_filter.mp hW).2 u
          rw [Function.update_of_ne hui] at h1 ⊢
          simpa [f, Function.update_of_ne hui] using h1
      · ext u a
        by_cases hui : u = i₀
        · subst hui; simp [f, τ]
        · simp [f, Function.update_of_ne hui]
  exact ⟨havail_card, hpart, hdisj_bi, heq_card⟩

private def matchedMenCount {n : ℕ} (engaged : Fin n → Option (Fin n)) : ℕ :=
  (Finset.univ.filter fun j : Fin n => (engaged j).isSome).card

private noncomputable def couponBound (n m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico m n, (n : ℝ) / ((n - k : ℕ) : ℝ)

private lemma couponBound_succ {n m : ℕ} (hm : m < n) :
    couponBound n m = (n : ℝ) / ((n - m : ℕ) : ℝ) + couponBound n (m + 1) := by
  unfold couponBound
  have hIco : Finset.Ico m n = insert m (Finset.Ico (m + 1) n) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hIco, Finset.sum_insert (by simp)]

private lemma couponCollector_aux {n : ℕ} (M : Fin n → Matching n) :
    ∀ (fuel : ℕ) (st : GSState n),
      validGS M st →
      n * n - (∑ u : Fin n, (st.hist u).length) ≤ fuel →
      0 < (compat st.hist).card →
      (∑ W ∈ compat st.hist,
          (((∑ u : Fin n, ((gsRunAux W M fuel st).hist u).length : ℕ) : ℝ) -
          ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st.hist).card : ℝ) ≤
        couponBound n (matchedMenCount st.engaged) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro st _ _ _
    simp only [gsRunAux, sub_self, Finset.sum_const_zero, zero_div]
    unfold couponBound
    exact Finset.sum_nonneg fun _ _ => by positivity
  | succ fuel ih =>
    intro st hv hfuel hcard_pos
    cases hfu : firstUnmatched st.engaged with
    | none =>
      have hconst : ∀ W ∈ compat st.hist, gsRunAux W M (fuel + 1) st = st := fun W _ => by
        simp [gsRunAux, hfu]
      have hzero : ∑ W ∈ compat st.hist,
          (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
            ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun W hW => by rw [hconst W hW, sub_self]
      rw [hzero, zero_div]
      unfold couponBound
      exact Finset.sum_nonneg fun _ _ => by positivity
    | some i =>
      have hi : ¬ isMatched st.engaged i := firstUnmatched_some_not_matched hfu
      have hlt : (st.hist i).length < n := validGS_unmatched_lt hv hi
      obtain ⟨havail_card, hpart, hdisj_bi, heq_card⟩ :=
        compat_partition_equal st.hist i (hv.1 i) hlt
      let avail : Finset (Fin n) := Finset.univ.filter fun j => j ∉ st.hist i
      have havail_pos : 0 < avail.card := by rw [havail_card]; omega
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp havail_pos
      have hcard_split : (compat st.hist).card =
          avail.card * (compat (Function.update st.hist i (st.hist i ++ [j₀]))).card := by
        rw [hpart, Finset.card_biUnion hdisj_bi]
        have hconst : ∑ j ∈ avail, (compat (Function.update st.hist i (st.hist i ++ [j]))).card =
            ∑ _j ∈ avail, (compat (Function.update st.hist i (st.hist i ++ [j₀]))).card :=
          Finset.sum_congr rfl fun j hj => heq_card j hj j₀ hj₀
        rw [hconst, Finset.sum_const, smul_eq_mul]
      have hblock_pos : ∀ j ∈ avail, 0 < (compat (Function.update st.hist i (st.hist i ++ [j]))).card := by
        intro j hj
        rw [heq_card j hj j₀ hj₀]
        by_contra h0
        have heq0 : (compat (Function.update st.hist i (st.hist i ++ [j₀]))).card = 0 := by omega
        rw [heq0, mul_zero] at hcard_split
        omega
      -- Every unmatched man is in avail!
      let unmMen : Finset (Fin n) := Finset.univ.filter fun j => st.engaged j = none
      have hunm_sub : unmMen ⊆ avail := by
        intro j hj
        have hnone : st.engaged j = none := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hmem => ?_⟩
        obtain ⟨i', hi', -⟩ := hv.2.2.2.2 i j hmem
        rw [hnone] at hi'; simp at hi'
      let m := matchedMenCount st.engaged
      have hunm_card : unmMen.card = n - m := by
        have hdisj : Disjoint unmMen (Finset.univ.filter fun j : Fin n => (st.engaged j).isSome) := by
          refine Finset.disjoint_filter.mpr fun j _ h1 h2 => ?_
          rw [h1] at h2; simp at h2
        have hun : unmMen ∪ (Finset.univ.filter fun j : Fin n => (st.engaged j).isSome) = Finset.univ := by
          ext j
          simp only [Finset.mem_union, unmMen, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          cases st.engaged j <;> simp
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hun, Finset.card_univ, Fintype.card_fin] at hsum
        change n = unmMen.card + m at hsum
        omega
      have hm_lt_n : m < n := by
        have hpos_unm : 0 < unmMen.card := by
          by_contra h0
          have hempty : unmMen = ∅ := Finset.card_eq_zero.mp (by omega)
          have hall_eng : ∀ j : Fin n, ∃ i', st.engaged j = some i' := fun j => by
            cases h : st.engaged j with
            | none =>
              have : j ∈ unmMen := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
              rw [hempty] at this; simp at this
            | some i' => exact ⟨i', rfl⟩
          let f : Fin n → Fin n := fun j => (hall_eng j).choose
          have hf_eq : ∀ j, st.engaged j = some (f j) := fun j => (hall_eng j).choose_spec
          have hf_inj : Function.Injective f := fun j₁ j₂ h =>
            hv.2.2.2.1 j₁ j₂ (f j₁) (hf_eq j₁) (h ▸ hf_eq j₂)
          obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hf_inj) i
          exact hi ⟨j, by rw [hf_eq j, hj]⟩
        omega
      -- Average over blocks j ∈ avail
      have havg_step : ∀ j ∈ avail,
          (∑ W ∈ compat (Function.update st.hist i (st.hist i ++ [j])),
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
            ((compat (Function.update st.hist i (st.hist i ++ [j]))).card : ℝ) ≤
          1 + (if j ∈ unmMen then couponBound n (m + 1) else couponBound n m) := by
        intro j hj
        let st' := gsNextState M st i j
        have hj_not : j ∉ st.hist i := (Finset.mem_filter.mp hj).2
        have hv' : validGS M st' := validGS_next hv hi hj_not
        have hsum_inc : ∑ u : Fin n, (st'.hist u).length = (∑ u : Fin n, (st.hist u).length) + 1 := by
          dsimp only [st', gsNextState]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase _ (fun u => (st.hist u).length) (Finset.mem_univ i)]
          simp only [Function.update_self, List.length_append, List.length_singleton]
          have hrest : ∑ u ∈ Finset.univ.erase i, (Function.update st.hist i (st.hist i ++ [j]) u).length =
              ∑ u ∈ Finset.univ.erase i, (st.hist u).length :=
            Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
          rw [hrest]; omega
        have hsum_lt : ∑ u : Fin n, (st.hist u).length < n * n := by
          calc ∑ u : Fin n, (st.hist u).length
              < ∑ _u : Fin n, n := Finset.sum_lt_sum (fun u _ => hv.2.1 u) ⟨i, Finset.mem_univ i, hlt⟩
            _ = n * n := by simp
        have hrun_eq : ∀ W ∈ compat st'.hist, gsRunAux W M (fuel + 1) st = gsRunAux W M fuel st' := by
          intro W hW
          have hW_i := (Finset.mem_filter.mp hW).2 i
          dsimp only [st', gsNextState] at hW_i
          rw [Function.update_self, compatOne_append_iff hlt] at hW_i
          simp only [gsRunAux, hfu, dif_pos hlt, hW_i.2]
          rfl
        have hih := ih st' hv' (by omega) (hblock_pos j hj)
        have hrewrite :
            (∑ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st'.hist).card : ℝ) =
            1 + (∑ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M fuel st').hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st'.hist u).length : ℕ) : ℝ))) / ((compat st'.hist).card : ℝ) := by
          have hterm : ∀ W ∈ compat st'.hist,
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ)) =
              1 + (((∑ u : Fin n, ((gsRunAux W M fuel st').hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st'.hist u).length : ℕ) : ℝ)) := by
            intro W hW
            rw [hrun_eq W hW, hsum_inc]
            push_cast
            ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, add_div, div_self (Nat.cast_ne_zero.mpr (hblock_pos j hj).ne')]
        have hm'_eq : matchedMenCount st'.engaged = if j ∈ unmMen then m + 1 else m := by
          by_cases hju : j ∈ unmMen
          · rw [if_pos hju]
            have hnone : st.engaged j = none := (Finset.mem_filter.mp hju).2
            have hfilt : (Finset.univ.filter fun b : Fin n => (st'.engaged b).isSome) =
                insert j (Finset.univ.filter fun b : Fin n => (st.engaged b).isSome) := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              dsimp only [st', gsNextState]
              rw [hnone]
              dsimp only
              by_cases hbj : b = j
              · subst hbj; simp
              · simp [hbj]
            have hj_not_in : j ∉ Finset.univ.filter fun b : Fin n => (st.engaged b).isSome := by
              simp [hnone]
            unfold matchedMenCount
            rw [hfilt, Finset.card_insert_of_notMem hj_not_in]
            rfl
          · rw [if_neg hju]
            have hsome : ∃ i', st.engaged j = some i' := by
              cases h : st.engaged j with
              | none => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩) hju
              | some i' => exact ⟨i', rfl⟩
            rcases hsome with ⟨i', hi'⟩
            have hfilt : (Finset.univ.filter fun b : Fin n => (st'.engaged b).isSome) =
                (Finset.univ.filter fun b : Fin n => (st.engaged b).isSome) := by
              ext b
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [st', gsNextState]
              rw [hi']
              dsimp only
              by_cases hpref : M j i < M j i'
              · rw [if_pos hpref]
                by_cases hbj : b = j
                · subst hbj; simp [hi']
                · simp [hbj]
              · rw [if_neg hpref]
            unfold matchedMenCount
            rw [hfilt]
            rfl
        have hst'_hist : st'.hist = Function.update st.hist i (st.hist i ++ [j]) := rfl
        rw [← hst'_hist, hrewrite]
        rw [hm'_eq] at hih
        split_ifs at hih ⊢ <;> linarith
      -- Combine averages over avail
      have htotal_avg :
          (∑ W ∈ compat st.hist,
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) / ((compat st.hist).card : ℝ) =
          (∑ j ∈ avail,
            (∑ W ∈ compat (Function.update st.hist i (st.hist i ++ [j])),
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((compat (Function.update st.hist i (st.hist i ++ [j]))).card : ℝ)) / (avail.card : ℝ) := by
        have heq_r : ∀ j ∈ avail,
            ((compat (Function.update st.hist i (st.hist i ++ [j]))).card : ℝ) =
              ((compat (Function.update st.hist i (st.hist i ++ [j₀]))).card : ℝ) := fun j hj =>
          congrArg Nat.cast (heq_card j hj j₀ hj₀)
        have hrhs : (∑ j ∈ avail,
            (∑ W ∈ compat (Function.update st.hist i (st.hist i ++ [j])),
              (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((compat (Function.update st.hist i (st.hist i ++ [j]))).card : ℝ)) / (avail.card : ℝ) =
            (∑ j ∈ avail,
              ∑ W ∈ compat (Function.update st.hist i (st.hist i ++ [j])),
                (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
                  ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
              ((avail.card : ℝ) * ((compat (Function.update st.hist i (st.hist i ++ [j₀]))).card : ℝ)) := by
          rw [Finset.sum_congr rfl fun j hj => by rw [heq_r j hj], ← Finset.sum_div, div_div, mul_comm]
        rw [hrhs]
        rw [hpart, Finset.sum_biUnion hdisj_bi, ← hpart, hcard_split, Nat.cast_mul]
      rw [htotal_avg]
      have hsum_le : (∑ j ∈ avail,
          (∑ W ∈ compat (Function.update st.hist i (st.hist i ++ [j])),
            (((∑ u : Fin n, ((gsRunAux W M (fuel + 1) st).hist u).length : ℕ) : ℝ) -
              ((∑ u : Fin n, (st.hist u).length : ℕ) : ℝ))) /
            ((compat (Function.update st.hist i (st.hist i ++ [j]))).card : ℝ)) ≤
          (avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
            ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m := by
        calc _ ≤ ∑ j ∈ avail, (1 + if j ∈ unmMen then couponBound n (m + 1) else couponBound n m) :=
              Finset.sum_le_sum havg_step
          _ = (avail.card : ℝ) +
              (∑ j ∈ avail.filter (· ∈ unmMen), couponBound n (m + 1)) +
              (∑ j ∈ avail.filter (· ∉ unmMen), couponBound n m) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
                Finset.sum_ite, add_assoc]
          _ = (avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
              ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m := by
              have hf1 : avail.filter (· ∈ unmMen) = unmMen := by
                ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hunm_sub h, h⟩⟩
              have hf2 : (avail.filter (· ∉ unmMen)).card = avail.card - unmMen.card := by
                have hdisj : Disjoint (avail.filter (· ∈ unmMen)) (avail.filter (· ∉ unmMen)) :=
                  Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
                have hun : avail.filter (· ∈ unmMen) ∪ avail.filter (· ∉ unmMen) = avail := by
                  ext j; by_cases h : j ∈ unmMen <;> simp [h]
                have hc := Finset.card_union_of_disjoint hdisj
                rw [hun, hf1] at hc
                omega
              rw [hf1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hf2,
                Nat.cast_sub (Finset.card_le_card hunm_sub)]
      have hdiv_le : ((avail.card : ℝ) + (unmMen.card : ℝ) * couponBound n (m + 1) +
          ((avail.card : ℝ) - (unmMen.card : ℝ)) * couponBound n m) / (avail.card : ℝ) ≤
          couponBound n m := by
        have hav_rpos : (0 : ℝ) < (avail.card : ℝ) := Nat.cast_pos.mpr havail_pos
        have hav_le_n : (avail.card : ℝ) ≤ (n : ℝ) := by
          rw [havail_card]; exact_mod_cast Nat.sub_le n (st.hist i).length
        have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
        have hcb := couponBound_succ hm_lt_n
        have hunm_r : (unmMen.card : ℝ) = ((n - m : ℕ) : ℝ) := by exact_mod_cast hunm_card
        rw [div_le_iff₀ hav_rpos, hunm_r]
        have hdiff : ((n - m : ℕ) : ℝ) * (couponBound n m - couponBound n (m + 1)) = (n : ℝ) := by
          rw [hcb, add_sub_cancel_right, mul_div_cancel₀ _ hnm_pos.ne']
        nlinarith
      exact (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)).trans hdiv_le

private lemma harmonic_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Ico 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  have hrev : (∑ k ∈ Finset.Ico 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj
      have hlt : j < n := Finset.mem_range.mp hj
      exact ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      congr 2; omega
  rw [hrev]
  clear hrev
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [Finset.sum_range_succ]
      have ihm := ih (by omega)
      have hstep : (1 : ℝ) / ((m' + 1 + 1 : ℕ) : ℝ) ≤
          Real.log ((m' + 1 + 1 : ℕ) : ℝ) - Real.log ((m' + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m' + 1 + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
        have hdiff : ((m' + 1 : ℕ) : ℝ) / ((m' + 1 + 1 : ℕ) : ℝ) - 1 =
            -(1 / ((m' + 1 + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hpos2.ne']
          ring
        linarith
      linarith

private lemma avg_totalProposals_le {n : ℕ} (hn : 1 ≤ n) :
    avg (totalProposals (n := n)) ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) := by
  have hfixed_M : ∀ M : Fin n → Matching n,
      (∑ W : Fin n → Matching n, totalProposals (W, M)) / (Fintype.card (Fin n → Matching n) : ℝ) ≤
        (n : ℝ) * (1 + Real.log (n : ℝ)) := by
    intro M
    have hv0 : validGS M (initGS n) := by
      refine ⟨fun _ => List.nodup_nil, fun _ => Nat.zero_le n, ?_, ?_, ?_⟩ <;> simp [initGS]
    have hcomp_univ : compat (initGS n).hist = Finset.univ := by
      ext W
      simp only [compat, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro i r hr _; simp [initGS] at hr
    have hcard_pos : 0 < (compat (initGS n).hist).card := by
      rw [hcomp_univ, Finset.card_univ]; exact Fintype.card_pos
    have hcc := couponCollector_aux M (n * n) (initGS n) hv0 (by simp [initGS]) hcard_pos
    have hmatched0 : matchedMenCount (initGS n).engaged = 0 := by
      unfold matchedMenCount initGS; simp
    rw [hcomp_univ, Finset.card_univ, hmatched0] at hcc
    have hsum_eq : ∑ W : Fin n → Matching n, totalProposals (W, M) =
        ∑ W ∈ (Finset.univ : Finset (Fin n → Matching n)),
          (((∑ u : Fin n, ((gsRunAux W M (n * n) (initGS n)).hist u).length : ℕ) : ℝ) -
            ((∑ u : Fin n, ((initGS n).hist u).length : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun W _ => ?_
      obtain ⟨-, -, hlen, -⟩ := gsRun_proposerOptimal (W, M)
      have h0 : ∑ u : Fin n, ((initGS n).hist u).length = 0 := by simp [initGS]
      rw [h0, Nat.cast_zero, sub_zero, Nat.cast_sum]
      unfold totalProposals
      refine Finset.sum_congr rfl fun u _ => ?_
      change _ = (((gsRun (W, M)).hist u).length : ℝ)
      rw [hlen u]
      push_cast
      rfl
    rw [hsum_eq]
    refine hcc.trans ?_
    unfold couponBound
    have hpull : ∑ k ∈ Finset.Ico 0 n, (n : ℝ) / ((n - k : ℕ) : ℝ) =
        (n : ℝ) * ∑ k ∈ Finset.Ico 0 n, (1 : ℝ) / ((n - k : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n hn) (Nat.cast_nonneg n)
  unfold avg
  have hcard : (Fintype.card (Profile n) : ℝ) =
      (Fintype.card (Fin n → Matching n) : ℝ) * (Fintype.card (Fin n → Matching n) : ℝ) := by
    simp [Profile, Fintype.card_prod]
  rw [Fintype.sum_prod_type, Finset.sum_comm, hcard, ← div_div, Finset.sum_div]
  have hpos : (0 : ℝ) < (Fintype.card (Fin n → Matching n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin n → Matching n)
  calc (∑ M : Fin n → Matching n,
          (∑ W : Fin n → Matching n, totalProposals (W, M)) / (Fintype.card (Fin n → Matching n) : ℝ)) /
        (Fintype.card (Fin n → Matching n) : ℝ)
      ≤ (∑ _M : Fin n → Matching n, ((n : ℝ) * (1 + Real.log (n : ℝ)))) /
          (Fintype.card (Fin n → Matching n) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun M _ => hfixed_M M) hpos.le
    _ = (n : ℝ) * (1 + Real.log (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos.ne']

-- Section 4: Asymptotic limits closing all three clauses of H4

private lemma tendsto_log_div_sqrt :
    Tendsto (fun k : ℕ => (1 + Real.log ((k + 2 : ℕ) : ℝ)) / ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / ((n : ℝ) ^ ((1 / 2 : ℝ)))) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => (4 : ℝ) / ((n : ℝ) ^ (1 / 4 : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' ?_ ?_ h4
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))
        rw [Real.log_rpow hn_pos] at h
        linarith
      have hrp_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      have hrp_sq : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      calc Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)
          ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg hn_pos.le _)
        _ = 4 / (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← hrp_sq, mul_div_mul_right _ _ hrp_pos.ne']
  have h2 : Tendsto (fun k : ℕ => Real.log ((k + 2 : ℕ) : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) :=
    h1.comp (tendsto_add_atTop_nat 2)
  have h3 : Tendsto (fun k : ℕ => (1 : ℝ) / (((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
    have hrp : Tendsto (fun x : ℝ => x ^ (1 / 2 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have hnat : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
    exact tendsto_const_nhds.div_atTop (hrp.comp hnat)
  have hsum : Tendsto (fun k : ℕ => (1 + Real.log ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    have h := h3.add h2
    simp only [add_zero] at h
    exact h.congr fun k => by rw [add_div]
  refine squeeze_zero (fun k => ?_) (fun k => ?_) hsum
  · have hlog_nn : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
    positivity
  · have hlog_nn : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
    have hsqrt_le : (((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ≤ ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      rw [Real.sqrt_le_left (by positivity)]
      have hsq : k + 2 < (Nat.sqrt (k + 2) + 1) ^ 2 := by
        simpa [sq] using Nat.lt_succ_sqrt (k + 2)
      exact_mod_cast hsq.le
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) hsqrt_le

private lemma tendsto_sqrt_div_n :
    Tendsto (fun k : ℕ => ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (2 : ℝ) / Real.sqrt ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto Real.sqrt atTop atTop := by
      have : Real.sqrt = fun x => x ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
      rw [this]; exact tendsto_rpow_atTop (by norm_num)
    exact tendsto_const_nhds.div_atTop
      (hsq.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h1
  have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hsq_pos : (0 : ℝ) < Real.sqrt ((k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
  have hle1 : (Nat.sqrt (k + 2) : ℝ) ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by positivity) hpos.le, sq]
    exact_mod_cast Nat.sqrt_le (k + 2)
  have hge1 : (1 : ℝ) ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hpos.le]
    exact_mod_cast (by omega : 1 ≤ k + 2)
  have hnum : ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]; linarith
  calc ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
      ≤ (2 * Real.sqrt ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hnum hpos.le
    _ = 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) := by
        have hsq2 : Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) :=
          Real.mul_self_sqrt hpos.le
        field_simp [hpos.ne', hsq_pos.ne']
        linarith

private lemma overlap_nonneg {n : ℕ} (hn : 2 ≤ n) (t : ℕ) : 0 ≤ overlap n t := by
  unfold overlap avg
  have hm_nn : ∀ x : TaggedState n, 0 ≤ matched x := fun x => by
    simp only [matched]; split_ifs <;> norm_num
  have hstep_nn : ∀ x : TaggedState n, 0 ≤ (tagStep^[t]) matched x := by
    intro x
    have h0 : ∀ s, (tagStep^[s]) (fun _ : TaggedState n => (0 : ℝ)) = fun _ => 0 := by
      intro s
      induction s with
      | zero => rfl
      | succ s ihs =>
        simp only [Function.iterate_succ_apply]
        have hz : tagStep (fun _ : TaggedState n => (0 : ℝ)) = fun _ => 0 := by
          ext y; rw [tagStep_eq_avg_distinct hn]; simp
        rw [hz, ihs]
    have := tagStep_iter_mono hn t hm_nn x
    rwa [congrFun (h0 t) x] at this
  exact mul_nonneg (Nat.cast_nonneg n)
    (div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hm_nn x) (hstep_nn x)) (Nat.cast_nonneg _))

private lemma pow_one_sub_inv_le_exp {R : ℝ} (hR : 1 ≤ R) (t : ℕ) :
    (1 - 1 / R) ^ t ≤ Real.exp (-(t : ℝ) / R) := by
  have hR_pos : 0 < R := by linarith
  have hbase_nn : 0 ≤ 1 - 1 / R := by
    have : 1 / R ≤ 1 := by rw [div_le_one hR_pos]; exact hR
    linarith
  have hbase_le : 1 - 1 / R ≤ Real.exp (-(1 / R)) := by
    have := Real.add_one_le_exp (-(1 / R))
    linarith
  calc (1 - 1 / R) ^ t
      ≤ (Real.exp (-(1 / R))) ^ t := pow_le_pow_left₀ hbase_nn hbase_le t
    _ = Real.exp ((t : ℝ) * (-(1 / R))) := (Real.exp_nat_mul _ t).symm
    _ = Real.exp (-(t : ℝ) / R) := by congr 1; ring

private lemma main_H4 : OMA.R_mo_373240_R1.H4 := by
  have herr_tendsto : Tendsto (fun k : ℕ =>
      ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) +
      (1 + Real.log ((k + 2 : ℕ) : ℝ)) / ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_sqrt_div_n.add tendsto_log_div_sqrt
  have hoverlap_exp : ∀ (k t : ℕ),
      overlap (k + 2) t ≤ Real.exp (-(t : ℝ) / relaxation (k + 2)) +
        (((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) +
        (1 + Real.log ((k + 2 : ℕ) : ℝ)) / ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ)) := by
    intro k t
    have hn : 2 ≤ k + 2 := by omega
    have hM : 1 ≤ Nat.sqrt (k + 2) + 1 := by omega
    have h1 := overlap_upper_master hn (Nat.sqrt (k + 2) + 1) hM t
    have h2 := avg_totalProposals_le (n := k + 2) (by omega)
    have hR : 1 ≤ relaxation (k + 2) := by
      unfold relaxation
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hn
      nlinarith
    have h3 := pow_one_sub_inv_le_exp hR t
    have h4 : avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ)) ≤
        (1 + Real.log ((k + 2 : ℕ) : ℝ)) / ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ) := by
      have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hM_pos : (0 : ℝ) < ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ) := by positivity
      calc avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ))
          ≤ (((k + 2 : ℕ) : ℝ) * (1 + Real.log ((k + 2 : ℕ) : ℝ))) /
              (((k + 2 : ℕ) : ℝ) * ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ = (1 + Real.log ((k + 2 : ℕ) : ℝ)) / ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ) :=
            mul_div_mul_left _ _ hn_pos.ne'
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Clause 1: parity
    intro δ hδ
    have hdir_tendsto : Tendsto (fun k : ℕ =>
        2 * (1 + Real.log ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) - 1)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun k : ℕ => (1 + Real.log ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        have h2 : Tendsto (fun k : ℕ => Real.log ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have hsq : Tendsto (fun k : ℕ => (2 : ℝ) / Real.sqrt ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
            have hsr : Tendsto Real.sqrt atTop atTop := by
              have : Real.sqrt = fun x => x ^ (1 / 2 : ℝ) := funext Real.sqrt_eq_rpow
              rw [this]; exact tendsto_rpow_atTop (by norm_num)
            exact tendsto_const_nhds.div_atTop
              (hsr.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
          refine squeeze_zero (fun k => ?_) (fun k => ?_) hsq
          · have hlog_nn : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
            positivity
          · have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
            have hsr_pos : (0 : ℝ) < Real.sqrt ((k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
            have hlog_le : Real.log ((k + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
              have h := Real.log_le_sub_one_of_pos hsr_pos
              rw [Real.log_sqrt hn_pos.le] at h
              linarith
            have hsq2 : Real.sqrt ((k + 2 : ℕ) : ℝ) * Real.sqrt ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) :=
              Real.mul_self_sqrt hn_pos.le
            calc Real.log ((k + 2 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)
                ≤ (2 * Real.sqrt ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right hlog_le hn_pos.le
              _ = 2 / Real.sqrt ((k + 2 : ℕ) : ℝ) := by
                  field_simp [hn_pos.ne', hsr_pos.ne']
                  linarith
        simpa [add_div] using h1.add h2
      have h4 := hlog.const_mul (4 : ℝ)
      simp only [mul_zero] at h4
      refine squeeze_zero (fun k => ?_) (fun k => ?_) h4
      · have hlog_nn : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
        have hnm1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by
          have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
          linarith
        positivity
      · have hlog_nn : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
        have hn2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
        have hnm1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by linarith
        have hhalf : ((k + 2 : ℕ) : ℝ) / 2 ≤ ((k + 2 : ℕ) : ℝ) - 1 := by linarith
        calc 2 * (1 + Real.log ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) - 1)
            ≤ 2 * (1 + Real.log ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
          _ = 4 * ((1 + Real.log ((k + 2 : ℕ) : ℝ)) / ((k + 2 : ℕ) : ℝ)) := by ring
    filter_upwards [hdir_tendsto.eventually (gt_mem_nhds hδ)] with k hk t
    have hpar := overlap_parity_bound (n := k + 2) (by omega) t
    have hdir := dirichlet_matched_le (n := k + 2) (by omega)
    have hcc := avg_totalProposals_le (n := k + 2) (by omega)
    have hn_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hnm1_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      linarith
    have hle : 2 * avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) ≤
        2 * (1 + Real.log ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) - 1) := by
      calc 2 * avg (totalProposals (n := k + 2)) / (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))
          ≤ 2 * (((k + 2 : ℕ) : ℝ) * (1 + Real.log ((k + 2 : ℕ) : ℝ))) /
              (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcc (by positivity)) (by positivity)
        _ = 2 * (1 + Real.log ((k + 2 : ℕ) : ℝ)) / (((k + 2 : ℕ) : ℝ) - 1) := by
            field_simp [hn_pos.ne', hnm1_pos.ne']
    linarith
  · -- Clause 2: exponential upper bound at ticks (k + 2) c
    intro c hc δ hδ
    have hrel_inf : Tendsto (fun k : ℕ => relaxation (k + 2)) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ => ((k + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      refine tendsto_atTop_mono (fun k => ?_) h1
      unfold relaxation
      have : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      nlinarith
    have hexp_lim : Tendsto (fun k : ℕ => Real.exp (-c + 1 / relaxation (k + 2))) atTop (𝓝 (Real.exp (-c))) := by
      have hinv : Tendsto (fun k : ℕ => 1 / relaxation (k + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hrel_inf
      have hadd := tendsto_const_nhds (x := -c) |>.add hinv
      simp only [add_zero] at hadd
      exact (Real.continuous_exp.tendsto (-c)).comp hadd
    filter_upwards [hexp_lim.eventually (gt_mem_nhds (by linarith : Real.exp (-c) < Real.exp (-c) + δ / 2)),
        herr_tendsto.eventually (gt_mem_nhds (half_pos hδ))] with k hk1 hk2
    have h1 := hoverlap_exp k (ticks (k + 2) c)
    have hR_pos : 0 < relaxation (k + 2) := relaxation_pos (by omega)
    have hfloor : c * relaxation (k + 2) - 1 < (ticks (k + 2) c : ℝ) :=
      Nat.sub_one_lt_floor (c * relaxation (k + 2))
    have harg : -((ticks (k + 2) c : ℝ)) / relaxation (k + 2) ≤ -c + 1 / relaxation (k + 2) := by
      rw [div_le_iff₀ hR_pos]
      have : (-c + 1 / relaxation (k + 2)) * relaxation (k + 2) = -(c * relaxation (k + 2) - 1) := by
        field_simp [hR_pos.ne']
        ring
      linarith
    have hexp_le : Real.exp (-((ticks (k + 2) c : ℝ)) / relaxation (k + 2)) ≤
        Real.exp (-c + 1 / relaxation (k + 2)) := Real.exp_le_exp.mpr harg
    linarith
  · -- Clause 3: late decorrelation
    intro t ht
    have hexp_zero : Tendsto (fun k : ℕ => Real.exp (-((t k : ℝ)) / relaxation (k + 2))) atTop (𝓝 0) := by
      have hneg : Tendsto (fun k : ℕ => -((t k : ℝ) / relaxation (k + 2))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ht
      have hcomp := Real.tendsto_exp_atBot.comp hneg
      exact hcomp.congr fun k => by simp only [Function.comp_apply, neg_div]
    have htot : Tendsto (fun k : ℕ => Real.exp (-((t k : ℝ)) / relaxation (k + 2)) +
        (((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) +
        (1 + Real.log ((k + 2 : ℕ) : ℝ)) / ((Nat.sqrt (k + 2) + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using hexp_zero.add herr_tendsto
    exact squeeze_zero (fun k => overlap_nonneg (by omega) (t k)) (fun k => hoverlap_exp k (t k)) htot

end OMA.Proof_mo_373240_R1_H4

theorem OMA.solution : OMA.R_mo_373240_R1.H4 :=
  OMA.Proof_mo_373240_R1_H4.main_H4
