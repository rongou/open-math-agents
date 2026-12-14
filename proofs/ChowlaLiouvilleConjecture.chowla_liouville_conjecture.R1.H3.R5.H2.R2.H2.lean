import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H2_R2
import Mathlib
-- Credit: @AgenticEdge-CA
-- solved in proofs/ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H1.R2.H2.lean (LTS bf204ed). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf204edbd8f018961701389f90d6e2c886ad5dc6/proofs/ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1.H1.R2.H2.lean (via LTS Wiki)

-- adapted from proofs/ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R4.H3.lean by @xor2k

/-!
In the entropy-decrement argument of Tao and Teräväinen, the prime residues
can be revealed one at a time. For a periodic binary sequence, reveal the prime residues in increasing order and
measure the conditional entropy of a block whose length grows dyadically with the
prime. Each discrepancy charges a decrease in conditional entropy per site.
-/

open scoped BigOperators Classical

namespace OMA.ChowlaCesaro
noncomputable section

private def fiber {Ω α : Type*} (S : Finset Ω) (X : Ω → α) (x : α) : Finset Ω :=
  S.filter (fun n => X n = x)

@[simp] private lemma mem_fiber {Ω α : Type*} {S : Finset Ω} {X : Ω → α} {x : α} {n : Ω} :
    n ∈ fiber S X x ↔ n ∈ S ∧ X n = x := by
  classical
  exact Finset.mem_filter (p := fun m => X m = x)

private lemma fiber_card_pos {Ω α : Type*} {S : Finset Ω} {X : Ω → α} {n : Ω}
    (hn : n ∈ S) : 0 < (fiber S X (X n)).card :=
  Finset.card_pos.mpr ⟨n, mem_fiber.mpr ⟨hn, rfl⟩⟩

private lemma sum_fibers {Ω α : Type*} (S : Finset Ω) (X : Ω → α) (f : Ω → ℝ) :
    ∑ x ∈ S.image X, ∑ n ∈ fiber S X x, f n = ∑ n ∈ S, f n := by
  classical
  exact Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem X hn) f

private lemma sum_fiber_card {Ω α : Type*} (S : Finset Ω) (X : Ω → α) :
    ∑ x ∈ S.image X, ((fiber S X x).card : ℝ) = S.card := by
  classical
  simpa using sum_fibers S X (fun _ => 1)

private lemma sum_on_fiber {Ω α : Type*} {S : Finset Ω} {X : Ω → α} {x : α}
    (f : α → ℝ) :
    ∑ n ∈ fiber S X x, f (X n) = (fiber S X x).card * f x := by
  calc
    _ = ∑ _n ∈ fiber S X x, f x := Finset.sum_congr rfl fun n hn =>
      congrArg f (mem_fiber.mp hn).2
    _ = _ := by simp

private lemma fiber_pair {Ω α β : Type*} (S : Finset Ω) (X : Ω → α) (Y : Ω → β) (n : Ω) :
    fiber (fiber S Y (Y n)) X (X n) = fiber S (fun m => (X m, Y m)) (X n, Y n) := by
  ext m
  simp [and_assoc, and_comm]

private lemma sum_comp_fiber {Ω α : Type*} (S : Finset Ω) (X : Ω → α) (f : α → ℝ) :
    ∑ n ∈ S, f (X n) = ∑ x ∈ S.image X, (fiber S X x).card * f x := by
  calc
    _ = ∑ x ∈ S.image X, ∑ n ∈ fiber S X x, f (X n) := (sum_fibers S X _).symm
    _ = _ := Finset.sum_congr rfl fun _ _ => sum_on_fiber f

/-- The expected logarithm of any probability assignment is bounded by the
expected logarithm of the empirical probabilities. -/
private lemma gibbs {Ω α : Type*} (S : Finset Ω) (X : Ω → α) (w : α → ℝ)
    (hw : ∀ n ∈ S, 0 < w (X n)) (hs : ∑ x ∈ S.image X, w x ≤ 1) :
    ∑ n ∈ S, Real.log (w (X n)) ≤
      ∑ n ∈ S, (Real.log (fiber S X (X n)).card - Real.log S.card) := by
  classical
  rw [sum_comp_fiber S X (fun x => Real.log (w x)),
    sum_comp_fiber S X (fun x => Real.log (fiber S X x).card - Real.log S.card)]
  have hpoint : ∀ x ∈ S.image X,
      ((fiber S X x).card : ℝ) * Real.log (w x) -
          (fiber S X x).card * (Real.log (fiber S X x).card - Real.log S.card) ≤
        (S.card : ℝ) * w x - (fiber S X x).card := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have hc : (0 : ℝ) < (fiber S X (X n)).card := by exact_mod_cast fiber_card_pos hn
    have hS : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr ⟨n, hn⟩
    have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hS (hw n hn)) hc)
    rw [Real.log_div (mul_pos hS (hw n hn)).ne' hc.ne',
      Real.log_mul hS.ne' (hw n hn).ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hc.le
    have he : (fiber S X (X n)).card * (S.card * w (X n) / (fiber S X (X n)).card) =
        (S.card : ℝ) * w (X n) := by field_simp
    simp only [mul_sub, he, mul_one] at h'
    linarith
  have hh := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_fiber_card] at hh
  have hle := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) S.card)
  linarith

private def logFiber {Ω α : Type*} [Fintype Ω] (X : Ω → α) (n : Ω) : ℝ :=
  Real.log (fiber Finset.univ X (X n)).card

private def condEntropy {Ω α β : Type*} [Fintype Ω] (X : Ω → α) (Y : Ω → β) : ℝ :=
  ∑ n, (logFiber Y n - logFiber (fun m => (X m, Y m)) n)

private lemma logFiber_congr {Ω α β : Type*} [Fintype Ω] {X : Ω → α} {Y : Ω → β}
    (h : ∀ n m, X m = X n ↔ Y m = Y n) (n : Ω) : logFiber X n = logFiber Y n := by
  unfold logFiber
  apply congrArg Real.log
  congr 1
  apply congrArg Finset.card
  ext m
  simp [h n m]

private lemma nonneg_condEntropy {Ω α β : Type*} [Fintype Ω] (X : Ω → α) (Y : Ω → β) :
    0 ≤ condEntropy X Y := by
  apply Finset.sum_nonneg
  intro n _
  apply sub_nonneg.mpr
  apply Real.log_le_log
  · exact_mod_cast fiber_card_pos (X := fun m => (X m, Y m)) (Finset.mem_univ n)
  · exact_mod_cast Finset.card_le_card (show
        fiber Finset.univ (fun m => (X m, Y m)) (X n, Y n) ⊆ fiber Finset.univ Y (Y n) by
      intro m hm
      exact mem_fiber.mpr ⟨Finset.mem_univ m, congrArg Prod.snd (mem_fiber.mp hm).2⟩)

private lemma conditional_gibbs {Ω α β : Type*} [Fintype Ω]
    (X : Ω → α) (Y : Ω → β) (w : β → α → ℝ)
    (hw : ∀ n, 0 < w (Y n) (X n))
    (hs : ∀ y, ∑ x ∈ (fiber Finset.univ Y y).image X, w y x ≤ 1) :
    ∑ n, Real.log (w (Y n) (X n)) ≤ -condEntropy X Y := by
  classical
  unfold condEntropy
  rw [← Finset.sum_neg_distrib, ← sum_fibers Finset.univ Y, ← sum_fibers Finset.univ Y]
  apply Finset.sum_le_sum
  intro y _
  let S := fiber Finset.univ Y y
  have hy : ∀ n ∈ S, Y n = y := fun _ h => (mem_fiber.mp h).2
  calc
    _ = ∑ n ∈ S, Real.log (w y (X n)) :=
      Finset.sum_congr rfl fun n hn => by rw [hy n hn]
    _ ≤ ∑ n ∈ S, (Real.log (fiber S X (X n)).card - Real.log S.card) :=
      gibbs S X (w y) (fun n hn => by rw [← hy n hn]; exact hw n) (hs y)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [S]
      rw [← hy n hn, fiber_pair]
      simp [logFiber, neg_sub]

private lemma condEntropy_le_card {Ω α β : Type*} [Fintype Ω] [Fintype α] [Nonempty α]
    (X : Ω → α) (Y : Ω → β) :
    condEntropy X Y ≤ Fintype.card Ω * Real.log (Fintype.card α) := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have h := conditional_gibbs X Y (fun _ _ => 1 / (Fintype.card α : ℝ))
    (fun _ => one_div_pos.mpr hα) (fun y => by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      exact (div_le_one hα).mpr (by exact_mod_cast Finset.card_le_univ _))
  simp only [Real.log_div one_ne_zero hα.ne', Real.log_one, zero_sub, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_neg] at h
  linarith

private lemma condEntropy_condition {Ω α β γ : Type*} [Fintype Ω]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    condEntropy X (fun n => (Y n, Z n)) ≤ condEntropy X Y := by
  classical
  let R := fun y => fiber Finset.univ Y y
  let w := fun y x => ((fiber (R y) X x).card : ℝ) / (R y).card
  have hw : ∀ n, 0 < w (Y n) (X n) := by
    intro n
    exact div_pos (by exact_mod_cast fiber_card_pos (X := X) (mem_fiber.mpr ⟨Finset.mem_univ n, rfl⟩))
      (by exact_mod_cast fiber_card_pos (X := Y) (Finset.mem_univ n))
  have hs : ∀ y : β × γ,
      ∑ x ∈ (fiber Finset.univ (fun n => (Y n, Z n)) y).image X, w y.1 x ≤ 1 := by
    intro y
    have hsub : (fiber Finset.univ (fun n => (Y n, Z n)) y).image X ⊆ (R y.1).image X := by
      apply Finset.image_subset_image
      intro n hn
      exact mem_fiber.mpr ⟨Finset.mem_univ n, congrArg Prod.fst (mem_fiber.mp hn).2⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by dsimp [w]; positivity)).trans ?_
    dsimp [w]
    rw [← Finset.sum_div, sum_fiber_card]
    exact div_self_le_one _
  have h := conditional_gibbs X (fun n => (Y n, Z n)) (fun y x => w y.1 x) hw hs
  have he : ∀ n : Ω, Real.log (w (Y n) (X n)) =
      -(logFiber Y n - logFiber (fun m => (X m, Y m)) n) := by
    intro n
    have hn : n ∈ R (Y n) := mem_fiber.mpr ⟨Finset.mem_univ n, rfl⟩
    dsimp [w, R]
    rw [Real.log_div (by exact_mod_cast (fiber_card_pos (X := X) hn).ne')
      (by exact_mod_cast (fiber_card_pos (X := Y) (Finset.mem_univ n)).ne'), fiber_pair]
    simp [logFiber, neg_sub]
  simp only [he, Finset.sum_neg_distrib] at h
  change -condEntropy X Y ≤ _ at h
  linarith

private lemma condEntropy_chain {Ω α β γ : Type*} [Fintype Ω]
    (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    condEntropy (fun n => (X n, Z n)) Y =
      condEntropy X Y + condEntropy Z (fun n => (Y n, X n)) := by
  unfold condEntropy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have h1 := logFiber_congr (X := fun m => (X m, Y m)) (Y := fun m => (Y m, X m))
    (by intro i j; simp [and_comm]) n
  have h2 := logFiber_congr (X := fun m => ((X m, Z m), Y m))
    (Y := fun m => (Z m, Y m, X m))
    (by intro i j; simp [and_comm, and_left_comm, and_assoc]) n
  linarith

private lemma condEntropy_subadd {Ω α β γ : Type*} [Fintype Ω]
    (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    condEntropy (fun n => (X n, Z n)) Y ≤ condEntropy X Y + condEntropy Z Y := by
  rw [condEntropy_chain]
  gcongr
  exact condEntropy_condition Z Y X

private lemma logFiber_comp_perm {Ω α : Type*} [Fintype Ω] (X : Ω → α) (e : Ω ≃ Ω) (n : Ω) :
    logFiber (X ∘ e) n = logFiber X (e n) := by
  unfold logFiber
  apply congrArg Real.log
  congr 1
  apply Finset.card_bij (fun m _ => e m)
  · intro m hm
    simpa using hm
  · intro i _ j _ h
    exact e.injective h
  · intro m hm
    refine ⟨e.symm m, ?_, e.apply_symm_apply m⟩
    simpa using hm

private lemma condEntropy_comp_perm {Ω α β : Type*} [Fintype Ω]
    (X : Ω → α) (Y : Ω → β) (e : Ω ≃ Ω) :
    condEntropy (X ∘ e) (Y ∘ e) = condEntropy X Y := by
  unfold condEntropy
  change (∑ n, (logFiber (Y ∘ e) n - logFiber ((fun m => (X m, Y m)) ∘ e) n)) = _
  simp_rw [logFiber_comp_perm]
  exact e.sum_comp (fun n => logFiber Y n - logFiber (fun m => (X m, Y m)) n)

private lemma condEntropy_congr {Ω α β γ δ : Type*} [Fintype Ω]
    {X : Ω → α} {X' : Ω → β} {Y : Ω → γ} {Y' : Ω → δ}
    (hX : ∀ n m, X m = X n ↔ X' m = X' n)
    (hY : ∀ n m, Y m = Y n ↔ Y' m = Y' n) :
    condEntropy X Y = condEntropy X' Y' := by
  unfold condEntropy
  apply Finset.sum_congr rfl
  intro n _
  rw [logFiber_congr hY, logFiber_congr (X := fun m => (X m, Y m))
    (Y := fun m => (X' m, Y' m)) (by intro i j; simp [hX i j, hY i j])]

private lemma log_weight_lower {t u : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) (hu : |u| ≤ 2) :
    0 < 1 + t * u ∧ t * u - 8 * t ^ 2 ≤ Real.log (1 + t * u) := by
  have hlo := mul_le_mul_of_nonneg_left (abs_le.mp hu).1 ht
  have hhi := mul_le_mul_of_nonneg_left (abs_le.mp hu).2 ht
  have hp : 0 < 1 + t * u := by linarith
  refine ⟨hp, ?_⟩
  have hs : (t * u) ^ 2 ≤ (2 * t) ^ 2 := by
    have := mul_nonneg (show 0 ≤ 2 * t - t * u by linarith)
      (show 0 ≤ 2 * t + t * u by linarith)
    nlinarith only [this]
  have hq : (t * u) ^ 2 / (1 + t * u) ≤ 8 * t ^ 2 := by
    apply (div_le_iff₀ hp).mpr
    have := mul_nonneg (sq_nonneg t) (show 0 ≤ 1 / 2 + t * u by linarith)
    nlinarith only [hs, this]
  have he : 1 - (1 + t * u)⁻¹ = t * u - (t * u) ^ 2 / (1 + t * u) := by
    field_simp
    ring
  have h := Real.one_sub_inv_le_log_of_pos hp
  rw [he] at h
  linarith

/-- Revealing a uniform residue charges the conditional entropy for any bounded
test of that residue and the block, centered in the residue variable. -/
private lemma entropy_charge {Ω α β ρ : Type*} [Fintype Ω] [Fintype ρ] [Nonempty ρ]
    (X : Ω → α) (Y : Ω → β) (R : Ω → ρ)
    (hR : ∀ n, logFiber Y n - logFiber (fun m => (R m, Y m)) n = Real.log (Fintype.card ρ))
    (F : α → ρ → ℝ) (hzero : ∀ x, ∑ r, F x r = 0) (hF : ∀ x r, |F x r| ≤ 2)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) :
    t * (∑ n, F (X n) (R n)) ≤
      condEntropy X Y - condEntropy X (fun n => (Y n, R n)) + (Fintype.card Ω : ℝ) * (8 * t ^ 2) := by
  have hρ : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast Fintype.card_pos
  let w := fun (y : β × α) (r : ρ) => (1 + t * F y.2 r) / (Fintype.card ρ : ℝ)
  have hw (y : β × α) (r : ρ) : 0 < w y r :=
    div_pos (log_weight_lower ht ht' (hF y.2 r)).1 hρ
  have hw₁ (y : β × α) : ∑ r, w y r = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero]
    simp [hρ.ne']
  have hg := conditional_gibbs R (fun n => (Y n, X n)) w
    (fun n => hw _ _) (fun y => (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun r _ _ => (hw y r).le)).trans_eq (hw₁ y))
  have hl : ∀ n : Ω, t * F (X n) (R n) - 8 * t ^ 2 - Real.log (Fintype.card ρ) ≤
      Real.log (w (Y n, X n) (R n)) := by
    intro n
    dsimp [w]
    rw [Real.log_div (log_weight_lower ht ht' (hF (X n) (R n))).1.ne' hρ.ne']
    exact sub_le_sub_right (log_weight_lower ht ht' (hF (X n) (R n))).2 _
  have hh := (Finset.sum_le_sum (fun n (_ : n ∈ Finset.univ) => hl n)).trans hg
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have h₁ := condEntropy_chain X R Y
  have h₂ := condEntropy_chain R X Y
  rw [condEntropy_congr (X := fun n => (X n, R n)) (X' := fun n => (R n, X n))
    (Y := Y) (Y' := Y) (by intro i j; simp [and_comm]) (fun _ _ => Iff.rfl)] at h₁
  have h₃ : condEntropy R Y = (Fintype.card Ω : ℝ) * Real.log (Fintype.card ρ) := by
    unfold condEntropy
    simp [hR]
  linarith

private def residue {M d : ℕ} (h : d ∣ M) : ZMod M →+* ZMod d :=
  ZMod.castHom h (ZMod d)

private lemma residue_crt {M d p : ℕ} [NeZero M] (h : d * p ∣ M) (hc : d.Coprime p)
    (hd : d ∣ M) (hp : p ∣ M) (n m : ZMod M) :
    residue h m = residue h n ↔ (residue hp m, residue hd m) = (residue hp n, residue hd n) := by
  have he (z : ZMod M) : ZMod.chineseRemainder hc (residue h z) = (residue hd z, residue hp z) := by
    rw [← ZMod.natCast_zmod_val z]
    simp only [map_natCast]
    rfl
  rw [← (ZMod.chineseRemainder hc).injective.eq_iff, he, he]
  simp [and_comm]

private lemma card_uniform_fiber {G A : Type*} [Fintype G] [Fintype A]
    [AddCommGroup G] [AddCommGroup A] (Y : G →+ A) (hy : Function.Surjective Y) (n : G) :
    (fiber Finset.univ Y (Y n)).card * Fintype.card A = Fintype.card G := by
  have hc : ∀ a, (fiber Finset.univ Y a).card = (fiber Finset.univ Y (Y n)).card := by
    intro a
    obtain ⟨w, hw⟩ := hy (a - Y n)
    symm
    apply Finset.card_bij (fun m _ => m + w)
    · intro m hm
      simp only [mem_fiber, Finset.mem_univ, true_and, map_add] at hm ⊢
      rw [hm, hw]
      abel
    · intro i _ j _ hij
      exact add_right_cancel hij
    · intro b hb
      refine ⟨b - w, ?_, by abel⟩
      simp only [mem_fiber, Finset.mem_univ, true_and, map_sub] at hb ⊢
      rw [hb, hw]
      abel
  have h := Finset.card_eq_sum_card_fiberwise (f := Y) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  change Finset.univ.card = ∑ a : A, (fiber Finset.univ Y a).card at h
  rw [Finset.card_univ] at h
  simpa [hc, mul_comm] using h.symm

private lemma residue_charge {M d p : ℕ} [NeZero M] [NeZero d] [NeZero p]
    (h : d * p ∣ M) (hc : d.Coprime p) (hd : d ∣ M) (hp : p ∣ M) (n : ZMod M) :
    logFiber (residue hd) n - logFiber (fun m => (residue hp m, residue hd m)) n =
      Real.log (Fintype.card (ZMod p)) := by
  let : NeZero (d * p) := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne p)⟩
  rw [← logFiber_congr (residue_crt h hc hd hp), ZMod.card]
  have h₁ := card_uniform_fiber (residue hd).toAddMonoidHom (ZMod.castHom_surjective hd) n
  have h₂ := card_uniform_fiber (residue h).toAddMonoidHom (ZMod.castHom_surjective h) n
  simp only [ZMod.card] at h₁ h₂
  change (fiber Finset.univ (residue hd) (residue hd n)).card * d = M at h₁
  change (fiber Finset.univ (residue h) (residue h n)).card * (d * p) = M at h₂
  have he : (fiber Finset.univ (residue hd) (residue hd n)).card =
      (fiber Finset.univ (residue h) (residue h n)).card * p := by
    apply Nat.eq_of_mul_eq_mul_right (NeZero.pos d)
    rw [h₁, mul_assoc, mul_comm p d, h₂]
  unfold logFiber
  rw [he, Nat.cast_mul, Real.log_mul
    (by exact_mod_cast (fiber_card_pos (X := residue h) (Finset.mem_univ n)).ne')
    (by exact_mod_cast NeZero.ne p)]
  ring

private def block {M : ℕ} (f : ZMod M → Bool) (L : ℕ) (n : ZMod M) : Fin L → Bool :=
  fun i => f (n + (i.val : ZMod M))

private lemma block_double {M : ℕ} [NeZero M] {d : ℕ} (h : d ∣ M)
    (f : ZMod M → Bool) (L : ℕ) :
    condEntropy (block f (L + L)) (residue h) ≤ 2 * condEntropy (block f L) (residue h) := by
  let e := Equiv.addRight (L : ZMod M)
  let X := block f L
  have he : condEntropy (X ∘ e) (residue h) = condEntropy X (residue h) := by
    calc
      _ = condEntropy (X ∘ e) ((residue h) ∘ e) := by
        apply condEntropy_congr (fun _ _ => Iff.rfl)
        intro n m
        change residue h m = residue h n ↔ residue h (m + L) = residue h (n + L)
        simp only [map_add, add_left_inj]
      _ = _ := condEntropy_comp_perm X (residue h) e
  have hblock (n m : ZMod M) :
      block f (L + L) m = block f (L + L) n ↔ (X m, (X ∘ e) m) = (X n, (X ∘ e) n) := by
    simp only [Prod.mk.injEq, funext_iff]
    constructor
    · intro hj
      refine ⟨fun i => hj (Fin.castAdd L i), ?_⟩
      intro i
      simpa [X, e, block, Nat.cast_add, add_assoc, add_comm] using hj (Fin.natAdd L i)
    · rintro ⟨h₁, h₂⟩ i
      by_cases hi : i.val < L
      · exact h₁ ⟨i.val, hi⟩
      · let j : Fin L := ⟨i.val - L, by omega⟩
        have hji : L + j.val = i.val := by dsimp [j]; omega
        have hjc : (L : ZMod M) + (j.val : ZMod M) = (i.val : ZMod M) := by
          rw [← Nat.cast_add, hji]
        have hj := h₂ j
        change f (m + L + j.val) = f (n + L + j.val) at hj
        simpa only [block, add_assoc, hjc] using hj
  rw [condEntropy_congr hblock (fun _ _ => Iff.rfl)]
  simpa only [X, he, two_mul] using condEntropy_subadd X (X ∘ e) (residue h)

private def entropyRate {M : ℕ} [NeZero M] {d : ℕ} (h : d ∣ M)
    (f : ZMod M → Bool) (B j : ℕ) : ℝ :=
  condEntropy (block f (B * 2 ^ j)) (residue h) / ((M : ℝ) * (B * 2 ^ j : ℕ))

private lemma entropyRate_nonneg {M : ℕ} [NeZero M] {d : ℕ} (h : d ∣ M)
    (f : ZMod M → Bool) (B j : ℕ) : 0 ≤ entropyRate h f B j :=
  div_nonneg (nonneg_condEntropy _ _) (by positivity)

private lemma entropyRate_le {M : ℕ} [NeZero M] {d : ℕ} (h : d ∣ M)
    (f : ZMod M → Bool) {B : ℕ} (hB : 0 < B) (j : ℕ) :
    entropyRate h f B j ≤ Real.log 2 := by
  let L : ℕ := B * 2 ^ j
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := NeZero.pos M
  have h₀ := condEntropy_le_card (block f L) (residue h)
  simp only [ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h₀
  exact (div_le_iff₀ (by positivity : 0 < (M : ℝ) * L)).mpr (by linarith only [h₀])

private lemma entropyRate_antitone {M : ℕ} [NeZero M] {d : ℕ} (h : d ∣ M)
    (f : ZMod M → Bool) {B : ℕ} (hB : 0 < B) : Antitone (entropyRate h f B) := by
  apply antitone_nat_of_succ_le
  intro j
  let L : ℕ := B * 2 ^ j
  have hL : 0 < L := by dsimp [L]; positivity
  have hM : 0 < M := NeZero.pos M
  have htwo : B * 2 ^ (j + 1) = L + L := by simp [L, pow_succ, Nat.mul_two, Nat.mul_add]
  unfold entropyRate
  rw [htwo]
  change condEntropy (block f (L + L)) (residue h) / ((M : ℝ) * ((L + L : ℕ) : ℝ)) ≤
    condEntropy (block f L) (residue h) / ((M : ℝ) * L)
  have hden : (M : ℝ) * ((L + L : ℕ) : ℝ) = 2 * ((M : ℝ) * L) := by push_cast; ring
  rw [hden, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  rw [mul_comm]
  exact block_double h f L

private def bitValue (x : Bool) : ℝ := if x then 1 else -1

@[simp] private lemma abs_bitValue (x : Bool) : |bitValue x| = 1 := by cases x <;> simp [bitValue]

private def corr {G : Type*} [Add G] [NatCast G] {k : ℕ}
    (f : G → ℝ) (s : Fin k → ℕ) (p : ℕ) (n : G) : ℝ :=
  f n * ∏ i : Fin k, f (n + ((p * s i : ℕ) : G))

private lemma abs_corr_le {G : Type*} [Add G] [NatCast G] {k : ℕ}
    {f : G → ℝ} (hf : ∀ n, |f n| ≤ 1) (s : Fin k → ℕ) (p : ℕ) (n : G) :
    |corr f s p n| ≤ 1 := by
  rw [corr, abs_mul, Finset.abs_prod]
  exact (mul_le_mul (hf _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => hf _))
    (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one).trans_eq (one_mul 1)

private def readBlock {L : ℕ} (x : Fin L → Bool) (j : ℕ) : ℝ :=
  bitValue (if h : j < L then x ⟨j, h⟩ else false)

private lemma corr_block {M L p k : ℕ} [NeZero M] [NeZero p] (f : ZMod M → Bool)
    (s : Fin k → ℕ) (hL : ∀ i, p * (1 + s i) ≤ L) (hLp : p ≤ L)
    (n : ZMod M) (r : ZMod p) :
    corr (readBlock (block f L n)) s p r.val = corr (bitValue ∘ f) s p (n + (r.val : ZMod M)) := by
  have hr : r.val < p := ZMod.val_lt r
  have hrL : r.val < L := hr.trans_le hLp
  have hs (i : Fin k) : r.val + p * s i < L := by
    calc
      _ < p + p * s i := Nat.add_lt_add_right hr _
      _ = p * (1 + s i) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ L := hL i
  simp [corr, readBlock, hrL, hs, block, Nat.cast_add, add_assoc]

private def blockTest {L p k : ℕ} [NeZero p] (s : Fin k → ℕ)
    (x : Fin L → Bool) (r : ZMod p) : ℝ :=
  corr (readBlock x) s p (-r).val - (∑ q : ZMod p, corr (readBlock x) s p q.val) / p

private lemma blockTest_centered {L p k : ℕ} [NeZero p] (s : Fin k → ℕ)
    (x : Fin L → Bool) : ∑ r : ZMod p, blockTest s x r = 0 := by
  unfold blockTest
  have he : (∑ r : ZMod p, corr (readBlock x) s p (-r).val) =
      ∑ r : ZMod p, corr (readBlock x) s p r.val :=
    Equiv.sum_comp (Equiv.neg (ZMod p)) (fun r => corr (readBlock x) s p r.val)
  rw [Finset.sum_sub_distrib, he]
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_div_cancel₀ _ hp, sub_self]

private lemma blockTest_bounded {L p k : ℕ} [NeZero p] (s : Fin k → ℕ)
    (x : Fin L → Bool) (r : ZMod p) : |blockTest s x r| ≤ 2 := by
  have h (q : ZMod p) : |corr (readBlock x) s p q.val| ≤ 1 :=
    abs_corr_le (by intro n; simp [readBlock]) s p q.val
  have hsum : |∑ q : ZMod p, corr (readBlock x) s p q.val| ≤ p := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [ZMod.card] using Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => h q)
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have havg : |(∑ q : ZMod p, corr (readBlock x) s p q.val) / (p : ℝ)| ≤ 1 := by
    rwa [abs_div, abs_of_pos hp, div_le_one hp]
  exact (abs_sub _ _).trans ((add_le_add (h (-r)) havg).trans_eq (by norm_num))

private def cyclicDisc {M k : ℕ} [NeZero M] (f : ZMod M → Bool) (s : Fin k → ℕ)
    (p : ℕ) : ℝ :=
  if h : p ∣ M then
    (∑ n : ZMod M, ((p : ℝ) * (if residue h n + 1 = 0 then 1 else 0) - 1) *
      corr (bitValue ∘ f) s p n) / M
  else 0

private lemma sum_blockTest {M L p k : ℕ} [NeZero M] [NeZero p] (f : ZMod M → Bool)
    (s : Fin k → ℕ) (hL : ∀ i, p * (1 + s i) ≤ L) (hLp : p ≤ L) (hp : p ∣ M) :
    ∑ n : ZMod M, blockTest s (block f L n) (residue hp n + 1) =
      (M : ℝ) * cyclicDisc f s p := by
  let C := corr (bitValue ∘ f) s p
  let R := fun n => residue hp n + 1
  have hR (n : ZMod M) (r : ZMod p) :
      R (n + (r.val : ZMod M)) = R n + r := by
    dsimp [R]
    rw [map_add, map_natCast, ZMod.natCast_zmod_val]
    abel
  have hS (n : ZMod M) :
      C (n + ((-R n).val : ZMod M)) =
      ∑ r : ZMod p, if R (n + (r.val : ZMod M)) = 0 then C (n + (r.val : ZMod M)) else 0 := by
    simp only [hR, add_eq_zero_iff_eq_neg', Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hconst (g : ZMod M → ℝ) :
      (∑ n : ZMod M, ∑ r : ZMod p, g (n + (r.val : ZMod M))) = p * ∑ n, g n := by
    rw [Finset.sum_comm]
    have he (r : ZMod p) : (∑ n : ZMod M, g (n + (r.val : ZMod M))) = ∑ n, g n :=
      Equiv.sum_comp (Equiv.addRight (r.val : ZMod M)) g
    simp only [he, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  simp only [blockTest, corr_block f s hL hLp]
  change (∑ n, (C (n + ((-R n).val : ZMod M)) -
    (∑ r : ZMod p, C (n + (r.val : ZMod M))) / p)) = _
  rw [Finset.sum_sub_distrib]
  simp_rw [hS]
  rw [hconst (fun n => if R n = 0 then C n else 0), ← Finset.sum_div, hconst C,
    mul_div_cancel_left₀ _ hp']
  unfold cyclicDisc
  rw [dif_pos hp, mul_div_cancel₀ _ hM']
  change _ = ∑ n, (((p : ℝ) * (if R n = 0 then 1 else 0)) - 1) * C n
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> simp

private lemma pow_clog_bounds {p : ℕ} (hp : 1 < p) :
    p ≤ 2 ^ Nat.clog 2 p ∧ 2 ^ Nat.clog 2 p ≤ 2 * p := by
  refine ⟨Nat.le_pow_clog (by decide) p, ?_⟩
  have he : (Nat.clog 2 p).pred + 1 = Nat.clog 2 p :=
    Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide) hp)
  calc
    2 ^ Nat.clog 2 p = 2 ^ ((Nat.clog 2 p).pred + 1) := congrArg (2 ^ ·) he.symm
    _ = 2 ^ (Nat.clog 2 p).pred * 2 := pow_succ _ _
    _ ≤ 2 * p := by
      rw [mul_comm 2 p]
      exact Nat.mul_le_mul_right _ (Nat.pow_pred_clog_lt_self (by decide) hp).le

private lemma prime_charge {M d p k B : ℕ} [NeZero M] [NeZero d]
    (hp : p.Prime) (hc : d.Coprime p) (h : d * p ∣ M) (hd : d ∣ M)
    (f : ZMod M → Bool) (s : Fin k → ℕ) (hB : 0 < B) (hBs : ∀ i, 1 + s i ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) :
    t * (|cyclicDisc f s p| / p) + (2 : ℝ) * B * entropyRate h f B (Nat.clog 2 p) ≤
      (2 : ℝ) * B * entropyRate hd f B (Nat.clog 2 p) + 16 * t ^ 2 / p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let j := Nat.clog 2 p
  let L := B * 2 ^ j
  have hpM : p ∣ M := (dvd_mul_left p d).trans h
  have hL₁ : B * p ≤ L := Nat.mul_le_mul_left B (pow_clog_bounds hp.one_lt).1
  have hL₂ : L ≤ 2 * B * p := by
    have h' := Nat.mul_le_mul_left B (pow_clog_bounds hp.one_lt).2
    simpa [L, j, mul_left_comm, mul_assoc] using h'
  have hL : 0 < L := (Nat.mul_pos hB hp.pos).trans_le hL₁
  have hLp : p ≤ L := (Nat.le_mul_of_pos_left p hB).trans hL₁
  have hLs (i : Fin k) : p * (1 + s i) ≤ L := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right p (hBs i)).trans hL₁
  let R := fun n : ZMod M => residue hpM n + 1
  have hR : ∀ n : ZMod M, logFiber (residue hd) n -
      logFiber (fun m => (R m, residue hd m)) n = Real.log (Fintype.card (ZMod p)) := by
    intro n
    rw [logFiber_congr (X := fun m => (R m, residue hd m))
      (Y := fun m => (residue hpM m, residue hd m)) (by intro i j; simp [R])]
    exact residue_charge h hc hd hpM n
  have he : (Fintype.card (ZMod M) : ℝ) = M := by rw [ZMod.card]
  let σ : ℝ := if 0 ≤ cyclicDisc f s p then 1 else -1
  have hσ : |σ| = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσA : σ * cyclicDisc f s p = |cyclicDisc f s p| := by
    dsimp [σ]
    split_ifs with hsign
    · simp [abs_of_nonneg hsign]
    · simp [abs_of_neg (lt_of_not_ge hsign)]
  have hh := entropy_charge (block f L) (residue hd) R hR (fun x r => σ * blockTest s x r)
    (fun x => by rw [← Finset.mul_sum, blockTest_centered, mul_zero])
    (fun x r => by rw [abs_mul, hσ, one_mul]; exact blockTest_bounded s x r) ht ht'
  have hnew : condEntropy (block f L) (fun n => (residue hd n, R n)) =
      condEntropy (block f L) (residue h) := by
    apply condEntropy_congr (fun _ _ => Iff.rfl)
    intro n m
    rw [residue_crt h hc hd hpM]
    simp [R, and_comm]
  rw [← Finset.mul_sum, show (∑ n, blockTest s (block f L n) (R n)) =
      M * cyclicDisc f s p from sum_blockTest f s hLs hLp hpM, hnew, he] at hh
  have heq : t * (σ * ((M : ℝ) * cyclicDisc f s p)) =
      (M : ℝ) * (t * |cyclicDisc f s p|) := by rw [← hσA]; ring
  rw [heq] at hh
  have hMr : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h₀ := div_le_div_of_nonneg_right hh (mul_pos hMr hLr).le
  rw [add_div, sub_div, mul_div_mul_left _ _ hMr.ne', mul_div_mul_left _ _ hMr.ne'] at h₀
  change t * |cyclicDisc f s p| / (L : ℝ) ≤
    entropyRate hd f B j - entropyRate h f B j + 8 * t ^ 2 / (L : ℝ) at h₀
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have h₁ : t * |cyclicDisc f s p| / (2 * B * p) ≤ t * |cyclicDisc f s p| / (L : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hLr (by exact_mod_cast hL₂)
  have h₂ : 8 * t ^ 2 / (L : ℝ) ≤ 8 * t ^ 2 / (B * p) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hBR hpR) (by exact_mod_cast hL₁)
  have h₃ : t * |cyclicDisc f s p| / (2 * B * p) + entropyRate h f B j ≤
      entropyRate hd f B j + 8 * t ^ 2 / (B * p) := by linarith only [h₀, h₁, h₂]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (2 : ℝ) * B)
  have eL : (2 : ℝ) * B * (t * |cyclicDisc f s p| / (2 * B * p) + entropyRate h f B j) =
      t * (|cyclicDisc f s p| / p) + 2 * B * entropyRate h f B j := by
    field_simp
  have eR : (2 : ℝ) * B * (entropyRate hd f B j + 8 * t ^ 2 / (B * p)) =
      2 * B * entropyRate hd f B j + 16 * t ^ 2 / p := by
    field_simp
    ring
  rw [eL, eR] at h₄
  exact h₄

private lemma entropyRate_modulus_eq {M d e : ℕ} [NeZero M] (h : d = e)
    (hd : d ∣ M) (he : e ∣ M) (f : ZMod M → Bool) (B j : ℕ) :
    entropyRate hd f B j = entropyRate he f B j := by
  subst e
  rfl

set_option maxHeartbeats 1000000 in
/-- The weighted periodic discrepancies have a bound with a fixed entropy budget
and a small contribution per prime. -/
private lemma periodic_bound {M k B : ℕ} [NeZero M] (f : ZMod M → Bool)
    (s : Fin k → ℕ) (hB : 0 < B) (hBs : ∀ i, 1 + s i ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) (S : Finset ℕ) :
    ∀ (_hS : ∀ p ∈ S, p.Prime) (hM : (∏ p ∈ S, p) ∣ M) (j : ℕ),
      (∀ p ∈ S, Nat.clog 2 p ≤ j) →
      t * (∑ p ∈ S, |cyclicDisc f s p| / p) + (2 : ℝ) * B * entropyRate hM f B j ≤
        (2 : ℝ) * B * Real.log 2 + 16 * t ^ 2 * ∑ p ∈ S, 1 / (p : ℝ) := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro _ hM j _
    simp only [Finset.sum_empty, mul_zero, zero_add, add_zero]
    exact mul_le_mul_of_nonneg_left (entropyRate_le hM f hB j) (by positivity)
  | insert p S hlt ih =>
    intro hS hM j hj
    have hp : p.Prime := hS p (Finset.mem_insert_self _ _)
    have hS' q (hq : q ∈ S) : q.Prime := hS q (Finset.mem_insert_of_mem hq)
    have hnot : p ∉ S := fun hmem => (Nat.lt_irrefl p) (hlt p hmem)
    let d := ∏ q ∈ S, q
    let j₀ := Nat.clog 2 p
    have hdpos : 0 < d := Finset.prod_pos fun q hq => (hS' q hq).pos
    let : NeZero d := ⟨hdpos.ne'⟩
    have he : ∏ q ∈ insert p S, q = d * p := by rw [Finset.prod_insert hnot, mul_comm]
    have hdp : d * p ∣ M := he ▸ hM
    have hd : d ∣ M := (dvd_mul_right d p).trans hdp
    have hc : d.Coprime p := by
      apply Nat.coprime_prod_left_iff.mpr
      intro q hq
      exact (Nat.coprime_primes (hS' q hq) hp).mpr (hlt q hq).ne
    have hi := ih hS' hd j₀ (fun q hq => Nat.clog_mono_right 2 (hlt q hq).le)
    have hpstep := prime_charge hp hc hdp hd f s hB hBs ht ht'
    have hmon := entropyRate_antitone hM f hB (hj p (Finset.mem_insert_self _ _))
    have hev := entropyRate_modulus_eq he hM hdp f B j₀
    rw [hev] at hmon
    have hm := mul_le_mul_of_nonneg_left hmon (by positivity : 0 ≤ (2 : ℝ) * B)
    simp only [Finset.sum_insert hnot]
    rw [show 16 * t ^ 2 * (1 / (p : ℝ) + ∑ x ∈ S, 1 / (x : ℝ)) =
      16 * t ^ 2 / p + 16 * t ^ 2 * ∑ x ∈ S, 1 / (x : ℝ) by ring]
    dsimp only [j₀] at hi hm
    linarith only [hi, hpstep, hm]

private def liouvilleReal (n : ℕ) : ℝ := ArithmeticFunction.liouville n

private def liouvilleBits {M : ℕ} (n : ZMod M) : Bool :=
  decide (liouvilleReal (n.val + 1) = 1)

@[simp] private lemma bitValue_liouvilleBits {M : ℕ} (n : ZMod M) :
    bitValue (liouvilleBits n) = liouvilleReal (n.val + 1) := by
  have h : liouvilleReal (n.val + 1) = 1 ∨ liouvilleReal (n.val + 1) = -1 := by
    unfold liouvilleReal
    rw [ArithmeticFunction.liouville_apply (Nat.succ_ne_zero _)]
    push_cast
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors (n.val + 1)) with he | ho
    · exact Or.inl he.neg_one_pow
    · exact Or.inr ho.neg_one_pow
  rcases h with h | h <;> norm_num [liouvilleBits, bitValue, h]

private def rawTerm {k : ℕ} (s : Fin k → ℕ) (p n : ℕ) : ℝ :=
  ((p : ℝ) * (if p ∣ n then 1 else 0) - 1) * corr liouvilleReal s p n

private def rawDisc {k : ℕ} (s : Fin k → ℕ) (p N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, rawTerm s p n) / N

private lemma abs_weight_mul_le (p : ℕ) (q : Prop) [Decidable q] {u : ℝ} (hu : |u| ≤ 1) :
    |((p : ℝ) * (if q then 1 else 0) - 1) * u| ≤ (p : ℝ) + 1 := by
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) hu).trans ?_
  split_ifs
  · simpa using abs_sub (p : ℝ) 1
  · simp

private lemma abs_rawTerm_le {k : ℕ} (s : Fin k → ℕ) (p n : ℕ) :
    |rawTerm s p n| ≤ (p : ℝ) + 1 :=
  abs_weight_mul_le p (p ∣ n) <|
    abs_corr_le (OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H2_R2.abs_liouville_le_one)
      s p n

private lemma sum_zmod_val {M : ℕ} [NeZero M] (g : ℕ → ℝ) :
    ∑ n : ZMod M, g n.val = ∑ n ∈ Finset.range M, g n := by
  classical
  refine Finset.sum_bij (fun n _ => n.val) (fun n _ => Finset.mem_range.mpr (ZMod.val_lt n))
    (fun n _ m _ h => ?_) (fun n hn => ?_) (fun _ _ => rfl)
  · rw [← ZMod.natCast_zmod_val n, ← ZMod.natCast_zmod_val m, h]
  · refine ⟨(n : ZMod M), Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hn)]

private lemma abs_cyclic_raw {M k D p : ℕ} [NeZero M] (hp : p ∣ M)
    (s : Fin k → ℕ) (hD : ∀ i, p * s i ≤ D) :
    |cyclicDisc (liouvilleBits (M := M)) s p - rawDisc s p M| ≤
      2 * ((p : ℝ) + 1) * D / M := by
  let C := fun n : ZMod M => ((p : ℝ) * (if residue hp n + 1 = 0 then 1 else 0) - 1) *
        corr (bitValue ∘ liouvilleBits) s p n
  let A := fun n : ZMod M => rawTerm s p (n.val + 1)
  have he : (∑ n, A n) / (M : ℝ) = rawDisc s p M := by
    unfold rawDisc
    congr 1
    dsimp only [A]
    rw [sum_zmod_val (fun n => rawTerm s p (n + 1))]
    have hI : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by ext n; simp
    rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [add_comm 1]
  have hc : cyclicDisc (liouvilleBits (M := M)) s p = (∑ n, C n) / (M : ℝ) := by
    rw [cyclicDisc, dif_pos hp]
  have hcA (n : ZMod M) (hn : n.val < M - D) : C n = A n := by
    have hcast : residue hp n + 1 = ((n.val + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_add, Nat.cast_one, ← map_natCast (residue hp) n.val, ZMod.natCast_zmod_val]
    have hdiv : residue hp n + 1 = 0 ↔ p ∣ n.val + 1 := by
      rw [hcast, ZMod.natCast_eq_zero_iff]
    have hadd (i : Fin k) : (n + ((p * s i : ℕ) : ZMod M)).val = n.val + p * s i := by
      have hi := hD i
      conv_lhs => rw [← ZMod.natCast_zmod_val n, ← Nat.cast_add, ZMod.val_natCast]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [C, A, rawTerm, hdiv, corr, Function.comp_apply,
      bitValue_liouvilleBits, hadd, Nat.cast_id]
    simp only [add_right_comm n.val]
  let bad := (Finset.univ : Finset (ZMod M)).filter (fun n => M - D ≤ n.val)
  have hbad : bad.card ≤ D := by
    have hcards : bad.card = (Finset.Ico (M - D) M).card := by
      apply Finset.card_bij (fun n _ => n.val)
      · intro n hn
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hn).2, ZMod.val_lt n⟩
      · intro n _ m _ h
        rw [← ZMod.natCast_zmod_val n, ← ZMod.natCast_zmod_val m, h]
      · intro j hj
        have hj' := Finset.mem_Ico.mp hj
        have hv : (j : ZMod M).val = j := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj'.2]
        refine ⟨(j : ZMod M), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv⟩
        rw [hv]
        exact hj'.1
    rw [hcards, Nat.card_Ico]
    omega
  have hb (n : ZMod M) : |C n - A n| ≤ 2 * ((p : ℝ) + 1) := by
    have hC : |C n| ≤ (p : ℝ) + 1 :=
      abs_weight_mul_le p (residue hp n + 1 = 0) <|
        abs_corr_le (fun m => (abs_bitValue (liouvilleBits m)).le) s p n
    have hA := abs_rawTerm_le s p (n.val + 1)
    exact (abs_sub _ _).trans ((add_le_add hC hA).trans_eq (by ring))
  have hs : ∑ n : ZMod M, |C n - A n| ≤ 2 * ((p : ℝ) + 1) * D := calc
    _ = ∑ n ∈ bad, |C n - A n| := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro n _ hn
      have hn' : n.val < M - D := not_le.mp fun h =>
        hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hcA n hn', sub_self, abs_zero]
    _ ≤ ∑ _n ∈ bad, 2 * ((p : ℝ) + 1) := Finset.sum_le_sum fun n _ => hb n
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [mul_comm (bad.card : ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbad) (by positivity)
  rw [hc, ← he, ← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans hs) (by positivity)

private lemma abs_raw_sub_le {k : ℕ} (s : Fin k → ℕ) (p : ℕ) {M N : ℕ}
    (hNM : N ≤ M) (hN : 0 < N) :
    |rawDisc s p M - rawDisc s p N| ≤ 2 * ((p : ℝ) + 1) * ((M : ℝ) - N) / M := by
  let u := fun n => rawTerm s p n / ((p : ℝ) + 1)
  have hp : 0 < (p : ℝ) + 1 := by positivity
  have hu (n : ℕ) : |u n| ≤ 1 := by
    dsimp [u]
    rw [abs_div, abs_of_pos hp, div_le_one hp]
    exact abs_rawTerm_le s p n
  have h :=
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H2_R2.abs_avg_sub_le u hu hNM hN
  dsimp only [u] at h
  simp_rw [← Finset.sum_div] at h
  have hre (v : ℝ) (m : ℕ) :
      v / ((p : ℝ) + 1) / (m : ℝ) = v / m / ((p : ℝ) + 1) := by ring
  simp_rw [hre] at h
  rw [← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
  change |rawDisc s p M - rawDisc s p N| ≤ _ at h
  exact h.trans_eq (by ring)

private def primeWindow (H U : ℕ) : Finset ℕ := (Finset.Ioc H U).filter Nat.Prime

private def primeMass (H U : ℕ) : ℝ := ∑ p ∈ primeWindow H U, 1 / (p : ℝ)

private lemma primeMass_large (H : ℕ) (C : ℝ) : ∃ L : ℕ, ∀ U ≥ L, C ≤ primeMass H U := by
  let w := fun p : ℕ => if p.Prime then (1 : ℝ) / p else 0
  have hw (p : ℕ) : 0 ≤ w p := by dsimp [w]; split_ifs <;> positivity
  have hew : w = Set.indicator {p : ℕ | p.Prime} (fun p => (1 : ℝ) / p) := by
    funext p
    by_cases hp : p.Prime
    · rw [Set.indicator_of_mem (s := {p : ℕ | p.Prime}) hp]
      simp [w, hp]
    · rw [Set.indicator_of_notMem (s := {p : ℕ | p.Prime}) hp]
      simp [w, hp]
  have hnot : ¬ Summable w := hew ▸ not_summable_one_div_on_primes
  have hlarge : ∃ U : ℕ, C + ∑ p ∈ Finset.range (H + 1), w p ≤
      ∑ p ∈ Finset.range (U + 1), w p := by
    by_contra! h
    apply hnot
    refine summable_of_sum_range_le hw (c := C + ∑ p ∈ Finset.range (H + 1), w p) fun U => ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ U)) (fun p _ _ => hw p)).trans (h U).le
  obtain ⟨L, hL⟩ := hlarge
  refine ⟨L, fun U hU => ?_⟩
  have hsub : Finset.range (L + 1) ⊆ Finset.range (H + 1) ∪ Finset.Ioc H U := by
    intro p hp
    simp only [Finset.mem_range] at hp
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]
    omega
  have hdis : Disjoint (Finset.range (H + 1)) (Finset.Ioc H U) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_range] at hp
    simp only [Finset.mem_Ioc] at hq
    omega
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)
  rw [Finset.sum_union hdis] at hs
  have he : primeMass H U = ∑ p ∈ Finset.Ioc H U, w p := by
    simp only [primeMass, primeWindow, Finset.sum_filter, w]
  rw [he]
  linarith only [hL, hs]

set_option maxHeartbeats 1000000 in
private lemma cesaro_bound {k : ℕ} (s : Fin k → ℕ) {ε : ℝ} (hε : 0 < ε) (H : ℕ) :
    ∃ L : ℕ, ∀ U ≥ L, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∑ p ∈ primeWindow H U, |rawDisc s p N| / p ≤ ε * primeMass H U := by
  let B : ℕ := 1 + ∑ i, s i
  have hB : 0 < B := by dsimp [B]; omega
  have hBs (i : Fin k) : 1 + s i ≤ B :=
    Nat.add_le_add_left (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (s j))
      (Finset.mem_univ i)) 1
  let t : ℝ := min (ε / 64) (1 / 4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht' : t ≤ 1 / 4 := min_le_right _ _
  have htε : 16 * t ≤ ε / 4 := by
    have := min_le_left (ε / 64) (1 / 4)
    change t ≤ ε / 64 at this
    linarith
  obtain ⟨L, hL⟩ := primeMass_large H ((2 : ℝ) * B * Real.log 2 / (t * (ε / 4)))
  refine ⟨L, fun U hU => ?_⟩
  let S := primeWindow H U
  let W := primeMass H U
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
  have hmass : (2 : ℝ) * B * Real.log 2 ≤ t * (ε / 4) * W := by
    have h := (div_le_iff₀ (mul_pos ht (by positivity : 0 < ε / 4))).mp (hL U hU)
    exact h.trans_eq (mul_comm W (t * (ε / 4)))
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2
  have hSU (p : ℕ) (hp : p ∈ S) : p ≤ U := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  let P := ∏ p ∈ S, p
  have hP : 0 < P := Finset.prod_pos fun p hp => (hS p hp).pos
  let D := B * U
  let E : ℝ := 2 * ((U : ℝ) + 1) * ((D : ℝ) + P)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (E / (ε / 2))
  refine ⟨max 1 N₁, fun N hN => ?_⟩
  have hNpos : 0 < N := (le_max_left 1 N₁).trans hN
  let M := (N / P + 1) * P
  have hNM : N ≤ M := by
    have hlt := Nat.lt_div_mul_add (a := N) hP
    simpa [M, Nat.add_mul] using hlt.le
  have hMle : M ≤ N + P := by
    simpa only [M, Nat.add_mul, one_mul] using Nat.add_le_add_right (Nat.div_mul_le_self N P) P
  have hM : 0 < M := hNpos.trans_le hNM
  let : NeZero M := ⟨hM.ne'⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hPM : P ∣ M := dvd_mul_left P (N / P + 1)
  have hsmall : E / (M : ℝ) ≤ ε / 2 := by
    have hε₂ : (0 : ℝ) < ε / 2 := by positivity
    have hNM' : (N₁ : ℝ) ≤ M := by exact_mod_cast (le_max_right 1 N₁).trans (hN.trans hNM)
    rw [div_le_iff₀ hMr]
    exact ((div_lt_iff₀ hε₂).mp (hN₁.trans_le hNM')).le.trans_eq (mul_comm _ _)
  let f : ZMod M → Bool := liouvilleBits
  have hper :=
    periodic_bound f s hB hBs ht.le ht' S hS hPM (Nat.clog 2 U)
      (fun p hp => Nat.clog_mono_right 2 (hSU p hp))
  have hper₀ : t * (∑ p ∈ S, |cyclicDisc f s p| / p) ≤
      (2 : ℝ) * B * Real.log 2 + 16 * t ^ 2 * W := by
    have hnon := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * B)
      (entropyRate_nonneg hPM f B (Nat.clog 2 U))
    exact (le_add_of_nonneg_right hnon).trans hper
  have ht₂ : 16 * t ^ 2 ≤ t * (ε / 4) := by
    have h := mul_le_mul_of_nonneg_left htε ht.le
    linarith only [h]
  have hper₁ : (∑ p ∈ S, |cyclicDisc f s p| / p) ≤ (ε / 2) * W := by
    apply (mul_le_mul_iff_right₀ ht).mp
    have h := (add_le_add hmass (mul_le_mul_of_nonneg_right ht₂ hW))
    calc
      t * (∑ p ∈ S, |cyclicDisc f s p| / p) ≤ _ := hper₀.trans h
      _ = _ := by ring
  have hpoint (p : ℕ) (hp : p ∈ S) :
      |rawDisc s p N| ≤ |cyclicDisc f s p| + ε / 2 := by
    have hpM : p ∣ M := (Finset.dvd_prod_of_mem (fun q => q) hp).trans hPM
    have hDp (i : Fin k) : p * s i ≤ D := by
      have hs : s i ≤ B := (Nat.le_add_left _ _).trans (hBs i)
      simpa only [D, mul_comm B U] using Nat.mul_le_mul (hSU p hp) hs
    have hc := abs_cyclic_raw hpM s hDp
    have hr := abs_raw_sub_le s p hNM hNpos
    have hpU : (p : ℝ) ≤ U := by exact_mod_cast hSU p hp
    have hMN : (M : ℝ) - N ≤ P := by
      have : (M : ℝ) ≤ N + P := by exact_mod_cast hMle
      linarith
    have hgap : |rawDisc s p N - cyclicDisc f s p| ≤ ε / 2 := calc
      _ ≤ |rawDisc s p N - rawDisc s p M| + |rawDisc s p M - cyclicDisc f s p| :=
        abs_sub_le _ _ _
      _ ≤ 2 * ((p : ℝ) + 1) * ((M : ℝ) - N) / M + 2 * ((p : ℝ) + 1) * D / M := by
        rw [abs_sub_comm (rawDisc s p N) (rawDisc s p M),
          abs_sub_comm (rawDisc s p M) (cyclicDisc f s p)]
        exact add_le_add hr hc
      _ ≤ E / M := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hMr.le
        have h₁ : (0 : ℝ) ≤ D + ((M : ℝ) - N) := by
          have : (N : ℝ) ≤ M := by exact_mod_cast hNM
          positivity
        have h₂ : (D : ℝ) + ((M : ℝ) - N) ≤ D + P :=
          add_le_add (le_refl (D : ℝ)) hMN
        have h₃ := mul_le_mul (show 2 * ((p : ℝ) + 1) ≤ 2 * ((U : ℝ) + 1) by linarith)
          h₂ h₁ (by positivity)
        dsimp only [E]
        linarith only [h₃]
      _ ≤ ε / 2 := hsmall
    calc
      |rawDisc s p N| = |(rawDisc s p N - cyclicDisc f s p) + cyclicDisc f s p| := by
        rw [sub_add_cancel]
      _ ≤ |rawDisc s p N - cyclicDisc f s p| + |cyclicDisc f s p| := abs_add_le _ _
      _ ≤ _ := by linarith only [hgap]
  calc
    (∑ p ∈ S, |rawDisc s p N| / p) ≤ ∑ p ∈ S, (|cyclicDisc f s p| + ε / 2) / p :=
      Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_right (hpoint p hp) (by positivity)
    _ = (∑ p ∈ S, |cyclicDisc f s p| / p) + (ε / 2) * W := by
      change _ = _ + (ε / 2) * ∑ p ∈ S, 1 / (p : ℝ)
      simp only [add_div, Finset.sum_add_distrib, Finset.mul_sum, mul_one_div]
    _ ≤ ε * W := by linarith only [hper₁]

end
end OMA.ChowlaCesaro

open OMA.ChowlaCesaro in
theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R5_H2_R2.H2 := by
  intro k _ g _ _ ε hε a _
  refine ⟨0, fun H _ => ?_⟩
  have h := cesaro_bound (fun i => a * g i) hε H
  simpa only [primeWindow, primeMass, rawDisc, rawTerm, corr, liouvilleReal, Nat.cast_id,
    Nat.mul_left_comm, Nat.mul_assoc, mul_assoc] using h
