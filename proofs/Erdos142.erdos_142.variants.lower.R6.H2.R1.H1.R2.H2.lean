import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R1_H1_R2
import Mathlib
/-
CREDIT: this file is copied with minimal changes (import line, target name, this header) from
@thomasfredrickson's proof of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H2,
https://github.com/lefttosolve2/open-math-agents/pull/42664 (file at commit e492d35), whose
statement is identical to this step. Source of the mathematics and the original Lean: OpenAI,
openai/math @3344da5, lean/OAI/Combinatorics/Progressions/Sampling/ScoredPatchDensityStep.lean,
Apache-2.0, paper Quasipolynomial Bounds for Arithmetic Progressions (2026). Formulation of the
child statement: @YevhenDiachenko0 (PR 36701). Solver of record for the port: @thomasfredrickson.
-/
/-!
# The structured density step for Erdős 142

This file specializes OpenAI's scored patch density theorem to the one-based
interval in the registered statement. Thomas Fredrickson with Codex ported the
polynomial patch estimates to Lean 4.33.1 and supplied the interval conversion.
The original progression mathematics and Lean source are from OpenAI. The
registered reduction and its formulation of this child are by @YevhenDiachenko0.
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/Progressions/Sampling/ScoredPatchDensityStep.lean
https://github.com/lefttosolve2/open-math-agents/pull/36701
-/


section
namespace OAI
namespace Erdos3
end Erdos3
open scoped BigOperators
end OAI
end

section
namespace OAI
section
namespace Erdos3
end Erdos3
end
end OAI
end

section
namespace OAI
section
open Filter
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
end Erdos3
end
end OAI
end

section
namespace OAI
section
open scoped BigOperators
namespace Erdos3
variable {H : Type*} [AddCommGroup H] [Fintype H]
theorem mul_star_re_eq_norm_sq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  change (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
end Erdos3
end
end OAI
end

section
namespace OAI
section
open scoped BigOperators
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
end Erdos3
end
section
namespace Erdos3
open Filter
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped NNReal
structure TriangularSlots (d : ℕ) where
  center : (Fin d → ℝ) → Fin d → ℝ
  lower : ∀ i x y, (∀ j, j < i → x j = y j) → center x i = center y i
namespace TriangularSlots
variable {d : ℕ}
def residual (A : TriangularSlots d) (b : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (b i : ℝ) - A.center (fun j => (b j : ℝ)) i
theorem integer_unique (A : TriangularSlots d) {b c : Fin d → ℤ} {r t : ℝ}
    (hgap : r + t < 1)
    (hb : ∀ i, |A.residual b i| ≤ r) (hc : ∀ i, |A.residual c i| ≤ t) : b = c := by
  have hall : ∀ n : ℕ, ∀ i : Fin d, i.val = n → b i = c i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      have hcenter : A.center (fun j => (b j : ℝ)) i = A.center (fun j => (c j : ℝ)) i := by
        apply A.lower
        intro j hj
        have hjn : j.val < n := by simpa only [Fin.lt_def, ← hi] using hj
        rw [ih j.val hjn j rfl]
      have heq : ((b i - c i : ℤ) : ℝ) = A.residual b i - A.residual c i := by
        simp only [residual, Int.cast_sub, hcenter]
        ring
      have habs : |((b i - c i : ℤ) : ℝ)| < 1 := by
        rw [heq]
        exact (abs_sub _ _).trans_lt ((add_le_add (hb i) (hc i)).trans_lt hgap)
      have hl : (-1 : ℤ) < b i - c i := by exact_mod_cast (abs_lt.mp habs).1
      have hr : b i - c i < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
      omega
  exact funext (fun i => hall i.val i rfl)
end TriangularSlots
structure PatchKernel (d : ℕ) where
  value : (Fin d → ℝ) → ℝ
  nonneg : ∀ x, 0 ≤ value x
  le_one : ∀ x, value x ≤ 1
  support : ∀ x, value x ≠ 0 → ∀ i, |x i| ≤ 1 / 4
  lip : ℝ≥0
  lipschitz : LipschitzWith lip value
namespace TriangularSlots
variable {d : ℕ} (A : TriangularSlots d) (Φ : PatchKernel d)
theorem contributing_unique {b c : Fin d → ℤ}
    (hb : Φ.value (A.residual b) ≠ 0) (hc : Φ.value (A.residual c) ≠ 0) : b = c :=
  A.integer_unique (by norm_num) (Φ.support _ hb) (Φ.support _ hc)
noncomputable def patchValue : ℝ := ∑' b : Fin d → ℤ, Φ.value (A.residual b)
theorem patchValue_eq_of_nonzero {b : Fin d → ℤ} (hb : Φ.value (A.residual b) ≠ 0) :
    A.patchValue Φ = Φ.value (A.residual b) := by
  apply tsum_eq_single b
  intro c hcb
  by_contra hc
  exact hcb (A.contributing_unique Φ hc hb)
theorem patchValue_eq_zero (h : ∀ b : Fin d → ℤ, Φ.value (A.residual b) = 0) :
    A.patchValue Φ = 0 := by
  simp only [patchValue, h, tsum_zero]
theorem patchValue_eq_at_residual {b : Fin d → ℤ}
    (hb : ∀ i, |A.residual b i| ≤ 1 / 4) :
    A.patchValue Φ = Φ.value (A.residual b) := by
  apply tsum_eq_single b
  intro c hcb
  by_contra hc
  exact hcb (A.integer_unique (by norm_num) (Φ.support _ hc) hb)
theorem patchValue_dist_le (Ψ : PatchKernel d) {δ : ℝ} (hδ : 0 ≤ δ)
    (herror : ∀ z, dist (Φ.value z) (Ψ.value z) ≤ δ) :
    dist (A.patchValue Φ) (A.patchValue Ψ) ≤ δ := by
  by_cases h : ∃ b : Fin d → ℤ, Φ.value (A.residual b) ≠ 0 ∨ Ψ.value (A.residual b) ≠ 0
  · obtain ⟨b, hb⟩ := h
    have hres : ∀ i, |A.residual b i| ≤ 1 / 4 := hb.elim (Φ.support _) (Ψ.support _)
    rw [A.patchValue_eq_at_residual Φ hres, A.patchValue_eq_at_residual Ψ hres]
    exact herror _
  · have hΦ : ∀ b, Φ.value (A.residual b) = 0 := by
      intro b
      by_contra hb
      exact h ⟨b, Or.inl hb⟩
    have hΨ : ∀ b, Ψ.value (A.residual b) = 0 := by
      intro b
      by_contra hb
      exact h ⟨b, Or.inr hb⟩
    rw [A.patchValue_eq_zero Φ hΦ, A.patchValue_eq_zero Ψ hΨ, dist_self]
    exact hδ
theorem patchValue_mem_Icc : A.patchValue Φ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ∃ b : Fin d → ℤ, Φ.value (A.residual b) ≠ 0
  · obtain ⟨b, hb⟩ := h
    rw [A.patchValue_eq_of_nonzero Φ hb]
    exact ⟨Φ.nonneg _, Φ.le_one _⟩
  · have hz : ∀ b : Fin d → ℤ, Φ.value (A.residual b) = 0 := by simpa using h
    rw [A.patchValue_eq_zero Φ hz]
    exact ⟨le_rfl, zero_le_one⟩
end TriangularSlots
end Erdos3
end
section
namespace Erdos3
variable {D E : ℕ}
def slotPrefix {R : Type*} (x : Fin (D + E) → R) : Fin D → R :=
  fun i => x (i.castAdd E)
def slotSuffix {R : Type*} (x : Fin (D + E) → R) : Fin E → R :=
  fun i => x (i.natAdd D)
@[simp] theorem slotPrefix_append {R : Type*} (b : Fin D → R) (c : Fin E → R) :
    slotPrefix (Fin.append b c) = b := by ext i; simp [slotPrefix]
@[simp] theorem slotSuffix_append {R : Type*} (b : Fin D → R) (c : Fin E → R) :
    slotSuffix (Fin.append b c) = c := by ext i; simp [slotSuffix]
theorem append_slotPrefix_slotSuffix {R : Type*} (x : Fin (D + E) → R) :
    Fin.append (slotPrefix x) (slotSuffix x) = x := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [slotPrefix, slotSuffix]
namespace TriangularSlots
def append (A : TriangularSlots D) (B : (Fin D → ℝ) → TriangularSlots E) :
    TriangularSlots (D + E) where
  center x := Fin.append (A.center (slotPrefix x)) ((B (slotPrefix x)).center (slotSuffix x))
  lower i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro x y hxy
      simp only [Fin.append_left]
      apply A.lower
      intro k hkj
      exact hxy (k.castAdd E) (by simpa only [Fin.lt_def, Fin.val_castAdd] using hkj)
    · intro x y hxy
      simp only [Fin.append_right]
      have hp : slotPrefix x = slotPrefix y := by
        ext k
        exact hxy (k.castAdd E) (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
      rw [hp]
      apply (B (slotPrefix y)).lower
      intro k hkj
      exact hxy (k.natAdd D) (by simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hkj)
theorem append_residual (A : TriangularSlots D) (B : (Fin D → ℝ) → TriangularSlots E)
    (b : Fin D → ℤ) (c : Fin E → ℤ) :
    (A.append B).residual (Fin.append b c) =
      Fin.append (A.residual b) ((B (fun i => (b i : ℝ))).residual c) := by
  have hp : slotPrefix (D := D) (E := E) (fun j => ((Fin.append b c j : ℤ) : ℝ)) =
      fun i => (b i : ℝ) := by ext i; simp [slotPrefix]
  have hs : slotSuffix (D := D) (E := E) (fun j => ((Fin.append b c j : ℤ) : ℝ)) =
      fun i => (c i : ℝ) := by ext i; simp [slotSuffix]
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [residual, append, hp, hs]
end TriangularSlots
theorem dist_append_same_left_le (z : Fin D → ℝ) (x y : Fin E → ℝ) :
    dist (Fin.append z x) (Fin.append z y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simpa only [Fin.append_right] using dist_le_pi_dist x y j
theorem dist_append_same_right_le (x y : Fin D → ℝ) (z : Fin E → ℝ) :
    dist (Fin.append x z) (Fin.append y z) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using dist_le_pi_dist x y j
  · simp
namespace PatchKernel
def freeze (Φ : PatchKernel (D + E)) (z : Fin D → ℝ) : PatchKernel E where
  value y := Φ.value (Fin.append z y)
  nonneg y := Φ.nonneg _
  le_one y := Φ.le_one _
  support y hy i := by simpa using Φ.support _ hy (i.natAdd D)
  lip := Φ.lip
  lipschitz := LipschitzWith.of_dist_le_mul (fun x y =>
    (Φ.lipschitz.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_append_same_left_le z x y) Φ.lip.coe_nonneg))
theorem freeze_value_dist_le (Φ : PatchKernel (D + E)) (x y : Fin D → ℝ)
    (z : Fin E → ℝ) :
    dist ((Φ.freeze x).value z) ((Φ.freeze y).value z) ≤ Φ.lip * dist x y :=
  (Φ.lipschitz.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (dist_append_same_right_le x y z) Φ.lip.coe_nonneg)
end PatchKernel
end Erdos3
end
section
namespace Erdos3
namespace TriangularSlots
variable {D E : ℕ}
theorem patchValue_freeze_dist_le (A : TriangularSlots E) (Φ : PatchKernel (D + E))
    (x y : Fin D → ℝ) :
    dist (A.patchValue (Φ.freeze x)) (A.patchValue (Φ.freeze y)) ≤ Φ.lip * dist x y :=
  A.patchValue_dist_le _ _ (mul_nonneg Φ.lip.coe_nonneg dist_nonneg)
    (Φ.freeze_value_dist_le x y)
theorem contributing_prefix_eq (A : TriangularSlots D)
    (B : (Fin D → ℝ) → TriangularSlots E) (Φ : PatchKernel (D + E))
    (b : Fin D → ℤ) (hb : ∀ i, |A.residual b i| ≤ 1 / 3)
    {v : Fin (D + E) → ℤ} (hv : Φ.value ((A.append B).residual v) ≠ 0) :
    slotPrefix v = b := by
  have hr := A.append_residual B (slotPrefix v) (slotSuffix v)
  rw [append_slotPrefix_slotSuffix] at hr
  have hp : ∀ i, |A.residual (slotPrefix v) i| ≤ 1 / 4 := by
    intro i
    have h := Φ.support _ hv (i.castAdd E)
    simpa only [hr, Fin.append_left] using h
  exact A.integer_unique (by norm_num) hp hb
theorem patchValue_append_eq (A : TriangularSlots D)
    (B : (Fin D → ℝ) → TriangularSlots E) (Φ : PatchKernel (D + E))
    (b : Fin D → ℤ) (hb : ∀ i, |A.residual b i| ≤ 1 / 3) :
    (A.append B).patchValue Φ =
      (B (fun i => (b i : ℝ))).patchValue (Φ.freeze (A.residual b)) := by
  by_cases h : ∃ v : Fin (D + E) → ℤ, Φ.value ((A.append B).residual v) ≠ 0
  · obtain ⟨v, hv⟩ := h
    have hp := A.contributing_prefix_eq B Φ b hb hv
    have hvform : Fin.append b (slotSuffix v) = v := by
      rw [← hp, append_slotPrefix_slotSuffix]
    have heq : Φ.value ((A.append B).residual v) =
        (Φ.freeze (A.residual b)).value ((B (fun i => (b i : ℝ))).residual (slotSuffix v)) := by
      rw [← hvform, A.append_residual]
      simp only [slotSuffix_append]
      rfl
    rw [(A.append B).patchValue_eq_of_nonzero Φ hv,
      (B (fun i => (b i : ℝ))).patchValue_eq_of_nonzero _ (by rwa [← heq]), heq]
  · have hz : ∀ v, Φ.value ((A.append B).residual v) = 0 := by simpa using h
    have ht : ∀ c, (Φ.freeze (A.residual b)).value
        ((B (fun i => (b i : ℝ))).residual c) = 0 := by
      intro c
      have heq := hz (Fin.append b c)
      simpa only [A.append_residual, PatchKernel.freeze] using heq
    rw [(A.append B).patchValue_eq_zero Φ hz,
      (B (fun i => (b i : ℝ))).patchValue_eq_zero _ ht]
theorem patchValue_freeze_prefix (A : TriangularSlots D)
    (B : (Fin D → ℝ) → TriangularSlots E) (Φ : PatchKernel (D + E))
    (b : Fin D → ℤ) (z : Fin D → ℝ) {ε : ℝ}
    (hz : ∀ i, |z i| ≤ 1 / 4) (hε : ε < 1 / 12)
    (hclose : dist (A.residual b) z ≤ ε) :
    dist ((A.append B).patchValue Φ)
      ((B (fun i => (b i : ℝ))).patchValue (Φ.freeze z)) ≤ Φ.lip * ε := by
  have hb : ∀ i, |A.residual b i| ≤ 1 / 3 := by
    intro i
    have hcoord := (dist_le_pi_dist (A.residual b) z i).trans hclose
    rw [Real.dist_eq] at hcoord
    have htriangle : |A.residual b i| ≤ |A.residual b i - z i| + |z i| := by
      simpa only [sub_add_cancel] using abs_add_le (A.residual b i - z i) (z i)
    linarith [hz i]
  rw [A.patchValue_append_eq B Φ b hb]
  exact (patchValue_freeze_dist_le _ Φ _ _).trans
    (mul_le_mul_of_nonneg_left hclose Φ.lip.coe_nonneg)
end TriangularSlots
end Erdos3
end
section
namespace Erdos3.TriangularSlots
variable {D E d : ℕ}
theorem ext {A B : TriangularSlots d}
    (h : ∀ x i, A.center x i = B.center x i) : A = B := by
  have hc : A.center = B.center := funext (fun x => funext (h x))
  cases A
  cases B
  cases hc
  rfl
def takePrefix (A : TriangularSlots (D + E)) : TriangularSlots D where
  center x i := A.center (Fin.append x 0) (i.castAdd E)
  lower i x y hxy := by
    apply A.lower
    intro j
    refine Fin.addCases (fun k hj => ?_) (fun k hj => ?_) j
    · simp only [Fin.append_left]
      apply hxy
      simpa only [Fin.lt_def, Fin.val_castAdd] using hj
    · simp only [Fin.append_right]
def dropPrefix (A : TriangularSlots (D + E)) (b : Fin D → ℝ) : TriangularSlots E where
  center x i := A.center (Fin.append b x) (i.natAdd D)
  lower i x y hxy := by
    apply A.lower
    intro j
    refine Fin.addCases (fun k hj => ?_) (fun k hj => ?_) j
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
      apply hxy
      simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hj
theorem append_take_drop (A : TriangularSlots (D + E)) :
    A.takePrefix.append A.dropPrefix = A := by
  apply ext
  intro x i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [append, takePrefix, Fin.append_left]
    apply A.lower
    intro k
    refine Fin.addCases (fun l hk => ?_) (fun l hk => ?_) k
    · simp [slotPrefix]
    · have hbad : D + l.val < j.val := by simpa only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] using hk
      omega
  · simp only [append, dropPrefix, Fin.append_right, append_slotPrefix_slotSuffix]
theorem takePrefix_residual (A : TriangularSlots (D + E)) (v : Fin (D + E) → ℤ) :
    A.takePrefix.residual (slotPrefix v) = slotPrefix (A.residual v) := by
  have h := A.takePrefix.append_residual A.dropPrefix (slotPrefix v) (slotSuffix v)
  rw [append_take_drop, append_slotPrefix_slotSuffix] at h
  have hp := congrArg slotPrefix h
  simpa only [slotPrefix_append] using hp.symm
end Erdos3.TriangularSlots
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
namespace TriangularSlots
variable {D : ℕ}
noncomputable def affineBlock (M : Matrix (Fin D) (Fin D) ℝ)
    (hM : ∀ i j, i ≤ j → M i j = 0) (P : Fin D → ℝ) : TriangularSlots D where
  center x := P + M.mulVec (x - P)
  lower i x y hxy := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j < i
    · simp only [Pi.sub_apply, hxy j hji]
    · simp [hM i j (le_of_not_gt hji)]
theorem affineBlock_residual (M : Matrix (Fin D) (Fin D) ℝ)
    (hM : ∀ i j, i ≤ j → M i j = 0) (P : Fin D → ℝ) (b : Fin D → ℤ) :
    (affineBlock M hM P).residual b = (1 - M).mulVec ((fun i => (b i : ℝ)) - P) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp only [residual, affineBlock, Pi.sub_apply, Pi.add_apply]
  ring
end TriangularSlots
def shiftedIntegerBlock {T : Type*} {D : ℕ} (I : T → Fin D → ℤ)
    (t₀ : T) (b₀ : Fin D → ℤ) (t : T) : Fin D → ℤ := b₀ + I t - I t₀
theorem affine_residual_shift_identity {T : Type*} {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i j, i ≤ j → M i j = 0)
    (P : T → Fin D → ℝ) (I : T → Fin D → ℤ) (t₀ t : T) (b₀ : Fin D → ℤ) :
    (TriangularSlots.affineBlock M hM (P t)).residual (shiftedIntegerBlock I t₀ b₀ t) -
      (TriangularSlots.affineBlock M hM (P t₀)).residual b₀ =
    -(1 - M).mulVec ((P t - fun i => (I t i : ℝ)) - (P t₀ - fun i => (I t₀ i : ℝ))) := by
  rw [TriangularSlots.affineBlock_residual, TriangularSlots.affineBlock_residual,
    ← Matrix.mulVec_sub, ← Matrix.mulVec_neg]
  congr 1
  ext i
  simp only [shiftedIntegerBlock, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Int.cast_sub, Int.cast_add]
  ring
theorem affine_residual_shift_dist {T : Type*} {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i j, i ≤ j → M i j = 0)
    (P : T → Fin D → ℝ) (I : T → Fin D → ℤ) (t₀ t : T) (b₀ : Fin D → ℤ) :
    dist ((TriangularSlots.affineBlock M hM (P t)).residual (shiftedIntegerBlock I t₀ b₀ t))
      ((TriangularSlots.affineBlock M hM (P t₀)).residual b₀) =
    ‖(1 - M).mulVec ((P t - fun i => (I t i : ℝ)) - (P t₀ - fun i => (I t₀ i : ℝ)))‖ := by
  rw [dist_eq_norm, affine_residual_shift_identity, norm_neg]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open MvPolynomial
open scoped Pointwise
variable {σ R : Type*} [CommRing R]
noncomputable def weightedSupportLE (w : σ → ℕ) (d : ℕ) : Submodule R (MvPolynomial σ R) :=
  MvPolynomial.restrictSupport R {α | Finsupp.weight w α ≤ d}
theorem weightedSupportLE_monomial (w : σ → ℕ) (α : σ →₀ ℕ) (r : R) :
    monomial α r ∈ weightedSupportLE w (Finsupp.weight w α) := by
  apply (monomial_mem_restrictSupport R).mpr
  left
  change Finsupp.weight w α ≤ Finsupp.weight w α
  exact le_rfl
theorem weightedSupportLE_mul {w : σ → ℕ} {d e : ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (hq : q ∈ weightedSupportLE w e) :
    p * q ∈ weightedSupportLE w (d + e) := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hα)
  exact (map_add (Finsupp.weight w) β γ).trans_le (Nat.add_le_add (hp hβ) (hq hγ))
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
open scoped BigOperators
variable {σ τ R : Type*} [CommRing R]
theorem weightedSupportLE_mono {w : σ → ℕ} {d e : ℕ} {p : MvPolynomial σ R}
    (hde : d ≤ e) (hp : p ∈ weightedSupportLE w d) : p ∈ weightedSupportLE w e :=
  fun _ h => (hp h).trans hde
theorem weightedSupportLE_C (w : σ → ℕ) (d : ℕ) (r : R) :
    C r ∈ weightedSupportLE w d := by
  exact (monomial_mem_restrictSupport R).mpr (Or.inl (by simp))
theorem weightedSupportLE_X (w : σ → ℕ) (i : σ) :
    (X i : MvPolynomial σ R) ∈ weightedSupportLE w (w i) := by
  simpa only [X, Finsupp.weight_single, one_smul] using
    weightedSupportLE_monomial w (Finsupp.single i 1) (1 : R)
theorem weightedSupportLE_pow {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (n : ℕ) :
    p ^ n ∈ weightedSupportLE w (n * d) := by
  induction n with
  | zero => simpa using weightedSupportLE_C w 0 (1 : R)
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_mul] using weightedSupportLE_mul ih hp
theorem weightedSupportLE_prod {ι : Type*} (s : Finset ι) (w : σ → ℕ)
    (f : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hf : ∀ i ∈ s, f i ∈ weightedSupportLE w (d i)) :
    (∏ i ∈ s, f i) ∈ weightedSupportLE w (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedSupportLE_C w 0 (1 : R)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact weightedSupportLE_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
theorem weightedSupportLE_aeval_monomial (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    (α : σ →₀ ℕ) (r : R) :
    aeval (R := R) f (monomial α r) ∈ weightedSupportLE v (Finsupp.weight w α) := by
  classical
  rw [aeval_monomial]
  have hprod := weightedSupportLE_prod α.support v (fun i => f i ^ α i)
    (fun i => α i * w i) (fun i _ => weightedSupportLE_pow (hf i) (α i))
  have hweight : (∑ i ∈ α.support, α i * w i) = Finsupp.weight w α := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id]
  rw [hweight] at hprod
  simpa only [zero_add, MvPolynomial.algebraMap_eq, Finsupp.prod] using
    weightedSupportLE_mul (weightedSupportLE_C v 0 r) hprod
theorem weightedSupportLE_aeval (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ∈ weightedSupportLE w d) :
    aeval (R := R) f p ∈ weightedSupportLE v d := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply (weightedSupportLE v d).sum_mem
  intro α hα
  exact weightedSupportLE_mono (hp hα) (weightedSupportLE_aeval_monomial w v f hf α _)
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
open scoped BigOperators
variable {σ τ R : Type*} [CommRing R]
def lowestSlotWeight (h : ℕ) : σ ⊕ τ → ℕ := Sum.elim (fun _ => 1) (fun _ => h)
theorem exponent_eq_single_of_lowest_slot {h : ℕ} (hh : 0 < h)
    {α : (σ ⊕ τ) →₀ ℕ}
    (hα : Finsupp.weight (lowestSlotWeight h) α ≤ h)
    {j : τ} (hj : α (Sum.inr j) ≠ 0) : α = Finsupp.single (Sum.inr j) 1 := by
  classical
  have hw := Finsupp.weight_sub_single_add (w := lowestSlotWeight (σ := σ) (τ := τ) h) hj
  have hz : Finsupp.weight (lowestSlotWeight h) (α - Finsupp.single (Sum.inr j) 1) = 0 := by
    change _ + h = _ at hw
    omega
  have hzero : α - Finsupp.single (Sum.inr j) 1 = 0 := by
    ext v
    have hv : lowestSlotWeight (σ := σ) (τ := τ) h v ≠ 0 := by
      cases v <;> simp [lowestSlotWeight, hh.ne']
    have hle := Finsupp.le_weight (lowestSlotWeight h) hv (α - Finsupp.single (Sum.inr j) 1)
    rw [hz] at hle
    exact Nat.eq_zero_of_le_zero hle
  have heq := Finsupp.sub_add_single_one_cancel hj
  rw [hzero, zero_add] at heq
  exact heq.symm
def SlotAffine [Fintype τ] (h : ℕ) (p : MvPolynomial (σ ⊕ τ) R) : Prop :=
  ∃ (C₀ : MvPolynomial σ R) (m : τ → R),
    C₀ ∈ weightedSupportLE (fun _ : σ => 1) h ∧
    ∀ (t : σ → R) (x : τ → R),
      aeval (Sum.elim t x) p = aeval t C₀ + ∑ j, m j * x j
namespace SlotAffine
variable [Fintype τ] {h : ℕ}
theorem zero : SlotAffine (σ := σ) (τ := τ) (R := R) h 0 := by
  refine ⟨0, 0, (weightedSupportLE _ _).zero_mem, ?_⟩
  intro t x
  simp
theorem add {p q : MvPolynomial (σ ⊕ τ) R}
    (hp : SlotAffine h p) (hq : SlotAffine h q) : SlotAffine h (p + q) := by
  obtain ⟨Cp, mp, hCp, heqp⟩ := hp
  obtain ⟨Cq, mq, hCq, heqq⟩ := hq
  refine ⟨Cp + Cq, mp + mq, (weightedSupportLE _ _).add_mem hCp hCq, ?_⟩
  intro t x
  simp only [map_add, heqp, heqq, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel
theorem of_monomial {α : (σ ⊕ τ) →₀ ℕ} (c : R) (hh : 0 < h)
    (hα : Finsupp.weight (lowestSlotWeight h) α ≤ h) :
    SlotAffine h (monomial α c) := by
  classical
  by_cases hslots : ∀ j : τ, α (Sum.inr j) = 0
  · let C₀ : MvPolynomial σ R :=
      aeval (Sum.elim X (fun _ : τ => 0)) (monomial α c)
    have hC : C₀ ∈ weightedSupportLE (fun _ : σ => 1) h := by
      apply weightedSupportLE_aeval (lowestSlotWeight h) (fun _ : σ => 1)
      · intro v
        cases v with
        | inl a => exact weightedSupportLE_X _ a
        | inr j => exact (weightedSupportLE _ _).zero_mem
      · exact weightedSupportLE_mono hα (weightedSupportLE_monomial _ _ _)
    refine ⟨C₀, 0, hC, ?_⟩
    intro t x
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, C₀,
      MvPolynomial.comp_aeval_apply]
    simp only [aeval_monomial]
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    cases v with
    | inl a => simp
    | inr j => simp [hslots j]
  · push Not at hslots
    obtain ⟨j, hj⟩ := hslots
    rw [exponent_eq_single_of_lowest_slot hh hα hj]
    refine ⟨0, Pi.single j c, (weightedSupportLE _ _).zero_mem, ?_⟩
    intro t x
    simp [aeval_monomial, Pi.single_apply]
end SlotAffine
theorem slotAffine_of_weightedSupport [Fintype τ] {h : ℕ} (hh : 0 < h)
    {p : MvPolynomial (σ ⊕ τ) R}
    (hp : p ∈ weightedSupportLE (lowestSlotWeight h) h) : SlotAffine h p := by
  classical
  have hsum (s : Finset ((σ ⊕ τ) →₀ ℕ))
      (hs : ∀ α ∈ s, Finsupp.weight (lowestSlotWeight h) α ≤ h) :
      SlotAffine h (∑ α ∈ s, monomial α (p.coeff α)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (SlotAffine.zero (σ := σ) (τ := τ) (R := R) (h := h))
    | @insert α s hnot ih =>
      rw [Finset.sum_insert hnot]
      exact (SlotAffine.of_monomial _ hh (hs α (Finset.mem_insert_self _ _))).add
        (ih (fun β hβ => hs β (Finset.mem_insert_of_mem hβ)))
  simpa only [p.support_sum_monomial_coeff] using hsum p.support hp
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open MvPolynomial
def earlierSlot {d : ℕ} (i : Fin d) (j : Fin i.val) : Fin d :=
  ⟨j.val, lt_trans j.isLt i.isLt⟩
def patchVariableWeight {σ : Type*} {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :
    σ ⊕ Fin i.val → ℕ := Sum.elim (fun _ => 1) (fun j => w (earlierSlot i j))
structure PolynomialSlots (σ : Type*) (d : ℕ) (w : Fin d → ℕ) where
  center : (i : Fin d) → MvPolynomial (σ ⊕ Fin i.val) ℝ
  degree : ∀ i, center i ∈ weightedSupportLE (patchVariableWeight w i) (w i)
namespace PolynomialSlots
variable {σ : Type*} {d D E : ℕ} {w : Fin d → ℕ}
noncomputable def slots (A : PolynomialSlots σ d w) (t : σ → ℝ) : TriangularSlots d where
  center x i := aeval (Sum.elim t (fun j => x (earlierSlot i j))) (A.center i)
  lower i x y hxy := by
    apply congrArg (fun f : σ ⊕ Fin i.val → ℝ => aeval f (A.center i))
    funext v
    cases v with
    | inl a => rfl
    | inr j => exact hxy (earlierSlot i j) (by simpa only [Fin.lt_def, earlierSlot] using j.isLt)
noncomputable def prefixSubstitution (I : Fin D → MvPolynomial σ ℝ) (i : Fin E) :
    σ ⊕ Fin (D + i.val) → MvPolynomial (σ ⊕ Fin i.val) ℝ :=
  Sum.elim (fun a => X (Sum.inl a))
    (Fin.addCases (fun j => aeval (fun a => X (Sum.inl a)) (I j))
      (fun j => X (Sum.inr j)))
theorem prefixSubstitution_degree {w : Fin (D + E) → ℕ}
    (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (w (j.castAdd E)))
    (i : Fin E) (v : σ ⊕ Fin (D + i.val)) :
    prefixSubstitution I i v ∈
      weightedSupportLE (patchVariableWeight (fun j => w (j.natAdd D)) i)
        (patchVariableWeight w (i.natAdd D) v) := by
  cases v with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr j =>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [prefixSubstitution, Sum.elim_inr, Fin.addCases_left]
      apply weightedSupportLE_aeval (fun _ : σ => 1)
        (patchVariableWeight (fun j => w (j.natAdd D)) i)
        (fun a => (X (Sum.inl a) : MvPolynomial (σ ⊕ Fin i.val) ℝ))
      · intro a
        exact weightedSupportLE_X _ (Sum.inl a)
      · exact hI k
    · simp only [prefixSubstitution, Sum.elim_inr, Fin.addCases_right]
      exact weightedSupportLE_X (R := ℝ)
        (patchVariableWeight (fun j => w (j.natAdd D)) i) (Sum.inr k)
noncomputable def freezePrefix {w : Fin (D + E) → ℕ}
    (A : PolynomialSlots σ (D + E) w) (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (w (j.castAdd E))) :
    PolynomialSlots σ E (fun j => w (j.natAdd D)) where
  center i := aeval (prefixSubstitution I i) (A.center (i.natAdd D))
  degree i := weightedSupportLE_aeval _ _ _ (prefixSubstitution_degree I hI i)
    (A.degree (i.natAdd D))
theorem freezePrefix_center_eval {w : Fin (D + E) → ℕ}
    (A : PolynomialSlots σ (D + E) w) (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (w (j.castAdd E)))
    (t : σ → ℝ) (x : Fin E → ℝ) (i : Fin E) :
    ((A.freezePrefix I hI).slots t).center x i =
      (A.slots t).center (Fin.append (fun j => aeval t (I j)) x) (i.natAdd D) := by
  simp only [slots, freezePrefix, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : σ ⊕ Fin (D + i.val) → ℝ => aeval f (A.center (i.natAdd D)))
  funext v
  cases v with
  | inl a => simp [prefixSubstitution]
  | inr j =>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [prefixSubstitution, Sum.elim_inr, Fin.addCases_left]
      change aeval (Sum.elim t (fun j => x (earlierSlot i j)))
        (aeval (fun a => (X (Sum.inl a) : MvPolynomial (σ ⊕ Fin i.val) ℝ)) (I k)) =
        Fin.append (fun j => aeval t (I j)) x (k.castAdd E)
      rw [MvPolynomial.comp_aeval_apply, Fin.append_left]
      simp only [aeval_X, Sum.elim_inl]
    · simp only [prefixSubstitution, Sum.elim_inr, Fin.addCases_right]
      change aeval (Sum.elim t (fun j => x (earlierSlot i j)))
        (X (Sum.inr k) : MvPolynomial (σ ⊕ Fin i.val) ℝ) =
        Fin.append (fun j => aeval t (I j)) x ((earlierSlot i k).natAdd D)
      simp only [aeval_X, Sum.elim_inr, Fin.append_right]
end PolynomialSlots
structure PolynomialPatch (σ : Type*) (s d : ℕ) where
  weight : Fin d → ℕ
  weight_pos : ∀ i, 1 ≤ weight i
  weight_le : ∀ i, weight i ≤ s
  weight_mono : Monotone weight
  form : PolynomialSlots σ d weight
  kernel : PatchKernel d
namespace PolynomialPatch
variable {σ : Type*} {s d D E : ℕ}
noncomputable def value (A : PolynomialPatch σ s d) (t : σ → ℝ) : ℝ :=
  (A.form.slots t).patchValue A.kernel
theorem value_mem_Icc (A : PolynomialPatch σ s d) (t : σ → ℝ) :
    A.value t ∈ Set.Icc (0 : ℝ) 1 := (A.form.slots t).patchValue_mem_Icc A.kernel
noncomputable def freezePrefix (A : PolynomialPatch σ s (D + E))
    (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (A.weight (j.castAdd E)))
    (z : Fin D → ℝ) : PolynomialPatch σ s E where
  weight i := A.weight (i.natAdd D)
  weight_pos i := A.weight_pos _
  weight_le i := A.weight_le _
  weight_mono i j hij := A.weight_mono (by simpa only [Fin.le_def, Fin.val_natAdd,
    Nat.add_le_add_iff_left] using hij)
  form := A.form.freezePrefix I hI
  kernel := A.kernel.freeze z
end PolynomialPatch
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
namespace PolynomialSlots
theorem slots_freezePrefix {σ : Type*} {D E : ℕ} {w : Fin (D + E) → ℕ}
    (A : PolynomialSlots σ (D + E) w) (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (w (j.castAdd E)))
    (t : σ → ℝ) :
    (A.freezePrefix I hI).slots t = (A.slots t).dropPrefix (fun j => aeval t (I j)) := by
  apply TriangularSlots.ext
  intro x i
  exact A.freezePrefix_center_eval I hI t x i
end PolynomialSlots
namespace PolynomialPatch
variable {σ : Type*} {s D E : ℕ}
theorem value_rank_zero (A : PolynomialPatch σ s 0) (t : σ → ℝ) :
    A.value t = A.kernel.value 0 := by
  have h := (A.form.slots t).patchValue_eq_at_residual A.kernel
    (b := 0) (fun i => Fin.elim0 i)
  have hr : (A.form.slots t).residual 0 = 0 := Subsingleton.elim _ _
  simpa only [value, hr] using h
theorem freezePrefix_value (A : PolynomialPatch σ s (D + E))
    (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (A.weight (j.castAdd E)))
    (z : Fin D → ℝ) (t : σ → ℝ) :
    (A.freezePrefix I (by exact hI) z).value t =
      ((A.form.slots t).dropPrefix (fun j => aeval t (I j))).patchValue (A.kernel.freeze z) := by
  change ((A.form.freezePrefix I hI).slots t).patchValue _ = _
  rw [PolynomialSlots.slots_freezePrefix]
  rfl
theorem freezePrefix_error (A : PolynomialPatch σ s (D + E))
    (I : Fin D → MvPolynomial σ ℝ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (A.weight (j.castAdd E)))
    (z : Fin D → ℝ) (t : σ → ℝ) (b : Fin D → ℤ) {ε : ℝ}
    (hint : ∀ j, aeval t (I j) = (b j : ℝ))
    (hz : ∀ i, |z i| ≤ 1 / 4) (hε : ε < 1 / 12)
    (hclose : dist ((A.form.slots t).takePrefix.residual b) z ≤ ε) :
    dist (A.value t) ((A.freezePrefix I hI z).value t) ≤ A.kernel.lip * ε := by
  have h := (A.form.slots t).takePrefix.patchValue_freeze_prefix
    (A.form.slots t).dropPrefix A.kernel b z hz hε hclose
  rw [TriangularSlots.append_take_drop] at h
  rw [freezePrefix_value, show (fun j => aeval t (I j)) = (fun j => (b j : ℝ)) from funext hint]
  exact h
end PolynomialPatch
noncomputable def shiftedParameterPolynomials {σ : Type*} {D : ℕ}
    (I : Fin D → MvPolynomial σ ℝ) (t₀ : σ → ℝ) (b₀ : Fin D → ℤ) :
    Fin D → MvPolynomial σ ℝ := fun i => C (b₀ i : ℝ) + I i - C (aeval t₀ (I i))
theorem shiftedParameterPolynomials_degree {σ : Type*} {D : ℕ}
    (I : Fin D → MvPolynomial σ ℝ) (t₀ : σ → ℝ) (b₀ : Fin D → ℤ)
    (w : Fin D → ℕ)
    (hI : ∀ i, I i ∈ weightedSupportLE (fun _ : σ => 1) (w i)) :
    ∀ i, shiftedParameterPolynomials I t₀ b₀ i ∈ weightedSupportLE (fun _ : σ => 1) (w i) := by
  intro i
  exact (weightedSupportLE _ _).sub_mem
    ((weightedSupportLE _ _).add_mem (weightedSupportLE_C _ _ _) (hI i))
    (weightedSupportLE_C _ _ _)
theorem shiftedParameterPolynomials_eval {σ : Type*} {D : ℕ}
    (I : Fin D → MvPolynomial σ ℝ) (t₀ t : σ → ℝ) (b₀ : Fin D → ℤ) :
    ∀ i, aeval t (shiftedParameterPolynomials I t₀ b₀ i) =
      (b₀ i : ℝ) + aeval t (I i) - aeval t₀ (I i) := by
  intro i
  simp only [shiftedParameterPolynomials, map_add, map_sub, aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
namespace PolynomialPatch
theorem exists_freeze_affine_layer {σ : Type*} {s D E : ℕ}
    (A : PolynomialPatch σ s (D + E))
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i j, i ≤ j → M i j = 0)
    (U : Set (σ → ℝ)) (P : (σ → ℝ) → Fin D → ℝ)
    (I : Fin D → MvPolynomial σ ℝ) (v : (σ → ℝ) → Fin D → ℤ)
    (hI : ∀ j, I j ∈ weightedSupportLE (fun _ : σ => 1) (A.weight (j.castAdd E)))
    (hint : ∀ t ∈ U, ∀ j, aeval t (I j) = (v t j : ℝ))
    (hhead : ∀ t ∈ U, (A.form.slots t).takePrefix = TriangularSlots.affineBlock M hM (P t))
    (t₀ : σ → ℝ) (ht₀ : t₀ ∈ U) (bref : Fin (D + E) → ℤ)
    (href : A.kernel.value ((A.form.slots t₀).residual bref) ≠ 0)
    {ε : ℝ} (hε : ε < 1 / 12)
    (hosc : ∀ t ∈ U, ‖(1 - M).mulVec
      ((P t - fun j => aeval t (I j)) - (P t₀ - fun j => aeval t₀ (I j)))‖ ≤ ε) :
    ∃ F : PolynomialPatch σ s E, F.kernel.lip = A.kernel.lip ∧
      (∀ i, F.weight i = A.weight (i.natAdd D)) ∧
      ∀ t ∈ U, dist (A.value t) (F.value t) ≤ A.kernel.lip * ε := by
  let b₀ := slotPrefix bref
  let z := (A.form.slots t₀).takePrefix.residual b₀
  let J := shiftedParameterPolynomials I t₀ b₀
  have hJ : ∀ j, J j ∈ weightedSupportLE (fun _ : σ => 1) (A.weight (j.castAdd E)) :=
    shiftedParameterPolynomials_degree I t₀ b₀ _ hI
  refine ⟨A.freezePrefix J hJ z, rfl, (fun _ => rfl), ?_⟩
  have hz : ∀ i, |z i| ≤ 1 / 4 := by
    intro i
    have h := A.kernel.support _ href (i.castAdd E)
    simpa only [z, b₀, TriangularSlots.takePrefix_residual, slotPrefix] using h
  intro t ht
  have hJvalue : ∀ j, aeval t (J j) = (shiftedIntegerBlock v t₀ b₀ t j : ℝ) := by
    intro j
    simp only [J, shiftedParameterPolynomials_eval, hint t ht, hint t₀ ht₀,
      shiftedIntegerBlock, Pi.add_apply, Pi.sub_apply, Int.cast_sub, Int.cast_add]
  apply A.freezePrefix_error J hJ z t (shiftedIntegerBlock v t₀ b₀ t) hJvalue hz hε
  change dist ((A.form.slots t).takePrefix.residual (shiftedIntegerBlock v t₀ b₀ t))
    ((A.form.slots t₀).takePrefix.residual b₀) ≤ ε
  rw [hhead t ht, hhead t₀ ht₀, affine_residual_shift_dist]
  simpa only [hint t ht, hint t₀ ht₀] using hosc t ht
end PolynomialPatch
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
namespace PolynomialSlots
variable {σ τ : Type*} {d : ℕ} {w : Fin d → ℕ}
noncomputable def parameterSubstitution (f : σ → MvPolynomial τ ℝ) (i : Fin d) :
    σ ⊕ Fin i.val → MvPolynomial (τ ⊕ Fin i.val) ℝ :=
  Sum.elim (fun a => aeval (fun b => X (Sum.inl b)) (f a)) (fun j => X (Sum.inr j))
theorem parameterSubstitution_degree (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (i : Fin d)
    (v : σ ⊕ Fin i.val) :
    parameterSubstitution f i v ∈
      weightedSupportLE (patchVariableWeight (σ := τ) w i)
        (patchVariableWeight (σ := σ) w i v) := by
  cases v with
  | inl a =>
    apply weightedSupportLE_aeval (fun _ : τ => 1) (patchVariableWeight w i)
    · intro b
      exact weightedSupportLE_X _ (Sum.inl b)
    · exact hf a
  | inr j => exact weightedSupportLE_X _ (Sum.inr j)
noncomputable def reparam (A : PolynomialSlots σ d w) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) : PolynomialSlots τ d w where
  center i := aeval (parameterSubstitution f i) (A.center i)
  degree i := weightedSupportLE_aeval _ _ _ (parameterSubstitution_degree f hf i) (A.degree i)
theorem reparam_slots (A : PolynomialSlots σ d w) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (t : τ → ℝ) :
    (A.reparam f hf).slots t = A.slots (fun a => aeval t (f a)) := by
  apply TriangularSlots.ext
  intro x i
  simp only [slots, reparam, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun g : σ ⊕ Fin i.val → ℝ => aeval g (A.center i))
  funext v
  cases v with
  | inl a =>
    simp only [parameterSubstitution, Sum.elim_inl, MvPolynomial.comp_aeval_apply, aeval_X]
  | inr j => simp [parameterSubstitution]
end PolynomialSlots
namespace PolynomialPatch
variable {σ τ : Type*} {s d : ℕ}
noncomputable def reparam (A : PolynomialPatch σ s d) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) : PolynomialPatch τ s d where
  weight := A.weight
  weight_pos := A.weight_pos
  weight_le := A.weight_le
  weight_mono := A.weight_mono
  form := A.form.reparam f hf
  kernel := A.kernel
theorem reparam_value (A : PolynomialPatch σ s d) (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (t : τ → ℝ) :
    (A.reparam f hf).value t = A.value (fun a => aeval t (f a)) := by
  change ((A.form.reparam f hf).slots t).patchValue A.kernel = _
  rw [PolynomialSlots.reparam_slots]
  rfl
noncomputable def affineLineParameters (a q : σ → ℝ) : σ → MvPolynomial Unit ℝ :=
  fun i => C (a i) + q i • X ()
theorem affineLineParameters_degree (a q : σ → ℝ) (i : σ) :
    affineLineParameters a q i ∈ weightedSupportLE (fun _ : Unit => 1) 1 :=
  (weightedSupportLE _ _).add_mem (weightedSupportLE_C _ _ _)
    ((weightedSupportLE _ _).smul_mem _ (weightedSupportLE_X _ ()))
noncomputable def onAffineLine (A : PolynomialPatch σ s d) (a q : σ → ℝ) :
    PolynomialPatch Unit s d := A.reparam (affineLineParameters a q) (affineLineParameters_degree a q)
theorem onAffineLine_value (A : PolynomialPatch σ s d) (a q : σ → ℝ) (n : ℝ) :
    (A.onAffineLine a q).value (fun _ => n) = A.value (fun i => a i + q i * n) := by
  rw [onAffineLine, reparam_value]
  congr 1
  funext i
  simp [affineLineParameters]
end PolynomialPatch
end Erdos3
end
section
namespace Erdos3
namespace PolynomialPatch
variable {σ : Type*} {s D E : ℕ}
def constant (σ : Type*) (s : ℕ) (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    PolynomialPatch σ s 0 where
  weight := Fin.elim0
  weight_pos := fun i => Fin.elim0 i
  weight_le := fun i => Fin.elim0 i
  weight_mono i := Fin.elim0 i
  form := { center := fun i => Fin.elim0 i, degree := fun i => Fin.elim0 i }
  kernel := {
    value := fun _ => c
    nonneg := fun _ => hc.1
    le_one := fun _ => hc.2
    support := fun _ _ i => Fin.elim0 i
    lip := 0
    lipschitz := LipschitzWith.const c }
@[simp] theorem constant_value (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) (t : σ → ℝ) :
    (constant σ s c hc).value t = c := by
  exact ((constant σ s c hc).form.slots t).patchValue_eq_at_residual (constant σ s c hc).kernel
    (b := 0) (fun i => Fin.elim0 i)
@[simp] theorem constant_lip (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    (constant σ s c hc).kernel.lip = 0 := rfl
end PolynomialPatch
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem monotone_weight_layer {d h : ℕ} (w : Fin d → ℕ)
    (hmono : Monotone w) (hmin : ∀ i, h ≤ w i) :
    ∃ D ≤ d, (∀ i : Fin d, i.val < D → w i = h) ∧
      ∀ i : Fin d, D ≤ i.val → h + 1 ≤ w i := by
  classical
  let test := fun n : ℕ => d ≤ n ∨ ∃ hn : n < d, h < w ⟨n, hn⟩
  have hex : ∃ n, test n := ⟨d, Or.inl le_rfl⟩
  let D := Nat.find hex
  have hD : D ≤ d := Nat.find_le (Or.inl le_rfl : test d)
  refine ⟨D, hD, ?_, ?_⟩
  · intro i hi
    have hn := Nat.find_min hex hi
    have hle : w i ≤ h := by
      by_contra hnle
      exact hn (Or.inr ⟨i.isLt, lt_of_not_ge hnle⟩)
    exact le_antisymm hle (hmin i)
  · intro i hi
    have hs : test D := Nat.find_spec hex
    rcases hs with hs | ⟨hDd, hs⟩
    · omega
    · have hwi := hmono (show (⟨D, hDd⟩ : Fin d) ≤ i from hi)
      omega
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem symmetricInterval_card (N : ℕ) :
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc]
  omega
theorem symmetricInterval_sum_dilation (f : ℤ → ℝ) (hf : ∀ n, 0 ≤ f n)
    (a : ℤ) (ha : a ≠ 0) (H N : ℕ) (hsize : |(a : ℝ)| * H ≤ N) :
    (∑ n ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), f (a * n)) ≤
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n := by
  classical
  have hsizeZ : |a| * (H : ℤ) ≤ (N : ℤ) := by exact_mod_cast hsize
  have hinj : Function.Injective (fun n : ℤ => a * n) := fun _ _ h => mul_left_cancel₀ ha h
  have hsub : (Finset.Icc (-(H : ℤ)) (H : ℤ)).image (fun n => a * n) ⊆
      Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    have hmabs : |m| ≤ (H : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hm)
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hmabs (abs_nonneg a)).trans hsizeZ
  rw [← Finset.sum_image (fun _ _ _ _ h => hinj h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hf n)
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open Module
theorem gram_det_basis_change {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) (v : ι → E) :
    (Matrix.gram ℝ v).det = (b.det v) ^ 2 * (Matrix.gram ℝ b).det := by
  classical
  let o : OrthonormalBasis ι ℝ E := (stdOrthonormalBasis ℝ E).reindex
    (Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using finrank_eq_card_basis b))
  have hd (w : ι → E) : (Matrix.gram ℝ w).det = (o.toBasis.toMatrix w).det ^ 2 := by
    rw [Matrix.gram_eq_conjTranspose_mul o w, Matrix.det_mul, Matrix.det_conjTranspose]
    have he : o.toBasis.toMatrix w = Matrix.of (fun i j => o.repr (w j) i) := by
      ext i j
      rfl
    rw [he]
    simp [pow_two]
  rw [hd v, hd b, b.det_apply, ← o.toBasis.toMatrix_mul_toMatrix b v, Matrix.det_mul]
  ring
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open Module
theorem basis_inr_repr_zero_of_mem_inl_span
    {α β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis (α ⊕ β) ℝ E) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i)))) (j : β) :
    b.repr x (Sum.inr j) = 0 := by
  classical
  have hle : Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i))) ≤
      LinearMap.ker (b.coord (Sum.inr j)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    simp
  exact hle hx
theorem gram_det_orthogonal_block
    {α β E : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis (α ⊕ β) ℝ E) :
    let U := Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i)))
    (Matrix.gram ℝ b).det = (Matrix.gram ℝ (fun i : α => b (Sum.inl i))).det *
      (Matrix.gram ℝ (fun j : β => b (Sum.inr j) - U.starProjection (b (Sum.inr j)))).det := by
  classical
  let U := Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i)))
  let w : β → E := fun j => b (Sum.inr j) - U.starProjection (b (Sum.inr j))
  let g : (α ⊕ β) → E := Sum.elim (fun i => b (Sum.inl i)) w
  let C : Matrix α β ℝ := fun i j => -b.repr (U.starProjection (b (Sum.inr j))) (Sum.inl i)
  have hz (i j : β) : b.repr (U.starProjection (b (Sum.inr j))) (Sum.inr i) = 0 :=
    basis_inr_repr_zero_of_mem_inl_span b (U.starProjection_apply_mem _) i
  have hM : b.toMatrix g = Matrix.fromBlocks 1 C 0 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change b.repr (b (Sum.inl j)) (Sum.inl i) = (1 : Matrix α α ℝ) i j
        simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
      | inr j =>
        change b.repr (w j) (Sum.inl i) = C i j
        simp [w, C]
    | inr i =>
      cases j with
      | inl j =>
        change b.repr (b (Sum.inl j)) (Sum.inr i) = 0
        simp
      | inr j =>
        change b.repr (w j) (Sum.inr i) = (1 : Matrix β β ℝ) i j
        simp [w, hz, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  have hdet : b.det g = 1 := by
    rw [b.det_apply, hM, Matrix.det_fromBlocks_zero₂₁]
    simp
  have hgram : (Matrix.gram ℝ g).det = (Matrix.gram ℝ b).det := by
    rw [gram_det_basis_change b g, hdet, one_pow, one_mul]
  have horth (i : α) (j : β) : inner ℝ (b (Sum.inl i)) (w j) = 0 := by
    have hi : b (Sum.inl i) ∈ U := Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal hi
      (Submodule.sub_starProjection_mem_orthogonal (K := U) (b (Sum.inr j)))
  have hblock : Matrix.gram ℝ g = Matrix.fromBlocks
      (Matrix.gram ℝ (fun i : α => b (Sum.inl i))) 0 0 (Matrix.gram ℝ w) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact horth i j
    | inr i =>
      cases j with
      | inl j =>
        change inner ℝ (w i) (b (Sum.inl j)) = 0
        rw [real_inner_comm]
        exact horth j i
      | inr j => rfl
  rw [← hgram, hblock, Matrix.det_fromBlocks_zero₂₁]
end Erdos3
end
end OAI
end

section
namespace OAI
section
open scoped BigOperators ComplexConjugate ENNReal Real
open Finset Function MeasureTheory Set
namespace Erdos3.CircleFourier
noncomputable section
abbrev Circle := UnitAddCircle
def integerDistance (x : Circle) : ℝ := ‖x‖
theorem integerDistance_nonneg (x : Circle) : 0 ≤ integerDistance x := norm_nonneg x
@[simp]
theorem integerDistance_coe (x : ℝ) :
    integerDistance (x : Circle) = |x - round x| := by
  simp [integerDistance, UnitAddCircle.norm_eq]
def character (x : Circle) : ℂ := AddCircle.toCircle x
@[simp]
theorem character_zero : character 0 = 1 := by
  simp [character]
@[simp]
theorem character_add (x y : Circle) : character (x + y) = character x * character y := by
  unfold character
  rw [AddCircle.toCircle_add]
  rfl
@[simp]
theorem character_neg (x : Circle) : character (-x) = star (character x) := by
  unfold character
  rw [AddCircle.toCircle_neg, _root_.Circle.coe_inv, Complex.inv_def,
    _root_.Circle.normSq_coe]
  simp
@[simp]
theorem character_nsmul (n : ℕ) (x : Circle) : character (n • x) = character x ^ n := by
  unfold character
  rw [AddCircle.toCircle_nsmul]
  rfl
@[simp]
theorem norm_character (x : Circle) : ‖character x‖ = 1 := by
  exact Circle.norm_coe _
def geometricCharacterSum (N : ℕ) (x : Circle) : ℂ :=
  ∑ n ∈ range N, character (n • x)
theorem geometricCharacterSum_mul (N : ℕ) (x : Circle) :
    geometricCharacterSum N x * (character x - 1) = character (N • x) - 1 := by
  simp only [geometricCharacterSum, character_nsmul]
  exact geom_sum_mul (character x) N
theorem norm_character_sub_one_le_two (x : Circle) : ‖character x - 1‖ ≤ 2 := by
  calc
    ‖character x - 1‖ ≤ ‖character x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by norm_num
theorem four_mul_integerDistance_le_norm_character_sub_one (x : Circle) :
    4 * integerDistance x ≤ ‖character x - 1‖ := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  let y : ℝ := r - round r
  have hyabs : |y| ≤ 1 / 2 := by
    simpa [y] using abs_sub_round r
  have hypi_abs : |π * y| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hsin : 2 * |y| ≤ |Real.sin (π * y)| := by
    have h := Real.mul_abs_le_abs_sin hypi_abs
    calc
      2 * |y| = (2 / π) * |π * y| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        field_simp [Real.pi_ne_zero]
      _ ≤ |Real.sin (π * y)| := h
  have hry : (r : Circle) = (y : Circle) := by
    simp [y, sub_eq_add_neg]
  have hcharacter :
      character (y : Circle) = Complex.exp (Complex.I * (2 * π * y : ℝ)) := by
    unfold character
    rw [AddCircle.toCircle, Function.Periodic.lift_coe, Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [integerDistance_coe]
  change 4 * |y| ≤ _
  rw [hry, hcharacter, Complex.norm_exp_I_mul_ofReal_sub_one]
  change 4 * |y| ≤ |2 * Real.sin ((2 * π * y) / 2)|
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    4 * |y| = 2 * (2 * |y|) := by ring
    _ ≤ 2 * |Real.sin (π * y)| :=
      mul_le_mul_of_nonneg_left hsin (by norm_num)
    _ = 2 * |Real.sin ((2 * π * y) / 2)| := by ring_nf
theorem two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one
    (N : ℕ) (x : Circle) :
    2 * integerDistance x * ‖geometricCharacterSum N x‖ ≤ 1 := by
  have hprod :
      ‖geometricCharacterSum N x‖ * ‖character x - 1‖ ≤ 2 := by
    rw [← norm_mul, geometricCharacterSum_mul]
    exact norm_character_sub_one_le_two _
  have hden := four_mul_integerDistance_le_norm_character_sub_one x
  have hnorm : 0 ≤ ‖geometricCharacterSum N x‖ := norm_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hden hnorm]
end
end Erdos3.CircleFourier
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def latticeHyperplane (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) : Submodule ℤ f.ker :=
  ZLattice.comap ℝ Λ f.ker.subtype
@[simp]
theorem mem_latticeHyperplane (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) (x : f.ker) :
    x ∈ latticeHyperplane Λ f ↔ (x : E) ∈ Λ := Iff.rfl
noncomputable def hyperplaneRetraction (f : E →ₗ[ℝ] ℝ) (w : E) (hw : f w = 1) :
    E →ₗ[ℝ] f.ker where
  toFun x := ⟨x - f x • w, by simp only [LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    change (x + y) - f (x + y) • w = (x - f x • w) + (y - f y • w)
    rw [map_add, add_smul]
    abel
  map_smul' a x := by
    apply Subtype.ext
    change a • x - f (a • x) • w = a • (x - f x • w)
    rw [map_smul, smul_eq_mul, smul_sub, smul_smul]
@[simp]
theorem hyperplaneRetraction_coe (f : E →ₗ[ℝ] ℝ) (w : E) (hw : f w = 1) (x : E) :
    (hyperplaneRetraction f w hw x : E) = x - f x • w := rfl

@[simp]
theorem hyperplaneRetraction_on_kernel (f : E →ₗ[ℝ] ℝ) (w : E) (hw : f w = 1) (x : f.ker) :
    hyperplaneRetraction f w hw (x : E) = x := by
  apply Subtype.ext
  simp only [hyperplaneRetraction_coe, LinearMap.mem_ker.mp x.property, zero_smul, sub_zero]
theorem hyperplaneRetraction_mem (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) (x : E) (hx : x ∈ Λ) :
    hyperplaneRetraction f w hw x ∈ latticeHyperplane Λ f := by
  change x - f x • w ∈ Λ
  obtain ⟨n, hn⟩ := hint x hx
  rw [hn]
  simpa only [Int.cast_smul_eq_zsmul] using Λ.sub_mem hx (Λ.smul_mem n hwΛ)
theorem latticeHyperplane_span_top (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) :
    Submodule.span ℝ (latticeHyperplane Λ f : Set f.ker) = ⊤ := by
  let S := Submodule.span ℝ (latticeHyperplane Λ f : Set f.ker)
  have hall : ∀ x : E, hyperplaneRetraction f w hw x ∈ S := by
    intro x
    have hx : x ∈ Submodule.span ℝ (Λ : Set E) := by rw [hspan]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hyperplaneRetraction_mem Λ f hint w hwΛ hw x hx)
    | zero => simpa only [map_zero] using S.zero_mem
    | add x y hx hy hpx hpy => simpa only [map_add] using S.add_mem hpx hpy
    | smul a x hx hpx => simpa only [map_smul] using S.smul_mem a hpx
  apply top_le_iff.mp
  intro x hx
  simpa only [hyperplaneRetraction_on_kernel] using hall (x : E)
instance latticeHyperplane_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (f : E →ₗ[ℝ] ℝ) : DiscreteTopology (latticeHyperplane Λ f) :=
  ZLattice.comap_discreteTopology ℝ Λ (by fun_prop) Subtype.val_injective
theorem latticeHyperplane_isZLattice (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) :
    IsZLattice ℝ (latticeHyperplane Λ f) :=
  ⟨latticeHyperplane_span_top Λ f (IsZLattice.span_top (K := ℝ)) hint w hwΛ hw⟩
theorem hyperplane_finrank [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ)
    (w : E) (hw : f w = 1) : Module.finrank ℝ f.ker + 1 = Module.finrank ℝ E := by
  have hsurj : Function.Surjective f := by
    intro a
    exact ⟨a • w, by simp only [map_smul, hw, smul_eq_mul, mul_one]⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h
  omega
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def integralLatticeValue (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (x : Λ) : ℤ :=
  (hint x x.property).choose
theorem integralLatticeValue_cast (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (x : Λ) :
    (integralLatticeValue Λ f hint x : ℝ) = f (x : E) :=
  (hint x x.property).choose_spec.symm
noncomputable def integralLatticeCoordinate (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) : Λ →ₗ[ℤ] ℤ where
  toFun := integralLatticeValue Λ f hint
  map_add' x y := by
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_add, integralLatticeValue_cast, Submodule.coe_add, map_add]
  map_smul' a x := by
    apply Int.cast_injective (α := ℝ)
    simp only [integralLatticeValue_cast, Submodule.coe_smul, map_zsmul, RingHom.id_apply,
      smul_eq_mul, Int.cast_mul, zsmul_eq_mul]
theorem integralLatticeCoordinate_cast (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (x : Λ) :
    (integralLatticeCoordinate Λ f hint x : ℝ) = f (x : E) :=
  integralLatticeValue_cast Λ f hint x
end Erdos3
end
section
namespace Erdos3
open Filter
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem lattice_gaussian_summable (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) (x : E) :
    Summable (fun m : Λ => Real.exp (-Real.pi * t * ‖x - (m : E)‖ ^ 2)) := by
  let r : ℝ := -(Module.finrank ℤ Λ : ℝ) - 1
  have hr : r < -(Module.finrank ℤ Λ : ℝ) := by dsimp [r]; linarith
  have hs := ZLattice.summable_norm_sub_rpow Λ r hr x
  have hc : IsClosed (Λ : Set E) := @AddSubgroup.isClosed_of_discrete E _ _ _ _
    Λ.toAddSubgroup (inferInstanceAs (DiscreteTopology Λ))
  have he : Topology.IsClosedEmbedding (fun m : Λ => (m : E) - x) := by
    exact (Homeomorph.subRight x).isClosedEmbedding.comp (Λ.isClosedEmbedding_subtype hc)
  have hn : Tendsto (fun m : Λ => ‖(m : E) - x‖) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding he
  have hd := (rexp_neg_quadratic_isLittleO_rpow_atTop
    (show -Real.pi * t < 0 by nlinarith [Real.pi_pos]) 0 r).isBigO.comp_tendsto hn
  have hsum := summable_of_isBigO hs hd
  simpa only [Function.comp_def, zero_mul, add_zero, norm_sub_rev] using hsum
noncomputable def latticeGaussianMass (Λ : Submodule ℤ E) (t : ℝ) (x : E) : ℝ :=
  ∑' m : Λ, Real.exp (-Real.pi * t * ‖x - (m : E)‖ ^ 2)
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem latticeGaussianMass_nonneg (Λ : Submodule ℤ E) (t : ℝ) (x : E) :
    0 ≤ latticeGaussianMass Λ t x := tsum_nonneg (fun _ => (Real.exp_pos _).le)
theorem latticeGaussianMass_pos (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) (x : E) : 0 < latticeGaussianMass Λ t x := by
  have h := (lattice_gaussian_summable Λ ht x).le_tsum (0 : Λ) (fun _ _ => (Real.exp_pos _).le)
  exact (Real.exp_pos _).trans_le h
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem latticeGaussianMass_add_lattice (Λ : Submodule ℤ E) (t : ℝ) (x : E) (v : Λ) :
    latticeGaussianMass Λ t (x + (v : E)) = latticeGaussianMass Λ t x := by
  have h := (Equiv.addRight v).tsum_eq (fun m : Λ => Real.exp (-Real.pi * t * ‖x + (v : E) - (m : E)‖ ^ 2))
  simpa only [latticeGaussianMass, Equiv.coe_addRight, Submodule.coe_add, add_sub_add_right_eq_sub] using h.symm
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem latticeGaussianMass_eq_of_sub_mem (Λ : Submodule ℤ E) (t : ℝ) {x y : E}
    (hxy : x - y ∈ Λ) : latticeGaussianMass Λ t x = latticeGaussianMass Λ t y := by
  have h := latticeGaussianMass_add_lattice Λ t y ⟨x - y, hxy⟩
  simpa only [add_sub_cancel] using h
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def latticeHyperplaneRetraction (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) : Λ →ₗ[ℤ] latticeHyperplane Λ f where
  toFun x := ⟨hyperplaneRetraction f w hw x, hyperplaneRetraction_mem Λ f hint w hwΛ hw x x.property⟩
  map_add' x y := by
    apply Subtype.ext
    change hyperplaneRetraction f w hw ((x : E) + y) = _
    exact map_add (hyperplaneRetraction f w hw) (x : E) (y : E)
  map_smul' n x := by
    apply Subtype.ext
    change hyperplaneRetraction f w hw (n • (x : E)) = n • hyperplaneRetraction f w hw x
    exact map_zsmul (hyperplaneRetraction f w hw) n (x : E)
noncomputable def latticeHyperplaneSplit (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) :
    Λ ≃ₗ[ℤ] (latticeHyperplane Λ f × ℤ) :=
  { (latticeHyperplaneRetraction Λ f hint w hwΛ hw).prod (integralLatticeCoordinate Λ f hint) with
    invFun y := ⟨((y.1 : f.ker) : E) + y.2 • w,
      Λ.add_mem ((mem_latticeHyperplane Λ f (y.1 : f.ker)).mp y.1.property) (Λ.smul_mem y.2 hwΛ)⟩
    left_inv x := by
      apply Subtype.ext
      change (x : E) - f (x : E) • w + integralLatticeCoordinate Λ f hint x • w = (x : E)
      rw [← Int.cast_smul_eq_zsmul ℝ, integralLatticeCoordinate_cast]
      exact sub_add_cancel _ _
    right_inv y := by
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        change ((y.1 : f.ker) : E) + y.2 • w -
          f (((y.1 : f.ker) : E) + y.2 • w) • w = ((y.1 : f.ker) : E)
        have hy : f ((y.1 : f.ker) : E) = 0 := (y.1 : f.ker).property
        rw [map_add, map_zsmul, hy, hw, zero_add, zsmul_eq_mul, mul_one,
          Int.cast_smul_eq_zsmul]
        exact add_sub_cancel_right _ _
      · apply Int.cast_injective (α := ℝ)
        change (integralLatticeCoordinate Λ f hint _ : ℝ) = (y.2 : ℝ)
        rw [integralLatticeCoordinate_cast]
        change f (((y.1 : f.ker) : E) + y.2 • w) = (y.2 : ℝ)
        have hy : f ((y.1 : f.ker) : E) = 0 := (y.1 : f.ker).property
        simp only [map_add, map_zsmul, hy, hw, zero_add, zsmul_eq_mul, mul_one] }
theorem latticeHyperplaneSplit_symm_coe (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) (y : latticeHyperplane Λ f × ℤ) :
    ((latticeHyperplaneSplit Λ f hint w hwΛ hw).symm y : E) =
      ((y.1 : f.ker) : E) + y.2 • w := rfl

end Erdos3
end
section
namespace Erdos3
theorem integer_functional_image_generator {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f : M →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    ∃ (m : ℤ) (w : M), m ≠ 0 ∧ f w = m ∧ ∀ x, ∃ n : ℤ, f x = n * m := by
  let m := Submodule.IsPrincipal.generator f.range
  have hspan : Submodule.span ℤ {m} = f.range := Submodule.IsPrincipal.span_singleton_generator _
  obtain ⟨w, hw⟩ := Submodule.IsPrincipal.generator_mem f.range
  have hm : m ≠ 0 := by
    intro hm
    have hz : f.range = ⊥ := by rw [← hspan, hm]; simp
    exact hf (LinearMap.range_eq_bot.mp hz)
  refine ⟨m, w, hm, hw, ?_⟩
  intro x
  have hx : f x ∈ Submodule.span ℤ {m} := by rw [hspan]; exact ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨n, (by simpa only [smul_eq_mul] using hn.symm)⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem integralLatticeCoordinate_ne_zero (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (hf : f ≠ 0) :
    integralLatticeCoordinate Λ f hint ≠ 0 := by
  intro hz
  apply hf
  apply LinearMap.ext_on hspan
  intro x hx
  have h := integralLatticeCoordinate_cast Λ f hint ⟨x, hx⟩
  rw [hz, LinearMap.zero_apply, Int.cast_zero] at h
  exact h.symm
theorem exists_primitive_lattice_functional (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (hf : f ≠ 0) :
    ∃ (m : ℤ) (g : E →ₗ[ℝ] ℝ) (w : E), m ≠ 0 ∧
      f = (m : ℝ) • g ∧ (∀ x ∈ Λ, ∃ n : ℤ, g x = (n : ℝ)) ∧
      w ∈ Λ ∧ g w = 1 ∧ g.ker = f.ker := by
  obtain ⟨m, w, hm, hw, hmult⟩ := integer_functional_image_generator
    (integralLatticeCoordinate Λ f hint) (integralLatticeCoordinate_ne_zero Λ f hspan hint hf)
  let g : E →ₗ[ℝ] ℝ := (m : ℝ)⁻¹ • f
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hg (x : E) : g x = f x / m := by simp only [g, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hfw : f (w : E) = (m : ℝ) := by
    rw [← integralLatticeCoordinate_cast Λ f hint w, hw]
  refine ⟨m, g, w, hm, ?_, ?_, w.property, ?_, ?_⟩
  · ext x
    simp only [LinearMap.smul_apply, smul_eq_mul, hg]
    field_simp
  · intro x hx
    obtain ⟨n, hn⟩ := hmult ⟨x, hx⟩
    refine ⟨n, ?_⟩
    rw [hg, ← integralLatticeCoordinate_cast Λ f hint ⟨x, hx⟩, hn, Int.cast_mul]
    exact mul_div_cancel_right₀ (n : ℝ) hmR
  · rw [hg, hfw, div_self hmR]
  · ext x
    simp only [LinearMap.mem_ker, hg, div_eq_zero_iff, hmR, or_false]
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
omit [NormedSpace ℝ E] in
theorem gaussian_translate_bound (t R : ℝ) (ht : 0 ≤ t) (hR : 0 ≤ R)
    (x m : E) (hx : ‖x‖ ≤ R) :
    Real.exp (-Real.pi * t * ‖x - m‖ ^ 2) ≤
      Real.exp (Real.pi * t * R ^ 2) * Real.exp (-Real.pi * (t / 2) * ‖m‖ ^ 2) := by
  have htriangle : ‖m‖ ≤ ‖x - m‖ + ‖x‖ := by
    calc
      ‖m‖ = ‖(m - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖m - x‖ + ‖x‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  have hsquare : ‖m‖ ^ 2 ≤ 2 * ‖x - m‖ ^ 2 + 2 * R ^ 2 := by
    have hx0 := norm_nonneg x
    have hm0 := norm_nonneg m
    have hxm0 := norm_nonneg (x - m)
    nlinarith [sq_nonneg (‖x - m‖ - ‖x‖)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht)
    (sub_nonneg.mpr hsquare)]
variable [FiniteDimensional ℝ E]
theorem continuousOn_latticeGaussianMass (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn (latticeGaussianMass Λ t) (Metric.closedBall 0 R) := by
  have hs := (lattice_gaussian_summable Λ (half_pos ht) 0).mul_left
    (Real.exp (Real.pi * t * R ^ 2))
  apply continuousOn_tsum (fun _ => (by fun_prop : Continuous _).continuousOn) hs
  intro m x hx
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_sub, norm_neg]
  exact gaussian_translate_bound t R ht.le hR x m (by simpa using hx)
theorem continuous_latticeGaussianMass (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) : Continuous (latticeGaussianMass Λ t) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (continuousOn_latticeGaussianMass Λ ht (‖x‖ + 1) (by positivity)).continuousAt
    (Metric.closedBall_mem_nhds_of_mem (by simp))
end Erdos3
end
section
namespace Erdos3
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def latticeHyperplaneBasis (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1)
    (b : Module.Basis ι ℤ (latticeHyperplane Λ f)) : Module.Basis (ι ⊕ Unit) ℤ Λ :=
  (b.prod (Module.Basis.singleton Unit ℤ)).map
    (latticeHyperplaneSplit Λ f hint w hwΛ hw).symm
@[simp]
theorem latticeHyperplaneBasis_inl (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1)
    (b : Module.Basis ι ℤ (latticeHyperplane Λ f)) (i : ι) :
    (latticeHyperplaneBasis Λ f hint w hwΛ hw b (Sum.inl i) : E) = (b i : f.ker) := by
  simp [latticeHyperplaneBasis, latticeHyperplaneSplit_symm_coe]
@[simp]
theorem latticeHyperplaneBasis_inr (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1)
    (b : Module.Basis ι ℤ (latticeHyperplane Λ f)) (j : Unit) :
    (latticeHyperplaneBasis Λ f hint w hwΛ hw b (Sum.inr j) : E) = w := by
  simp [latticeHyperplaneBasis, latticeHyperplaneSplit_symm_coe]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def normalFunctional (ξ : E) : E →ₗ[ℝ] ℝ := (innerSL ℝ ξ).toLinearMap
noncomputable def integralHyperplaneCorrection (ξ x : E) : E :=
  x - ((inner ℝ ξ x - (round (inner ℝ ξ x) : ℝ)) / ‖ξ‖ ^ 2) • ξ
theorem integralHyperplaneCorrection_inner (ξ x : E) (hξ : ξ ≠ 0) :
    inner ℝ ξ (integralHyperplaneCorrection ξ x) = (round (inner ℝ ξ x) : ℝ) := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  simp only [integralHyperplaneCorrection, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  ring
theorem integralHyperplaneCorrection_norm_sub (ξ x : E) (hξ : ξ ≠ 0) :
    ‖integralHyperplaneCorrection ξ x - x‖ =
      CircleFourier.integerDistance ((inner ℝ ξ x : ℝ) : CircleFourier.Circle) / ‖ξ‖ := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [CircleFourier.integerDistance_coe]
  have hid : integralHyperplaneCorrection ξ x - x =
      -(((inner ℝ ξ x - (round (inner ℝ ξ x) : ℝ)) / ‖ξ‖ ^ 2) • ξ) := by
    unfold integralHyperplaneCorrection
    abel
  rw [hid, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖ξ‖)]
  field_simp
theorem exists_hyperplane_lattice_translate (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) (x : E) (n : ℤ) (hx : f x = (n : ℝ)) :
    ∃ y : f.ker, x - (y : E) ∈ Λ := by
  refine ⟨hyperplaneRetraction f w hw x, ?_⟩
  change x - (x - f x • w) ∈ Λ
  rw [sub_sub_cancel, hx]
  simpa only [Int.cast_smul_eq_zsmul] using Λ.smul_mem n hwΛ
theorem exists_corrected_hyperplane_representative (Λ : Submodule ℤ E) (ξ : E) (hξ : ξ ≠ 0)
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1) (x : E) :
    ∃ (β : E) (y : (normalFunctional ξ).ker),
      β - (y : E) ∈ Λ ∧
      ‖β - x‖ = CircleFourier.integerDistance ((inner ℝ ξ x : ℝ) : CircleFourier.Circle) / ‖ξ‖ := by
  let β := integralHyperplaneCorrection ξ x
  obtain ⟨y, hy⟩ := exists_hyperplane_lattice_translate Λ (normalFunctional ξ) w hwΛ hw β
    (round (inner ℝ ξ x)) (integralHyperplaneCorrection_inner ξ x hξ)
  exact ⟨β, y, hy, integralHyperplaneCorrection_norm_sub ξ x hξ⟩
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
theorem normalHyperplane_starProjection (ξ x : E) (hξ : ξ ≠ 0) :
    (normalFunctional ξ).ker.starProjection x =
      x - (inner ℝ ξ x / ‖ξ‖ ^ 2) • ξ := by
  have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change inner ℝ ξ (x - (inner ℝ ξ x / ‖ξ‖ ^ 2) • ξ) = 0
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hn, sub_self]
  · intro y hy
    have hy' : inner ℝ ξ y = 0 := hy
    rw [sub_sub_cancel, real_inner_smul_left, hy', mul_zero]
theorem normalHyperplane_height (ξ w : E) (hξ : ξ ≠ 0)
    (hw : inner ℝ ξ w = 1) :
    ‖w - (normalFunctional ξ).ker.starProjection w‖ = ‖ξ‖⁻¹ := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
  rw [normalHyperplane_starProjection ξ w hξ, sub_sub_cancel, hw,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
noncomputable def latticeHyperplaneInclusion (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) :
    latticeHyperplane Λ f →ₗ[ℤ] Λ where
  toFun x := ⟨((x : f.ker) : E), (mem_latticeHyperplane Λ f (x : f.ker)).mp x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
omit [FiniteDimensional ℝ E] in
theorem latticeHyperplaneInclusion_injective (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) :
    Function.Injective (latticeHyperplaneInclusion Λ f) := by
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : Λ => (z : E)) hxy
theorem latticeGaussianMass_hyperplane_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (f : E →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) (x : f.ker) :
    latticeGaussianMass (latticeHyperplane Λ f) t x ≤ latticeGaussianMass Λ t (x : E) := by
  have h := tsum_comp_le_tsum_of_inj (lattice_gaussian_summable Λ ht (x : E))
    (fun _ => (Real.exp_pos _).le) (latticeHyperplaneInclusion_injective Λ f)
  exact h
theorem latticeGaussianMass_hyperplane_translate_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (f : E →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) (x : E) (y : f.ker)
    (hxy : x - (y : E) ∈ Λ) :
    latticeGaussianMass (latticeHyperplane Λ f) t y ≤ latticeGaussianMass Λ t x := by
  rw [latticeGaussianMass_eq_of_sub_mem Λ t hxy]
  exact latticeGaussianMass_hyperplane_le Λ f ht y
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem norm_sq_le_four_add_dilated_norm_sq (x y : E) {ε : ℝ}
    (hε : 0 ≤ ε) (hεone : ε ≤ 1) (hxy : ‖x - y‖ ≤ ε) :
    ‖x‖ ^ 2 ≤ 4 + ‖(1 + ε) • y‖ ^ 2 := by
  have hnorm : ‖x‖ ≤ ε + ‖y‖ := by
    calc
      ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ ε + ‖y‖ := add_le_add hxy le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + ε)]
  by_cases hx : ‖x‖ ≤ 2
  · nlinarith [norm_nonneg x, sq_nonneg ((1 + ε) * ‖y‖)]
  · have hlarge : 2 < ‖x‖ := lt_of_not_ge hx
    have hc : 0 ≤ ε * (‖x‖ - 1 - ε) := mul_nonneg hε (by linarith)
    have hm := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 1 + ε by linarith)
    have hbound : ‖x‖ ≤ (1 + ε) * ‖y‖ := by nlinarith only [hc, hm]
    nlinarith only [hbound, sq_nonneg ((1 + ε) * ‖y‖ - ‖x‖), norm_nonneg x]
theorem gaussian_perturbation_lower (x y : E) {ε : ℝ}
    (hε : 0 ≤ ε) (hεone : ε ≤ 1) (hxy : ‖x - y‖ ≤ ε) :
    Real.exp (-4 * Real.pi) * Real.exp (-Real.pi * ‖(1 + ε) • y‖ ^ 2) ≤
      Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left (norm_sq_le_four_add_dilated_norm_sq x y hε hεone hxy)
    Real.pi_pos.le
  nlinarith only [hm]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem gaussian_perturbation_at_temperature (x y : E) {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hxy : Real.sqrt t * ‖x - y‖ ≤ ε) :
    Real.exp (-4 * Real.pi) * Real.exp (-Real.pi * (t * (1 + ε) ^ 2) * ‖y‖ ^ 2) ≤
      Real.exp (-Real.pi * t * ‖x‖ ^ 2) := by
  have he : ‖Real.sqrt t • x - Real.sqrt t • y‖ ≤ ε := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
    exact hxy
  have h := gaussian_perturbation_lower (Real.sqrt t • x) (Real.sqrt t • y) hε hεone he
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t),
    abs_of_nonneg (show 0 ≤ 1 + ε by linarith), mul_pow, Real.sq_sqrt ht] at h
  rw [show -Real.pi * (t * (1 + ε) ^ 2) * ‖y‖ ^ 2 =
    -Real.pi * ((1 + ε) ^ 2 * (t * ‖y‖ ^ 2)) by ring,
    show -Real.pi * t * ‖x‖ ^ 2 = -Real.pi * (t * ‖x‖ ^ 2) by ring]
  exact h
variable [FiniteDimensional ℝ E]
theorem latticeGaussianMass_temperature_stability (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (x y : E) {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hxy : Real.sqrt t * ‖x - y‖ ≤ ε) :
    Real.exp (-4 * Real.pi) * latticeGaussianMass Λ (t * (1 + ε) ^ 2) y ≤
      latticeGaussianMass Λ t x := by
  unfold latticeGaussianMass
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _
    ((lattice_gaussian_summable Λ (mul_pos ht (sq_pos_of_pos (by linarith))) y).mul_left _)
    (lattice_gaussian_summable Λ ht x)
  intro m
  apply gaussian_perturbation_at_temperature _ _ ht.le hε hεone
  simpa only [sub_sub_sub_cancel_right] using hxy
theorem latticeGaussianMass_temperature_orbit_stability (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (α β : E) {N k : ℕ} {t ε : ℝ}
    (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hclose : Real.sqrt t * ((N : ℝ) ^ k * ‖α - β‖) ≤ ε)
    (n : ℤ) (hn : |n| ≤ (N : ℤ)) :
    Real.exp (-4 * Real.pi) * latticeGaussianMass Λ (t * (1 + ε) ^ 2) ((n : ℝ) ^ k • β) ≤
      latticeGaussianMass Λ t ((n : ℝ) ^ k • α) := by
  apply latticeGaussianMass_temperature_stability Λ _ _ ht hε hεone
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_pow]
  have hnR : |(n : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hnR k) (norm_nonneg _)) (Real.sqrt_nonneg t)).trans hclose
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
theorem latticeGaussianMass_ge_multiples_at_temperature
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (ξ : E) (hξΛ : ξ ∈ Λ) (hξ : ξ ≠ 0)
    {t : ℝ} (ht : 0 < t) (M : ℕ) (hM : (M : ℝ) * (Real.sqrt t * ‖ξ‖) ≤ 1) :
    ((M : ℝ) + 1) * Real.exp (-Real.pi) ≤ latticeGaussianMass Λ t 0 := by
  classical
  let v : ℕ → Λ := fun n => n • (⟨ξ, hξΛ⟩ : Λ)
  have hv (n : ℕ) : (v n : E) = (n : ℝ) • ξ := by
    rw [Nat.cast_smul_eq_nsmul]
    exact map_nsmul Λ.subtype n ⟨ξ, hξΛ⟩
  have hinj : Function.Injective v := by
    intro n m h
    have he := congrArg (fun x : Λ => (x : E)) h
    rw [hv, hv] at he
    exact Nat.cast_injective (smul_left_injective ℝ hξ he)
  have hterm (n : ℕ) (hn : n ∈ Finset.range (M + 1)) :
      Real.exp (-Real.pi) ≤ Real.exp (-Real.pi * t * ‖(0 : E) - (v n : E)‖ ^ 2) := by
    have hnM : (n : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hnorm : Real.sqrt t * ‖(0 : E) - (v n : E)‖ ≤ 1 := by
      rw [zero_sub, norm_neg, hv, norm_smul, Real.norm_natCast]
      calc
        _ = (n : ℝ) * (Real.sqrt t * ‖ξ‖) := by ring
        _ ≤ (M : ℝ) * (Real.sqrt t * ‖ξ‖) :=
          mul_le_mul_of_nonneg_right hnM (by positivity)
        _ ≤ 1 := hM
    have hsq := pow_le_one₀ (by positivity : 0 ≤ Real.sqrt t * ‖(0 : E) - (v n : E)‖) hnorm (n := 2)
    rw [mul_pow, Real.sq_sqrt ht.le] at hsq
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hsq)]
  have hsum := Finset.sum_le_sum hterm
  have hbound := (lattice_gaussian_summable Λ ht 0).sum_le_tsum
    ((Finset.range (M + 1)).image v) (fun _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at hbound
  have hcount : (∑ _n ∈ Finset.range (M + 1), Real.exp (-Real.pi)) =
      ((M : ℝ) + 1) * Real.exp (-Real.pi) := by simp
  rw [hcount] at hsum
  exact hsum.trans hbound
theorem latticeGaussianMass_mul_scaled_norm_ge
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (ξ : E) (hξΛ : ξ ∈ Λ) (hξ : ξ ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    Real.exp (-Real.pi) ≤ (Real.sqrt t * ‖ξ‖) * latticeGaussianMass Λ t 0 := by
  have hn : 0 < Real.sqrt t * ‖ξ‖ := mul_pos (Real.sqrt_pos.mpr ht) (norm_pos_iff.mpr hξ)
  let M := ⌊(Real.sqrt t * ‖ξ‖)⁻¹⌋₊
  have hM : (M : ℝ) * (Real.sqrt t * ‖ξ‖) ≤ 1 := by
    calc
      _ ≤ (Real.sqrt t * ‖ξ‖)⁻¹ * (Real.sqrt t * ‖ξ‖) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hn.le)) hn.le
      _ = 1 := inv_mul_cancel₀ hn.ne'
  have hmass := latticeGaussianMass_ge_multiples_at_temperature Λ ξ hξΛ hξ ht M hM
  have hlarge : 1 ≤ (Real.sqrt t * ‖ξ‖) * ((M : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (Real.sqrt t * ‖ξ‖)⁻¹).le hn.le
    rw [mul_inv_cancel₀ hn.ne'] at h
    exact h
  calc
    _ ≤ ((Real.sqrt t * ‖ξ‖) * ((M : ℝ) + 1)) * Real.exp (-Real.pi) :=
      le_mul_of_one_le_left (Real.exp_pos _).le hlarge
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hmass hn.le]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open Module RealInnerProductSpace
theorem zspan_covolume_sq_eq_det_gram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r : ℕ} (b : Basis (Fin r) ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) ^ 2 = (Matrix.gram ℝ b).det := by
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have hrank : Module.finrank ℝ E = r := by simpa using Module.finrank_eq_card_basis b
  let e : Fin (Module.finrank ℝ E) ≃ Fin r := Fin.castOrderIso hrank
  let o : OrthonormalBasis (Fin r) ℝ E := b₀.reindex e
  have hoVolume : MeasureTheory.volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [MeasureTheory.measureReal_def]
    have hfd : MeasureTheory.volume (ZSpan.fundamentalDomain o.toBasis) = 1 := by
      rw [MeasureTheory.measure_congr
        (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis MeasureTheory.volume)]
      exact o.volume_parallelepiped
    rw [hfd]
    simp
  have hcov : ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |o.toBasis.det b| := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain
      (Submodule.span ℤ (Set.range b)) MeasureTheory.volume
      (ZSpan.isAddFundamentalDomain b MeasureTheory.volume),
      ZSpan.measureReal_fundamentalDomain b MeasureTheory.volume o.toBasis, hoVolume, mul_one]
  rw [hcov, sq_abs, o.toBasis.det_apply]
  rw [Matrix.gram_eq_conjTranspose_mul o b, Matrix.det_mul, Matrix.det_conjTranspose]
  have hm : o.toBasis.toMatrix b = Matrix.of fun i j => o.repr (b j) i := by
    ext i j
    rfl
  rw [hm]
  simp [pow_two]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem exists_primitive_lattice_normal (Λ : Submodule ℤ E)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤) (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ)) :
    ∃ (m : ℤ) (ζ w : E), m ≠ 0 ∧ ξ = (m : ℝ) • ζ ∧ ζ ≠ 0 ∧ ‖ζ‖ ≤ ‖ξ‖ ∧
      (∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ζ x = (n : ℝ)) ∧ w ∈ Λ ∧ inner ℝ ζ w = 1 := by
  have hf : normalFunctional ξ ≠ 0 := by
    intro hz
    have he := congrArg (fun f : E →ₗ[ℝ] ℝ => f ξ) hz
    change inner ℝ ξ ξ = 0 at he
    rw [real_inner_self_eq_norm_sq] at he
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    nlinarith
  obtain ⟨m, g, w, hm, hfg, hgint, hwΛ, hwg, _⟩ :=
    exists_primitive_lattice_functional Λ (normalFunctional ξ) hspan hint hf
  let ζ := (m : ℝ)⁻¹ • ξ
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hg (x : E) : inner ℝ ζ x = g x := by
    have he := congrArg (fun f : E →ₗ[ℝ] ℝ => f x) hfg
    change inner ℝ ξ x = (m : ℝ) * g x at he
    simp only [ζ, real_inner_smul_left, he]
    field_simp
  have hsplit : ξ = (m : ℝ) • ζ := by
    simp only [ζ, smul_smul, mul_inv_cancel₀ hmR, one_smul]
  refine ⟨m, ζ, w, hm, hsplit, smul_ne_zero (inv_ne_zero hmR) hξ, ?_, ?_, hwΛ, ?_⟩
  · have ha : (1 : ℝ) ≤ |(m : ℝ)| := by
      have hmpos : (0 : ℤ) < |m| := abs_pos.mpr hm
      have hma : (1 : ℤ) ≤ |m| := by omega
      exact_mod_cast hma
    have hnorm : ‖ζ‖ = ‖ξ‖ / |(m : ℝ)| := by
      simp only [ζ, norm_smul, Real.norm_eq_abs, abs_inv, div_eq_mul_inv, mul_comm]
    rw [hnorm]
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one ha)).mpr
    exact le_mul_of_one_le_right (norm_nonneg _) ha
  · intro x hx
    rw [hg]
    exact hgint x hx
  · rw [hg]
    exact hwg
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def euclideanDualLattice (Λ : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (innerₗ E) Λ
theorem mem_euclideanDualLattice (Λ : Submodule ℤ E) (ξ : E) :
    ξ ∈ euclideanDualLattice Λ ↔ ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ) := by
  simp only [euclideanDualLattice, LinearMap.BilinForm.mem_dualSubmodule,
    Submodule.mem_one, innerₗ_apply_apply]
  exact forall_congr' (fun _ => forall_congr' (fun _ => exists_congr (fun _ => eq_comm)))
theorem realInner_nondegenerate : (innerₗ E).Nondegenerate := by
  constructor
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)
variable [FiniteDimensional ℝ E]
theorem euclideanDualLattice_eq_span_dualBasis (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] :
    euclideanDualLattice Λ = Submodule.span ℤ (Set.range
      (LinearMap.BilinForm.dualBasis (innerₗ E) realInner_nondegenerate
        ((Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ))) := by
  have h := LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) (innerₗ E) realInner_nondegenerate
    ((Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ)
  simpa only [euclideanDualLattice, Module.Basis.ofZLatticeBasis_span] using h
instance euclideanDualLattice_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : DiscreteTopology (euclideanDualLattice Λ) := by
  rw [euclideanDualLattice_eq_span_dualBasis Λ]
  infer_instance
instance euclideanDualLattice_isZLattice (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : IsZLattice ℝ (euclideanDualLattice Λ) := by
  constructor
  rw [euclideanDualLattice_eq_span_dualBasis Λ]
  exact IsZLattice.span_top (K := ℝ)
end Erdos3
end
section
namespace Erdos3
open Submodule Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
end Erdos3
end
section
namespace Erdos3
variable (ι : Type*) [Fintype ι]
noncomputable def standardEuclideanLattice : Submodule ℤ (EuclideanSpace ℝ ι) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)
instance standardEuclideanLattice_discrete : DiscreteTopology (standardEuclideanLattice ι) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)))
instance standardEuclideanLattice_full : IsZLattice ℝ (standardEuclideanLattice ι) :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)))
theorem mem_standardEuclideanLattice (x : EuclideanSpace ℝ ι) :
    x ∈ standardEuclideanLattice ι ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = x i := by
  change x ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) ↔ _
  rw [(EuclideanSpace.basisFun ι ℝ).toBasis.mem_span_iff_repr_mem ℤ x]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rfl
noncomputable def standardEuclideanPoint (z : ι → ℤ) : standardEuclideanLattice ι :=
  ⟨WithLp.toLp 2 (fun i => (z i : ℝ)), (mem_standardEuclideanLattice ι _).mpr (fun i => ⟨z i, rfl⟩)⟩
@[simp]
theorem standardEuclideanPoint_apply (z : ι → ℤ) (i : ι) :
    (standardEuclideanPoint ι z : EuclideanSpace ℝ ι) i = (z i : ℝ) := rfl

theorem standardEuclideanPoint_bijective : Function.Bijective (standardEuclideanPoint ι) := by
  constructor
  · intro z w h
    funext i
    have hi := congrArg (fun x : standardEuclideanLattice ι => (x : EuclideanSpace ℝ ι) i) h
    exact Int.cast_injective (α := ℝ) hi
  · intro x
    choose z hz using (mem_standardEuclideanLattice ι (x : EuclideanSpace ℝ ι)).mp x.property
    refine ⟨z, ?_⟩
    apply Subtype.ext
    ext i
    exact hz i
noncomputable def standardEuclideanEquiv : (ι → ℤ) ≃ standardEuclideanLattice ι :=
  Equiv.ofBijective (standardEuclideanPoint ι) (standardEuclideanPoint_bijective ι)
theorem standardEuclideanLattice_self_dual :
    euclideanDualLattice (standardEuclideanLattice ι) = standardEuclideanLattice ι := by
  ext x
  rw [mem_euclideanDualLattice, mem_standardEuclideanLattice]
  constructor
  · intro hx i
    have hi : EuclideanSpace.basisFun ι ℝ i ∈ standardEuclideanLattice ι :=
      Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := hx _ hi
    exact ⟨n, by simpa only [EuclideanSpace.inner_basisFun_real] using hn.symm⟩
  · intro hx y hy
    choose a ha using hx
    choose b hb using (mem_standardEuclideanLattice ι y).mp hy
    refine ⟨∑ i, a i * b i, ?_⟩
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp only [Int.cast_sum, Int.cast_mul, ha, hb]
    apply Finset.sum_congr rfl
    intro i _
    ring
end Erdos3
end
section
namespace Erdos3
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
end Erdos3
end
section
namespace Erdos3
open Module
variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable [Fintype I] [Fintype J]
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem monomial_smul_sub_mem_lattice (Λ : Submodule ℤ E) {x y : E}
    (hxy : x - y ∈ Λ) (n : ℤ) (k : ℕ) :
    (n : ℝ) ^ k • x - (n : ℝ) ^ k • y ∈ Λ := by
  rw [← smul_sub, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
  exact Λ.smul_mem (n ^ k) hxy
theorem exists_schmidt_hyperplane_transfer_at_temperature (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (ξ : E) (hξ : ξ ≠ 0) (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    (α : E) {N k : ℕ} {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hsmall : Real.sqrt t * ((N : ℝ) ^ k *
      (CircleFourier.integerDistance ((inner ℝ ξ α : ℝ) : CircleFourier.Circle) / ‖ξ‖)) ≤ ε) :
    ∃ β : (normalFunctional ξ).ker, ∀ n : ℤ, |n| ≤ (N : ℤ) →
      Real.exp (-4 * Real.pi) *
          latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ)) (t * (1 + ε) ^ 2)
            ((n : ℝ) ^ k • β) ≤
        latticeGaussianMass Λ t ((n : ℝ) ^ k • α) := by
  obtain ⟨γ, β, hγβ, herror⟩ := exists_corrected_hyperplane_representative Λ ξ hξ w hwΛ hw α
  have hclose : Real.sqrt t * ((N : ℝ) ^ k * ‖α - γ‖) ≤ ε := by
    rw [norm_sub_rev, herror]
    exact hsmall
  refine ⟨β, ?_⟩
  intro n hn
  have htransfer := latticeGaussianMass_hyperplane_translate_le Λ (normalFunctional ξ)
    (t := t * (1 + ε) ^ 2)
    (mul_pos ht (sq_pos_of_pos (by linarith))) ((n : ℝ) ^ k • γ) ((n : ℝ) ^ k • β)
    (monomial_smul_sub_mem_lattice Λ hγβ n k)
  exact (mul_le_mul_of_nonneg_left htransfer (Real.exp_pos _).le).trans
    (latticeGaussianMass_temperature_orbit_stability Λ α γ ht hε hεone hclose n hn)
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open Module
theorem zspan_covolume_sq_eq_det_gram_fintype
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (b : Basis ι ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) ^ 2 = (Matrix.gram ℝ b).det := by
  classical
  let e := Fintype.equivFin ι
  let b' := b.reindex e
  have hspan : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) := by
    congr 1
    simp [b', Basis.coe_reindex]
  have hgram : Matrix.gram ℝ b' = (Matrix.gram ℝ b).submatrix e.symm e.symm := by
    ext i j
    simp [b', Matrix.gram_apply]
  have h := zspan_covolume_sq_eq_det_gram b'
  rw [hspan, hgram, Matrix.det_submatrix_equiv_self] at h
  exact h
theorem lattice_covolume_sq_eq_gram
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (b : Basis ι ℤ Λ) :
    ZLattice.covolume Λ ^ 2 = (Matrix.gram ℝ (b.ofZLatticeBasis ℝ Λ)).det := by
  have h := zspan_covolume_sq_eq_det_gram_fintype (b.ofZLatticeBasis ℝ Λ)
  simpa only [b.ofZLatticeBasis_span ℝ] using h
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem latticeHyperplane_covolume_sq (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1) :
    ZLattice.covolume Λ ^ 2 =
      ZLattice.covolume (latticeHyperplane Λ (normalFunctional ξ)) ^ 2 * (‖ξ‖⁻¹) ^ 2 := by
  classical
  let f := normalFunctional ξ
  let K := latticeHyperplane Λ f
  let : IsZLattice ℝ K := latticeHyperplane_isZLattice Λ f hint w hwΛ hw
  let bK := Module.Free.chooseBasis ℤ K
  let b := latticeHyperplaneBasis Λ f hint w hwΛ hw bK
  let bR := b.ofZLatticeBasis ℝ Λ
  let bKR := bK.ofZLatticeBasis ℝ K
  have hinl (i) : bR (Sum.inl i) = (bKR i : E) := by
    simpa only [bR, bKR, Module.Basis.ofZLatticeBasis_apply, b] using
      latticeHyperplaneBasis_inl Λ f hint w hwΛ hw bK i
  have hinr (j : Unit) : bR (Sum.inr j) = w := by
    simpa only [bR, Module.Basis.ofZLatticeBasis_apply, b] using
      latticeHyperplaneBasis_inr Λ f hint w hwΛ hw bK j
  have hspan : Submodule.span ℝ (Set.range (fun i => bR (Sum.inl i))) = f.ker := by
    rw [show (fun i => bR (Sum.inl i)) = (fun i => (bKR i : E)) from funext hinl]
    change Submodule.span ℝ (Set.range (f.ker.subtype ∘ bKR)) = _
    rw [Set.range_comp, ← Submodule.map_span, bKR.span_eq,
      Submodule.map_top, Submodule.range_subtype]
  have hkernel : (Matrix.gram ℝ (fun i => bR (Sum.inl i))).det = ZLattice.covolume K ^ 2 := by
    have he : Matrix.gram ℝ (fun i => bR (Sum.inl i)) = Matrix.gram ℝ bKR := by
      ext i j
      simp only [Matrix.gram_apply, hinl]
      rfl
    rw [he]
    exact (lattice_covolume_sq_eq_gram K bK).symm
  have hblock := gram_det_orthogonal_block bR
  dsimp only at hblock
  rw [hspan, hkernel, Matrix.det_unique (n := Unit), Matrix.gram_apply, hinr,
    real_inner_self_eq_norm_sq, normalHyperplane_height ξ w hξ hw] at hblock
  rw [lattice_covolume_sq_eq_gram Λ b]
  exact hblock
theorem latticeHyperplane_covolume (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1) :
    ZLattice.covolume (latticeHyperplane Λ (normalFunctional ξ)) =
      ‖ξ‖ * ZLattice.covolume Λ := by
  let := latticeHyperplane_isZLattice Λ (normalFunctional ξ) hint w hwΛ hw
  have h := latticeHyperplane_covolume_sq Λ ξ hξ hint w hwΛ hw
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hc := ZLattice.covolume_pos Λ MeasureTheory.volume
  have hk := ZLattice.covolume_pos (latticeHyperplane Λ (normalFunctional ξ)) MeasureTheory.volume
  have hs : (‖ξ‖ * ZLattice.covolume Λ) ^ 2 =
      ZLattice.covolume (latticeHyperplane Λ (normalFunctional ξ)) ^ 2 := by
    rw [mul_pow, h]
    field_simp
  nlinarith [mul_pos hn hc]
end Erdos3
end
section
namespace Erdos3
open MeasureTheory Module
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [FiniteDimensional ℝ E] in
theorem basis_equivFun_measurePreserving (b : Basis ι ℝ E) :
    MeasurePreserving b.equivFunL b.addHaar volume := by
  classical
  refine ⟨b.equivFunL.continuous.measurable, ?_⟩
  rw [Basis.map_addHaar]
  have hb : b.map b.equivFun = Pi.basisFun ℝ ι := by
    ext i j
    simp [Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  change (b.map b.equivFun).addHaar = volume
  rw [hb, Basis.addHaar_def, Basis.parallelepiped_basisFun,
    addHaarMeasure_eq_volume_pi]
theorem volume_eq_covolume_smul_basis_addHaar (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis ι ℤ Λ) :
    (volume : Measure E) = ENNReal.ofReal (ZLattice.covolume Λ) •
      (b.ofZLatticeBasis ℝ Λ).addHaar := by
  let bR := b.ofZLatticeBasis ℝ Λ
  have hcov : ZLattice.covolume Λ = volume.real (parallelepiped bR) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
      (ZLattice.isAddFundamentalDomain b volume)]
    exact measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped bR volume)
  have h := Measure.addHaarMeasure_unique (volume : Measure E) bR.parallelepiped
  have hfinite : volume (parallelepiped bR) ≠ ⊤ := by
    simpa only [Basis.coe_parallelepiped] using bR.parallelepiped.isCompact.measure_ne_top (μ := volume)
  rw [Basis.addHaar_def]
  rw [hcov, measureReal_def, ENNReal.ofReal_toReal hfinite]
  exact h
theorem latticeBasis_integral_cube (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis ι ℤ Λ) (f : E → ℂ) :
    (ZLattice.covolume Λ : ℂ) *
        (∫ x : ι → ℝ in Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1),
          f ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x)) =
      ∫ x in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ Λ), f x := by
  let bR := b.ofZLatticeBasis ℝ Λ
  have hp := basis_equivFun_measurePreserving bR
  have hpre : bR.equivFunL ⁻¹' Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1) =
      ZSpan.fundamentalDomain bR := by
    ext x
    simp [ZSpan.fundamentalDomain]
  have hi := hp.setIntegral_preimage_emb bR.equivFunL.toHomeomorph.measurableEmbedding
    (f ∘ bR.equivFun.symm) (Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1))
  simp only [hpre, Function.comp_apply] at hi
  have hi' : (∫ x in ZSpan.fundamentalDomain bR, f x ∂bR.addHaar) =
      ∫ x : ι → ℝ in Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1), f (bR.equivFun.symm x) := by
    convert hi using 1
    congr 1
    funext x
    exact congrArg f (bR.equivFun.symm_apply_apply x).symm
  conv_rhs => rw [volume_eq_covolume_smul_basis_addHaar Λ b, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (ZLattice.covolume_pos Λ volume).le]
  change _ = (ZLattice.covolume Λ : ℂ) * _
  rw [hi']
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
noncomputable def latticeGaussianNormalizer (Λ : Submodule ℤ E) (t : ℝ) : ℝ :=
  (Real.sqrt t) ^ Module.finrank ℝ E * ZLattice.covolume Λ
noncomputable def normalizedLatticeGaussian (Λ : Submodule ℤ E) (t : ℝ) (x : E) : ℝ :=
  latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t x
theorem latticeGaussianNormalizer_nonneg (Λ : Submodule ℤ E) (t : ℝ) :
    0 ≤ latticeGaussianNormalizer Λ t :=
  mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) ENNReal.toReal_nonneg
theorem latticeGaussianNormalizer_pos (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {t : ℝ} (ht : 0 < t) : 0 < latticeGaussianNormalizer Λ t :=
  mul_pos (pow_pos (Real.sqrt_pos.mpr ht) _) (ZLattice.covolume_pos Λ MeasureTheory.volume)
theorem normalizedLatticeGaussian_nonneg (Λ : Submodule ℤ E) (t : ℝ) (x : E) :
    0 ≤ normalizedLatticeGaussian Λ t x :=
  mul_nonneg (latticeGaussianNormalizer_nonneg Λ t) (latticeGaussianMass_nonneg Λ t x)
theorem normalizedLatticeGaussian_pos (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {t : ℝ} (ht : 0 < t) (x : E) :
    0 < normalizedLatticeGaussian Λ t x :=
  mul_pos (latticeGaussianNormalizer_pos Λ ht) (latticeGaussianMass_pos Λ ht x)
theorem latticeGaussianNormalizer_hyperplane (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ 1 + ε) :
    Real.sqrt t * latticeGaussianNormalizer (latticeHyperplane Λ (normalFunctional ξ))
        (t * (1 + ε) ^ 2) =
      ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
        latticeGaussianNormalizer Λ t := by
  unfold latticeGaussianNormalizer
  rw [Real.sqrt_mul ht, Real.sqrt_sq hε,
    latticeHyperplane_covolume Λ ξ hξ hint w hwΛ hw,
    ← hyperplane_finrank (normalFunctional ξ) w hw, pow_succ, mul_pow]
  ring
theorem normalizedLatticeGaussian_transfer (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    {t ε c : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ 1 + ε)
    (x : E) (y : (normalFunctional ξ).ker)
    (htransfer : c * latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ))
      (t * (1 + ε) ^ 2) y ≤ latticeGaussianMass Λ t x) :
    c * Real.sqrt t * normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
        (t * (1 + ε) ^ 2) y ≤
      ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
        normalizedLatticeGaussian Λ t x := by
  have h := mul_le_mul_of_nonneg_left htransfer
    (mul_nonneg (mul_nonneg (norm_nonneg ξ)
      (pow_nonneg hε (Module.finrank ℝ (normalFunctional ξ).ker)))
      (latticeGaussianNormalizer_nonneg Λ t))
  have hid := latticeGaussianNormalizer_hyperplane Λ ξ hξ hint w hwΛ hw ht hε
  unfold normalizedLatticeGaussian
  calc
    _ = (Real.sqrt t * latticeGaussianNormalizer (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2)) *
        (c * latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2) y) := by ring
    _ = (‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
          latticeGaussianNormalizer Λ t) *
        (c * latticeGaussianMass (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2) y) := by rw [hid]
    _ ≤ _ := by simpa only [mul_assoc] using h
theorem exists_normalized_schmidt_hyperplane_transfer (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    (α : E) {N k : ℕ} {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hsmall : Real.sqrt t * ((N : ℝ) ^ k *
      (CircleFourier.integerDistance ((inner ℝ ξ α : ℝ) : CircleFourier.Circle) / ‖ξ‖)) ≤ ε) :
    ∃ β : (normalFunctional ξ).ker, ∀ n : ℤ, |n| ≤ (N : ℤ) →
      Real.exp (-4 * Real.pi) * Real.sqrt t *
          normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
            (t * (1 + ε) ^ 2) ((n : ℝ) ^ k • β) ≤
        ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
          normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α) := by
  obtain ⟨β, hβ⟩ := exists_schmidt_hyperplane_transfer_at_temperature Λ ξ hξ w hwΛ hw
    α ht hε hεone hsmall
  exact ⟨β, fun n hn => normalizedLatticeGaussian_transfer Λ ξ hξ hint w hwΛ hw ht.le
    (by linarith) _ _ (hβ n hn)⟩
end Erdos3
end
section
namespace Erdos3
open MeasureTheory Module
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [MeasurableSpace E] [BorelSpace E] in
theorem latticeGaussianMass_antitone (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (x : E) :
    latticeGaussianMass Λ t x ≤ latticeGaussianMass Λ s x := by
  apply (lattice_gaussian_summable Λ (hs.trans_le hst) x).tsum_le_tsum
    _ (lattice_gaussian_summable Λ hs x)
  intro m
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr Real.pi_pos.le)) (sq_nonneg _)
theorem normalizedLatticeGaussian_hyperplane_origin_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) :
    Real.sqrt t * normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
        (t * (1 + ε) ^ 2) 0 ≤
      ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker *
        normalizedLatticeGaussian Λ t 0 := by
  have htemp : t ≤ t * (1 + ε) ^ 2 := by nlinarith [mul_nonneg ht.le (sq_nonneg ε)]
  have hmass := (latticeGaussianMass_antitone (latticeHyperplane Λ (normalFunctional ξ))
    ht htemp 0).trans (latticeGaussianMass_hyperplane_le Λ (normalFunctional ξ) ht 0)
  simpa only [one_mul] using normalizedLatticeGaussian_transfer Λ ξ hξ hint w hwΛ hw
    ht.le (by linarith) 0 0 (c := 1) (by simpa only [one_mul, Submodule.coe_zero] using hmass)
theorem lattice_covolume_of_finrank_zero (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hd : Module.finrank ℝ E = 0) : ZLattice.covolume Λ = 1 := by
  classical
  let b := Module.Free.chooseBasis ℤ Λ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = 0 := by
    rw [← Module.finrank_eq_card_basis b, ZLattice.rank ℝ Λ, hd]
  let : IsEmpty (Module.Free.ChooseBasisIndex ℤ Λ) := Fintype.card_eq_zero_iff.mp hcard
  have h := lattice_covolume_sq_eq_gram Λ b
  rw [Matrix.det_isEmpty] at h
  nlinarith [ZLattice.covolume_pos Λ MeasureTheory.volume]
theorem normalizedLatticeGaussian_of_finrank_zero (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hd : Module.finrank ℝ E = 0) (t : ℝ) (x : E) :
    normalizedLatticeGaussian Λ t x = 1 := by
  let : Subsingleton E := Module.finrank_zero_iff.mp hd
  have hx : x = 0 := Subsingleton.elim _ _
  let : Unique Λ := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
  simp [normalizedLatticeGaussian, latticeGaussianNormalizer, hd,
    lattice_covolume_of_finrank_zero Λ hd, latticeGaussianMass, hx]
  exact Or.inr (Subsingleton.elim _ _)
end Erdos3
end
section
namespace Erdos3
open MeasureTheory Module Set
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]
end Erdos3
end
section
namespace Erdos3
open Module Submodule MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
end Erdos3
end
section
namespace Erdos3
open MeasureTheory Module Set
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype I]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem one_add_pow_le_exp_one {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hbudget : (r : ℝ) * ε ≤ 1) : (1 + ε) ^ r ≤ Real.exp 1 := by
  calc
    _ ≤ (Real.exp ε) ^ r := pow_le_pow_left₀ (by linarith)
      (by simpa only [add_comm] using Real.add_one_le_exp ε) _
    _ = Real.exp ((r : ℝ) * ε) := (Real.exp_nat_mul ε r).symm
    _ ≤ _ := Real.exp_le_exp.mpr hbudget
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
noncomputable def latticeGaussianMean (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α)) /
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ)
theorem latticeGaussianMean_nonneg (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) :
    0 ≤ latticeGaussianMean Λ t k α N := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun _ _ => normalizedLatticeGaussian_nonneg Λ t _
theorem latticeGaussianMean_of_finrank_zero (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hd : Module.finrank ℝ E = 0) (t : ℝ) (k : ℕ) (α : E) (N : ℕ) :
    latticeGaussianMean Λ t k α N = 1 := by
  have hne : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty := ⟨0, by simp⟩
  have hc : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hne
  simp only [latticeGaussianMean, normalizedLatticeGaussian_of_finrank_zero Λ hd,
    Finset.sum_const, nsmul_eq_mul, mul_one, div_self hc]
theorem latticeGaussianMean_transfer
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (Λ : Submodule ℤ E) (Γ : Submodule ℤ F) (t s c C : ℝ) (k : ℕ) (α : E) (β : F) (N : ℕ)
    (h : ∀ n : ℤ, |n| ≤ (N : ℤ) →
      c * normalizedLatticeGaussian Γ s ((n : ℝ) ^ k • β) ≤
        C * normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α)) :
    c * latticeGaussianMean Γ s k β N ≤ C * latticeGaussianMean Λ t k α N := by
  unfold latticeGaussianMean
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun n hn => h n (abs_le.mpr (Finset.mem_Icc.mp hn))
theorem exists_schmidt_gaussian_mean_transfer (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0) (hξdual : ξ ∈ euclideanDualLattice Λ)
    (w : E) (hwΛ : w ∈ Λ) (hw : inner ℝ ξ w = 1)
    (α : E) {N k : ℕ} {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hbudget : (Module.finrank ℝ (normalFunctional ξ).ker : ℝ) * ε ≤ 1)
    (hsmall : Real.sqrt t * ((N : ℝ) ^ k *
      (CircleFourier.integerDistance ((inner ℝ ξ α : ℝ) : CircleFourier.Circle) / ‖ξ‖)) ≤ ε) :
    ∃ β : (normalFunctional ξ).ker,
      Real.exp (-4 * Real.pi) * Real.sqrt t *
          latticeGaussianMean (latticeHyperplane Λ (normalFunctional ξ))
            (t * (1 + ε) ^ 2) k β N ≤
        Real.exp 1 * ‖ξ‖ * latticeGaussianMean Λ t k α N ∧
      Real.sqrt t * normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ξ))
          (t * (1 + ε) ^ 2) 0 ≤
        Real.exp 1 * ‖ξ‖ * normalizedLatticeGaussian Λ t 0 := by
  have hint := (mem_euclideanDualLattice Λ ξ).mp hξdual
  obtain ⟨β, hβ⟩ := exists_normalized_schmidt_hyperplane_transfer Λ ξ hξ hint w hwΛ hw
    α ht hε hεone hsmall
  have hfactor : ‖ξ‖ * (1 + ε) ^ Module.finrank ℝ (normalFunctional ξ).ker ≤
      Real.exp 1 * ‖ξ‖ := by
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (one_add_pow_le_exp_one hε hbudget) (norm_nonneg ξ)
  refine ⟨β, ?_, ?_⟩
  · exact (latticeGaussianMean_transfer Λ _ _ _ _ _ k α β N hβ).trans
      (mul_le_mul_of_nonneg_right hfactor (latticeGaussianMean_nonneg Λ t k α N))
  · exact (normalizedLatticeGaussian_hyperplane_origin_le Λ ξ hξ hint w hwΛ hw ht hε).trans
      (mul_le_mul_of_nonneg_right hfactor (normalizedLatticeGaussian_nonneg Λ t 0))
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem latticeGaussianMean_dilation (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E)
    (a : ℤ) (ha : a ≠ 0) (H N : ℕ) (hsize : |(a : ℝ)| * H ≤ N) :
    (2 * (H : ℝ) + 1) * latticeGaussianMean Λ t k ((a : ℝ) ^ k • α) H ≤
      (2 * (N : ℝ) + 1) * latticeGaussianMean Λ t k α N := by
  have h := symmetricInterval_sum_dilation
    (fun n => normalizedLatticeGaussian Λ t ((n : ℝ) ^ k • α))
    (fun n => normalizedLatticeGaussian_nonneg Λ t _) a ha H N hsize
  have hid (n : ℤ) : ((a * n : ℤ) : ℝ) ^ k • α =
      (n : ℝ) ^ k • ((a : ℝ) ^ k • α) := by
    rw [Int.cast_mul, mul_pow, smul_smul, mul_comm]
  simp only [hid] at h
  unfold latticeGaussianMean
  simp only [symmetricInterval_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_div_cancel₀ _ (by positivity : 2 * (H : ℝ) + 1 ≠ 0),
    mul_div_cancel₀ _ (by positivity : 2 * (N : ℝ) + 1 ≠ 0)]
  exact h
theorem latticeGaussianMean_dilation_loss (Λ : Submodule ℤ E) (t : ℝ) (k : ℕ) (α : E)
    (a : ℤ) (ha : a ≠ 0) (H N : ℕ) {K : ℝ}
    (hsize : |(a : ℝ)| * H ≤ N) (hK : 1 ≤ K) (hlength : (N : ℝ) ≤ 2 * K * H) :
    latticeGaussianMean Λ t k ((a : ℝ) ^ k • α) H ≤
      2 * K * latticeGaussianMean Λ t k α N := by
  have h := latticeGaussianMean_dilation Λ t k α a ha H N hsize
  have hratio : 2 * (N : ℝ) + 1 ≤ 2 * K * (2 * H + 1) := by nlinarith
  have hnonneg := latticeGaussianMean_nonneg Λ t k α N
  have hh : 0 < 2 * (H : ℝ) + 1 := by positivity
  have hupper := mul_le_mul_of_nonneg_right hratio hnonneg
  nlinarith
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem latticeGaussianMean_zero_term (Λ : Submodule ℤ E) (t : ℝ) (j N : ℕ) (α : E) :
    normalizedLatticeGaussian Λ t 0 ≤
      (2 * (N : ℝ) + 1) * latticeGaussianMean Λ t (j + 1) α N := by
  have h := Finset.single_le_sum
    (f := fun n : ℤ => normalizedLatticeGaussian Λ t ((n : ℝ) ^ (j + 1) • α))
    (fun n _ => normalizedLatticeGaussian_nonneg Λ t _) (by simp : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ))
  simp only [Int.cast_zero, zero_pow (Nat.succ_ne_zero j), zero_smul] at h
  unfold latticeGaussianMean
  simp only [symmetricInterval_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_div_cancel₀ _ (by positivity : 2 * (N : ℝ) + 1 ≠ 0)]
  exact h
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem exists_nonzero_index_of_gaussian_mean (Λ : Submodule ℤ E) (t : ℝ)
    (α : E) (j N : ℕ) {D B : ℝ} (hD : 0 < D) (hB : 0 ≤ B)
    (hmean : 1 ≤ D * latticeGaussianMean Λ t (j + 1) α N)
    (hlength : 2 * D * normalizedLatticeGaussian Λ t 0 < 2 * (N : ℝ) + 1)
    (hsmall : 2 * D * B < 1) :
    ∃ n : ℤ, n ≠ 0 ∧ |n| ≤ (N : ℤ) ∧ B < normalizedLatticeGaussian Λ t ((n : ℝ) ^ (j + 1) • α) := by
  classical
  by_contra! hnone
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let f := fun n : ℤ => normalizedLatticeGaussian Λ t ((n : ℝ) ^ (j + 1) • α)
  let A := normalizedLatticeGaussian Λ t 0
  have hpoint (n : ℤ) (hn : n ∈ s) : f n ≤ (if n = 0 then A else 0) + B := by
    by_cases hzero : n = 0
    · subst n
      simp only [f, Int.cast_zero, zero_pow (Nat.succ_ne_zero j), zero_smul, ite_true]
      dsimp [A]
      linarith
    · simp only [hzero, ite_false, zero_add]
      exact hnone n hzero (abs_le.mpr (Finset.mem_Icc.mp hn))
  have hsum := Finset.sum_le_sum hpoint
  have h0 : (0 : ℤ) ∈ s := by simp [s]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', h0, ite_true,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hc : (s.card : ℝ) = 2 * (N : ℝ) + 1 := by
    simp only [s, symmetricInterval_card, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hc] at hsum
  have hmean' : (2 * (N : ℝ) + 1) * latticeGaussianMean Λ t (j + 1) α N = ∑ n ∈ s, f n := by
    unfold latticeGaussianMean
    change (2 * (N : ℝ) + 1) * ((∑ n ∈ s, f n) / (s.card : ℝ)) = _
    rw [hc, mul_div_cancel₀ _ (by positivity : 2 * (N : ℝ) + 1 ≠ 0)]
  have hlower := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 2 * (N : ℝ) + 1 by positivity)
  have hupper := mul_le_mul_of_nonneg_left hsum hD.le
  have htail := mul_lt_mul_of_pos_right hsmall (show 0 < 2 * (N : ℝ) + 1 by positivity)
  dsimp [A] at hupper
  nlinarith [hmean']
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
theorem card_integer_set_le_diameter_add_one (A : Finset ℤ) {L : ℝ} (hL : 0 ≤ L)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, |(x : ℝ) - y| ≤ L) :
    (A.card : ℝ) ≤ L + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  have hsub : A ⊆ Finset.Icc (A.min' hA) (A.max' hA) := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨A.min'_le x hx, A.le_max' x hx⟩
  have hcard : (A.card : ℝ) ≤ (A.max' hA : ℝ) + 1 - A.min' hA := by
    have hc := Finset.card_le_card hsub
    have hi := Int.card_Icc_of_le (A.min' hA) (A.max' hA)
      (le_trans (A.min'_le_max' hA) (by omega))
    have hc' : (A.card : ℤ) ≤ A.max' hA + 1 - A.min' hA := by
      exact_mod_cast hi ▸ (show (A.card : ℤ) ≤ (Finset.Icc (A.min' hA) (A.max' hA)).card by
        exact_mod_cast hc)
    exact_mod_cast hc'
  have hd := (abs_le.mp (hdiam _ (A.max'_mem hA) _ (A.min'_mem hA))).2
  linarith
theorem count_integer_phase_fibers (D : Finset ℤ) (m : ℤ → ℤ)
    {H θ η : ℝ} (hH : 0 ≤ H) (hθ : 0 < θ) (hη : 0 ≤ η)
    (hD : ∀ h ∈ D, |(h : ℝ)| ≤ H)
    (hclose : ∀ h ∈ D, |(h : ℝ) * θ - m h| ≤ η) :
    (D.card : ℝ) ≤ (2 * H * θ + 2 * η + 1) * (2 * η / θ + 1) := by
  have hm (h : ℤ) (hh : h ∈ D) : |(m h : ℝ)| ≤ H * θ + η := by
    have ha := abs_le.mp (hD h hh)
    have he := abs_le.mp (hclose h hh)
    have hlo := mul_le_mul_of_nonneg_right ha.1 hθ.le
    have hhi := mul_le_mul_of_nonneg_right ha.2 hθ.le
    rw [abs_le]
    constructor <;> nlinarith only [hlo, hhi, he.1, he.2]
  have himage : ((D.image m).card : ℝ) ≤ 2 * H * θ + 2 * η + 1 := by
    apply card_integer_set_le_diameter_add_one _ (by positivity)
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hx' := abs_le.mp (hm x hx)
    have hy' := abs_le.mp (hm y hy)
    rw [abs_le]
    constructor <;> linarith
  have hfiber (a : ℤ) : ((D.filter (fun h => m h = a)).card : ℝ) ≤ 2 * η / θ + 1 := by
    apply card_integer_set_le_diameter_add_one _ (by positivity)
    intro x hx y hy
    obtain ⟨hx, hmx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hmy⟩ := Finset.mem_filter.mp hy
    have he₁ := abs_le.mp (hclose x hx)
    have he₂ := abs_le.mp (hclose y hy)
    rw [hmx] at he₁
    rw [hmy] at he₂
    apply (le_div_iff₀ hθ).mpr
    rw [← abs_of_pos hθ, ← abs_mul, abs_le]
    constructor <;> nlinarith only [he₁.1, he₁.2, he₂.1, he₂.2]
  calc
    (D.card : ℝ) = ∑ a ∈ D.image m, ((D.filter (fun h => m h = a)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    _ ≤ ∑ _a ∈ D.image m, (2 * η / θ + 1) := Finset.sum_le_sum (fun a _ => hfiber a)
    _ = ((D.image m).card : ℝ) * (2 * η / θ + 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * H * θ + 2 * η + 1) * (2 * η / θ + 1) :=
      mul_le_mul_of_nonneg_right himage (by positivity)
theorem count_integer_phase_fibers_abs (D : Finset ℤ) (m : ℤ → ℤ)
    {H θ η : ℝ} (hH : 0 ≤ H) (hθ : θ ≠ 0) (hη : 0 ≤ η)
    (hD : ∀ h ∈ D, |(h : ℝ)| ≤ H)
    (hclose : ∀ h ∈ D, |(h : ℝ) * θ - m h| ≤ η) :
    (D.card : ℝ) ≤ (2 * H * |θ| + 2 * η + 1) * (2 * η / |θ| + 1) := by
  rcases lt_or_gt_of_ne hθ with ht | ht
  · have he : ∀ h ∈ D, |(h : ℝ) * (-θ) - ((-m h : ℤ) : ℝ)| ≤ η := by
      intro h hh
      simpa only [Int.cast_neg, mul_neg, neg_sub_neg, abs_sub_comm] using hclose h hh
    simpa only [abs_of_neg ht] using count_integer_phase_fibers D (fun h => -m h)
      hH (neg_pos.mpr ht) hη hD he
  · simpa only [abs_of_pos ht] using count_integer_phase_fibers D m hH ht hη hD hclose
theorem small_linear_phase_of_many_near_integers (D : Finset ℤ) (m : ℤ → ℤ)
    {H θ η ρ : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hη : 0 ≤ η) (hηone : η ≤ 1)
    (hsmall : 16 * η ≤ ρ) (hθsmall : |θ| ≤ 2 * η)
    (hsize : ρ * H ≤ (D.card : ℝ))
    (hD : ∀ h ∈ D, |(h : ℝ)| ≤ H)
    (hclose : ∀ h ∈ D, |(h : ℝ) * θ - m h| ≤ η) :
    |θ| ≤ 24 * η / (ρ * H) := by
  by_cases ht : θ = 0
  · rw [ht, abs_zero]
    positivity
  have hθ : 0 < |θ| := abs_pos.mpr ht
  have hc := count_integer_phase_fibers_abs D m hH.le ht hη hD hclose
  have hc' : ρ * H ≤ (2 * H * |θ| + 3) * (2 * η / |θ| + 1) := by
    apply hsize.trans (hc.trans _)
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hp := mul_le_mul_of_nonneg_right hc' hθ.le
  have hid : ((2 * H * |θ| + 3) * (2 * η / |θ| + 1)) * |θ| =
      4 * H * |θ| * η + 2 * H * |θ| ^ 2 + 6 * η + 3 * |θ| := by
    field_simp
    ring
  rw [hid] at hp
  have hsquare := mul_le_mul_of_nonneg_left hθsmall
    (show 0 ≤ 2 * H * |θ| by positivity)
  have hcost := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ H * |θ| by positivity)
  apply (le_div_iff₀ (mul_pos hρ hH)).mpr
  nlinarith only [hp, hsquare, hcost, hθsmall]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem exists_short_integer_difference (D : Finset ℤ) {H Q : ℕ} (hQ : 0 < Q)
    (hD : ∀ h ∈ D, |h| ≤ (H : ℤ)) (hcard : 2 * H / Q + 1 < D.card) :
    ∃ x ∈ D, ∃ y ∈ D, x < y ∧ y - x < (Q : ℤ) := by
  let f : ℤ → ℤ := fun h => (h + (H : ℤ)) / (Q : ℤ)
  let B := Finset.Icc (0 : ℤ) ((2 * H / Q : ℕ) : ℤ)
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hmap : ∀ h ∈ D, f h ∈ B := by
    intro h hh
    have hd := abs_le.mp (hD h hh)
    simp only [B, f, Finset.mem_Icc]
    constructor
    · exact Int.ediv_nonneg (by omega) hQ'.le
    · have hl : h + (H : ℤ) ≤ ((2 * H : ℕ) : ℤ) := by omega
      exact_mod_cast Int.ediv_le_ediv hQ' hl
  have hB : B.card = 2 * H / Q + 1 := by
    simp only [B, Int.card_Icc, sub_zero]
    norm_cast
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rwa [hB] : B.card < D.card) hmap
  have hdif : |x - y| < (Q : ℤ) := by
    have hxrem := Int.emod_nonneg (x + (H : ℤ)) (by omega : (Q : ℤ) ≠ 0)
    have hyrem := Int.emod_nonneg (y + (H : ℤ)) (by omega : (Q : ℤ) ≠ 0)
    have hxlt := Int.emod_lt_of_pos (x + (H : ℤ)) hQ'
    have hylt := Int.emod_lt_of_pos (y + (H : ℤ)) hQ'
    have hxdiv := Int.emod_add_ediv_mul (x + (H : ℤ)) (Q : ℤ)
    have hydiv := Int.emod_add_ediv_mul (y + (H : ℤ)) (Q : ℤ)
    change (x + (H : ℤ)) / Q = (y + (H : ℤ)) / Q at heq
    rw [heq] at hxdiv
    rw [abs_lt]
    constructor <;> omega
  rcases lt_or_gt_of_ne hxy with hxy | hxy
  · exact ⟨x, hx, y, hy, hxy, by have := abs_lt.mp hdif; omega⟩
  · exact ⟨y, hy, x, hx, hxy, by have := abs_lt.mp hdif; omega⟩
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem short_difference_card_of_density {H Q : ℕ} {ρ : ℝ}
    (hQ : 0 < Q) (hρQ : 4 ≤ ρ * Q) (hρH : 4 ≤ ρ * H)
    (D : Finset ℤ) (hsize : ρ * H ≤ (D.card : ℝ)) :
    2 * H / Q + 1 < D.card := by
  have hQ' : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have hdiv : ((2 * H / Q : ℕ) : ℝ) ≤ (2 * H : ℝ) / Q := by
    apply (le_div_iff₀ hQ').mpr
    exact_mod_cast Nat.div_mul_le_self (2 * H) Q
  have hquot : (2 * H : ℝ) / Q ≤ ρ * H / 2 := by
    apply (div_le_iff₀ hQ').mpr
    have h := mul_le_mul_of_nonneg_right hρQ (Nat.cast_nonneg (α := ℝ) H)
    nlinarith only [h]
  have hreal : ((2 * H / Q + 1 : ℕ) : ℝ) < D.card := by
    push_cast
    linarith
  exact_mod_cast hreal
theorem many_multiples_rational_approximation (D : Finset ℤ) (n : ℤ → ℤ)
    {H Q : ℕ} {α ε ρ : ℝ} (hH : 0 < H) (hQ : 0 < Q)
    (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hρQ : 4 ≤ ρ * Q) (hρH : 4 ≤ ρ * H)
    (hsmall : 16 * ((Q : ℝ) * ε) ≤ ρ) (hcap : (Q : ℝ) * ε ≤ 1)
    (hsize : ρ * H ≤ (D.card : ℝ))
    (hD : ∀ h ∈ D, |h| ≤ (H : ℤ))
    (hclose : ∀ h ∈ D, |(h : ℝ) * α - n h| ≤ ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧ ∃ p : ℤ,
      |(q : ℝ) * α - p| ≤ 24 * Q * ε / (ρ * H) := by
  obtain ⟨x, hx, y, hy, hxy, hdiff⟩ := exists_short_integer_difference D hQ hD
    (short_difference_card_of_density hQ hρQ hρH D hsize)
  let q := (y - x).toNat
  let p := n y - n x
  have hqcast : (q : ℤ) = y - x := Int.toNat_of_nonneg (by omega)
  have hq : 0 < q := by omega
  have hqQ : q ≤ Q := by omega
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQ' : (q : ℝ) ≤ Q := Nat.cast_le.mpr hqQ
  have hqε : (q : ℝ) * ε ≤ Q * ε := mul_le_mul_of_nonneg_right hqQ' hε
  have hfirst : |(q : ℝ) * α - p| ≤ 2 * ε := by
    have hxc := abs_le.mp (hclose x hx)
    have hyc := abs_le.mp (hclose y hy)
    have hqr : (q : ℝ) = (y : ℝ) - x := by exact_mod_cast hqcast
    rw [hqr]
    simp only [p, Int.cast_sub]
    rw [abs_le]
    constructor <;> nlinarith only [hxc.1, hxc.2, hyc.1, hyc.2]
  let m : ℤ → ℤ := fun h => (q : ℤ) * n h - h * p
  have hphase : ∀ h ∈ D,
      |(h : ℝ) * ((q : ℝ) * α - p) - m h| ≤ (q : ℝ) * ε := by
    intro h hh
    have hid : (h : ℝ) * ((q : ℝ) * α - p) - m h =
        (q : ℝ) * ((h : ℝ) * α - n h) := by
      simp only [m, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      ring
    rw [hid, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
    exact mul_le_mul_of_nonneg_left (hclose h hh) (Nat.cast_nonneg q)
  have happrox := small_linear_phase_of_many_near_integers D m
    (Nat.cast_pos.mpr hH) hρ (mul_nonneg (Nat.cast_nonneg q) hε)
    (hqε.trans hcap) (by nlinarith only [hsmall, hqε])
    (hfirst.trans (by nlinarith only [mul_le_mul_of_nonneg_right hq' hε]))
    hsize (fun h hh => by exact_mod_cast hD h hh) hphase
  refine ⟨q, hq, hqQ, p, happrox.trans ?_⟩
  apply div_le_div_of_nonneg_right _ (mul_nonneg hρ.le (Nat.cast_nonneg H))
  nlinarith only [hqε]
end Erdos3
end
section
namespace Erdos3
theorem exists_common_denominator_subset (D : Finset ℤ) (q : ℤ → ℕ) {K : ℕ}
    (hK : 0 < K) (hq : ∀ h ∈ D, 0 < q h ∧ q h ≤ K)
    {μ : ℝ} (hsize : (K : ℝ) * μ ≤ D.card) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ q₀ ≤ K ∧ ∃ E : Finset ℤ,
      E ⊆ D ∧ μ ≤ E.card ∧ ∀ h ∈ E, q h = q₀ := by
  have hmap : ∀ h ∈ D, q h ∈ Finset.Icc 1 K := by
    intro h hh
    exact Finset.mem_Icc.mpr ⟨(hq h hh).1, (hq h hh).2⟩
  have hnonempty : (Finset.Icc 1 K).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  have hcard : (Finset.Icc 1 K).card = K := by simp
  obtain ⟨q₀, hq₀, hlarge⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    hmap hnonempty (by simpa only [hcard, nsmul_eq_mul] using hsize)
  refine ⟨q₀, (Finset.mem_Icc.mp hq₀).1, (Finset.mem_Icc.mp hq₀).2,
    D.filter (fun h => q h = q₀), Finset.filter_subset _ _, hlarge, ?_⟩
  intro h hh
  exact (Finset.mem_filter.mp hh).2
theorem varying_denominator_multiples_approximation (D : Finset ℤ)
    (q : ℤ → ℕ) (p : ℤ → ℤ) {H K Q : ℕ} {α ε ρ : ℝ}
    (hH : 0 < H) (hK : 0 < K) (hQ : 0 < Q) (hρ : 0 < ρ) (hε : 0 ≤ ε)
    (hρQ : 4 ≤ ρ * Q) (hρH : 4 ≤ ρ * H)
    (hsmall : 16 * ((Q : ℝ) * ε) ≤ ρ) (hcap : (Q : ℝ) * ε ≤ 1)
    (hsize : (K : ℝ) * (ρ * H) ≤ D.card)
    (hD : ∀ h ∈ D, |h| ≤ (H : ℤ))
    (hq : ∀ h ∈ D, 0 < q h ∧ q h ≤ K)
    (hclose : ∀ h ∈ D, |(q h : ℝ) * ((h : ℝ) * α) - p h| ≤ ε) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Q * K ∧ ∃ m : ℤ,
      |(r : ℝ) * α - m| ≤ 24 * Q * ε / (ρ * H) := by
  obtain ⟨q₀, hq₀, hq₀K, E, hED, hE, hconstant⟩ :=
    exists_common_denominator_subset D q hK hq hsize
  have hclose' : ∀ h ∈ E, |(h : ℝ) * ((q₀ : ℝ) * α) - p h| ≤ ε := by
    intro h hh
    have he := hclose h (hED hh)
    rw [hconstant h hh] at he
    rw [mul_left_comm]
    exact he
  obtain ⟨r, hr, hrQ, m, hm⟩ := many_multiples_rational_approximation E p
    hH hQ hρ hε hρQ hρH hsmall hcap hE (fun h hh => hD h (hED hh)) hclose'
  refine ⟨r * q₀, Nat.mul_pos hr hq₀, Nat.mul_le_mul hrQ hq₀K, m, ?_⟩
  simpa only [Nat.cast_mul, mul_assoc] using hm
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem summable_weighted_unit_coefficients {ι : Type*} (w : ι → ℝ) (c : ι → ℂ)
    (hw : Summable w) (hwpos : ∀ i, 0 ≤ w i) (hc : ∀ i, ‖c i‖ ≤ 1) :
    Summable (fun i => (w i : ℂ) * c i) := by
  apply hw.of_norm_bounded
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwpos i)]
  exact mul_le_of_le_one_right (hwpos i) (hc i)
theorem exists_large_allowed_coefficient {ι : Type*} (w : ι → ℝ) (c : ι → ℂ)
    (allowed : ι → Prop) [DecidablePred allowed] (z : ι) {A δ τ : ℝ}
    (hw : Summable w) (hwpos : ∀ i, 0 ≤ w i) (hwz : w z = 1) (hcz : c z = 1)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hδ : 0 ≤ δ) (hA : ∑' i, w i ≤ A)
    (htail : (∑' i, if allowed i then 0 else w i) ≤ τ)
    (hsmall : (∑' i, (w i : ℂ) * c i).re < 1 - δ * A - τ) :
    ∃ i, i ≠ z ∧ allowed i ∧ δ < ‖c i‖ := by
  classical
  by_contra! hnone
  let tail : ι → ℝ := fun i => if allowed i then 0 else w i
  have ht : Summable tail := by
    convert! hw.indicator {i | ¬ allowed i} using 1
    funext i
    simp only [tail, Set.indicator_apply, Set.mem_ofPred_eq, ite_not]
  have hsum := summable_weighted_unit_coefficients w c hw hwpos hc
  have hr : Summable (fun i => ((w i : ℂ) * c i).re) :=
    (Complex.hasSum_re hsum.hasSum).summable
  let f : ι → ℝ := fun i => ((w i : ℂ) * c i).re + δ * w i + tail i
  have hf : Summable f := (hr.add (hw.mul_left δ)).add ht
  have hnonneg (i : ι) : 0 ≤ f i := by
    have hre : -‖c i‖ ≤ (c i).re := (abs_le.mp (Complex.abs_re_le_norm (c i))).1
    by_cases hi : i = z
    · subst i
      simp only [f, hwz, hcz, Complex.ofReal_one, mul_one, Complex.one_re]
      have htz : 0 ≤ tail z := by simp only [tail]; split_ifs <;> positivity
      linarith
    · by_cases ha : allowed i
      · have hci := hnone i hi ha
        have he : 0 ≤ (c i).re + δ := by linarith
        have hm := mul_nonneg (hwpos i) he
        simpa only [f, tail, ha, ite_true, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] using (by nlinarith : 0 ≤ w i * (c i).re + δ * w i)
      · have he : 0 ≤ (c i).re + 1 := by linarith [hc i]
        have hm := mul_nonneg (hwpos i) he
        have hd := mul_nonneg hδ (hwpos i)
        simp only [f, tail, ha, ite_false, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith
  have hz : 1 ≤ f z := by
    have htz : 0 ≤ tail z := by simp only [tail]; split_ifs <;> positivity
    simp only [f, hwz, hcz, Complex.ofReal_one, mul_one, Complex.one_re]
    linarith
  have hone : 1 ≤ ∑' i, f i := hz.trans (hf.le_tsum z (fun i _ => hnonneg i))
  rw [show (∑' i, f i) = (∑' i, ((w i : ℂ) * c i).re) + δ * (∑' i, w i) + ∑' i, tail i by
    simp only [f, Summable.tsum_add (hr.add (hw.mul_left δ)) ht,
      Summable.tsum_add hr (hw.mul_left δ), tsum_mul_left]] at hone
  rw [← Complex.re_tsum hsum] at hone
  have hweight := mul_le_mul_of_nonneg_left hA hδ
  change (∑' i, tail i) ≤ τ at htail
  linarith
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {ι : Type*}
noncomputable def integerPeriodicTorusLift (F : (ι → ℝ) → ℂ) (x : UnitAddTorus ι) : ℂ :=
  F (fun i => (AddCircle.equivIoc 1 0 (x i)).val)
theorem integerPeriodicTorusLift_coe (F : (ι → ℝ) → ℂ)
    (hF : ∀ (x : ι → ℝ) (n : ι → ℤ), F (fun i => x i + (n i : ℝ)) = F x)
    (x : ι → ℝ) : integerPeriodicTorusLift F (fun i => (x i : UnitAddCircle)) = F x := by
  classical
  let y : ι → ℝ := fun i => (AddCircle.equivIoc 1 0 (x i : UnitAddCircle)).val
  have hzero (i : ι) : (((y i - x i : ℝ) : UnitAddCircle)) = 0 := by
    simp [y]
  choose n hn using fun i => (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp (hzero i)
  have hy : y = fun i => x i + (n i : ℝ) := by
    funext i
    have hi : (n i : ℝ) = y i - x i := by simpa only [zsmul_eq_mul, mul_one] using hn i
    linarith
  change F y = F x
  rw [hy, hF]
theorem continuous_integerPeriodicTorusLift (F : (ι → ℝ) → ℂ) (hc : Continuous F)
    (hF : ∀ (x : ι → ℝ) (n : ι → ℤ), F (fun i => x i + (n i : ℝ)) = F x) :
    Continuous (integerPeriodicTorusLift F) := by
  have hq : IsOpenQuotientMap (fun x : ι → ℝ => fun i => (x i : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  apply hq.isQuotientMap.continuous_iff.mpr
  convert hc using 1
  funext x
  exact integerPeriodicTorusLift_coe F hF x
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def euclideanCharacter (ξ x : E) : ℂ :=
  CircleFourier.character ((inner ℝ ξ x : ℝ) : CircleFourier.Circle)
@[simp]
theorem euclideanCharacter_zero (ξ : E) : euclideanCharacter ξ 0 = 1 := by
  simp [euclideanCharacter]
@[simp]
theorem euclideanCharacter_add (ξ x y : E) :
    euclideanCharacter ξ (x + y) = euclideanCharacter ξ x * euclideanCharacter ξ y := by
  simp [euclideanCharacter, inner_add_right]
@[simp]
theorem euclideanCharacter_neg (ξ x : E) :
    euclideanCharacter ξ (-x) = star (euclideanCharacter ξ x) := by
  simp [euclideanCharacter]
@[simp]
theorem norm_euclideanCharacter (ξ x : E) : ‖euclideanCharacter ξ x‖ = 1 := by
  simp [euclideanCharacter]
theorem continuous_euclideanCharacter (ξ : E) : Continuous (euclideanCharacter ξ) := by
  unfold euclideanCharacter CircleFourier.character
  fun_prop
theorem euclideanCharacter_eq_exp (ξ x : E) :
    euclideanCharacter ξ x = Complex.exp (2 * Real.pi * Complex.I * (inner ℝ ξ x : ℝ)) := by
  simpa only [euclideanCharacter, CircleFourier.character, fourier_apply,
    one_zsmul, Int.cast_one, Complex.ofReal_one, mul_one, div_one] using
    (fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := inner ℝ ξ x))
theorem euclideanCharacter_on_lattice (Λ : Submodule ℤ E) (ξ : E)
    (hξ : ξ ∈ euclideanDualLattice Λ) (m : Λ) : euclideanCharacter ξ m = 1 := by
  obtain ⟨n, hn⟩ := (mem_euclideanDualLattice Λ ξ).mp hξ m m.property
  rw [euclideanCharacter, hn]
  have hnzero : (((n : ℝ) : CircleFourier.Circle)) = 0 := by
    exact (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨n, by simp⟩
  rw [hnzero, CircleFourier.character_zero]
theorem euclideanCharacter_sub_lattice (Λ : Submodule ℤ E) (ξ : E)
    (hξ : ξ ∈ euclideanDualLattice Λ) (x : E) (m : Λ) :
    euclideanCharacter ξ (x - m) = euclideanCharacter ξ x := by
  rw [sub_eq_add_neg, euclideanCharacter_add, euclideanCharacter_neg,
    euclideanCharacter_on_lattice Λ ξ hξ m, star_one, mul_one]
end Erdos3
end
section
namespace Erdos3
open MeasureTheory Real
open scoped FourierTransform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem gaussian_character_integrable {t : ℝ} (ht : 0 < t) (ξ : E) :
    Integrable (fun x : E => euclideanCharacter ξ x *
      (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < ((Real.pi * t : ℝ) : ℂ).re by simpa using mul_pos Real.pi_pos ht)
    (2 * Real.pi * Complex.I) ξ
  convert h using 1
  ext x
  rw [euclideanCharacter_eq_exp, Complex.exp_add]
  push_cast
  rw [mul_comm]
  simp only [neg_mul]
theorem gaussian_fourier_prefactor {t : ℝ} (ht : 0 < t) (d : ℕ) :
    ((Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ)) ^ ((d : ℂ) / 2) =
      (((Real.sqrt t) ^ d)⁻¹ : ℝ) := by
  have he : (Real.pi : ℂ) / ((Real.pi * t : ℝ) : ℂ) = ((t⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [he, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_cpow (inv_nonneg.mpr ht.le), Real.inv_rpow ht.le]
  congr 2
  rw [show (d : ℝ) / 2 = (1 / 2 : ℝ) * d by ring,
    Real.rpow_mul_natCast ht.le, Real.sqrt_eq_rpow]
theorem gaussian_fourier_integral {t : ℝ} (ht : 0 < t) (ξ : E) :
    (∫ x : E, euclideanCharacter (-ξ) x * (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ)) =
      ((((Real.sqrt t) ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-Real.pi / t * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have h := fourier_gaussian_innerProductSpace
    (show 0 < ((Real.pi * t : ℝ) : ℂ).re by simpa using mul_pos Real.pi_pos ht) ξ
  rw [gaussian_fourier_prefactor ht] at h
  calc
    _ = 𝓕 (fun v : E => Complex.exp (-((Real.pi * t : ℝ) : ℂ) * ‖v‖ ^ 2)) ξ := by
      simp only [fourier_eq', smul_eq_mul, euclideanCharacter_eq_exp, inner_neg_left]
      congr 1
      ext x
      rw [real_inner_comm x ξ]
      push_cast
      congr 2 <;> ring
    _ = _ := h
    _ = _ := by
      push_cast
      congr 1
      congr 1
      field_simp
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def monomialCharacterMean (k : ℕ) (α : E) (N : ℕ) (ξ : E) : ℂ :=
  (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), euclideanCharacter ξ ((n : ℝ) ^ k • α)) /
    ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℂ)
theorem monomialCharacterMean_norm_le_one (k : ℕ) (α : E) (N : ℕ) (ξ : E) :
    ‖monomialCharacterMean k α N ξ‖ ≤ 1 := by
  have hne : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty := ⟨0, by simp⟩
  have hc : (0 : ℝ) < (Finset.Icc (-(N : ℤ)) (N : ℤ)).card := by
    exact_mod_cast hne.card_pos
  rw [monomialCharacterMean, norm_div, Complex.norm_natCast]
  apply (div_le_one hc).mpr
  calc
    _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖euclideanCharacter ξ ((n : ℝ) ^ k • α)‖ :=
      norm_sum_le _ _
    _ = _ := by simp
@[simp]
theorem monomialCharacterMean_zero (k : ℕ) (α : E) (N : ℕ) :
    monomialCharacterMean k α N 0 = 1 := by
  have hne : (Finset.Icc (-(N : ℤ)) (N : ℤ)).Nonempty := ⟨0, by simp⟩
  have hc : ((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℂ) ≠ 0 := by
    exact_mod_cast hne.card_ne_zero
  simp only [monomialCharacterMean, euclideanCharacter, inner_zero_left,
    AddCircle.coe_zero, CircleFourier.character_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one, div_self hc]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open Module
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
noncomputable def latticeDualBasis (b : Basis ι ℤ Λ) : Basis ι ℝ E := by
  classical
  exact LinearMap.BilinForm.dualBasis (innerₗ E) realInner_nondegenerate (b.ofZLatticeBasis ℝ Λ)
theorem euclideanDualLattice_eq_span (b : Basis ι ℤ Λ) :
    euclideanDualLattice Λ = Submodule.span ℤ (Set.range (latticeDualBasis Λ b)) := by
  classical
  have h := LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) (innerₗ E)
    realInner_nondegenerate (b.ofZLatticeBasis ℝ Λ)
  simpa only [euclideanDualLattice, latticeDualBasis, Basis.ofZLatticeBasis_span] using h
noncomputable def latticeDualPoint (b : Basis ι ℤ Λ) (n : ι → ℤ) : E :=
  (latticeDualBasis Λ b).equivFun.symm (fun i => (n i : ℝ))
@[simp]
theorem latticeDualPoint_neg (b : Basis ι ℤ Λ) (n : ι → ℤ) :
    latticeDualPoint Λ b (-n) = -latticeDualPoint Λ b n := by
  simp only [latticeDualPoint, Pi.neg_apply, Int.cast_neg]
  change (latticeDualBasis Λ b).equivFun.symm (-(fun i => (n i : ℝ))) = _
  exact map_neg _ _
theorem latticeDualPoint_inner_basis (b : Basis ι ℤ Λ) (n : ι → ℤ) (i : ι) :
    inner ℝ (latticeDualPoint Λ b n) (b.ofZLatticeBasis ℝ Λ i) = (n i : ℝ) := by
  have h := congrFun ((latticeDualBasis Λ b).equivFun.apply_symm_apply (fun j => (n j : ℝ))) i
  simpa only [Basis.equivFun_apply, latticeDualBasis, latticeDualPoint,
    LinearMap.BilinForm.dualBasis_repr_apply, innerₗ_apply_apply] using h
theorem latticeDualPoint_mem (b : Basis ι ℤ Λ) (n : ι → ℤ) :
    latticeDualPoint Λ b n ∈ euclideanDualLattice Λ := by
  rw [euclideanDualLattice_eq_span Λ b, (latticeDualBasis Λ b).mem_span_iff_repr_mem ℤ]
  intro i
  refine ⟨n i, ?_⟩
  have h := congrFun ((latticeDualBasis Λ b).equivFun.apply_symm_apply (fun j => (n j : ℝ))) i
  exact h.symm
theorem latticeDualPoint_injective (b : Basis ι ℤ Λ) : Function.Injective (latticeDualPoint Λ b) := by
  intro n m h
  have he := congrArg (latticeDualBasis Λ b).equivFun h
  simp only [latticeDualPoint, LinearEquiv.apply_symm_apply] at he
  ext i
  exact Int.cast_injective (congrFun he i)
theorem latticeDualPoint_surjective (b : Basis ι ℤ Λ) (ξ : euclideanDualLattice Λ) :
    ∃ n : ι → ℤ, latticeDualPoint Λ b n = ξ := by
  classical
  have hmem := ((latticeDualBasis Λ b).mem_span_iff_repr_mem ℤ (ξ : E)).mp
    ((euclideanDualLattice_eq_span Λ b).le ξ.property)
  choose n hn using hmem
  refine ⟨n, ?_⟩
  apply (latticeDualBasis Λ b).equivFun.injective
  ext i
  change (latticeDualBasis Λ b).equivFun
    ((latticeDualBasis Λ b).equivFun.symm (fun j => (n j : ℝ))) i = _
  rw [LinearEquiv.apply_symm_apply]
  exact hn i
noncomputable def latticeDualEquiv (b : Basis ι ℤ Λ) : (ι → ℤ) ≃ euclideanDualLattice Λ :=
  Equiv.ofBijective (fun n => ⟨latticeDualPoint Λ b n, latticeDualPoint_mem Λ b n⟩)
    ⟨fun _ _ h => latticeDualPoint_injective Λ b (congrArg Subtype.val h), fun ξ => by
      obtain ⟨n, hn⟩ := latticeDualPoint_surjective Λ b ξ
      exact ⟨n, Subtype.ext hn⟩⟩
@[simp]
theorem latticeDualEquiv_coe (b : Basis ι ℤ Λ) (n : ι → ℤ) :
    ((latticeDualEquiv Λ b n : euclideanDualLattice Λ) : E) = latticeDualPoint Λ b n := rfl

theorem latticeDualPoint_inner_coordinates (b : Basis ι ℤ Λ) (n : ι → ℤ) (x : ι → ℝ) :
    inner ℝ (latticeDualPoint Λ b n) ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) =
      ∑ i, (n i : ℝ) * x i := by
  rw [Basis.equivFun_symm_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right, latticeDualPoint_inner_basis, mul_comm]
theorem latticeDualPoint_character (b : Basis ι ℤ Λ) (n : ι → ℤ) (x : ι → ℝ) :
    euclideanCharacter (latticeDualPoint Λ b n) ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) =
      UnitAddTorus.mFourier n (fun i => (x i : UnitAddCircle)) := by
  rw [euclideanCharacter_eq_exp, latticeDualPoint_inner_coordinates]
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum,
    UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  apply Finset.prod_congr rfl
  intro i _
  push_cast
  congr 1
  ring
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open MeasureTheory Filter
theorem integral_tsum_of_uniform_domination {ι X V : Type*} [Countable ι]
    [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure X) [IsFiniteMeasure μ] (f : ι → X → V) (C : ι → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hC : Summable C)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ C i) :
    (∫ x, ∑' i, f i x ∂μ) = ∑' i, ∫ x, f i x ∂μ := by
  symm
  apply HasSum.tsum_eq
  apply hasSum_integral_of_dominated_convergence (fun i _ => C i) hf hbound
  · exact Eventually.of_forall (fun _ => hC)
  · exact integrable_const _
  · filter_upwards [ae_all_iff.mpr hbound] with x hx
    exact (hC.of_norm_bounded hx).hasSum
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open MeasureTheory Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem lattice_periodization_integral (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : Set E) (hS : MeasurableSet S) (hfinite : μ S < ⊤)
    (hfund : IsAddFundamentalDomain Λ S μ) (f : E → ℂ)
    (hf : Continuous f) (hint : Integrable f μ) (C : Λ → ℝ) (hC : Summable C)
    (hbound : ∀ m : Λ, ∀ x ∈ S, ‖f (x - m)‖ ≤ C m) :
    (∫ x in S, ∑' m : Λ, f (x - m) ∂μ) = ∫ x, f x ∂μ := by
  let : VAddInvariantMeasure Λ E μ := inferInstanceAs (VAddInvariantMeasure Λ.toAddSubgroup E μ)
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hfinite⟩
  rw [integral_tsum_of_uniform_domination (μ.restrict S)
    (fun (m : Λ) x => f (x - m)) C
    (fun m => (hf.comp (continuous_id.sub continuous_const)).aestronglyMeasurable) hC
    (fun m => ?_)]
  · have h := hfund.integral_eq_tsum' f hint
    simpa only [Submodule.vadd_def, vadd_eq_add, Submodule.coe_neg, sub_eq_add_neg, add_comm] using h.symm
  · filter_upwards [ae_restrict_mem hS] with x hx
    exact hbound m x hx
end Erdos3
end
section
namespace Erdos3
open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem latticeGaussian_integral_character (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (S : Set E) (hS : MeasurableSet S) (hbounded : Bornology.IsBounded S)
    (hfund : IsAddFundamentalDomain Λ S volume) {t : ℝ} (ht : 0 < t)
    (ξ : E) (hξ : ξ ∈ euclideanDualLattice Λ) :
    (∫ x in S, euclideanCharacter (-ξ) x * (latticeGaussianMass Λ t x : ℂ)) =
      ((((Real.sqrt t) ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-Real.pi / t * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  obtain ⟨R, hR, hball⟩ := hbounded.exists_pos_norm_le
  let f : E → ℂ := fun x => euclideanCharacter (-ξ) x *
    (Real.exp (-Real.pi * t * ‖x‖ ^ 2) : ℂ)
  let C : Λ → ℝ := fun m => Real.exp (Real.pi * t * R ^ 2) *
    Real.exp (-Real.pi * (t / 2) * ‖(0 : E) - m‖ ^ 2)
  have hC : Summable C := (lattice_gaussian_summable Λ (half_pos ht) 0).mul_left _
  have hf : Continuous f := (continuous_euclideanCharacter (-ξ)).mul (by fun_prop)
  have hbound (m : Λ) (x : E) (hx : x ∈ S) : ‖f (x - m)‖ ≤ C m := by
    simp only [f, C, norm_mul, norm_euclideanCharacter, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_sub, norm_neg]
    exact gaussian_translate_bound t R ht.le hR.le x m (hball x hx)
  have hperiod (x : E) : (∑' m : Λ, f (x - m)) =
      euclideanCharacter (-ξ) x * (latticeGaussianMass Λ t x : ℂ) := by
    simp only [f, euclideanCharacter_sub_lattice Λ (-ξ) ((euclideanDualLattice Λ).neg_mem hξ)]
    rw [tsum_mul_left, ← Complex.ofReal_tsum]
    rfl
  have h := lattice_periodization_integral Λ volume S hS hbounded.measure_lt_top hfund
    f hf (gaussian_character_integrable ht (-ξ)) C hC hbound
  simp only [hperiod] at h
  exact h.trans (gaussian_fourier_integral ht ξ)
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem latticeBasis_integerCoordinates (b : Module.Basis ι ℤ Λ) (n : ι → ℤ) :
    (b.ofZLatticeBasis ℝ Λ).equivFun.symm (fun i => (n i : ℝ)) = (b.equivFun.symm n : E) := by
  apply (b.ofZLatticeBasis ℝ Λ).equivFun.injective
  ext i
  rw [LinearEquiv.apply_symm_apply]
  change (n i : ℝ) = (b.ofZLatticeBasis ℝ Λ).repr (b.equivFun.symm n : E) i
  rw [Module.Basis.ofZLatticeBasis_repr_apply]
  exact (congrArg (fun z : ℤ => (z : ℝ)) (congrFun (b.equivFun.apply_symm_apply n) i)).symm
theorem latticeGaussian_integer_periodic (b : Module.Basis ι ℤ Λ) (t : ℝ)
    (x : ι → ℝ) (n : ι → ℤ) :
    latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm (fun i => x i + (n i : ℝ))) =
      latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) := by
  change latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm (x + (fun i => (n i : ℝ)))) = _
  rw [map_add, latticeBasis_integerCoordinates]
  exact latticeGaussianMass_add_lattice Λ t _ _
noncomputable def latticeGaussianTorus (b : Module.Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) :
    C(UnitAddTorus ι, ℂ) where
  toFun := integerPeriodicTorusLift (fun x =>
    (latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) : ℂ))
  continuous_toFun := continuous_integerPeriodicTorusLift _
    (Complex.continuous_ofReal.comp ((continuous_latticeGaussianMass Λ ht).comp
      (b.ofZLatticeBasis ℝ Λ).equivFunL.symm.continuous))
    (fun x n => congrArg (fun z : ℝ => (z : ℂ)) (latticeGaussian_integer_periodic Λ b t x n))
theorem latticeGaussianTorus_coe (b : Module.Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t)
    (x : ι → ℝ) :
    latticeGaussianTorus Λ b ht (fun i => (x i : UnitAddCircle)) =
      (latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm x) : ℂ) :=
  integerPeriodicTorusLift_coe (fun y =>
    (latticeGaussianMass Λ t ((b.ofZLatticeBasis ℝ Λ).equivFun.symm y) : ℂ))
    (fun y n => congrArg (fun z : ℝ => (z : ℂ)) (latticeGaussian_integer_periodic Λ b t y n)) x
end Erdos3
end
section
namespace Erdos3
open MeasureTheory Module
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem latticeGaussianTorus_coefficient (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) (n : ι → ℤ) :
    (ZLattice.covolume Λ : ℂ) * UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n =
      ((((Real.sqrt t) ^ Module.finrank ℝ E)⁻¹ *
        Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℝ) : ℂ) := by
  classical
  let bR := b.ofZLatticeBasis ℝ Λ
  let f : E → ℂ := fun x => euclideanCharacter (-latticeDualPoint Λ b n) x *
    (latticeGaussianMass Λ t x : ℂ)
  have hsets : Set.pi Set.univ (fun _ : ι => Set.Ioc (0 : ℝ) 1) =ᵐ[volume]
      Set.pi Set.univ (fun _ : ι => Set.Ico (0 : ℝ) 1) :=
    (Measure.ae_eq_set_pi (μ := fun _ : ι => (volume : Measure ℝ))
      (fun _ _ => Ico_ae_eq_Ioc)).symm
  have hcoeff : UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n =
      ∫ x : ι → ℝ in Set.pi Set.univ (fun _ => Set.Ico (0 : ℝ) 1), f (bR.equivFun.symm x) := by
    rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => 0)]
    simp only [zero_add, smul_eq_mul]
    have he : {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
        Set.pi Set.univ (fun _ : ι => Set.Ioc (0 : ℝ) 1) := by ext; simp
    rw [he, setIntegral_congr_set hsets]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [latticeGaussianTorus_coe, ← latticeDualPoint_character Λ b (-n) x, latticeDualPoint_neg]
  rw [hcoeff, latticeBasis_integral_cube]
  exact latticeGaussian_integral_character Λ (ZSpan.fundamentalDomain bR)
    (ZSpan.fundamentalDomain_measurableSet bR) (ZSpan.fundamentalDomain_isBounded bR)
    (ZLattice.isAddFundamentalDomain b volume) ht _ (latticeDualPoint_mem Λ b n)
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open Module
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem latticeGaussianTorus_coefficient_eq (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n =
      ((latticeGaussianNormalizer Λ t)⁻¹ *
        Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℝ) := by
  have hc : (ZLattice.covolume Λ : ℂ) ≠ 0 := by
    exact_mod_cast (ZLattice.covolume_pos Λ MeasureTheory.volume).ne'
  have hs : (((Real.sqrt t) ^ Module.finrank ℝ E : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero (Module.finrank ℝ E) (Real.sqrt_pos.mpr ht).ne'
  apply mul_left_cancel₀ hc
  rw [latticeGaussianTorus_coefficient, latticeGaussianNormalizer]
  push_cast
  field_simp
theorem summable_latticeGaussianTorus_coefficients (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) :
    Summable (UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht)) := by
  have hs := (lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0).comp_injective
    (latticeDualEquiv Λ b).injective
  have hw : Summable (fun n : ι → ℤ => Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2)) := by
    simpa only [Function.comp_def, zero_sub, norm_neg, latticeDualEquiv_coe, div_eq_mul_inv] using hs
  change Summable (fun n : ι → ℤ => UnitAddTorus.mFourierCoeff (latticeGaussianTorus Λ b ht) n)
  simp_rw [latticeGaussianTorus_coefficient_eq Λ b ht]
  exact Complex.summable_ofReal.mpr (hw.mul_left _)
theorem normalizedLatticeGaussian_poisson_basis (b : Basis ι ℤ Λ) {t : ℝ} (ht : 0 < t) (x : E) :
    (normalizedLatticeGaussian Λ t x : ℂ) =
      ∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x := by
  let bR := b.ofZLatticeBasis ℝ Λ
  have hseries := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
    (summable_latticeGaussianTorus_coefficients Λ b ht)
    (fun i => (bR.equivFun x i : UnitAddCircle))
  have hn : (latticeGaussianNormalizer Λ t : ℂ) ≠ 0 := by
    exact_mod_cast (latticeGaussianNormalizer_pos Λ ht).ne'
  have hs : HasSum (fun n : ι → ℤ =>
      (Real.exp (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℂ) *
        euclideanCharacter (latticeDualPoint Λ b n) x)
      (normalizedLatticeGaussian Λ t x : ℂ) := by
    convert! hseries.mul_left (latticeGaussianNormalizer Λ t : ℂ) using 1
    · funext n
      simp only [smul_eq_mul]
      rw [latticeGaussianTorus_coefficient_eq Λ b ht,
        ← latticeDualPoint_character Λ b n (bR.equivFun x)]
      change _ = (latticeGaussianNormalizer Λ t : ℂ) *
        (((latticeGaussianNormalizer Λ t)⁻¹ * Real.exp
          (-Real.pi / t * ‖latticeDualPoint Λ b n‖ ^ 2) : ℝ) *
          euclideanCharacter (latticeDualPoint Λ b n) (bR.equivFun.symm (bR.equivFun x)))
      rw [LinearEquiv.symm_apply_apply]
      push_cast
      field_simp
    · rw [latticeGaussianTorus_coe]
      change _ = (latticeGaussianNormalizer Λ t : ℂ) *
        (latticeGaussianMass Λ t (bR.equivFun.symm (bR.equivFun x)) : ℂ)
      rw [LinearEquiv.symm_apply_apply]
      simp only [normalizedLatticeGaussian, Complex.ofReal_mul]
  rw [← hs.tsum_eq]
  simpa only [latticeDualEquiv_coe] using (latticeDualEquiv Λ b).tsum_eq
    (fun ξ : euclideanDualLattice Λ =>
      (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x)
omit [Fintype ι] in
theorem normalizedLatticeGaussian_poisson {t : ℝ} (ht : 0 < t) (x : E) :
    (normalizedLatticeGaussian Λ t x : ℂ) =
      ∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x :=
  normalizedLatticeGaussian_poisson_basis Λ (Module.Free.chooseBasis ℤ Λ) ht x
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
omit [MeasurableSpace E] [BorelSpace E] in
theorem latticeGaussian_fourier_summable_norm {t : ℝ} (ht : 0 < t) (x : E) :
    Summable (fun ξ : euclideanDualLattice Λ =>
      ‖(Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x‖) := by
  simpa only [norm_mul, norm_euclideanCharacter, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_sub, norm_neg, div_eq_mul_inv] using
    lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0
omit [MeasurableSpace E] [BorelSpace E] in
theorem latticeGaussian_fourier_summable {t : ℝ} (ht : 0 < t) (x : E) :
    Summable (fun ξ : euclideanDualLattice Λ =>
      (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x) :=
  (latticeGaussian_fourier_summable_norm Λ ht x).of_norm
theorem normalizedLatticeGaussian_zero_eq_dual {t : ℝ} (ht : 0 < t) :
    normalizedLatticeGaussian Λ t 0 = latticeGaussianMass (euclideanDualLattice Λ) t⁻¹ 0 := by
  apply Complex.ofReal_injective
  rw [normalizedLatticeGaussian_poisson Λ ht]
  simp only [euclideanCharacter_zero, mul_one, latticeGaussianMass, Complex.ofReal_tsum,
    zero_sub, norm_neg, div_eq_mul_inv]
theorem normalizedLatticeGaussian_le_origin {t : ℝ} (ht : 0 < t) (x : E) :
    normalizedLatticeGaussian Λ t x ≤ normalizedLatticeGaussian Λ t 0 := by
  calc
    _ = ‖(normalizedLatticeGaussian Λ t x : ℂ)‖ := by
      simp only [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (normalizedLatticeGaussian_nonneg Λ t x)]
    _ = ‖∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x‖ := by
      rw [normalizedLatticeGaussian_poisson Λ ht]
    _ ≤ ∑' ξ : euclideanDualLattice Λ,
        ‖(Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * euclideanCharacter (ξ : E) x‖ :=
      norm_tsum_le_tsum_norm (latticeGaussian_fourier_summable_norm Λ ht x)
    _ = latticeGaussianMass (euclideanDualLattice Λ) t⁻¹ 0 := by
      simp only [norm_mul, norm_euclideanCharacter, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), latticeGaussianMass,
        zero_sub, norm_neg, div_eq_mul_inv]
    _ = _ := (normalizedLatticeGaussian_zero_eq_dual Λ ht).symm
theorem normalizedLatticeGaussian_origin_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    normalizedLatticeGaussian Λ s 0 ≤ normalizedLatticeGaussian Λ t 0 := by
  rw [normalizedLatticeGaussian_zero_eq_dual Λ hs,
    normalizedLatticeGaussian_zero_eq_dual Λ (hs.trans_le hst)]
  exact latticeGaussianMass_antitone (euclideanDualLattice Λ) (inv_pos.mpr (hs.trans_le hst))
    (inv_le_inv₀ (hs.trans_le hst) hs |>.mpr hst) 0
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem latticeGaussianMean_fourier (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (k : ℕ) (α : E) (N : ℕ) :
    (latticeGaussianMean Λ t k α N : ℂ) =
      ∑' ξ : euclideanDualLattice Λ,
        (Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2) : ℂ) * monomialCharacterMean k α N ξ := by
  unfold monomialCharacterMean
  simp only [← mul_div_assoc, Finset.mul_sum]
  rw [tsum_div_const]
  rw [Summable.tsum_finsetSum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun (n : ℤ) _ => latticeGaussian_fourier_summable Λ ht ((n : ℝ) ^ k • α))]
  simp only [← normalizedLatticeGaussian_poisson Λ ht]
  simp only [latticeGaussianMean, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem latticeGaussianMass_quarter_temperature {t : ℝ} (ht : 0 < t) :
    latticeGaussianMass Λ (t / 4) 0 ≤
      (2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0 := by
  have hmono := normalizedLatticeGaussian_origin_mono Λ (show 0 < t / 4 by positivity)
    (show t / 4 ≤ t by linarith)
  have hsqrt : Real.sqrt (t / 4) = Real.sqrt t / 2 := by
    rw [Real.sqrt_div ht.le]
    norm_num
  have hn := latticeGaussianNormalizer_pos Λ ht
  have htwo : (0 : ℝ) < 2 ^ Module.finrank ℝ E := by positivity
  have hnorm : latticeGaussianNormalizer Λ (t / 4) =
      latticeGaussianNormalizer Λ t / (2 : ℝ) ^ Module.finrank ℝ E := by
    unfold latticeGaussianNormalizer
    rw [hsqrt, div_pow]
    ring
  change latticeGaussianNormalizer Λ (t / 4) * latticeGaussianMass Λ (t / 4) 0 ≤
    latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t 0 at hmono
  rw [hnorm, div_mul_eq_mul_div] at hmono
  have h := (div_le_iff₀ htwo).mp hmono
  nlinarith
noncomputable def latticeGaussianTail (t R : ℝ) : ℝ :=
  ∑' m : Λ, if R < ‖(m : E)‖ then Real.exp (-Real.pi * t * ‖(m : E)‖ ^ 2) else 0
omit [MeasurableSpace E] [BorelSpace E] [IsZLattice ℝ Λ] in
theorem latticeGaussianTail_summable {t : ℝ} (ht : 0 < t) (R : ℝ) :
    Summable (fun m : Λ => if R < ‖(m : E)‖ then Real.exp (-Real.pi * t * ‖(m : E)‖ ^ 2) else 0) := by
  classical
  convert! (lattice_gaussian_summable Λ ht 0).indicator {m : Λ | R < ‖(m : E)‖} using 1
  funext m
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, zero_sub, norm_neg]
theorem latticeGaussianTail_bound {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R) :
    latticeGaussianTail Λ t R ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0 := by
  classical
  have hpoint (m : Λ) :
      (if R < ‖(m : E)‖ then Real.exp (-Real.pi * t * ‖(m : E)‖ ^ 2) else 0) ≤
        Real.exp (-Real.pi * t * R ^ 2 / 2) * Real.exp (-Real.pi * (t / 4) * ‖(m : E)‖ ^ 2) := by
    split_ifs with hm
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : R ^ 2 ≤ ‖(m : E)‖ ^ 2 := pow_le_pow_left₀ hR hm.le 2
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sub_nonneg.mpr hsq),
        mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sq_nonneg ‖(m : E)‖)]
    · positivity
  have hs := (lattice_gaussian_summable Λ (show 0 < t / 4 by positivity) 0).mul_left
    (Real.exp (-Real.pi * t * R ^ 2 / 2))
  simp only [zero_sub, norm_neg] at hs
  have h := (latticeGaussianTail_summable Λ ht R).tsum_le_tsum hpoint hs
  rw [tsum_mul_left] at h
  have h' : latticeGaussianTail Λ t R ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      latticeGaussianMass Λ (t / 4) 0 := by
    simpa only [latticeGaussianTail, latticeGaussianMass, zero_sub, norm_neg] using h
  exact h'.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
      (latticeGaussianMass_quarter_temperature Λ ht) (Real.exp_pos _).le)
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem latticeGaussianMass_le_origin {t : ℝ} (ht : 0 < t) (x : E) :
    latticeGaussianMass Λ t x ≤ latticeGaussianMass Λ t 0 := by
  have h := normalizedLatticeGaussian_le_origin Λ ht x
  exact (mul_le_mul_iff_right₀ (latticeGaussianNormalizer_pos Λ ht)).mp h
theorem normalizedLatticeGaussian_le_of_far {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (x : E) (hfar : ∀ m : Λ, R ≤ ‖x - (m : E)‖) :
    normalizedLatticeGaussian Λ t x ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * normalizedLatticeGaussian Λ t 0 := by
  have hpoint (m : Λ) : Real.exp (-Real.pi * t * ‖x - (m : E)‖ ^ 2) ≤
      Real.exp (-Real.pi * t * R ^ 2 / 2) * Real.exp (-Real.pi * (t / 4) * ‖x - (m : E)‖ ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq := pow_le_pow_left₀ hR (hfar m) 2
    nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sub_nonneg.mpr hsq),
      mul_nonneg (mul_nonneg Real.pi_pos.le ht.le) (sq_nonneg ‖x - (m : E)‖)]
  have hs := (lattice_gaussian_summable Λ (show 0 < t / 4 by positivity) x).mul_left
    (Real.exp (-Real.pi * t * R ^ 2 / 2))
  have hsum := (lattice_gaussian_summable Λ ht x).tsum_le_tsum hpoint hs
  rw [tsum_mul_left] at hsum
  have hmass : latticeGaussianMass Λ t x ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      ((2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0) := by
    exact hsum.trans (mul_le_mul_of_nonneg_left
      ((latticeGaussianMass_le_origin Λ (by positivity : 0 < t / 4) x).trans
        (latticeGaussianMass_quarter_temperature Λ ht)) (Real.exp_pos _).le)
  have hnorm := mul_le_mul_of_nonneg_left hmass (latticeGaussianNormalizer_pos Λ ht).le
  change latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t x ≤ _
  calc
    _ ≤ latticeGaussianNormalizer Λ t * (Real.exp (-Real.pi * t * R ^ 2 / 2) *
        ((2 : ℝ) ^ Module.finrank ℝ E * latticeGaussianMass Λ t 0)) := hnorm
    _ = _ := by change _ = _ * _ * (latticeGaussianNormalizer Λ t * latticeGaussianMass Λ t 0); ring
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
theorem normalizedLatticeGaussian_origin_ge_one {t : ℝ} (ht : 0 < t) :
    1 ≤ normalizedLatticeGaussian Λ t 0 := by
  rw [normalizedLatticeGaussian_zero_eq_dual Λ ht]
  have h := (lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0).le_tsum
    (0 : euclideanDualLattice Λ) (fun _ _ => (Real.exp_pos _).le)
  simpa only [latticeGaussianMass, Submodule.coe_zero, sub_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, Real.exp_zero] using h
theorem exists_short_dual_correlation {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (k : ℕ) (α : E) (N : ℕ)
    (htail : Real.exp (-Real.pi / t * R ^ 2 / 2) * (2 : ℝ) ^ Module.finrank ℝ E *
      normalizedLatticeGaussian Λ t 0 ≤ 1 / 4)
    (hsmall : latticeGaussianMean Λ t k α N < 1 / 2) :
    ∃ ξ : E, ξ ∈ euclideanDualLattice Λ ∧ ξ ≠ 0 ∧ ‖ξ‖ ≤ R ∧
      (8 * normalizedLatticeGaussian Λ t 0)⁻¹ < ‖monomialCharacterMean k α N ξ‖ := by
  classical
  let A := normalizedLatticeGaussian Λ t 0
  let w : euclideanDualLattice Λ → ℝ := fun ξ => Real.exp (-Real.pi / t * ‖(ξ : E)‖ ^ 2)
  let c : euclideanDualLattice Λ → ℂ := fun ξ => monomialCharacterMean k α N (ξ : E)
  have hA : 0 < A := normalizedLatticeGaussian_pos Λ ht 0
  have hw : Summable w := by
    simpa only [w, zero_sub, norm_neg, div_eq_mul_inv] using
      lattice_gaussian_summable (euclideanDualLattice Λ) (inv_pos.mpr ht) 0
  have hwA : (∑' ξ, w ξ) = A := by
    rw [show A = latticeGaussianMass (euclideanDualLattice Λ) t⁻¹ 0 from
      normalizedLatticeGaussian_zero_eq_dual Λ ht]
    simp only [w, latticeGaussianMass, zero_sub, norm_neg, div_eq_mul_inv]
  have htailsum : (∑' ξ : euclideanDualLattice Λ, if ‖(ξ : E)‖ ≤ R then 0 else w ξ) ≤ (1 / 4 : ℝ) := by
    have h := latticeGaussianTail_bound (euclideanDualLattice Λ) (inv_pos.mpr ht) hR
    rw [← normalizedLatticeGaussian_zero_eq_dual Λ ht] at h
    have he : (∑' ξ : euclideanDualLattice Λ, if ‖(ξ : E)‖ ≤ R then 0 else w ξ) =
        latticeGaussianTail (euclideanDualLattice Λ) t⁻¹ R := by
      apply tsum_congr
      intro ξ
      simp only [w, ← not_lt, ite_not, div_eq_mul_inv]
    rw [he]
    exact h.trans (by simpa only [div_eq_mul_inv] using htail)
  have hδA : (8 * A)⁻¹ * A = (1 / 8 : ℝ) := by field_simp
  have hmean : (∑' ξ, (w ξ : ℂ) * c ξ).re = latticeGaussianMean Λ t k α N := by
    have h := congrArg Complex.re (latticeGaussianMean_fourier Λ ht k α N)
    simpa only [Complex.ofReal_re, w, c] using h.symm
  obtain ⟨ξ, hξ, hξR, hlarge⟩ := exists_large_allowed_coefficient w c
    (fun ξ => ‖(ξ : E)‖ ≤ R) (0 : euclideanDualLattice Λ)
    hw (fun ξ => (Real.exp_pos _).le) (by simp [w]) (by simp [c])
    (fun ξ => monomialCharacterMean_norm_le_one k α N ξ) (by positivity : 0 ≤ (8 * A)⁻¹)
    hwA.le htailsum (by rw [hmean, hδA]; linarith)
  refine ⟨ξ, ξ.property, ?_, hξR, hlarge⟩
  intro he
  exact hξ (Subtype.ext he)
end Erdos3
end
section
namespace Erdos3
noncomputable def schmidtRadiusFactor (d : ℕ) (A : ℝ) : ℝ :=
  4 * ((d : ℝ) + Real.log A + 1)
theorem schmidtRadiusFactor_pos (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    0 < schmidtRadiusFactor d A := by
  have hlog := Real.log_nonneg hA
  unfold schmidtRadiusFactor
  positivity
theorem gaussian_tail_radius_bound (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    Real.exp (-Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2) * (2 : ℝ) ^ d * A ≤ 1 / 4 := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hlog := Real.log_nonneg hA
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have htwo : (2 : ℝ) ^ d ≤ Real.exp (d : ℝ) := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he d
    simpa only [← Real.exp_nat_mul, mul_one] using h
  have hexponent : -Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2 + d + Real.log A ≤ -4 := by
    have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hsq := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (schmidtRadiusFactor d A))
    unfold schmidtRadiusFactor at *
    nlinarith [sq_nonneg ((d : ℝ) + Real.log A)]
  have hsmall : Real.exp (-4 : ℝ) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ (Real.exp_pos 4)).mpr
    nlinarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ Real.exp (-Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2) * Real.exp (d : ℝ) * A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htwo (Real.exp_pos _).le) hApos.le
    _ = Real.exp (-Real.pi * (schmidtRadiusFactor d A) ^ 2 / 2 + d + Real.log A) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hApos]
    _ ≤ Real.exp (-4 : ℝ) := Real.exp_le_exp.mpr hexponent
    _ ≤ _ := hsmall
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem exists_logarithmically_short_dual_correlation (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] {t : ℝ} (ht : 0 < t) (k : ℕ) (α : E) (N : ℕ)
    (hsmall : latticeGaussianMean Λ t k α N < 1 / 2) :
    ∃ ξ : E, ξ ∈ euclideanDualLattice Λ ∧ ξ ≠ 0 ∧
      ‖ξ‖ ≤ Real.sqrt t * schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ∧
      (8 * normalizedLatticeGaussian Λ t 0)⁻¹ < ‖monomialCharacterMean k α N ξ‖ := by
  have hA := normalizedLatticeGaussian_origin_ge_one Λ ht
  have hfactor := schmidtRadiusFactor_pos (Module.finrank ℝ E) hA
  apply exists_short_dual_correlation Λ ht (mul_nonneg (Real.sqrt_nonneg _) hfactor.le) k α N _ hsmall
  have h := gaussian_tail_radius_bound (Module.finrank ℝ E) hA
  have he : -Real.pi / t *
      (Real.sqrt t * schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0)) ^ 2 / 2 =
      -Real.pi * (schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0)) ^ 2 / 2 := by
    rw [mul_pow, Real.sq_sqrt ht.le]
    field_simp
  rwa [he]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
noncomputable def partitionCell (cell : Ω → ι) (i : ι) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun x => cell x = i)
omit [Fintype ι] in
theorem mem_partitionCell (cell : Ω → ι) (i : ι) (x : Ω) :
    x ∈ partitionCell cell i ↔ cell x = i := by
  classical
  simp [partitionCell]
theorem sum_partitionCell (cell : Ω → ι) (f : Ω → ℝ) :
    (∑ i, ∑ x ∈ partitionCell cell i, f x) = ∑ x, f x := by
  classical
  simp only [partitionCell, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp
theorem card_partitionCell_sum (cell : Ω → ι) :
    (∑ i, ((partitionCell cell i).card : ℝ)) = (Fintype.card Ω : ℝ) := by
  simpa using sum_partitionCell cell (fun _ => 1)
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
theorem exists_large_cell_score {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (cell : Ω → ι) (g : Ω → ℝ) {σ τ L : ℝ} (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (hg : ∀ x, g x ≤ 1) (hscore : σ ≤ 𝔼 x, g x)
    (hbudget : (Fintype.card ι : ℝ) * L / Fintype.card Ω + τ < σ) :
    ∃ i, L ≤ ((partitionCell cell i).card : ℝ) ∧ τ < 𝔼 x ∈ partitionCell cell i, g x := by
  classical
  by_contra! hnone
  have hcell (i : ι) : (∑ x ∈ partitionCell cell i, g x) ≤ L + τ * (partitionCell cell i).card := by
    by_cases hlarge : L ≤ ((partitionCell cell i).card : ℝ)
    · have h := mul_le_mul_of_nonneg_left (hnone i hlarge) (Nat.cast_nonneg (partitionCell cell i).card : (0 : ℝ) ≤ _)
      rw [Finset.card_mul_expect] at h
      nlinarith
    · have hsum : (∑ x ∈ partitionCell cell i, g x) ≤ ((partitionCell cell i).card : ℝ) := by
        calc
          _ ≤ ∑ x ∈ partitionCell cell i, (1 : ℝ) := Finset.sum_le_sum fun x _ => hg x
          _ = _ := by simp
      have hnonneg := mul_nonneg hτ (Nat.cast_nonneg (partitionCell cell i).card : (0 : ℝ) ≤ _)
      linarith
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hcell i)
  rw [sum_partitionCell, Finset.sum_add_distrib, ← Finset.mul_sum, card_partitionCell_sum] at htotal
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hscore' := (le_div_iff₀ hN).mp (show σ ≤ (∑ x, g x) / Fintype.card Ω by
    simpa only [Fintype.expect_eq_sum_div_card] using hscore)
  have hbudget' := mul_lt_mul_of_pos_right hbudget hN
  rw [add_mul, div_mul_cancel₀ _ hN.ne'] at hbudget'
  nlinarith
theorem weighted_score_le_of_close {f b B C ε : ℝ}
    (hf : f ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hclose : dist B C ≤ ε) : (f - b) * B ≤ (f - b) * C + ε := by
  have hf' : |f - b| ≤ 1 := abs_le.mpr ⟨by linarith [hf.1, hb.2], by linarith [hf.2, hb.1]⟩
  have hdiff : (f - b) * (B - C) ≤ ε := by
    calc
      _ ≤ |(f - b) * (B - C)| := le_abs_self _
      _ = |f - b| * |B - C| := abs_mul _ _
      _ ≤ 1 * ε := mul_le_mul hf' (by simpa only [Real.dist_eq] using hclose) (abs_nonneg _) (by norm_num)
      _ = ε := one_mul _
  nlinarith
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
def truncatedProgressionLength (N a q H : ℕ) : ℕ :=
  if a < N then min H ((N - 1 - a) / q + 1) else 0
theorem lt_truncatedProgressionLength_iff {N a q H j : ℕ} (hq : 0 < q) :
    j < truncatedProgressionLength N a q H ↔ j < H ∧ a + q * j < N := by
  by_cases ha : a < N
  · simp only [truncatedProgressionLength, if_pos ha, lt_min_iff]
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hq, Nat.mul_comm j q]
    omega
  · simp only [truncatedProgressionLength, if_neg ha, Nat.not_lt_zero, false_iff,
      not_and]
    omega
def progressionBlockLabel {N : ℕ} (q H : ℕ) (hq : 0 < q) (n : Fin N) :
    Fin q × Fin (N / q / H + 1) :=
  (⟨n.val % q, Nat.mod_lt _ hq⟩,
    ⟨n.val / q / H, Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.div_le_div_right (Nat.le_of_lt n.isLt)))⟩)
def progressionBlockStart {N q H : ℕ} (i : Fin q × Fin (N / q / H + 1)) : ℕ :=
  i.1.val + q * (H * i.2.val)
theorem progressionBlock_reconstruct {N q H : ℕ} (hq : 0 < q) (n : Fin N) :
    progressionBlockStart (progressionBlockLabel q H hq n) + q * (n.val / q % H) =
      n.val := by
  dsimp [progressionBlockStart, progressionBlockLabel]
  calc
    _ = n.val % q + q * (n.val / q % H + H * (n.val / q / H)) := by ring
    _ = n.val := by rw [Nat.mod_add_div, Nat.mod_add_div]
theorem progressionBlockLabel_of_point {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) {j : ℕ} (hj : j < H)
    (hpoint : progressionBlockStart i + q * j < N) :
    progressionBlockLabel q H hq ⟨progressionBlockStart i + q * j, hpoint⟩ = i := by
  apply Prod.ext <;> apply Fin.ext
  · simp [progressionBlockLabel, progressionBlockStart, Nat.add_mod,
      Nat.mod_eq_of_lt i.1.isLt]
  · change (i.1.val + q * (H * i.2.val) + q * j) / q / H = i.2.val
    rw [show i.1.val + q * (H * i.2.val) + q * j =
      i.1.val + q * (H * i.2.val + j) by ring]
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt i.1.isLt, zero_add]
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hH, Nat.div_eq_of_lt hj, zero_add]
theorem progressionBlockLabel_eq_iff {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) (n : Fin N) :
    progressionBlockLabel q H hq n = i ↔
      ∃ j < truncatedProgressionLength N (progressionBlockStart i) q H,
        n.val = progressionBlockStart i + q * j := by
  constructor
  · intro hi
    have heq := progressionBlock_reconstruct (H := H) hq n
    rw [hi] at heq
    exact ⟨n.val / q % H,
      (lt_truncatedProgressionLength_iff hq).mpr
        ⟨Nat.mod_lt _ hH, lt_of_eq_of_lt heq n.isLt⟩,
      heq.symm⟩
  · rintro ⟨j, hj, hn⟩
    have hj' := (lt_truncatedProgressionLength_iff hq).mp hj
    have heq := progressionBlockLabel_of_point hq hH i hj'.1 hj'.2
    have hfin : n = ⟨progressionBlockStart i + q * j, hj'.2⟩ := Fin.ext hn
    rwa [← hfin] at heq
noncomputable def progressionBlockEquiv {N q H : ℕ} (hq : 0 < q) (hH : 0 < H)
    (i : Fin q × Fin (N / q / H + 1)) :
    Fin (truncatedProgressionLength N (progressionBlockStart i) q H) ≃
      ↥(partitionCell (progressionBlockLabel q H hq) i) := by
  let point (j : Fin (truncatedProgressionLength N (progressionBlockStart i) q H)) :
      ↥(partitionCell (progressionBlockLabel q H hq) i) :=
    ⟨⟨progressionBlockStart i + q * j.val,
        ((lt_truncatedProgressionLength_iff hq).mp j.isLt).2⟩,
      (mem_partitionCell _ _ _).mpr
        (progressionBlockLabel_of_point hq hH i
          ((lt_truncatedProgressionLength_iff hq).mp j.isLt).1 _)⟩
  apply Equiv.ofBijective point
  constructor
  · intro j k hjk
    apply Fin.ext
    have heq : progressionBlockStart i + q * j.val =
        progressionBlockStart i + q * k.val := congrArg (fun n => n.val.val) hjk
    exact mul_left_cancel₀ hq.ne' (Nat.add_left_cancel heq)
  · intro n
    obtain ⟨j, hj, hn⟩ := (progressionBlockLabel_eq_iff hq hH i n.val).mp
      ((mem_partitionCell _ _ _).mp n.property)
    exact ⟨⟨j, hj⟩, Subtype.ext (Fin.ext hn.symm)⟩
theorem progressionBlock_label_count (N q H : ℕ) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) ≤ N / H + q := by
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.mul_add, Nat.mul_one]
  apply Nat.add_le_add_right
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm q H, ← Nat.div_div_eq_div_mul]
  exact Nat.mul_div_le _ _
theorem progressionBlock_label_count_mul (N q H : ℕ) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) * H ≤ N + q * H := by
  calc
    _ ≤ (N / H + q) * H := Nat.mul_le_mul_right H (progressionBlock_label_count N q H)
    _ = N / H * H + q * H := Nat.add_mul _ _ _
    _ ≤ N + q * H := Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
theorem progressionBlock_label_count_mul_le_twice {N q H : ℕ} (hfit : q * H ≤ N) :
    Fintype.card (Fin q × Fin (N / q / H + 1)) * H ≤ 2 * N := by
  have h := progressionBlock_label_count_mul N q H
  omega
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
structure FiniteProgressionPartition (N : ℕ) where
  Label : Type
  labelFintype : Fintype Label
  start : Label → ℕ
  step : Label → ℕ
  length : Label → ℕ
  step_pos : ∀ i, 0 < step i
  equiv : (Σ i : Label, Fin (length i)) ≃ Fin N
  equiv_val : ∀ i (j : Fin (length i)), (equiv ⟨i, j⟩).val = start i + step i * j.val
instance {N : ℕ} (P : FiniteProgressionPartition N) : Fintype P.Label := P.labelFintype

namespace FiniteProgressionPartition
variable {N : ℕ} (P : FiniteProgressionPartition N)
def point (i : P.Label) (j : Fin (P.length i)) : Fin N := P.equiv ⟨i, j⟩
@[simp] theorem point_val (i : P.Label) (j : Fin (P.length i)) :
    (P.point i j).val = P.start i + P.step i * j.val := P.equiv_val i j
theorem point_lt (i : P.Label) {j : ℕ} (hj : j < P.length i) :
    P.start i + P.step i * j < N := by
  simpa only [P.point_val] using (P.point i ⟨j, hj⟩).isLt
def cell (n : Fin N) : P.Label := (P.equiv.symm n).1
@[simp] theorem cell_point (i : P.Label) (j : Fin (P.length i)) :
    P.cell (P.point i j) = i := by simp [cell, point]
noncomputable def pointEquiv (i : P.Label) :
    Fin (P.length i) ≃ ↥(partitionCell P.cell i) := by
  let f (j : Fin (P.length i)) : ↥(partitionCell P.cell i) :=
    ⟨P.point i j, (mem_partitionCell P.cell i _).mpr (P.cell_point i j)⟩
  apply Equiv.ofBijective f
  constructor
  · intro j k h
    have he : P.equiv ⟨i, j⟩ = P.equiv ⟨i, k⟩ := congrArg Subtype.val h
    exact sigma_mk_injective (β := fun i : P.Label => Fin (P.length i)) (P.equiv.injective he)
  · intro n
    have hi : P.cell n.val = i := (mem_partitionCell P.cell i n.val).mp n.property
    rcases hx : P.equiv.symm n.val with ⟨k, j⟩
    have hki : k = i := by simpa only [cell, hx] using hi
    subst k
    refine ⟨j, Subtype.ext ?_⟩
    have he := congrArg P.equiv hx
    simpa only [f, point, Equiv.apply_symm_apply] using he.symm
theorem card_cell (i : P.Label) : (partitionCell P.cell i).card = P.length i := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr (P.pointEquiv i)).symm
theorem expect_cell (i : P.Label) (f : ℕ → ℝ) :
    (𝔼 n ∈ partitionCell P.cell i, f n.val) =
      𝔼 j : Fin (P.length i), f (P.start i + P.step i * j.val) := by
  classical
  have he := Fintype.expect_equiv (P.pointEquiv i)
    (fun j => f (P.start i + P.step i * j.val)) (fun n => f n.val.val)
    (fun j => by simp [pointEquiv, point, P.equiv_val])
  have hcoe : (𝔼 n : ↥(partitionCell P.cell i), f n.val.val) =
      𝔼 n ∈ partitionCell P.cell i, f n.val := by
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.card_coe]
    rw [Finset.sum_coe_sort (partitionCell P.cell i) (fun n : Fin N => f n.val)]
  exact hcoe.symm.trans he.symm
def whole (N : ℕ) : FiniteProgressionPartition N where
  Label := Unit
  labelFintype := inferInstance
  start := fun _ => 0
  step := fun _ => 1
  length := fun _ => N
  step_pos := fun _ => by decide
  equiv := {
    toFun := fun x => x.2
    invFun := fun n => ⟨(), n⟩
    left_inv := fun ⟨i, j⟩ => by cases i; rfl
    right_inv := fun _ => rfl }
  equiv_val := fun _ _ => by simp
noncomputable def blocks (N q H : ℕ) (hq : 0 < q) (hH : 0 < H) :
    FiniteProgressionPartition N where
  Label := Fin q × Fin (N / q / H + 1)
  labelFintype := inferInstance
  start := progressionBlockStart
  step := fun _ => q
  length := fun i => truncatedProgressionLength N (progressionBlockStart i) q H
  step_pos := fun _ => hq
  equiv := (Equiv.sigmaCongrRight (fun i => (progressionBlockEquiv hq hH i).trans
    (Equiv.subtypeEquivRight (fun n => mem_partitionCell (progressionBlockLabel q H hq) i n)))).trans
    (Equiv.sigmaFiberEquiv (progressionBlockLabel q H hq))
  equiv_val := fun _ _ => rfl
end FiniteProgressionPartition
end Erdos3
end
section
namespace Erdos3
theorem truncatedProgressionLength_le (N a q H : ℕ) :
    truncatedProgressionLength N a q H ≤ H := by
  unfold truncatedProgressionLength
  split_ifs
  · exact min_le_left _ _
  · exact Nat.zero_le _
namespace FiniteProgressionPartition
variable {N : ℕ} (P : FiniteProgressionPartition N)
noncomputable def restrict (M : ℕ) (hMN : M ≤ N) : FiniteProgressionPartition M := by
  let len (i : P.Label) := truncatedProgressionLength M (P.start i) (P.step i) (P.length i)
  have hlen (i : P.Label) : len i ≤ P.length i := truncatedProgressionLength_le _ _ _ _
  let emb : (Σ i : P.Label, Fin (len i)) → Σ i : P.Label, Fin (P.length i) :=
    Sigma.map id (fun i j => ⟨j.val, j.isLt.trans_le (hlen i)⟩)
  have hemb : Function.Injective emb := by
    apply Function.injective_id.sigma_map
    intro i x y h
    apply Fin.ext
    exact congrArg (fun z : Fin (P.length i) => z.val) h
  let f (x : Σ i : P.Label, Fin (len i)) : Fin M :=
    ⟨P.start x.1 + P.step x.1 * x.2.val,
      ((lt_truncatedProgressionLength_iff (P.step_pos x.1)).mp x.2.isLt).2⟩
  have hrel (x : Σ i : P.Label, Fin (len i)) : (P.equiv (emb x)).val = (f x).val :=
    P.equiv_val x.1 _
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply hemb
      apply P.equiv.injective
      apply Fin.ext
      rw [hrel, hrel, h]
    · intro n
      let y := P.equiv.symm ⟨n.val, n.isLt.trans_le hMN⟩
      have hy : P.start y.1 + P.step y.1 * y.2.val = n.val := by
        rw [← P.equiv_val]
        exact congrArg Fin.val (P.equiv.apply_symm_apply _)
      have hj : y.2.val < len y.1 :=
        (lt_truncatedProgressionLength_iff (P.step_pos y.1)).mpr ⟨y.2.isLt, by rw [hy]; exact n.isLt⟩
      exact ⟨⟨y.1, ⟨y.2.val, hj⟩⟩, Fin.ext hy⟩
  exact {
    Label := P.Label
    labelFintype := P.labelFintype
    start := P.start
    step := P.step
    length := len
    step_pos := P.step_pos
    equiv := Equiv.ofBijective f hf
    equiv_val := fun _ _ => rfl }
theorem restrict_length_le (M : ℕ) (hMN : M ≤ N) (i : P.Label) :
    (P.restrict M hMN).length i ≤ P.length i := truncatedProgressionLength_le _ _ _ _
end FiniteProgressionPartition
end Erdos3
end
section
namespace Erdos3.FiniteProgressionPartition
variable {N : ℕ} (P : FiniteProgressionPartition N)
noncomputable def bind (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i)) :
    FiniteProgressionPartition N where
  Label := Σ i : P.Label, (Q i).Label
  labelFintype := inferInstance
  start := fun x => P.start x.1 + P.step x.1 * (Q x.1).start x.2
  step := fun x => P.step x.1 * (Q x.1).step x.2
  length := fun x => (Q x.1).length x.2
  step_pos := fun x => Nat.mul_pos (P.step_pos x.1) ((Q x.1).step_pos x.2)
  equiv := (Equiv.sigmaAssoc (fun i j => Fin ((Q i).length j))).trans
    ((Equiv.sigmaCongrRight (fun i => (Q i).equiv)).trans P.equiv)
  equiv_val := by
    intro x j
    change (P.equiv ⟨x.1, (Q x.1).equiv ⟨x.2, j⟩⟩).val = _
    rw [P.equiv_val, (Q x.1).equiv_val]
    ring
theorem bind_card (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i)) :
    Fintype.card (P.bind Q).Label = ∑ i : P.Label, Fintype.card (Q i).Label := Fintype.card_sigma
theorem bind_card_mul_le (Q : ∀ i : P.Label, FiniteProgressionPartition (P.length i))
    (H B : ℕ) (hQ : ∀ i, Fintype.card (Q i).Label * H ≤ B) :
    Fintype.card (P.bind Q).Label * H ≤ Fintype.card P.Label * B := by
  classical
  rw [P.bind_card, Finset.sum_mul]
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset P.Label)) => hQ i)
end Erdos3.FiniteProgressionPartition
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
theorem sum_integerInterval_eq_range {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (u v : ℤ) :
    (∑ x ∈ Finset.Ico u v, f x) =
      ∑ n ∈ Finset.range (v - u).toNat, f (u + (n : ℤ)) := by
  symm
  apply Finset.sum_bij (fun (n : ℕ) _ => u + (n : ℤ))
  · intro n hn
    simp only [Finset.mem_range] at hn
    simp only [Finset.mem_Ico]
    omega
  · intro n hn m hm heq
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    refine ⟨(x - u).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro n hn
    rfl
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem finite_support_shift_sum {V : Type*} [AddCommMonoid V]
    (Q T : Finset G) (f : G → V) (s : G)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, f (x - s)) = ∑ x ∈ Q, f x := by
  have hsub : Q.image (fun x => x + s) ⊆ T := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hcover y hy
  calc
    _ = ∑ x ∈ Q.image (fun x => x + s), f (x - s) := by
      symm
      apply Finset.sum_subset hsub
      intro x _ hx
      apply hsupport
      intro hq
      exact hx (Finset.mem_image.mpr ⟨x - s, hq, sub_add_cancel x s⟩)
    _ = ∑ x ∈ Q, f x := by
      rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
      simp
noncomputable def shiftCorrelation (Q : Finset G) (f : G → ℂ) (h : G) : ℂ :=
  ∑ x ∈ Q, f x * star (f (x + h))
theorem finite_support_shift_pair (Q T : Finset G) (f : G → ℂ) (s t : G)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, f (x - s) * star (f (x - t))) = shiftCorrelation Q f (s - t) := by
  have hid (x : G) : x - s + (s - t) = x - t := by abel
  simpa only [shiftCorrelation, hid] using finite_support_shift_sum Q T
    (fun x => f x * star (f (x + (s - t)))) s
    (fun x hx => by rw [hsupport x hx, zero_mul]) hcover
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ x ∈ S, f x‖ ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  have hnorm := norm_sum_le S f
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => ‖f x‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa only [mul_comm] using hcs)
theorem finite_shift_energy (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (∑ x ∈ T, ‖∑ s ∈ S, f (x - s)‖ ^ 2) =
      ∑ s ∈ S, ∑ t ∈ S, (shiftCorrelation Q f (s - t)).re := by
  have heq : (∑ x ∈ T, (∑ s ∈ S, f (x - s)) * star (∑ t ∈ S, f (x - t))) =
      ∑ s ∈ S, ∑ t ∈ S, shiftCorrelation Q f (s - t) := by
    conv_rhs => rw [Finset.sum_comm]
    simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    exact finite_support_shift_pair Q T f t s hsupport (hcover t ht)
  simpa only [Complex.re_sum, mul_star_re_eq_norm_sq] using congrArg Complex.re heq
theorem finite_shift_cauchy (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (S.card : ℝ) ^ 2 * ‖∑ x ∈ Q, f x‖ ^ 2 ≤
      (T.card : ℝ) * ∑ s ∈ S, ∑ t ∈ S, (shiftCorrelation Q f (s - t)).re := by
  have hsum : (∑ x ∈ T, ∑ s ∈ S, f (x - s)) = (S.card : ℂ) * ∑ x ∈ Q, f x := by
    rw [Finset.sum_comm]
    have hshift : ∀ s ∈ S, (∑ x ∈ T, f (x - s)) = ∑ x ∈ Q, f x :=
      fun s hs => finite_support_shift_sum Q T f s hsupport (hcover s hs)
    rw [Finset.sum_congr rfl hshift]
    simp
  have hcs := norm_sum_sq_le_card_mul_sum_norm_sq T (fun x => ∑ s ∈ S, f (x - s))
  rw [hsum, norm_mul, Complex.norm_natCast, mul_pow,
    finite_shift_energy Q T S f hsupport hcover] at hcs
  exact hcs
theorem finite_shift_cauchy_norm (Q T S : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T) :
    (S.card : ℝ) ^ 2 * ‖∑ x ∈ Q, f x‖ ^ 2 ≤
      (T.card : ℝ) * ∑ s ∈ S, ∑ t ∈ S, ‖shiftCorrelation Q f (s - t)‖ := by
  apply (finite_shift_cauchy Q T S f hsupport hcover).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro s _
  exact Finset.sum_le_sum (fun t _ => Complex.re_le_norm _)
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem shiftCorrelation_norm_le (Q : Finset G) (f : G → ℂ)
    (hsupport : ∀ x, x ∉ Q → f x = 0) (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) (h : G) :
    ‖shiftCorrelation Q f h‖ ≤ Q.card := by
  have hall (x : G) : ‖f x‖ ≤ 1 := by
    by_cases hx : x ∈ Q
    · exact hf x hx
    · simp only [hsupport x hx, norm_zero, zero_le_one]
  unfold shiftCorrelation
  calc
    _ ≤ ∑ x ∈ Q, ‖f x * star (f (x + h))‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ Q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_mul, norm_star]
      exact (mul_le_mul (hf x hx) (hall (x + h)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (Q.card : ℝ) := by simp
theorem many_large_shift_pairs (Q T S : Finset G) (f : G → ℂ)
    (hQ : Q.Nonempty) (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T)
    (hT : T.card ≤ 2 * Q.card)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * S.card)
    (hscore : δ * Q.card ≤ ‖∑ x ∈ Q, f x‖) :
    δ ^ 2 * (S.card : ℝ) ^ 2 / 8 ≤
      (((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
        δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖)).card : ℝ) := by
  let good := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
    δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖)
  have hN : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  have hS : S.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hshift
    norm_num at hshift
  have hH : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTR : (T.card : ℝ) ≤ 2 * Q.card := by exact_mod_cast hT
  have hterm (p : G × G) : ‖shiftCorrelation Q f (p.1 - p.2)‖ ≤
      δ ^ 2 * Q.card / 8 +
        (if p.1 ≠ p.2 ∧ δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖
          then (Q.card : ℝ) else 0) +
        (if p.1 = p.2 then (Q.card : ℝ) else 0) := by
    have hbound := shiftCorrelation_norm_le Q f hsupport hf (p.1 - p.2)
    have hnonneg : 0 ≤ δ ^ 2 * Q.card / 8 := by positivity
    by_cases heq : p.1 = p.2
    · simp only [heq, ne_eq, not_true_eq_false, false_and, ite_false, ite_true]
      rw [heq] at hbound
      linarith
    · by_cases hlarge : δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖
      · simp only [heq, ne_eq, not_false_eq_true, hlarge, and_self, ite_true, ite_false]
        linarith
      · simp only [heq, ne_eq, not_false_eq_true, hlarge, and_false, ite_false]
        linarith
  have hgood : (∑ p ∈ S ×ˢ S,
      if p.1 ≠ p.2 ∧ δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖
        then (Q.card : ℝ) else 0) = good.card * (Q.card : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, good]
  have hdiag : (∑ p ∈ S ×ˢ S, if p.1 = p.2 then (Q.card : ℝ) else 0) =
      (S.card : ℝ) * Q.card := by
    rw [Finset.sum_product]
    simp only [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl (fun s hs => by rw [if_pos hs])]
    simp
  have hsum : (∑ s ∈ S, ∑ t ∈ S, ‖shiftCorrelation Q f (s - t)‖) ≤
      (S.card : ℝ) ^ 2 * (δ ^ 2 * Q.card / 8) + good.card * (Q.card : ℝ) + S.card * Q.card := by
    rw [← Finset.sum_product S S (fun p : G × G => ‖shiftCorrelation Q f (p.1 - p.2)‖)]
    apply (Finset.sum_le_sum (fun p (_ : p ∈ S ×ˢ S) => hterm p)).trans_eq
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hgood, hdiag]
    simp only [Finset.sum_const, Finset.card_product, Nat.cast_mul, nsmul_eq_mul]
    ring
  have hupper := (finite_shift_cauchy_norm Q T S f hsupport hcover).trans
    (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  have hupper' := hupper.trans (mul_le_mul_of_nonneg_right hTR
    (show 0 ≤ (S.card : ℝ) ^ 2 * (δ ^ 2 * Q.card / 8) + good.card * (Q.card : ℝ) +
      S.card * Q.card by positivity))
  have hlower := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hδ.le hN.le) hscore 2) (sq_nonneg (S.card : ℝ))
  have hcombined := hlower.trans hupper'
  have hshift' := mul_le_mul_of_nonneg_right hshift
    (mul_nonneg hH.le (sq_nonneg (Q.card : ℝ)))
  change δ ^ 2 * (S.card : ℝ) ^ 2 / 8 ≤ (good.card : ℝ)
  by_contra hnone
  have hsmall := mul_lt_mul_of_pos_right (lt_of_not_ge hnone) (sq_pos_of_pos hN)
  have hpos : 0 < (S.card : ℝ) * (Q.card : ℝ) ^ 2 := mul_pos hH (sq_pos_of_pos hN)
  nlinarith
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
theorem card_pairs_le_card_differences_mul (S : Finset G) (A : Finset (G × G))
    (hA : A ⊆ S ×ˢ S) :
    A.card ≤ (A.image (fun p => p.1 - p.2)).card * S.card := by
  let f (p : G × G) := (p.1 - p.2, p.2)
  have hf : Function.Injective f := by
    intro p q heq
    have hdiff := congrArg Prod.fst heq
    have hsecond := congrArg Prod.snd heq
    change p.1 - p.2 = q.1 - q.2 at hdiff
    change p.2 = q.2 at hsecond
    apply Prod.ext
    · rw [hsecond] at hdiff
      have := congrArg (fun x : G => x + q.2) hdiff
      simpa only [sub_add_cancel] using this
    · exact hsecond
  have hsub : A.image f ⊆ (A.image (fun p => p.1 - p.2)) ×ˢ S := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨q, hq, rfl⟩, (Finset.mem_product.mp (hA hq)).2⟩
  calc
    _ = (A.image f).card := (Finset.card_image_of_injective A hf).symm
    _ ≤ ((A.image (fun p => p.1 - p.2)) ×ˢ S).card := Finset.card_le_card hsub
    _ = _ := Finset.card_product _ _
theorem many_large_shift_differences (Q T S : Finset G) (f : G → ℂ)
    (hQ : Q.Nonempty) (hsupport : ∀ x, x ∉ Q → f x = 0)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1)
    (hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T)
    (hT : T.card ≤ 2 * Q.card)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * S.card)
    (hscore : δ * Q.card ≤ ‖∑ x ∈ Q, f x‖) :
    ∃ D : Finset G, δ ^ 2 * S.card / 8 ≤ (D.card : ℝ) ∧
      ∀ h ∈ D, h ≠ 0 ∧ (∃ s ∈ S, ∃ t ∈ S, h = s - t) ∧
        δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f h‖ := by
  let good := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧
    δ ^ 2 * Q.card / 8 ≤ ‖shiftCorrelation Q f (p.1 - p.2)‖)
  let D := good.image (fun p => p.1 - p.2)
  have hS : S.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hshift
    norm_num at hshift
  have hH : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hpairs : δ ^ 2 * (S.card : ℝ) ^ 2 / 8 ≤ (good.card : ℝ) :=
    many_large_shift_pairs Q T S f hQ hsupport hf hcover hT hδ hshift hscore
  have hcount : (good.card : ℝ) ≤ (D.card : ℝ) * S.card := by
    exact_mod_cast card_pairs_le_card_differences_mul S good (Finset.filter_subset _ _)
  refine ⟨D, ?_, ?_⟩
  · apply (mul_le_mul_iff_left₀ hH).mp
    calc
      _ = δ ^ 2 * (S.card : ℝ) ^ 2 / 8 := by ring
      _ ≤ (D.card : ℝ) * S.card := hpairs.trans hcount
  · intro h hh
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hpS, hpne, hpbound⟩ := Finset.mem_filter.mp hp
    obtain ⟨hps, hpt⟩ := Finset.mem_product.mp hpS
    exact ⟨sub_ne_zero.mpr hpne, ⟨p.1, hps, p.2, hpt, rfl⟩, hpbound⟩
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
theorem many_large_interval_shifts (f : ℤ → ℂ) {N H : ℕ}
    (hN : 0 < N) (hH : H ≤ N)
    (hsupport : ∀ x, x ∉ Finset.Ico (0 : ℤ) (N : ℤ) → f x = 0)
    (hf : ∀ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), ‖f x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * H)
    (hscore : δ * N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), f x‖) :
    ∃ D : Finset ℤ, δ ^ 2 * H / 8 ≤ (D.card : ℝ) ∧
      ∀ h ∈ D, h ≠ 0 ∧ |h| < (H : ℤ) ∧
        δ ^ 2 * N / 8 ≤ ‖shiftCorrelation (Finset.Ico (0 : ℤ) (N : ℤ)) f h‖ := by
  let Q := Finset.Ico (0 : ℤ) (N : ℤ)
  let S := Finset.Ico (0 : ℤ) (H : ℤ)
  let T := Finset.Ico (0 : ℤ) ((N + H : ℕ) : ℤ)
  have hQ : Q.Nonempty := Finset.nonempty_Ico.mpr (by exact_mod_cast hN)
  have hcover : ∀ s ∈ S, ∀ x ∈ Q, x + s ∈ T := by
    intro s hs x hx
    simp only [S, Q, T, Finset.mem_Ico, Nat.cast_add] at *
    omega
  have hT : T.card ≤ 2 * Q.card := by
    simp only [T, Q, Int.card_Ico, sub_zero, Int.toNat_natCast]
    omega
  obtain ⟨D, hD, hgood⟩ := many_large_shift_differences Q T S f hQ hsupport hf hcover hT
    hδ (by simpa only [S, Int.card_Ico, sub_zero, Int.toNat_natCast] using hshift)
    (by simpa only [Q, Int.card_Ico, sub_zero, Int.toNat_natCast] using hscore)
  refine ⟨D, ?_, ?_⟩
  · simpa only [S, Int.card_Ico, sub_zero, Int.toNat_natCast] using hD
  · intro h hh
    obtain ⟨hne, ⟨s, hs, t, ht, rfl⟩, hcorr⟩ := hgood h hh
    refine ⟨hne, ?_, ?_⟩
    · simp only [S, Finset.mem_Ico] at hs ht
      rw [abs_lt]
      omega
    · simpa only [Q, Int.card_Ico, sub_zero, Int.toNat_natCast] using hcorr
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
def weylNextBudget (k B K : ℕ) : ℕ :=
  2 * K + 32 * B ^ 2 + 128 * B ^ 2 * K +
    65536 * 2 ^ k * B ^ 4 * K ^ 3 +
    128 * (k + 1) * B ^ 2 * K ^ 2 + 98304 * 2 ^ k * B ^ 4 * K ^ 3
theorem weylNextBudget_bounds (k B K : ℕ) :
    2 * K ≤ weylNextBudget k B K ∧
    32 * B ^ 2 ≤ weylNextBudget k B K ∧
    128 * B ^ 2 * K ≤ weylNextBudget k B K ∧
    65536 * 2 ^ k * B ^ 4 * K ^ 3 ≤ weylNextBudget k B K ∧
    128 * (k + 1) * B ^ 2 * K ^ 2 ≤ weylNextBudget k B K ∧
    98304 * 2 ^ k * B ^ 4 * K ^ 3 ≤ weylNextBudget k B K := by
  unfold weylNextBudget
  omega
def weylBudget : ℕ → ℕ → ℕ
  | 0, B => B
  | j + 1, B => weylNextBudget (j + 1) B (weylBudget j (8 * B ^ 2))
theorem weylBudget_pos (j : ℕ) {B : ℕ} (hB : 0 < B) : 0 < weylBudget j B := by
  cases j with
  | zero => exact hB
  | succ j =>
    have hb : 0 < 32 * B ^ 2 := by positivity
    exact lt_of_lt_of_le hb (weylNextBudget_bounds _ _ _).2.1
end Erdos3
end
section
namespace Erdos3
open Polynomial
open scoped BigOperators
noncomputable def weylBudgetPolynomial : ℕ → Polynomial ℕ
  | 0 => X
  | j + 1 =>
    let R := (weylBudgetPolynomial j).comp (C 8 * X ^ 2)
    C 2 * R + C 32 * X ^ 2 + C 128 * X ^ 2 * R +
      C (65536 * 2 ^ (j + 1)) * X ^ 4 * R ^ 3 +
      C (128 * (j + 2)) * X ^ 2 * R ^ 2 + C (98304 * 2 ^ (j + 1)) * X ^ 4 * R ^ 3
theorem weylBudgetPolynomial_eval (j B : ℕ) :
    (weylBudgetPolynomial j).eval B = weylBudget j B := by
  induction j generalizing B with
  | zero => simp only [weylBudgetPolynomial, eval_X, weylBudget]
  | succ j ih =>
    simp only [weylBudgetPolynomial, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      eval_comp, ih, weylBudget, weylNextBudget]
theorem natPolynomial_eval_le_one_mul_pow (P : Polynomial ℕ) {B : ℕ} (hB : 1 ≤ B) :
    P.eval B ≤ P.eval 1 * B ^ P.natDegree := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (pow_le_pow_right' hB (by simpa only [Finset.mem_range,
    Nat.lt_succ_iff] using hi))
theorem weylBudget_polynomial_bound (j : ℕ) :
    ∃ A d : ℕ, 0 < A ∧ 0 < d ∧ ∀ B : ℕ, 1 ≤ B → weylBudget j B ≤ A * B ^ d := by
  let P := weylBudgetPolynomial j
  refine ⟨P.eval 1, P.natDegree + 1, ?_, by omega, ?_⟩
  · change 0 < (weylBudgetPolynomial j).eval 1
    rw [weylBudgetPolynomial_eval]
    exact weylBudget_pos j (by decide)
  · intro B hB
    rw [← weylBudgetPolynomial_eval]
    exact (natPolynomial_eval_le_one_mul_pow P hB).trans
      (Nat.mul_le_mul_left _ (pow_le_pow_right' hB (by omega)))
end Erdos3
end
section
namespace Erdos3
def weylShiftDenom (B K : ℕ) : ℕ := 128 * B ^ 2 * K
noncomputable def weylShiftDensity (B K : ℕ) : ℝ := 1 / (32 * (B : ℝ) ^ 2 * K)
noncomputable def weylShiftError (k N K : ℕ) : ℝ := (2 : ℝ) ^ k * K / (N : ℝ) ^ k
theorem weylShiftDenom_pos {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    0 < weylShiftDenom B K := by unfold weylShiftDenom; positivity
theorem weylShiftDensity_pos {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    0 < weylShiftDensity B K := by unfold weylShiftDensity; positivity
theorem weylShiftDensity_le_one {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    weylShiftDensity B K ≤ 1 := by
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold weylShiftDensity
  apply (div_le_one (by positivity : 0 < 32 * (B : ℝ) ^ 2 * K)).mpr
  have hsq : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hBR
  nlinarith only [mul_le_mul hsq hKR (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg (B : ℝ))]
theorem weylShiftDensity_mul_denom {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    weylShiftDensity B K * weylShiftDenom B K = 4 := by
  unfold weylShiftDensity weylShiftDenom
  push_cast
  have hb : (B : ℝ) ≠ 0 := by positivity
  have hk : (K : ℝ) ≠ 0 := by positivity
  field_simp
  ring
theorem weylShiftDensity_card_bound {N B K : ℕ} (hB : 0 < B) (hK : 0 < K)
    (hN : 2 ≤ N) :
    (K : ℝ) * (weylShiftDensity B K * N) ≤ (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) / 8 := by
  have hb : (B : ℝ) ≠ 0 := by positivity
  have hk : (K : ℝ) ≠ 0 := by positivity
  have hn : (N : ℝ) ≤ 4 * (N / 2 : ℕ) := by exact_mod_cast (show N ≤ 4 * (N / 2) by omega)
  have hleft : (K : ℝ) * (weylShiftDensity B K * N) = (N : ℝ) / (32 * (B : ℝ) ^ 2) := by
    unfold weylShiftDensity
    field_simp
  have hright : (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) / 8 =
      (4 * (N / 2 : ℕ) : ℝ) / (32 * (B : ℝ) ^ 2) := by field_simp; ring
  rw [hleft, hright]
  exact div_le_div_of_nonneg_right hn (by positivity)
theorem weylShiftError_small {k N B K : ℕ} (hk : 0 < k) (hB : 0 < B)
    (hK : 0 < K) (hN : 0 < N)
    (hlarge : 65536 * 2 ^ k * B ^ 4 * K ^ 3 ≤ N) :
    16 * ((weylShiftDenom B K : ℝ) * weylShiftError k N K) ≤ weylShiftDensity B K := by
  have hBR : (B : ℝ) ≠ 0 := by positivity
  have hKR : (K : ℝ) ≠ 0 := by positivity
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpower : (N : ℝ) ≤ (N : ℝ) ^ k := le_self_pow₀ hNR hk.ne'
  have hl : (65536 : ℝ) * 2 ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3 ≤ (N : ℝ) ^ k :=
    (by exact_mod_cast hlarge : (65536 : ℝ) * 2 ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3 ≤ N).trans hpower
  unfold weylShiftDensity
  apply (le_div_iff₀ (by positivity : 0 < 32 * (B : ℝ) ^ 2 * K)).mpr
  have hid : 16 * ((weylShiftDenom B K : ℝ) * weylShiftError k N K) *
      (32 * (B : ℝ) ^ 2 * K) =
      (65536 * (2 : ℝ) ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3) / (N : ℝ) ^ k := by
    unfold weylShiftDenom weylShiftError
    push_cast
    ring
  rw [hid]
  exact (div_le_one (by positivity : 0 < (N : ℝ) ^ k)).mpr hl
theorem weylShiftError_of_half_length {k N M K : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hhalf : N ≤ 2 * M) :
    (K : ℝ) / (M : ℝ) ^ k ≤ weylShiftError k N K := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hhalf
  have hp := pow_le_pow_left₀ hNR.le hh k
  rw [mul_pow] at hp
  unfold weylShiftError
  apply (div_le_div_iff₀ (by positivity : 0 < (M : ℝ) ^ k) (by positivity : 0 < (N : ℝ) ^ k)).mpr
  have hm := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) K)
  nlinarith only [hm]
theorem weylShiftError_output (k N B K : ℕ) :
    24 * weylShiftDenom B K * weylShiftError k N K / (weylShiftDensity B K * N) =
      (98304 * (2 : ℝ) ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3) / (N : ℝ) ^ (k + 1) := by
  unfold weylShiftDenom weylShiftError weylShiftDensity
  push_cast
  rw [pow_succ]
  field_simp
  ring
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
theorem norm_linear_interval_sum (u v : ℤ) (a b : ℝ) :
    ‖∑ x ∈ Finset.Ico u v,
      character (((x : ℝ) * a + b : ℝ) : CircleFourier.Circle)‖ =
      ‖geometricCharacterSum (v - u).toNat (a : CircleFourier.Circle)‖ := by
  rw [sum_integerInterval_eq_range]
  have heq (n : ℕ) :
      character ((((u + (n : ℤ) : ℤ) : ℝ) * a + b : ℝ) : CircleFourier.Circle) =
        character (((u : ℝ) * a + b : ℝ) : CircleFourier.Circle) *
          character (n • (a : CircleFourier.Circle)) := by
    have hr : ((u + (n : ℤ) : ℤ) : ℝ) * a + b = (u : ℝ) * a + b + n • a := by
      simp only [Int.cast_add, Int.cast_natCast, nsmul_eq_mul]
      ring
    rw [hr, AddCircle.coe_add, AddCircle.coe_nsmul, character_add]
  simp_rw [heq]
  rw [← Finset.mul_sum, norm_mul, norm_character, one_mul]
  rfl
theorem linear_interval_inverse (u v : ℤ) (a b : ℝ) {S : ℝ} (hS : 0 < S)
    (hlarge : S ≤ ‖∑ x ∈ Finset.Ico u v,
      character (((x : ℝ) * a + b : ℝ) : CircleFourier.Circle)‖) :
    integerDistance (a : CircleFourier.Circle) ≤ 1 / (2 * S) := by
  rw [norm_linear_interval_sum] at hlarge
  have h := two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one
    (v - u).toNat (a : CircleFourier.Circle)
  have hmul := mul_le_mul_of_nonneg_left hlarge
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (integerDistance_nonneg (a : CircleFourier.Circle)))
  apply (le_div_iff₀ (by positivity : 0 < 2 * S)).mpr
  nlinarith only [h, hmul]
theorem polynomial_linear_eval (P : Polynomial ℝ) (hP : P.natDegree ≤ 1) (x : ℝ) :
    P.eval x = x * P.coeff 1 + P.coeff 0 := by
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hP]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring
theorem linear_polynomial_interval_inverse (P : Polynomial ℝ) (hP : P.natDegree ≤ 1)
    (u v : ℤ) {S : ℝ} (hS : 0 < S)
    (hlarge : S ≤ ‖∑ x ∈ Finset.Ico u v,
      character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    integerDistance (P.coeff 1 : CircleFourier.Circle) ≤ 1 / (2 * S) := by
  simp_rw [polynomial_linear_eval P hP] at hlarge
  exact linear_interval_inverse u v (P.coeff 1) (P.coeff 0) hS hlarge
end Erdos3
end
section
namespace Erdos3
open Polynomial
open scoped NNReal
theorem affine_comp_top_coeff (P : Polynomial ℝ) {k : ℕ} (hP : P.natDegree ≤ k)
    (a q : ℝ) (hq : q ≠ 0) :
    (P.comp (C q * X + C a)).coeff k = P.coeff k * q ^ k := by
  have hdeg : (P.comp (C q * X + C a)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_linear hq, mul_one]
  by_cases heq : P.natDegree = k
  · have hc := coeff_comp_degree_mul_degree (p := P) (q := C q * X + C a)
      (by rw [natDegree_linear hq]; decide)
    rw [natDegree_linear hq, mul_one, leadingCoeff_linear hq, heq] at hc
    simpa only [Polynomial.leadingCoeff, heq] using hc
  · have hlt : P.natDegree < k := lt_of_le_of_ne hP heq
    rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ hlt),
      coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
noncomputable def affinePhaseRemainder (P : Polynomial ℝ) (k : ℕ) (a q : ℝ) :
    Polynomial ℝ := (P.comp (C q * X + C a)).erase k
theorem affinePhaseRemainder_degree (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (a q : ℝ) (hq : q ≠ 0) :
    (affinePhaseRemainder P (k + 1) a q).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases heq : n = k + 1
  · simp [affinePhaseRemainder, heq]
  · rw [affinePhaseRemainder, erase_ne _ heq]
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_comp, natDegree_linear hq, mul_one]
    omega
theorem affinePhaseRemainder_eval (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k) (a q x : ℝ) (hq : q ≠ 0) :
    P.eval (a + q * x) = (affinePhaseRemainder P k a q).eval x +
      (P.coeff k * q ^ k) * x ^ k := by
  have heq := congrArg (fun Q : Polynomial ℝ => Q.eval x)
    (monomial_add_erase (P.comp (C q * X + C a)) k)
  rw [eval_add, eval_monomial, affine_comp_top_coeff P hP a q hq] at heq
  simpa only [affinePhaseRemainder, eval_comp, eval_add, eval_mul, eval_C, eval_X,
    add_comm (q * x) a, add_comm] using heq.symm
theorem affinePhaseRemainder_error (P : Polynomial ℝ) {k H : ℕ}
    (hP : P.natDegree ≤ k) (a q : ℝ) (hq : q ≠ 0) (m : ℤ) {τ : ℝ}
    (hτ : 0 ≤ τ) (happrox : |P.coeff k * q ^ k - m| ≤ τ)
    {j : ℕ} (hj : j < H) :
    |P.eval (a + q * j) -
      ((affinePhaseRemainder P k a q).eval (j : ℝ) + ((m * (j : ℤ) ^ k : ℤ) : ℝ))| ≤
      τ * (H : ℝ) ^ k := by
  have hjR : (j : ℝ) ≤ H := by exact_mod_cast hj.le
  calc
    _ = |(P.coeff k * q ^ k - m) * (j : ℝ) ^ k| := by
      rw [affinePhaseRemainder_eval P hP a q j hq]
      push_cast
      congr 1
      ring
    _ = |P.coeff k * q ^ k - m| * (j : ℝ) ^ k := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j) k)]
    _ ≤ τ * (H : ℝ) ^ k :=
      mul_le_mul happrox (pow_le_pow_left₀ (Nat.cast_nonneg _) hjR k)
        (pow_nonneg (Nat.cast_nonneg _) _) hτ
end Erdos3
end
section
namespace Erdos3
open Polynomial
noncomputable def polynomialShiftDifference (P : Polynomial ℝ) (h : ℝ) : Polynomial ℝ :=
  P - P.comp (X + C h)
theorem polynomialShiftDifference_eval (P : Polynomial ℝ) (h x : ℝ) :
    (polynomialShiftDifference P h).eval x = P.eval x - P.eval (x + h) := by
  simp only [polynomialShiftDifference, eval_sub, eval_comp, eval_add, eval_X, eval_C]
theorem polynomialShiftDifference_degree (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (h : ℝ) :
    (polynomialShiftDifference P h).natDegree ≤ k := by
  have htop : (P.comp (X + C h)).coeff (k + 1) = P.coeff (k + 1) := by
    simpa only [C_1, one_mul, one_pow, mul_one] using
      affine_comp_top_coeff P hP h 1 one_ne_zero
  have hdeg : (P.comp (X + C h)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [polynomialShiftDifference, coeff_sub]
  by_cases heq : n = k + 1
  · rw [heq, htop, sub_self]
  · have hlt : P.natDegree < n := by omega
    rw [coeff_eq_zero_of_natDegree_lt hlt,
      coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt), sub_self]
theorem affine_shift_next_coeff (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (h : ℝ) :
    (P.comp (X + C h)).coeff k = P.coeff k + (k + 1 : ℝ) * h * P.coeff (k + 1) := by
  have hD : (hasseDeriv k P).natDegree ≤ 1 := by
    apply (natDegree_hasseDeriv_le P k).trans
    omega
  rw [← taylor_apply, taylor_coeff]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hD]
  simp only [eval_add, eval_mul, eval_C, eval_X, hasseDeriv_coeff, zero_add,
    Nat.choose_self, Nat.cast_one, one_mul]
  rw [Nat.add_comm 1 k, Nat.choose_succ_self_right]
  push_cast
  ring
theorem polynomialShiftDifference_top_coeff (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k + 1) (h : ℝ) :
    (polynomialShiftDifference P h).coeff k = -(k + 1 : ℝ) * h * P.coeff (k + 1) := by
  rw [polynomialShiftDifference, coeff_sub, affine_shift_next_coeff P hP h]
  ring
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
noncomputable def intervalPolynomialPhase (N : ℕ) (P : Polynomial ℝ) (x : ℤ) : ℂ :=
  if x ∈ Finset.Ico (0 : ℤ) (N : ℤ) then character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle) else 0
theorem intervalPolynomialPhase_support (N : ℕ) (P : Polynomial ℝ) (x : ℤ)
    (hx : x ∉ Finset.Ico (0 : ℤ) (N : ℤ)) : intervalPolynomialPhase N P x = 0 := by
  simp only [intervalPolynomialPhase, if_neg hx]
theorem intervalPolynomialPhase_norm_le (N : ℕ) (P : Polynomial ℝ) (x : ℤ) :
    ‖intervalPolynomialPhase N P x‖ ≤ 1 := by
  unfold intervalPolynomialPhase
  split_ifs <;> simp only [norm_character, norm_zero, le_refl, zero_le_one]
theorem intervalPolynomialPhase_sum (N : ℕ) (P : Polynomial ℝ) :
    (∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), intervalPolynomialPhase N P x) =
      ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle) := by
  apply Finset.sum_congr rfl
  intro x hx
  simp only [intervalPolynomialPhase, if_pos hx]
theorem integerInterval_overlap (N : ℕ) (h : ℤ) :
    (Finset.Ico (0 : ℤ) (N : ℤ)).filter (fun x => x + h ∈ Finset.Ico (0 : ℤ) (N : ℤ)) =
      Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_Ico, max_le_iff, lt_min_iff]
  omega
theorem intervalPolynomialPhase_correlation (N : ℕ) (P : Polynomial ℝ) (h : ℤ) :
    shiftCorrelation (Finset.Ico (0 : ℤ) (N : ℤ)) (intervalPolynomialPhase N P) h =
      ∑ x ∈ Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h)),
        character (((polynomialShiftDifference P (h : ℝ)).eval (x : ℝ) : ℝ) : CircleFourier.Circle) := by
  rw [← integerInterval_overlap, Finset.sum_filter]
  unfold shiftCorrelation
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxh : x + h ∈ Finset.Ico (0 : ℤ) (N : ℤ)
  · simp only [intervalPolynomialPhase, if_pos hx, if_pos hxh,
      polynomialShiftDifference_eval, Int.cast_add]
    rw [AddCircle.coe_sub, sub_eq_add_neg, character_add, character_neg]
  · simp only [intervalPolynomialPhase, if_pos hx, if_neg hxh,
      star_zero, mul_zero]
theorem integerInterval_overlap_card_lower (N H : ℕ) (h : ℤ)
    (hh : |h| < (H : ℤ)) :
    N - H ≤ (Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card := by
  simp only [Int.card_Ico]
  have hbounds := abs_lt.mp hh
  omega
theorem many_polynomial_weyl_shifts (P : Polynomial ℝ) {k N H : ℕ}
    (hP : P.natDegree ≤ k + 1) (hN : 0 < N) (hH : H ≤ N)
    {δ : ℝ} (hδ : 0 < δ) (hshift : 8 ≤ δ ^ 2 * H)
    (hscore : δ * N ≤ ‖∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ),
      character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    ∃ D : Finset ℤ, δ ^ 2 * H / 8 ≤ (D.card : ℝ) ∧
      ∀ h ∈ D, h ≠ 0 ∧ |h| < (H : ℤ) ∧
        ∃ R : Polynomial ℝ, R.natDegree ≤ k ∧
          R.coeff k = -(k + 1 : ℝ) * (h : ℝ) * P.coeff (k + 1) ∧
          N - H ≤ (Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card ∧
          δ ^ 2 * N / 8 ≤ ‖∑ x ∈ Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h)),
            character ((R.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖ := by
  obtain ⟨D, hD, hgood⟩ := many_large_interval_shifts (intervalPolynomialPhase N P)
    hN hH (intervalPolynomialPhase_support N P)
    (fun x _ => intervalPolynomialPhase_norm_le N P x) hδ hshift
    (by rwa [intervalPolynomialPhase_sum])
  refine ⟨D, hD, ?_⟩
  intro h hh
  obtain ⟨hne, hbound, hcorr⟩ := hgood h hh
  refine ⟨hne, hbound, polynomialShiftDifference P (h : ℝ),
    polynomialShiftDifference_degree P hP (h : ℝ),
    polynomialShiftDifference_top_coeff P hP (h : ℝ),
    integerInterval_overlap_card_lower N H h hbound, ?_⟩
  rwa [intervalPolynomialPhase_correlation] at hcorr
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open Polynomial CircleFourier
theorem polynomial_translate_degree (P : Polynomial ℝ) (u : ℝ) :
    (P.comp (X + C u)).natDegree = P.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]
theorem polynomial_translate_top_coeff (P : Polynomial ℝ) {k : ℕ}
    (hP : P.natDegree ≤ k) (u : ℝ) :
    (P.comp (X + C u)).coeff k = P.coeff k := by
  simpa only [C_1, one_mul, one_pow, mul_one] using affine_comp_top_coeff P hP u 1 one_ne_zero
theorem polynomial_interval_sum_translate (P : Polynomial ℝ) (u v : ℤ) :
    (∑ x ∈ Finset.Ico u v, character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)) =
      ∑ x ∈ Finset.Ico (0 : ℤ) ((v - u).toNat : ℤ),
        character (((P.comp (X + C (u : ℝ))).eval (x : ℝ) : ℝ) : CircleFourier.Circle) := by
  rw [sum_integerInterval_eq_range, sum_integerInterval_eq_range]
  simp only [sub_zero, Int.toNat_natCast, zero_add]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Int.cast_add, Int.cast_natCast, eval_comp, eval_add, eval_X, eval_C]
  rw [add_comm (n : ℝ) (u : ℝ)]
theorem integerInterval_overlap_card_le (N : ℕ) (h : ℤ) :
    (Finset.Ico (max 0 (-h)) (min (N : ℤ) ((N : ℤ) - h))).card ≤ N := by
  rw [← integerInterval_overlap]
  have hh := Finset.card_filter_le (Finset.Ico (0 : ℤ) (N : ℤ))
    (fun x => x + h ∈ Finset.Ico (0 : ℤ) (N : ℤ))
  simpa only [Int.card_Ico, sub_zero, Int.toNat_natCast] using hh
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
noncomputable def polynomialExponentialSum (P : Polynomial ℝ) (N : ℕ) : ℂ :=
  ∑ x ∈ Finset.Ico (0 : ℤ) (N : ℤ), character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)
def LeadingWeylBound (k B K : ℕ) : Prop :=
  ∀ (P : Polynomial ℝ), P.natDegree ≤ k → ∀ N : ℕ, 0 < N → K ≤ N →
    (N : ℝ) / B ≤ ‖polynomialExponentialSum P N‖ →
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ p : ℤ,
      |(q : ℝ) * P.coeff k - p| ≤ (K : ℝ) / (N : ℝ) ^ k
theorem leadingWeylBound_one {B : ℕ} (hB : 1 ≤ B) : LeadingWeylBound 1 B B := by
  intro P hP N hN hBN hscore
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := linear_polynomial_interval_inverse P hP 0 N (div_pos hNR hBR) hscore
  rw [integerDistance_coe] at h
  refine ⟨1, by decide, hB, round (P.coeff 1), ?_⟩
  simp only [Nat.cast_one, one_mul, pow_one]
  calc
    _ ≤ 1 / (2 * ((N : ℝ) / B)) := h
    _ = (B : ℝ) / (2 * N) := by field_simp
    _ ≤ (B : ℝ) / N := div_le_div_of_nonneg_left hBR.le hNR (by linarith)
theorem LeadingWeylBound.on_integer_interval {k B K : ℕ} (hbound : LeadingWeylBound k B K)
    (P : Polynomial ℝ) (hP : P.natDegree ≤ k) (u v : ℤ)
    (hM : 0 < (v - u).toNat) (hKM : K ≤ (v - u).toNat)
    (hscore : ((v - u).toNat : ℝ) / B ≤
      ‖∑ x ∈ Finset.Ico u v, character ((P.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ p : ℤ,
      |(q : ℝ) * P.coeff k - p| ≤ (K : ℝ) / ((v - u).toNat : ℝ) ^ k := by
  rw [polynomial_interval_sum_translate] at hscore
  obtain ⟨q, hq, hqK, p, hp⟩ := hbound (P.comp (Polynomial.X + Polynomial.C (u : ℝ)))
    (by rwa [polynomial_translate_degree]) (v - u).toNat hM hKM hscore
  rw [polynomial_translate_top_coeff P hP] at hp
  exact ⟨q, hq, hqK, p, hp⟩
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
open CircleFourier
theorem LeadingWeylBound.step {k B K : ℕ} (hk : 0 < k) (hB : 2 ≤ B) (hK : 0 < K)
    (ih : LeadingWeylBound k (8 * B ^ 2) K) :
    LeadingWeylBound (k + 1) B (weylNextBudget k B K) := by
  classical
  intro P hP N hN hbudget hscore
  obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₅, hb₆⟩ := weylNextBudget_bounds k B K
  have h₂K := hb₁.trans hbudget
  have h₃₂ := hb₂.trans hbudget
  have hQbound := hb₃.trans hbudget
  have hsmallbound := hb₄.trans hbudget
  have hBpos : 0 < B := by omega
  have hBsq : 0 < B ^ 2 := pow_pos hBpos 2
  have hN₂ : 2 ≤ N := by omega
  have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr hBpos
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : 0 < 1 / (B : ℝ) := one_div_pos.mpr hBR
  have hshift : 8 ≤ (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) := by
    have hh : 8 * B ^ 2 ≤ N / 2 := by omega
    have hhR : (8 : ℝ) * (B : ℝ) ^ 2 ≤ (N / 2 : ℕ) := by exact_mod_cast hh
    calc
      8 ≤ (N / 2 : ℕ) / (B : ℝ) ^ 2 := (le_div_iff₀ (by positivity)).mpr hhR
      _ = (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) := by field_simp
  have hscore' : (1 / (B : ℝ)) * N ≤ ‖polynomialExponentialSum P N‖ := by
    have hid : (1 / (B : ℝ)) * N = (N : ℝ) / B := by ring
    rwa [hid]
  obtain ⟨D, hDsize, hDgood⟩ := many_polynomial_weyl_shifts P hP hN (Nat.div_le_self N 2)
    hδ hshift hscore'
  let α : ℝ := -(k + 1 : ℝ) * P.coeff (k + 1)
  have hchoice : ∀ h : ℤ, ∃ (q : ℕ) (p : ℤ), (0 < q ∧ q ≤ K) ∧
      (h ∈ D → |(q : ℝ) * ((h : ℝ) * α) - p| ≤ weylShiftError k N K) := by
    intro h
    by_cases hh : h ∈ D
    · obtain ⟨hne, hshort, R, hR, hcoeff, hlength, hlarge⟩ := hDgood h hh
      let u := max 0 (-h)
      let v := min (N : ℤ) ((N : ℤ) - h)
      let M := (v - u).toNat
      have hML : N - N / 2 ≤ M := by
        simpa only [Int.card_Ico] using hlength
      have hKM : K ≤ M := by omega
      have hM : 0 < M := lt_of_lt_of_le hK hKM
      have hMN : M ≤ N := by
        simpa only [Int.card_Ico] using integerInterval_overlap_card_le N h
      have hMbias : (M : ℝ) / (8 * B ^ 2 : ℕ) ≤
          ‖∑ x ∈ Finset.Ico u v, character ((R.eval (x : ℝ) : ℝ) : CircleFourier.Circle)‖ := by
        calc
          _ ≤ (N : ℝ) / (8 * B ^ 2 : ℕ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hMN) (by positivity)
          _ = (1 / (B : ℝ)) ^ 2 * N / 8 := by push_cast; field_simp
          _ ≤ _ := hlarge
      obtain ⟨q, hq, hqK, p, hp⟩ := ih.on_integer_interval R hR u v hM hKM hMbias
      refine ⟨q, p, ⟨hq, hqK⟩, fun _ => ?_⟩
      have hid : R.coeff k = (h : ℝ) * α := by rw [hcoeff]; dsimp [α]; ring
      rw [hid] at hp
      exact hp.trans (weylShiftError_of_half_length hM hN (by omega))
    · exact ⟨1, 0, ⟨by decide, hK⟩, fun hd => (hh hd).elim⟩
  choose q p hq hp using hchoice
  have hsmall := weylShiftError_small hk hBpos hK hN hsmallbound
  have hρ := weylShiftDensity_pos hBpos hK
  have hρone := weylShiftDensity_le_one hBpos hK
  have hρQ := weylShiftDensity_mul_denom hBpos hK
  have hρN : 4 ≤ weylShiftDensity B K * N := by
    rw [← hρQ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hQbound) hρ.le
  obtain ⟨r, hr, hrQK, m, hm⟩ := varying_denominator_multiples_approximation D q p
    hN hK (weylShiftDenom_pos hBpos hK) hρ
    (by unfold weylShiftError; positivity) hρQ.ge hρN hsmall
    (by linarith only [hsmall, hρone])
    ((weylShiftDensity_card_bound hBpos hK hN₂).trans hDsize)
    (fun h hh => (hDgood h hh).2.1.le.trans (by exact_mod_cast Nat.div_le_self N 2))
    (fun h _ => hq h) hp
  refine ⟨(k + 1) * r, Nat.mul_pos (by omega) hr, ?_, -m, ?_⟩
  · calc
      (k + 1) * r ≤ (k + 1) * (weylShiftDenom B K * K) := Nat.mul_le_mul_left _ hrQK
      _ = 128 * (k + 1) * B ^ 2 * K ^ 2 := by unfold weylShiftDenom; ring
      _ ≤ _ := hb₅
  · have hid : (((k + 1) * r : ℕ) : ℝ) * P.coeff (k + 1) - ((-m : ℤ) : ℝ) =
        -((r : ℝ) * α - m) := by dsimp [α]; push_cast; ring
    rw [hid, abs_neg]
    apply hm.trans
    rw [weylShiftError_output]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hb₆
end Erdos3
end
section
namespace Erdos3
theorem leadingWeylBound_all_degrees (j : ℕ) {B : ℕ} (hB : 2 ≤ B) :
    LeadingWeylBound (j + 1) B (weylBudget j B) := by
  induction j generalizing B with
  | zero => exact leadingWeylBound_one (by omega)
  | succ j ih =>
    have hB' : 2 ≤ 8 * B ^ 2 := by
      have : 0 < B ^ 2 := pow_pos (by omega) 2
      omega
    exact LeadingWeylBound.step (by omega) hB (weylBudget_pos j (by omega)) (ih hB')
theorem polynomial_weyl_inverse (j : ℕ) (P : Polynomial ℝ) {B N : ℕ}
    (hB : 2 ≤ B) (hP : P.natDegree ≤ j + 1) (hN : 0 < N)
    (hsize : weylBudget j B ≤ N)
    (hscore : (N : ℝ) / B ≤ ‖polynomialExponentialSum P N‖) :
    ∃ q : ℕ, 0 < q ∧ q ≤ weylBudget j B ∧ ∃ p : ℤ,
      |(q : ℝ) * P.coeff (j + 1) - p| ≤ (weylBudget j B : ℝ) / (N : ℝ) ^ (j + 1) :=
  leadingWeylBound_all_degrees j hB P hP N hN hsize hscore
end Erdos3
end
section
namespace Erdos3
theorem exists_reciprocal_bias_integer {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    ∃ B : ℕ, 2 ≤ B ∧ (B : ℝ) ≤ 3 / δ ∧ 1 ≤ δ * B := by
  let B := ⌈2 / δ⌉₊
  have hlo : 2 / δ ≤ (B : ℝ) := Nat.le_ceil _
  have hhi : (B : ℝ) < 2 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have htwo : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  refine ⟨B, by exact_mod_cast htwo.trans hlo, ?_, ?_⟩
  · have hb := mul_lt_mul_of_pos_right hhi hδ
    have hid : (2 / δ + 1) * δ = 2 + δ := by field_simp
    rw [hid] at hb
    apply (le_div_iff₀ hδ).mpr
    linarith
  · have hb := (div_le_iff₀ hδ).mp hlo
    nlinarith only [hb]
theorem polynomial_weyl_inverse_power_bound (j : ℕ) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧
      ∀ (P : Polynomial ℝ) (N : ℕ) (δ : ℝ),
        P.natDegree ≤ j + 1 → 0 < N → 0 < δ → δ ≤ 1 →
        (C : ℝ) ≤ δ ^ d * N →
        δ * N ≤ ‖polynomialExponentialSum P N‖ →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C / δ ^ d ∧ ∃ p : ℤ,
          |(q : ℝ) * P.coeff (j + 1) - p| ≤ C / (δ ^ d * (N : ℝ) ^ (j + 1)) := by
  obtain ⟨A, d, hA, hd, hbudget⟩ := weylBudget_polynomial_bound j
  refine ⟨A * 3 ^ d, d, by positivity, hd, ?_⟩
  intro P N δ hP hN hδ hδone hsize hscore
  obtain ⟨B, hB, hBupper, hBlower⟩ := exists_reciprocal_bias_integer hδ hδone
  have hBR : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδd : 0 < δ ^ d := pow_pos hδ d
  have hbudgetR : (weylBudget j B : ℝ) ≤ (A * 3 ^ d : ℕ) / δ ^ d := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg B : (0 : ℝ) ≤ B) hBupper d
    have hbp : (weylBudget j B : ℝ) ≤ (A : ℝ) * (B : ℝ) ^ d := by
      exact_mod_cast hbudget B (by omega)
    apply hbp.trans
    have hm := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) A)
    simpa only [div_pow, mul_div_assoc, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hm
  have hsizeB : weylBudget j B ≤ N := by
    have hs : ((A * 3 ^ d : ℕ) : ℝ) / δ ^ d ≤ N := (div_le_iff₀ hδd).mpr (by nlinarith only [hsize])
    exact_mod_cast hbudgetR.trans hs
  have hscoreB : (N : ℝ) / B ≤ ‖polynomialExponentialSum P N‖ := by
    apply le_trans _ hscore
    apply (div_le_iff₀ hBR).mpr
    have hm := mul_le_mul_of_nonneg_right hBlower hNR.le
    nlinarith only [hm]
  obtain ⟨q, hq, hqbound, p, hp⟩ := polynomial_weyl_inverse j P hB hP hN hsizeB hscoreB
  refine ⟨q, hq, (Nat.cast_le.mpr hqbound).trans hbudgetR, p, hp.trans ?_⟩
  calc
    (weylBudget j B : ℝ) / (N : ℝ) ^ (j + 1) ≤
        (((A * 3 ^ d : ℕ) : ℝ) / δ ^ d) / (N : ℝ) ^ (j + 1) :=
      div_le_div_of_nonneg_right hbudgetR (by positivity)
    _ = _ := by rw [div_div]
end Erdos3
end
section
namespace Erdos3
open Polynomial CircleFourier
def PolynomialIntervalPowerBound (k C d : ℕ) : Prop :=
      ∀ (P : Polynomial ℝ) (u v : ℤ) (δ : ℝ),
        P.natDegree ≤ k → 0 < (v - u).toNat → 0 < δ → δ ≤ 1 →
        (C : ℝ) ≤ δ ^ d * (v - u).toNat →
        δ * (v - u).toNat ≤
          ‖∑ n ∈ Finset.Ico u v, character ((P.eval (n : ℝ) : ℝ) : CircleFourier.Circle)‖ →
        ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C / δ ^ d ∧ ∃ p : ℤ,
          |(q : ℝ) * P.coeff k - p| ≤ C / (δ ^ d * ((v - u).toNat : ℝ) ^ k)
theorem polynomial_weyl_inverse_power_interval (j : ℕ) :
    ∃ C d : ℕ, 0 < C ∧ 0 < d ∧ PolynomialIntervalPowerBound (j + 1) C d := by
  obtain ⟨C, d, hC, hd, hW⟩ := polynomial_weyl_inverse_power_bound j
  refine ⟨C, d, hC, hd, ?_⟩
  intro P u v δ hP hN hδ hδone hsize hscore
  rw [polynomial_interval_sum_translate] at hscore
  obtain ⟨q, hq, hqbound, p, hp⟩ := hW (P.comp (X + Polynomial.C (u : ℝ)))
    (v - u).toNat δ (by rwa [polynomial_translate_degree]) hN hδ hδone hsize hscore
  rw [polynomial_translate_top_coeff P hP] at hp
  exact ⟨q, hq, hqbound, p, hp⟩
end Erdos3
end
section
namespace Erdos3
open Polynomial CircleFourier
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem PolynomialIntervalPowerBound.monomial_character_mean {k C d : ℕ}
    (hW : PolynomialIntervalPowerBound k C d) (α ξ : E) (N : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hsize : (C : ℝ) ≤ δ ^ d * (2 * N + 1))
    (hscore : δ ≤ ‖monomialCharacterMean k α N ξ‖) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C / δ ^ d ∧ ∃ p : ℤ,
      |(q : ℝ) * inner ℝ ξ α - p| ≤ C / (δ ^ d * (2 * (N : ℝ) + 1) ^ k) := by
  let P : Polynomial ℝ := Polynomial.C (inner ℝ ξ α) * X ^ k
  have hP : P.natDegree ≤ k := natDegree_C_mul_X_pow_le _ _
  have hlength : (((N : ℤ) + 1 - -(N : ℤ)).toNat) = 2 * N + 1 := by omega
  have hset : Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1) = Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hcard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [← hset, Int.card_Ico, hlength]
  have hsum : (∑ n ∈ Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1), character ((P.eval (n : ℝ) : ℝ) : CircleFourier.Circle)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), euclideanCharacter ξ ((n : ℝ) ^ k • α) := by
    rw [hset]
    apply Finset.sum_congr rfl
    intro n _
    simp only [P, eval_mul, eval_C, eval_pow, eval_X, euclideanCharacter, inner_smul_right]
    rw [mul_comm (inner ℝ ξ α)]
  have hscore' : δ * ((N : ℤ) + 1 - -(N : ℤ)).toNat ≤
      ‖∑ n ∈ Finset.Ico (-(N : ℤ)) ((N : ℤ) + 1), character ((P.eval (n : ℝ) : ℝ) : CircleFourier.Circle)‖ := by
    rw [monomialCharacterMean, norm_div, Complex.norm_natCast, hcard] at hscore
    rw [hsum, hlength]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (2 * N + 1 : ℕ))).mp hscore
  obtain ⟨q, hq, hqbound, p, hp⟩ := hW P (-(N : ℤ)) ((N : ℤ) + 1) δ hP
    (by rw [hlength]; omega) hδ hδone (by simpa only [hlength, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] using hsize) hscore'
  refine ⟨q, hq, hqbound, p, ?_⟩
  simpa only [P, coeff_C_mul_X_pow, ite_true, hlength, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one] using hp
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem PolynomialIntervalPowerBound.short_dual_vector {k C d : ℕ}
    (hW : PolynomialIntervalPowerBound k C d)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (α : E) (N : ℕ)
    (hsize : (C : ℝ) * (8 * normalizedLatticeGaussian Λ t 0) ^ d ≤ 2 * N + 1)
    (hsmall : latticeGaussianMean Λ t k α N < 1 / 2) :
    ∃ ξ : E, ξ ∈ euclideanDualLattice Λ ∧ ξ ≠ 0 ∧
      ‖ξ‖ ≤ Real.sqrt t * schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ∧
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ C * (8 * normalizedLatticeGaussian Λ t 0) ^ d ∧
        ∃ p : ℤ, |(q : ℝ) * inner ℝ ξ α - p| ≤
          C * (8 * normalizedLatticeGaussian Λ t 0) ^ d / (2 * (N : ℝ) + 1) ^ k := by
  obtain ⟨ξ, hξΛ, hξ, hnorm, hscore⟩ :=
    exists_logarithmically_short_dual_correlation Λ ht k α N hsmall
  have hA := normalizedLatticeGaussian_origin_ge_one Λ ht
  let B := 8 * normalizedLatticeGaussian Λ t 0
  have hB : 0 < B := by dsimp [B]; linarith
  have hBone : 1 ≤ B := by dsimp [B]; linarith
  have hδone : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hBone
  have hsize' : (C : ℝ) ≤ (B⁻¹) ^ d * (2 * N + 1) := by
    rw [inv_pow, inv_mul_eq_div]
    exact (le_div_iff₀ (pow_pos hB d)).mpr hsize
  obtain ⟨q, hq, hqbound, p, hp⟩ := hW.monomial_character_mean α ξ N (inv_pos.mpr hB) hδone
    hsize' hscore.le
  refine ⟨ξ, hξΛ, hξ, hnorm, q, hq, ?_, p, ?_⟩
  · simpa only [B, inv_pow, div_inv_eq_mul] using hqbound
  · simpa only [B, div_mul_eq_div_div, inv_pow, div_inv_eq_mul] using hp
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem integerDistance_le_abs_sub_integer (x : ℝ) (p : ℤ) :
    CircleFourier.integerDistance (x : CircleFourier.Circle) ≤ |x - p| := by
  rw [CircleFourier.integerDistance_coe]
  exact round_le x p
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem primitiveNormal_dilation_identity (α ξ ζ : E) (m p : ℤ) (q j : ℕ)
    (hξ : ξ = (m : ℝ) • ζ) :
    inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) -
        (((q : ℤ) * m) ^ j * p : ℤ) =
      ((((q : ℤ) * m : ℤ) : ℝ) ^ j) * ((q : ℝ) * inner ℝ ξ α - p) := by
  rw [hξ, inner_smul_right, real_inner_smul_left, pow_succ]
  push_cast
  ring
theorem primitiveNormal_dilation_error (α ξ ζ : E) (m p : ℤ) (q j : ℕ)
    (hξ : ξ = (m : ℝ) • ζ) {η : ℝ}
    (happrox : |(q : ℝ) * inner ℝ ξ α - p| ≤ η) :
    CircleFourier.integerDistance
        ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : CircleFourier.Circle) ≤
      |(((q : ℤ) * m : ℤ) : ℝ)| ^ j * η := by
  calc
    _ ≤ |inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) -
        (((q : ℤ) * m) ^ j * p : ℤ)| := integerDistance_le_abs_sub_integer _ _
    _ = |(((q : ℤ) * m : ℤ) : ℝ)| ^ j * |(q : ℝ) * inner ℝ ξ α - p| := by
      rw [primitiveNormal_dilation_identity α ξ ζ m p q j hξ, abs_mul, abs_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left happrox (pow_nonneg (abs_nonneg _) _)
variable [FiniteDimensional ℝ E]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem dualLattice_sqrt_temperature_le (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ζ : E) (hζ : ζ ≠ 0) (hζdual : ζ ∈ euclideanDualLattice Λ)
    {t : ℝ} (ht : 0 < t) :
    Real.sqrt t ≤ ‖ζ‖ * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0) := by
  have h := latticeGaussianMass_mul_scaled_norm_ge (euclideanDualLattice Λ)
    ζ hζdual hζ (inv_pos.mpr ht)
  rw [← normalizedLatticeGaussian_zero_eq_dual Λ ht, Real.sqrt_inv] at h
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hmul := mul_le_mul_of_nonneg_left h hs.le
  have hid : Real.sqrt t *
      (Real.sqrt t⁻¹ * ‖ζ‖ * normalizedLatticeGaussian Λ t 0) =
      ‖ζ‖ * normalizedLatticeGaussian Λ t 0 := by
    rw [Real.sqrt_inv]
    field_simp
  rw [Real.sqrt_inv] at hid
  rw [hid] at hmul
  have hh := mul_le_mul_of_nonneg_left hmul (Real.exp_pos Real.pi).le
  have he : Real.exp Real.pi * Real.exp (-Real.pi) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = Real.exp Real.pi * (Real.sqrt t * Real.exp (-Real.pi)) := by rw [mul_left_comm, he, mul_one]
    _ ≤ Real.exp Real.pi * (‖ζ‖ * normalizedLatticeGaussian Λ t 0) := hh
    _ = _ := by ring
theorem exists_temperature_bounded_primitive_normal
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (ξ : E) (hξ : ξ ≠ 0) (hξdual : ξ ∈ euclideanDualLattice Λ)
    {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L) (hnorm : ‖ξ‖ ≤ Real.sqrt t * L) :
    ∃ (m : ℤ) (ζ w : E), m ≠ 0 ∧ ξ = (m : ℝ) • ζ ∧ ζ ≠ 0 ∧
      ‖ζ‖ ≤ Real.sqrt t * L ∧ ζ ∈ euclideanDualLattice Λ ∧
      w ∈ Λ ∧ inner ℝ ζ w = 1 ∧
      Real.sqrt t ≤ ‖ζ‖ * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0) ∧
      |(m : ℝ)| ≤ L * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0) := by
  obtain ⟨m, ζ, w, hm, hsplit, hζ, hζnorm, hint, hwΛ, hw⟩ :=
    exists_primitive_lattice_normal Λ (IsZLattice.span_top (K := ℝ)) ξ hξ
      ((mem_euclideanDualLattice Λ ξ).mp hξdual)
  have hζdual := (mem_euclideanDualLattice Λ ζ).mpr hint
  have hs := dualLattice_sqrt_temperature_le Λ ζ hζ hζdual ht
  refine ⟨m, ζ, w, hm, hsplit, hζ, hζnorm.trans hnorm, hζdual, hwΛ, hw, hs, ?_⟩
  have hbound : |(m : ℝ)| * ‖ζ‖ ≤
      (L * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0)) * ‖ζ‖ := by
    calc
      |(m : ℝ)| * ‖ζ‖ = ‖ξ‖ := by rw [hsplit, norm_smul, Real.norm_eq_abs]
      _ ≤ Real.sqrt t * L := hnorm
      _ ≤ (‖ζ‖ * (Real.exp Real.pi * normalizedLatticeGaussian Λ t 0)) * L :=
        mul_le_mul_of_nonneg_right hs hL
      _ = _ := by ring
  nlinarith [norm_pos_iff.mpr hζ]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem hasSum_geometric_natAbs {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℤ => r ^ n.natAbs) ((1 - r)⁻¹ + r * (1 - r)⁻¹) := by
  have h := hasSum_geometric_of_lt_one hr hr1
  apply HasSum.of_nat_of_neg_add_one
  · simpa using h
  · convert! h.mul_left r using 1
    funext n
    have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by
      rw [Int.natAbs_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega]
      rfl
    rw [hn, pow_succ, mul_comm]
theorem integer_geometric_sum_bound {t : ℝ} (ht : 0 < t) :
    (∑' n : ℤ, (Real.exp (-1 / t)) ^ n.natAbs) ≤ 1 + 2 * t := by
  let r := Real.exp (-1 / t)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ht)
  rw [(hasSum_geometric_natAbs hr.le hr1).tsum_eq]
  have hs : 0 < 1 - r := by linarith
  have he : r * Real.exp (1 / t) = 1 := by
    dsimp [r]
    rw [← Real.exp_add, show -1 / t + 1 / t = 0 by ring, Real.exp_zero]
  have hlin : t * r + r ≤ t := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / t)) (mul_pos ht hr).le
    have hl : t * r * (1 / t + 1) = t * r + r := by field_simp; ring
    have hu : t * r * Real.exp (1 / t) = t := by rw [mul_assoc, he, mul_one]
    rwa [hl, hu] at h
  have hid : (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) := by ring
  rw [hid]
  apply (div_le_iff₀ hs).mpr
  nlinarith
theorem integer_gaussian_le_geometric (n : ℤ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-Real.pi / t * (n : ℝ) ^ 2) ≤ (Real.exp (-1 / t)) ^ n.natAbs := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
    exact_mod_cast (show n.natAbs ≤ n.natAbs ^ 2 by simpa only [pow_two] using Nat.le_mul_self n.natAbs)
  have habs : (n.natAbs : ℝ) = |(n : ℝ)| := by simp
  rw [habs, sq_abs] at hn
  have hpi : |(n : ℝ)| ≤ Real.pi * (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ Real.pi - 1 by linarith [Real.pi_gt_three]) (sq_nonneg (n : ℝ))]
  have hmul := mul_le_mul_of_nonneg_right hpi (inv_nonneg.mpr ht.le)
  rw [habs]
  simp only [div_eq_mul_inv] at hmul ⊢
  nlinarith
theorem integer_gaussian_sum_bound {t : ℝ} (ht : 0 < t) (s : Finset ℤ) :
    (∑ n ∈ s, Real.exp (-Real.pi / t * (n : ℝ) ^ 2)) ≤ 1 + 2 * t := by
  have hr0 : 0 ≤ Real.exp (-1 / t) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1 / t) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ht)
  calc
    _ ≤ ∑ n ∈ s, (Real.exp (-1 / t)) ^ n.natAbs :=
      Finset.sum_le_sum fun n _ => integer_gaussian_le_geometric n ht
    _ ≤ ∑' n : ℤ, (Real.exp (-1 / t)) ^ n.natAbs :=
      (hasSum_geometric_natAbs hr0 hr1).summable.sum_le_tsum s (fun n _ => by positivity)
    _ ≤ _ := integer_geometric_sum_bound ht
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem finite_product_mass_bound {ι κ : Type*} [Fintype ι]
    (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) {B : ℝ}
    (hB : ∀ s : Finset κ, ∑ x ∈ s, f x ≤ B) (s : Finset (ι → κ)) :
    (∑ z ∈ s, ∏ i, f (z i)) ≤ B ^ Fintype.card ι := by
  classical
  let T := s.biUnion (fun z => Finset.univ.image z)
  have hsub : s ⊆ Fintype.piFinset (fun _ : ι => T) := by
    intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  calc
    _ ≤ ∑ z ∈ Fintype.piFinset (fun _ : ι => T), ∏ i, f (z i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => Finset.prod_nonneg fun i _ => hf (z i))
    _ = (∑ x ∈ T, f x) ^ Fintype.card ι := by
      rw [Finset.sum_prod_piFinset]
      simp only [Finset.prod_const, Finset.card_univ]
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hf x) (hB T) _
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable (ι : Type*) [Fintype ι]
theorem standardLatticeGaussian_mass_bound {t : ℝ} (ht : 0 < t) :
    latticeGaussianMass (standardEuclideanLattice ι) t⁻¹ 0 ≤ (1 + 2 * t) ^ Fintype.card ι := by
  classical
  have hpoint (z : ι → ℤ) :
      Real.exp (-Real.pi * t⁻¹ * ‖(0 : EuclideanSpace ℝ ι) -
          (standardEuclideanEquiv ι z : EuclideanSpace ℝ ι)‖ ^ 2) =
        ∏ i, Real.exp (-Real.pi / t * (z i : ℝ) ^ 2) := by
    change Real.exp (-Real.pi * t⁻¹ * ‖(0 : EuclideanSpace ℝ ι) -
      (standardEuclideanPoint ι z : EuclideanSpace ℝ ι)‖ ^ 2) = _
    rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    simp only [standardEuclideanPoint_apply, div_eq_mul_inv]
  unfold latticeGaussianMass
  rw [← (standardEuclideanEquiv ι).tsum_eq]
  simp_rw [hpoint]
  apply Real.tsum_le_of_sum_le
  · intro z
    exact Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  · intro s
    exact finite_product_mass_bound (fun n : ℤ => Real.exp (-Real.pi / t * (n : ℝ) ^ 2))
      (fun _ => (Real.exp_pos _).le) (integer_gaussian_sum_bound ht) s
theorem standardLatticeGaussian_origin_bound {t : ℝ} (ht : 0 < t) :
    normalizedLatticeGaussian (standardEuclideanLattice ι) t 0 ≤ (1 + 2 * t) ^ Fintype.card ι := by
  rw [normalizedLatticeGaussian_zero_eq_dual _ ht, standardEuclideanLattice_self_dual]
  exact standardLatticeGaussian_mass_bound ι ht
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem exists_positive_monomial_index (Λ : Submodule ℤ E) (α : E) (k N : ℕ)
    (n : ℤ) (hn : n ≠ 0) (hnN : |n| ≤ (N : ℤ))
    (m : E) (hm : m ∈ Λ) {R : ℝ} (happrox : ‖(n : ℝ) ^ k • α - m‖ < R) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ v ∈ Λ, ‖(q : ℝ) ^ k • α - v‖ < R := by
  by_cases hsign : 0 ≤ n
  · let q := n.toNat
    have hqZ : (q : ℤ) = n := Int.toNat_of_nonneg hsign
    have hqR : (q : ℝ) = (n : ℝ) := by exact_mod_cast hqZ
    refine ⟨q, by omega, ?_, m, hm, ?_⟩
    · rw [abs_of_nonneg hsign] at hnN
      omega
    · simpa only [hqR] using happrox
  · let q := (-n).toNat
    have hqZ : (q : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have hqR : (q : ℝ) = -(n : ℝ) := by exact_mod_cast hqZ
    have hv : (-1 : ℝ) ^ k • m ∈ Λ := by
      have h := Λ.smul_mem ((-1 : ℤ) ^ k) hm
      simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one] using h
    refine ⟨q, by omega, ?_, (-1 : ℝ) ^ k • m, hv, ?_⟩
    · rw [abs_of_neg (by omega)] at hnN
      omega
    · rw [hqR, neg_eq_neg_one_mul, mul_pow, mul_smul, ← smul_sub, norm_smul]
      simpa only [norm_pow, norm_neg, norm_one, one_pow, one_mul] using happrox
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem polynomial_partition_exponent_step (k p w d : ℕ) :
    (p * (d + 1) ^ (2 * k)) * ((k + 3) * w * (d + 1) ^ 2 + 1) ≤
      (p * ((k + 3) * w + 1)) * (d + 1) ^ (2 * (k + 1)) := by
  have hd : 1 ≤ (d + 1) ^ 2 := one_le_pow₀ (by omega)
  have hfactor : (k + 3) * w * (d + 1) ^ 2 + 1 ≤
      ((k + 3) * w + 1) * (d + 1) ^ 2 := by nlinarith
  have h := Nat.mul_le_mul_left (p * (d + 1) ^ (2 * k)) hfactor
  have hid : (p * (d + 1) ^ (2 * k)) * (((k + 3) * w + 1) * (d + 1) ^ 2) =
      (p * ((k + 3) * w + 1)) * (d + 1) ^ (2 * (k + 1)) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    ring
  rwa [hid] at h
theorem polynomial_partition_error_step (k : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {H T : ℕ} (hH : 0 < H) (hHT : H ≤ T) :
    L / T + (k : ℝ) * L / H ≤ ((k + 1 : ℕ) : ℝ) * L / H := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hHTR : (H : ℝ) ≤ T := by exact_mod_cast hHT
  have h := div_le_div_of_nonneg_left hL hHR hHTR
  calc
    _ ≤ L / H + (k : ℝ) * L / H := add_le_add h le_rfl
    _ = _ := by push_cast; ring
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem exists_schmidt_shorter_interval {K : ℝ} (hK : 0 < K) (N : ℕ)
    (hN : 2 * K ≤ N) :
    ∃ H : ℕ, 0 < H ∧ K * H ≤ N ∧ (N : ℝ) ≤ 2 * K * H := by
  let H := ⌊(N : ℝ) / K⌋₊
  have hquot : 2 ≤ (N : ℝ) / K := (le_div_iff₀ hK).mpr (by nlinarith)
  have hH : 1 ≤ H := (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
  have hupper : K * (H : ℝ) ≤ N := by
    have h := Nat.floor_le (show 0 ≤ (N : ℝ) / K by positivity)
    simpa only [mul_comm] using (le_div_iff₀ hK).mp h
  have hlower : (N : ℝ) < K * ((H : ℝ) + 1) := by
    exact (div_lt_iff₀ hK).mp (Nat.lt_floor_add_one ((N : ℝ) / K)) |>.trans_eq (by ring)
  refine ⟨H, by omega, hupper, ?_⟩
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  nlinarith
theorem schmidt_monomial_interval_budget (j : ℕ) {H N Q B S ε : ℝ}
    (hH : 0 ≤ H) (hN : 0 < N) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hHQ : H * Q ≤ N) (hHBS : H * B * S ≤ ε * N) :
    H ^ (j + 1) * Q ^ j * (B / N ^ (j + 1)) * S ≤ ε := by
  have hp := pow_le_pow_left₀ (mul_nonneg hH hQ) hHQ j
  have hmul := mul_le_mul hp hHBS (by positivity : 0 ≤ H * B * S)
    (pow_nonneg hN.le j)
  have hid : H ^ (j + 1) * Q ^ j * (B / N ^ (j + 1)) * S =
      ((H * Q) ^ j * (H * B * S)) / N ^ (j + 1) := by
    rw [mul_pow, pow_succ H]
    ring
  rw [hid]
  apply (div_le_iff₀ (pow_pos hN _)).mpr
  calc
    _ ≤ N ^ j * (ε * N) := hmul
    _ = ε * N ^ (j + 1) := by rw [pow_succ]; ring
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
noncomputable def schmidtStepFactor (C e d : ℕ) (A : ℝ) : ℝ :=
  1 + (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) *
    (schmidtRadiusFactor d A + (d : ℝ) + 1)
theorem schmidtStepFactor_bounds (C e d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    1 ≤ schmidtStepFactor C e d A ∧
    (C : ℝ) * (8 * A) ^ e ≤ schmidtStepFactor C e d A ∧
    (C : ℝ) * (8 * A) ^ e * (schmidtRadiusFactor d A * (Real.exp Real.pi * A)) ≤
      schmidtStepFactor C e d A ∧
    (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) ≤
      ((d : ℝ) + 1)⁻¹ * schmidtStepFactor C e d A := by
  have hA0 : 0 ≤ A := by linarith
  have hB : 0 ≤ (C : ℝ) * (8 * A) ^ e := by positivity
  have hL : 1 ≤ schmidtRadiusFactor d A := by
    unfold schmidtRadiusFactor
    nlinarith [Real.log_nonneg hA, Nat.cast_nonneg (α := ℝ) d]
  have hS : 1 ≤ Real.exp Real.pi * A := by
    have he : 1 ≤ Real.exp Real.pi := by linarith [Real.add_one_le_exp Real.pi, Real.pi_pos]
    nlinarith
  have hR : 0 < (d : ℝ) + 1 := by positivity
  have hBS : 0 ≤ (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) := by positivity
  have hQ : (C : ℝ) * (8 * A) ^ e * (schmidtRadiusFactor d A * (Real.exp Real.pi * A)) ≤
      schmidtStepFactor C e d A := by
    unfold schmidtStepFactor
    nlinarith [mul_nonneg hBS hR.le]
  refine ⟨?_, ?_, hQ, ?_⟩
  · unfold schmidtStepFactor
    have : 0 ≤ schmidtRadiusFactor d A + (d : ℝ) + 1 := by linarith
    nlinarith [mul_nonneg hBS this]
  · calc
      _ ≤ (C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A) := le_mul_of_one_le_right hB hS
      _ ≤ ((C : ℝ) * (8 * A) ^ e * (Real.exp Real.pi * A)) * schmidtRadiusFactor d A :=
        le_mul_of_one_le_right hBS hL
      _ ≤ schmidtStepFactor C e d A := by nlinarith [hQ]
  · rw [inv_mul_eq_div]
    apply (le_div_iff₀ hR).mpr
    unfold schmidtStepFactor
    nlinarith [mul_nonneg hBS (by linarith : 0 ≤ schmidtRadiusFactor d A)]
theorem schmidt_step_epsilon_bounds (d : ℕ) :
    0 < ((d : ℝ) + 1)⁻¹ ∧ ((d : ℝ) + 1)⁻¹ ≤ 1 := by
  have hd : (1 : ℝ) ≤ (d : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  exact ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ hd⟩
theorem schmidt_step_epsilon_budget {r d : ℕ} (hr : r ≤ d) :
    (r : ℝ) * ((d : ℝ) + 1)⁻¹ ≤ 1 := by
  rw [← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < (d : ℝ) + 1)).mpr
  have hr' : (r : ℝ) ≤ d := by exact_mod_cast hr
  linarith
end Erdos3
end
section
namespace Erdos3
theorem schmidtRadiusFactor_mono {d D : ℕ} {A U : ℝ} (hd : d ≤ D)
    (hA : 0 < A) (hAU : A ≤ U) :
    schmidtRadiusFactor d A ≤ schmidtRadiusFactor D U := by
  have hlog := Real.log_le_log hA hAU
  have hd' : (d : ℝ) ≤ D := by exact_mod_cast hd
  unfold schmidtRadiusFactor
  linarith
theorem schmidtStepFactor_mono (C e : ℕ) {d D : ℕ} {A U : ℝ} (hd : d ≤ D)
    (hA : 1 ≤ A) (hAU : A ≤ U) :
    schmidtStepFactor C e d A ≤ schmidtStepFactor C e D U := by
  have hA0 : 0 ≤ A := by linarith
  have hU0 : 0 ≤ U := hA0.trans hAU
  have hL0 := (schmidtRadiusFactor_pos d hA).le
  have hL := schmidtRadiusFactor_mono hd (by linarith : 0 < A) hAU
  have hd' : (d : ℝ) ≤ D := by exact_mod_cast hd
  have hB := pow_le_pow_left₀ (by positivity : 0 ≤ 8 * A)
    (by linarith : 8 * A ≤ 8 * U) e
  have hC := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg C : (0 : ℝ) ≤ C)
  have hS := mul_le_mul_of_nonneg_left hAU (Real.exp_pos Real.pi).le
  have hBS := mul_le_mul hC hS (by positivity) (by positivity)
  have hlast : schmidtRadiusFactor d A + (d : ℝ) + 1 ≤
      schmidtRadiusFactor D U + (D : ℝ) + 1 := by linarith
  unfold schmidtStepFactor
  exact add_le_add_right (mul_le_mul hBS hlast (by positivity) (by positivity)) 1
end Erdos3
end
section
namespace Erdos3
noncomputable def schmidtMassMultiplier (d : ℕ) (A : ℝ) : ℝ :=
  Real.exp 10 * ((d : ℝ) + Real.log A + 1) ^ 2
noncomputable def schmidtMassCeiling (d : ℕ) (A : ℝ) : ℝ :=
  A * (schmidtMassMultiplier d A) ^ d
theorem schmidtMassMultiplier_ge_one (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    1 ≤ schmidtMassMultiplier d A := by
  have hZ : 1 ≤ (d : ℝ) + Real.log A + 1 := by
    have := Real.log_nonneg hA
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hsq : 1 ≤ ((d : ℝ) + Real.log A + 1) ^ 2 := one_le_pow₀ hZ
  have he : 1 ≤ Real.exp (10 : ℝ) := by linarith [Real.add_one_le_exp (10 : ℝ)]
  change 1 ≤ Real.exp 10 * ((d : ℝ) + Real.log A + 1) ^ 2
  nlinarith
theorem schmidtMassCeiling_ge (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    A ≤ schmidtMassCeiling d A :=
  le_mul_of_one_le_right (by linarith) (one_le_pow₀ (schmidtMassMultiplier_ge_one d hA))
theorem schmidtMassBudget_closes (d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    Real.exp 1 * schmidtRadiusFactor d (schmidtMassCeiling d A) ≤
      schmidtMassMultiplier d A := by
  let Z := (d : ℝ) + Real.log A + 1
  have hApos : 0 < A := by linarith
  have hZ : 1 ≤ Z := by
    dsimp [Z]
    have := Real.log_nonneg hA
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hZpos : 0 < Z := by linarith
  have hDZ : (d : ℝ) ≤ Z := by dsimp [Z]; linarith [Real.log_nonneg hA]
  have hZsq : Z ≤ Z ^ 2 := by nlinarith
  have hDsq : (d : ℝ) ≤ Z ^ 2 := hDZ.trans hZsq
  have hDlog : (d : ℝ) * Real.log Z ≤ Z ^ 2 := by
    have h := mul_le_mul hDZ (Real.log_le_self hZpos.le) (Real.log_nonneg hZ) hZpos.le
    nlinarith
  have hMpos : 0 < schmidtMassMultiplier d A := by
    have := schmidtMassMultiplier_ge_one d hA
    linarith
  have hlogM : Real.log (schmidtMassMultiplier d A) = 10 + 2 * Real.log Z := by
    change Real.log (Real.exp 10 * Z ^ 2) = _
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hZpos 2).ne', Real.log_exp, Real.log_pow]
    norm_num
  have hlogU : Real.log (schmidtMassCeiling d A) = Real.log A + (d : ℝ) * (10 + 2 * Real.log Z) := by
    unfold schmidtMassCeiling
    rw [Real.log_mul hApos.ne' (pow_pos hMpos d).ne', Real.log_pow, hlogM]
  have hLU : schmidtRadiusFactor d (schmidtMassCeiling d A) ≤ 52 * Z ^ 2 := by
    unfold schmidtRadiusFactor
    rw [hlogU]
    have hZeq : (d : ℝ) + Real.log A + 1 = Z := rfl
    nlinarith
  have he : 52 * Real.exp (1 : ℝ) ≤ Real.exp (10 : ℝ) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo 9
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    calc
      _ ≤ Real.exp 9 * Real.exp 1 := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  calc
    _ ≤ Real.exp 1 * (52 * Z ^ 2) := mul_le_mul_of_nonneg_left hLU (Real.exp_pos _).le
    _ ≤ Real.exp 10 * Z ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg Z)]
    _ = _ := rfl
end Erdos3
end
section
namespace Erdos3
noncomputable def schmidtDegreeConstant (C e : ℕ) : ℝ :=
  (10 + 8 * Real.exp (4 * Real.pi + 1)) *
    (1 + 2 * Real.exp Real.pi * (C : ℝ) * (8 : ℝ) ^ e)
theorem schmidt_uniform_cost_bounds (C e d : ℕ) {U M : ℝ}
    (hU : 1 ≤ U) (hM : 1 ≤ M) (hLM : Real.exp 1 * schmidtRadiusFactor d U ≤ M) :
    let V := schmidtDegreeConstant C e * U ^ (e + 1) * M ^ 2
    2 ≤ V ∧ 4 * schmidtStepFactor C e d U + 1 ≤ V ∧
      2 * Real.exp (4 * Real.pi + 1) * schmidtRadiusFactor d U * schmidtStepFactor C e d U ≤ V := by
  let b := 2 * Real.exp Real.pi * (C : ℝ) * (8 : ℝ) ^ e
  let X := (1 + b) * U ^ (e + 1) * M
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hU0 : 0 ≤ U := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hL0 := (schmidtRadiusFactor_pos d hU).le
  have he1 : 1 ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL : schmidtRadiusFactor d U ≤ M := by nlinarith
  have hd : (d : ℝ) + 1 ≤ schmidtRadiusFactor d U := by
    unfold schmidtRadiusFactor
    have := Real.log_nonneg hU
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hpow : 1 ≤ U ^ (e + 1) := one_le_pow₀ hU
  have hUM : 1 ≤ U ^ (e + 1) * M := by nlinarith
  have hX : 1 ≤ X := by dsimp [X]; nlinarith
  have hK : schmidtStepFactor C e d U ≤ X := by
    have hfactor : schmidtRadiusFactor d U + (d : ℝ) + 1 ≤ 2 * M := by linarith
    have hmult := mul_le_mul_of_nonneg_left hfactor
      (show 0 ≤ (C : ℝ) * (8 * U) ^ e * (Real.exp Real.pi * U) by positivity)
    have hid : (C : ℝ) * (8 * U) ^ e * (Real.exp Real.pi * U) * (2 * M) =
        b * (U ^ (e + 1) * M) := by dsimp [b]; rw [mul_pow, pow_succ]; ring
    rw [hid] at hmult
    dsimp [schmidtStepFactor, X]
    nlinarith
  have hXM : X ≤ X * M := le_mul_of_one_le_right (by linarith) hM
  have hXM0 : 0 ≤ X * M := by positivity
  have hVeq : schmidtDegreeConstant C e * U ^ (e + 1) * M ^ 2 =
      (10 + 8 * Real.exp (4 * Real.pi + 1)) * (X * M) := by
    dsimp [schmidtDegreeConstant, X, b]
    ring
  dsimp only
  rw [hVeq]
  have hVlarge : 5 * X ≤ (10 + 8 * Real.exp (4 * Real.pi + 1)) * (X * M) := by
    nlinarith [mul_nonneg (Real.exp_pos (4 * Real.pi + 1)).le hXM0]
  refine ⟨by linarith, by linarith, ?_⟩
  have hK0 := (schmidtStepFactor_bounds C e d hU).1.trans' (by norm_num : (0 : ℝ) ≤ 1)
  have hLK := mul_le_mul hL hK hK0 hM0
  have hscaled := mul_le_mul_of_nonneg_left hLK
    (show 0 ≤ 2 * Real.exp (4 * Real.pi + 1) by positivity)
  nlinarith [mul_nonneg (Real.exp_pos (4 * Real.pi + 1)).le hXM0]
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem schmidt_primitive_dilation_room (α ξ ζ : E) (m p : ℤ) (q j H N : ℕ)
    (hξ : ξ = (m : ℝ) • ζ) (hζ : ζ ≠ 0) (hN : 0 < N)
    {t Q B S ε : ℝ} (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hs : Real.sqrt t ≤ ‖ζ‖ * S)
    (ha : |(((q : ℤ) * m : ℤ) : ℝ)| ≤ Q)
    (happrox : |(q : ℝ) * inner ℝ ξ α - p| ≤ B / (2 * (N : ℝ) + 1) ^ (j + 1))
    (hHQ : (H : ℝ) * Q ≤ N) (hHBS : (H : ℝ) * B * S ≤ ε * N) :
    Real.sqrt t * ((H : ℝ) ^ (j + 1) *
      (CircleFourier.integerDistance
        ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : CircleFourier.Circle) /
        ‖ζ‖)) ≤ ε := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hnorm : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
  have happrox' : |(q : ℝ) * inner ℝ ξ α - p| ≤ B / (N : ℝ) ^ (j + 1) := by
    apply happrox.trans
    exact div_le_div_of_nonneg_left hB (pow_pos hNR _) (pow_le_pow_left₀ hNR.le (by linarith) _)
  have herr := primitiveNormal_dilation_error α ξ ζ m p q j hξ happrox'
  have hs' : Real.sqrt t / ‖ζ‖ ≤ S := (div_le_iff₀ hnorm).mpr (by nlinarith [hs])
  have hpow := pow_le_pow_left₀ (abs_nonneg (((q : ℤ) * m : ℤ) : ℝ)) ha j
  have herr' := herr.trans (mul_le_mul_of_nonneg_right hpow (div_nonneg hB (pow_nonneg hNR.le _)))
  calc
    _ = ((H : ℝ) ^ (j + 1) * CircleFourier.integerDistance
        ((inner ℝ ζ ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) : ℝ) : CircleFourier.Circle)) *
        (Real.sqrt t / ‖ζ‖) := by ring
    _ ≤ ((H : ℝ) ^ (j + 1) * (Q ^ j * (B / (N : ℝ) ^ (j + 1)))) * S := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left herr' (by positivity)
      · exact hs'
      · exact div_nonneg (Real.sqrt_nonneg _) hnorm.le
      · positivity
    _ = (H : ℝ) ^ (j + 1) * Q ^ j * (B / (N : ℝ) ^ (j + 1)) * S := by ring
    _ ≤ ε := schmidt_monomial_interval_budget j (Nat.cast_nonneg _) hNR hQ hB hS hHQ hHBS
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem exists_schmidt_dilated_mean_transfer
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α ξ ζ w : E) (m p : ℤ) (q j H N : ℕ)
    (hm : m ≠ 0) (hq : 0 < q) (hξ : ξ = (m : ℝ) • ζ)
    (hζ : ζ ≠ 0) (hζdual : ζ ∈ euclideanDualLattice Λ) (hwΛ : w ∈ Λ) (hw : inner ℝ ζ w = 1)
    (hN : 0 < N) {t Q B S ε L K : ℝ}
    (ht : 0 < t) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hbudget : (Module.finrank ℝ (normalFunctional ζ).ker : ℝ) * ε ≤ 1)
    (hs : Real.sqrt t ≤ ‖ζ‖ * S) (hnorm : ‖ζ‖ ≤ Real.sqrt t * L)
    (ha : |(((q : ℤ) * m : ℤ) : ℝ)| ≤ Q)
    (happrox : |(q : ℝ) * inner ℝ ξ α - p| ≤ B / (2 * (N : ℝ) + 1) ^ (j + 1))
    (hHQ : (H : ℝ) * Q ≤ N) (hHBS : (H : ℝ) * B * S ≤ ε * N)
    (hK : 1 ≤ K) (hlength : (N : ℝ) ≤ 2 * K * H) :
    ∃ β : (normalFunctional ζ).ker,
      latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) (j + 1) β H ≤
        (2 * Real.exp (4 * Real.pi + 1) * L * K) * latticeGaussianMean Λ t (j + 1) α N ∧
      normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) 0 ≤ Real.exp 1 * L * normalizedLatticeGaussian Λ t 0 := by
  have hroom := schmidt_primitive_dilation_room α ξ ζ m p q j H N hξ hζ hN
    hQ hB hS hs ha happrox hHQ hHBS
  obtain ⟨β, hmean, hmass⟩ := exists_schmidt_gaussian_mean_transfer Λ ζ hζ hζdual w hwΛ hw
    ((((q : ℤ) * m : ℤ) : ℝ) ^ (j + 1) • α) ht hε hεone hbudget hroom
  have ha0 : (q : ℤ) * m ≠ 0 := mul_ne_zero (by exact_mod_cast hq.ne') hm
  have hsize : |(((q : ℤ) * m : ℤ) : ℝ)| * H ≤ N := by
    calc
      _ ≤ Q * H := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
      _ ≤ N := by nlinarith [hHQ]
  have hdilate := latticeGaussianMean_dilation_loss Λ t (j + 1) α ((q : ℤ) * m) ha0 H N
    hsize hK hlength
  have hspos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hmean0 := latticeGaussianMean_nonneg Λ t (j + 1) α N
  have hmass0 := normalizedLatticeGaussian_nonneg Λ t 0
  have hnorm' := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos 1).le
  have hmean' := hmean.trans (mul_le_mul hnorm' hdilate
    (latticeGaussianMean_nonneg Λ t (j + 1) _ H) (by positivity))
  have hmass' := hmass.trans (mul_le_mul_of_nonneg_right hnorm' hmass0)
  refine ⟨β, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_left hmean' (Real.exp_pos (4 * Real.pi)).le
    have he : Real.exp (4 * Real.pi) * Real.exp (-4 * Real.pi) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have he' : Real.exp (4 * Real.pi) * Real.exp 1 = Real.exp (4 * Real.pi + 1) :=
      (Real.exp_add _ _).symm
    have hleft : Real.exp (4 * Real.pi) *
        (Real.exp (-4 * Real.pi) * Real.sqrt t *
          latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
            (t * (1 + ε) ^ 2) (j + 1) β H) =
        Real.sqrt t * latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) (j + 1) β H := by rw [← mul_assoc, ← mul_assoc, he, one_mul]
    rw [hleft] at hh
    have hright : Real.exp (4 * Real.pi) *
        (Real.exp 1 * (Real.sqrt t * L) * (2 * K * latticeGaussianMean Λ t (j + 1) α N)) =
        Real.sqrt t * ((2 * Real.exp (4 * Real.pi + 1) * L * K) *
          latticeGaussianMean Λ t (j + 1) α N) := by rw [← he']; ring
    rw [hright] at hh
    exact (mul_le_mul_iff_right₀ hspos).mp hh
  · have hright : Real.exp 1 * (Real.sqrt t * L) * normalizedLatticeGaussian Λ t 0 =
        Real.sqrt t * (Real.exp 1 * L * normalizedLatticeGaussian Λ t 0) := by ring
    rw [hright] at hmass'
    exact (mul_le_mul_iff_right₀ hspos).mp hmass'
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem PolynomialIntervalPowerBound.dimension_reduction {j C e : ℕ}
    (hW : PolynomialIntervalPowerBound (j + 1) C e)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (α : E) (N : ℕ)
    (hN : 2 * schmidtStepFactor C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ≤ N)
    (hsmall : latticeGaussianMean Λ t (j + 1) α N < 1 / 2) :
    let A := normalizedLatticeGaussian Λ t 0
    let d := Module.finrank ℝ E
    let L := schmidtRadiusFactor d A
    let K := schmidtStepFactor C e d A
    let ε := ((d : ℝ) + 1)⁻¹
    ∃ (ζ : E) (H : ℕ) (β : (normalFunctional ζ).ker),
      ζ ≠ 0 ∧ ζ ∈ euclideanDualLattice Λ ∧
      IsZLattice ℝ (latticeHyperplane Λ (normalFunctional ζ)) ∧
      Module.finrank ℝ (normalFunctional ζ).ker + 1 = d ∧
      0 < H ∧ K * H ≤ N ∧ (N : ℝ) ≤ 2 * K * H ∧
      latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) (j + 1) β H ≤
        (2 * Real.exp (4 * Real.pi + 1) * L * K) * latticeGaussianMean Λ t (j + 1) α N ∧
      normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ζ))
          (t * (1 + ε) ^ 2) 0 ≤ Real.exp 1 * L * A := by
  let A := normalizedLatticeGaussian Λ t 0
  let d := Module.finrank ℝ E
  let L := schmidtRadiusFactor d A
  let K := schmidtStepFactor C e d A
  let ε := ((d : ℝ) + 1)⁻¹
  let B := (C : ℝ) * (8 * A) ^ e
  let S := Real.exp Real.pi * A
  have hA : 1 ≤ A := normalizedLatticeGaussian_origin_ge_one Λ ht
  have hA0 : 0 ≤ A := by linarith
  have hL : 0 < L := schmidtRadiusFactor_pos d hA
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  obtain ⟨hK, hBK, hQK, hSK⟩ := schmidtStepFactor_bounds C e d hA
  change 1 ≤ K at hK
  change B ≤ K at hBK
  change B * (L * S) ≤ K at hQK
  change B * S ≤ ε * K at hSK
  change 2 * K ≤ N at hN
  have hKpos : 0 < K := by linarith
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hsize : B ≤ 2 * (N : ℝ) + 1 := by linarith
  obtain ⟨ξ, hξdual, hξ, hξnorm, q, hq, hqB, p, hp⟩ :=
    hW.short_dual_vector Λ ht α N hsize hsmall
  obtain ⟨m, ζ, w, hm, hsplit, hζ, hζnorm, hζdual, hwΛ, hw, hs, hmLS⟩ :=
    exists_temperature_bounded_primitive_normal Λ ξ hξ hξdual ht hL.le hξnorm
  change Real.sqrt t ≤ ‖ζ‖ * S at hs
  change |(m : ℝ)| ≤ L * S at hmLS
  have hqB' : (q : ℝ) ≤ B := hqB
  have ha : |(((q : ℤ) * m : ℤ) : ℝ)| ≤ B * (L * S) := by
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    exact mul_le_mul hqB' hmLS (abs_nonneg _) hB
  obtain ⟨H, hH, hHN, hNH⟩ := exists_schmidt_shorter_interval hKpos N hN
  have hHQ : (H : ℝ) * (B * (L * S)) ≤ N := by
    have hh := mul_le_mul_of_nonneg_left hQK (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
    nlinarith [hh]
  obtain ⟨hε, hεone⟩ := schmidt_step_epsilon_bounds d
  have hHBS : (H : ℝ) * B * S ≤ ε * N := by
    have hh := mul_le_mul_of_nonneg_left hSK (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
    have hh' := mul_le_mul_of_nonneg_left hHN hε.le
    nlinarith [hh, hh']
  have hdim : Module.finrank ℝ (normalFunctional ζ).ker + 1 = d :=
    hyperplane_finrank (normalFunctional ζ) w hw
  have hbudget : (Module.finrank ℝ (normalFunctional ζ).ker : ℝ) * ε ≤ 1 :=
    schmidt_step_epsilon_budget (by omega : Module.finrank ℝ (normalFunctional ζ).ker ≤ d)
  have hΓ := latticeHyperplane_isZLattice Λ (normalFunctional ζ)
    ((mem_euclideanDualLattice Λ ζ).mp hζdual) w hwΛ hw
  obtain ⟨β, hmean, hmass⟩ := exists_schmidt_dilated_mean_transfer Λ α ξ ζ w m p q j H N
    hm hq hsplit hζ hζdual hwΛ hw hNpos ht (by positivity) hB hS hL.le
    hε.le hεone hbudget hs hζnorm ha hp hHQ hHBS hK hNH
  exact ⟨ζ, H, β, hζ, hζdual, hΓ, hdim, hH, hHN, hNH, hmean, hmass⟩
end Erdos3
end
section
namespace Erdos3
theorem one_le_power_mul_of_one_le_mul {V F : ℝ} (hV : 1 ≤ V) (hF : 0 ≤ F)
    (h : 1 ≤ V * F) (d : ℕ) : 1 ≤ V ^ (d + 1) * F := by
  calc
    1 ≤ V * F := h
    _ ≤ V ^ d * (V * F) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) hF) (one_le_pow₀ hV)
    _ = V ^ (d + 1) * F := by rw [pow_succ]; ring
theorem PolynomialIntervalPowerBound.gaussian_mean_iteration
    {j C e D : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {M U V : ℝ} (hM : 1 ≤ M) (hU : 1 ≤ U)
    (hLM : Real.exp 1 * schmidtRadiusFactor D U ≤ M)
    (hV : 2 ≤ V) (hKV : 4 * schmidtStepFactor C e D U + 1 ≤ V)
    (hTV : 2 * Real.exp (4 * Real.pi + 1) * schmidtRadiusFactor D U *
      schmidtStepFactor C e D U ≤ V) (d : ℕ) :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
      {t : ℝ}, 0 < t → ∀ (α : E) (N : ℕ),
      Module.finrank ℝ E = d → d ≤ D →
      normalizedLatticeGaussian Λ t 0 * M ^ d ≤ U →
      1 ≤ V ^ (d + 1) * latticeGaussianMean Λ t (j + 1) α N := by
  have hVone : 1 ≤ V := by linarith
  have hV0 : 0 ≤ V := by linarith
  have hM0 : 0 ≤ M := by linarith
  induction d with
  | zero =>
    intro E _ _ _ _ _ Λ _ _ t ht α N hdim hd hmass
    rw [latticeGaussianMean_of_finrank_zero Λ hdim]
    simpa using hVone
  | succ d ih =>
    intro E _ _ _ _ _ Λ _ _ t ht α N hdim hd hmass
    have hA := normalizedLatticeGaussian_origin_ge_one Λ ht
    have hA0 : 0 ≤ normalizedLatticeGaussian Λ t 0 := by linarith
    have hAU : normalizedLatticeGaussian Λ t 0 ≤ U := by
      exact (le_mul_of_one_le_right hA0 (one_le_pow₀ hM)).trans hmass
    have hdimD : Module.finrank ℝ E ≤ D := by omega
    have hL := schmidtRadiusFactor_mono hdimD (by linarith : 0 < normalizedLatticeGaussian Λ t 0) hAU
    have hK := schmidtStepFactor_mono C e hdimD hA hAU
    have hF0 := latticeGaussianMean_nonneg Λ t (j + 1) α N
    by_cases hsmall : latticeGaussianMean Λ t (j + 1) α N < 1 / 2
    · by_cases hN : 2 * schmidtStepFactor C e (Module.finrank ℝ E)
          (normalizedLatticeGaussian Λ t 0) ≤ (N : ℝ)
      · obtain ⟨ζ, H, β, hζ, hζdual, hΓ, hdrop, hH, hHN, hNH, hmean, hmass'⟩ :=
          hW.dimension_reduction Λ ht α N hN hsmall
        let : IsZLattice ℝ (latticeHyperplane Λ (normalFunctional ζ)) := hΓ
        have hdim' : Module.finrank ℝ (normalFunctional ζ).ker = d := by omega
        have ht' : 0 < t * (1 + ((Module.finrank ℝ E : ℝ) + 1)⁻¹) ^ 2 := by positivity
        have hLM' : Real.exp 1 * schmidtRadiusFactor (Module.finrank ℝ E)
            (normalizedLatticeGaussian Λ t 0) ≤ M :=
          (mul_le_mul_of_nonneg_left hL (Real.exp_pos 1).le).trans hLM
        have hmassM := hmass'.trans (mul_le_mul_of_nonneg_right hLM' hA0)
        have hinvariant : normalizedLatticeGaussian (latticeHyperplane Λ (normalFunctional ζ))
            (t * (1 + ((Module.finrank ℝ E : ℝ) + 1)⁻¹) ^ 2) 0 * M ^ d ≤ U := by
          calc
            _ ≤ (M * normalizedLatticeGaussian Λ t 0) * M ^ d :=
              mul_le_mul_of_nonneg_right hmassM (pow_nonneg hM0 _)
            _ = normalizedLatticeGaussian Λ t 0 * M ^ (d + 1) := by rw [pow_succ]; ring
            _ ≤ U := hmass
        have hih := ih (normalFunctional ζ).ker (latticeHyperplane Λ (normalFunctional ζ))
          ht' β H hdim' (by omega) hinvariant
        have hT : 2 * Real.exp (4 * Real.pi + 1) *
            schmidtRadiusFactor (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) *
            schmidtStepFactor C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) ≤ V := by
          apply le_trans _ hTV
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hL (by positivity)
          · exact hK
          · exact (schmidtStepFactor_bounds C e (Module.finrank ℝ E) hA).1.trans' (by norm_num)
          · have := (schmidtRadiusFactor_pos D hU).le; positivity
        have hmeanV := hmean.trans (mul_le_mul_of_nonneg_right hT hF0)
        calc
          1 ≤ V ^ (d + 1) * latticeGaussianMean (latticeHyperplane Λ (normalFunctional ζ))
              (t * (1 + ((Module.finrank ℝ E : ℝ) + 1)⁻¹) ^ 2) (j + 1) β H := hih
          _ ≤ V ^ (d + 1) * (V * latticeGaussianMean Λ t (j + 1) α N) :=
            mul_le_mul_of_nonneg_left hmeanV (pow_nonneg hV0 _)
          _ = V ^ (d + 1 + 1) * latticeGaussianMean Λ t (j + 1) α N := by rw [pow_succ]; ring
      · have hzero := hA.trans (latticeGaussianMean_zero_term Λ t j N α)
        have hNV : 2 * (N : ℝ) + 1 ≤ V := by linarith
        have hVF := hzero.trans (mul_le_mul_of_nonneg_right hNV hF0)
        exact one_le_power_mul_of_one_le_mul hVone hF0 hVF (d + 1)
    · have hVF : 1 ≤ V * latticeGaussianMean Λ t (j + 1) α N := by nlinarith
      exact one_le_power_mul_of_one_le_mul hVone hF0 hVF (d + 1)
end Erdos3
end
section
namespace Erdos3
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem PolynomialIntervalPowerBound.gaussian_mean_lower_bound {j C e : ℕ}
    (hW : PolynomialIntervalPowerBound (j + 1) C e)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {t : ℝ} (ht : 0 < t) (α : E) (N : ℕ) :
    let A := normalizedLatticeGaussian Λ t 0
    let d := Module.finrank ℝ E
    let M := schmidtMassMultiplier d A
    1 ≤ (schmidtDegreeConstant C e * A ^ (e + 1) * M ^ (d * (e + 1) + 2)) ^ (d + 1) *
      latticeGaussianMean Λ t (j + 1) α N := by
  let A := normalizedLatticeGaussian Λ t 0
  let d := Module.finrank ℝ E
  let M := schmidtMassMultiplier d A
  let U := schmidtMassCeiling d A
  have hA : 1 ≤ A := normalizedLatticeGaussian_origin_ge_one Λ ht
  have hM : 1 ≤ M := schmidtMassMultiplier_ge_one d hA
  have hU : 1 ≤ U := hA.trans (schmidtMassCeiling_ge d hA)
  have hLM := schmidtMassBudget_closes d hA
  obtain ⟨hV, hKV, hTV⟩ := schmidt_uniform_cost_bounds C e d hU hM hLM
  have h := hW.gaussian_mean_iteration hM hU hLM hV hKV hTV d E Λ ht α N rfl le_rfl le_rfl
  have hid : schmidtDegreeConstant C e * U ^ (e + 1) * M ^ 2 =
      schmidtDegreeConstant C e * A ^ (e + 1) * M ^ (d * (e + 1) + 2) := by
    change schmidtDegreeConstant C e * (A * M ^ d) ^ (e + 1) * M ^ 2 = _
    rw [mul_pow, ← pow_mul, pow_add]
    ring
  rw [hid] at h
  exact h
end Erdos3
end
section
namespace Erdos3
noncomputable def schmidtMeanDenominator (C e d : ℕ) (A : ℝ) : ℝ :=
  (schmidtDegreeConstant C e * A ^ (e + 1) *
    (schmidtMassMultiplier d A) ^ (d * (e + 1) + 2)) ^ (d + 1)
theorem schmidtMeanDenominator_pos (C e d : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    0 < schmidtMeanDenominator C e d A := by
  have hApos : 0 < A := by linarith
  have hMpos : 0 < schmidtMassMultiplier d A := by
    have := schmidtMassMultiplier_ge_one d hA
    linarith
  unfold schmidtMeanDenominator schmidtDegreeConstant
  positivity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem exists_positive_lattice_approx_of_gaussian_mean
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : E) (j N : ℕ) {t R D : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hD : 0 < D)
    (hmean : 1 ≤ D * latticeGaussianMean Λ t (j + 1) α N)
    (hlength : 2 * D * normalizedLatticeGaussian Λ t 0 < 2 * (N : ℝ) + 1)
    (htail : 2 * D * (Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * normalizedLatticeGaussian Λ t 0) < 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ v ∈ Λ, ‖(q : ℝ) ^ (j + 1) • α - v‖ < R := by
  obtain ⟨n, hn, hnN, hscore⟩ := exists_nonzero_index_of_gaussian_mean Λ t α j N hD
    (show 0 ≤ Real.exp (-Real.pi * t * R ^ 2 / 2) *
      (2 : ℝ) ^ Module.finrank ℝ E * normalizedLatticeGaussian Λ t 0 from
      mul_nonneg (by positivity) (normalizedLatticeGaussian_nonneg Λ t 0)) hmean hlength htail
  have hnear : ∃ m : Λ, ‖(n : ℝ) ^ (j + 1) • α - (m : E)‖ < R := by
    by_contra! hfar
    exact (normalizedLatticeGaussian_le_of_far Λ ht hR _ hfar).not_gt hscore
  obtain ⟨m, hm⟩ := hnear
  exact exists_positive_monomial_index Λ α (j + 1) N n hn hnN (m : E) m.property hm
theorem PolynomialIntervalPowerBound.lattice_recurrence {j C e : ℕ}
    (hW : PolynomialIntervalPowerBound (j + 1) C e)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (α : E) (N : ℕ) {t R : ℝ} (ht : 0 < t) (hR : 0 ≤ R)
    (hlength : 2 * schmidtMeanDenominator C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) *
      normalizedLatticeGaussian Λ t 0 < 2 * (N : ℝ) + 1)
    (htail : 2 * schmidtMeanDenominator C e (Module.finrank ℝ E) (normalizedLatticeGaussian Λ t 0) *
      (Real.exp (-Real.pi * t * R ^ 2 / 2) * (2 : ℝ) ^ Module.finrank ℝ E *
        normalizedLatticeGaussian Λ t 0) < 1) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ v ∈ Λ, ‖(q : ℝ) ^ (j + 1) • α - v‖ < R := by
  exact exists_positive_lattice_approx_of_gaussian_mean Λ α j N ht hR
    (schmidtMeanDenominator_pos C e _ (normalizedLatticeGaussian_origin_ge_one Λ ht))
    (hW.gaussian_mean_lower_bound Λ ht α N) hlength htail
end Erdos3
end
section
namespace Erdos3
def schmidtRecurrenceExponent (e : ℕ) : ℕ := 15 * (e + 1) + 23
theorem schmidt_recurrence_mass_bounds (d : ℕ) {A X : ℝ}
    (hX : 2 ≤ X) (hd : (d : ℝ) + 1 ≤ X) (hconst : 121 * Real.exp 10 ≤ X)
    (hA : 1 ≤ A) (hAU : A ≤ (1 + 2 * X ^ 8) ^ d) :
    A ≤ X ^ (10 * d) ∧ schmidtMassMultiplier d A ≤ X ^ 5 := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hX8 : 1 ≤ X ^ 8 := one_le_pow₀ hX1
  have hX2 : 3 ≤ X ^ 2 := by nlinarith
  have hbase : 1 + 2 * X ^ 8 ≤ X ^ 10 := by
    have h := mul_le_mul_of_nonneg_right hX2 (pow_nonneg hX0 8)
    have heq : X ^ 2 * X ^ 8 = X ^ 10 := by ring
    rw [heq] at h
    nlinarith
  have hAX : A ≤ X ^ (10 * d) := by
    calc
      A ≤ (1 + 2 * X ^ 8) ^ d := hAU
      _ ≤ (X ^ 10) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      _ = _ := (pow_mul X 10 d).symm
  refine ⟨hAX, ?_⟩
  have hApos : 0 < A := by linarith
  have hlogA : Real.log A ≤ (10 * (d : ℝ)) * Real.log X := by
    have h := Real.log_le_log hApos hAX
    simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using h
  have hdX : (d : ℝ) ≤ X := by linarith
  have hlogX0 := Real.log_nonneg hX1
  have hprod : (d : ℝ) * Real.log X ≤ X ^ 2 := by
    have h := mul_le_mul hdX (Real.log_le_self hX0) hlogX0 hX0
    nlinarith
  have hZ0 : 0 ≤ (d : ℝ) + Real.log A + 1 := by
    have := Real.log_nonneg hA
    positivity
  have hZ : (d : ℝ) + Real.log A + 1 ≤ 11 * X ^ 2 := by nlinarith
  have hsq := pow_le_pow_left₀ hZ0 hZ 2
  calc
    schmidtMassMultiplier d A ≤ Real.exp 10 * (11 * X ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = (121 * Real.exp 10) * X ^ 4 := by ring
    _ ≤ X * X ^ 4 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hX0 4)
    _ = X ^ 5 := by ring
theorem schmidt_recurrence_denominator_bound (C e d : ℕ) {A X : ℝ}
    (hX : 2 ≤ X) (hA : 1 ≤ A) (hc : schmidtDegreeConstant C e ≤ X)
    (hAX : A ≤ X ^ (10 * d)) (hMX : schmidtMassMultiplier d A ≤ X ^ 5) :
    2 * schmidtMeanDenominator C e d A * (2 : ℝ) ^ d * A ≤
      X ^ (schmidtRecurrenceExponent e * (d + 1) ^ 2) := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hc0 : 0 ≤ schmidtDegreeConstant C e := by unfold schmidtDegreeConstant; positivity
  have hM0 : 0 ≤ schmidtMassMultiplier d A := by unfold schmidtMassMultiplier; positivity
  have hinner : schmidtDegreeConstant C e * A ^ (e + 1) *
      schmidtMassMultiplier d A ^ (d * (e + 1) + 2) ≤ X ^ (15 * d * (e + 1) + 11) := by
    have hmul := mul_le_mul (mul_le_mul hc (pow_le_pow_left₀ hA0 hAX (e + 1))
      (pow_nonneg hA0 _) hX0)
      (pow_le_pow_left₀ hM0 hMX (d * (e + 1) + 2))
      (pow_nonneg hM0 _) (by positivity)
    calc
      _ ≤ X * (X ^ (10 * d)) ^ (e + 1) * (X ^ 5) ^ (d * (e + 1) + 2) := hmul
      _ = X ^ (15 * d * (e + 1) + 11) := by
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add]
        congr 1
        ring
  have hD := pow_le_pow_left₀ (by positivity) hinner (d + 1)
  change schmidtMeanDenominator C e d A ≤ (X ^ (15 * d * (e + 1) + 11)) ^ (d + 1) at hD
  rw [← pow_mul] at hD
  have hD0 := (schmidtMeanDenominator_pos C e d hA).le
  have htwo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hX d
  have htotal := mul_le_mul (mul_le_mul (mul_le_mul hX hD hD0 hX0) htwo
    (by positivity) (by positivity)) hAX hA0 (by positivity)
  calc
    _ ≤ X * X ^ ((15 * d * (e + 1) + 11) * (d + 1)) * X ^ d * X ^ (10 * d) := htotal
    _ = X ^ (((15 * d * (e + 1) + 11) * (d + 1) + 1) + d + 10 * d) := by
      rw [← pow_succ', ← pow_add, ← pow_add]
    _ ≤ _ := by
      apply pow_le_pow_right₀ hX1
      unfold schmidtRecurrenceExponent
      nlinarith
end Erdos3
end
section
namespace Erdos3
theorem monomial_recurrence_tail_budget (p d : ℕ) {X R : ℝ}
    (hX : 2 ≤ X) (hd : (d : ℝ) + 1 ≤ X) (hp : (p : ℝ) ≤ X)
    (hXR : 1 ≤ X * R) :
    X ^ (p * (d + 1) ^ 2) * Real.exp (-Real.pi * X ^ 8 * R ^ 2 / 2) < 1 := by
  have hX0 : 0 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlog : Real.log X ≤ X := Real.log_le_self hX0
  have hsq := pow_le_pow_left₀ (show 0 ≤ (d : ℝ) + 1 by positivity) hd 2
  have hdegree : (p : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ X ^ 3 := by
    have h := mul_le_mul hp hsq (sq_nonneg _) hX0
    nlinarith
  have hexponent : ((p * (d + 1) ^ 2 : ℕ) : ℝ) * Real.log X ≤ X ^ 4 := by
    have h := mul_le_mul hdegree hlog hlog0 (pow_nonneg hX0 3)
    push_cast
    nlinarith
  have hpower : X ^ (p * (d + 1) ^ 2) ≤ Real.exp (X ^ 4) := by
    calc
      _ = Real.exp (((p * (d + 1) ^ 2 : ℕ) : ℝ) * Real.log X) := by
        rw [Real.exp_nat_mul, Real.exp_log hXpos]
      _ ≤ _ := Real.exp_le_exp.mpr hexponent
  have hXR2 : 1 ≤ (X * R) ^ 2 := one_le_pow₀ hXR
  have henergy : X ^ 6 ≤ X ^ 8 * R ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hXR2 (pow_nonneg hX0 6)
    nlinarith [show X ^ 6 * (X * R) ^ 2 = X ^ 8 * R ^ 2 by ring]
  have h6 : 4 * X ^ 4 ≤ X ^ 6 := by
    have hx2 : (4 : ℝ) ≤ X ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hx2 (pow_nonneg hX0 4)
    nlinarith [show X ^ 2 * X ^ 4 = X ^ 6 by ring]
  have hnegative : X ^ 4 + (-Real.pi * X ^ 8 * R ^ 2 / 2) < 0 := by
    have hE0 : 0 ≤ X ^ 8 * R ^ 2 := by positivity
    have hpi := mul_nonneg (show 0 ≤ Real.pi - 3 by linarith [Real.pi_gt_three]) hE0
    have h4 : 0 < X ^ 4 := pow_pos hXpos _
    nlinarith
  calc
    _ ≤ Real.exp (X ^ 4) * Real.exp (-Real.pi * X ^ 8 * R ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hpower (Real.exp_pos _).le
    _ = Real.exp (X ^ 4 + (-Real.pi * X ^ 8 * R ^ 2 / 2)) := (Real.exp_add _ _).symm
    _ < 1 := Real.exp_lt_one_iff.mpr hnegative
theorem schmidt_recurrence_numeric_conditions (C e d N : ℕ) {A X R : ℝ}
    (hX : 2 ≤ X) (hd : (d : ℝ) + 1 ≤ X) (hp : (schmidtRecurrenceExponent e : ℝ) ≤ X)
    (hconst : 121 * Real.exp 10 ≤ X) (hc : schmidtDegreeConstant C e ≤ X)
    (hXR : 1 ≤ X * R) (hA : 1 ≤ A) (hAU : A ≤ (1 + 2 * X ^ 8) ^ d)
    (hN : X ^ (schmidtRecurrenceExponent e * (d + 1) ^ 2) ≤ N) :
    2 * schmidtMeanDenominator C e d A * A < 2 * (N : ℝ) + 1 ∧
      2 * schmidtMeanDenominator C e d A *
        (Real.exp (-Real.pi * X ^ 8 * R ^ 2 / 2) * (2 : ℝ) ^ d * A) < 1 := by
  obtain ⟨hAX, hMX⟩ := schmidt_recurrence_mass_bounds d hX hd hconst hA hAU
  have hbound := schmidt_recurrence_denominator_bound C e d hX hA hc hAX hMX
  have hD0 := (schmidtMeanDenominator_pos C e d hA).le
  have hA0 : 0 ≤ A := by linarith
  constructor
  · have htwo : 1 ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left htwo (show 0 ≤ 2 * schmidtMeanDenominator C e d A * A by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  · have hmul := mul_le_mul_of_nonneg_right hbound
      (Real.exp_pos (-Real.pi * X ^ 8 * R ^ 2 / 2)).le
    have htail := monomial_recurrence_tail_budget (schmidtRecurrenceExponent e) d hX hd hp hXR
    nlinarith
end Erdos3
end
section
namespace Erdos3
noncomputable def schmidtRecurrenceBase (C e : ℕ) : ℝ :=
  2 + 121 * Real.exp 10 + schmidtDegreeConstant C e + schmidtRecurrenceExponent e
theorem schmidtRecurrenceBase_bounds (C e : ℕ) :
    2 ≤ schmidtRecurrenceBase C e ∧ 121 * Real.exp 10 ≤ schmidtRecurrenceBase C e ∧
      schmidtDegreeConstant C e ≤ schmidtRecurrenceBase C e ∧
      (schmidtRecurrenceExponent e : ℝ) ≤ schmidtRecurrenceBase C e := by
  have hc : 0 ≤ schmidtDegreeConstant C e := by unfold schmidtDegreeConstant; positivity
  have hp : (0 : ℝ) ≤ schmidtRecurrenceExponent e := Nat.cast_nonneg _
  have he := (Real.exp_pos (10 : ℝ)).le
  unfold schmidtRecurrenceBase
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
theorem PolynomialIntervalPowerBound.simultaneous_monomial_recurrence_at_scale
    {j C e : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {ι : Type*} [Fintype ι] (α : ι → ℝ) (N : ℕ) {X R : ℝ}
    (hX : schmidtRecurrenceBase C e ≤ X) (hd : (Fintype.card ι : ℝ) + 1 ≤ X)
    (hR : 0 < R) (hXR : 1 ≤ X * R)
    (hN : X ^ (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ≤ N) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ m : ι → ℤ, ∀ i, |(q : ℝ) ^ (j + 1) * α i - m i| < R := by
  obtain ⟨h2, hconst, hc, hp⟩ := schmidtRecurrenceBase_bounds C e
  have hXpos : 0 < X := by linarith
  have ht : 0 < X ^ 8 := pow_pos hXpos _
  let a : EuclideanSpace ℝ ι := WithLp.toLp 2 α
  have hA := normalizedLatticeGaussian_origin_ge_one (standardEuclideanLattice ι) ht
  have hAU := standardLatticeGaussian_origin_bound ι ht
  obtain ⟨hlength, htail⟩ := schmidt_recurrence_numeric_conditions C e (Fintype.card ι) N
    (h2.trans hX) hd (hp.trans hX) (hconst.trans hX) (hc.trans hX) hXR hA hAU hN
  obtain ⟨q, hq, hqN, v, hv, hclose⟩ := hW.lattice_recurrence (standardEuclideanLattice ι) a N ht hR.le
    (by simpa only [finrank_euclideanSpace] using hlength)
    (by simpa only [finrank_euclideanSpace] using htail)
  choose m hm using (mem_standardEuclideanLattice ι v).mp hv
  refine ⟨q, hq, hqN, m, fun i => ?_⟩
  calc
    |(q : ℝ) ^ (j + 1) * α i - m i| = ‖((q : ℝ) ^ (j + 1) • a - v) i‖ := by
      change _ = |(q : ℝ) ^ (j + 1) * α i - v i|
      rw [hm i]
    _ ≤ ‖(q : ℝ) ^ (j + 1) • a - v‖ := PiLp.norm_apply_le _ i
    _ < R := hclose
theorem PolynomialIntervalPowerBound.simultaneous_monomial_recurrence
    {j C e : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {ι : Type*} [Fintype ι] (α : ι → ℝ) (N : ℕ) {R : ℝ}
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hN : (schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R) ^
      (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ≤ N) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ m : ι → ℤ, ∀ i, |(q : ℝ) ^ (j + 1) * α i - m i| < R := by
  have hK := (schmidtRecurrenceBase_bounds C e).1
  have hd : (1 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) (Fintype.card ι); linarith
  have hK0 : 0 ≤ schmidtRecurrenceBase C e := by linarith
  have hd0 : 0 ≤ (Fintype.card ι : ℝ) + 1 := by linarith
  have hbase : schmidtRecurrenceBase C e ≤
      schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R := by
    apply (le_div_iff₀ hR).mpr
    nlinarith
  have hdim : (Fintype.card ι : ℝ) + 1 ≤
      schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R := by
    apply (le_div_iff₀ hR).mpr
    nlinarith
  have hprod : 1 ≤ (schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / R) * R := by
    rw [div_mul_cancel₀ _ hR.ne']
    nlinarith
  exact hW.simultaneous_monomial_recurrence_at_scale α N hbase hdim hR hprod hN
end Erdos3
end
section
namespace Erdos3
open Polynomial
theorem PolynomialIntervalPowerBound.polynomial_coordinate_reduction
    {j C e : ℕ} (hW : PolynomialIntervalPowerBound (j + 1) C e)
    {ι : Type*} [Fintype ι] (P : ι → Polynomial ℝ)
    (hP : ∀ i, (P i).natDegree ≤ j + 1) (H : ℕ) (hH : 0 < H)
    (hsize : schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) ≤ H) :
    ∃ q : ℕ, 0 < q ∧
      q ≤ H ^ ((j + 3) * schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ∧
      ∃ m : ι → ℤ, ∀ a : ℝ, ∃ R : ι → Polynomial ℝ,
        (∀ i, (R i).natDegree ≤ j) ∧ ∀ n < H, ∀ i,
          |(P i).eval (a + q * n) -
            ((R i).eval (n : ℝ) + ((m i * (n : ℤ) ^ (j + 1) : ℤ) : ℝ))| ≤ 1 / (H : ℝ) := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  let τ := 1 / (H : ℝ) ^ (j + 2)
  let Q := H ^ ((j + 3) * schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by
    dsimp [τ]
    have hp : (1 : ℝ) ≤ (H : ℝ) ^ (j + 2) := one_le_pow₀ hH1
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp
  have hbase : schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ ≤ (H : ℝ) ^ (j + 3) := by
    dsimp [τ]
    rw [one_div, div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right hsize (pow_nonneg hHR.le (j + 2))).trans_eq
      (pow_succ' (H : ℝ) (j + 2)).symm
  have hQ : (schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ) ^
      (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2) ≤ (Q : ℝ) := by
    have hnonneg : 0 ≤ schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) / τ := by
      have := (schmidtRecurrenceBase_bounds C e).1
      positivity
    have h := pow_le_pow_left₀ hnonneg hbase (schmidtRecurrenceExponent e * (Fintype.card ι + 1) ^ 2)
    simpa only [Q, Nat.cast_pow, ← pow_mul, Nat.mul_assoc] using h
  obtain ⟨q, hq, hqQ, m, hm⟩ := hW.simultaneous_monomial_recurrence
    (fun i => (P i).coeff (j + 1)) Q hτ hτ1 hQ
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  refine ⟨q, hq, hqQ, m, fun a => ⟨(fun i => affinePhaseRemainder (P i) (j + 1) a q),
    (fun i => affinePhaseRemainder_degree (P i) (hP i) a q hqR), ?_⟩⟩
  intro n hn i
  have hm' : |(P i).coeff (j + 1) * (q : ℝ) ^ (j + 1) - m i| ≤ τ := by
    simpa only [mul_comm] using (hm i).le
  have h := affinePhaseRemainder_error (P i) (hP i) a q hqR (m i) hτ.le hm' hn
  have hid : τ * (H : ℝ) ^ (j + 1) = 1 / (H : ℝ) := by
    dsimp [τ]
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    field_simp
  simpa only [hid] using h
end Erdos3
end
section
namespace Erdos3
universe u
open Polynomial
def PolynomialCoordinatePartitionBound (k : ℕ) (K : ℝ) (p : ℕ) : Prop :=
  ∀ (ι : Type u) [Fintype ι] (P : ι → Polynomial ℝ),
    (∀ i, (P i).natDegree ≤ k) → ∀ (N H : ℕ), 0 < H →
    K * ((Fintype.card ι : ℝ) + 1) ≤ H →
    H ^ (p * (Fintype.card ι + 1) ^ (2 * k)) ≤ N →
    ∃ (Q : FiniteProgressionPartition N) (z : Q.Label → ι → ℝ) (m : Q.Label → ℕ → ι → ℤ),
      Fintype.card Q.Label * H ≤ 2 ^ k * N ∧
      ∀ i n, n < Q.length i → ∀ j,
        |(P j).eval ((Q.start i + Q.step i * n : ℕ) : ℝ) - m i n j - z i j| ≤ (k : ℝ) / H
theorem polynomialCoordinatePartitionBound_zero : PolynomialCoordinatePartitionBound.{u} 0 1 1 := by
  intro ι _ P hP N H hH hscale hsize
  have hHN : H ≤ N := by simpa using hsize
  refine ⟨FiniteProgressionPartition.whole N, (fun _ j => (P j).coeff 0), (fun _ _ _ => 0), ?_, ?_⟩
  · have hcard : Fintype.card (FiniteProgressionPartition.whole N).Label = 1 := by
      let : Unique (FiniteProgressionPartition.whole N).Label := inferInstanceAs (Unique Unit)
      exact Fintype.card_unique
    rw [hcard]
    simpa using hHN
  · intro i n hn j
    have heq (x : ℝ) : (P j).eval x = (P j).coeff 0 := by
      simpa only [eval_C] using congrArg (fun Q : Polynomial ℝ => Q.eval x)
        (eq_C_of_natDegree_le_zero (hP j))
    rw [heq]
    simp
theorem PolynomialCoordinatePartitionBound.step {k p C e : ℕ} {K : ℝ}
    (hp : 0 < p) (hpartition : PolynomialCoordinatePartitionBound.{u} k K p)
    (hW : PolynomialIntervalPowerBound (k + 1) C e) :
    PolynomialCoordinatePartitionBound.{u} (k + 1) (max K (schmidtRecurrenceBase C e))
      (p * ((k + 3) * schmidtRecurrenceExponent e + 1)) := by
  intro ι _ P hP N H hH hscale hsize
  let d := Fintype.card ι
  let r := p * (d + 1) ^ (2 * k)
  let T := H ^ r
  have hr : 0 < r := Nat.mul_pos hp (pow_pos (by omega : 0 < d + 1) _)
  have hT : 0 < T := pow_pos hH _
  have hHT : H ≤ T := by
    simpa only [pow_one] using (show H ^ 1 ≤ H ^ r from pow_le_pow_right₀ (by omega) (by omega))
  have hscaleK : K * ((Fintype.card ι : ℝ) + 1) ≤ H :=
    (mul_le_mul_of_nonneg_right (le_max_left K _) (by positivity)).trans hscale
  have hscaleW : schmidtRecurrenceBase C e * ((Fintype.card ι : ℝ) + 1) ≤ T := by
    have h := (mul_le_mul_of_nonneg_right (le_max_right K _) (by positivity)).trans hscale
    exact h.trans (by exact_mod_cast hHT)
  have hsizeT : T ^ (((k + 3) * schmidtRecurrenceExponent e * (d + 1) ^ 2) + 1) ≤ N := by
    apply le_trans _ hsize
    change (H ^ r) ^ _ ≤ H ^ _
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by omega) (polynomial_partition_exponent_step k p (schmidtRecurrenceExponent e) d)
  obtain ⟨q, hq, hqbound, top, hreduce⟩ := hW.polynomial_coordinate_reduction P hP T hT hscaleW
  have hfit : q * T ≤ N := by
    calc
      _ ≤ T ^ ((k + 3) * schmidtRecurrenceExponent e * (d + 1) ^ 2) * T :=
        Nat.mul_le_mul_right T hqbound
      _ = T ^ (((k + 3) * schmidtRecurrenceExponent e * (d + 1) ^ 2) + 1) := (pow_succ _ _).symm
      _ ≤ N := hsizeT
  let B := FiniteProgressionPartition.blocks N q T hq hT
  have hBlength (i : B.Label) : B.length i ≤ T := truncatedProgressionLength_le _ _ _ _
  have hBcard : Fintype.card B.Label * T ≤ 2 * N := progressionBlock_label_count_mul_le_twice hfit
  choose R hRdegree hRerror using (fun i : B.Label => hreduce (B.start i : ℝ))
  have hlocal (i : B.Label) := hpartition ι (R i) (hRdegree i) T H hH hscaleK le_rfl
  choose Q z m hQcard hQerror using hlocal
  let child (i : B.Label) := (Q i).restrict (B.length i) (hBlength i)
  let result := B.bind child
  let index (i : result.Label) (n : ℕ) := (child i.1).start i.2 + (child i.1).step i.2 * n
  let integers (i : result.Label) (n : ℕ) (j : ι) : ℤ :=
    top j * (index i n : ℤ) ^ (k + 1) + m i.1 i.2 n j
  refine ⟨result, (fun i => z i.1 i.2), integers, ?_, ?_⟩
  · have hchild (i : B.Label) : Fintype.card (child i).Label * H ≤ 2 ^ k * T := hQcard i
    calc
      Fintype.card result.Label * H ≤ Fintype.card B.Label * (2 ^ k * T) :=
        B.bind_card_mul_le child H _ hchild
      _ = 2 ^ k * (Fintype.card B.Label * T) := by ring
      _ ≤ 2 ^ k * (2 * N) := Nat.mul_le_mul_left _ hBcard
      _ = 2 ^ (k + 1) * N := by rw [pow_succ]; ring
  · rintro ⟨i, j⟩ n hn a
    let s := index ⟨i, j⟩ n
    have hsB : s < B.length i := (child i).point_lt j hn
    have hsT : s < T := hsB.trans_le (hBlength i)
    have houter := hRerror i s hsT a
    have hnQ : n < (Q i).length j := hn.trans_le ((Q i).restrict_length_le _ (hBlength i) j)
    have hinner := hQerror i j n hnQ a
    change |(R i a).eval (s : ℝ) - m i j n a - z i j a| ≤ (k : ℝ) / H at hinner
    have hindex : result.start ⟨i, j⟩ + result.step ⟨i, j⟩ * n = B.start i + q * s := by
      change (B.start i + q * (child i).start j) + (q * (child i).step j) * n = _
      dsimp [s, index]
      ring
    rw [hindex]
    have houter' : |(P a).eval ((B.start i + q * s : ℕ) : ℝ) -
        ((R i a).eval (s : ℝ) + ((top a * (s : ℤ) ^ (k + 1) : ℤ) : ℝ))| ≤ 1 / (T : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using houter
    have hid : (P a).eval ((B.start i + q * s : ℕ) : ℝ) - integers ⟨i, j⟩ n a - z i j a =
        ((P a).eval ((B.start i + q * s : ℕ) : ℝ) -
          ((R i a).eval (s : ℝ) + ((top a * (s : ℤ) ^ (k + 1) : ℤ) : ℝ))) +
        ((R i a).eval (s : ℝ) - m i j n a - z i j a) := by
      dsimp [integers, s]
      push_cast
      ring
    rw [hid]
    calc
      _ ≤ |(P a).eval ((B.start i + q * s : ℕ) : ℝ) -
          ((R i a).eval (s : ℝ) + ((top a * (s : ℤ) ^ (k + 1) : ℤ) : ℝ))| +
          |(R i a).eval (s : ℝ) - m i j n a - z i j a| := abs_add_le _ _
      _ ≤ 1 / (T : ℝ) + (k : ℝ) / H := add_le_add houter' hinner
      _ ≤ _ := by simpa only [mul_one] using polynomial_partition_error_step k (by norm_num : (0 : ℝ) ≤ 1) hH hHT
theorem exists_polynomial_coordinate_partition_bound (k : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ 0 < p ∧ PolynomialCoordinatePartitionBound.{u} k K p := by
  induction k with
  | zero => exact ⟨1, 1, le_rfl, by decide, polynomialCoordinatePartitionBound_zero⟩
  | succ k ih =>
    obtain ⟨K, p, hK, hp, hpartition⟩ := ih
    obtain ⟨C, e, hC, he, hW⟩ := polynomial_weyl_inverse_power_interval k
    exact ⟨max K (schmidtRecurrenceBase C e), p * ((k + 3) * schmidtRecurrenceExponent e + 1),
      hK.trans (le_max_left _ _), Nat.mul_pos hp (by omega), hpartition.step hp hW⟩
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
universe u
theorem PolynomialCoordinatePartitionBound.mono {h p p' : ℕ} {K K' : ℝ}
    (hpartition : PolynomialCoordinatePartitionBound.{u} h K p)
    (hK : K ≤ K') (hp : p ≤ p') : PolynomialCoordinatePartitionBound.{u} h K' p' := by
  intro ι _ P hP N H hH hscale hsize
  apply hpartition ι P hP N H hH
  · exact (mul_le_mul_of_nonneg_right hK (by positivity)).trans hscale
  · exact (Nat.pow_le_pow_right hH (Nat.mul_le_mul_right _ hp)).trans hsize
theorem exists_uniform_coordinate_partition_bound (s : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ 0 < p ∧
      ∀ h ≤ s, PolynomialCoordinatePartitionBound.{u} h K p := by
  induction s with
  | zero =>
    refine ⟨1, 1, le_rfl, by omega, ?_⟩
    intro h hh
    have heq : h = 0 := by omega
    subst h
    exact polynomialCoordinatePartitionBound_zero
  | succ s ih =>
    obtain ⟨K, p, hK, hp, hpart⟩ := ih
    obtain ⟨K', p', hK', hp', hpart'⟩ := exists_polynomial_coordinate_partition_bound.{u} (s + 1)
    refine ⟨max K K', p + p', hK.trans (le_max_left _ _), by omega, ?_⟩
    intro h hh
    by_cases hs : h ≤ s
    · exact (hpart h hs).mono (le_max_left _ _) (by omega)
    · have heq : h = s + 1 := by omega
      subst h
      exact hpart'.mono (le_max_right _ _) (by omega)
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open MvPolynomial
open scoped BigOperators
variable {D : ℕ} {R : Type*} [CommRing R]
noncomputable def earlierSlotMatrix (m : (i : Fin D) → Fin i.val → R) :
    Matrix (Fin D) (Fin D) R := fun i j =>
  ∑ k : Fin i.val, if earlierSlot i k = j then m i k else 0
theorem earlierSlotMatrix_strict (m : (i : Fin D) → Fin i.val → R)
    (i j : Fin D) (hij : i ≤ j) : earlierSlotMatrix m i j = 0 := by
  classical
  have hne (k : Fin i.val) : earlierSlot i k ≠ j := by
    intro heq
    have hval := congrArg Fin.val heq
    have hi := k.isLt
    change k.val = j.val at hval
    change i.val ≤ j.val at hij
    omega
  simp [earlierSlotMatrix, hne]
theorem earlierSlotMatrix_mulVec (m : (i : Fin D) → Fin i.val → R)
    (x : Fin D → R) (i : Fin D) :
    (earlierSlotMatrix m).mulVec x i = ∑ k : Fin i.val, m i k * x (earlierSlot i k) := by
  classical
  simp only [earlierSlotMatrix, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [ite_mul, zero_mul]
  simp
theorem det_one_sub_strictLower (M : Matrix (Fin D) (Fin D) R)
    (hM : ∀ i j, i ≤ j → M i j = 0) : (1 - M).det = 1 := by
  have htri : (1 - M).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [Matrix.sub_apply, hM i j hij.le, Matrix.one_apply_ne hij.ne]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  simp [Matrix.sub_apply, hM i i le_rfl]
variable {σ : Type*}
noncomputable def polynomialMatrixAction (M : Matrix (Fin D) (Fin D) R)
    (C₀ : Fin D → MvPolynomial σ R) : Fin D → MvPolynomial σ R :=
  fun i => ∑ j, M i j • C₀ j
theorem polynomialMatrixAction_degree (M : Matrix (Fin D) (Fin D) R)
    (C₀ : Fin D → MvPolynomial σ R) {h : ℕ}
    (hC : ∀ i, C₀ i ∈ weightedSupportLE (fun _ : σ => 1) h) :
    ∀ i, polynomialMatrixAction M C₀ i ∈ weightedSupportLE (fun _ : σ => 1) h := by
  intro i
  exact (weightedSupportLE _ _).sum_mem
    (fun j _ => (weightedSupportLE _ _).smul_mem _ (hC j))
theorem polynomialMatrixAction_eval (M : Matrix (Fin D) (Fin D) R)
    (C₀ : Fin D → MvPolynomial σ R) (t : σ → R) :
    (fun i => aeval t (polynomialMatrixAction M C₀ i)) =
      M.mulVec (fun i => aeval t (C₀ i)) := by
  ext i
  simp [polynomialMatrixAction, Matrix.mulVec, dotProduct]
theorem polynomial_affine_origin (M : Matrix (Fin D) (Fin D) R)
    (hM : ∀ i j, i ≤ j → M i j = 0)
    (C₀ : Fin D → MvPolynomial σ R) {h : ℕ}
    (hC : ∀ i, C₀ i ∈ weightedSupportLE (fun _ : σ => 1) h) :
    ∃ P : Fin D → MvPolynomial σ R,
      (∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) h) ∧
      ∀ t : σ → R, (1 - M).mulVec (fun i => aeval t (P i)) =
        (fun i => aeval t (C₀ i)) := by
  refine ⟨polynomialMatrixAction (1 - M)⁻¹ C₀,
    polynomialMatrixAction_degree _ C₀ hC, ?_⟩
  intro t
  rw [polynomialMatrixAction_eval, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (by rw [det_one_sub_strictLower M hM]; exact isUnit_one),
    Matrix.one_mulVec]
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
open scoped BigOperators
namespace PolynomialSlots
variable {σ : Type*} {D E : ℕ} {w : Fin (D + E) → ℕ}
theorem lowest_prefix_slotAffine (A : PolynomialSlots σ (D + E) w)
    {h : ℕ} (hh : 0 < h) (hw : ∀ i : Fin D, w (i.castAdd E) = h) (i : Fin D) :
    SlotAffine h (A.center (i.castAdd E)) := by
  apply slotAffine_of_weightedSupport hh
  have hweight : patchVariableWeight w (i.castAdd E) =
      lowestSlotWeight (σ := σ) (τ := Fin i.val) h := by
    funext v
    cases v with
    | inl a => rfl
    | inr j =>
      exact hw ⟨j.val, lt_trans j.isLt i.isLt⟩
  rw [← hweight, ← hw i]
  exact A.degree (i.castAdd E)
theorem exists_lowest_affine_prefix (A : PolynomialSlots σ (D + E) w)
    {h : ℕ} (hh : 0 < h) (hw : ∀ i : Fin D, w (i.castAdd E) = h) :
    ∃ (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i j, i ≤ j → M i j = 0)
      (P : Fin D → MvPolynomial σ ℝ),
      (∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) h) ∧
      ∀ t : σ → ℝ, (A.slots t).takePrefix =
        TriangularSlots.affineBlock M hM (fun i => aeval t (P i)) := by
  classical
  have hrows := A.lowest_prefix_slotAffine hh hw
  choose C₀ m hC hrow using hrows
  let M := earlierSlotMatrix m
  have hM : ∀ i j, i ≤ j → M i j = 0 := earlierSlotMatrix_strict m
  have hcenter (t : σ → ℝ) (x : Fin D → ℝ) (i : Fin D) :
      (A.slots t).takePrefix.center x i = aeval t (C₀ i) + M.mulVec x i := by
    change aeval (Sum.elim t (fun j =>
      Fin.append x 0 (earlierSlot (i.castAdd E) j))) (A.center (i.castAdd E)) = _
    have hargs : (fun j : Fin i.val => Fin.append x 0 (earlierSlot (i.castAdd E) j)) =
        (fun j => x (earlierSlot i j)) := by
      funext j
      change Fin.append x 0 ((earlierSlot i j).castAdd E) = _
      exact Fin.append_left _ _ _
    calc
      _ = aeval (Sum.elim t (fun j => x (earlierSlot i j))) (A.center (i.castAdd E)) :=
        congrArg (fun f : Fin i.val → ℝ => aeval (Sum.elim t f) (A.center (i.castAdd E))) hargs
      _ = aeval t (C₀ i) + ∑ j, m i j * x (earlierSlot i j) := hrow i t _
      _ = _ := congrArg (fun z => aeval t (C₀ i) + z) (earlierSlotMatrix_mulVec m x i).symm
  obtain ⟨P, hP, hsolve⟩ := polynomial_affine_origin M hM C₀ hC
  refine ⟨M, hM, P, hP, ?_⟩
  intro t
  apply TriangularSlots.ext
  intro x i
  rw [hcenter]
  change aeval t (C₀ i) + M.mulVec x i =
    aeval t (P i) + M.mulVec (x - fun j => aeval t (P j)) i
  rw [Matrix.mulVec_sub]
  have hs := hsolve t
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hs
  have hi := congrFun hs i
  simp only [Pi.sub_apply] at hi ⊢
  linarith
end PolynomialSlots
namespace PolynomialPatch
variable {σ : Type*} {s D E h : ℕ}
structure LowestLayerModel (A : PolynomialPatch σ s (D + E)) (h : ℕ) where
  matrix : Matrix (Fin D) (Fin D) ℝ
  strict : ∀ i j, i ≤ j → matrix i j = 0
  origin : Fin D → MvPolynomial σ ℝ
  degree : ∀ i, origin i ∈ weightedSupportLE (fun _ : σ => 1) h
  weights : ∀ i : Fin D, A.weight (i.castAdd E) = h
  form_eq : ∀ t : σ → ℝ, (A.form.slots t).takePrefix =
    TriangularSlots.affineBlock matrix strict (fun i => aeval t (origin i))
theorem nonempty_lowestLayerModel (A : PolynomialPatch σ s (D + E))
    (hh : 0 < h) (hw : ∀ i : Fin D, A.weight (i.castAdd E) = h) :
    Nonempty (A.LowestLayerModel h) := by
  obtain ⟨M, hM, P, hP, heq⟩ := A.form.exists_lowest_affine_prefix hh hw
  exact ⟨⟨M, hM, P, hP, hw, heq⟩⟩
noncomputable def lowestLayerModel (A : PolynomialPatch σ s (D + E))
    (hh : 0 < h) (hw : ∀ i : Fin D, A.weight (i.castAdd E) = h) :
    A.LowestLayerModel h := Classical.choice (A.nonempty_lowestLayerModel hh hw)
theorem LowestLayerModel.exists_freeze (A : PolynomialPatch σ s (D + E))
    (L : A.LowestLayerModel h) (U : Set (σ → ℝ))
    (I : Fin D → MvPolynomial σ ℝ) (v : (σ → ℝ) → Fin D → ℤ)
    (hI : ∀ i, I i ∈ weightedSupportLE (fun _ : σ => 1) h)
    (hint : ∀ t ∈ U, ∀ i, aeval t (I i) = (v t i : ℝ))
    (t₀ : σ → ℝ) (ht₀ : t₀ ∈ U) (bref : Fin (D + E) → ℤ)
    (href : A.kernel.value ((A.form.slots t₀).residual bref) ≠ 0)
    {ε : ℝ} (hε : ε < 1 / 12)
    (hosc : ∀ t ∈ U, ‖(1 - L.matrix).mulVec
      ((fun i => aeval t (L.origin i) - aeval t (I i)) -
        (fun i => aeval t₀ (L.origin i) - aeval t₀ (I i)))‖ ≤ ε) :
    ∃ F : PolynomialPatch σ s E, F.kernel.lip = A.kernel.lip ∧
      (∀ i, F.weight i = A.weight (i.natAdd D)) ∧
      ∀ t ∈ U, dist (A.value t) (F.value t) ≤ A.kernel.lip * ε := by
  apply A.exists_freeze_affine_layer L.matrix L.strict U
    (fun t i => aeval t (L.origin i)) I v
    (fun i => by rw [L.weights i]; exact hI i) hint
    (fun t _ => L.form_eq t) t₀ ht₀ bref href hε
  exact hosc
end PolynomialPatch
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
variable {d : ℕ}
theorem earlierSlotMatrix_apply_lt {R : Type*} [CommRing R]
    (m : (i : Fin d) → Fin i.val → R) (i j : Fin d) (hji : j < i) :
    earlierSlotMatrix m i j = m i ⟨j.val, hji⟩ := by
  classical
  unfold earlierSlotMatrix
  rw [Finset.sum_eq_single (⟨j.val, hji⟩ : Fin i.val)]
  · simp [earlierSlot]
  · intro k _ hk
    apply if_neg
    intro heq
    apply hk
    exact Fin.ext (congrArg (fun t : Fin d => t.val) heq)
  · simp
theorem unitLower_mulVec {R : Type*} [CommRing R]
    (T : Matrix (Fin d) (Fin d) R) (htri : T.IsLowerTriangular)
    (hdiag : ∀ i, T i i = 1) (v : Fin d → R) (i : Fin d) :
    T.mulVec v i = v i + ∑ k : Fin i.val, T i (earlierSlot i k) * v (earlierSlot i k) := by
  classical
  have hT : T = 1 + earlierSlotMatrix (fun i k => T i (earlierSlot i k)) := by
    ext a b
    by_cases hba : b < a
    · rw [Matrix.add_apply, Matrix.one_apply_ne hba.ne.symm,
        earlierSlotMatrix_apply_lt _ a b hba, zero_add]
      rfl
    · rw [Matrix.add_apply, earlierSlotMatrix_strict _ a b (le_of_not_gt hba), add_zero]
      by_cases hab : a = b
      · subst b
        simp [hdiag]
      · have hablt : a < b := lt_of_le_of_ne (le_of_not_gt hba) hab
        rw [htri hablt, Matrix.one_apply_ne hab]
  conv_lhs =>
    rw [hT, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, earlierSlotMatrix_mulVec]
noncomputable def reducedLatticeColumn (T : Matrix (Fin d) (Fin d) ℝ)
    (j i : Fin d) : ℤ :=
  if i < j then 0 else if i = j then 1 else
    -round (∑ k : Fin i.val,
      T i (earlierSlot i k) * (reducedLatticeColumn T j (earlierSlot i k) : ℝ))
termination_by i.val
decreasing_by exact k.isLt
noncomputable def triangularReductionMatrix (T : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℤ := fun i j => reducedLatticeColumn T j i
theorem triangularReductionMatrix_above (T : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) (hij : i < j) : triangularReductionMatrix T i j = 0 := by
  unfold triangularReductionMatrix
  rw [reducedLatticeColumn]
  simp only [if_pos hij]
theorem triangularReductionMatrix_diag (T : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) : triangularReductionMatrix T i i = 1 := by
  unfold triangularReductionMatrix
  rw [reducedLatticeColumn]
  simp
theorem triangularReductionMatrix_det (T : Matrix (Fin d) (Fin d) ℝ) :
    (triangularReductionMatrix T).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (triangularReductionMatrix_above T)]
  exact Finset.prod_eq_one (fun i _ => triangularReductionMatrix_diag T i)
noncomputable def reducedTriangularMatrix (T : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  T * (triangularReductionMatrix T).map (Int.castRingHom ℝ)
theorem reducedTriangularMatrix_entry (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (i j : Fin d) :
    reducedTriangularMatrix T i j = (triangularReductionMatrix T i j : ℝ) +
      ∑ k : Fin i.val, T i (earlierSlot i k) *
        (triangularReductionMatrix T (earlierSlot i k) j : ℝ) := by
  exact unitLower_mulVec T htri hdiag (fun k => (triangularReductionMatrix T k j : ℝ)) i
theorem reducedTriangularMatrix_above (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (i j : Fin d)
    (hij : i < j) : reducedTriangularMatrix T i j = 0 := by
  rw [reducedTriangularMatrix_entry T htri hdiag,
    triangularReductionMatrix_above T i j hij, Int.cast_zero, zero_add]
  apply Finset.sum_eq_zero
  intro k _
  rw [triangularReductionMatrix_above T (earlierSlot i k) j
    (lt_trans (show earlierSlot i k < i from k.isLt) hij), Int.cast_zero, mul_zero]
theorem reducedTriangularMatrix_diag (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (i : Fin d) :
    reducedTriangularMatrix T i i = 1 := by
  rw [reducedTriangularMatrix_entry T htri hdiag, triangularReductionMatrix_diag,
    Int.cast_one]
  have hz : (∑ k : Fin i.val, T i (earlierSlot i k) *
      (triangularReductionMatrix T (earlierSlot i k) i : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [triangularReductionMatrix_above T (earlierSlot i k) i k.isLt,
      Int.cast_zero, mul_zero]
  rw [hz, add_zero]
theorem reducedTriangularMatrix_lower_bound (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (i j : Fin d)
    (hji : j < i) : |reducedTriangularMatrix T i j| ≤ 1 / 2 := by
  rw [reducedTriangularMatrix_entry T htri hdiag]
  have hu : triangularReductionMatrix T i j =
      -round (∑ k : Fin i.val, T i (earlierSlot i k) *
        (triangularReductionMatrix T (earlierSlot i k) j : ℝ)) := by
    unfold triangularReductionMatrix
    rw [reducedLatticeColumn]
    simp only [if_neg (not_lt_of_ge hji.le), if_neg hji.ne.symm]
  rw [hu, Int.cast_neg, neg_add_eq_sub]
  exact abs_sub_round _
theorem reducedTriangularMatrix_bound (T : Matrix (Fin d) (Fin d) ℝ)
    (htri : T.IsLowerTriangular) (hdiag : ∀ i, T i i = 1) (i j : Fin d) :
    |reducedTriangularMatrix T i j| ≤ 1 := by
  rcases lt_trichotomy i j with h | h | h
  · simp [reducedTriangularMatrix_above T htri hdiag i j h]
  · subst j
    simp [reducedTriangularMatrix_diag T htri hdiag]
  · exact (reducedTriangularMatrix_lower_bound T htri hdiag i j h).trans (by norm_num)
end Erdos3
end
section
namespace Erdos3
open scoped NNReal BigOperators
variable {d : ℕ}
theorem bounded_matrix_mulVec_lipschitz (T : Matrix (Fin d) (Fin d) ℝ)
    (hT : ∀ i j, |T i j| ≤ 1) : LipschitzWith (d : ℝ≥0) T.mulVec := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (T.mulVec x) (T.mulVec y) ≤ (d : ℝ) * dist x y
  apply (dist_pi_le_iff (mul_nonneg (Nat.cast_nonneg d) dist_nonneg)).mpr
  intro i
  simp only [Real.dist_eq, Matrix.mulVec, dotProduct]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, |T i j * x j - T i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, dist x y := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub, abs_mul]
      have hj : |x j - y j| ≤ dist x y := by
        simpa only [Real.dist_eq] using dist_le_pi_dist x y j
      exact (mul_le_mul (hT i j) hj (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (d : ℝ) * dist x y := by simp
end Erdos3
end
section
namespace Erdos3
open scoped NNReal BigOperators
variable {d : ℕ}
theorem integerMatrix_cast_mul_inv (U : Matrix (Fin d) (Fin d) ℤ)
    (hU : IsUnit U.det) :
    U.map (Int.castRingHom ℝ) * U⁻¹.map (Int.castRingHom ℝ) = 1 := by
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv U hU]
  exact Matrix.map_one _ (map_zero (Int.castRingHom ℝ)) (map_one (Int.castRingHom ℝ))
theorem real_basis_change_residual (T : Matrix (Fin d) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℤ) (hU : IsUnit U.det) (x y : Fin d → ℝ) :
    T.mulVec (x - (U.map (Int.castRingHom ℝ)).mulVec y) =
      (T * U.map (Int.castRingHom ℝ)).mulVec
        ((U⁻¹.map (Int.castRingHom ℝ)).mulVec x - y) := by
  conv_rhs =>
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      integerMatrix_cast_mul_inv U hU, Matrix.one_mulVec]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped fwdDiff
theorem norm_fwdDiff_iter_le_local {V : Type*} [SeminormedAddCommGroup V]
    (f : ℕ → V) (n x : ℕ) {ε : ℝ}
    (h : ∀ k ≤ n, ‖f (x + k)‖ ≤ ε) : ‖(fwdDiff 1)^[n] f x‖ ≤ (2 : ℝ) ^ n * ε := by
  induction n generalizing x with
  | zero => simpa using h 0 (by omega)
  | succ n ih =>
    have hleft : ‖(fwdDiff 1)^[n] f (x + 1)‖ ≤ (2 : ℝ) ^ n * ε := by
      apply ih
      intro k hk
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (k + 1) (by omega)
    have hright : ‖(fwdDiff 1)^[n] f x‖ ≤ (2 : ℝ) ^ n * ε :=
      ih x (fun k hk => h k (by omega))
    rw [Function.iterate_succ_apply']
    change ‖(fwdDiff 1)^[n] f (x + 1) - (fwdDiff 1)^[n] f x‖ ≤ _
    exact (norm_sub_le _ _).trans (by rw [pow_succ]; linarith)
theorem fwdDiff_iter_sub {V : Type*} [AddCommGroup V]
    (f g : ℕ → V) (n x : ℕ) :
    (fwdDiff 1)^[n] (fun k => f k - g k) x = (fwdDiff 1)^[n] f x - (fwdDiff 1)^[n] g x := by
  simp only [fwdDiff_iter_eq_sum_shift, smul_sub, Finset.sum_sub_distrib]
theorem fwdDiff_iter_intCast (g : ℕ → ℤ) (n x : ℕ) :
    (fwdDiff 1)^[n] (fun k => (g k : ℝ)) x = ((fwdDiff 1)^[n] g x : ℤ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, Int.cast_sub]
theorem fwdDiff_iter_natCast (f : ℝ → ℝ) (n x : ℕ) :
    (fwdDiff 1)^[n] (fun k : ℕ => f k) x = (fwdDiff (1 : ℝ))^[n] f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, Nat.cast_add, Nat.cast_one]
theorem integer_fwdDiff_eq_zero_of_close (g : ℕ → ℤ) (f : ℕ → ℝ) (n x : ℕ)
    {ε : ℝ} (hsmall : (2 : ℝ) ^ n * ε < 1)
    (happrox : ∀ k ≤ n, ‖(g (x + k) : ℝ) - f (x + k)‖ ≤ ε)
    (hf : (fwdDiff 1)^[n] f x = 0) : (fwdDiff 1)^[n] g x = 0 := by
  have hbound := norm_fwdDiff_iter_le_local (fun k => (g k : ℝ) - f k) n x happrox
  rw [fwdDiff_iter_sub, fwdDiff_iter_intCast, hf, sub_zero] at hbound
  have habs : |(((fwdDiff 1)^[n] g x : ℤ) : ℝ)| < 1 := by
    simpa only [Real.norm_eq_abs] using hbound.trans_lt hsmall
  have hleft : (-1 : ℤ) < (fwdDiff 1)^[n] g x := by exact_mod_cast (abs_lt.mp habs).1
  have hright : (fwdDiff 1)^[n] g x < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
  omega
theorem integer_polynomial_lift_differences (P : Polynomial ℝ) (g : ℕ → ℤ)
    {s N : ℕ} {ε : ℝ} (hdegree : P.natDegree ≤ s)
    (hsmall : (2 : ℝ) ^ (s + 1) * ε < 1)
    (happrox : ∀ n < N, ‖(g n : ℝ) - P.eval (n : ℝ)‖ ≤ ε) :
    ∀ x, x + s + 1 < N → (fwdDiff 1)^[s + 1] g x = 0 := by
  intro x hx
  apply integer_fwdDiff_eq_zero_of_close g (fun n => P.eval n) (s + 1) x hsmall
  · intro k hk
    exact happrox (x + k) (by omega)
  · rw [fwdDiff_iter_natCast P.eval]
    have hzero := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := P) (by omega : P.natDegree < s + 1)
    exact congrFun hzero (x : ℝ)
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators fwdDiff
theorem fwdDiff_iter_eq_zero_of_local {V : Type*} [AddCommGroup V]
    (g : ℕ → V) {d N : ℕ}
    (hzero : ∀ x, x + d < N → (fwdDiff 1)^[d] g x = 0)
    (k : ℕ) (hk : d ≤ k) : ∀ x, x + k < N → (fwdDiff 1)^[k] g x = 0 := by
  induction k, hk using Nat.le_induction with
  | base => exact hzero
  | succ k hk ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    change (fwdDiff 1)^[k] g (x + 1) - (fwdDiff 1)^[k] g x = 0
    rw [ih (x + 1) (by omega), ih x (by omega), sub_self]
theorem finite_interval_newton_formula (g : ℕ → ℤ) {s N : ℕ}
    (hzero : ∀ x, x + s + 1 < N → (fwdDiff 1)^[s + 1] g x = 0)
    (n : ℕ) (hn : n < N) :
    g n = ∑ k ∈ Finset.range (s + 1), (n.choose k : ℤ) * (fwdDiff 1)^[k] g 0 := by
  have hnewton := shift_eq_sum_fwdDiff_iter 1 g n 0
  simp only [nsmul_eq_mul, Nat.cast_id, mul_one, zero_add] at hnewton
  rw [hnewton]
  by_cases hns : n ≤ s
  · apply Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ s + 1))
    intro k _ hk
    have hnk : n < k := by simp only [Finset.mem_range] at hk; omega
    simp [Nat.choose_eq_zero_of_lt hnk]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega : s + 1 ≤ n + 1))
    intro k hk hks
    have hsk : s + 1 ≤ k := by simpa only [Finset.mem_range, not_lt] using hks
    have hkN : 0 + k < N := by have := Finset.mem_range.mp hk; omega
    have hz := fwdDiff_iter_eq_zero_of_local g (d := s + 1)
      (fun x hx => hzero x (by omega)) k hsk 0 hkN
    simp [hz]
noncomputable def integerNewtonPolynomial (s : ℕ) (c : ℕ → ℤ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (s + 1),
    Polynomial.C ((c k : ℝ) / (k.factorial : ℝ)) * descPochhammer ℝ k
theorem integerNewtonPolynomial_natDegree_le (s : ℕ) (c : ℕ → ℤ) :
    (integerNewtonPolynomial s c).natDegree ≤ s := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
theorem integerNewtonPolynomial_eval_nat (s n : ℕ) (c : ℕ → ℤ) :
    (integerNewtonPolynomial s c).eval (n : ℝ) =
      ((∑ k ∈ Finset.range (s + 1), (n.choose k : ℤ) * c k : ℤ) : ℝ) := by
  simp only [integerNewtonPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.cast_choose_eq_descPochhammer_div (K := ℝ)]
  ring
theorem integerNewtonPolynomial_integer_valued (s n : ℕ) (c : ℕ → ℤ) :
    ∃ z : ℤ, (integerNewtonPolynomial s c).eval (n : ℝ) = z :=
  ⟨_, integerNewtonPolynomial_eval_nat s n c⟩
theorem exists_integer_polynomial_of_local_differences (g : ℕ → ℤ) {s N : ℕ}
    (hzero : ∀ x, x + s + 1 < N → (fwdDiff 1)^[s + 1] g x = 0) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ s ∧
      (∀ n : ℕ, ∃ z : ℤ, Q.eval (n : ℝ) = z) ∧
      ∀ n < N, Q.eval (n : ℝ) = (g n : ℝ) := by
  refine ⟨integerNewtonPolynomial s (fun index => (fwdDiff 1)^[index] g 0),
    integerNewtonPolynomial_natDegree_le _ _,
    fun n => integerNewtonPolynomial_integer_valued _ n _, ?_⟩
  intro n hn
  rw [integerNewtonPolynomial_eval_nat, ← finite_interval_newton_formula g hzero n hn]
theorem exists_integer_polynomial_lift (P : Polynomial ℝ) (g : ℕ → ℤ)
    {s N : ℕ} {ε : ℝ} (hdegree : P.natDegree ≤ s)
    (hsmall : (2 : ℝ) ^ (s + 1) * ε < 1)
    (happrox : ∀ n < N, ‖(g n : ℝ) - P.eval (n : ℝ)‖ ≤ ε) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ s ∧
      (∀ n : ℕ, ∃ z : ℤ, Q.eval (n : ℝ) = z) ∧
      (∀ n < N, Q.eval (n : ℝ) = (g n : ℝ)) ∧
      ∀ n < N, ‖Q.eval (n : ℝ) - P.eval (n : ℝ)‖ ≤ ε := by
  obtain ⟨Q, hdeg, hint, heq⟩ := exists_integer_polynomial_of_local_differences g
    (integer_polynomial_lift_differences P g hdegree hsmall happrox)
  refine ⟨Q, hdeg, hint, heq, ?_⟩
  intro n hn
  rw [heq n hn]
  exact happrox n hn
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
variable {σ R : Type*} [Unique σ] [CommRing R]
theorem singleParameter_natDegree_le {p : MvPolynomial σ R} {h : ℕ}
    (hp : p ∈ weightedSupportLE (fun _ : σ => 1) h) :
    (uniqueAlgEquiv R σ p).natDegree ≤ h := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_uniqueAlgEquiv]
  by_contra hne
  have hbound := hp (mem_support_iff.mpr hne)
  change Finsupp.weight (fun _ : σ => 1) (Finsupp.single default n) ≤ h at hbound
  simp only [Finsupp.weight_single, smul_eq_mul, mul_one] at hbound
  omega
theorem singleParameter_symm_degree {p : Polynomial R} {h : ℕ}
    (hp : p.natDegree ≤ h) :
    (uniqueAlgEquiv R σ).symm p ∈ weightedSupportLE (fun _ : σ => 1) h := by
  intro α hα
  have hne := mem_support_iff.mp hα
  change ((uniqueAlgEquiv R σ).symm p).coeff α ≠ 0 at hne
  rw [coeff_uniqueAlgEquiv_symm] at hne
  have hbound := (Polynomial.le_natDegree_of_ne_zero hne).trans hp
  change Finsupp.weight (fun _ : σ => 1) α ≤ h
  rw [Finsupp.unique_single α, Finsupp.weight_single]
  simpa only [smul_eq_mul, mul_one] using hbound
theorem singleParameter_eval (p : MvPolynomial σ R) (x : R) :
    (uniqueAlgEquiv R σ p).eval x = aeval (fun _ : σ => x) p := by
  exact eval₂_const_uniqueAlgEquiv (φ := RingHom.id R)
theorem singleParameter_symm_eval (p : Polynomial R) (x : R) :
    aeval (fun _ : σ => x) ((uniqueAlgEquiv R σ).symm p) = p.eval x := by
  exact eval₂_const_uniqueAlgEquiv_symm (φ := RingHom.id R)
theorem exists_singleParameter_integer_lift (P : MvPolynomial σ ℝ) (g : ℕ → ℤ)
    {h N : ℕ} {ε : ℝ}
    (hdegree : P ∈ weightedSupportLE (fun _ : σ => 1) h)
    (hsmall : (2 : ℝ) ^ (h + 1) * ε < 1)
    (happrox : ∀ n < N, ‖(g n : ℝ) - aeval (fun _ => (n : ℝ)) P‖ ≤ ε) :
    ∃ Q : MvPolynomial σ ℝ,
      Q ∈ weightedSupportLE (fun _ : σ => 1) h ∧
      (∀ n : ℕ, ∃ z : ℤ, aeval (fun _ => (n : ℝ)) Q = z) ∧
      (∀ n < N, aeval (fun _ => (n : ℝ)) Q = (g n : ℝ)) ∧
      ∀ n < N, ‖aeval (fun _ => (n : ℝ)) Q - aeval (fun _ => (n : ℝ)) P‖ ≤ ε := by
  obtain ⟨Q, hQ, hint, heq, hclose⟩ := exists_integer_polynomial_lift
    (uniqueAlgEquiv ℝ σ P) g (singleParameter_natDegree_le hdegree) hsmall
    (by simpa only [singleParameter_eval] using happrox)
  refine ⟨(uniqueAlgEquiv ℝ σ).symm Q, singleParameter_symm_degree hQ, ?_, ?_, ?_⟩
  · simpa only [singleParameter_symm_eval] using hint
  · simpa only [singleParameter_symm_eval] using heq
  · simpa only [singleParameter_symm_eval, singleParameter_eval] using hclose
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open MvPolynomial
namespace PolynomialPatch.LowestLayerModel
variable {σ : Type*} {s D E h : ℕ} {A : PolynomialPatch σ s (D + E)}
    (L : A.LowestLayerModel h)
theorem residualMatrix_lower : (1 - L.matrix).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  simp [Matrix.sub_apply, Matrix.one_apply_ne hij.ne, L.strict i j hij.le]
theorem residualMatrix_diag (i : Fin D) : (1 - L.matrix) i i = 1 := by
  simp [Matrix.sub_apply, L.strict i i le_rfl]
noncomputable def integerChange : Matrix (Fin D) (Fin D) ℤ :=
  triangularReductionMatrix (1 - L.matrix)
theorem integerChange_det : L.integerChange.det = 1 :=
  triangularReductionMatrix_det (1 - L.matrix)
noncomputable def normalizedOrigin : Fin D → MvPolynomial σ ℝ :=
  polynomialMatrixAction (L.integerChange⁻¹.map (Int.castRingHom ℝ)) L.origin
theorem normalizedOrigin_degree (i : Fin D) :
    L.normalizedOrigin i ∈ weightedSupportLE (fun _ : σ => 1) h :=
  polynomialMatrixAction_degree _ L.origin L.degree i
theorem normalizedOrigin_residual (t : σ → ℝ) (y : Fin D → ℝ) :
    (1 - L.matrix).mulVec ((fun i => aeval t (L.origin i)) -
      (L.integerChange.map (Int.castRingHom ℝ)).mulVec y) =
      (reducedTriangularMatrix (1 - L.matrix)).mulVec
        ((fun i => aeval t (L.normalizedOrigin i)) - y) := by
  have hU : IsUnit L.integerChange.det := by rw [L.integerChange_det]; exact isUnit_one
  simpa only [normalizedOrigin, polynomialMatrixAction_eval, integerChange,
    reducedTriangularMatrix] using real_basis_change_residual (1 - L.matrix)
      L.integerChange hU (fun i => aeval t (L.origin i)) y
theorem exists_freeze_normalized (U : Set (σ → ℝ))
    (J : Fin D → MvPolynomial σ ℝ) (v : (σ → ℝ) → Fin D → ℤ)
    (hJ : ∀ i, J i ∈ weightedSupportLE (fun _ : σ => 1) h)
    (hint : ∀ t ∈ U, ∀ i, aeval t (J i) = (v t i : ℝ))
    (t₀ : σ → ℝ) (ht₀ : t₀ ∈ U) (bref : Fin (D + E) → ℤ)
    (href : A.kernel.value ((A.form.slots t₀).residual bref) ≠ 0)
    {ε : ℝ} (hε : (D : ℝ) * ε < 1 / 12)
    (hosc : ∀ t ∈ U, ‖(fun i => aeval t (L.normalizedOrigin i) - aeval t (J i)) -
      (fun i => aeval t₀ (L.normalizedOrigin i) - aeval t₀ (J i))‖ ≤ ε) :
    ∃ F : PolynomialPatch σ s E, F.kernel.lip = A.kernel.lip ∧
      (∀ i, F.weight i = A.weight (i.natAdd D)) ∧
      ∀ t ∈ U, dist (A.value t) (F.value t) ≤ A.kernel.lip * ((D : ℝ) * ε) := by
  let I := polynomialMatrixAction (L.integerChange.map (Int.castRingHom ℝ)) J
  let w (t : σ → ℝ) := L.integerChange.mulVec (v t)
  have hI : ∀ i, I i ∈ weightedSupportLE (fun _ : σ => 1) h :=
    polynomialMatrixAction_degree _ J hJ
  have hIeval : ∀ t ∈ U, ∀ i, aeval t (I i) = (w t i : ℝ) := by
    intro t ht i
    have heval := congrFun (polynomialMatrixAction_eval
      (L.integerChange.map (Int.castRingHom ℝ)) J t) i
    change aeval t (I i) = _ at heval
    rw [heval]
    simp only [hint t ht]
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) L.integerChange (v t) i).symm
  have hres (t : σ → ℝ) :
      (1 - L.matrix).mulVec (fun i => aeval t (L.origin i) - aeval t (I i)) =
        (reducedTriangularMatrix (1 - L.matrix)).mulVec
          (fun i => aeval t (L.normalizedOrigin i) - aeval t (J i)) := by
    change (1 - L.matrix).mulVec ((fun i => aeval t (L.origin i)) -
      (fun i => aeval t (polynomialMatrixAction _ J i))) = _
    rw [polynomialMatrixAction_eval]
    exact L.normalizedOrigin_residual t (fun i => aeval t (J i))
  apply L.exists_freeze A U I w hI hIeval t₀ ht₀ bref href hε
  intro t ht
  rw [Matrix.mulVec_sub, hres t, hres t₀, ← dist_eq_norm]
  have hbound := (bounded_matrix_mulVec_lipschitz
    (reducedTriangularMatrix (1 - L.matrix))
    (reducedTriangularMatrix_bound (1 - L.matrix) L.residualMatrix_lower
      L.residualMatrix_diag)).dist_le_mul
        (fun i => aeval t (L.normalizedOrigin i) - aeval t (J i))
        (fun i => aeval t₀ (L.normalizedOrigin i) - aeval t₀ (J i))
  exact hbound.trans (mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using hosc t ht) (Nat.cast_nonneg D))
end PolynomialPatch.LowestLayerModel
end Erdos3
end
section
namespace Erdos3.PolynomialPatch.LowestLayerModel
open MvPolynomial
variable {σ τ : Type*} {s D E h : ℕ} {A : PolynomialPatch σ s (D + E)}
noncomputable def reparam (L : A.LowestLayerModel h)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) :
    (A.reparam f hf).LowestLayerModel h where
  matrix := L.matrix
  strict := L.strict
  origin i := aeval f (L.origin i)
  degree i := weightedSupportLE_aeval (fun _ : σ => 1) (fun _ : τ => 1) f hf (L.degree i)
  weights := L.weights
  form_eq t := by
    change ((A.form.reparam f hf).slots t).takePrefix = _
    rw [PolynomialSlots.reparam_slots, L.form_eq]
    simp only [MvPolynomial.comp_aeval_apply]
theorem reparam_normalizedOrigin (L : A.LowestLayerModel h)
    (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ a, f a ∈ weightedSupportLE (fun _ : τ => 1) 1) (i : Fin D) :
    (L.reparam f hf).normalizedOrigin i = aeval f (L.normalizedOrigin i) := by
  simp [normalizedOrigin, polynomialMatrixAction, reparam, integerChange]
noncomputable def onAffineLine (L : A.LowestLayerModel h) (a q : σ → ℝ) :
    (A.onAffineLine a q).LowestLayerModel h :=
  L.reparam (PolynomialPatch.affineLineParameters a q) (PolynomialPatch.affineLineParameters_degree a q)
theorem onAffineLine_normalizedOrigin_eval (L : A.LowestLayerModel h)
    (a q : σ → ℝ) (n : ℝ) (i : Fin D) :
    aeval (fun _ : Unit => n) ((L.onAffineLine a q).normalizedOrigin i) =
      aeval (fun j => a j + q j * n) (L.normalizedOrigin i) := by
  change aeval (fun _ : Unit => n) ((L.reparam _ _).normalizedOrigin i) = _
  rw [reparam_normalizedOrigin, MvPolynomial.comp_aeval_apply]
  have hargs : (fun j => aeval (fun _ : Unit => n) (PolynomialPatch.affineLineParameters a q j)) =
      (fun j => a j + q j * n) := by
    funext j
    simp [PolynomialPatch.affineLineParameters, MvPolynomial.aeval_eq_eval]
  rw [hargs]
end Erdos3.PolynomialPatch.LowestLayerModel
end
section
namespace Erdos3
open MvPolynomial
open scoped NNReal
def PatchKernel.zeroWithLip (d : ℕ) (L : ℝ≥0) : PatchKernel d where
  value _ := 0
  nonneg _ := le_rfl
  le_one _ := zero_le_one
  support _ h := (h rfl).elim
  lip := L
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_self]
    exact mul_nonneg L.coe_nonneg (dist_nonneg (x := x) (y := y))
namespace PolynomialPatch.LowestLayerModel
variable {s D E h : ℕ} {A : PolynomialPatch Unit s (D + E)}
theorem exists_freeze_normalized_cell_at (L : A.LowestLayerModel h)
    (g : ℕ → Fin D → ℤ) (z : Fin D → ℝ) {N n₀ : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : (2 : ℝ) ^ (h + 1) * δ < 1)
    (hfreeze : (D : ℝ) * (2 * δ) < 1 / 12)
    (hcell : ∀ n < N, ∀ i,
      ‖aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) - g n i - z i‖ ≤ δ)
    (hn₀ : n₀ < N) (bref : Fin (D + E) → ℤ)
    (href : A.kernel.value ((A.form.slots (fun _ => (n₀ : ℝ))).residual bref) ≠ 0) :
    ∃ F : PolynomialPatch Unit s E, F.kernel.lip = A.kernel.lip ∧
      (∀ i, F.weight i = A.weight (i.natAdd D)) ∧
      ∀ n < N, dist (A.value (fun _ => (n : ℝ))) (F.value (fun _ => (n : ℝ))) ≤
        A.kernel.lip * ((D : ℝ) * (2 * δ)) := by
  have hlift (i : Fin D) := exists_singleParameter_integer_lift
    (L.normalizedOrigin i - C (z i)) (fun n => g n i)
    ((weightedSupportLE _ _).sub_mem (L.normalizedOrigin_degree i)
      (weightedSupportLE_C _ _ _)) hsmall
    (show ∀ n < N, ‖(g n i : ℝ) - aeval (fun _ : Unit => (n : ℝ))
        (L.normalizedOrigin i - C (z i))‖ ≤ δ from by
      intro n hn
      simp only [map_sub, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rw [show (g n i : ℝ) - (aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) - z i) =
        -(aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) - g n i - z i) by ring,
        norm_neg]
      exact hcell n hn i)
  choose J hJ hJint hJeq hJclose using hlift
  let U : Set (Unit → ℝ) := {t | ∃ n < N, t = fun _ : Unit => (n : ℝ)}
  let v (t : Unit → ℝ) := g ⌊t ()⌋₊
  have hint : ∀ t ∈ U, ∀ i, aeval t (J i) = (v t i : ℝ) := by
    rintro t ⟨n, hn, rfl⟩ i
    simpa only [v, Nat.floor_natCast] using hJeq i n hn
  have hdist (n : ℕ) (hn : n < N) :
      dist (fun i => aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) -
        aeval (fun _ : Unit => (n : ℝ)) (J i)) z ≤ δ := by
    apply (dist_pi_le_iff hδ).mpr
    intro i
    rw [hJeq i n hn]
    simpa only [dist_eq_norm] using hcell n hn i
  have hosc : ∀ t ∈ U,
      ‖(fun i => aeval t (L.normalizedOrigin i) - aeval t (J i)) -
        (fun i => aeval (fun _ : Unit => (n₀ : ℝ)) (L.normalizedOrigin i) -
          aeval (fun _ : Unit => (n₀ : ℝ)) (J i))‖ ≤ 2 * δ := by
    rintro t ⟨n, hn, rfl⟩
    rw [← dist_eq_norm]
    calc
      _ ≤ dist (fun i => aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) -
            aeval (fun _ : Unit => (n : ℝ)) (J i)) z +
          dist z (fun i => aeval (fun _ : Unit => (n₀ : ℝ)) (L.normalizedOrigin i) -
            aeval (fun _ : Unit => (n₀ : ℝ)) (J i)) := dist_triangle _ _ _
      _ ≤ δ + δ := add_le_add (hdist n hn) (by simpa only [dist_comm] using hdist n₀ hn₀)
      _ = 2 * δ := by ring
  obtain ⟨F, hF, hweights, herror⟩ := L.exists_freeze_normalized U J v hJ hint
    (fun _ => (n₀ : ℝ)) ⟨n₀, hn₀, rfl⟩ bref href hfreeze hosc
  exact ⟨F, hF, hweights, fun n hn => herror (fun _ => (n : ℝ)) ⟨n, hn, rfl⟩⟩
theorem exists_freeze_normalized_cell (L : A.LowestLayerModel h)
    (g : ℕ → Fin D → ℤ) (z : Fin D → ℝ) {N : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : (2 : ℝ) ^ (h + 1) * δ < 1)
    (hfreeze : (D : ℝ) * (2 * δ) < 1 / 12)
    (hcell : ∀ n < N, ∀ i,
      ‖aeval (fun _ : Unit => (n : ℝ)) (L.normalizedOrigin i) - g n i - z i‖ ≤ δ) :
    ∃ F : PolynomialPatch Unit s E, F.kernel.lip = A.kernel.lip ∧
      (∀ i, F.weight i = A.weight (i.natAdd D)) ∧
      ∀ n < N, dist (A.value (fun _ => (n : ℝ))) (F.value (fun _ => (n : ℝ))) ≤
        A.kernel.lip * ((D : ℝ) * (2 * δ)) := by
  by_cases hex : ∃ n < N, ∃ b : Fin (D + E) → ℤ,
      A.kernel.value ((A.form.slots (fun _ => (n : ℝ))).residual b) ≠ 0
  · obtain ⟨n, hn, b, hb⟩ := hex
    exact L.exists_freeze_normalized_cell_at g z hδ hsmall hfreeze hcell hn b hb
  · let base := A.freezePrefix (fun _ : Fin D => (0 : MvPolynomial Unit ℝ))
      (fun _ => (weightedSupportLE _ _).zero_mem) (0 : Fin D → ℝ)
    let F : PolynomialPatch Unit s E := { base with kernel := PatchKernel.zeroWithLip E A.kernel.lip }
    have hF (t : Unit → ℝ) : F.value t = 0 := by
      apply (F.form.slots t).patchValue_eq_zero F.kernel
      intro b
      rfl
    have hA (n : ℕ) (hn : n < N) : A.value (fun _ => (n : ℝ)) = 0 := by
      apply (A.form.slots (fun _ => (n : ℝ))).patchValue_eq_zero A.kernel
      intro b
      exact not_ne_iff.mp (fun hb => hex ⟨n, hn, b, hb⟩)
    refine ⟨F, rfl, (fun _ => rfl), ?_⟩
    intro n hn
    rw [hA n hn, hF, dist_self]
    positivity
end PolynomialPatch.LowestLayerModel
end Erdos3
end
section
namespace Erdos3
open MvPolynomial
theorem PolynomialCoordinatePartitionBound.freeze_layer {h p : ℕ} {K : ℝ}
    (hpartition : PolynomialCoordinatePartitionBound.{0} h K p)
    {s D E N H : ℕ} (A : PolynomialPatch Unit s (D + E)) (L : A.LowestLayerModel h)
    (hH : 0 < H) (hscale : K * ((D : ℝ) + 1) ≤ H)
    (hsize : H ^ (p * (D + 1) ^ (2 * h)) ≤ N)
    (hsmall : (2 : ℝ) ^ (h + 1) * ((h : ℝ) / H) < 1)
    (hfreeze : (D : ℝ) * (2 * ((h : ℝ) / H)) < 1 / 12) :
    ∃ (Q : FiniteProgressionPartition N) (F : Q.Label → PolynomialPatch Unit s E),
      Fintype.card Q.Label * H ≤ 2 ^ h * N ∧
      ∀ i, (F i).kernel.lip = A.kernel.lip ∧
        (∀ j, (F i).weight j = A.weight (j.natAdd D)) ∧
        ∀ n < Q.length i,
          dist (A.value (fun _ => ((Q.start i + Q.step i * n : ℕ) : ℝ)))
            ((F i).value (fun _ => (n : ℝ))) ≤ A.kernel.lip * ((D : ℝ) * (2 * ((h : ℝ) / H))) := by
  let P := fun i => MvPolynomial.uniqueAlgEquiv ℝ Unit (L.normalizedOrigin i)
  have hP : ∀ i, (P i).natDegree ≤ h := fun i => singleParameter_natDegree_le (L.normalizedOrigin_degree i)
  obtain ⟨Q, z, m, hcount, herror⟩ := hpartition (Fin D) P hP N H hH
    (by simpa only [Fintype.card_fin] using hscale) (by simpa only [Fintype.card_fin] using hsize)
  have hcell (i : Q.Label) :
      ∃ F : PolynomialPatch Unit s E, F.kernel.lip = A.kernel.lip ∧
        (∀ j, F.weight j = A.weight (j.natAdd D)) ∧
        ∀ n < Q.length i,
          dist (A.value (fun _ => ((Q.start i + Q.step i * n : ℕ) : ℝ)))
            (F.value (fun _ => (n : ℝ))) ≤ A.kernel.lip * ((D : ℝ) * (2 * ((h : ℝ) / H))) := by
    let L' := L.onAffineLine (fun _ => (Q.start i : ℝ)) (fun _ => (Q.step i : ℝ))
    have hclose : ∀ n < Q.length i, ∀ j,
        ‖aeval (fun _ : Unit => (n : ℝ)) (L'.normalizedOrigin j) - m i n j - z i j‖ ≤ (h : ℝ) / H := by
      intro n hn j
      change ‖aeval (fun _ : Unit => (n : ℝ))
        ((L.onAffineLine _ _).normalizedOrigin j) - m i n j - z i j‖ ≤ _
      rw [PolynomialPatch.LowestLayerModel.onAffineLine_normalizedOrigin_eval]
      have he := herror i n hn j
      simpa only [P, singleParameter_eval, Nat.cast_add, Nat.cast_mul, Real.norm_eq_abs] using he
    obtain ⟨F, hFlip, hFweights, hFerr⟩ := L'.exists_freeze_normalized_cell (m i) (z i)
      (by positivity : 0 ≤ (h : ℝ) / H) hsmall hfreeze hclose
    refine ⟨F, hFlip, hFweights, ?_⟩
    intro n hn
    have he := hFerr n hn
    rw [PolynomialPatch.onAffineLine_value] at he
    change dist (A.value _) (F.value _) ≤ A.kernel.lip * _ at he
    simpa only [Nat.cast_add, Nat.cast_mul] using he
  choose F hFlip hFweights hFerr using hcell
  exact ⟨Q, F, hcount, fun i => ⟨hFlip i, hFweights i, hFerr i⟩⟩
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3.FiniteProgressionPartition
open scoped BigOperators
theorem exists_large_score_cell {N H : ℕ} (P : FiniteProgressionPartition N)
    (hN : 0 < N) (hH : 0 < H) (f B : ℕ → ℝ) (V : P.Label → ℕ → ℝ)
    {b σ ε C : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ) (hC : 0 < C)
    (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ n < N, B n ∈ Set.Icc (0 : ℝ) 1)
    (hsmall : 4 * ε ≤ σ) (hcount : (Fintype.card P.Label : ℝ) * H ≤ C * N)
    (hclose : ∀ i n, n < P.length i → dist (B (P.start i + P.step i * n)) (V i n) ≤ ε)
    (hscore : σ ≤ 𝔼 n : Fin N, (f n.val - b) * B n.val) :
    ∃ i, σ * H / (8 * C) ≤ P.length i ∧
      σ / 2 < 𝔼 n : Fin (P.length i), (f (P.start i + P.step i * n.val) - b) * V i n.val := by
  let : NeZero N := ⟨hN.ne'⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hcost : (Fintype.card P.Label : ℝ) * (σ * H / (8 * C)) / N ≤ σ / 8 := by
    apply (div_le_iff₀ hNR).mpr
    rw [show (Fintype.card P.Label : ℝ) * (σ * H / (8 * C)) =
      ((Fintype.card P.Label : ℝ) * H * σ) / (8 * C) by ring]
    apply (div_le_iff₀ (by positivity : 0 < 8 * C)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hcount hσ.le]
  have hg (n : Fin N) : (f n.val - b) * B n.val ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show f n.val - b ≤ 1 by linarith [(hf n.val n.isLt).2, hb.1])
      (hB n.val n.isLt).1
    nlinarith [(hB n.val n.isLt).2]
  obtain ⟨i, hlarge, hcell⟩ := exists_large_cell_score P.cell
    (fun n => (f n.val - b) * B n.val) (L := σ * H / (8 * C)) (τ := 3 * σ / 4)
    (by positivity) (by positivity) hg hscore (by simp only [Fintype.card_fin]; linarith)
  rw [P.card_cell] at hlarge
  have hlen : 0 < P.length i := by
    have hpos : (0 : ℝ) < σ * H / (8 * C) := by positivity
    have hlenR : (0 : ℝ) < P.length i := hpos.trans_le hlarge
    exact_mod_cast hlenR
  let : NeZero (P.length i) := ⟨hlen.ne'⟩
  have hcell' : 3 * σ / 4 < 𝔼 n : Fin (P.length i),
      (f (P.start i + P.step i * n.val) - b) * B (P.start i + P.step i * n.val) := by
    rw [P.expect_cell i (fun n => (f n - b) * B n)] at hcell
    exact hcell
  have hpoint (n : Fin (P.length i)) := weighted_score_le_of_close
    (hf _ (P.point_lt i n.isLt)) hb (hclose i n.val n.isLt)
  have hmean : (𝔼 n : Fin (P.length i),
      (f (P.start i + P.step i * n.val) - b) * B (P.start i + P.step i * n.val)) ≤
      (𝔼 n : Fin (P.length i), (f (P.start i + P.step i * n.val) - b) * V i n.val) + ε := by
    calc
      _ ≤ 𝔼 n : Fin (P.length i), ((f (P.start i + P.step i * n.val) - b) * V i n.val + ε) :=
        Finset.expect_le_expect fun n _ => hpoint n
      _ = _ := by rw [Finset.expect_add_distrib]; simp
  exact ⟨i, hlarge, by linarith⟩
end Erdos3.FiniteProgressionPartition
end
section
namespace Erdos3
open scoped BigOperators
theorem PolynomialCoordinatePartitionBound.layer_score_step {h p : ℕ} {K : ℝ}
    (hpartition : PolynomialCoordinatePartitionBound.{0} h K p)
    {s D E N H : ℕ} (A : PolynomialPatch Unit s (D + E)) (L : A.LowestLayerModel h)
    (hH : 0 < H) (hscale : K * ((D : ℝ) + 1) ≤ H)
    (hsize : H ^ (p * (D + 1) ^ (2 * h)) ≤ N)
    (hsmall : (2 : ℝ) ^ (h + 1) * ((h : ℝ) / H) < 1)
    (hfreeze : (D : ℝ) * (2 * ((h : ℝ) / H)) < 1 / 12)
    (f : ℕ → ℝ) (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    {b σ : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ)
    (hroom : 8 * (A.kernel.lip : ℝ) * D * h ≤ σ * H)
    (hscore : σ ≤ 𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) :
    ∃ (q a len : ℕ) (F : PolynomialPatch Unit s E), 0 < q ∧
      σ * H / (2 : ℝ) ^ (h + 3) ≤ len ∧ (∀ n < len, a + q * n < N) ∧
      F.kernel.lip = A.kernel.lip ∧ (∀ j, F.weight j = A.weight (j.natAdd D)) ∧
      σ / 2 < 𝔼 n : Fin len, (f (a + q * n.val) - b) * F.value (fun _ => (n.val : ℝ)) := by
  obtain ⟨Q, F, hcount, hproperties⟩ := hpartition.freeze_layer A L hH hscale hsize hsmall hfreeze
  have hN : 0 < N := (pow_pos hH _).trans_le hsize
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hcountR : (Fintype.card Q.Label : ℝ) * H ≤ (2 : ℝ) ^ h * N := by exact_mod_cast hcount
  have hroom' : 4 * ((A.kernel.lip : ℝ) * ((D : ℝ) * (2 * ((h : ℝ) / H)))) ≤ σ := by
    rw [show 4 * ((A.kernel.lip : ℝ) * ((D : ℝ) * (2 * ((h : ℝ) / H)))) =
      (8 * (A.kernel.lip : ℝ) * D * h) / H by ring]
    exact (div_le_iff₀ hHR).mpr hroom
  obtain ⟨i, hlarge, hretained⟩ := Q.exists_large_score_cell hN hH f
    (fun n => A.value (fun _ => (n : ℝ))) (fun i n => (F i).value (fun _ => (n : ℝ)))
    hb hσ (by positivity : 0 < (2 : ℝ) ^ h) hf (fun n _ => A.value_mem_Icc _)
    hroom' hcountR (fun i => (hproperties i).2.2) hscore
  refine ⟨Q.step i, Q.start i, Q.length i, F i, Q.step_pos i, ?_,
    (fun n hn => Q.point_lt i hn), (hproperties i).1, (hproperties i).2.1, hretained⟩
  have heq : (2 : ℝ) ^ (h + 3) = 8 * (2 : ℝ) ^ h := by rw [pow_add]; ring
  simpa only [heq] using hlarge
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
structure LayerResetScales (s r : ℕ) (L : ℝ) where
  threshold : ℕ → ℕ
  cellScale : ℕ → ℕ
  score : ℕ → ℝ
  constant : ℕ → ℝ
  exponent : ℕ → ℕ
  score_pos : ∀ h ≤ s + 1, 0 < score h
  constant_nonneg : ∀ h ≤ s, 0 ≤ constant h
  partition : ∀ h ≤ s, PolynomialCoordinatePartitionBound.{0} h (constant h) (exponent h)
  cell_pos : ∀ h ≤ s, 0 < cellScale h
  scale_bound : ∀ h ≤ s, constant h * ((r : ℝ) + 1) ≤ cellScale h
  power_bound : ∀ h ≤ s, cellScale h ^ (exponent h * (r + 1) ^ (2 * h)) ≤ threshold h
  lift_error : ∀ h ≤ s, (2 : ℝ) ^ (h + 1) * ((h : ℝ) / cellScale h) < 1
  freeze_error : ∀ h ≤ s, (r : ℝ) * (2 * ((h : ℝ) / cellScale h)) < 1 / 12
  score_error : ∀ h ≤ s, 8 * L * r * h ≤ score h * cellScale h
  score_next : ∀ h ≤ s, score (h + 1) ≤ score h / 2
  length_bound : ∀ h ≤ s, (threshold (h + 1) : ℝ) ≤
    score h * cellScale h / (2 : ℝ) ^ (h + 3)
end Erdos3
end
section
namespace Erdos3
def layerResetThreshold (s B T h : ℕ) : ℕ := T ^ ((2 * B) ^ (s + 1 - h))
def layerResetCellScale (s B T h : ℕ) : ℕ := T ^ (2 * (2 * B) ^ (s - h))
@[simp] theorem layerResetThreshold_terminal (s B T : ℕ) :
    layerResetThreshold s B T (s + 1) = T := by simp [layerResetThreshold]
theorem layerResetThreshold_pos {s B T h : ℕ} (hT : 0 < T) :
    0 < layerResetThreshold s B T h := pow_pos hT _
theorem layerResetThreshold_ge {s B T h : ℕ} (hB : 0 < B) (hT : 0 < T) :
    T ≤ layerResetThreshold s B T h := by
  exact (Nat.pow_one T).symm.trans_le
    (Nat.pow_le_pow_right hT (by exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (pow_pos (by omega) _))))
theorem layerResetCellScale_sq {s B T h : ℕ} :
    layerResetCellScale s B T h = (layerResetThreshold s B T (h + 1)) ^ 2 := by
  have heq : s + 1 - (h + 1) = s - h := by omega
  simp only [layerResetCellScale, layerResetThreshold, heq, ← pow_mul]
  congr 1
  omega
theorem layerResetCellScale_ge {s B T h : ℕ} (hB : 0 < B) (hT : 0 < T) :
    T ≤ layerResetCellScale s B T h := by
  rw [layerResetCellScale_sq]
  exact (layerResetThreshold_ge hB hT).trans
    ((Nat.pow_one _).symm.trans_le (Nat.pow_le_pow_right (layerResetThreshold_pos hT) (by omega)))
theorem layerResetCellScale_power {s B T h : ℕ} (hh : h ≤ s) :
    layerResetCellScale s B T h ^ B = layerResetThreshold s B T h := by
  have heq : s + 1 - h = (s - h) + 1 := by omega
  simp only [layerResetCellScale, layerResetThreshold, heq, ← pow_mul, pow_succ]
  congr 1
  ring
theorem layerReset_exponent_polynomial (s p r : ℕ) :
    (2 * (p * (r + 1) ^ (2 * s))) ^ s = (2 * p) ^ s * (r + 1) ^ (2 * s * s) := by
  rw [← mul_assoc, mul_pow, ← pow_mul]
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
namespace LayerResetScales
theorem reset_from {s r : ℕ} {L : ℝ} (S : LayerResetScales s r L)
    (m h : ℕ) (hh : 0 < h) (hlevel : h + m = s + 1)
    {d N : ℕ} (A : PolynomialPatch Unit s d) (hrank : d ≤ r)
    (hlip : (A.kernel.lip : ℝ) ≤ L) (hweight : ∀ i, h ≤ A.weight i)
    (hN : S.threshold h ≤ N) (f : ℕ → ℝ)
    (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hscore : S.score h ≤ 𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) :
    ∃ q a len : ℕ, 0 < q ∧ S.threshold (s + 1) ≤ len ∧
      (∀ n < len, a + q * n < N) ∧ b < 𝔼 n : Fin len, f (a + q * n.val) := by
  induction m generalizing h d N f with
  | zero =>
    have heq : h = s + 1 := by omega
    have hd : d = 0 := by
      by_contra hn
      have hi : 0 < d := Nat.pos_of_ne_zero hn
      have hlo := hweight ⟨0, hi⟩
      have hhi := A.weight_le ⟨0, hi⟩
      omega
    subst d
    have hNpos : 0 < N := by
      by_contra hn
      have hz : N = 0 := by omega
      subst N
      have hs := S.score_pos h (by omega)
      have hz : S.score h ≤ 0 := by simpa using hscore
      exact (not_le_of_gt hs) hz
    let : NeZero N := ⟨hNpos.ne'⟩
    have hc : 0 ≤ A.kernel.value 0 := by
      simpa only [PolynomialPatch.value_rank_zero] using (A.value_mem_Icc (fun _ => 0)).1
    have hmean : 0 < (𝔼 n : Fin N, f n.val) - b := by
      have hs := (S.score_pos h (by omega)).trans_le hscore
      simp only [PolynomialPatch.value_rank_zero, ← Finset.expect_mul,
        Finset.expect_sub_distrib, Fintype.expect_const] at hs
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hc)) hs
    refine ⟨1, 0, N, by omega, ?_, ?_, ?_⟩
    · simpa only [heq] using hN
    · intro n hn
      simpa using hn
    · simpa using (show b < 𝔼 n : Fin N, f n.val by linarith)
  | succ m ih =>
    have hhs : h ≤ s := by omega
    obtain ⟨D, hD, hhead, htail⟩ := monotone_weight_layer A.weight A.weight_mono hweight
    obtain ⟨E, rfl⟩ := Nat.exists_eq_add_of_le hD
    have hDr : D ≤ r := by omega
    have hDrR : (D : ℝ) ≤ r := by exact_mod_cast hDr
    have hscale : S.constant h * ((D : ℝ) + 1) ≤ S.cellScale h :=
      (mul_le_mul_of_nonneg_left (by linarith : (D : ℝ) + 1 ≤ r + 1)
        (S.constant_nonneg h hhs)).trans (S.scale_bound h hhs)
    have hsize : S.cellScale h ^ (S.exponent h * (D + 1) ^ (2 * h)) ≤ N := by
      apply le_trans (Nat.pow_le_pow_right (S.cell_pos h hhs)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hDr 1) _)))
      exact (S.power_bound h hhs).trans hN
    have hfreeze : (D : ℝ) * (2 * ((h : ℝ) / S.cellScale h)) < 1 / 12 :=
      (mul_le_mul_of_nonneg_right hDrR (by positivity)).trans_lt (S.freeze_error h hhs)
    have hroom : 8 * (A.kernel.lip : ℝ) * D * h ≤ S.score h * S.cellScale h := by
      apply le_trans _ (S.score_error h hhs)
      have hprod := mul_le_mul hlip hDrR (by positivity : (0 : ℝ) ≤ D)
        (A.kernel.lip.coe_nonneg.trans hlip)
      nlinarith [mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (α := ℝ) h)]
    let model := A.lowestLayerModel hh (fun i => hhead (i.castAdd E) i.isLt)
    obtain ⟨q, a, len, F, hq, hlen, hin, hFlip, hFw, hretained⟩ :=
      (S.partition h hhs).layer_score_step A model (S.cell_pos h hhs) hscale hsize
        (S.lift_error h hhs) hfreeze f hf hb (S.score_pos h (by omega)) hroom hscore
    have hnext : S.threshold (h + 1) ≤ len := by
      exact_mod_cast (S.length_bound h hhs).trans hlen
    have hw : ∀ i, h + 1 ≤ F.weight i := by
      intro i
      rw [hFw]
      exact htail _ (by simp)
    obtain ⟨q', a', len', hq', hlen', hin', hdense⟩ := ih (h + 1) (by omega) (by omega)
      F (by omega) (by simpa only [hFlip] using hlip) hw hnext
      (fun n => f (a + q * n)) (fun n hn => hf _ (hin n hn))
      ((S.score_next h hhs).trans hretained.le)
    refine ⟨q * q', a + q * a', len', Nat.mul_pos hq hq', hlen', ?_, ?_⟩
    · intro n hn
      convert hin (a' + q' * n) (hin' n hn) using 1
      ring
    · convert hdense using 1
      congr 1
      funext n
      congr 1
      ring
theorem density_increment {s r : ℕ} {L : ℝ} (S : LayerResetScales s r L)
    {d N : ℕ} (A : PolynomialPatch Unit s d) (hrank : d ≤ r)
    (hlip : (A.kernel.lip : ℝ) ≤ L) (hN : S.threshold 1 ≤ N)
    (f : ℕ → ℝ) (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hscore : S.score 1 ≤ 𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) :
    ∃ q a len : ℕ, 0 < q ∧ S.threshold (s + 1) ≤ len ∧
      (∀ n < len, a + q * n < N) ∧ b < 𝔼 n : Fin len, f (a + q * n.val) :=
  S.reset_from s 1 (by omega) (by omega) A hrank hlip A.weight_pos hN f hf hb hscore
end LayerResetScales
end Erdos3
end
section
namespace Erdos3
noncomputable def powerLayerResetScales {s r T p : ℕ} {K L σ : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K) (hL : 0 ≤ L) (hT : 0 < T) (hσ : 0 < σ)
    (hpartition : ∀ h ≤ s, PolynomialCoordinatePartitionBound.{0} h K p)
    (hscale : K * ((r : ℝ) + 1) ≤ T)
    (hlift : (2 : ℝ) ^ (s + 1) * s < T)
    (hfreeze : 24 * (r : ℝ) * s < T)
    (hroom : 8 * L * r * s * (2 : ℝ) ^ s ≤ σ * T)
    (hlength : (2 : ℝ) ^ (2 * s + 3) ≤ σ * T) : LayerResetScales s r L := by
  let B := p * (r + 1) ^ (2 * s)
  have hB : 0 < B := Nat.mul_pos hp (pow_pos (by omega) _)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hge (h : ℕ) : (T : ℝ) ≤ layerResetCellScale s B T h := by
    exact_mod_cast layerResetCellScale_ge (h := h) hB hT
  have hcell (h : ℕ) : (0 : ℝ) < layerResetCellScale s B T h := hT0.trans_le (hge h)
  have hprod (h : ℕ) (hh : h ≤ s) (x : ℝ) (hx : (T : ℝ) ≤ x) :
      σ * T / (2 : ℝ) ^ s ≤ (σ / (2 : ℝ) ^ h) * x := by
    have hdiv : σ / (2 : ℝ) ^ s ≤ σ / (2 : ℝ) ^ h :=
      div_le_div_of_nonneg_left hσ.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hh)
    calc
      _ = (σ / (2 : ℝ) ^ s) * T := by ring
      _ ≤ _ := mul_le_mul hdiv hx hT0.le (by positivity)
  refine {
    threshold := layerResetThreshold s B T
    cellScale := layerResetCellScale s B T
    score := fun h => σ / (2 : ℝ) ^ h
    constant := fun _ => K
    exponent := fun _ => p
    score_pos := fun h _ => div_pos hσ (by positivity)
    constant_nonneg := fun _ _ => hK
    partition := hpartition
    cell_pos := fun h _ => hT.trans_le (layerResetCellScale_ge hB hT)
    scale_bound := fun h _ => hscale.trans (hge h)
    power_bound := ?_
    lift_error := ?_
    freeze_error := ?_
    score_error := ?_
    score_next := ?_
    length_bound := ?_
  }
  · intro h hh
    have he : p * (r + 1) ^ (2 * h) ≤ B :=
      Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.pow_le_pow_right (hT.trans_le (layerResetCellScale_ge hB hT)) he).trans_eq
      (layerResetCellScale_power hh)
  · intro h hh
    rw [← mul_div_assoc]
    apply (div_lt_one (hcell h)).mpr
    calc
      _ ≤ (2 : ℝ) ^ (s + 1) * s := mul_le_mul
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by exact_mod_cast hh)
        (by positivity) (by positivity)
      _ < T := hlift
      _ ≤ _ := hge h
  · intro h hh
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 12)).mpr
    rw [show (r : ℝ) * (2 * ((h : ℝ) / layerResetCellScale s B T h)) * 12 =
      (24 * r * h) / layerResetCellScale s B T h by ring]
    apply (div_lt_one (hcell h)).mpr
    calc
      _ ≤ 24 * (r : ℝ) * s := mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)
      _ < T := hfreeze
      _ ≤ _ := hge h
  · intro h hh
    calc
      _ ≤ 8 * L * r * s := mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)
      _ ≤ σ * T / (2 : ℝ) ^ s := (le_div_iff₀ (by positivity)).mpr hroom
      _ ≤ _ := hprod h hh _ (hge h)
  · intro h _
    simp only [pow_succ, div_div]
    exact le_rfl
  · intro h hh
    let A := layerResetThreshold s B T (h + 1)
    have hA : (T : ℝ) ≤ A := by exact_mod_cast layerResetThreshold_ge (h := h + 1) hB hT
    have hc : (2 : ℝ) ^ (h + 3) ≤ (σ / (2 : ℝ) ^ h) * A := by
      calc
        _ ≤ (2 : ℝ) ^ (s + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ σ * T / (2 : ℝ) ^ s := by
          apply (le_div_iff₀ (by positivity)).mpr
          simpa only [← pow_add, show s + 3 + s = 2 * s + 3 by omega] using hlength
        _ ≤ _ := hprod h hh _ hA
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (h + 3))).mpr
    rw [layerResetCellScale_sq, Nat.cast_pow]
    change (A : ℝ) * 2 ^ (h + 3) ≤ (σ / 2 ^ h) * A ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) A)]
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
theorem polynomial_patch_density_increment (s : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ 0 < p ∧
      ∀ (d N T : ℕ) (A : PolynomialPatch Unit s d), 0 < T →
        K * ((d : ℝ) + 1) ≤ T →
        (2 : ℝ) ^ (s + 1) * s < T → 24 * (d : ℝ) * s < T →
        T ^ ((2 * p) ^ s * (d + 1) ^ (2 * s * s)) ≤ N →
        ∀ f : ℕ → ℝ, (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) →
        ∀ b σ : ℝ, b ∈ Set.Icc (0 : ℝ) 1 → 0 < σ →
        8 * (A.kernel.lip : ℝ) * d * s * (2 : ℝ) ^ s ≤ σ * T →
        (2 : ℝ) ^ (2 * s + 3) ≤ σ * T →
        σ ≤ (𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ T ≤ len ∧
          (∀ n < len, a + q * n < N) ∧ b < 𝔼 n : Fin len, f (a + q * n.val) := by
  obtain ⟨K, p, hK, hp, hpartition⟩ := exists_uniform_coordinate_partition_bound.{0} s
  refine ⟨K, p, hK, hp, ?_⟩
  intro d N T A hT hscale hlift hfreeze hsize f hf b σ hb hσ hroom hlength hscore
  let S := powerLayerResetScales hp (by linarith : 0 ≤ K) A.kernel.lip.coe_nonneg
    hT hσ hpartition hscale hlift hfreeze hroom hlength
  have hN : S.threshold 1 ≤ N := by
    change T ^ ((2 * (p * (d + 1) ^ (2 * s))) ^ s) ≤ N
    rw [layerReset_exponent_polynomial]
    exact hsize
  have hs : S.score 1 ≤ 𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ)) := by
    change σ / (2 : ℝ) ^ 1 ≤ _
    exact (div_le_self hσ.le (by norm_num)).trans hscore
  obtain ⟨q, a, len, hq, hlen, hin, hdense⟩ := S.density_increment A le_rfl le_rfl hN f hf hb hs
  change layerResetThreshold s (p * (d + 1) ^ (2 * s)) T (s + 1) ≤ len at hlen
  rw [layerResetThreshold_terminal] at hlen
  exact ⟨q, a, len, hq, hlen, hin, hdense⟩
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem exists_patch_reset_budget (s : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d T : ℕ) (L σ : ℝ), 0 ≤ L → 0 < σ → σ ≤ 1 →
      C * ((d : ℝ) + 1) * (L + 1) ≤ σ * T →
      0 < T ∧ K * ((d : ℝ) + 1) ≤ T ∧
      (2 : ℝ) ^ (s + 1) * s < T ∧ 24 * (d : ℝ) * s < T ∧
      8 * L * d * s * (2 : ℝ) ^ s ≤ σ * T ∧
      (2 : ℝ) ^ (2 * s + 3) ≤ σ * T := by
  let C := 2 * (K + (2 : ℝ) ^ (s + 1) * s + 24 * s +
    8 * s * (2 : ℝ) ^ s + (2 : ℝ) ^ (2 * s + 3) + 1)
  have ha : 0 ≤ (2 : ℝ) ^ (s + 1) * s := by positivity
  have hb : 0 ≤ 24 * (s : ℝ) := by positivity
  have hc : 0 ≤ 8 * (s : ℝ) * (2 : ℝ) ^ s := by positivity
  have hd : 0 ≤ (2 : ℝ) ^ (2 * s + 3) := by positivity
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  have hCK : K ≤ C := by dsimp [C]; nlinarith
  have hClift : (2 : ℝ) ^ (s + 1) * s < C := by dsimp [C]; nlinarith
  have hCfreeze : 24 * (s : ℝ) < C := by dsimp [C]; nlinarith
  have hCroom : 8 * (s : ℝ) * (2 : ℝ) ^ s ≤ C := by dsimp [C]; nlinarith
  have hClength : (2 : ℝ) ^ (2 * s + 3) ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, hC, ?_⟩
  intro d T L σ hL hσ hσ1 hbound
  let U := ((d : ℝ) + 1) * (L + 1)
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hdU : (d : ℝ) + 1 ≤ U := by dsimp [U]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hLdU : L * d ≤ U := by dsimp [U]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hbound' : C * U ≤ σ * T := by simpa only [U, mul_assoc] using hbound
  have hCT : C * U ≤ T := hbound'.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) T])
  have hCT' : C ≤ T := (le_mul_of_one_le_right (by linarith) hU).trans hCT
  have hT : 0 < T := by exact_mod_cast (show (0 : ℝ) < T by linarith)
  refine ⟨hT, ?_, hClift.trans_le hCT', ?_, ?_, ?_⟩
  · exact (mul_le_mul hCK hdU (by positivity) (by linarith)).trans hCT
  · calc
      _ ≤ (24 * (s : ℝ)) * U := by nlinarith [mul_le_mul_of_nonneg_left hdU (by positivity : (0 : ℝ) ≤ 24 * s)]
      _ < C * U := mul_lt_mul_of_pos_right hCfreeze (by linarith)
      _ ≤ T := hCT
  · calc
      _ = (8 * (s : ℝ) * (2 : ℝ) ^ s) * (L * d) := by ring
      _ ≤ C * U := mul_le_mul hCroom hLdU (by positivity) (by linarith)
      _ ≤ σ * T := hbound'
  · exact (hClength.trans (le_mul_of_one_le_right (by linarith) hU)).trans hbound'
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
theorem polynomial_patch_score_le_one {s d N : ℕ} (A : PolynomialPatch Unit s d)
    (f : ℕ → ℝ) (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) ≤ 1 := by
  by_cases hN : N = 0
  · subst N
    simp
  · let : NeZero N := ⟨hN⟩
    apply Finset.expect_le Finset.univ_nonempty
    intro n _
    have hB := A.value_mem_Icc (fun _ => (n.val : ℝ))
    have hle : f n.val - b ≤ 1 := by linarith [(hf n.val n.isLt).2, hb.1]
    exact (mul_le_mul_of_nonneg_right hle hB.1).trans (by simpa using hB.2)
theorem quantitative_polynomial_patch_reset (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (d N T : ℕ) (A : PolynomialPatch Unit s d) (f : ℕ → ℝ),
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) →
        ∀ b σ : ℝ, b ∈ Set.Icc (0 : ℝ) 1 → 0 < σ →
        C * ((d : ℝ) + 1) * ((A.kernel.lip : ℝ) + 1) ≤ σ * T →
        T ^ (P * (d + 1) ^ (2 * s * s)) ≤ N →
        σ ≤ (𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ T ≤ len ∧
          (∀ n < len, a + q * n < N) ∧ b < 𝔼 n : Fin len, f (a + q * n.val) := by
  obtain ⟨K, p, hK, hp, hreset⟩ := polynomial_patch_density_increment s
  obtain ⟨C, hC, hbudget⟩ := exists_patch_reset_budget s hK
  refine ⟨C, (2 * p) ^ s, hC, pow_pos (by omega) _, ?_⟩
  intro d N T A f hf b σ hb hσ hscale hsize hscore
  have hσ1 := hscore.trans (polynomial_patch_score_le_one A f hf hb)
  obtain ⟨hT, hKscale, hlift, hfreeze, hroom, hlength⟩ :=
    hbudget d T A.kernel.lip σ A.kernel.lip.coe_nonneg hσ hσ1 hscale
  exact hreset d N T A hT hKscale hlift hfreeze hsize f hf b σ hb hσ hroom hlength hscore
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
theorem exists_reset_scale_of_log_bound {Q N : ℕ} (hQ : 0 < Q)
    {B : ℝ} (hB : 1 ≤ B)
    (hsize : 2 * (Q : ℝ) * Real.log (2 * B) ≤ Real.log N) :
    1 < N ∧ ∃ T : ℕ, 0 < T ∧ B ≤ T ∧ T ^ Q ≤ N ∧
      Real.exp (Real.log N / (2 * Q)) ≤ T := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hB0 : 0 < 2 * B := by linarith
  have hlogB : 0 < Real.log (2 * B) := Real.log_pos (by linarith)
  have hlogN : 0 < Real.log N := (mul_pos (by positivity) hlogB).trans_le hsize
  have hN1 : (1 : ℝ) < N := (Real.log_pos_iff (Nat.cast_nonneg N)).mp hlogN
  have hN0 : (0 : ℝ) < N := by linarith
  let x := Real.log N / (2 * Q)
  let Y := Real.exp x
  have hBY : 2 * B ≤ Y := by
    apply (Real.log_le_iff_le_exp hB0).mp
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith [hsize])
  have hY2 : 2 ≤ Y := by linarith
  let T := ⌈Y⌉₊
  have hYT : Y ≤ (T : ℝ) := Nat.le_ceil Y
  have hT0 : 0 < T := by exact_mod_cast (show (0 : ℝ) < T by linarith)
  have hTY : (T : ℝ) ≤ Y ^ 2 := by
    have hc : (T : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by linarith)
    nlinarith
  have hpower : (Y ^ 2) ^ Q = (N : ℝ) := by
    dsimp only [Y]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have heq : (Q : ℝ) * ((2 : ℕ) * x) = Real.log N := by
      dsimp [x]
      field_simp
    rw [heq, Real.exp_log hN0]
  have hTN : T ^ Q ≤ N := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) T) hTY Q
    rw [hpower] at hp
    exact_mod_cast hp
  exact ⟨by exact_mod_cast hN1, T, hT0, by linarith, hTN, hYT⟩
theorem log_log_length_loss {N M : ℕ} {Q : ℝ}
    (hN : 1 < N) (hQ : 0 < Q)
    (hM : Real.exp (Real.log N / Q) ≤ M) :
    1 < M ∧ Real.log (Real.log N) - Real.log Q ≤ Real.log (Real.log M) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hx : 0 < Real.log N / Q := div_pos hlogN hQ
  have hM1 : (1 : ℝ) < M := (Real.one_lt_exp_iff.mpr hx).trans_le hM
  have hlogM : Real.log N / Q ≤ Real.log M :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hM
  have h := Real.log_le_log hx hlogM
  rw [Real.log_div hlogN.ne' hQ.ne'] at h
  exact ⟨by exact_mod_cast hM1, h⟩
end Erdos3
end
section
namespace Erdos3
theorem log_patch_reset_cost_le {C L σ U : ℝ} (hC : 0 < C) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hLip : L + 1 ≤ Real.exp U) (hscore : Real.exp (-U) ≤ σ)
    (d : ℕ) :
    Real.log (2 * C * ((d : ℝ) + 1) * (L + 1) / σ) ≤
      Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U := by
  have hLp : 0 < L + 1 := by linarith
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hlogL : Real.log (L + 1) ≤ U := (Real.log_le_iff_le_exp hLp).mpr hLip
  have hlogσ : -U ≤ Real.log σ := (Real.le_log_iff_exp_le hσ).mpr hscore
  rw [Real.log_div (by positivity) hσ.ne',
    Real.log_mul (by positivity) hLp.ne', Real.log_mul (by positivity) hd.ne']
  linarith
theorem slice_reset_log_room {Q C U : ℝ} {d N M : ℕ}
    (hQ : 1 ≤ Q) (hC : 1 ≤ C) (hU : 1 ≤ U)
    (hslice : Real.log N - U ≤ Real.log M)
    (hsize : 4 * Q * (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤ Real.log N) :
    1 < N ∧ Real.log N / 2 ≤ Real.log M ∧
      2 * Q * (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤ Real.log M := by
  have hlogC : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have hlogd : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have hlogN : 2 * U ≤ Real.log N := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ Q) (add_nonneg hlogC hlogd)]
  have hN : (1 : ℝ) < N :=
    (Real.log_pos_iff (Nat.cast_nonneg N)).mp (by linarith)
  refine ⟨by exact_mod_cast hN, by linarith, ?_⟩
  linarith
end Erdos3
end
section
namespace Erdos3
theorem patch_reset_cutoff_bound {C P U : ℝ} (hC : 1 ≤ C) (hP : 0 ≤ P)
    (hU : 1 ≤ U) (d a : ℕ) :
    4 * P * ((d : ℝ) + 1) ^ a * (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤
      (4 * P * (Real.log (2 * C) + 3)) * ((d : ℝ) + 1) ^ (a + 1) * U := by
  have hd : (1 : ℝ) ≤ d + 1 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  have hlogC : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have hprod : 1 ≤ ((d : ℝ) + 1) * U := one_le_mul_of_one_le_of_one_le hd hU
  have hD : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * U := le_mul_of_one_le_right (by positivity) hU
  have hU' : U ≤ ((d : ℝ) + 1) * U := le_mul_of_one_le_left (by linarith) hd
  have hlogD : Real.log ((d : ℝ) + 1) ≤ ((d : ℝ) + 1) * U :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hC' : Real.log (2 * C) ≤ Real.log (2 * C) * (((d : ℝ) + 1) * U) :=
    le_mul_of_one_le_right hlogC hprod
  have hsum : Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U ≤
      (Real.log (2 * C) + 3) * ((d : ℝ) + 1) * U := by nlinarith
  calc
    _ ≤ (4 * P * ((d : ℝ) + 1) ^ a) * ((Real.log (2 * C) + 3) * ((d : ℝ) + 1) * U) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [pow_succ]; ring
theorem patch_reset_cutoff_of_loglog {C P U R V : ℝ} {N : ℕ}
    (hC : 1 ≤ C) (hP : 0 < P) (hU : 1 ≤ U) (hN : 1 < N) (d a : ℕ)
    (hR : Real.log ((d : ℝ) + 1) ≤ R) (hV : Real.log U ≤ V)
    (hsize : Real.log (4 * P * (Real.log (2 * C) + 3)) + (a + 1 : ℕ) * R + V ≤
      Real.log (Real.log N)) :
    4 * P * ((d : ℝ) + 1) ^ a * (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤
      Real.log N := by
  have hlogC : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have hconst : 0 < 4 * P * (Real.log (2 * C) + 3) := by positivity
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  apply (patch_reset_cutoff_bound hC hP.le hU d a).trans
  have hlog : Real.log ((4 * P * (Real.log (2 * C) + 3)) * ((d : ℝ) + 1) ^ (a + 1) * U) ≤
      Real.log (Real.log N) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_mul hconst.ne' (by positivity), Real.log_pow]
    have hr := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) (a + 1))
    linarith
  exact (Real.log_le_log_iff (by positivity) hlogN).mp hlog
end Erdos3
end
section
namespace Erdos3
open Filter
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
theorem patch_reset_log_loss_eq {P : ℕ} (hP : 0 < P) (d a : ℕ) :
    Real.log (2 * (P * (d + 1) ^ a : ℕ)) =
      Real.log (2 * (P : ℝ)) + (a : ℝ) * Real.log ((d : ℝ) + 1) := by
  push_cast
  rw [show 2 * ((P : ℝ) * ((d : ℝ) + 1) ^ a) =
    (2 * P) * ((d : ℝ) + 1) ^ a by ring, Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
theorem logarithmic_polynomial_patch_reset (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (d N : ℕ) (A : PolynomialPatch Unit s d) (f : ℕ → ℝ),
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) →
        ∀ b σ : ℝ, b ∈ Set.Icc (0 : ℝ) 1 → 0 < σ →
        let Q := P * (d + 1) ^ (2 * s * s)
        2 * (Q : ℝ) * Real.log (2 * C * ((d : ℝ) + 1) * ((A.kernel.lip : ℝ) + 1) / σ)
          ≤ Real.log N →
        σ ≤ (𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ 1 < len ∧ (∀ n < len, a + q * n < N) ∧
          Real.exp (Real.log N / (2 * Q)) ≤ len ∧
          Real.log (Real.log N) -
            (Real.log (2 * (P : ℝ)) + (2 * s * s : ℕ) * Real.log ((d : ℝ) + 1)) ≤
              Real.log (Real.log len) ∧
          b < 𝔼 n : Fin len, f (a + q * n.val) := by
  obtain ⟨C, P, hC, hP, hreset⟩ := quantitative_polynomial_patch_reset s
  refine ⟨C, P, hC, hP, ?_⟩
  intro d N A f hf b σ hb hσ Q hsize hscore
  have hQ : 0 < Q := Nat.mul_pos hP (pow_pos (by omega) _)
  let cost := C * ((d : ℝ) + 1) * ((A.kernel.lip : ℝ) + 1)
  have hcost : 1 ≤ cost := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (by have := Nat.cast_nonneg (α := ℝ) d; linarith))
    (by have := A.kernel.lip.coe_nonneg; linarith)
  have hσ1 := hscore.trans (polynomial_patch_score_le_one A f hf hb)
  have hB : 1 ≤ cost / σ := (le_div_iff₀ hσ).mpr (by linarith)
  have hsize' : 2 * (Q : ℝ) * Real.log (2 * (cost / σ)) ≤ Real.log N := by
    convert hsize using 1
    congr 2
    dsimp [cost]
    ring
  obtain ⟨hN, T, _, hBT, hTN, hroot⟩ := exists_reset_scale_of_log_bound hQ hB hsize'
  have hscale : C * ((d : ℝ) + 1) * ((A.kernel.lip : ℝ) + 1) ≤ σ * T := by
    have h := (div_le_iff₀ hσ).mp hBT
    change cost ≤ σ * T
    simpa only [mul_comm] using h
  obtain ⟨q, a, len, hq, hlen, hin, hdense⟩ := hreset d N T A f hf b σ hb hσ hscale hTN hscore
  have hroot' : Real.exp (Real.log N / (2 * Q)) ≤ len :=
    hroot.trans (by exact_mod_cast hlen)
  obtain ⟨hlen1, hloss⟩ := log_log_length_loss hN (by positivity : (0 : ℝ) < 2 * Q) hroot'
  refine ⟨q, a, len, hq, hlen1, hin, hroot', ?_, hdense⟩
  simpa only [Q, patch_reset_log_loss_eq hP] using hloss
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
theorem sliced_polynomial_patch_reset (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (d N M a₀ q₀ : ℕ) (U : ℝ) (A : PolynomialPatch Unit s d) (f : ℕ → ℝ),
        0 < q₀ → (∀ n < M, a₀ + q₀ * n < N) →
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ U →
        Real.log N - U ≤ Real.log M → (A.kernel.lip : ℝ) + 1 ≤ Real.exp U →
        ∀ b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 →
        let Q := P * (d + 1) ^ (2 * s * s)
        4 * (Q : ℝ) * (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤ Real.log N →
        Real.exp (-U) ≤ (𝔼 n : Fin M,
          (f (a₀ + q₀ * n.val) - b) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ 1 < len ∧ (∀ n < len, a + q * n < N) ∧
          Real.exp (Real.log N / (4 * Q)) ≤ len ∧
          Real.log (Real.log N) -
            (Real.log (4 * (P : ℝ)) + (2 * s * s : ℕ) * Real.log ((d : ℝ) + 1)) ≤
              Real.log (Real.log len) ∧
          b < 𝔼 n : Fin len, f (a + q * n.val) := by
  obtain ⟨C, P, hC, hP, hreset⟩ := logarithmic_polynomial_patch_reset s
  refine ⟨C, P, hC, hP, ?_⟩
  intro d N M a₀ q₀ U A f hq₀ hslice hf hU hlogM hLip b hb Q hsize hscore
  have hQ : 0 < Q := Nat.mul_pos hP (pow_pos (by omega) _)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨hN, hhalf, hroom⟩ := slice_reset_log_room hQ1 hC hU hlogM hsize
  have hcost := log_patch_reset_cost_le (by linarith : 0 < C) A.kernel.lip.coe_nonneg
    (Real.exp_pos (-U)) hLip le_rfl d
  have hresetSize : 2 * (Q : ℝ) *
      Real.log (2 * C * ((d : ℝ) + 1) * ((A.kernel.lip : ℝ) + 1) / Real.exp (-U)) ≤
        Real.log M :=
    (mul_le_mul_of_nonneg_left hcost (by positivity)).trans hroom
  obtain ⟨q, a, len, hq, hlen, hin, hroot, _, hdense⟩ := hreset d M A
    (fun n => f (a₀ + q₀ * n)) (fun n hn => hf _ (hslice n hn)) b (Real.exp (-U))
    hb (Real.exp_pos (-U)) hresetSize hscore
  have hrootParent : Real.exp (Real.log N / (4 * Q)) ≤ len := by
    apply le_trans (Real.exp_le_exp.mpr ?_) hroot
    calc
      _ = (Real.log N / 2) / (2 * Q) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hhalf (by positivity)
  obtain ⟨_, hloss⟩ := log_log_length_loss hN (by positivity : (0 : ℝ) < 4 * Q) hrootParent
  have hfactor : Real.log (4 * (Q : ℝ)) =
      Real.log (4 * (P : ℝ)) + (2 * s * s : ℕ) * Real.log ((d : ℝ) + 1) := by
    dsimp [Q]
    push_cast
    rw [show 4 * ((P : ℝ) * ((d : ℝ) + 1) ^ (2 * s * s)) =
      (4 * P) * ((d : ℝ) + 1) ^ (2 * s * s) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    rfl
  rw [hfactor] at hloss
  refine ⟨q₀ * q, a₀ + q₀ * a, len, Nat.mul_pos hq₀ hq, hlen, ?_, hrootParent, hloss, ?_⟩
  · intro n hn
    convert hslice (a + q * n) (hin n hn) using 1
    ring
  · convert hdense using 1
    congr 1
    funext n
    congr 1
    ring
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
theorem resource_controlled_patch_reset (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (d N M a₀ q₀ : ℕ) (U R V : ℝ) (A : PolynomialPatch Unit s d) (f : ℕ → ℝ),
        1 < N → 0 < q₀ → (∀ n < M, a₀ + q₀ * n < N) →
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ U →
        Real.log N - U ≤ Real.log M → (A.kernel.lip : ℝ) + 1 ≤ Real.exp U →
        Real.log ((d : ℝ) + 1) ≤ R → Real.log U ≤ V →
        Real.log (4 * (P : ℝ) * (Real.log (2 * C) + 3)) + (2 * s * s + 1 : ℕ) * R + V ≤
          Real.log (Real.log N) →
        ∀ b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 →
        Real.exp (-U) ≤ (𝔼 n : Fin M,
          (f (a₀ + q₀ * n.val) - b) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ 1 < len ∧ (∀ n < len, a + q * n < N) ∧
          Real.log (Real.log N) - (Real.log (4 * (P : ℝ)) + (2 * s * s : ℕ) * R) ≤
            Real.log (Real.log len) ∧
          b < 𝔼 n : Fin len, f (a + q * n.val) := by
  obtain ⟨C, P, hC, hP, hreset⟩ := sliced_polynomial_patch_reset s
  refine ⟨C, P, hC, hP, ?_⟩
  intro d N M a₀ q₀ U R V A f hN hq₀ hslice hf hU hM hLip hR hV hsize b hb hscore
  have hcutoff := patch_reset_cutoff_of_loglog hC (by exact_mod_cast hP : (0 : ℝ) < P)
    hU hN d (2 * s * s) hR hV hsize
  have hcutoff' : 4 * (P * (d + 1) ^ (2 * s * s) : ℕ) *
      (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤ Real.log N := by
    push_cast
    simpa only [mul_assoc] using hcutoff
  obtain ⟨q, a, len, hq, hlen, hin, _, hloss, hdense⟩ :=
    hreset d N M a₀ q₀ U A f hq₀ hslice hf hU hM hLip b hb hcutoff' hscore
  refine ⟨q, a, len, hq, hlen, hin, ?_, hdense⟩
  have hR' := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) (2 * s * s))
  linarith
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
noncomputable def densityParameter (α : ℝ) : ℝ := max 2 (Real.log (2 / α))
theorem densityParameter_drop {α α' G p δ : ℝ}
    (hα : 0 < α) (hG : 0 < G) (hgain : G * α ≤ α')
    (hp : Real.log (2 / α) ≤ p) (hδ : δ ≤ Real.log G) (hroom : 2 ≤ p - δ) :
    densityParameter α' ≤ p - δ := by
  have hα' : 0 < α' := (mul_pos hG hα).trans_le hgain
  apply max_le hroom
  have hratio : 2 / α' ≤ 2 / (G * α) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hG hα) hgain
  have hlog := Real.log_le_log (by positivity : 0 < 2 / α') hratio
  have heq : Real.log (2 / (G * α)) = Real.log (2 / α) - Real.log G := by
    rw [Real.log_div (by norm_num) (mul_ne_zero hG.ne' hα.ne'),
      Real.log_mul hG.ne' hα.ne', Real.log_div (by norm_num) hα.ne']
    ring
  rw [heq] at hlog
  linarith
end Erdos3
end
section
namespace Erdos3
open scoped BigOperators
def intervalIndicator (S : Finset ℕ) (n : ℕ) : ℝ := if n ∈ S then 1 else 0
noncomputable def intervalDensity (N : ℕ) (S : Finset ℕ) : ℝ := S.card / (N : ℝ)
theorem intervalIndicator_mem_Icc (S : Finset ℕ) (n : ℕ) :
    intervalIndicator S n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold intervalIndicator
  split <;> norm_num
theorem mean_intervalIndicator {N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    (𝔼 n : Fin N, intervalIndicator S n.val) = intervalDensity N S := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  have hfilter : (Finset.range N).filter (fun n => n ∈ S) = S := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  have hsum : (∑ n : Fin N, intervalIndicator S n.val) = (S.card : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range]
    simp only [intervalIndicator, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one, hfilter]
  rw [hsum]
  rfl
def progressionPreimage (S : Finset ℕ) (a q M : ℕ) : Finset ℕ :=
  (Finset.range M).filter fun n => a + q * n ∈ S
theorem progressionPreimage_subset (S : Finset ℕ) (a q M : ℕ) :
    progressionPreimage S a q M ⊆ Finset.range M := Finset.filter_subset _ _
theorem mean_progression_indicator (S : Finset ℕ) (a q M : ℕ) :
    (𝔼 n : Fin M, intervalIndicator S (a + q * n.val)) =
      intervalDensity M (progressionPreimage S a q M) := by
  rw [← mean_intervalIndicator (progressionPreimage_subset S a q M)]
  apply Finset.expect_congr rfl
  intro n _
  simp only [intervalIndicator, progressionPreimage, Finset.mem_filter, Finset.mem_range,
    n.isLt, true_and]
end Erdos3
end
section
namespace Erdos3
open Filter
end Erdos3
end
section
namespace Erdos3
namespace APFreeInterval
variable {k : ℕ}
end APFreeInterval
end Erdos3
end
section
namespace Erdos3
namespace APFreeInterval
end APFreeInterval
end Erdos3
end
end OAI
end

section
namespace OAI
section
namespace Erdos3
open scoped BigOperators
theorem positive_patch_score_target_lt_one {s d N : ℕ} (A : PolynomialPatch Unit s d)
    (f : ℕ → ℝ) (hf : ∀ n < N, f n ≤ 1) {b : ℝ}
    (hscore : 0 < 𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) : b < 1 := by
  by_contra hb
  have hb1 : 1 ≤ b := le_of_not_gt hb
  have hnonpos : (𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) ≤ 0 := by
    calc
      _ ≤ 𝔼 _n : Fin N, (0 : ℝ) := by
        apply Finset.expect_le_expect
        intro n _
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hf n.val n.isLt]) (A.value_mem_Icc _).1
      _ = 0 := by simp
  exact (not_lt_of_ge hnonpos) hscore
theorem scored_patch_density_step (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (d N M a₀ q₀ : ℕ) (U R V G δ : ℝ) (A : PolynomialPatch Unit s d) (f : ℕ → ℝ),
        1 < N → 0 < q₀ → (∀ n < M, a₀ + q₀ * n < N) →
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ U →
        Real.log N - U ≤ Real.log M → (A.kernel.lip : ℝ) + 1 ≤ Real.exp U →
        Real.log ((d : ℝ) + 1) ≤ R → Real.log U ≤ V →
        Real.log (4 * (P : ℝ) * (Real.log (2 * C) + 3)) + (2 * s * s + 1 : ℕ) * R + V ≤
          Real.log (Real.log N) →
        let α := 𝔼 n : Fin N, f n.val
        0 < α → 0 < G → δ ≤ Real.log G → 2 ≤ densityParameter α - δ →
        Real.exp (-U) ≤ (𝔼 n : Fin M,
          (f (a₀ + q₀ * n.val) - G * α) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ 1 < len ∧ (∀ n < len, a + q * n < N) ∧
          Real.log (Real.log N) - (Real.log (4 * (P : ℝ)) + (2 * s * s : ℕ) * R) ≤
            Real.log (Real.log len) ∧
          G * α < (𝔼 n : Fin len, f (a + q * n.val)) ∧
          densityParameter (𝔼 n : Fin len, f (a + q * n.val)) ≤ densityParameter α - δ := by
  obtain ⟨C, P, hC, hP, hreset⟩ := resource_controlled_patch_reset s
  refine ⟨C, P, hC, hP, ?_⟩
  intro d N M a₀ q₀ U R V G δ A f hN hq₀ hslice hf hU hM hLip hR hV hsize α hα hG hδ hroom hscore
  have hb1 : G * α < 1 := positive_patch_score_target_lt_one A
    (fun n => f (a₀ + q₀ * n)) (fun n hn => (hf _ (hslice n hn)).2)
    ((Real.exp_pos (-U)).trans_le hscore)
  have hb : G * α ∈ Set.Icc (0 : ℝ) 1 := ⟨(mul_pos hG hα).le, hb1.le⟩
  obtain ⟨q, a, len, hq, hlen, hin, hloss, hdense⟩ :=
    hreset d N M a₀ q₀ U R V A f hN hq₀ hslice hf hU hM hLip hR hV hsize (G * α) hb hscore
  refine ⟨q, a, len, hq, hlen, hin, hloss, hdense, ?_⟩
  exact densityParameter_drop hα hG hdense.le (le_max_right _ _) hδ hroom
end Erdos3
end
end OAI
end

namespace Erdos142PatchInterface
open OAI.Erdos3 Real MvPolynomial
open scoped BigOperators NNReal

def unshift (N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun x => x+1 ∈ S)

lemma unshift_mem {N : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.Icc 1 N) (x : ℕ) :
    x ∈ unshift N S ↔ x+1 ∈ S := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
  have hu := (Finset.mem_Icc.mp (hs h)).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩

lemma unshift_card {N : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.Icc 1 N) :
    (unshift N S).card = S.card := by
  have h : (unshift N S).map (addLeftEmbedding 1) = S := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      change 1+x ∈ S
      simpa only [Nat.add_comm 1 x] using (unshift_mem hs x).mp hx
    · intro hy
      have hl := (Finset.mem_Icc.mp (hs hy)).1
      exact Finset.mem_map.mpr ⟨y-1,(unshift_mem hs _).mpr (by simpa [Nat.sub_add_cancel hl] using hy),
        by change 1+(y-1)=y; omega⟩
  exact (Finset.card_map _).symm.trans (congrArg Finset.card h)

end Erdos142PatchInterface

open OAI.Erdos3 Erdos142PatchInterface Real
open scoped BigOperators NNReal

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R1_H1_R2.H2 := by
  classical
  intro s
  obtain ⟨C, P, hC, hP, step⟩ := scored_patch_density_step s
  let L₀ := log (4 * (P : ℝ) * (log (2 * C) + 3))
  have hsmall : log (4 * (P : ℝ)) ≤ L₀ := by
    apply Real.log_le_log (by positivity)
    have hc : 0 ≤ log (2 * C) := Real.log_nonneg (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ (4 : ℝ) * P by positivity) hc,
      (show 0 ≤ (P : ℝ) by positivity)]
  refine ⟨L₀, ?_⟩
  intro N S p d M a q U R V G δ w poly Φ L hw hmono hdeg hΦ hsupp hlip hN hS hcard hp hq
    hslice hU hlen hcost hR hV hbudget hG hδ hroom hscore
  let A : PolynomialPatch Unit s d :=
    ⟨w, fun i => (hw i).1, fun i => (hw i).2, hmono, ⟨poly, hdeg⟩,
      ⟨Φ, fun x => (hΦ x).1, fun x => (hΦ x).2, hsupp, L, hlip⟩⟩
  let B := unshift N S
  let f := intervalIndicator B
  have hav (i : ℕ) : f i = (if i+1 ∈ S then 1 else 0) := by
    simp only [f, B, intervalIndicator, unshift_mem hS]
  have hmean : (𝔼 n : Fin N, f n.val) = (S.card : ℝ) / N := by
    rw [show (𝔼 n : Fin N, f n.val) = intervalDensity N B from
        mean_intervalIndicator (Finset.filter_subset _ _)]
    simp only [intervalDensity, B, unshift_card hS]
  have hparam : densityParameter ((S.card : ℝ) / N) = p := by
    simp only [densityParameter, div_div_eq_mul_div, hp]
  have hM : 0 < M := by
    by_contra! h
    have hm : M = 0 := by omega
    simp only [hm, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, div_zero] at hscore
    exact (not_le_of_gt (exp_pos _)) hscore
  have horig : 1 ≤ a := by simpa using (Finset.mem_Icc.mp (hslice 0 hM)).1
  have hmove (n : ℕ) : a - 1 + q * n + 1 = a + q * n := by omega
  have hins (n : ℕ) (hn : n < M) : a - 1 + q * n < N := by
    have := (Finset.mem_Icc.mp (hslice n hn)).2
    omega
  have hsco : exp (-U) ≤ 𝔼 n : Fin M, (f (a-1+q*n.val) -
      G * (𝔼 j : Fin N, f j.val)) * A.value (fun _ => (n.val : ℝ)) := by
    rw [hmean, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range (fun n : ℕ =>
        (f (a-1+q*n) - G * ((S.card : ℝ)/N)) * A.value (fun _ => (n : ℝ))) M]
    apply hscore.trans_eq
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [hav, hmove]
    by_cases hx : a + q * n ∈ S <;> simp only [hx, if_true, if_false] <;> rfl
  obtain ⟨q', a', m, hq', hm, hin, hlength, hdense, hnew⟩ := step d N M (a-1) q U R V G δ A f hN hq hins
    (fun n _ => intervalIndicator_mem_Icc B n) hU hlen hcost hR hV hbudget
    (by rw [hmean]; positivity) hG hδ (by rwa [hmean,hparam]) hsco
  let T := (Finset.Icc 1 m).filter fun i => a'+1+(i-1)*q' ∈ S
  have hmap : (progressionPreimage B a' q' m).map (addLeftEmbedding 1) = T := by
    ext i
    constructor
    · intro hi
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨hnm, hx⟩ := Finset.mem_filter.mp hn
      change 1+n ∈ T
      have hlt := Finset.mem_range.mp hnm
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have he : a'+1+(1+n-1)*q' = a'+q'*n+1 := by
        rw [show 1+n-1 = n by omega, Nat.mul_comm n q']; omega
      rw [he]
      exact (unshift_mem hS _).mp hx
    · intro hi
      obtain ⟨hmemb, hx⟩ := Finset.mem_filter.mp hi
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hmemb
      refine Finset.mem_map.mpr ⟨i-1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), (unshift_mem hS _).mpr ?_⟩, ?_⟩
      · rwa [show a'+q'*(i-1)+1 = a'+1+(i-1)*q' by rw [Nat.mul_comm q']; omega]
      · change 1 + (i-1) = i
        omega
  have hcount : (progressionPreimage B a' q' m).card = T.card :=
    (Finset.card_map _).symm.trans (congrArg Finset.card hmap)
  have hav' : (𝔼 i : Fin m, f (a' + q' * i.val)) = (T.card : ℝ) / m := by
    rw [show (𝔼 i : Fin m, f (a' + q' * i.val)) =
        intervalDensity m (progressionPreimage B a' q' m) from mean_progression_indicator B a' q' m]
    simp only [intervalDensity, hcount]
  refine ⟨a'+1, q', m, hq', hm, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    have hh := hin (i-1) (by omega)
    rw [Nat.mul_comm (i-1) q']
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · linarith only [hlength, hsmall]
  · rwa [hmean, hav'] at hdense
  · rw [hmean, hparam, hav'] at hnew
    simpa only [densityParameter, div_div_eq_mul_div, T] using hnew


/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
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

      (d) If the Work includes a "NOTICE" text file as part of its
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
      Contributor provides its Contributions) on an "AS IS" BASIS,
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
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
