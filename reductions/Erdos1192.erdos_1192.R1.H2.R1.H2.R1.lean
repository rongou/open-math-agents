import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1
import Mathlib

-- Reduction Erdos1192.erdos_1192.R1.H2.R1.H2.R1 of step Erdos1192.erdos_1192.R1.H2.R1.H2
-- Credit: @Eloitor

/-
# From finite modular covers to a basis of bounded mean square

The finite sets at different scales can be chosen independently.
Their sums may miss a set Y of residues with |Y| ^ (k + 1) < m ^ k for fixed k.
Each new translate reduces the number still missing by a factor at most
the original missing proportion, by averaging. Only exact integer
coincidences are counted for energy.
Orthogonality gives a uniform union bound, including all mixed summands.
Taking scales in a sufficiently large geometric progression absorbs the loss.
-/

open Erdos1192 Finset Filter ComplexConjugate

namespace OMA.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R1

/-- Approximate finite cyclic coverage at order three. -/
def H1 : Prop :=
  ∃ C k : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ m : ℕ, N ≤ m ∧ m ≤ C * N ∧ ∃ s : Finset ℕ, (∀ x ∈ s, x < m) ∧
        (∃ Y : Finset ℕ, Y.card ^ (k + 1) < m ^ k ∧ ∀ y : ℕ, y % m ∉ Y →
          ∃ v : Fin 3 → ℕ, (∀ i, v i ∈ s) ∧ (∑ i, v i) ≡ y [MOD m]) ∧
        (∑ a ∈ Fintype.piFinset (fun _ : Fin 3 => s),
          ∑ c ∈ Fintype.piFinset (fun _ : Fin 3 => s),
          if ∑ i, a i = ∑ i, c i then 1 else 0) ≤ C * N

/-- The higher orders, with a constant depending on the order. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C k : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ m : ℕ, N ≤ m ∧ m ≤ C * N ∧ ∃ s : Finset ℕ, (∀ x ∈ s, x < m) ∧
        (∃ Y : Finset ℕ, Y.card ^ (k + 1) < m ^ k ∧ ∀ y : ℕ, y % m ∉ Y →
          ∃ v : Fin r → ℕ, (∀ i, v i ∈ s) ∧ (∑ i, v i) ≡ y [MOD m]) ∧
        (∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
          ∑ c ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, c i then 1 else 0) ≤ C * N

lemma char_power {m : ℕ} [NeZero m] (r : ℕ) (s : Finset ℕ) (k : ZMod m) :
    (∑ a ∈ s, ZMod.stdAddChar (k * (a : ZMod m))) ^ r =
    ∑ v ∈ Fintype.piFinset (fun _ : Fin r => s),
      ZMod.stdAddChar (k * ((∑ i, v i : ℕ) : ZMod m)) := by
  have hh (v : Fin r → ℕ) (t : Finset (Fin r)) :
      ZMod.stdAddChar (k * ((∑ i ∈ t, v i : ℕ) : ZMod m)) =
        ∏ i ∈ t, ZMod.stdAddChar (k * (v i : ZMod m)) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
        rw [sum_insert ha, prod_insert ha, Nat.cast_add, mul_add, AddChar.map_add_eq_mul, ih]
  simp_rw [hh]
  rw [sum_prod_piFinset s (fun (_ : Fin r) a => ZMod.stdAddChar (k * (a : ZMod m)))]
  simp

/-- Orthogonality counts equal values of g since its values lie below the modulus. -/
lemma char_pairs {m : ℕ} [NeZero m] {α : Type} (t : Finset α) (g : α → ℕ)
    (hg : ∀ a ∈ t, g a < m) :
    (∑ k : ZMod m, ‖∑ a ∈ t, ZMod.stdAddChar (k * (g a : ZMod m))‖ ^ 2) =
      (m : ℝ) * (↑(∑ a ∈ t, ∑ b ∈ t, if g a = g b then 1 else 0 : ℕ) : ℝ) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul, mul_sum,
    ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub,
    Nat.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
  have he : (g a : ZMod m) = (g b : ZMod m) ↔ g a = g b := by
    constructor
    · intro h
      simpa only [ZMod.val_natCast_of_lt (hg a ha), ZMod.val_natCast_of_lt (hg b hb)]
        using congrArg ZMod.val h
    · intro h
      rw [h]
  have he2 : (g b : ZMod m) = (g a : ZMod m) ↔ g a = g b := eq_comm.trans he
  simp [sub_eq_zero, he2, ZMod.card]

/-- The Fourier moment of order 2r counts ordered pairs of r-tuples with equal sum. -/
lemma moment (r : ℕ) {m : ℕ} [NeZero m] (s : Finset ℕ)
    (hs : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => s), ∑ i, v i < m) :
    (∑ k : ZMod m, ‖∑ a ∈ s, ZMod.stdAddChar (k * (a : ZMod m))‖ ^ (2 * r)) =
      (m : ℝ) * (↑(∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, b i then 1 else 0 : ℕ) : ℝ) := by
  simp_rw [mul_comm 2 r, pow_mul, ← norm_pow, char_power]
  simp_rw [norm_pow _ 2]
  exact char_pairs _ (fun v : Fin r → ℕ => ∑ i, v i) hs

lemma norm_power_add (x y : ℂ) (d : ℕ) :
    ‖x + y‖ ^ d ≤ 2 ^ d * (‖x‖ ^ d + ‖y‖ ^ d) := by
  calc
    _ ≤ (2 * max ‖x‖ ‖y‖) ^ d := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_add_le _ _).trans (by rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..))
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total ‖x‖ ‖y‖ with h|h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

/-- Take the modulus larger than all tuple sums in the union. Then the triangle
inequality controls the mixed terms without estimating the mixed counts separately. -/
lemma union_energy (r : ℕ) (E : Finset ℕ → ℕ)
    (hE : ∀ s, E s = ∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, b i then 1 else 0)
    (s t : Finset ℕ) (hd : Disjoint s t) :
    E (s ∪ t) ≤ 2 ^ (2 * r) * (E s + E t) := by
  let m := (Fintype.piFinset (fun _ : Fin r => s ∪ t)).sup (fun v => ∑ i, v i) + 1
  have hm : 0 < m := Nat.succ_pos _
  let : NeZero m := ⟨hm.ne'⟩
  have h (u : Finset ℕ) (hu : u ⊆ s ∪ t) :
      (∑ k : ZMod m, ‖∑ a ∈ u, ZMod.stdAddChar (k * (a : ZMod m))‖ ^ (2 * r)) =
        (m : ℝ) * (E u : ℝ) := by
    rw [hE]
    apply moment
    intro v hv
    apply Nat.lt_succ_of_le
    exact le_sup (f := fun v : Fin r → ℕ => ∑ i, v i)
      (Fintype.mem_piFinset.mpr fun i => hu (Fintype.mem_piFinset.mp hv i))
  have hh : (m : ℝ) * (E (s ∪ t) : ℝ) ≤
      2 ^ (2 * r) * ((m : ℝ) * (E s : ℝ) + (m : ℝ) * (E t : ℝ)) := by
    rw [← h _ (Subset.refl _), ← h s subset_union_left, ← h t subset_union_right,
      ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro k _
    rw [sum_union hd]
    exact norm_power_add _ _ _
  rw [← mul_add, mul_left_comm] at hh
  exact_mod_cast (le_of_mul_le_mul_left hh (by positivity : 0 < (m : ℝ)))

lemma shift_energy (r : ℕ) (E : Finset ℕ → ℕ)
    (hE : ∀ s, E s = ∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, b i then 1 else 0)
    (s : Finset ℕ) (d : ℕ) : E (s.image (· + d)) = E s := by
  let f := fun (v : Fin r → ℕ) i => v i + d
  let T := Fintype.piFinset (fun _ : Fin r => s)
  have he : Fintype.piFinset (fun _ : Fin r => s.image (· + d)) = T.image f := by
    ext v
    rw [Fintype.mem_piFinset, mem_image]
    constructor
    · intro hv
      choose a ha he using fun i => mem_image.mp (hv i)
      exact ⟨a, Fintype.mem_piFinset.mpr ha, funext he⟩
    · rintro ⟨a, ha, rfl⟩ i
      exact mem_image.mpr ⟨a i, Fintype.mem_piFinset.mp ha i, rfl⟩
  have hi : Function.Injective f := by
    intro a b h
    exact funext fun i => Nat.add_right_cancel (congrFun h i)
  rw [hE, hE, he, sum_image hi.injOn]
  apply sum_congr rfl
  intro a _
  rw [sum_image hi.injOn]
  simp only [f, T, sum_add_distrib, add_left_inj]

lemma mono_energy (r : ℕ) (E : Finset ℕ → ℕ)
    (hE : ∀ s, E s = ∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, b i then 1 else 0)
    {s t : Finset ℕ} (ht : s ⊆ t) : E s ≤ E t := by
  have h : Fintype.piFinset (fun _ : Fin r => s) ⊆ Fintype.piFinset (fun _ : Fin r => t) :=
    fun _ hv => Fintype.mem_piFinset.mpr fun i => ht (Fintype.mem_piFinset.mp hv i)
  rw [hE, hE]
  apply le_trans _ (sum_le_sum_of_subset h)
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset h

/-- Remove the intersection from the first set before applying the disjoint estimate. -/
lemma union_bound (r : ℕ) (E : Finset ℕ → ℕ)
    (hE : ∀ s, E s = ∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, b i then 1 else 0)
    (s t : Finset ℕ) :
    E (s ∪ t) ≤ 2 ^ (2 * r) * (E s + E t) := by
  have hh := union_energy r E hE (s \ t) t sdiff_disjoint
  rw [sdiff_union_self_eq_union] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (mono_energy r E hE sdiff_subset) _))

lemma reps (A : Set ℕ) (s : Finset ℕ) (r n : ℕ)
    (hs : ∀ x ≤ n, x ∈ A ↔ x ∈ s) :
    f_r A r n = ((Fintype.piFinset (fun _ : Fin r => s)).filter
      (fun a => ∑ i, a i = n)).card := by
  rw [f_r, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp only [Set.mem_ofPred, mem_coe, mem_filter, Fintype.mem_piFinset]
  refine and_congr_left fun h => forall_congr' fun i => hs _ ?_
  rw [← h]
  exact single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- Group ordered tuples by their common sum, then drop the cutoff. -/
lemma prefix_bound (A : Set ℕ) (s : Finset ℕ) (r N : ℕ)
    (hs : ∀ x ≤ N, x ∈ A ↔ x ∈ s) :
    ∑ n ∈ range (N + 1), f_r A r n ^ 2 ≤
    ∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
        ∑ b ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, b i then 1 else 0 := by
  let T := Fintype.piFinset (fun _ : Fin r => s)
  let g := fun a : Fin r → ℕ => ∑ i, a i
  calc
    _ = ∑ n ∈ range (N + 1), ∑ a ∈ T, if g a = n then
          ∑ b ∈ T, (if g a = g b then 1 else 0) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [reps A s r n (fun x hx => hs x (by have := mem_range.mp hn; omega)), sq,
        ← sum_filter]
      change (T.filter (fun a => g a = n)).card * _ = _
      rw [← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro a ha
      rw [(mem_filter.mp ha).2, card_filter]
      exact sum_congr rfl fun b _ => by simp [g, eq_comm]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro a _
      rw [sum_ite_eq]
      split
      · exact le_rfl
      · exact Nat.zero_le _

lemma pos_of_rep (A : Set ℕ) {r n : ℕ} (a : Fin r → ℕ)
    (ha : ∀ i, a i ∈ A) (hn : ∑ i, a i = n) : f_r A r n > 0 := by
  classical
  let s := (range (n + 1)).filter (· ∈ A)
  have hs : ∀ x ≤ n, x ∈ A ↔ x ∈ s := by
    intro x hx
    simp [s, Nat.lt_succ_of_le hx]
  rw [reps A s r n hs]
  apply card_pos.mpr
  refine ⟨a, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (hs _ ?_).mp (ha i), hn⟩⟩
  rw [← hn]
  exact single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- A bounded number of translates turns modular coverage into interval coverage. -/
lemma lift_cover {r m K n : ℕ} (hr : 0 < r) (hm : 0 < m)
    (s : Finset ℕ) (hs : ∀ x ∈ s, x < 2 * m)
    (hc : ∀ y : ℕ, ∃ v : Fin r → ℕ, (∀ i, v i ∈ s) ∧ (∑ i, v i) ≡ y [MOD m])
    (hl : 3 * r * m ≤ n) (hu : n < K * m) :
    ∃ a : Fin r → ℕ, (∀ i, a i ∈ (range K).biUnion
      (fun j => s.image (· + (j + 1) * m))) ∧ ∑ i, a i = n := by
  obtain ⟨v, hv, he⟩ := hc n
  have hsum : ∑ i, v i ≤ 2 * (r * m) := by
    rw [show 2 * (r * m) = r * (2 * m) by ring]
    simpa using sum_le_sum (s := (univ : Finset (Fin r))) (g := fun _ => 2 * m)
      (fun i _ => (hs _ (hv i)).le)
  rw [mul_assoc] at hl
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (by omega : ∑ i, v i ≤ n)).mp he
  rw [mul_comm] at hq
  have hqr : r ≤ q := le_of_mul_le_mul_right (by omega : r * m ≤ q * m) hm
  have hqK : q < K := lt_of_mul_lt_mul_right (by omega : q * m < K * m) hm.le
  let z : Fin r := ⟨0, hr⟩
  let j := fun i : Fin r => if i = z then q - r else 0
  refine ⟨fun i => v i + (j i + 1) * m, ?_, ?_⟩
  · intro i
    refine mem_biUnion.mpr ⟨j i, mem_range.mpr ?_, mem_image.mpr ⟨v i, hv i, rfl⟩⟩
    unfold j
    split <;> omega
  · rw [sum_add_distrib, ← sum_mul, sum_add_distrib]
    have hj : ∑ i, j i = q - r := by simp [j]
    rw [hj, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Nat.sub_add_cancel hqr]
    omega

/-- The factor lost at each union is absorbed by the geometric growth of the scales. -/
lemma accumulate {E : Finset ℕ → ℕ} {D C : ℕ} (h0 : E ∅ = 0)
    (hu : ∀ s t, E (s ∪ t) ≤ D * (E s + E t))
    (B : ℕ → Finset ℕ) (hB : ∀ i, E (B i) ≤ C * (2 * D) ^ i) (k : ℕ) :
    E ((range k).biUnion B) ≤ C * (2 * D) ^ k := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [range_add_one, biUnion_insert]
    refine (hu _ _).trans ((Nat.mul_le_mul_left D (Nat.add_le_add (hB k) ih)).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- The minimum of each block ensures that only an initial segment can contribute
to a given prefix. The covered intervals have matching endpoints. -/
lemma glue {r b L C : ℕ} (hb : 1 < b) (hL : 0 < L)
    (B : ℕ → Finset ℕ) (hmin : ∀ j, ∀ x ∈ B j, b ^ j ≤ x)
    (hcov : ∀ j n, L * b ^ j ≤ n → n < L * b ^ (j + 1) →
      ∃ a : Fin r → ℕ, (∀ i, a i ∈ B j) ∧ ∑ i, a i = n)
    (hbd : ∀ k, let s := (range k).biUnion B
                (∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
                  ∑ c ∈ Fintype.piFinset (fun _ : Fin r => s),
                  if ∑ i, a i = ∑ i, c i then 1 else 0) ≤ C * b ^ k) :
    ∃ A : Set ℕ, (∀ᶠ n in atTop, f_r A r n > 0) ∧
      ∃ C J : ℕ, ∀ j : ℕ, J ≤ j → ∑ n ∈ range (2 ^ j + 1), f_r A r n ^ 2 ≤ C * 2 ^ j := by
  let A : Set ℕ := {x | ∃ j, x ∈ B j}
  refine ⟨A, ?_, C * b, 0, ?_⟩
  · filter_upwards [eventually_ge_atTop L] with n hn
    let j := Nat.log b (n/L)
    have h₁ : L * b ^ j ≤ n :=
      (Nat.le_div_iff_mul_le hL).mp (Nat.pow_log_le_self b
        (Nat.div_pos hn hL).ne') |>.trans' (le_of_eq (mul_comm _ _))
    have h₂ : n < L * b ^ (j + 1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_pow_succ_log_self hb _)
    obtain ⟨a, ha, he⟩ := hcov j n h₁ h₂
    exact pos_of_rep A a (fun i => ⟨j, ha i⟩) he
  · intro j _
    let k := Nat.log b (2 ^ j)
    have hk : b ^ k ≤ 2 ^ j := Nat.pow_log_le_self b (by positivity)
    have hk' : 2 ^ j < b ^ (k + 1) := Nat.lt_pow_succ_log_self hb _
    have hs (x : ℕ) (hx : x ≤ 2 ^ j) : x ∈ A ↔ x ∈ (range (k + 1)).biUnion B := by
      rw [mem_biUnion]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i, mem_range.mpr ?_, hi⟩
        by_contra! h
        exact hk'.not_ge ((Nat.pow_le_pow_right (by omega : 0 < b) h).trans ((hmin i x hi).trans hx))
      · rintro ⟨i, _, hi⟩
        exact ⟨i, hi⟩
    refine (prefix_bound A _ r _ hs).trans ((hbd (k + 1)).trans ?_)
    rw [pow_succ, mul_comm (b ^ k), ← mul_assoc]
    exact Nat.mul_le_mul_left _ hk

/-- The finite problem needs no compatibility between different moduli. -/
lemma of_finite (r : ℕ) (hr : 0 < r)
    (h : ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ m : ℕ, N ≤ m ∧ m ≤ C * N ∧ ∃ s : Finset ℕ, (∀ x ∈ s, x < 2 * m) ∧
        (∀ y : ℕ, ∃ v : Fin r → ℕ, (∀ i, v i ∈ s) ∧ (∑ i, v i) ≡ y [MOD m]) ∧
        (∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
          ∑ c ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, c i then 1 else 0) ≤ C * N) :
    ∃ A : Set ℕ, (∀ᶠ n in atTop, f_r A r n > 0) ∧
      ∃ C J : ℕ, ∀ j : ℕ, J ≤ j → ∑ n ∈ range (2 ^ j + 1), f_r A r n ^ 2 ≤ C * 2 ^ j := by
  obtain ⟨C, hC, h⟩ := h
  let D := 2 ^ (2 * r)
  let b := 2 * D
  have hb : 1 < b := by
    have : 0 < D := by unfold D; positivity
    unfold b
    omega
  have hbp : 0 < b := by omega
  let L := 3 * r * C
  let K := L * b
  let E := fun s : Finset ℕ => ∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
          ∑ c ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, c i then 1 else (0 : ℕ)
  have he : E ∅ = 0 := by
    have hz : Fintype.piFinset (fun _ : Fin r => (∅ : Finset ℕ)) = ∅ := by
      ext v
      simp only [Fintype.mem_piFinset, notMem_empty, iff_false]
      exact fun hv => hv ⟨0, hr⟩
    simp [E, hz]
  have hu := union_bound r E (fun _ => rfl)
  choose m hm hM s hs hc hE using fun j : ℕ => h (b ^ j) (pow_pos hbp j)
  let T := fun j i : ℕ => (s j).image (· + (i + 1) * m j)
  let B := fun j => (range K).biUnion (T j)
  apply glue (r := r) (C := C * b ^ K) hb (by unfold L; positivity : 0 < L) B
  · intro j x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    have := hm j
    rw [add_mul, one_mul]
    omega
  · intro j n hl hh
    apply lift_cover hr ((pow_pos hbp j).trans_le (hm j)) (s j) (hs j) (hc j)
    · exact (Nat.mul_le_mul_left (3 * r) (hM j)).trans (by rwa [← mul_assoc])
    · refine hh.trans_le ?_
      rw [pow_succ, mul_comm (b ^ j), ← mul_assoc]
      exact Nat.mul_le_mul_left K (hm j)
  · intro k
    apply accumulate he hu B _ k
    intro j
    have ht (i : ℕ) : E (T j i) ≤ (C * b ^ j) * b ^ i := by
      unfold T
      rw [shift_energy r E (fun _ => rfl)]
      exact (hE j).trans (Nat.le_mul_of_pos_right _ (pow_pos hbp _))
    exact (accumulate he hu (T j) ht K).trans (le_of_eq (mul_right_comm _ _ _))

/-- Averaging over the shift j bounds the number of holes that survive one more translate. -/
lemma overlap {m : ℕ} (hm : 0 < m) (H Y : Finset ℕ) :
    ∃ j < m, (H.filter (fun y => (y + j) % m ∈ Y)).card * m ≤ H.card * Y.card := by
  let c := fun j => (H.filter (fun y => (y + j) % m ∈ Y)).card
  have hc : ∑ j ∈ range m, c j ≤ H.card * Y.card := by
    simp only [c, card_filter]
    rw [sum_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y _
    rw [← card_filter]
    apply card_le_card_of_injOn (fun j => (y + j) % m) (fun _ hj => (mem_filter.mp hj).2)
    intro a ha b hb he
    exact (Nat.ModEq.add_left_cancel' y he).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  have he : ∑ j ∈ range m, c j * m ≤ ∑ _j ∈ range m, H.card * Y.card := by
    rw [← sum_mul, sum_const, card_range, smul_eq_mul, mul_comm m]
    exact Nat.mul_le_mul_right _ hc
  obtain ⟨j, hj, h⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr hm.ne') he
  exact ⟨j, mem_range.mp hj, h⟩

/-- After k translations the remaining holes H satisfy |H| m ^ k ≤ |Y| ^ (k + 1).
To shift a representation, translate a single summand and leave the rest in s. -/
lemma fill {m r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (s Y : Finset ℕ) (hs : ∀ x ∈ s, x < m)
    (hc : ∀ y : ℕ, y % m ∉ Y → ∃ v : Fin r → ℕ,
      (∀ i, v i ∈ s) ∧ (∑ i, v i) ≡ y [MOD m])
    (D : ℕ) (hD : 0 < D) (E : Finset ℕ → ℕ)
    (hu : ∀ s t, E (s ∪ t) ≤ D * (E s + E t))
    (ht : ∀ d : ℕ, E (s.image (· + d)) = E s) (k : ℕ) :
    ∃ H t : Finset ℕ, H.card * m ^ k ≤ Y.card ^ (k + 1) ∧ s ⊆ t ∧
      (∀ x ∈ t, x < 2 * m) ∧ E t ≤ (2 * D) ^ k * E s ∧
      ∀ y : ℕ, y % m ∉ H → ∃ v : Fin r → ℕ,
        (∀ i, v i ∈ t) ∧ (∑ i, v i) ≡ y [MOD m] := by
  induction k with
  | zero =>
    exact ⟨Y, s, by simp, Subset.refl _, fun x hx => by have := hs x hx; omega, by simp, hc⟩
  | succ k ih =>
    obtain ⟨H, t, hcH, hst, hbound, he, hrep⟩ := ih
    obtain ⟨j, hj, ho⟩ := overlap hm H Y
    let u := s.image (· + (m - j))
    refine ⟨H.filter (fun y => (y + j) % m ∈ Y), t ∪ u, ?_, hst.trans subset_union_left, ?_, ?_, ?_⟩
    · rw [pow_succ m, pow_succ _ (k + 1), mul_comm (m ^ k), ← mul_assoc]
      exact (Nat.mul_le_mul_right _ ho).trans
        (by rw [mul_right_comm]; exact Nat.mul_le_mul_right _ hcH)
    · intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact hbound x hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      have := hs _ ha
      omega
    · apply (hu _ _).trans
      have he' : E u ≤ (2 * D) ^ k * E s := by
        unfold u
        rw [ht]
        exact Nat.le_mul_of_pos_left _ (by positivity)
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add he he')).trans
        (le_of_eq (by rw [pow_succ]; ring))
    · intro y hy
      by_cases h : y % m ∈ H
      · have ho' : (y + j) % m ∉ Y := by
          intro h'
          exact hy (mem_filter.mpr ⟨h, by simpa only [Nat.mod_add_mod] using h'⟩)
        obtain ⟨v, hv, heq⟩ := hc (y + j) ho'
        let z : Fin r := ⟨0, hr⟩
        refine ⟨fun i => v i + if i = z then m - j else 0, ?_, ?_⟩
        · intro i
          dsimp only
          split
          · exact mem_union_right _ (mem_image_of_mem _ (hv i))
          · rw [add_zero]
            exact mem_union_left _ (hst (hv i))
        · rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
          refine (heq.add_right (m - j)).trans ?_
          rw [add_assoc, Nat.add_sub_of_le hj.le]
          exact Nat.add_modEq_right
      · obtain ⟨v, hv, heq⟩ := hrep y h
        exact ⟨v, fun i => mem_union_left _ (hv i), heq⟩

/-- The strict inequality forces the final exceptional set to be empty. -/
lemma complete_cover (r : ℕ) (hr : 0 < r)
    (h : ∃ C k : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ m : ℕ, N ≤ m ∧ m ≤ C * N ∧ ∃ s : Finset ℕ, (∀ x ∈ s, x < m) ∧
        (∃ Y : Finset ℕ, Y.card ^ (k + 1) < m ^ k ∧ ∀ y : ℕ, y % m ∉ Y →
          ∃ v : Fin r → ℕ, (∀ i, v i ∈ s) ∧ (∑ i, v i) ≡ y [MOD m]) ∧
        (∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
          ∑ c ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, c i then 1 else 0) ≤ C * N) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∃ m : ℕ, N ≤ m ∧ m ≤ C * N ∧ ∃ s : Finset ℕ, (∀ x ∈ s, x < 2 * m) ∧
        (∀ y : ℕ, ∃ v : Fin r → ℕ, (∀ i, v i ∈ s) ∧ (∑ i, v i) ≡ y [MOD m]) ∧
        (∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
          ∑ c ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, c i then 1 else 0) ≤ C * N := by
  obtain ⟨C, k, hC, h⟩ := h
  let D := 2 ^ (2 * r)
  let E := fun s : Finset ℕ => ∑ a ∈ Fintype.piFinset (fun _ : Fin r => s),
          ∑ c ∈ Fintype.piFinset (fun _ : Fin r => s),
          if ∑ i, a i = ∑ i, c i then 1 else (0 : ℕ)
  have hu := union_bound r E (fun _ => rfl)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨(2 * D) ^ k * C, by positivity, ?_⟩
  intro N hN
  obtain ⟨m, hm, hM, s, hs, ⟨Y, hY, hcov⟩, he⟩ := h N hN
  obtain ⟨H, t, hH, _, ht, hE, hfull⟩ := fill (hN.trans_le hm) hr s Y hs hcov D hD E hu
    (shift_energy r E (fun _ => rfl) s) k
  have hz : H = ∅ := by
    by_contra hn
    have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
    exact (hH.trans_lt hY).not_ge (Nat.le_mul_of_pos_left _ hh)
  refine ⟨m, hm, hM.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))),
    t, ht, fun y => hfull y (by simp [hz]), ?_⟩
  rw [mul_assoc]
  exact hE.trans (Nat.mul_le_mul_left _ he)

theorem main : H1 → H2 → OMA.R_Erdos1192_erdos_1192_R1_H2_R1.H2 := by
  intro h3 h4 r hr
  apply of_finite r (by omega)
  apply complete_cover r (by omega)
  rcases eq_or_lt_of_le hr with h | h
  · subst r
    exact h3
  · exact h4 r h

end OMA.R_Erdos1192_erdos_1192_R1_H2_R1_H2_R1
