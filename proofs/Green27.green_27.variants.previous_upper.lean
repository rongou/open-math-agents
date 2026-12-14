import FormalConjectures.GreensOpenProblems.«27»

-- Problem: Green's Open Problem 27 — previous upper
-- Upstream: formal-conjectures FormalConjectures/GreensOpenProblems/27.lean:141 (declaration Green27.green_27.variants.previous_upper)
-- Credit: @philipsaint (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Use an initial interval and a progression of multiples of its step size.
Each residue has three representations with distinct progression summands. -/

open Finset

private def S (p k : ℕ) : Finset (ZMod p) :=
  (range (3 * k)).image (fun x : ℕ => (x : ZMod p)) ∪
    (range ((2 * p) / k + 1)).image (fun j : ℕ => ((j * k : ℕ) : ZMod p))

private lemma mP {p k x : ℕ} (h : x < 3 * k) : (x : ZMod p) ∈ S p k :=
  mem_union_left _ (mem_image.2 ⟨x, mem_range.2 h, rfl⟩)

private lemma nu (p k : ℕ) [NeZero p] (hk : 0 < k) (h2k : 2 * k < p) :
    HasNoUniqueRepresentation (S p k) := by
  rw [HasNoUniqueRepresentation, Set.eq_empty_iff_forall_notMem]
  rintro n ⟨⟨a, b⟩, -, -, -, h4⟩
  let u := n.val + p
  have hun : (u : ZMod p) = n := by simp [u]
  have hu2 : 2 * k ≤ u := by dsimp [u]; omega
  have hu3 : u < 2 * p := by have := n.val_lt; dsimp [u]; omega
  set j := u / k with hj
  have hjk1 : j * k ≤ u := Nat.div_mul_le_self u k
  have hjk2 : u < j * k + k := Nat.lt_div_mul_add hk
  have hj2 : 2 ≤ j := (Nat.le_div_iff_mul_le hk).2 (by linarith)
  have hjM : j ≤ (2 * p) / k := Nat.div_le_div_right hu3.le
  have e1 : (j - 1) * k = j * k - k := Nat.sub_one_mul j k
  have e2 : (j - 2) * k = j * k - 2 * k := Nat.sub_mul j 2 k
  have hne : ∀ x y : ℕ, y < x → x - y < p → ((x : ℕ) : ZMod p) ≠ ((y : ℕ) : ZMod p) := by
    intro x y hba hab heq
    rw [← sub_eq_zero, ← Nat.cast_sub hba.le, ZMod.natCast_eq_zero_iff] at heq
    have := Nat.le_of_dvd (by omega) heq
    omega
  have G : ∀ i : ℕ, i ≤ j → i * k ≤ u → u - i * k < 3 * k →
      ((i * k : ℕ) : ZMod p) = a ∨ ((i * k : ℕ) : ZMod p) = b := fun i hi h1 h2 => by
    have := h4 _ (mP h2 : _ ∈ S p k) _ (mem_union_right _ (mem_image.2 ⟨i, mem_range.2 (by omega), rfl⟩))
      (by rw [← Nat.cast_add, Nat.sub_add_cancel h1, hun])
    tauto
  have d1 := hne (j * k) ((j - 1) * k) (by omega) (by omega)
  have d2 := hne (j * k) ((j - 2) * k) (by omega) (by omega)
  have d3 := hne ((j - 1) * k) ((j - 2) * k) (by omega) (by omega)
  have r0 := G j le_rfl (by omega) (by omega)
  have r1 := G (j - 1) (by omega) (by omega) (by omega)
  have r2 := G (j - 2) (by omega) (by omega) (by omega)
  clear * - d1 d2 d3 r0 r1 r2
  grind only

open Green27 in
theorem OMA.solution : type_of% @Green27.green_27.variants.previous_upper := by
  apply Asymptotics.IsBigO.of_bound 10
  unfold primesAtTop
  rw [Filter.eventually_inf_principal]
  filter_upwards [Filter.eventually_ge_atTop 16] with p hp16 hp
  have : NeZero p := ⟨hp.ne_zero⟩
  have := Fact.mk hp
  let s := Nat.sqrt p
  have hs4 : 4 ≤ s := Nat.le_sqrt.2 hp16
  have hss : p < (s + 1) * (s + 1) := Nat.lt_succ_sqrt p
  have h2k : 2 * (s + 1) < p := by nlinarith [Nat.sqrt_le p]
  have hno := nu p (s + 1) (by omega) h2k
  let A := S p (s + 1)
  have hA2 : 2 ≤ A.card := one_lt_card_iff.2
    ⟨0, 1, by simpa using mP (p := p) (k := s + 1) (x := 0) (by omega),
      by simpa using mP (p := p) (k := s + 1) (x := 1) (by omega), zero_ne_one⟩
  have hmle : m p ≤ A.card :=
    csInf_le ⟨0, by rintro x ⟨B, -, -, rfl⟩; positivity⟩ ⟨_, hA2, hno, rfl⟩
  have hdiv : 2 * p / (s + 1) ≤ 2 * s + 1 :=
    Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by nlinarith))
  have hcard : A.card ≤ 3 * (s + 1) + (2 * p / (s + 1) + 1) :=
    (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans (by simp))
  have hm0 : 0 ≤ m p := Real.sInf_nonneg (by rintro x ⟨B, -, -, rfl⟩; positivity)
  rw [Real.norm_of_nonneg hm0, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have : (A.card : ℝ) ≤ 5 * s + 5 := by exact_mod_cast (by omega : _ ≤ 5 * s + 5)
  linarith [(Real.nat_sqrt_le_real_sqrt : (s : ℝ) ≤ Real.sqrt p),
    Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ p) : (1 : ℝ) ≤ p)]
