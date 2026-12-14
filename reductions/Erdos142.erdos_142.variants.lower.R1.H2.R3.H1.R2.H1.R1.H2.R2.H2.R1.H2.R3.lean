import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R1.H2.R3 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R2.H2.R1.H2
-- Credit: @drdedge

/-!
# Canonical lift and two-block dyadic reduction for eventual ZMod p bounds (k >= 5)

Reduces the eventual prime-cyclic stretched-exponential `k`-AP-free bound in `ZMod p` (`k >= 5`)
(`OMA.R_...R1_H2_R2_H2_R1.H1`) to the eventual dyadic interval bound `r k (2 ^ m)` (`H2`),
paired with a proved canonical residue lift and two-block interval submultiplicativity theorem (`H1`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R3

open Erdos142 Real Filter

/-- Canonical residue lift + two-block interval submultiplicativity for `k`-AP-free subsets of `ZMod p`. -/
def H1 : Prop :=
  ∀ (k p M : ℕ), 2 ≤ k → p.Prime → p ≤ 2 * M → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ 2 * r k M

/-- Eventual dyadic-scale stretched-exponential bound on `r k (2 ^ m)` for `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ m : ℕ in atTop,
      (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he⟩

lemma cyclic_card_le_r (k p : ℕ) (hk : 2 ≤ k) (hp : p.Prime) {E : Finset (ZMod p)}
    (hEfree : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) :
    E.card ≤ r k p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let S : Finset ℕ := E.image (fun x : ZMod p => x.val + 1)
  have hScard : S.card = E.card :=
    Finset.card_image_of_injective E fun x y hxy => ZMod.val_injective p (Nat.succ.inj hxy)
  have hSsub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt (ZMod.val_lt x)⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    have ha_mem : a ∈ S := by simpa using hmem 0 (by omega)
    have ha1_mem : a + d ∈ S := by simpa using hmem 1 (by omega)
    have ha_bd := Finset.mem_Icc.mp (hSsub ha_mem)
    have ha1_bd := Finset.mem_Icc.mp (hSsub ha1_mem)
    have hdp : d < p := by omega
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at hval
      omega
    refine hEfree ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), hd_ne, fun i hi => ?_⟩
    obtain ⟨x, hxE, hxeq⟩ := Finset.mem_image.mp (hmem i hi)
    have hx_eq : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = x := by
      have hnat : (a - 1) + i * d = x.val := by omega
      have hcast := congrArg (Nat.cast (R := ZMod p)) hnat
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
    rwa [hx_eq]
  rw [← hScard]
  exact card_le_r hSsub hSfree

lemma dyadic_submult (k M N : ℕ) (hk : 1 < k) (hN : N ≤ 2 * M) : r k N ≤ 2 * r k M := by
  obtain ⟨S, hS, hSfree, hScard⟩ := exists_maximizer (k := k) hk N
  let S₁ := S.filter (fun x => x ≤ M)
  let S₂ := S.filter (fun x => ¬ x ≤ M)
  have hpart : S₁ ∪ S₂ = S := by
    ext x
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S₁ S₂ :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hsum : S₁.card + S₂.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
  have hB₁_sub : S₁ ⊆ Finset.Icc 1 M := by
    intro x hx
    have hxS := Finset.filter_subset _ _ hx
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨hxI.1, hxM⟩
  have hB₁_free : (S₁ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff hk]
    rintro ⟨a, d, hd, hmem⟩
    exact (apFree_iff hk).mp hSfree ⟨a, d, hd, fun i hi =>
      Finset.filter_subset _ _ (hmem i hi)⟩
  let B₂ := S₂.image (fun x => x - M)
  have hinj : Set.InjOn (fun x => x - M) (S₂ : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S₂, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hB₂_card : B₂.card = S₂.card := Finset.card_image_of_injOn hinj
  have hB₂_sub : B₂ ⊆ Finset.Icc 1 M := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have hxI := Finset.mem_Icc.mp (hS hxS)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hB₂_free : (B₂ : Set ℕ).IsAPOfLengthFree k := by
    rw [apFree_iff hk]
    rintro ⟨a, d, hd, hmem⟩
    apply (apFree_iff hk).mp hSfree
    refine ⟨a + M, d, hd, fun i hi => ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (hmem i hi)) with ⟨x, hx, hsub⟩
    have hxS := (Finset.mem_filter.mp hx).1
    have hxM := (Finset.mem_filter.mp hx).2
    have heq : a + M + i * d = x := by omega
    rwa [heq]
  have h1_le : S₁.card ≤ r k M := card_le_r hB₁_sub hB₁_free
  have h2_le : B₂.card ≤ r k M := card_le_r hB₂_sub hB₂_free
  omega

theorem prove_H1 : H1 := fun k p M hk hp hpM E hEfree =>
  (cyclic_card_le_r k p hk hp hEfree).trans (dyadic_submult k M p (by omega) hpM)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  have hk2 : 2 ≤ k := by omega
  obtain ⟨C, c, ε, hC, hc, hε, hdy⟩ := h2 k hk
  rw [Filter.eventually_atTop] at hdy
  obtain ⟨m₀, hm₀⟩ := hdy
  let L : ℝ := 2 * Real.log 2
  have hLpos : 0 < L := mul_pos two_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  let c' : ℝ := c / L ^ ε
  have hc' : 0 < c' := by positivity
  refine ⟨2 * C, c', ε, by positivity, hc', hε, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max 3 (2 ^ m₀), fun p hp_ge hp E hEfree => ?_⟩
  have hp3 : 3 ≤ p := le_of_max_le_left hp_ge
  have hp_pow0 : 2 ^ m₀ ≤ p := le_of_max_le_right hp_ge
  let m : ℕ := Nat.log 2 p
  have hm1 : 1 ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (by omega)
  have hm0 : m₀ ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hp_pow0
  have h2m_le : 2 ^ m ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hp_lt : p < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
  have hp_le : p ≤ 2 * 2 ^ m := by
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  have hp_pow2 : p ≤ 2 ^ (2 * m) :=
    hp_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_pow2R : (p : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by exact_mod_cast hp_pow2
  have hlog_le : Real.log (p : ℝ) ≤ L * (m : ℝ) := by
    calc Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * m)) := Real.log_le_log hpposR hp_pow2R
      _ = ((2 * m : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
      _ = L * (m : ℝ) := by push_cast; dsimp [L]; ring
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hrpow_le : Real.log (p : ℝ) ^ ε ≤ L ^ ε * (m : ℝ) ^ ε := by
    have htmp := Real.rpow_le_rpow hlog_nn hlog_le hε.le
    rwa [Real.mul_rpow hLpos.le (by positivity)] at htmp
  have hLε : L ^ ε ≠ 0 := (Real.rpow_pos_of_pos hLpos ε).ne'
  have hmul_le : c' * Real.log (p : ℝ) ^ ε ≤ c * (m : ℝ) ^ ε := by
    calc c' * Real.log (p : ℝ) ^ ε
        ≤ c' * (L ^ ε * (m : ℝ) ^ ε) := mul_le_mul_of_nonneg_left hrpow_le hc'.le
      _ = c * (m : ℝ) ^ ε := by dsimp [c']; field_simp
  have hexp_le : Real.exp (-c * (m : ℝ) ^ ε) ≤ Real.exp (-c' * Real.log (p : ℝ) ^ ε) :=
    Real.exp_le_exp.mpr (by linarith)
  have hE_sub : (E.card : ℝ) ≤ 2 * (r k (2 ^ m) : ℝ) := by
    exact_mod_cast h1 k p (2 ^ m) hk2 hp hp_le E hEfree
  have hr_dyad : (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) :=
    hm₀ m hm0
  have h2m_r : (2 : ℝ) ^ m ≤ (p : ℝ) := by exact_mod_cast h2m_le
  calc (E.card : ℝ)
      ≤ 2 * (r k (2 ^ m) : ℝ) := hE_sub
    _ ≤ 2 * (C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)) := by gcongr
    _ = (2 * C) * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε) := by ring
    _ ≤ (2 * C) * (p : ℝ) * Real.exp (-c' * Real.log (p : ℝ) ^ ε) := by gcongr

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R3
