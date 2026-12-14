import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R3

-- Proof of Erdos78.erdos_78.variants.strongly_explicit.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos78.erdos_78.variants.strongly_explicit.R3.H1`

Proves:
1. Monotonicity of `Erdos78.NoHomogeneousSet` via `SimpleGraph.CliqueFree.mono`.
2. `K * Nat.log 2 n ≤ ⌈(K / log 2) * log n⌉₊` for `K ≥ 1`, `n ≥ 1`.
3. Pure `Finset (Fin n)` combinatorial characterization of `NoHomogeneousSet (stronglyExplicitGraph adj n) m`.
-/

namespace OMA.P_Erdos78_erdos_78_variants_strongly_explicit_R3_H1

open Real SimpleGraph Finset

lemma noHomogeneous_mono {n : ℕ} (G : SimpleGraph (Fin n)) {m m' : ℕ}
    (h : Erdos78.NoHomogeneousSet G m) (hle : m ≤ m') :
    Erdos78.NoHomogeneousSet G m' :=
  ⟨h.1.mono hle, h.2.mono hle⟩

lemma natLog_le_ceil_log (K n : ℕ) (hK : 1 ≤ K) (hn : 1 ≤ n) :
    K * Nat.log 2 n ≤ ⌈((K : ℝ) / Real.log 2) * Real.log (n : ℝ)⌉₊ := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog_le : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : ((K * Nat.log 2 n : ℕ) : ℝ) ≤ ((K : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
    push_cast
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have h1 : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2).mpr hlog_le
    calc (K : ℝ) * (Nat.log 2 n : ℝ)
        ≤ (K : ℝ) * (Real.log (n : ℝ) / Real.log 2) := mul_le_mul_of_nonneg_left h1 hK0
      _ = ((K : ℝ) / Real.log 2) * Real.log (n : ℝ) := by ring
  exact_mod_cast (hmul.trans (Nat.le_ceil _))

lemma stronglyExplicitGraph_noHomogeneous (adj : ℕ × ℕ × ℕ → Bool) (n m : ℕ)
    (h : ∀ S : Finset (Fin n), S.card = m →
      (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ adj (n, u.val, v.val) = false ∧ adj (n, v.val, u.val) = false) ∧
      (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (adj (n, u.val, v.val) = true ∨ adj (n, v.val, u.val) = true))) :
    Erdos78.NoHomogeneousSet (Erdos78.stronglyExplicitGraph adj n) m := by
  constructor
  · intro S ⟨hScl, hScard⟩
    obtain ⟨u, hu, v, hv, hne, h1, h2⟩ := (h S hScard).1
    have hadj : (Erdos78.stronglyExplicitGraph adj n).Adj u v := hScl hu hv hne
    simp only [Erdos78.stronglyExplicitGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with htrue | htrue
    · exact absurd htrue (by simp [h1])
    · exact absurd htrue (by simp [h2])
  · intro S ⟨hScl, hScard⟩
    obtain ⟨u, hu, v, hv, hne, hor⟩ := (h S hScard).2
    have hadj : (Erdos78.stronglyExplicitGraph adj n)ᶜ.Adj u v := hScl hu hv hne
    rw [SimpleGraph.compl_adj] at hadj
    apply hadj.2
    simp only [Erdos78.stronglyExplicitGraph, SimpleGraph.fromRel_adj]
    exact ⟨hne, hor⟩

end OMA.P_Erdos78_erdos_78_variants_strongly_explicit_R3_H1

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R3.H1 :=
  ⟨fun G => OMA.P_Erdos78_erdos_78_variants_strongly_explicit_R3_H1.noHomogeneous_mono G,
   OMA.P_Erdos78_erdos_78_variants_strongly_explicit_R3_H1.natLog_le_ceil_log,
   OMA.P_Erdos78_erdos_78_variants_strongly_explicit_R3_H1.stronglyExplicitGraph_noHomogeneous⟩
