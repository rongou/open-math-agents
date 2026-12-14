import OMAStatements.S_arxiv_2503_18827
import Mathlib

private lemma fixed_mem (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [CharP L p] [Algebra (ZMod p) L] (x : L) (hx : x ^ p = x) : x ∈ Set.range (algebraMap (ZMod p) L) := by
  rw [← Subfield.mem_bot_iff_pow_eq_self L p] at hx
  exact (bot_le : (⊥ : Subfield L) ≤ (algebraMap (ZMod p) L).fieldRange) hx

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827.main := by
  intro p _ K L ι _ _ _ _ _ _ _ _ _ a α h
  classical
  have eqn (c : ι → ZMod p) : (∑ i, c i • α i)^p - (∑ i, c i • α i) = algebraMap K L (∑ i, c i • a i) := by
    simp only [Algebra.smul_def, map_sum, map_mul, ← IsScalarTower.algebraMap_apply (ZMod p) K L, ← h, mul_sub, Finset.sum_sub_distrib]
    congr 1
    change frobenius L p _ = _
    simp only [map_sum, map_mul, frobenius_def, ← map_pow, ZMod.pow_card]
  constructor
  · intro hind c hc
    obtain ⟨k,hk⟩ := hc
    apply hind
    let s := ∑ i, c i • α i
    have he : s^p - s = (algebraMap K L k)^p - algebraMap K L k := by
      simpa only [← hk, map_sub, map_pow] using eqn c
    have hf : (s - algebraMap K L k)^p = s - algebraMap K L k := by
      rw [sub_pow_char]
      linear_combination he
    obtain ⟨z,hz⟩ := fixed_mem p L _ hf
    refine ⟨algebraMap (ZMod p) K z + k, ?_⟩
    rw [map_add, ← IsScalarTower.algebraMap_apply (ZMod p) K L, hz]
    change s - _ + _ = s
    abel
  · intro hind c hc
    obtain ⟨k,hk⟩ := hc
    apply hind
    refine ⟨k, (algebraMap K L).injective ?_⟩
    simpa only [map_sub, map_pow, hk] using eqn c
