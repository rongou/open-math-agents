import OMAStatements.S_mo_457957
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.P457957

lemma countable : {f : ℕ → Bool | Computable f}.Countable := by
  have hinj : Function.Injective (fun f : ℕ → Bool => fun n => Encodable.encode (f n)) := by
    intro f g h
    funext n
    exact Encodable.encode_injective (congrFun h n)
  refine ((Set.countable_range (fun g : {g : ℕ → ℕ // Computable g} => g.1)).preimage hinj).mono ?_
  intro f hf
  exact ⟨⟨_, Computable.encode.comp hf⟩, rfl⟩

lemma single (f : ℕ → Bool) : OMA.S_mo_457957.coin {f} = 0 := by
  have hb : ∀ n : ℕ, OMA.S_mo_457957.coin {f} ≤ (2⁻¹ : ENNReal) ^ n := by
    intro n
    calc OMA.S_mo_457957.coin {f}
        ≤ OMA.S_mo_457957.coin (Set.pi (Finset.range n : Set ℕ) (fun i => {f i})) := by
          apply measure_mono
          intro g hg
          rw [Set.mem_singleton_iff] at hg
          subst hg
          intro i _; rfl
      _ = (2⁻¹ : ENNReal) ^ n := by
          unfold OMA.S_mo_457957.coin
          erw [Measure.infinitePi_pi (μ := fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure) (s := Finset.range n) (t := fun i => {f i}) (fun i _ => measurableSet_singleton _)]
          simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have ht : Tendsto (fun n : ℕ => (2⁻¹ : ENNReal) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (ge_of_tendsto' ht hb) (by simp)

end OMA.P457957

theorem OMA.solution : type_of% @OMA.S_mo_457957.main := by
  have h := (measure_biUnion_null_iff (μ := OMA.S_mo_457957.coin) OMA.P457957.countable
    (s := fun f => ({f} : Set (ℕ → Bool)))).mpr (fun f _ => OMA.P457957.single f)
  rw [Set.biUnion_of_singleton] at h
  exact h
