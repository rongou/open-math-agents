import OMAStatements.S_mo_270208
import Mathlib
open Topology Set Cardinal OMA.S_mo_270208
open scoped Cardinal
theorem OMA.solution : type_of% @OMA.S_mo_270208.main := by
  classical
  refine ⟨?_, inferInstance, ?_⟩
  · refine ⟨⟨fun p x => unitInterval.symm p.1 * p.2 x, by fun_prop⟩, ?_, ?_⟩ <;> intro x <;> ext i <;> simp
  intro B _ _ _ _ _ _ ⟨c,hc⟩
  letI := c
  letI := hc
  let C := (univ : Set (B × Fiber))
  let f : (Σ n, RelCWComplex.cell C n × (Fin n → ℝ)) → B × Fiber := fun ⟨n,i,x⟩ => RelCWComplex.map n i x
  have hs : Function.Surjective f := by
    intro y
    have hy : y ∈ C := mem_univ _
    dsimp [C] at hy
    rw [← c.union'] at hy
    
    simp only [mem_iUnion, RelCWComplex.closedCell, mem_image] at hy
    obtain ⟨n,i,x,_,hx⟩ := hy
    exact ⟨⟨n,i,x⟩,hx⟩
  have hsmall : #(Σ n, RelCWComplex.cell C n × (Fin n → ℝ)) ≤ 𝔠 := by
    rw [mk_sigma]
    apply le_trans (sum_le_mk_mul_iSup _)
    rw [mk_nat]
    apply le_trans _ (le_of_eq (aleph0_mul_eq aleph0_le_continuum))
    gcongr
    apply ciSup_le
    intro n
    rw [mk_prod, mk_arrow, mk_real]
    haveI : Finite (RelCWComplex.cell C n) := RelCWComplex.FiniteType.finite_cell n
    simp only [lift_id] 
    have hp : 𝔠 ^ #(Fin n) ≤ 𝔠 ^ ℵ₀ := by
      apply power_le_power_left <;> first | exact mk_le_aleph0 | exact continuum_ne_zero | positivity
    rw [continuum_power_aleph0] at hp
    grw [mk_le_aleph0 (α := RelCWComplex.cell C n), hp]
    exact le_of_eq (aleph0_mul_eq aleph0_le_continuum)
  let g : Set ℝ → B × Fiber := fun s => (Classical.choice ‹Nonempty B›, fun x => if x ∈ s then 1 else 0)
  have hg : Function.Injective g := by
    intro s t h
    ext x
    have e := congrFun (congrArg Prod.snd h) x
    by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp_all [g]
  have hh := (mk_le_of_injective hg).trans ((mk_le_of_surjective hs).trans hsmall)
  rw [mk_set, mk_real] at hh
  exact (not_le_of_gt (cantor 𝔠)) hh
