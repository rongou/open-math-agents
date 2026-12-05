import OMAStatements.S_mo_180654
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_180654.main := by
  intro X _ τ
  let _i : TopologicalSpace (TopologicalSpace.Closeds X) := τ
  have hind : Topology.IsInducing (OMA.S_mo_180654.membership (X := X)) := ⟨rfl⟩
  have hinj : Function.Injective (OMA.S_mo_180654.membership (X := X)) := by
    intro s t hst
    ext x
    have := congrFun hst x
    simpa [OMA.S_mo_180654.membership] using this
  have hcont : Continuous (OMA.S_mo_180654.membership (X := X)) := hind.continuous
  have h1 : ∀ x, Continuous fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
      OMA.S_mo_180654.membership st.1 x :=
    fun x => (continuous_apply x).comp (hcont.comp continuous_fst)
  have h2 : ∀ x, Continuous fun st : TopologicalSpace.Closeds X × TopologicalSpace.Closeds X =>
      OMA.S_mo_180654.membership st.2 x :=
    fun x => (continuous_apply x).comp (hcont.comp continuous_snd)
  refine ⟨T2Space.of_injective_continuous hinj hcont, ?_, ?_, ?_⟩
  · rw [hind.continuous_iff]
    refine continuous_pi fun x => ?_
    have h3 : Continuous fun p : Bool × Bool => p.1 && p.2 := continuous_of_discreteTopology
    convert h3.comp ((h1 x).prodMk (h2 x)) using 1
    funext st
    simp only [OMA.S_mo_180654.membership, Function.comp]
    rw [Bool.eq_iff_iff]
    simp
  · rw [hind.continuous_iff]
    refine continuous_pi fun x => ?_
    have h3 : Continuous fun p : Bool × Bool => p.1 || p.2 := continuous_of_discreteTopology
    convert h3.comp ((h1 x).prodMk (h2 x)) using 1
    funext st
    simp only [OMA.S_mo_180654.membership, Function.comp]
    rw [Bool.eq_iff_iff]
    simp
  · intro _
    constructor
    · intro h
      refine discreteTopology_iff_isOpen_singleton.2 fun a => ?_
      have := (h ⟨{a}, isClosed_singleton⟩).isOpen_compl
      simpa using this
    · intro hd s
      exact isClosed_discrete _
