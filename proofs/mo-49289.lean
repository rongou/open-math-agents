import OMAStatements.S_mo_49289
import Mathlib

namespace OMA.P49289

open OMA.S_mo_49289 Filter Topology Set
open scoped unitInterval

def Y : Type := Set ℕ

instance : TopologicalSpace Y := ⊥

instance : DiscreteTopology Y := ⟨rfl⟩

theorem Y_unc : ¬ Countable Y := by
  intro h
  have h' : Countable (Set ℕ) := h
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

def i0 : C(Unit, Bool) := ContinuousMap.const Unit false

def x0 : C(Y, Bool) := ContinuousMap.const Y false

open Classical in
noncomputable def ind (y : Y) : C(Y, Bool) :=
  ⟨fun z => decide (z = y), continuous_of_discreteTopology⟩

theorem hur_i0 : Hurewicz i0 := by
  intro Z _ f h hfh
  refine ⟨⟨fun p => if p.1 = false then h ((), p.2) else f p.1, ?_⟩, ?_, ?_⟩
  · apply Continuous.if
    · intro a ha
      have hcl : IsClopen {x : Bool × I | x.1 = false} := by
        have e : {x : Bool × I | x.1 = false} = Prod.fst ⁻¹' {false} := by
          ext x
          simp
        rw [e]
        exact (isClopen_discrete _).preimage continuous_fst
      rw [hcl.frontier_eq] at ha
      exact absurd ha (Set.notMem_empty _)
    · exact h.continuous.comp (continuous_const.prodMk continuous_snd)
    · exact f.continuous.comp continuous_fst
  · intro x
    show (if x = false then h ((), 0) else f x) = f x
    by_cases hx : x = false
    · rw [if_pos hx, hx]
      exact hfh ()
    · rw [if_neg hx]
  · intro a t
    show (if i0 a = false then h ((), t) else f (i0 a)) = h (a, t)
    rw [if_pos (show i0 a = false from rfl)]

theorem cg_discrete (X : Type) [TopologicalSpace X] [DiscreteTopology X] :
    CompactlyGenerated X :=
  fun s _ => isClosed_discrete s

theorem cg_compact (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    CompactlyGenerated X := fun s hs => by
  have h := hs X (ContinuousMap.id X)
  simpa using h

abbrev Zs : Type := {p : C(Y, Bool) × I // p.1 = x0 ∨ p.2 = 0}

def f0 : C(C(Y, Bool), Zs) :=
  ⟨fun w => ⟨(w, 0), Or.inr rfl⟩, (continuous_id.prodMk continuous_const).subtype_mk _⟩

def h0 : C(C(Y, Unit) × I, Zs) :=
  ⟨fun p => ⟨(x0, p.2), Or.inl rfl⟩, (continuous_const.prodMk continuous_snd).subtype_mk _⟩

theorem ind_tendsto : Tendsto ind cofinite (𝓝 x0) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hKU
  filter_upwards [hK.finite_of_discrete.eventually_cofinite_notMem] with y hy
  intro z hz
  have hzy : z ≠ y := fun h => hy (h ▸ hz)
  have e : ind y z = x0 z := by simp [ind, x0, hzy]
  rw [e]
  exact hKU hz

theorem not_hur : ¬ Hurewicz (postcomp (Y := Y) i0) := by
  intro hH
  have hpc : ∀ a : C(Y, Unit), postcomp (Y := Y) i0 a = x0 :=
    fun a => ContinuousMap.ext fun y => rfl
  obtain ⟨H, hH0, hH1⟩ := hH Zs f0 h0 (fun a => by
    show (⟨(x0, 0), Or.inl rfl⟩ : Zs) = ⟨(postcomp (Y := Y) i0 a, 0), Or.inr rfl⟩
    exact Subtype.ext (Prod.ext (hpc a).symm rfl))
  have hx0 : ∀ t : I, (H (x0, t)).val.2 = t := by
    intro t
    have h1 := hH1 (ContinuousMap.const Y ()) t
    rw [hpc] at h1
    rw [h1]
    rfl
  have hw0 : ∀ w : C(Y, Bool), (H (w, 0)).val.1 = w := by
    intro w
    rw [hH0]
    rfl
  have hmem : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) ∈ Set.Icc (0:ℝ) 1 := fun n => by
    have hp : (0:ℝ) < (n : ℝ) + 1 := by positivity
    exact ⟨by positivity, by rw [div_le_one hp]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  let tn : ℕ → I := fun n => ⟨1 / ((n : ℝ) + 1), hmem n⟩
  have htn_pos : ∀ n, (0 : I) < tn n := fun n => by
    show (0:ℝ) < 1 / ((n : ℝ) + 1)
    positivity
  have htn : Tendsto tn atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hV : ∀ n, ∀ᶠ y in cofinite, (0 : I) < (H (ind y, tn n)).val.2 := by
    intro n
    have hc : Continuous (fun w : C(Y, Bool) => (H (w, tn n)).val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp
        (H.continuous.comp (continuous_id.prodMk continuous_const)))
    have hnb : {w : C(Y, Bool) | (0 : I) < (H (w, tn n)).val.2} ∈ 𝓝 x0 :=
      (isOpen_lt continuous_const hc).mem_nhds (by
        show (0 : I) < (H (x0, tn n)).val.2
        rw [hx0]
        exact htn_pos n)
    exact ind_tendsto hnb
  have hex : ∃ y : Y, ∀ n, (0 : I) < (H (ind y, tn n)).val.2 := by
    by_contra hne
    have hcount : (⋃ n, {y : Y | ¬ (0 : I) < (H (ind y, tn n)).val.2}).Countable :=
      Set.countable_iUnion fun n => (Filter.eventually_cofinite.1 (hV n)).countable
    have huniv : (⋃ n, {y : Y | ¬ (0 : I) < (H (ind y, tn n)).val.2}) = Set.univ := by
      refine Set.eq_univ_of_forall fun y => ?_
      by_contra hy
      apply hne
      refine ⟨y, fun n => ?_⟩
      by_contra hn
      exact hy (Set.mem_iUnion.2 ⟨n, hn⟩)
    rw [huniv] at hcount
    exact Y_unc (Set.countable_univ_iff.1 hcount)
  obtain ⟨y, hy⟩ := hex
  have hne : ind y ≠ x0 := by
    intro h
    have h2 := congrArg (fun w : C(Y, Bool) => w y) h
    simp [ind, x0] at h2
  have hc : Continuous (fun t : I => (H (ind y, t)).val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp
      (H.continuous.comp (continuous_const.prodMk continuous_id)))
  have hopen : ∀ᶠ t in 𝓝 (0 : I), (H (ind y, t)).val.1 ≠ x0 :=
    (isOpen_ne_fun hc continuous_const).eventually_mem (by
      show (H (ind y, 0)).val.1 ≠ x0
      rw [hw0]
      exact hne)
  obtain ⟨n, hn⟩ := (htn.eventually hopen).exists
  rcases (H (ind y, tn n)).2 with h1 | h2
  · exact hn h1
  · have h3 := hy n
    rw [h2] at h3
    exact lt_irrefl _ h3

end OMA.P49289

theorem OMA.solution : type_of% @OMA.S_mo_49289.main := by
  intro h
  have hcs : CompactSpace C(OMA.P49289.Y, Bool) :=
    (ContinuousMap.homeoFnOfDiscrete (X := OMA.P49289.Y) (Y := Bool)).symm.compactSpace
  exact OMA.P49289.not_hur (h Unit Bool OMA.P49289.Y OMA.P49289.i0
    (OMA.P49289.cg_discrete _) (OMA.P49289.cg_discrete _) (OMA.P49289.cg_discrete _)
    (OMA.P49289.cg_discrete _) (OMA.P49289.cg_compact _) OMA.P49289.hur_i0)
