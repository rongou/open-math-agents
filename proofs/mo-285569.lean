import OMAStatements.S_mo_285569
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Order.WellFounded

open OMA.S_mo_285569

theorem OMA.solution : type_of% @OMA.S_mo_285569.main := by
  letI : TopologicalSpace ℕ := Topology.upperSet ℕ
  letI : Topology.IsUpperSet ℕ := ⟨rfl⟩
  refine ⟨ℕ, inferInstance, inferInstance, ?_, ?_⟩
  · intro f
    have hf : Monotone (f : ℕ → ℕ) :=
      Topology.IsUpperSet.monotone_iff_continuous.mpr f.continuous
    have hg : Monotone (f.symm : ℕ → ℕ) :=
      Topology.IsUpperSet.monotone_iff_continuous.mpr f.symm.continuous
    have hfs := hf.strictMono_of_injective f.injective
    have hgs := hg.strictMono_of_injective f.symm.injective
    apply Homeomorph.ext
    intro n
    change f n = n
    apply le_antisymm
    · have h : f n ≤ f.symm (f n) := hgs.le_apply
      simpa using h
    · exact hfs.le_apply
  · let tail : ∀ a : ℕ, ℕ ≃ₜ Set.Ici a := fun a =>
      { toFun := fun n => ⟨n + a, by change a ≤ n + a; omega⟩
        invFun := fun n => n.val - a
        left_inv := by intro n; simp
        right_inv := by
          intro n
          apply Subtype.ext
          have hn : a ≤ n.val := n.property
          change n.val - a + a = n.val
          omega
        continuous_toFun := by
          have hm : Monotone (fun n : ℕ => n + a) := by
            intro x y hxy
            change x + a ≤ y + a
            omega
          exact (Topology.IsUpperSet.monotone_iff_continuous.mp hm).subtype_mk _
        continuous_invFun := by
          have hm : Monotone (fun n : ℕ => n - a) := by
            intro x y hxy
            change x - a ≤ y - a
            omega
          exact (Topology.IsUpperSet.monotone_iff_continuous.mp hm).comp continuous_subtype_val }
    intro x y
    refine ⟨Set.Ici x, Set.Ici y, Set.mem_Ici.mpr le_rfl, Set.mem_Ici.mpr le_rfl, ?_, ?_, (tail x).symm.trans (tail y), ?_⟩
    · exact Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (fun _ _ h hab => le_trans hab h)
    · exact Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (fun _ _ h hab => le_trans hab h)
    · apply Subtype.ext
      change x - x + y = y
      omega
