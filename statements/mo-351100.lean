import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Stone–Čech corona characterization of the fiber at `1`

Source: https://mathoverflow.net/questions/351100 (question body remark that for a compact
Hausdorff space `S`, the fiber of `1` under the Stone–Čech extension
`βπ₂ : β(S × [0, 1)) → [0, 1]` equals the Stone–Čech corona `β(S × [0, 1)) \ (S × [0, 1))`).
Credit: @yhay81

For a compact Hausdorff space `S`, let `X = S × Set.Ico (0 : ℝ) 1` and let
`projSnd S : X → Set.Icc (0 : ℝ) 1` be the continuous projection onto the second coordinate.
Let `betaProjSnd S : StoneCech X → Set.Icc (0 : ℝ) 1` be its Stone–Čech extension
`stoneCechExtend`. We state that the fiber `(betaProjSnd S) ⁻¹' {⟨1, ...⟩}` equals the
complement `(Set.range (stoneCechUnit : X → StoneCech X))ᶜ`.

Not stated here: the characterization of maps `CS → B` for compact `B ⊆ [-1, 1]^J` and the
relationship of the functor `S ↦ CS` to the Borsuk shape category (the question's open inquiry).
-/

namespace OMA.S_mo_351100

/-- The second-coordinate projection `S × [0, 1) → [0, 1]`. -/
def projSnd (S : Type*) (p : S × Set.Ico (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨p.2.1, p.2.2.1, le_of_lt p.2.2.2⟩

/-- The Stone–Čech extension `βπ₂ : β(S × [0, 1)) → [0, 1]`. -/
noncomputable def betaProjSnd (S : Type*) [TopologicalSpace S] :
    StoneCech (S × Set.Ico (0 : ℝ) 1) → Set.Icc (0 : ℝ) 1 :=
  stoneCechExtend (α := S × Set.Ico (0 : ℝ) 1) (β := Set.Icc (0 : ℝ) 1)
    (g := projSnd S) ((continuous_subtype_val.comp continuous_snd).subtype_mk _)

theorem main :
    ∀ (S : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S],
      (betaProjSnd S) ⁻¹' {⟨(1 : ℝ), by norm_num⟩} =
        (Set.range (stoneCechUnit : S × Set.Ico (0 : ℝ) 1 →
          StoneCech (S × Set.Ico (0 : ℝ) 1)))ᶜ := by
  sorry

end OMA.S_mo_351100
