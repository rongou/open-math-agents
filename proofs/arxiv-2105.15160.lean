import OMAStatements.S_arxiv_2105_15160

/-!
Proof of the main result of arXiv:2105.15160 (Richard Zach). The epimorphism is the paper's
map `g⁻¹ : FC → FC/≡ ≅ NC`: `Nn ↦ ff`, `Ff, Nf ↦ fu`, `Fn ↦ ft`, `Nt, Tt ↦ uf`,
`Bb, Fb, Nb, Tb ↦ uu`, `Bt, Ft ↦ ut`, `Tn ↦ tf`, `Bf, Tf ↦ tu`, `Bn ↦ tt`. All conditions
are finite and checked by `decide`.
-/

open OMA.S_arxiv_2105_15160

instance : Fintype K3 := ⟨{.f, .u, .t}, by intro x; cases x <;> decide⟩
instance : Fintype FDE := ⟨{.B, .T, .F, .N}, by intro x; cases x <;> decide⟩
instance : Fintype AC2 := ⟨{.b, .t, .f, .n}, by intro x; cases x <;> decide⟩

/-- The epimorphism of the paper. -/
def h : FC → NC
  | (.N, .n) => (.f, .f)
  | (.F, .f) => (.f, .u)
  | (.N, .f) => (.f, .u)
  | (.F, .n) => (.f, .t)
  | (.N, .t) => (.u, .f)
  | (.T, .t) => (.u, .f)
  | (_, .b) => (.u, .u)
  | (.B, .t) => (.u, .t)
  | (.F, .t) => (.u, .t)
  | (.T, .n) => (.t, .f)
  | (.B, .f) => (.t, .u)
  | (.T, .f) => (.t, .u)
  | (.B, .n) => (.t, .t)

instance (x : FC) : Decidable (FC.des x) := by unfold FC.des FDE.des AC2.des; infer_instance
instance (x : NC) : Decidable (NC.des x) := by unfold NC.des; infer_instance

theorem final :
    ∃ h : FC → NC, Function.Surjective h ∧
      (∀ x, h (FC.neg x) = NC.neg (h x)) ∧
      (∀ x y, h (FC.and x y) = NC.and (h x) (h y)) ∧
      (∀ x y, h (FC.or x y) = NC.or (h x) (h y)) ∧
      (∀ x, FC.des x ↔ NC.des (h x)) :=
  ⟨h, by decide, by decide, by decide, by decide, by decide⟩


theorem OMA.solution : type_of% @OMA.S_arxiv_2105_15160.main := final
