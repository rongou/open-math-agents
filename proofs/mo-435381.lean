import OMAStatements.S_mo_435381
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.List

open OMA.S_mo_435381

theorem OMA.solution : type_of% @OMA.S_mo_435381.main := by
  classical
  have hrefl : ∀ c : Cond, le c c := by
    intro c
    refine ⟨Finset.Subset.refl _, fun σ => ⟨[], [], ?_⟩⟩
    simp
  have htrans : ∀ c₁ c₂ c₃ : Cond, le c₁ c₂ → le c₂ c₃ → le c₁ c₃ := by
    rintro c₁ c₂ c₃ ⟨hs₁, he₁⟩ ⟨hs₂, he₂⟩
    refine ⟨hs₂.trans hs₁, fun σ => ?_⟩
    obtain ⟨η₁, θ₁, h₁⟩ := he₁ σ
    let σ' : NonemptyStr := ⟨σ.1 ++ η₁, by simp [σ.2]⟩
    obtain ⟨η₂, θ₂, h₂⟩ := he₂ σ'
    refine ⟨η₁ ++ η₂, θ₂ ++ θ₁, ?_⟩
    have hσeq : (⟨σ'.1 ++ η₂, by simp [σ'.2]⟩ : NonemptyStr) =
        ⟨σ.1 ++ (η₁ ++ η₂), by simp [σ.2]⟩ :=
      Subtype.ext (List.append_assoc σ.1 η₁ η₂)
    rw [h₁, h₂, hσeq]
    simp [List.append_assoc]
  have hcommon : ∀ c₁ c₂ : Cond, c₁.stem = c₂.stem →
      ∃ c : Cond, c.stem = c₁.stem ∧ le c c₁ ∧ le c c₂ := by
    intro c₁ c₂ hstem
    let inDom : NonemptyStr → Prop := fun σ => ∃ b : NonemptyStr, (σ, b) ∈ c₁.stem
    let piExt : NonemptyStr → NonemptyStr := fun σ =>
      if inDom σ then c₁.ext σ
      else ⟨(c₁.ext σ).1 ++ (c₂.ext ⟨σ.1 ++ (c₁.ext σ).1, by simp [σ.2]⟩).1,
        by simp [(c₁.ext σ).2]⟩
    let c : Cond := {
      stem := c₁.stem
      ext := piExt
      extends_stem := fun a b hab => by
        have hdom : inDom a := ⟨b, hab⟩
        simp only [piExt, if_pos hdom]
        exact c₁.extends_stem a b hab
    }
    refine ⟨c, rfl, ?_, ?_⟩
    · refine ⟨Finset.Subset.refl _, fun σ => ?_⟩
      by_cases hdom : inDom σ
      · refine ⟨[], [], ?_⟩
        simp only [c, piExt, if_pos hdom, List.nil_append, List.append_nil]
      · refine ⟨[], (c₂.ext ⟨σ.1 ++ (c₁.ext σ).1, by simp [σ.2]⟩).1, ?_⟩
        simp only [c, piExt, if_neg hdom, List.nil_append, List.append_nil]
    · refine ⟨by rw [hstem], fun σ => ?_⟩
      by_cases hdom : inDom σ
      · rcases hdom with ⟨b, hb⟩
        have hdom' : inDom σ := ⟨b, hb⟩
        refine ⟨[], [], ?_⟩
        have h1 : c₁.ext σ = b := c₁.extends_stem σ b hb
        have h2 : c₂.ext σ = b := c₂.extends_stem σ b (hstem ▸ hb)
        simp only [c, piExt, if_pos hdom', List.nil_append, List.append_nil, h1, h2]
      · refine ⟨(c₁.ext σ).1, [], ?_⟩
        simp only [c, piExt, if_neg hdom, List.append_nil]
  refine ⟨hrefl, htrans, hcommon, ?_⟩
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat (Finset (NonemptyStr × NonemptyStr))
  refine ⟨fun c => g c.stem, fun c₁ c₂ h => ?_⟩
  obtain ⟨c, _, hc₁, hc₂⟩ := hcommon c₁ c₂ (hg h)
  exact ⟨c, hc₁, hc₂⟩
