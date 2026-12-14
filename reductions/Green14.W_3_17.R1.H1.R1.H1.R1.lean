import OMAReductions.R_Green14_W_3_17_R1_H1_R1
import Mathlib.Tactic

/-! Force additional blue positions or find an endpoint pair at distance four. -/
-- Source: reductions/Green14.W_3_17.R1.H1.R1.lean

namespace OMA.R_Green14_W_3_17_R1_H1_R1_H1_R1

private lemma forced_blue (r : Fin 278 → Bool)
    (hred : ∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true)
    (a d : ℕ) (hd : 0 < d) (hhi : a + 2 * d < 278)
    (h1 : r (Fin.ofNat 278 (a + d)) = true)
    (h2 : r (Fin.ofNat 278 (a + 2 * d)) = true) :
    r (Fin.ofNat 278 a) = false := by
  cases h0 : r (Fin.ofNat 278 a)
  · rfl
  · exfalso
    apply hred ⟨a, by omega⟩ ⟨d, by omega⟩ hd hhi
    intro t
    fin_cases t
    · simpa using h0
    · simpa using h1
    · simpa using h2

def H1 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = true →
    r (Fin.ofNat 278 276) = false →
    r (Fin.ofNat 278 275) = true →
    r (Fin.ofNat 278 272) = false →
    r (Fin.ofNat 278 273) = false →
    r (Fin.ofNat 278 274) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = true →
    r (Fin.ofNat 278 276) = false →
    r (Fin.ofNat 278 275) = true →
    r (Fin.ofNat 278 272) = false →
    r (Fin.ofNat 278 273) = false →
    r (Fin.ofNat 278 274) = true →
    r (Fin.ofNat 278 271) = false →
    r (Fin.ofNat 278 270) = false →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H1_R1.H1 := by
  intro h1 h2 r hred hblue hlo hhi b277 b276 b275 b272
  have b273 : r (Fin.ofNat 278 273) = false :=
    forced_blue r hred 273 2 (by omega) (by omega) b275 b277
  cases b274 : r (Fin.ofNat 278 274)
  · exact h1 r hred hblue hlo hhi b277 b276 b275 b272 b273 b274
  · have b271 : r (Fin.ofNat 278 271) = false :=
      forced_blue r hred 271 3 (by omega) (by omega) b274 b277
    cases b270 : r (Fin.ofNat 278 270)
    · exact h2 r hred hblue hlo hhi b277 b276 b275 b272 b273 b274 b271 b270
    · refine ⟨⟨4, by omega⟩, by simp, fun t => ?_⟩
      fin_cases t
      · exact b270
      · exact b274

end OMA.R_Green14_W_3_17_R1_H1_R1_H1_R1
