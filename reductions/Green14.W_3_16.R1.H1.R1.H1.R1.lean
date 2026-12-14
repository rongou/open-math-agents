import OMAReductions.R_Green14_W_3_16_R1_H1_R1
import Mathlib.Tactic

/-! Force additional blue positions or find an endpoint pair at distance four. -/
-- Source: reductions/Green14.W_3_16.R1.H1.R1.lean

namespace OMA.R_Green14_W_3_16_R1_H1_R1_H1_R1

private lemma forced_blue (r : Fin 237 → Bool)
    (hred : ∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true)
    (a d : ℕ) (hd : 0 < d) (hhi : a + 2 * d < 237)
    (h1 : r (Fin.ofNat 237 (a + d)) = true)
    (h2 : r (Fin.ofNat 237 (a + 2 * d)) = true) :
    r (Fin.ofNat 237 a) = false := by
  cases h0 : r (Fin.ofNat 237 a)
  · rfl
  · exfalso
    apply hred ⟨a, by omega⟩ ⟨d, by omega⟩ hd hhi
    intro t
    fin_cases t
    · simpa using h0
    · simpa using h1
    · simpa using h2

def H1 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    14 ≤ ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card ≤ 120 →
    r (Fin.ofNat 237 236) = true →
    r (Fin.ofNat 237 235) = false →
    r (Fin.ofNat 237 234) = true →
    r (Fin.ofNat 237 231) = false →
    r (Fin.ofNat 237 232) = false →
    r (Fin.ofNat 237 233) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 237 → Bool,
    (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    14 ≤ ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card ≤ 120 →
    r (Fin.ofNat 237 236) = true →
    r (Fin.ofNat 237 235) = false →
    r (Fin.ofNat 237 234) = true →
    r (Fin.ofNat 237 231) = false →
    r (Fin.ofNat 237 232) = false →
    r (Fin.ofNat 237 233) = true →
    r (Fin.ofNat 237 230) = false →
    r (Fin.ofNat 237 229) = false →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R1.H1 := by
  intro h1 h2 r hred hblue hlo hhi b236 b235 b234 b231
  have b232 : r (Fin.ofNat 237 232) = false :=
    forced_blue r hred 232 2 (by omega) (by omega) b234 b236
  cases b233 : r (Fin.ofNat 237 233)
  · exact h1 r hred hblue hlo hhi b236 b235 b234 b231 b232 b233
  · have b230 : r (Fin.ofNat 237 230) = false :=
      forced_blue r hred 230 3 (by omega) (by omega) b233 b236
    cases b229 : r (Fin.ofNat 237 229)
    · exact h2 r hred hblue hlo hhi b236 b235 b234 b231 b232 b233 b230 b229
    · refine ⟨⟨4, by omega⟩, by simp, fun t => ?_⟩
      fin_cases t
      · exact b229
      · exact b233

end OMA.R_Green14_W_3_16_R1_H1_R1_H1_R1
