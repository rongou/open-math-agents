import OMAReductions.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1

-- Proof of Erdos601.erdos_601.variants.omega_1_omega_plus_2.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos601.erdos_601.variants.omega_1_omega_plus_2.R1.H1`

Proves that any ray-free graph on `(ω_ 1 ^ (ω + 2)).ToType` contains neither an infinite clique
`K_{ℵ₀}` (the sequence itself is a ray) nor an infinite complete bipartite subgraph `K_{ℵ₀, ℵ₀}`
(alternating `f 0, g 0, f 1, g 1, ...` produces an injective infinite path).
-/

namespace OMA.P_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H1

open Ordinal SimpleGraph

lemma no_infinite_clique {V : Type*} (G : SimpleGraph V)
    (hray : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1)))
    (f : ℕ → V) (hf : Function.Injective f) :
    ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j) := by
  intro hcl
  exact hray ⟨f, hf, fun n => hcl n (n + 1) (by omega)⟩

lemma no_infinite_biclique {V : Type*} (G : SimpleGraph V)
    (hray : ¬ ∃ f : ℕ → V, Function.Injective f ∧ ∀ n, G.Adj (f n) (f (n + 1)))
    (f g : ℕ → V) (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : ∀ i j, f i ≠ g j) :
    ¬ ∀ i j, G.Adj (f i) (g j) := by
  intro hbip
  let h : ℕ → V := fun n => if n % 2 = 0 then f (n / 2) else g (n / 2)
  have hinj : Function.Injective h := by
    intro a b hab
    dsimp only [h] at hab
    by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
    · rw [if_pos ha, if_pos hb] at hab
      have := hf hab
      omega
    · rw [if_pos ha, if_neg hb] at hab
      exact absurd hab (hdisj _ _)
    · rw [if_neg ha, if_pos hb] at hab
      exact absurd hab.symm (hdisj _ _)
    · rw [if_neg ha, if_neg hb] at hab
      have := hg hab
      omega
  have hadj : ∀ n, G.Adj (h n) (h (n + 1)) := by
    intro n
    dsimp only [h]
    by_cases hn : n % 2 = 0
    · have hn1 : (n + 1) % 2 ≠ 0 := by omega
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [if_pos hn, if_neg hn1, hdiv]
      exact hbip (n / 2) (n / 2)
    · have hn1 : (n + 1) % 2 = 0 := by omega
      rw [if_neg hn, if_pos hn1]
      exact (hbip ((n + 1) / 2) (n / 2)).symm
  exact hray ⟨h, hinj, hadj⟩

end OMA.P_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H1

theorem OMA.solution : OMA.R_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1.H1 :=
  fun G hray =>
    ⟨OMA.P_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H1.no_infinite_clique G hray,
     OMA.P_Erdos601_erdos_601_variants_omega_1_omega_plus_2_R1_H1.no_infinite_biclique G hray⟩
