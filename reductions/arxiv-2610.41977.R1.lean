import OMAStatements.S_arxiv_2610_41977
import Mathlib

/-!
# Reduction for the weak OR-capacity conjecture

Graph homomorphisms preserve the finite clique certificates for
OR-capacity. The conjecture reduces to homomorphism-incomparable finite
cores with at least one small ordinary clique number.
-/

namespace OMA.R_arxiv_2610_41977_R1

open SimpleGraph OMA.S_arxiv_2610_41977

private def rates {V : Type} (G : SimpleGraph V) : Set ℝ :=
  {c | ∃ r : ℕ, 0 < r ∧ c = ((orPower G r).cliqueNum : ℝ) ^ (1 / (r : ℝ))}

private theorem rates_nonempty {V : Type} (G : SimpleGraph V) : (rates G).Nonempty :=
  ⟨_, 1, Nat.one_pos, rfl⟩

private theorem clique_le_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    G.cliqueNum ≤ Fintype.card V := by
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  exact Finset.card_le_univ s

theorem clique_mono {V W : Type} [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) : G.cliqueNum ≤ H.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hinj : Set.InjOn f (s : Set V) := by
    intro x hx y hy he
    by_contra hn
    exact (f.map_rel (hs.isClique hx hy hn)).ne he
  have ht : H.IsClique (s.image f : Set W) := by
    intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact f.map_rel (hs.isClique ha hb (ne_of_apply_ne _ hne))
  rw [← hs.card_eq, ← Finset.card_image_of_injOn hinj]
  exact ht.card_le_cliqueNum

private theorem rates_le_card {V : Type} [Fintype V] (G : SimpleGraph V) {c : ℝ}
    (hc : c ∈ rates G) : c ≤ (Fintype.card V : ℝ) := by
  obtain ⟨r, hr, rfl⟩ := hc
  have hcard := clique_le_card (orPower G r)
  rw [Fintype.card_fun, Fintype.card_fin] at hcard
  have hcast : ((orPower G r).cliqueNum : ℝ) ≤ (Fintype.card V : ℝ) ^ r := by
    exact_mod_cast hcard
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hexp : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp
  calc
    _ ≤ ((Fintype.card V : ℝ) ^ r) ^ (1 / (r : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hcast (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by positivity), hexp, Real.rpow_one]

private theorem rates_bdd {V : Type} [Fintype V] (G : SimpleGraph V) :
    BddAbove (rates G) :=
  ⟨(Fintype.card V : ℝ), fun _ h ↦ rates_le_card G h⟩

theorem capacity_le_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    orCapacity G ≤ (Fintype.card V : ℝ) :=
  csSup_le (rates_nonempty G) (fun _ h ↦ rates_le_card G h)

theorem clique_le_capacity {V : Type} [Fintype V] (G : SimpleGraph V) :
    (G.cliqueNum : ℝ) ≤ orCapacity G := by
  let f : G →g orPower G 1 :=
    { toFun := fun v _ ↦ v
      map_rel' := fun h ↦ iSup_adj.mpr ⟨0, h⟩ }
  calc
    _ ≤ ((orPower G 1).cliqueNum : ℝ) := by exact_mod_cast clique_mono f
    _ ≤ _ := le_csSup (rates_bdd G) ⟨1, Nat.one_pos, by simp⟩

theorem capacity_mono {V W : Type} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G →g H) : orCapacity G ≤ orCapacity H := by
  apply csSup_le (rates_nonempty G)
  rintro _ ⟨r, hr, rfl⟩
  let fpower : orPower G r →g orPower H r :=
    { toFun := fun x j ↦ f (x j)
      map_rel' := fun h ↦ by
        obtain ⟨i, hi⟩ := iSup_adj.mp h
        exact iSup_adj.mpr ⟨i, f.map_rel hi⟩ }
  have hc : ((orPower G r).cliqueNum : ℝ) ≤ ((orPower H r).cliqueNum : ℝ) := by
    exact_mod_cast clique_mono fpower
  exact (Real.rpow_le_rpow (by positivity) hc (by positivity)).trans
    (le_csSup (rates_bdd H) ⟨r, hr, rfl⟩)

theorem product_mono {U V X Y : Type} [Fintype X] [Fintype Y]
    {G : SimpleGraph U} {H : SimpleGraph V} {K : SimpleGraph X} {L : SimpleGraph Y}
    (f : G →g K) (g : H →g L) :
    orCapacity (categoricalProduct G H) ≤ orCapacity (categoricalProduct K L) :=
  capacity_mono
    { toFun := fun v ↦ (f v.1, g v.2)
      map_rel' := fun h ↦ ⟨f.map_rel h.1, g.map_rel h.2⟩ }

private def IsCore {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ f : G →g G, Function.Injective f

/-- Homomorphism-comparable graphs have the exact smaller product capacity. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    (Nonempty (G →g H) ∨ Nonempty (H →g G)) →
    orCapacity (categoricalProduct G H) = min (orCapacity G) (orCapacity H)

/-- The product's ordinary clique number and the first capacity threshold. -/
def H2 : Prop :=
  (∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    (categoricalProduct G H).cliqueNum = min G.cliqueNum H.cliqueNum) ∧
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)), 1 < orCapacity G → 2 ≤ G.cliqueNum)

/-- Every finite graph admits homomorphisms both ways with a finite core. -/
def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ∃ (m : ℕ) (K : SimpleGraph (Fin m)),
    Nonempty (G →g K) ∧ Nonempty (K →g G) ∧ IsCore K

/-- The remaining pairs consist of incomparable cores with a small clique number. -/
def H4 : Prop :=
  ∀ B : ℝ, 2 ≤ B → ∃ T : ℝ, 0 < T ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
      T ≤ min (orCapacity G) (orCapacity H) →
      IsCore G → IsCore H → ¬ Nonempty (G →g H) → ¬ Nonempty (H →g G) →
      (min G.cliqueNum H.cliqueNum : ℝ) ≤ B →
      B < orCapacity (categoricalProduct G H)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2610_41977.main := by
  intro comparable hclique core remaining B hB
  obtain ⟨cliqueProduct, twoClique⟩ := hclique
  by_cases hsmall : B < 2
  · refine ⟨2, by norm_num, ?_⟩
    intro n m G H hmin
    have hg := twoClique n G (by linarith [hmin.trans (min_le_left _ _)])
    have hh := twoClique m H (by linarith [hmin.trans (min_le_right _ _)])
    have htwo : (2 : ℝ) ≤ (categoricalProduct G H).cliqueNum := by
      exact_mod_cast (cliqueProduct n m G H).symm ▸ (le_min hg hh)
    exact hsmall.trans_le (htwo.trans (clique_le_capacity _))
  obtain ⟨T, hT, hremaining⟩ := remaining B (le_of_not_gt hsmall)
  refine ⟨max T (B + 1), hT.trans_le (le_max_left _ _), ?_⟩
  intro n m G H hmin
  obtain ⟨n', G', ⟨fG⟩, ⟨gG⟩, hcG⟩ := core n G
  obtain ⟨m', H', ⟨fH⟩, ⟨gH⟩, hcH⟩ := core m H
  have hmin' : max T (B + 1) ≤ min (orCapacity G') (orCapacity H') :=
    hmin.trans (min_le_min (capacity_mono fG) (capacity_mono fH))
  apply lt_of_lt_of_le _ (product_mono gG gH)
  by_cases hhom : Nonempty (G' →g H') ∨ Nonempty (H' →g G')
  · rw [comparable n' m' G' H' hhom]
    linarith [(le_max_right T (B + 1)).trans hmin']
  by_cases hcl : (min G'.cliqueNum H'.cliqueNum : ℝ) ≤ B
  · exact hremaining n' m' G' H' ((le_max_left _ _).trans hmin') hcG hcH
      (fun h ↦ hhom (Or.inl h)) (fun h ↦ hhom (Or.inr h)) hcl
  · exact (lt_of_not_ge hcl).trans_le (by
      simpa only [cliqueProduct n' m' G' H', Nat.cast_min] using
        clique_le_capacity (categoricalProduct G' H'))

end OMA.R_arxiv_2610_41977_R1
