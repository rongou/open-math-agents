import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R5
-- Source proof is linked in the pull request.
-- The final three inequalities simplify the corresponding coordinate of the pruning bound.
-- Minimum degree pruning by a least subfamily: removing all triples through a light (coordinate, vertex)
-- pair loses fewer than (eta/6)|S| triples and kills that pair for good; there are 3|S| pairs.

namespace MinDegreePrune

/-- Minimum degree pruning. Elements of T₁ carry labels π i f in a finite set V, one for each coordinate i.
There is a subfamily in which every label that occurs is carried by at least θ members, and at most
θ times the number of (coordinate, label) pairs many members are lost: take a subfamily of least
cardinality among those satisfying |T₁| ≤ |T| + θ #(dead pairs of T). -/
theorem prune {α V ι : Type*} [DecidableEq α] [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (π : ι → α → V) (θ : ℝ) (hθ : 0 ≤ θ) (T₁ : Finset α) :
    ∃ T₂ ⊆ T₁, (T₁.card : ℝ) ≤ (T₂.card : ℝ) + θ * ((Fintype.card ι : ℝ) * (Fintype.card V : ℝ)) ∧
      ∀ e ∈ T₂, ∀ i, θ ≤ ((T₂.filter (fun f => π i f = π i e)).card : ℝ) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Finset α → Finset (ι × V),
      ∀ T x, x ∈ D T ↔ ∀ f ∈ T, π x.1 f ≠ x.2 :=
    ⟨fun T => Finset.univ.filter (fun x => ∀ f ∈ T, π x.1 f ≠ x.2), fun T x => by simp⟩
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Finset (Finset α),
      ∀ T, T ∈ 𝒜 ↔ T ⊆ T₁ ∧ (T₁.card : ℝ) ≤ (T.card : ℝ) + θ * ((D T).card : ℝ) :=
    ⟨T₁.powerset.filter (fun T => (T₁.card : ℝ) ≤ (T.card : ℝ) + θ * ((D T).card : ℝ)),
      fun T => by rw [Finset.mem_filter, Finset.mem_powerset]⟩
  have hne : 𝒜.Nonempty :=
    ⟨T₁, (h𝒜 T₁).mpr ⟨Finset.Subset.refl _,
      le_add_of_nonneg_right (mul_nonneg hθ (Nat.cast_nonneg _))⟩⟩
  obtain ⟨T₂, hT₂, hmin⟩ := Finset.exists_min_image 𝒜 Finset.card hne
  obtain ⟨hsub, hΦ⟩ := (h𝒜 T₂).mp hT₂
  refine ⟨T₂, hsub, ?_, ?_⟩
  · have hDle : ((D T₂).card : ℝ) ≤ (Fintype.card ι : ℝ) * (Fintype.card V : ℝ) := by
      have h := Finset.card_le_univ (D T₂)
      rw [Fintype.card_prod] at h
      exact_mod_cast h
    have h2 := mul_le_mul_of_nonneg_left hDle hθ
    linarith
  · intro e he i
    by_contra hlt
    have hlt' : ((T₂.filter (fun f => π i f = π i e)).card : ℝ) < θ := lt_of_not_ge hlt
    obtain ⟨F, hF⟩ : ∃ F : Finset α, F = T₂.filter (fun f => π i f = π i e) := ⟨_, rfl⟩
    rw [← hF] at hlt'
    have hFmem : ∀ f, f ∈ F ↔ f ∈ T₂ ∧ π i f = π i e := by
      intro f
      rw [hF, Finset.mem_filter]
    have heF : e ∈ F := (hFmem e).mpr ⟨he, rfl⟩
    have hFsub : F ⊆ T₂ := fun f hf => ((hFmem f).mp hf).1
    have hcard : (T₂ \ F).card + F.card = T₂.card := Finset.card_sdiff_add_card_eq_card hFsub
    have hnew : (i, π i e) ∉ D T₂ := by
      intro h
      exact (hD T₂ (i, π i e)).mp h e he rfl
    have hsubD : insert (i, π i e) (D T₂) ⊆ D (T₂ \ F) := by
      intro x hx
      rw [hD]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · intro f hf hfe
        obtain ⟨hf2, hfF⟩ := Finset.mem_sdiff.mp hf
        exact hfF ((hFmem f).mpr ⟨hf2, hfe⟩)
      · intro f hf
        exact (hD T₂ x).mp hx f (Finset.mem_sdiff.mp hf).1
    have hDcard : (D T₂).card + 1 ≤ (D (T₂ \ F)).card := by
      rw [← Finset.card_insert_of_notMem hnew]
      exact Finset.card_le_card hsubD
    have hmem : T₂ \ F ∈ 𝒜 := by
      rw [h𝒜]
      refine ⟨Finset.sdiff_subset.trans hsub, ?_⟩
      have h1 : ((T₂ \ F).card : ℝ) + (F.card : ℝ) = (T₂.card : ℝ) := by exact_mod_cast hcard
      have h2 : ((D T₂).card : ℝ) + 1 ≤ ((D (T₂ \ F)).card : ℝ) := by exact_mod_cast hDcard
      have h3 := mul_le_mul_of_nonneg_left h2 hθ
      linarith
    have h4 := hmin (T₂ \ F) hmem
    have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨e, heF⟩
    omega

end MinDegreePrune

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R2.H1 := by
  intro η₀ hη S T₁ hT₁
  classical
  have hθ : (0 : ℝ) ≤ η₀ / 6 * (S.card : ℝ) := by positivity
  obtain ⟨T₂, hsub, hloss, hdeg⟩ := MinDegreePrune.prune
    (fun (i : Fin 3) (f : S × S × S) => if i = 0 then f.1 else if i = 1 then f.2.1 else f.2.2)
    (η₀ / 6 * (S.card : ℝ)) hθ T₁
  refine ⟨T₂, hsub, ?_, ?_⟩
  · rw [Fintype.card_fin, Fintype.card_coe] at hloss
    push_cast at hloss
    nlinarith
  · intro e he
    exact ⟨by simpa using hdeg e he 0,
      by simpa using hdeg e he 1,
      by simpa using hdeg e he 2⟩
