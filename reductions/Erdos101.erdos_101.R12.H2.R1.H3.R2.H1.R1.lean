import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1_H3_R2

/-! Extract a projected graph cut and count its distinct supporting lines. -/
namespace OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1

open EuclideanGeometry
open scoped Classical

/-- In an ordered directed graph, some cut crosses quadratically many edges
in the ratio of the edge count to the vertex count. Each gap of length d
has at most twice the vertex count many directed edges of that length. -/
def H1 : Prop :=
  ∀ (α : Type) (V : Finset ℝ) (E : Finset α) (a b : α → ℝ) (η : ℝ), 0 < η →
    (∀ e ∈ E, a e ∈ V ∧ b e ∈ V ∧ a e ≠ b e) →
    Set.InjOn (fun e => (a e, b e)) (E : Set α) →
    η * (V.card : ℝ)^2 ≤ E.card →
    ∃ t : ℝ, η^2 / 16 * (V.card : ℝ)^2 ≤
      ((E.filter (fun e => min (a e) (b e) < t ∧ t < max (a e) (b e))).card : ℝ)

/-- For a fixed cut, each straddling middle pair yields a distinct line in
both secant families. Five-freeness bounds each supporting line to four points. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      let sec (T : Finset ℝ²) := T.offDiag.image
        (fun p => affineSpan ℝ ({p.1, p.2} : Set ℝ²))
      let χ (a b c : ℝ²) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
      (∀ G : Finset ℝ², G ⊆ S → G.card = 5 → ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, χ a b c = 0)) →
      (∀ q ∈ Q,
        q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧ q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      ∀ (f : ℝ² →ₗ[ℝ] ℝ) (t : ℝ),
        (Q.filter (fun q => min (f q.2.1) (f q.2.2.1) < t ∧
          t < max (f q.2.1) (f q.2.2.1))).card ≤
        (sec (S.filter (fun p => f p < t)) ∩ sec (S.filter (fun p => t < f p))).card

-- Finite forbidden-slope argument adapted from DPS0340.
private lemma exists_good_shear (S : Finset ℝ²) :
    ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1 := by
  let bad : Finset ℝ := (S ×ˢ S).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq heq => ?_⟩
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    have ht_eq : t = (q 0 - p 0) / (p 1 - q 1) := by
      rw [eq_div_iff hsub]
      linarith
    apply ht
    rw [ht_eq]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2.H1 := by
  intro sweep lines η hη S Q _sec _χ five ordered unique dense
  obtain ⟨k, hk⟩ := exists_good_shear S
  let f : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0 + k • PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
  have inj : Set.InjOn f (S : Set ℝ²) := by
    intro p hp q hq he
    exact Classical.byContradiction (fun hn => hk p hp q hq hn he)
  let V := S.image f
  have hV : V.card = S.card := Finset.card_image_of_injOn inj
  let a := fun q : ℝ² × ℝ² × ℝ² × ℝ² => f q.2.1
  let b := fun q : ℝ² × ℝ² × ℝ² × ℝ² => f q.2.2.1
  have ends : ∀ q ∈ Q, a q ∈ V ∧ b q ∈ V ∧ a q ≠ b q := by
    intro q hq
    obtain ⟨_, hu, hv, _, _, _, _, huv, _⟩ := ordered q hq
    exact ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hv,
      fun h => huv (inj hu hv h)⟩
  have pairs : Set.InjOn (fun q => (a q, b q)) (Q : Set _) := by
    intro q hq r hr he
    obtain ⟨_, hu, hv, _, _, _, _, huv, _⟩ := ordered q hq
    obtain ⟨_, hx, hy, _⟩ := ordered r hr
    have ex : q.2.1 = r.2.1 := inj hu hx (congrArg Prod.fst he)
    have ey : q.2.2.1 = r.2.2.1 := inj hv hy (congrArg Prod.snd he)
    apply unique q hq r hr
    have sub : ({q.2.1, q.2.2.1} : Finset ℝ²) ⊆
        {q.1, q.2.1, q.2.2.1, q.2.2.2} ∩ {r.1, r.2.1, r.2.2.1, r.2.2.2} := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with h | h <;> subst p <;> simp [ex, ey]
    simpa [huv] using Finset.card_le_card sub
  obtain ⟨t, ht⟩ := sweep _ V Q a b η hη ends pairs (hV.symm ▸ dense)
  refine ⟨f, t, ?_⟩
  rw [hV] at ht
  exact ht.trans (by exact_mod_cast lines S Q five ordered unique f t)

end OMA.R_Erdos101_erdos_101_R12_H2_R1_H3_R2_H1_R1
