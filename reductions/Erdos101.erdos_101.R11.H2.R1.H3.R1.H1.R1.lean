import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R1

/-! Reduce simultaneous sampling to the lower tail for one matching and a degree count. -/
namespace OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H1_R1

open scoped Classical

/-- Among subsets in the size budget, fewer than one in n miss the quota
for a single matching of triples. One can condition Bernoulli sampling on
its size: almost all budgeted subsets have size at least half the budget,
and the lower tail for a matching decays exponentially in the fourth root. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (α ι : Type) [DecidableEq α] [DecidableEq ι]
    (Z : Finset α) (I : Finset ι) (T : ι → Finset α), N ≤ Z.card →
    η * (Z.card : ℝ) ≤ I.card →
    (∀ i ∈ I, T i ⊆ Z ∧ (T i).card = 3) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (T i) (T j)) →
    let A := Z.powerset.filter (fun S => S.card ^ 4 ≤ Z.card ^ 3)
    Z.card * (A.filter (fun S => (I.filter (fun i => T i ⊆ S)).card ^ 5 < Z.card)).card < A.card

/-- A sublinear deletion preserves half the edges: linearity bounds the
maximum degree by n, while summing the minimum degrees gives 4q ≥ η n². -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ (α : Type) [DecidableEq α]
    (Z : Finset α) (Q : Finset (Finset α)), N ≤ Z.card →
    (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4) →
    (∀ F ∈ Q, ∀ G ∈ Q, ∀ u ∈ F, ∀ v ∈ F, u ≠ v → u ∈ G → v ∈ G → F = G) →
    (∀ x ∈ Z, η * (Z.card : ℝ) ≤ (Q.filter (fun F => x ∈ F)).card) →
    ∀ S ⊆ Z, S.card ^ 4 ≤ Z.card ^ 3 →
      Q.card ≤ 2 * (Q.filter (fun F => Disjoint F S)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1.H1 := by
  classical
  intro tail keep η hη
  obtain ⟨M, hm⟩ := tail η hη
  obtain ⟨N, hn⟩ := keep η hη
  refine ⟨max 1 (max M N), ?_⟩
  intro α _ Z Q hz edges linear deg
  have hM := (le_max_left M N).trans ((le_max_right 1 _).trans hz)
  have hN := (le_max_right M N).trans ((le_max_right 1 _).trans hz)
  let A := Z.powerset.filter (fun S => S.card ^ 4 ≤ Z.card ^ 3)
  let I := fun x : α => Q.filter (fun F => x ∈ F)
  let bad := fun x : α => A.filter (fun S =>
    ((I x).filter (fun F => F.erase x ⊆ S)).card ^ 5 < Z.card)
  have bound x (hx : x ∈ Z) : Z.card * (bad x).card < A.card := by
    apply hm α (Finset α) Z (I x) (fun F => F.erase x) hM (deg x hx)
    · intro F hf
      obtain ⟨hF, hxf⟩ := Finset.mem_filter.mp hf
      exact ⟨(Finset.erase_subset x F).trans (edges F hF).1, by
        rw [Finset.card_erase_of_mem hxf, (edges F hF).2]⟩
    · intro F hf G hg hne
      obtain ⟨hF, hxf⟩ := Finset.mem_filter.mp hf
      obtain ⟨hG, hxg⟩ := Finset.mem_filter.mp hg
      apply Finset.disjoint_left.mpr
      intro y hy hy'
      exact hne (linear F hF G hG y (Finset.mem_erase.mp hy).2 x hxf
        (Finset.mem_erase.mp hy).1 (Finset.mem_erase.mp hy').2 hxg)
  have hpos : Z.Nonempty := Finset.card_pos.mp ((le_max_left 1 _).trans hz)
  obtain ⟨x, hx, hmax⟩ := Z.exists_max_image (fun y => (bad y).card) hpos
  have hcard : (Z.biUnion bad).card < A.card := calc
    _ ≤ ∑ y ∈ Z, (bad y).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Z, (bad x).card := Finset.sum_le_sum hmax
    _ = Z.card * (bad x).card := by simp
    _ < A.card := bound x hx
  obtain ⟨S, hS, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hs, hsize⟩ := Finset.mem_filter.mp hS
  have hsub := Finset.mem_powerset.mp hs
  refine ⟨S, hsub, hsize, hn α Z Q hN edges linear deg S hsub hsize, ?_⟩
  intro y hy
  have hgood : S ∉ bad y := fun h => hout (Finset.mem_biUnion.mpr
    ⟨y, (Finset.mem_sdiff.mp hy).1, h⟩)
  have hcount : Z.card ≤ ((I y).filter (fun F => F.erase y ⊆ S)).card ^ 5 :=
    le_of_not_gt (fun h => hgood (Finset.mem_filter.mpr ⟨hS, h⟩))
  simpa only [I, Finset.filter_filter] using hcount

end OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R1_H1_R1
