import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R8
open OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R3 (anchor_count)

/-- Choosing a triangle on each rich line gives edge-disjoint triangles.
Triangle removal forces cubic many triangles, of which only quadratically
many can lie on the chosen lines. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ s n : ℕ, 0 < s ∧ ∀ T : Finset ℝ², n ≤ T.card →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    T.card ^ 2 ≤ d * A.card →
    ∃ G : Finset (Fin 3 → ℝ²), T.card ^ 3 ≤ s * G.card ∧
      ∀ t ∈ G, (∀ i, t i ∈ T) ∧ t 2 ∉ line[ℝ, t 0, t 1] ∧
        ∀ i j, i ≠ j → line[ℝ, t i, t j] ∈ A

/-- Count noncollinear triples in a one-round configuration whose three
sides each contain four configuration points. -/
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ n : ℕ, ∀ T B : Finset ℝ², n ≤ B.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    ∀ W : ℝ² → Fin 4 → ℝ²,
    (∀ p ∈ T \ B, (∀ i, W p i ∈ B) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ,W p 0,W p 1] ≠ line[ℝ,W p 2,W p 3] ∧
      p ∈ line[ℝ,W p 0,W p 1] ∧ p ∈ line[ℝ,W p 2,W p 3]) →
    ∀ c : ℝ² → Fin 16, ∀ G : Finset (Fin 3 → ℝ²),
    (∀ t ∈ G, (∀ i, t i ∈ T) ∧ t 2 ∉ line[ℝ,t 0,t 1] ∧
      ∀ i j, i ≠ j → let L := line[ℝ,t i,t j]
        L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
        (∀ x ∈ T \ B, ∀ y ∈ T \ B, x ≠ y → x ∈ L → y ∈ L →
          ∀ i j h, W x i ≠ W x j → W y h ∉ line[ℝ,W x i,W x j]) ∧
        ∃ p : Fin 4 → ℝ², Function.Injective p ∧ (∀ i, p i ∈ T \ B ∧ p i ∈ L) ∧
          ∀ i j, c (W (p i) j) = ⟨4 * i.1 + j.1, by omega⟩) →
    s * G.card < T.card ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R3.H2 := by
  intro triangles sparse k hk
  obtain ⟨s,n,hs,extract⟩ := triangles (25 * k * 16) (by positivity)
  obtain ⟨m,bound⟩ := sparse s hs
  refine ⟨max 1 (max n m), ?_⟩
  intro T B big cap sub cheap W gen c F good
  have bn : n ≤ B.card := (le_max_left n m).trans ((le_max_right _ _).trans big)
  have bm : m ≤ B.card := (le_max_right n m).trans ((le_max_right _ _).trans big)
  have bp : 0 < B.card := (le_max_left _ _).trans big
  have entries (f) (hf : f ∈ F) (i : Fin 4) (j : Fin 2) : f i j ∈ B := by
    obtain ⟨L,_,_,_,p,_,mem,_,eq⟩ := (good f hf).2 (fun _ => j)
    have e := congrFun eq i
    rw [← e]
    fin_cases i <;> first | exact (gen _ (mem 0).1).1 _ | exact (gen _ (mem 1).1).1 _
  choose L rich avoid gp p inj mem roles eq using fun f : ↥F => (good f f.2).2 (fun _ => 0)
  let A := Finset.univ.image L
  have richA : ∀ l ∈ A, l ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    intro l hl
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hl
    exact rich f
  let pts (l : AffineSubspace ℝ ℝ²) := T.filter (fun x => x ∈ l)
  let tails := Finset.univ.pi (fun _ : Fin 4 => B)
  let boxes (l : AffineSubspace ℝ ℝ²) :=
    (((pts l ×ˢ pts l) ×ˢ tails).image (fun z i (j : Fin 2) =>
      if j = 0 then ![W z.1.1 0,W z.1.1 1,W z.1.2 0,W z.1.2 1] i
      else z.2 i (Finset.mem_univ i)))
  have cover : F ⊆ A.biUnion boxes := by
    intro f hf
    let u : ↥F := ⟨f,hf⟩
    have hit (i) : p u i ∈ pts (L u) := Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp (mem u i).1).1,(mem u i).2⟩
    refine Finset.mem_biUnion.mpr ⟨L u,Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩,
      Finset.mem_image.mpr ⟨((p u 0,p u 1),fun i _ => f i 1),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hit 0,hit 1⟩,
          Finset.mem_pi.mpr (fun i _ => entries f hf i 1)⟩,?_⟩⟩
    funext i j
    fin_cases j
    · exact congrFun (eq u) i
    · rfl
  have cnt : F.card ≤ A.card * (16 * B.card ^ 4) := by
    apply (Finset.card_le_card cover).trans
    apply Finset.card_biUnion_le_card_mul
    intro l hl
    apply Finset.card_image_le.trans
    have h : (pts l).card = 4 := four_points (richA l hl)
    simp [Finset.card_product,h,tails,Finset.card_pi]
  by_contra! dense
  have hmul := (dense.trans (Nat.mul_le_mul_left k cnt))
  have small : B.card ^ 4 ≤ k * 16 * A.card := by
    apply Nat.le_of_mul_le_mul_right (c := B.card ^ 4) _ (by positivity)
    nlinarith only [hmul]
  have size := anchor_count cap (B := B) (fun x hx =>
    ⟨W x 0,(gen x hx).1 0,W x 1,(gen x hx).1 1,(gen x hx).2.2.2.2.1⟩)
  have sz : T.card ≤ 5 * B.card ^ 2 := by
    have : B.card ≤ B.card ^ 2 := Nat.le_self_pow (by decide) _
    nlinarith
  obtain ⟨G,large,valid⟩ := extract T (bn.trans (Finset.card_le_card sub)) A richA (by
    nlinarith only [Nat.pow_le_pow_left sz 2, Nat.mul_le_mul_left 25 small])
  apply (bound T B bm cap sub cheap W gen c G ?_).not_ge large
  intro t ht
  have h := valid t ht
  refine ⟨h.1,h.2.1,?_⟩
  intro i j hij
  obtain ⟨f,_,he⟩ := Finset.mem_image.mp (h.2.2 i j hij)
  dsimp only
  rw [← he]
  exact ⟨rich f,avoid f,gp f,p f,inj f,mem f,roles f⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R3_H2_R1
