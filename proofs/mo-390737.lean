import OMAStatements.S_mo_390737
import Mathlib

namespace W207A
open OMA.S_mo_390737

theorem realize (G : Type) [Group G] (M : Set G) (h1 : (1 : G) ∈ M)
    (hm : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction G T),
      Admissible G T ∧ ∃ S : Set T, mapsInto (G := G) S = M := by
  let top : TopologicalSpace (G × ℝ) := TopologicalSpace.induced Prod.snd inferInstance
  let act : MulAction G (G × ℝ) :=
    { smul := fun g p => (g * p.1, p.2)
      one_smul := fun p => Prod.ext (one_mul _) rfl
      mul_smul := fun a b p => Prod.ext (mul_assoc _ _ _) rfl }
  refine ⟨G × ℝ, top, act, ⟨?_, ?_⟩, {p | p.1 ∈ M}, ?_⟩
  · intro g
    apply continuous_induced_rng.2
    exact continuous_induced_dom
  · refine ⟨Prod.snd ⁻¹' Set.Ioi 0, isOpen_induced isOpen_Ioi, ?_⟩
    intro ho
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 ho
    have himg : (Prod.snd '' (Prod.snd ⁻¹' Set.Ioi (0:ℝ) : Set (G × ℝ))) = Set.Ioi 0 := by
      ext r; constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro hr; exact ⟨(1, r), hr, rfl⟩
    have key : ∀ r : ℝ, ((1 : G), r) ∈ closure (Prod.snd ⁻¹' Set.Ioi (0:ℝ) : Set (G × ℝ)) ↔ 0 ≤ r := by
      intro r
      rw [closure_induced, himg, closure_Ioi]
      rfl
    have h0 : (0:ℝ) ∈ V := by
      have : ((1 : G), (0:ℝ)) ∈ Prod.snd ⁻¹' V := by rw [hVe]; exact (key 0).2 le_rfl
      exact this
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 h0
    have hm' : -(ε/2) ∈ V := hball (by
      rw [Metric.mem_ball, Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
    have : ((1 : G), -(ε/2)) ∈ Prod.snd ⁻¹' V := hm'
    rw [hVe, key] at this
    linarith
  · ext g
    constructor
    · intro hg
      have := hg ((1 : G), (0:ℝ)) h1
      change g * 1 ∈ M at this
      simpa using this
    · intro hg p hp
      exact hm g hg p.1 hp

theorem notfg : ¬ ∃ F : Finset (Multiplicative (ℤ × ℤ)),
    (Submonoid.closure (F : Set (Multiplicative (ℤ × ℤ))) : Set (Multiplicative (ℤ × ℤ))) =
      {x | x = 1 ∨ 1 ≤ (Multiplicative.toAdd x).2} := by
  rintro ⟨F, hF⟩
  set C : ℤ := F.sum (fun x => |(Multiplicative.toAdd x).1|) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun x _ => abs_nonneg _)
  let K : Submonoid (Multiplicative (ℤ × ℤ)) :=
    { carrier := {x | 0 ≤ (Multiplicative.toAdd x).2 ∧
        |(Multiplicative.toAdd x).1| ≤ C * (Multiplicative.toAdd x).2}
      mul_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, toAdd_mul, Prod.fst_add, Prod.snd_add] at *
        refine ⟨by linarith [ha.1, hb.1], ?_⟩
        calc |(Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1|
            ≤ |(Multiplicative.toAdd a).1| + |(Multiplicative.toAdd b).1| := abs_add_le _ _
          _ ≤ C * (Multiplicative.toAdd a).2 + C * (Multiplicative.toAdd b).2 := by
              linarith [ha.2, hb.2]
          _ = _ := by ring
      one_mem' := by simp }
  have hsub : (F : Set (Multiplicative (ℤ × ℤ))) ⊆ K := by
    intro x hx
    have hxM : x ∈ {x : Multiplicative (ℤ × ℤ) | x = 1 ∨ 1 ≤ (Multiplicative.toAdd x).2} := by
      rw [← hF]; exact Submonoid.subset_closure hx
    have hle : |(Multiplicative.toAdd x).1| ≤ C :=
      Finset.single_le_sum (f := fun x => |(Multiplicative.toAdd x).1|)
        (fun x _ => abs_nonneg _) hx
    rcases hxM with h | h
    · subst h; exact K.one_mem
    · show 0 ≤ (Multiplicative.toAdd x).2 ∧ |(Multiplicative.toAdd x).1| ≤ C * (Multiplicative.toAdd x).2
      refine ⟨by linarith, ?_⟩
      nlinarith
  have hcl := Submonoid.closure_le.2 hsub
  have hmem : Multiplicative.ofAdd ((C + 1, 1) : ℤ × ℤ) ∈
      (Submonoid.closure (F : Set (Multiplicative (ℤ × ℤ))) : Set (Multiplicative (ℤ × ℤ))) := by
    rw [hF]; right; simp
  have := hcl hmem
  have h2 : |C + 1| ≤ C * 1 := this.2
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

end W207A

theorem OMA.solution : type_of% @OMA.S_mo_390737.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ M
    constructor
    · rintro ⟨T, _, _, _, S, rfl⟩
      refine ⟨fun x hx => by simpa using hx, ?_⟩
      intro a ha b hb x hx
      rw [mul_smul]
      exact ha _ (hb x hx)
    · rintro ⟨h1, hm⟩
      exact W207A.realize G M h1 hm
  · exact inferInstance
  · obtain ⟨T, t, a, hA, S, hS⟩ := W207A.realize (Multiplicative (ℤ × ℤ))
      {x | x = 1 ∨ 1 ≤ (Multiplicative.toAdd x).2} (Or.inl rfl) (by
        rintro a (rfl | ha) b (rfl | hb)
        · left; simp
        · right; simpa using hb
        · right; simpa using ha
        · right; simp only [toAdd_mul, Prod.snd_add]; linarith)
    refine ⟨T, t, a, hA, S, ?_⟩
    rw [hS]
    exact W207A.notfg
