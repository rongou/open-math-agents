import OMAStatements.S_mo_474948
import Mathlib

open OMA.S_mo_474948

namespace OMA.Sol474948

open Dynamics

/-- Every potential space filling curve has positive topological entropy: each fibre contains
two points at distance at least `2 * δ`, which yields `2 ^ n` separated orbits of length `n`. -/
theorem entropy_pos (f : unitInterval → unitInterval) (hf : Potential f) :
    0 < Dynamics.coverEntropy f Set.univ := by
  obtain ⟨-, g, gc, gs, rfl⟩ := hf
  have gu : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous gc
  obtain ⟨δ1, δ1pos, hδ1⟩ := Metric.uniformContinuous_iff.1 gu 1 one_pos
  -- choice of two separated preimages
  have hsel : ∀ (b : Bool) (y : unitInterval), ∃ x, g x = (y, if b then 1 else 0) :=
    fun b y => gs _
  choose a ha using hsel
  have fa : ∀ b y, (Prod.fst ∘ g) (a b y) = y := by
    intro b y; simp [ha]
  have sep : ∀ y, δ1 ≤ dist (a true y) (a false y) := by
    intro y
    by_contra h
    push Not at h
    have := hδ1 h
    rw [ha, ha, Prod.dist_eq] at this
    simp only [dist_self, if_true] at this
    have h01 : dist (1 : unitInterval) 0 = 1 := by
      rw [Subtype.dist_eq]; simp
    simp only [Bool.false_eq_true, if_false, h01] at this
    simp at this
  set T := Prod.fst ∘ g with hT
  -- separated sets
  let Sep : ℕ → Finset unitInterval → Prop := fun n s =>
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ k < n, δ1 ≤ dist (T^[k] x) (T^[k] y)
  have key : ∀ n : ℕ, ∃ s : Finset unitInterval, s.card = 2 ^ n ∧ Sep n s := by
    intro n
    induction n with
    | zero => exact ⟨{0}, by simp, by intro x hx y hy hxy; simp at hx hy; exact absurd (hx.trans hy.symm) hxy⟩
    | succ n ih =>
      obtain ⟨s, hs, hsep⟩ := ih
      have inj : ∀ b, Function.Injective (a b) := by
        intro b x y hxy
        have := congrArg T hxy
        rwa [fa, fa] at this
      have ne : ∀ x y, a true x ≠ a false y := by
        intro x y hxy
        have h1 := congrArg T hxy
        have hxy' : x = y := by rwa [fa, fa] at h1
        subst hxy'
        have := sep x
        rw [hxy, dist_self] at this
        linarith
      refine ⟨s.image (a true) ∪ s.image (a false), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (inj true),
          Finset.card_image_of_injective _ (inj false), hs, pow_succ]
        · ring
        · rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_image] at hz1 hz2
          obtain ⟨x, -, rfl⟩ := hz1
          obtain ⟨y, -, hy⟩ := hz2
          exact ne x y hy.symm
      · have step : ∀ (b c : Bool) (x y : unitInterval), x ∈ s → y ∈ s →
            a b x ≠ a c y → ∃ k < n + 1, δ1 ≤ dist (T^[k] (a b x)) (T^[k] (a c y)) := by
          intro b c x y hx hy hne
          by_cases hxy : x = y
          · subst hxy
            refine ⟨0, Nat.succ_pos _, ?_⟩
            simp only [Function.iterate_zero, id]
            cases b <;> cases c
            · exact absurd rfl hne
            · rw [dist_comm]; exact sep x
            · exact sep x
            · exact absurd rfl hne
          · obtain ⟨k, hk, hd⟩ := hsep x hx y hy hxy
            refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
            rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
            have e1 : T (a b x) = x := fa b x
            have e2 : T (a c y) = y := fa c y
            rw [e1, e2]; exact hd
        intro x' hx' y' hy' hne
        simp only [Finset.mem_union, Finset.mem_image] at hx' hy'
        rcases hx' with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
          rcases hy' with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · exact step true true x y hx hy hne
        · exact step true false x y hx hy hne
        · exact step false true x y hx hy hne
        · exact step false false x y hx hy hne
  set U : SetRel unitInterval unitInterval := {p | dist p.1 p.2 < δ1 / 2} with hU
  have Umem : U ∈ uniformity unitInterval := Metric.dist_mem_uniformity (by linarith)
  have card_le : ∀ n : ℕ, ((2 : ENNReal) ^ n) ≤ ((netMaxcard T Set.univ U n : ℕ∞) : ENNReal) := by
    intro n
    obtain ⟨s, hs, hsep⟩ := key n
    have hnet : IsDynNetIn T Set.univ U n (s : Set unitInterval) := by
      refine ⟨Set.subset_univ _, ?_⟩
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      obtain ⟨k, hk, hd⟩ := hsep x hx y hy hxy
      rw [mem_ball_dynEntourage] at hzx hzy
      have h1 := hzx k hk
      have h2 := hzy k hk
      simp only [UniformSpace.ball, Set.mem_preimage, hU, Set.mem_ofPred_eq] at h1 h2
      have := dist_triangle_right (T^[k] x) (T^[k] y) (T^[k] z)
      linarith
    have := hnet.card_le_netMaxcard
    rw [hs] at this
    have h2 : ((2 ^ n : ℕ) : ℕ∞) = (2 : ℕ∞) ^ n := by push_cast; rfl
    calc (2 : ENNReal) ^ n = (((2 ^ n : ℕ) : ℕ∞) : ENNReal) := by simp
      _ ≤ _ := ENat.toENNReal_le.2 this
  have h1 : ENNReal.log 2 ≤ netEntropyEntourage T Set.univ U := by
    rw [← ExpGrowth.expGrowthSup_pow]
    exact ExpGrowth.expGrowthSup_monotone (fun n => card_le n)
  have h2 : (0 : EReal) < ENNReal.log 2 := by
    rw [ENNReal.zero_lt_log_iff]; norm_num
  exact h2.trans_le (h1.trans (netEntropyEntourage_le_coverEntropy T Set.univ Umem))

end OMA.Sol474948

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474948.main) := by
  rintro ⟨⟨f, hf, h0⟩, -⟩
  exact (OMA.Sol474948.entropy_pos f hf).ne' h0
