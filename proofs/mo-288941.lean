import OMAStatements.S_mo_288941

-- Problem: shift on a tree with two parents per vertex (MathOverflow 288941)
-- Credit: @yhay81
-- Choose the two parents `s₁ w ≠ s₂ w` of each vertex. `V` is the disjoint union of the ranges
-- of the injective maps `s₁, s₂`, so `∑ ‖f (c v)‖²` splits into two copies of `∑ ‖f w‖²`.
-- `e_{s₁ w} - e_{s₂ w}` is orthogonal to every `f ∘ c`.

namespace OMA.P288941

theorem sol : ∀ (V : Type) [Nonempty V] (c : V → V),
    (∀ w : V, Nat.card {v : V // c v = w} = 2) →
      (∀ f : V → ℂ, Memℓp f 2 →
        Memℓp (fun v => f (c v)) 2 ∧ ∑' v, ‖f (c v)‖ ^ 2 = 2 * ∑' w, ‖f w‖ ^ 2) ∧
      (∃ g : V → ℂ, Memℓp g 2 ∧ g ≠ 0 ∧
        ∀ f : V → ℂ, Memℓp f 2 → ∑' v, star (g v) * f (c v) = 0) := by
  intro V _ c hc
  have h2 := fun w => Nat.card_eq_two_iff.1 (hc w)
  choose x y hxy huniv using h2
  set s1 : V → V := fun w => (x w).1 with hs1def
  set s2 : V → V := fun w => (y w).1 with hs2def
  have hs1 : ∀ w, c (s1 w) = w := fun w => (x w).2
  have hs2 : ∀ w, c (s2 w) = w := fun w => (y w).2
  have inj1 : Function.Injective s1 := by
    intro a b h
    have := congrArg c h
    rwa [hs1, hs1] at this
  have inj2 : Function.Injective s2 := by
    intro a b h
    have := congrArg c h
    rwa [hs2, hs2] at this
  have cover : ∀ v, v = s1 (c v) ∨ v = s2 (c v) := by
    intro v
    have : (⟨v, rfl⟩ : {u // c u = c v}) ∈ ({x (c v), y (c v)} : Set _) := by
      rw [huniv (c v)]; trivial
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  have disj : ∀ w w', s1 w ≠ s2 w' := by
    intro w w' h
    have hw : w = w' := by
      have := congrArg c h
      rwa [hs1, hs2] at this
    subst hw
    exact hxy w (Subtype.ext h)
  have key : ∀ (a : V → ℝ) (A : ℝ), HasSum a A → HasSum (fun v => a (c v)) (2 * A) := by
    intro a A ha
    set h1 := Set.indicator (Set.range s1) (fun v => a (c v))
    set h2 := Set.indicator (Set.range s2) (fun v => a (c v))
    have H1 : HasSum h1 A := by
      refine (inj1.hasSum_iff (fun v hv => Set.indicator_of_notMem hv _)).1 ?_
      convert ha using 1
      funext w
      simp only [Function.comp_apply, Set.indicator_of_mem (Set.mem_range_self w), hs1]
    have H2 : HasSum h2 A := by
      refine (inj2.hasSum_iff (fun v hv => Set.indicator_of_notMem hv _)).1 ?_
      convert ha using 1
      funext w
      simp only [Function.comp_apply, Set.indicator_of_mem (Set.mem_range_self w), hs2]
    have hsum : h1 + h2 = fun v => a (c v) := by
      funext v
      simp only [Pi.add_apply, h1, h2]
      rcases cover v with h | h
      · have m1 : v ∈ Set.range s1 := ⟨c v, h.symm⟩
        have m2 : v ∉ Set.range s2 := by
          rintro ⟨w, hw⟩
          exact disj (c v) w (h.symm.trans hw.symm)
        rw [Set.indicator_of_mem m1, Set.indicator_of_notMem m2, add_zero]
      · have m2 : v ∈ Set.range s2 := ⟨c v, h.symm⟩
        have m1 : v ∉ Set.range s1 := by
          rintro ⟨w, hw⟩
          exact disj w (c v) (hw.trans h)
        rw [Set.indicator_of_mem m2, Set.indicator_of_notMem m1, zero_add]
    rw [← hsum, two_mul]
    exact H1.add H2
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2r : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num
  refine ⟨fun f hf => ?_, ?_⟩
  · rw [memℓp_gen_iff hp, h2r] at hf
    simp only [Real.rpow_natCast] at hf
    have H := key _ _ hf.hasSum
    refine ⟨?_, H.tsum_eq⟩
    rw [memℓp_gen_iff hp, h2r]
    simp only [Real.rpow_natCast]
    exact H.summable
  · classical
    obtain ⟨w0⟩ := ‹Nonempty V›
    have hab : s1 w0 ≠ s2 w0 := disj w0 w0
    refine ⟨Pi.single (s1 w0) (1 : ℂ) - Pi.single (s2 w0) (1 : ℂ), ?_, ?_, ?_⟩
    · refine (memℓp_zero ?_).of_exponent_ge zero_le
      refine ((Set.finite_singleton (s2 w0)).insert (s1 w0)).subset ?_
      intro v hv
      by_contra hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
      apply hv
      simp [Pi.single_apply, hn.1, hn.2]
    · intro h
      have := congrFun h (s1 w0)
      simp [Pi.single_apply, hab] at this
    · intro f _
      rw [tsum_eq_sum (s := {s1 w0, s2 w0})]
      · rw [Finset.sum_pair hab]
        simp [Pi.single_apply, hab, hab.symm, hs1, hs2]
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [Pi.single_apply, hv.1, hv.2]

end OMA.P288941

theorem OMA.solution : type_of% @OMA.S_mo_288941.main := OMA.P288941.sol
