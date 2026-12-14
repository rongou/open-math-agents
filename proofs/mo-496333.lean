import OMAStatements.S_mo_496333
import Mathlib

/-!
Let S be the finite (hence closed) set of nontrivial elements of H and take
f x = infDist x S + infDist x⁻¹ S. Then f ≥ 0 and f vanishes exactly on S, so an
energy is minimal (equal to 0) iff all quotients g i * (g j)⁻¹ (i ≠ j) are nontrivial
elements of H, which happens iff g is a right translate of a permutation of H.
-/

theorem OMA.solution : type_of% @OMA.S_mo_496333.main := by
  intro G _ _ _ H _ _
  let S : Set G := {x | x ∈ H ∧ x ≠ 1}
  have hSfin : S.Finite :=
    (Set.finite_range (Subtype.val : H → G)).subset (fun x hx => ⟨⟨x, hx.1⟩, rfl⟩)
  have hSc : IsClosed S := hSfin.isClosed
  obtain ⟨f, hf⟩ : ∃ f : G → ℝ, ∀ x, f x = Metric.infDist x S + Metric.infDist x⁻¹ S :=
    ⟨_, fun _ => rfl⟩
  have hpos : ∀ x, 0 ≤ f x := fun x => by
    rw [hf]; exact add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg
  have hZ : ∀ x ∈ S, f x = 0 := by
    intro x hx
    rw [hf, Metric.infDist_zero_of_mem hx,
      Metric.infDist_zero_of_mem (show x⁻¹ ∈ S from ⟨H.inv_mem hx.1, inv_ne_one.mpr hx.2⟩),
      add_zero]
  have hN : S.Nonempty → ∀ x, f x = 0 → x ∈ S := by
    intro hne x hx
    apply (hSc.mem_iff_infDist_zero hne).mpr
    have h1 := hf x
    have h2 : 0 ≤ Metric.infDist x S := Metric.infDist_nonneg
    have h3 : 0 ≤ Metric.infDist x⁻¹ S := Metric.infDist_nonneg
    linarith
  have hE0 : ∀ g : H → G, 0 ≤ OMA.S_mo_496333.energy f g := by
    intro g
    unfold OMA.S_mo_496333.energy
    exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hpos _)
      (by norm_num)
  have hA : ∀ g : H → G, (∀ i j : H, i ≠ j → g i * (g j)⁻¹ ∈ S) →
      OMA.S_mo_496333.energy f g = 0 := by
    intro g hg
    unfold OMA.S_mo_496333.energy
    rw [Finset.sum_eq_zero, zero_div]
    intro i _
    apply Finset.sum_eq_zero
    intro j hj
    exact hZ _ (hg i j (Ne.symm (Finset.ne_of_mem_erase hj)))
  have hB : ∀ g : H → G, OMA.S_mo_496333.energy f g ≤ 0 →
      ∀ i j : H, i ≠ j → g i * (g j)⁻¹ ∈ S := by
    intro g hg i j hij
    have hne : S.Nonempty := ⟨(i : G) * (j : G)⁻¹, H.mul_mem i.2 (H.inv_mem j.2),
      fun h => hij (Subtype.ext (mul_inv_eq_one.mp h))⟩
    apply hN hne
    have h0 : OMA.S_mo_496333.energy f g = 0 := le_antisymm hg (hE0 g)
    unfold OMA.S_mo_496333.energy at h0
    have hs : ∑ i, ∑ j ∈ Finset.univ.erase i, f (g i * (g j)⁻¹) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => hpos _)] at hs
    have hs2 := hs i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpos _)] at hs2
    exact hs2 j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
  have hgood0 : ∀ i j : H, i ≠ j → (i : G) * (j : G)⁻¹ ∈ S := fun i j hij =>
    ⟨H.mul_mem i.2 (H.inv_mem j.2), fun h => hij (Subtype.ext (mul_inv_eq_one.mp h))⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · have hfe : f = fun x => Metric.infDist x S + Metric.infDist x⁻¹ S := funext hf
    rw [hfe]
    exact (Metric.continuous_infDist_pt S).add
      ((Metric.continuous_infDist_pt S).comp continuous_inv)
  · intro x
    rw [hf, hf, inv_inv, add_comm]
  · intro g
    constructor
    · intro hmin
      have hg := hB g ((hmin (fun i => (i : G))).trans (hA _ hgood0).le)
      have hpt : ∀ i, ∃ h : H, g i = (h : G) * g 1 := by
        intro i
        by_cases hi : i = 1
        · exact ⟨1, by rw [hi, OneMemClass.coe_one, one_mul]⟩
        · exact ⟨⟨g i * (g 1)⁻¹, (hg i 1 hi).1⟩, (inv_mul_cancel_right _ _).symm⟩
      choose e₀ he₀ using hpt
      have hinj : Function.Injective e₀ := by
        intro i j hij
        by_contra hne
        have h1 : g i = g j := by rw [he₀ i, he₀ j, hij]
        exact (hg i j hne).2 (by rw [h1, mul_inv_cancel])
      exact ⟨g 1, Equiv.ofBijective e₀ (Finite.injective_iff_bijective.mp hinj), fun i => he₀ i⟩
    · rintro ⟨a, e, he⟩ k
      have hgood : ∀ i j : H, i ≠ j → g i * (g j)⁻¹ ∈ S := by
        intro i j hij
        rw [he i, he j, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
        exact ⟨H.mul_mem (e i).2 (H.inv_mem (e j).2),
          fun h => hij (e.injective (Subtype.ext (mul_inv_eq_one.mp h)))⟩
      rw [hA g hgood]
      exact hE0 k
