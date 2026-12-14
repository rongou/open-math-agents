import OMAStatements.S_mo_447404

-- Credit: @bigdegenenergy
namespace OMA.R_mo_447404_R1

open Set Filter OnePoint Function
open OMA.S_mo_447404 (ratMap julia denseOrbitSet)
open scoped Topology

/-- For squaring, no arc can have a common positive orbit closure, even without
specifying that closure to be the Julia set. -/
def H1 : Prop :=
  ∀ (A : Set ℂ) (K : Set (OnePoint ℂ)), Nonempty (A ≃ₜ Set.Icc (0 : ℝ) 1) →
    ¬ (∀ z ∈ A, closure {w : OnePoint ℂ | ∃ n : ℕ, 1 ≤ n ∧
      w = (OnePoint.map (fun u : ℂ => u ^ 2))^[n] (z : OnePoint ℂ)} = K)

/-- The remaining rational maps, with the exclusion on the action, not on a
particular polynomial presentation of that action. -/
def H2 : Prop :=
  ∀ P Q : Polynomial ℂ, IsCoprime P Q →
    ratMap P Q ≠ OnePoint.map (fun z : ℂ => z ^ 2) →
    ∀ A : Set ℂ, Nonempty (A ≃ₜ Set.Icc (0 : ℝ) 1) →
      ¬ (A ⊆ denseOrbitSet (ratMap P Q))

section QuadraticProof

private lemma square_iterate (n : ℕ) (z : ℂ) :
    (OnePoint.map (fun u : ℂ => u ^ 2))^[n] (z : OnePoint ℂ) =
      ((z ^ (2 ^ n : ℕ) : ℂ) : OnePoint ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]
    rfl

private lemma closure_countable_of_seq_limit {s : Set (OnePoint ℂ)}
    {u : ℕ → OnePoint ℂ} {a : OnePoint ℂ} (h : Tendsto u atTop (𝓝 a))
    (hs : s ⊆ range u) : (closure s).Countable :=
  ((countable_range u).insert a).mono
    (closure_minimal (hs.trans (subset_insert a _)) h.isCompact_insert_range.isClosed)

private lemma square_orbit_small {z : ℂ} (hz : ‖z‖ ≠ 1) :
    (closure {w : OnePoint ℂ | ∃ n : ℕ, 1 ≤ n ∧
      w = (OnePoint.map (fun u : ℂ => u ^ 2))^[n] (z : OnePoint ℂ)}).Countable := by
  let u : ℕ → OnePoint ℂ := fun n => ((z ^ (2 ^ n : ℕ) : ℂ) : OnePoint ℂ)
  have hs : {w : OnePoint ℂ | ∃ n : ℕ, 1 ≤ n ∧
      w = (OnePoint.map (fun u : ℂ => u ^ 2))^[n] (z : OnePoint ℂ)} ⊆ range u := by
    rintro w ⟨n, -, rfl⟩
    exact ⟨n, (square_iterate n z).symm⟩
  have ht : Tendsto (fun n : ℕ => (2 : ℕ) ^ n) atTop atTop :=
    (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).tendsto_atTop
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have h : Tendsto u atTop (𝓝 ((0 : ℂ) : OnePoint ℂ)) :=
      OnePoint.continuous_coe.continuousAt.tendsto.comp
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).comp ht)
    exact closure_countable_of_seq_limit h hs
  · have hnorm : Tendsto (fun n : ℕ => dist (z ^ (2 ^ n : ℕ)) 0) atTop atTop := by
      simp_rw [dist_zero_right, norm_pow]
      exact (tendsto_pow_atTop_atTop_of_one_lt hgt).comp ht
    have h := tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℂ) hnorm
    have hinf := OnePoint.tendsto_coe_infty (X := ℂ)
    rw [coclosedCompact_eq_cocompact] at hinf
    exact closure_countable_of_seq_limit (hinf.comp h) hs

private lemma square_orbit_root {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) :
    (closure {w : OnePoint ℂ | ∃ n : ℕ, 1 ≤ n ∧
      w = (OnePoint.map (fun u : ℂ => u ^ 2))^[n] (z : OnePoint ℂ)}).Countable := by
  have hf : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hz⟩
  have hfin := hf.finite_powers.image ((↑) : ℂ → OnePoint ℂ)
  refine hfin.countable.mono (closure_minimal ?_ hfin.isClosed)
  rintro w ⟨n, -, rfl⟩
  exact ⟨z ^ (2 ^ n : ℕ), ⟨2 ^ n, rfl⟩, (square_iterate n z).symm⟩

private lemma arc_not_countable {A : Set ℂ} (e : A ≃ₜ Icc (0 : ℝ) 1) :
    ¬ A.Countable := by
  intro h
  let : Countable A := h.to_subtype
  have hc : (Icc (0 : ℝ) 1).Countable :=
    (countable_range (fun a : A => (e a : ℝ))).mono (by
      intro t ht
      exact ⟨e.symm ⟨t, ht⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)⟩)
  have hv := hc.measure_zero MeasureTheory.volume
  rw [Real.volume_Icc] at hv
  norm_num at hv

private lemma countable_square_preimage {K : Set (OnePoint ℂ)} (hK : K.Countable) :
    {z : ℂ | ((z ^ 2 : ℂ) : OnePoint ℂ) ∈ K}.Countable := by
  have hfib (w : OnePoint ℂ) : {z : ℂ | ((z ^ 2 : ℂ) : OnePoint ℂ) = w}.Countable := by
    let S := {z : ℂ | ((z ^ 2 : ℂ) : OnePoint ℂ) = w}
    by_cases he : S.Nonempty
    · obtain ⟨a, ha⟩ := he
      refine ((countable_singleton (-a)).insert a).mono ?_
      intro z hz
      have heq : ((z ^ 2 : ℂ) : OnePoint ℂ) = ((a ^ 2 : ℂ) : OnePoint ℂ) :=
        hz.trans ha.symm
      simpa only [mem_insert_iff, mem_singleton_iff] using
        sq_eq_sq_iff_eq_or_eq_neg.mp (OnePoint.coe_injective heq)
    · rw [show {z : ℂ | ((z ^ 2 : ℂ) : OnePoint ℂ) = w} = ∅ from not_nonempty_iff_eq_empty.mp he]
      exact countable_empty
  refine (hK.biUnion (t := fun w _ => {z : ℂ | ((z ^ 2 : ℂ) : OnePoint ℂ) = w})
    (fun w _ => hfib w)).mono ?_
  intro z hz
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨hz, rfl⟩⟩

private lemma arc_circle_has_root {A : Set ℂ} (e : A ≃ₜ Icc (0 : ℝ) 1)
    (hunit : ∀ z ∈ A, ‖z‖ = 1) : ∃ z ∈ A, ∃ m : ℕ, 0 < m ∧ z ^ m = 1 := by
  by_cases hneg : (-1 : ℂ) ∈ A
  · exact ⟨-1, hneg, 2, by decide, neg_one_sq⟩
  have hexp (z : ℂ) (hz : z ∈ A) : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    simpa [hunit z hz] using Complex.norm_mul_exp_arg_mul_I z
  have hslit : A ⊆ Complex.slitPlane := by
    intro z hz
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, ?_⟩
    · intro hp
      apply hneg
      have h := hexp z hz
      rw [hp, Complex.exp_pi_mul_I] at h
      exact h ▸ hz
    · intro he
      simpa [he] using hunit z hz
  let : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have hpre : IsPreconnected A := by
    have hr : range (fun t : Icc (0 : ℝ) 1 => (e.symm t : ℂ)) = A := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        exact (e.symm t).property
      · intro hz
        exact ⟨e ⟨z, hz⟩, congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)⟩
    rw [← hr]
    exact isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
  have harg : Set.InjOn Complex.arg A := by
    intro x hx y hy hxy
    rw [← hexp x hx, ← hexp y hy, hxy]
  have hab : ∃ a ∈ Complex.arg '' A, ∃ b ∈ Complex.arg '' A, a < b := by
    by_contra! h
    have hsub : (Complex.arg '' A).Subsingleton := fun a ha b hb =>
      le_antisymm (h b hb a ha) (h a ha b hb)
    exact arc_not_countable e (countable_of_injective_of_countable_image harg hsub.countable)
  obtain ⟨a, ha, b, hb, hab⟩ := hab
  have hp := Real.pi_pos
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn ((div_lt_div_iff_of_pos_right hp).mpr hab)
  have hmid : (q : ℝ) * Real.pi ∈ Complex.arg '' A :=
    (hpre.image _ (Complex.continuousOn_arg.mono hslit)).ordConnected.out ha hb
      ⟨((div_lt_iff₀ hp).mp hqa).le, ((lt_div_iff₀ hp).mp hqb).le⟩
  obtain ⟨z, hz, hargz⟩ := hmid
  refine ⟨z, hz, 2 * q.den, Nat.mul_pos (by decide) q.den_pos, ?_⟩
  rw [← hexp z hz, hargz]
  push_cast
  exact Complex.exp_rat_mul_pi_mul_I_pow_two_mul_den q

end QuadraticProof

/-- A shared orbit closure contains the squared image of the arc. It cannot be
countable, because every square has at most two preimages and the arc is
uncountable. Off the unit circle the orbit converges, and on the circle every
arc contains a root of unity. Both give a countable closure. -/
theorem quadratic_case : H1 := by
  intro A K he hall
  obtain ⟨e⟩ := he
  have hK : ¬ K.Countable := by
    intro hc
    apply arc_not_countable e
    refine (countable_square_preimage hc).mono ?_
    intro z hz
    change ((z ^ 2 : ℂ) : OnePoint ℂ) ∈ K
    rw [← hall z hz]
    exact subset_closure ⟨1, le_rfl, by simp⟩
  have hunit : ∀ z ∈ A, ‖z‖ = 1 := by
    intro z hz
    by_contra hn
    exact hK (hall z hz ▸ square_orbit_small hn)
  obtain ⟨z, hz, m, hm, hr⟩ := arc_circle_has_root e hunit
  exact hK (hall z hz ▸ square_orbit_root hm hr)

/-- The action is either the quadratic action, in which case the common closed
set would be its Julia set, or it falls under the complementary remainder. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_447404.main := by
  intro h1 h2 P Q hPQ A hA
  by_cases h : ratMap P Q = OnePoint.map (fun z : ℂ => z ^ 2)
  · rw [h]
    exact h1 A (julia (OnePoint.map (fun z : ℂ => z ^ 2))) hA
  · exact h2 P Q hPQ h A hA

end OMA.R_mo_447404_R1
