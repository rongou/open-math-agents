import OMAStatements.S_mo_107266

open scoped BigOperators Topology
open Filter OMA.S_mo_107266

namespace OMA.BinaryIntervalProof

private theorem castPrefix (a : ℕ → Fin 2) (n : ℕ) :
    (binaryPrefix a n : ℝ) = ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i := by
  unfold binaryPrefix Real.ofDigitsTerm
  push_cast
  rfl

private theorem belowValue (a : ℕ → Fin 2) (q : ℚ) :
    (∃ n, q < binaryPrefix a n) ↔ (q : ℝ) < Real.ofDigits a := by
  constructor
  · rintro ⟨n, hn⟩
    have hr : (q : ℝ) < (binaryPrefix a n : ℝ) := by exact_mod_cast hn
    rw [castPrefix] at hr
    exact hr.trans_le (Real.summable_ofDigitsTerm.sum_le_tsum _
      (fun _ _ ↦ Real.ofDigitsTerm_nonneg))
  · intro h
    have ht : Tendsto (fun n ↦ (binaryPrefix a n : ℝ)) atTop (𝓝 (Real.ofDigits a)) := by
      simpa only [castPrefix, Real.ofDigits] using
        (Real.summable_ofDigitsTerm (digits := a)).hasSum.tendsto_sum_nat
    obtain ⟨n, hn⟩ := (ht.eventually_const_lt h).exists
    exact ⟨n, by exact_mod_cast hn⟩

private noncomputable def value (a : ℕ → Fin 2) : unitInterval :=
  ⟨Real.ofDigits a, Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩

private theorem sameValue (a b : ℕ → Fin 2) :
    binarySetoid.r a b ↔ value a = value b := by
  change (∀ q : ℚ, (∃ n, q < binaryPrefix a n) ↔ (∃ n, q < binaryPrefix b n)) ↔ _
  simp only [belowValue]
  constructor
  · intro h
    apply Subtype.ext
    change Real.ofDigits a = Real.ofDigits b
    apply le_antisymm
    · by_contra! hlt
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
      exact (not_lt_of_ge hq₁.le) ((h q).mp hq₂)
    · by_contra! hlt
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
      exact (not_lt_of_ge hq₁.le) ((h q).mpr hq₂)
  · intro h q
    exact Iff.of_eq (congrArg (fun t : unitInterval ↦ (q : ℝ) < (t : ℝ)) h)

private theorem value_zero : value (fun _ ↦ 0) = 0 := by
  apply Subtype.ext
  change Real.ofDigits (b := 2) (fun _ ↦ 0) = 0
  simp [Real.ofDigits, Real.ofDigitsTerm]

private theorem value_one : value (fun _ ↦ 1) = 1 := by
  apply Subtype.ext
  change Real.ofDigits (b := 2) (fun _ ↦ 1) = 1
  have ht (i : ℕ) : Real.ofDigitsTerm (b := 2) (fun _ ↦ 1) i =
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ i := by
    simp [Real.ofDigitsTerm, pow_succ, one_div, mul_comm, ← inv_pow]
  rw [Real.ofDigits, tsum_congr ht, tsum_mul_left, tsum_geometric_two]
  norm_num

private theorem value_surjective : Function.Surjective value := by
  intro t
  by_cases ht : (t : ℝ) = 1
  · exact ⟨fun _ ↦ 1, value_one.trans (Subtype.ext ht.symm)⟩
  · refine ⟨Real.digits t 2, Subtype.ext ?_⟩
    exact Real.ofDigits_digits (by decide : 1 < 2)
      ⟨t.property.1, lt_of_le_of_ne t.property.2 ht⟩

private noncomputable def intervalMap : BinaryInterval → unitInterval :=
  Quotient.lift value (fun a b h ↦ (sameValue a b).mp h)

private theorem intervalMap_continuous : Continuous intervalMap :=
  (Real.continuous_ofDigits.subtype_mk _).quotient_lift _

private noncomputable def intervalHomeomorph : BinaryInterval ≃ₜ unitInterval :=
  (Equiv.ofBijective intervalMap ⟨by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b hab
    exact Quotient.sound ((sameValue a b).mpr hab), by
    intro t
    obtain ⟨a, ha⟩ := value_surjective t
    exact ⟨Quotient.mk _ a, ha⟩⟩).toHomeomorphOfContinuousClosed
      intervalMap_continuous intervalMap_continuous.isClosedMap

private theorem intervalHomeomorph_zero : intervalHomeomorph leftEndpoint = 0 :=
  value_zero

private theorem intervalHomeomorph_one : intervalHomeomorph rightEndpoint = 1 :=
  value_one

end OMA.BinaryIntervalProof

open OMA.BinaryIntervalProof

theorem OMA.solution : type_of% @OMA.S_mo_107266.main := by
  intro X Y _ _ f g
  constructor
  · rintro ⟨H⟩
    refine ⟨⟨fun p ↦ H (intervalHomeomorph p.1, p.2), ?_⟩, ?_, ?_⟩
    · exact H.toContinuousMap.continuous.comp
        ((intervalHomeomorph.continuous.comp continuous_fst).prodMk continuous_snd)
    · intro x
      change H (intervalHomeomorph leftEndpoint, x) = f x
      rw [intervalHomeomorph_zero]
      exact H.map_zero_left x
    · intro x
      change H (intervalHomeomorph rightEndpoint, x) = g x
      rw [intervalHomeomorph_one]
      exact H.map_one_left x
  · rintro ⟨h, h₀, h₁⟩
    have e₀ : intervalHomeomorph.symm 0 = leftEndpoint :=
      intervalHomeomorph.symm_apply_eq.mpr intervalHomeomorph_zero.symm
    have e₁ : intervalHomeomorph.symm 1 = rightEndpoint :=
      intervalHomeomorph.symm_apply_eq.mpr intervalHomeomorph_one.symm
    refine ⟨{ toContinuousMap := ⟨fun p ↦ h (intervalHomeomorph.symm p.1, p.2), ?_⟩
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · exact h.continuous.comp
        ((intervalHomeomorph.symm.continuous.comp continuous_fst).prodMk continuous_snd)
    · intro x
      change h (intervalHomeomorph.symm 0, x) = f x
      rw [e₀, h₀]
    · intro x
      change h (intervalHomeomorph.symm 1, x) = g x
      rw [e₁, h₁]
