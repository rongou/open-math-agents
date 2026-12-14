import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1_H2_R1

-- Step OeisA217785.conjecture_4.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction OeisA217785.conjecture_4.R1.H1.R1.H2.R1
-- H2: a finite family of distinct algebraic numbers can be cleared of denominators and stays distinct modulo every prime outside a finite set.
-- Proof: a common integer denominator d (exists_integral_multiples); bad = primes up to |d| times the product of the absolute norms of the ideals (a x - a y), x different from y.
-- If r (a x) = r (a y) then r kills a x - a y, hence the natural number absNorm of its principal ideal (which lies in that ideal), so p divides it.

open Polynomial NumberField

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H2_R1.H2 := by
  classical
  intro L _ _ A _ u
  obtain ⟨d, hd0, hint⟩ := exists_integral_multiples ℤ ℚ (L := L) (Finset.univ.image u)
  let a : A → 𝓞 L := fun x => ⟨d • u x, hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))⟩
  have ha : ∀ x, (a x : L) = d * u x := fun x => by
    change d • u x = _
    rw [zsmul_eq_mul]
  let N : A → A → ℕ := fun x y => if x = y then 1 else Ideal.absNorm (Ideal.span {a x - a y})
  have hN : ∀ x y, N x y ≠ 0 := by
    intro x y
    by_cases h : x = y
    · simp [N, h]
    · simp only [N, if_neg h]
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot, sub_eq_zero]
      intro hxy
      apply h
      apply u.injective
      have := congrArg (fun t : 𝓞 L => (t : L)) hxy
      simp only [ha] at this
      exact mul_left_cancel₀ (by exact_mod_cast hd0) this
  let M : ℕ := d.natAbs * ∏ x, ∏ y, N x y
  have hM : M ≠ 0 := by
    simp only [M]
    refine mul_ne_zero (Int.natAbs_ne_zero.mpr hd0) ?_
    rw [Finset.prod_ne_zero_iff]
    intro x _
    rw [Finset.prod_ne_zero_iff]
    intro y _
    exact hN x y
  refine ⟨d, a, Finset.range (M + 1), ha, ?_⟩
  intro p hp hpb
  let _ : Fact p.Prime := ⟨hp⟩
  intro r
  have hpM : ¬ p ∣ M := by
    intro h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) h
    exact hpb (Finset.mem_range.mpr (by omega))
  have hinjE : Function.Injective (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) :=
    (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective
  refine ⟨?_, ?_⟩
  · intro h
    have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (d : ZMod p) = 0 := by
      rw [map_intCast]; exact h
    have h2 : ((d : ZMod p)) = 0 := by
      rw [← map_zero (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))] at h'
      exact hinjE h'
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    apply hpM
    have : p ∣ d.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h2
      simpa using this
    exact Dvd.dvd.mul_right this _
  · intro x y hxy
    by_contra hne
    have hr : r (a x - a y) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hxy
    have hmem := Ideal.absNorm_mem (Ideal.span {a x - a y})
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h1 : r ((Ideal.absNorm (Ideal.span {a x - a y}) : ℕ) : 𝓞 L) = 0 := by
      rw [hc, map_mul, hr, zero_mul]
    rw [map_natCast] at h1
    have h2 : ((Ideal.absNorm (Ideal.span {a x - a y}) : ℕ) : ZMod p) = 0 := by
      apply hinjE
      rw [map_natCast, map_zero]; exact h1
    rw [ZMod.natCast_eq_zero_iff] at h2
    apply hpM
    have hNxy : N x y = Ideal.absNorm (Ideal.span {a x - a y}) := by simp [N, hne]
    have hdvd : N x y ∣ ∏ x, ∏ y, N x y :=
      (Finset.dvd_prod_of_mem (fun y => N x y) (Finset.mem_univ y)).trans
        (Finset.dvd_prod_of_mem (fun x => ∏ y, N x y) (Finset.mem_univ x))
    exact (hNxy ▸ h2).trans (hdvd.trans (Dvd.intro_left _ rfl))
