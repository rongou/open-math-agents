import OMAStatements.S_mo_184768

open OMA.S_mo_184768
open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_184768.main := by
  intro Φ hΦ hgerm f g hfg
  let k (t : ℝ) : C(ℝ, ℝ) :=
    ⟨fun x => g x + max (-t) (min t (f x - g x)), by
      exact g.continuous.add
        (continuous_const.max (continuous_const.min (f.continuous.sub g.continuous)))⟩
  have hk : Continuous k := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ =>
      g p.2 + max (-p.1) (min p.1 (f p.2 - g p.2)))
    exact (g.continuous.comp continuous_snd).add
      (continuous_fst.neg.max (continuous_fst.min
        ((f.continuous.comp continuous_snd).sub (g.continuous.comp continuous_snd))))
  have hpos (t : ℝ) (ht : 0 < t) : Φ (k t) = Φ f := by
    apply hgerm
    have hd : Continuous (fun x : ℝ => f x - g x) := f.continuous.sub g.continuous
    have hzero : f 0 - g 0 ∈ Ioo (-t) t := by
      rw [sub_eq_zero.mpr hfg]
      exact ⟨neg_lt_zero.mpr ht, ht⟩
    have hnear : ∀ᶠ x in nhds (0 : ℝ), f x - g x ∈ Ioo (-t) t :=
      hd.continuousAt (isOpen_Ioo.mem_nhds hzero)
    filter_upwards [hnear] with x hx
    change g x + max (-t) (min t (f x - g x)) = f x
    rw [min_eq_right hx.2.le, max_eq_right hx.1.le]
    ring
  have hclosed : IsClosed {t : ℝ | Φ (k t) = Φ f} :=
    isClosed_eq (hΦ.comp hk) continuous_const
  have hzero : (0 : ℝ) ∈ closure (Ioi 0) := by
    rw [closure_Ioi]
    exact (le_rfl : (0 : ℝ) ≤ 0)
  have hm : Φ (k 0) = Φ f :=
    closure_minimal (fun t ht => hpos t ht) hclosed hzero
  have hk0 : k 0 = g := by
    ext x
    change g x + max (-(0 : ℝ)) (min 0 (f x - g x)) = g x
    rw [neg_zero, max_eq_left (min_le_left _ _), add_zero]
  rw [hk0] at hm
  exact hm.symm
