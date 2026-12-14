import OMAReductions.R_arxiv_2208_09939_R1

/-!
# Step H1 of reduction R1 of arxiv-2208.09939: dimensions `n ≤ 1`

Credit: @bigdegenenergy

For `n = 0` the space is a point and `H = univ` works. For `n = 1` we work in the
coordinate `t = x 0`. The derivative `φ'` of `φ t = f (t • e₁)` does not vanish on
either punctured side of `t₀`, so by Darboux `φ` is strictly monotone on each side.
Then `ψ = |φ - φ t₀|` is strictly decreasing to the left and strictly increasing to
the right. The IVT gives `a < t₀ < b` with `ψ a = ψ b = ε`, and `H = {x | x 0 ∈ [a, b]}`.
-/

namespace OMA.H1Proof_arxiv_2208_09939

open Set OMA.S_arxiv_2208_09939
open scoped ContDiff

lemma hlm {n : ℕ} {S : Set (Coordinates n)} {x : Coordinates n} {model : Set (Coordinates n)}
    (O : Set (Coordinates n)) (hO : IsOpen O) (hx : x ∈ O) (σ : ℝ) (hσ : σ ≠ 0)
    (h : ∀ y ∈ O, y ∈ S ↔ σ • (y - x) ∈ model) : HasLocalModel S x model := by
  let e : Coordinates n ≃ₜ Coordinates n :=
    { toFun := fun y => σ • (y - x)
      invFun := fun u => σ⁻¹ • u + x
      left_inv := fun y => by simp [smul_smul, inv_mul_cancel₀ hσ]
      right_inv := fun u => by simp [smul_smul, mul_inv_cancel₀ hσ]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e.toOpenPartialHomeomorph.restrOpen O hO, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hx]
  · show σ • (x - x) = 0
    simp
  · show ContDiffOn ℝ ∞ (fun y => σ • (y - x)) _
    apply ContDiff.contDiffOn
    fun_prop
  · show ContDiffOn ℝ ∞ (fun u => σ⁻¹ • u + x) _
    apply ContDiff.contDiffOn
    fun_prop
  · intro y hy
    have hy' : y ∈ O := by simpa using hy
    exact h y hy'

lemma hext1 (y z : Coordinates 1) (h : y 0 = z 0) : y = z := by
  ext i
  rw [Subsingleton.elim i 0]
  exact h

lemma hproj1 : Continuous (fun y : Coordinates 1 => y 0) := by fun_prop

lemma hnorm1 (z : Coordinates 1) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

lemma side (φ φ' : ℝ → ℝ) (p q : ℝ) (hc : ContinuousOn φ (Icc p q))
    (hd : ∀ t ∈ Ioo p q, HasDerivAt φ (φ' t) t) (hne : ∀ t ∈ Ioo p q, φ' t ≠ 0) :
    StrictMonoOn φ (Icc p q) ∨ StrictAntiOn φ (Icc p q) := by
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo p q)
      (fun t ht => (hd t ht).hasDerivWithinAt) hne with h | h
  · right
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := φ') (convex_Icc p q) hc (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht ⊢
      exact (hd t ht).hasDerivWithinAt
    · rw [interior_Icc] at ht
      exact h t ht
  · left
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := φ') (convex_Icc p q) hc (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht ⊢
      exact (hd t ht).hasDerivWithinAt
    · rw [interior_Icc] at ht
      exact h t ht

lemma key1d (φ : ℝ → ℝ) (t₀ δ : ℝ) (hδ : 0 < δ) (hc : ContinuousOn φ (Icc (t₀ - δ) (t₀ + δ)))
    (hL : StrictMonoOn φ (Icc (t₀ - δ) t₀) ∨ StrictAntiOn φ (Icc (t₀ - δ) t₀))
    (hR : StrictMonoOn φ (Icc t₀ (t₀ + δ)) ∨ StrictAntiOn φ (Icc t₀ (t₀ + δ))) :
    ∃ a b ε : ℝ, t₀ - δ < a ∧ a < t₀ ∧ t₀ < b ∧ b < t₀ + δ ∧ 0 < ε ∧
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        (|φ t - φ t₀| ≤ ε ↔ t ∈ Icc a b) ∧ (|φ t - φ t₀| < ε ↔ t ∈ Ioo a b) := by
  set ψ : ℝ → ℝ := fun t => |φ t - φ t₀| with hψ
  have hψc : ContinuousOn ψ (Icc (t₀ - δ) (t₀ + δ)) := (hc.sub continuousOn_const).abs
  have hψ0 : ψ t₀ = 0 := by simp [ψ]
  have hψL : StrictAntiOn ψ (Icc (t₀ - δ) t₀) := by
    intro s hs t ht hst
    have ht0 : t₀ ∈ Icc (t₀ - δ) t₀ := ⟨by linarith, le_rfl⟩
    rcases hL with h | h
    · have h1 := h hs ht hst
      have h2 := h.monotoneOn ht ht0 ht.2
      simp only [ψ]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have h1 := h hs ht hst
      have h2 := h.antitoneOn ht ht0 ht.2
      simp only [ψ]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  have hψR : StrictMonoOn ψ (Icc t₀ (t₀ + δ)) := by
    intro s hs t ht hst
    have hs0 : t₀ ∈ Icc t₀ (t₀ + δ) := ⟨le_rfl, by linarith⟩
    rcases hR with h | h
    · have h1 := h hs ht hst
      have h2 := h.monotoneOn hs0 hs hs.1
      simp only [ψ]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have h1 := h hs ht hst
      have h2 := h.antitoneOn hs0 hs hs.1
      simp only [ψ]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  have hmL : t₀ - δ / 2 ∈ Icc (t₀ - δ) t₀ := ⟨by linarith, by linarith⟩
  have hmR : t₀ + δ / 2 ∈ Icc t₀ (t₀ + δ) := ⟨by linarith, by linarith⟩
  have h0L : t₀ ∈ Icc (t₀ - δ) t₀ := ⟨by linarith, le_rfl⟩
  have h0R : t₀ ∈ Icc t₀ (t₀ + δ) := ⟨le_rfl, by linarith⟩
  have hpL : 0 < ψ (t₀ - δ / 2) := by
    have := hψL hmL h0L (by linarith); rw [hψ0] at this; exact this
  have hpR : 0 < ψ (t₀ + δ / 2) := by
    have := hψR h0R hmR (by linarith); rw [hψ0] at this; exact this
  set ε := min (ψ (t₀ - δ / 2)) (ψ (t₀ + δ / 2)) with hε
  have hεpos : 0 < ε := lt_min hpL hpR
  obtain ⟨a, ha, hψa⟩ : ∃ a ∈ Icc (t₀ - δ / 2) t₀, ψ a = ε := by
    have := intermediate_value_Icc' (show t₀ - δ / 2 ≤ t₀ by linarith)
      (hψc.mono (Icc_subset_Icc (by linarith) (by linarith)))
    exact this ⟨by rw [hψ0]; exact hεpos.le, min_le_left _ _⟩
  obtain ⟨b, hb, hψb⟩ : ∃ b ∈ Icc t₀ (t₀ + δ / 2), ψ b = ε := by
    have := intermediate_value_Icc (show t₀ ≤ t₀ + δ / 2 by linarith)
      (hψc.mono (Icc_subset_Icc (by linarith) (by linarith)))
    exact this ⟨by rw [hψ0]; exact hεpos.le, min_le_right _ _⟩
  have ha' : a < t₀ := by
    rcases eq_or_lt_of_le ha.2 with h | h
    · rw [h, hψ0] at hψa; linarith
    · exact h
  have hb' : t₀ < b := by
    rcases eq_or_lt_of_le hb.1 with h | h
    · rw [← h, hψ0] at hψb; linarith
    · exact h
  have haL : a ∈ Icc (t₀ - δ) t₀ := ⟨by linarith [ha.1], ha.2⟩
  have hbR : b ∈ Icc t₀ (t₀ + δ) := ⟨hb.1, by linarith [hb.2]⟩
  refine ⟨a, b, ε, by linarith [ha.1], ha', hb', by linarith [hb.2], hεpos, fun t ht => ?_⟩
  change (ψ t ≤ ε ↔ _) ∧ (ψ t < ε ↔ _)
  rcases le_total t t₀ with htt | htt
  · have htL : t ∈ Icc (t₀ - δ) t₀ := ⟨ht.1, htt⟩
    rw [← hψa]
    refine ⟨?_, ?_⟩
    · rw [hψL.le_iff_ge htL haL]
      exact ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩
    · rw [hψL.lt_iff_gt htL haL]
      exact ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩
  · have htR : t ∈ Icc t₀ (t₀ + δ) := ⟨htt, ht.2⟩
    rw [← hψb]
    refine ⟨?_, ?_⟩
    · rw [hψR.le_iff_le htR hbR]
      exact ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
    · rw [hψR.lt_iff_lt htR hbR]
      exact ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩

lemma corners1 (a b : ℝ) (hab : a < b) :
    HasSmoothCorners {x : Coordinates 1 | x 0 ∈ Icc a b} := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h1 | h1
  · refine ⟨{0}, hlm {y | y 0 < b} (isOpen_lt hproj1 continuous_const)
      (by simp only [mem_setOf_eq]; rw [← h1]; exact hab) 1 one_ne_zero ?_⟩
    intro y hy
    simp only [mem_setOf_eq] at hy
    simp only [mem_setOf_eq, Finset.mem_singleton, forall_eq, mem_Icc, one_smul, PiLp.sub_apply]
    rw [← h1]
    constructor
    · intro h; linarith [h.1]
    · intro h; exact ⟨by linarith, le_of_lt hy⟩
  rcases eq_or_lt_of_le hx.2 with h2 | h2
  · refine ⟨{0}, hlm {y | a < y 0} (isOpen_lt continuous_const hproj1)
      (by simp only [mem_setOf_eq]; rw [h2]; exact hab) (-1) (by norm_num) ?_⟩
    intro y hy
    simp only [mem_setOf_eq] at hy
    simp only [mem_setOf_eq, Finset.mem_singleton, forall_eq, mem_Icc, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul]
    rw [h2]
    constructor
    · intro h; linarith [h.2]
    · intro h; exact ⟨le_of_lt hy, by linarith⟩
  · refine ⟨∅, hlm {y | a < y 0 ∧ y 0 < b}
      ((isOpen_lt continuous_const hproj1).inter (isOpen_lt hproj1 continuous_const))
      ⟨h1, h2⟩ 1 one_ne_zero ?_⟩
    intro y hy
    simp only [mem_setOf_eq] at hy
    simp only [mem_setOf_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
    exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩

lemma face1 (a b : ℝ) (hab : a < b) (S : Set (Coordinates 1))
    (hS : ∀ y ∈ S, y 0 = a ∨ y 0 = b) : IsSmoothFace S := by
  intro x hx
  refine ⟨0, ∅, by simp, by simp, ?_⟩
  rcases hS x hx with h | h
  · refine hlm {y | y 0 < b} (isOpen_lt hproj1 continuous_const)
      (by simp only [mem_setOf_eq]; rw [h]; exact hab) 1 one_ne_zero ?_
    intro y hy
    simp only [mem_setOf_eq] at hy
    simp only [mem_setOf_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      one_smul, PiLp.sub_apply]
    constructor
    · intro hyS
      rcases hS y hyS with h' | h'
      · rw [h, h']; ring
      · linarith
    · intro h'
      rw [hext1 y x (by linarith)]
      exact hx
  · refine hlm {y | a < y 0} (isOpen_lt continuous_const hproj1)
      (by simp only [mem_setOf_eq]; rw [h]; exact hab) 1 one_ne_zero ?_
    intro y hy
    simp only [mem_setOf_eq] at hy
    simp only [mem_setOf_eq, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      one_smul, PiLp.sub_apply]
    constructor
    · intro hyS
      rcases hS y hyS with h' | h'
      · linarith
      · rw [h, h']; ring
    · intro h'
      rw [hext1 y x (by linarith)]
      exact hx

lemma ball1 (a b : ℝ) (hab : a < b) :
    IsCompact {x : Coordinates 1 | x 0 ∈ Icc a b} ∧
      Nonempty ({x : Coordinates 1 | x 0 ∈ Icc a b} ≃ₜ Metric.closedBall (0 : Coordinates 1) 1) := by
  have hba : 0 < b - a := by linarith
  set σ : ℝ := 2 / (b - a) with hσ
  have hσ0 : σ ≠ 0 := by positivity
  set c : Coordinates 1 := EuclideanSpace.single 0 ((a + b) / 2) with hc
  have hc0 : c 0 = (a + b) / 2 := by simp [c]
  let A : Coordinates 1 ≃ₜ Coordinates 1 :=
    { toFun := fun y => σ • (y - c)
      invFun := fun u => σ⁻¹ • u + c
      left_inv := fun y => by simp [smul_smul, inv_mul_cancel₀ hσ0]
      right_inv := fun u => by simp [smul_smul, mul_inv_cancel₀ hσ0]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hpre : A ⁻¹' Metric.closedBall 0 1 = {x : Coordinates 1 | x 0 ∈ Icc a b} := by
    ext y
    show ‖σ • (y - c) - 0‖ ≤ 1 ↔ _
    rw [sub_zero, hnorm1]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hc0, mem_setOf_eq, mem_Icc]
    rw [abs_le, hσ, div_mul_eq_mul_div, le_div_iff₀ hba, div_le_iff₀ hba]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  refine ⟨?_, ?_⟩
  · rw [← hpre]
    exact A.isCompact_preimage.2 (isCompact_closedBall _ _)
  · refine ⟨(A.image _).trans (Homeomorph.setCongr ?_)⟩
    rw [← hpre, A.image_preimage]

lemma case0 (U : Set (Coordinates 0)) (f : Coordinates 0 → ℝ) (x₀ : Coordinates 0)
    (hx₀ : x₀ ∈ U) : ∃ H, IsCylindricalBall U f x₀ H := by
  have hsub : ∀ y z : Coordinates 0, y = z := fun y z => by
    ext i
    exact i.elim0
  have hU : U = univ := eq_univ_of_forall (fun y => hsub x₀ y ▸ hx₀)
  refine ⟨univ, ?_, ?_, ?_, ?_, ?_, 1, one_pos, fun _ => 0, ?_⟩
  · exact Set.Subsingleton.isCompact (fun y _ z _ => hsub y z)
  · simp
  · rw [hU]
  · exact ⟨{ toFun := fun _ => ⟨0, by simp⟩
             invFun := fun _ => ⟨x₀, trivial⟩
             left_inv := fun y => Subtype.ext (hsub _ _)
             right_inv := fun y => Subtype.ext (hsub _ _)
             continuous_toFun := continuous_const
             continuous_invFun := continuous_const }⟩
  · intro x _
    exact ⟨∅, hlm univ isOpen_univ trivial 1 one_ne_zero (by simp)⟩
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro y _
      refine ⟨by rw [hU]; trivial, ?_⟩
      rw [hsub y x₀]
      constructor <;> linarith
    · intro y hy
      exfalso
      have h := hy.2
      simp only [mem_preimage, mem_singleton_iff] at h
      rw [hsub y x₀] at h
      linarith
    · intro y hy
      exfalso
      have h := hy.2
      simp only [mem_preimage, mem_singleton_iff] at h
      rw [hsub y x₀] at h
      linarith
    · refine ⟨fun _ => 1, fun i j => contDiffOn_const, fun _ _ => Matrix.PosDef.one,
        fun x _ v => ?_⟩
      rw [hsub v 0]
      simp
    · intro γ s t _ _ _ _ r _
      trivial

lemma case1 (U : Set (Coordinates 1)) (f : Coordinates 1 → ℝ) (x₀ : Coordinates 1)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hiso : ∀ x ∈ U, x ≠ x₀ → fderiv ℝ f x ≠ 0) : ∃ H, IsCylindricalBall U f x₀ H := by
  set e1 : Coordinates 1 := EuclideanSpace.single 0 1 with he1
  have hdecomp : ∀ y : Coordinates 1, y = (y 0) • e1 := by
    intro y; apply hext1; simp [e1]
  have hι0 : ∀ t : ℝ, (t • e1) 0 = t := by intro t; simp [e1]
  set φ : ℝ → ℝ := fun t => f (t • e1) with hφ
  have hfx : ∀ y : Coordinates 1, f y = φ (y 0) := by
    intro y; simp only [φ]; rw [← hdecomp y]
  have hV : IsOpen ((fun t : ℝ => t • e1) ⁻¹' U) := hU.preimage (by fun_prop)
  set t₀ := x₀ 0 with ht₀def
  have ht₀ : t₀ ∈ (fun t : ℝ => t • e1) ⁻¹' U := by
    simp only [mem_preimage]; rw [← hdecomp x₀]; exact hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV t₀ ht₀
  set δ := r / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hIcc : Icc (t₀ - δ) (t₀ + δ) ⊆ (fun t : ℝ => t • e1) ⁻¹' U := by
    intro t ht; apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hderiv : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt φ (fderiv ℝ f (t • e1) e1) t := by
    intro t ht
    have hU' : t • e1 ∈ U := hIcc ht
    have hdf : DifferentiableAt ℝ f (t • e1) :=
      (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hU')
    have := hdf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const e1)
    simp only [one_smul, id] at this
    exact this
  have hne : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), t ≠ t₀ → fderiv ℝ f (t • e1) e1 ≠ 0 := by
    intro t ht htne h
    apply hiso (t • e1) (hIcc ht)
    · intro heq; apply htne
      have := congrArg (fun y : Coordinates 1 => y 0) heq
      simpa [hι0] using this
    · ext v
      rw [hdecomp v]
      simp [h]
  have hcont : ContinuousOn φ (Icc (t₀ - δ) (t₀ + δ)) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hL := side φ (fun t => fderiv ℝ f (t • e1) e1) (t₀ - δ) t₀
    (hcont.mono (Icc_subset_Icc le_rfl (by linarith)))
    (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => hne t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (ne_of_lt ht.2))
  have hR := side φ (fun t => fderiv ℝ f (t • e1) e1) t₀ (t₀ + δ)
    (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))
    (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (fun t ht => hne t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (ne_of_gt ht.1))
  obtain ⟨a, b, ε, ha1, ha2, hb1, hb2, hε, hkey⟩ := key1d φ t₀ δ hδ hcont hL hR
  have hab : a < b := by linarith
  have hfx₀ : f x₀ = φ t₀ := hfx x₀
  have hxδ : ∀ x : Coordinates 1, x 0 ∈ Icc a b → x 0 ∈ Icc (t₀ - δ) (t₀ + δ) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hinU : ∀ x : Coordinates 1, x 0 ∈ Icc (t₀ - δ) (t₀ + δ) → x ∈ U := by
    intro x hx
    have := hIcc hx
    simp only [mem_preimage] at this
    rwa [← hdecomp x] at this
  have hlevel : ∀ x : Coordinates 1, x 0 ∈ Icc (t₀ - δ) (t₀ + δ) →
      (f x ∈ Icc (f x₀ - ε) (f x₀ + ε) ↔ x 0 ∈ Icc a b) := by
    intro x hx
    rw [← (hkey (x 0) hx).1, hfx x, hfx₀, abs_le, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hface : ∀ c : ℝ, |c - φ t₀| = ε →
      IsSmoothFace ({x : Coordinates 1 | x 0 ∈ Icc a b} ∩ f ⁻¹' {c}) := by
    intro c hc
    apply face1 a b hab
    rintro y ⟨hy, hfy⟩
    simp only [mem_preimage, mem_singleton_iff] at hfy
    by_contra hcon
    rw [not_or] at hcon
    have hyo : y 0 ∈ Ioo a b := ⟨lt_of_le_of_ne hy.1 (Ne.symm hcon.1), lt_of_le_of_ne hy.2 hcon.2⟩
    have := ((hkey (y 0) (hxδ y hy)).2).2 hyo
    rw [← hfx y, hfy, hc] at this
    exact lt_irrefl _ this
  obtain ⟨hcpt, hhom⟩ := ball1 a b hab
  refine ⟨{x : Coordinates 1 | x 0 ∈ Icc a b}, hcpt, ?_, fun x hx => hinU x (hxδ x hx), hhom,
    corners1 a b hab, ε, hε, fun x => (fderiv ℝ f x e1) • e1, ?_⟩
  · refine mem_interior.2 ⟨{x : Coordinates 1 | x 0 ∈ Ioo a b}, fun x hx => Ioo_subset_Icc_self hx,
      isOpen_Ioo.preimage hproj1, ?_⟩
    show t₀ ∈ Ioo a b
    exact ⟨ha2, hb1⟩
  dsimp only
  refine ⟨fun x hx => ⟨hinU x (hxδ x hx), (hlevel x (hxδ x hx)).2 hx⟩, ?_, ?_, ?_, ?_⟩
  · apply hface
    rw [hfx₀, sub_sub_cancel_left, abs_neg, abs_of_pos hε]
  · apply hface
    rw [hfx₀, add_sub_cancel_left, abs_of_pos hε]
  · refine ⟨fun _ => 1, fun i j => contDiffOn_const, fun _ _ => Matrix.PosDef.one,
      fun x _ v => ?_⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    show fderiv ℝ f x v = ((fderiv ℝ f x) e1 • e1) 0 * (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 * v 0
    rw [Matrix.one_apply_eq]
    conv_lhs => rw [hdecomp v]
    simp [e1]
    ring
  · rintro γ s t hst hmaps hder ⟨r₀, hr₀, hγr₀⟩ r hr
    by_contra hout
    have hγc : ContinuousOn γ (Icc s t) := fun r hr => (hder r hr).continuousWithinAt
    have hc : ContinuousOn (fun r => γ r 0) (Icc s t) := hproj1.comp_continuousOn hγc
    have hsubI : uIcc r₀ r ⊆ Icc s t := uIcc_subset_Icc hr₀ hr
    have hivt := intermediate_value_uIcc (hc.mono hsubI)
    have hr0H : γ r₀ 0 ∈ Icc a b := hγr₀
    have hrH : γ r 0 ∉ Icc a b := hout
    rw [mem_Icc, not_and_or, not_le, not_le] at hrH
    rcases hrH with hlt | hgt
    · set w := max (γ r 0) ((a + (t₀ - δ)) / 2) with hw
      have hw1 : γ r 0 ≤ w := le_max_left _ _
      have hw2 : (a + (t₀ - δ)) / 2 ≤ w := le_max_right _ _
      have hw3 : w < a := max_lt hlt (by linarith)
      obtain ⟨r', hr', hr'w⟩ := hivt (Set.mem_uIcc.2 (Or.inr ⟨hw1, by linarith [hr0H.1]⟩))
      have hm := hmaps (hsubI hr')
      have hδ' : γ r' 0 ∈ Icc (t₀ - δ) (t₀ + δ) := by
        simp only at hr'w; rw [hr'w]; constructor <;> linarith
      have := (hlevel (γ r') hδ').1 hm.2
      simp only at hr'w
      rw [hr'w] at this
      linarith [this.1]
    · set w := min (γ r 0) ((b + (t₀ + δ)) / 2) with hw
      have hw1 : w ≤ γ r 0 := min_le_left _ _
      have hw2 : w ≤ (b + (t₀ + δ)) / 2 := min_le_right _ _
      have hw3 : b < w := lt_min hgt (by linarith)
      obtain ⟨r', hr', hr'w⟩ := hivt (Set.mem_uIcc.2 (Or.inl ⟨by linarith [hr0H.2], hw1⟩))
      have hm := hmaps (hsubI hr')
      have hδ' : γ r' 0 ∈ Icc (t₀ - δ) (t₀ + δ) := by
        simp only at hr'w; rw [hr'w]; constructor <;> linarith
      have := (hlevel (γ r') hδ').1 hm.2
      simp only at hr'w
      rw [hr'w] at this
      linarith [this.2]

end OMA.H1Proof_arxiv_2208_09939

theorem OMA.solution : OMA.R_arxiv_2208_09939_R1.H1 := by
  intro n hn U f x₀ hU hx₀ hf hd0 hiso
  interval_cases n
  · exact OMA.H1Proof_arxiv_2208_09939.case0 U f x₀ hx₀
  · exact OMA.H1Proof_arxiv_2208_09939.case1 U f x₀ hU hx₀ hf
      (fun x hx hne => hiso x hx hne)
