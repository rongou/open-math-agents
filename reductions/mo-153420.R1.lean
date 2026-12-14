import OMAStatements.S_mo_153420

-- Credit: @bigdegenenergy.

noncomputable section
namespace OMA.R_mo_153420_R1
open OMA.S_mo_153420 MeasureTheory Set Filter
open scoped Topology

/-- The Volterra series solves the system and its first components converge on
closed unit cells. On a compact interval containing zero, the norm of term `n`
is bounded by `‖v‖ * (sup ‖A‖ * |x|)^n / n!`. -/
def H1 : Prop :=
  ∀ (A : ℝ → V →L[ℝ] V), Continuous A → ∀ v : V,
    wave A v 0 = v ∧ (∀ x, HasDerivAt (wave A v) (A x (wave A v x)) x) ∧
    ∀ k : ℤ, TendstoUniformlyOn (fun m x => (∑ n ∈ Finset.range m, term A v n x).1)
      (fun x => (wave A v x).1) atTop (Icc (k : ℝ) ((k : ℝ) + 1))

/-- Uniqueness on any bounded interval follows from the uniform operator-norm
bound there and linear ODE uniqueness. -/
def H2 : Prop :=
  ∀ (A : ℝ → V →L[ℝ] V), Continuous A → ∀ u w : ℝ → V,
    (∀ x, HasDerivAt u (A x (u x)) x) → (∀ x, HasDerivAt w (A x (w x)) x) →
    u 0 = w 0 → u = w

/-- Uniform convergence on closed cells gives convergence of each cell mass.
A single eventual bound for all finite sums is equivalent to summability of
these nonnegative limiting masses (in the reverse direction allow slack). -/
def H3 : Prop :=
  ∀ (u : ℕ → ℝ → ℂ) (f : ℝ → ℂ) (p : ℝ), 0 < p →
    (∀ m, Continuous (u m)) → Continuous f →
    (∀ k : ℤ, TendstoUniformlyOn u f atTop (Icc (k : ℝ) ((k : ℝ) + 1))) →
    (MemLp f (ENNReal.ofReal p) volume ↔
      ∃ B : ℝ, ∀ s : Finset ℤ, ∀ᶠ m in atTop,
        ∑ k ∈ s, (∫ x in Ico (k : ℝ) ((k : ℝ) + 1), ‖u m x‖ ^ p) ≤ B)

section

private lemma denom_ne (x : ℝ) : (1 + (x : ℂ)^2) ≠ 0 := by
  have h : (1 + x^2 : ℝ) ≠ 0 := by positivity
  exact_mod_cast h

private lemma matrix_eval (a : ℂ) (b : ℝ) (z : ℂ) (x : ℝ) (v : V) :
    matrix a b z x v = (v.2,
      (((b : ℂ) * x^2 - z) / (1 + (x : ℂ)^2)) * v.1 +
      ((a * x) / (1 + (x : ℂ)^2)) * v.2) := rfl

private lemma matrix_cont (a : ℂ) (b : ℝ) (z : ℂ) : Continuous (matrix a b z) := by
  have hx : Continuous (fun x : ℝ => (x : ℂ)) := Complex.continuous_ofReal
  have hd : Continuous (fun x : ℝ => 1 + (x : ℂ)^2) := continuous_const.add (hx.pow 2)
  have hp := (((continuous_const : Continuous (fun _ : ℝ => (b : ℂ))).mul (hx.pow 2)).sub
    (continuous_const : Continuous (fun _ : ℝ => z))).div hd denom_ne
  have hq := ((continuous_const : Continuous (fun _ : ℝ => a)).mul hx).div hd denom_ne
  have h := (hp.smul (continuous_const (y := ContinuousLinearMap.fst ℝ ℂ ℂ))).add
    (hq.smul (continuous_const (y := ContinuousLinearMap.snd ℝ ℂ ℂ)))
  let L : ((V →L[ℝ] ℂ) × (V →L[ℝ] ℂ)) ≃L[ℝ] (V →L[ℝ] V) := ContinuousLinearMap.prodL ℝ
  exact L.continuous.comp (continuous_const.prodMk h)

private lemma term_cont {A : ℝ → V →L[ℝ] V} (hA : Continuous A) (v : V) (n : ℕ) :
    Continuous (term A v n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    rw [term]
    exact intervalIntegral.continuous_primitive (fun a b => (hA.clm_apply ih).intervalIntegrable a b) 0

private lemma scalar_eq (a : ℂ) (b : ℝ) (z : ℂ) (x : ℝ) (y d dd : ℂ) :
    (-(1 + (x : ℂ)^2) * dd + a * x * d + b * (x : ℂ)^2 * y - z * y = 0) ↔
    dd = (matrix a b z x (y,d)).2 := by
  rw [matrix_eval]
  dsimp
  constructor
  · intro h
    have h' : dd = (((b : ℂ) * x^2 - z) * y + a * x * d) / (1 + (x : ℂ)^2) := by
      apply (eq_div_iff (denom_ne x)).2
      linear_combination -h
    rw [h']
    ring
  · intro h
    rw [h]
    field_simp [denom_ne x]
    <;> ring

private lemma to_system {a : ℂ} {b : ℝ} {z : ℂ} {f : ℝ → ℂ}
    (hf : solves a b z f) (x : ℝ) :
    HasDerivAt (fun t => (f t, deriv f t)) (matrix a b z x (f x, deriv f x)) x := by
  have h := (hf.1 x).hasDerivAt.prodMk ((hf.2.1 x).hasDerivAt)
  have hd := (scalar_eq a b z x _ _ _).1 (hf.2.2 x)
  rw [hd] at h
  exact h

private lemma deriv_fst {u : ℝ → V} {v : V} {x : ℝ} (h : HasDerivAt u v x) :
    HasDerivAt (fun t => (u t).1) v.1 x := by
  simpa using h.hasFDerivAt.fst.hasDerivAt

private lemma deriv_snd {u : ℝ → V} {v : V} {x : ℝ} (h : HasDerivAt u v x) :
    HasDerivAt (fun t => (u t).2) v.2 x := by
  simpa using h.hasFDerivAt.snd.hasDerivAt

private lemma from_system {a : ℂ} {b : ℝ} {z : ℂ} {u : ℝ → V}
    (hu : ∀ x, HasDerivAt u (matrix a b z x (u x)) x) :
    solves a b z (fun x => (u x).1) ∧
      deriv (fun x => (u x).1) = fun x => (u x).2 := by
  have h₁ (x : ℝ) : HasDerivAt (fun t => (u t).1) (u x).2 x := by
    simpa only [matrix_eval] using deriv_fst (hu x)
  have h₂ (x : ℝ) : HasDerivAt (fun t => (u t).2) (matrix a b z x (u x)).2 x := deriv_snd (hu x)
  have hder : deriv (fun x => (u x).1) = fun x => (u x).2 := funext fun x => (h₁ x).deriv
  refine ⟨⟨fun x => (h₁ x).differentiableAt, ?_, ?_⟩, hder⟩
  · rw [hder]
    exact fun x => (h₂ x).differentiableAt
  · intro x
    rw [hder]
    exact (scalar_eq a b z x _ _ _).2 (by simpa using (h₂ x).deriv)

private lemma system_add {a : ℂ} {b : ℝ} {z : ℂ} {u w : ℝ → V}
    (hu : ∀ x, HasDerivAt u (matrix a b z x (u x)) x)
    (hw : ∀ x, HasDerivAt w (matrix a b z x (w x)) x) (x : ℝ) :
    HasDerivAt (u + w) (matrix a b z x ((u + w) x)) x := by
  simpa only [Pi.add_apply, map_add] using (hu x).add (hw x)

private lemma matrix_smul (a : ℂ) (b : ℝ) (z : ℂ) (x : ℝ) (c : ℂ) (v : V) :
    matrix a b z x (c • v) = c • matrix a b z x v := by
  simp only [matrix_eval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 1
  ring

private lemma system_smul {a : ℂ} {b : ℝ} {z : ℂ} {u : ℝ → V}
    (hu : ∀ x, HasDerivAt u (matrix a b z x (u x)) x) (c : ℂ) (x : ℝ) :
    HasDerivAt (c • u) (matrix a b z x ((c • u) x)) x := by
  simpa only [Pi.smul_apply, matrix_smul] using (hu x).const_smul c

private lemma system_reflect {a : ℂ} {b : ℝ} {z : ℂ} {u : ℝ → V}
    (hu : ∀ x, HasDerivAt u (matrix a b z x (u x)) x) (x : ℝ) :
    HasDerivAt (fun t => ((u (-t)).1, -(u (-t)).2))
      (matrix a b z x ((u (-x)).1, -(u (-x)).2)) x := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
  have h := (hu (-x)).scomp x hneg
  have h' := (deriv_fst h).prodMk (deriv_snd h).neg
  simpa only [Function.comp_def, matrix_eval, Complex.ofReal_neg, neg_sq, Prod.smul_fst,
    Prod.smul_snd, neg_smul, one_smul, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply,
    neg_neg, mul_neg, neg_mul, neg_div] using h'

private lemma wave_test (h1 : H1) (h3 : H3) {A : ℝ → V →L[ℝ] V}
    (hA : Continuous A) (v : V) (p : ℝ) (hp : 0 < p) :
    MemLp (fun x => (wave A v x).1) (ENNReal.ofReal p) volume ↔ test A p v := by
  have hv := h1 A hA v
  have hc : Continuous (wave A v) := continuous_iff_continuousAt.2 fun x => (hv.2.1 x).continuousAt
  have hm (m : ℕ) : Continuous (fun x => (∑ n ∈ Finset.range m, term A v n x).1) := by
    apply Continuous.fst
    exact continuous_finset_sum _ fun n _ => term_cont hA v n
  exact h3 _ _ p hp hm hc.fst hv.2.2

private lemma system_sub {a : ℂ} {b : ℝ} {z : ℂ} {u w : ℝ → V}
    (hu : ∀ x, HasDerivAt u (matrix a b z x (u x)) x)
    (hw : ∀ x, HasDerivAt w (matrix a b z x (w x)) x) (x : ℝ) :
    HasDerivAt (u - w) (matrix a b z x ((u - w) x)) x := by
  simpa only [Pi.sub_apply, map_sub] using (hu x).sub (hw x)

private lemma lp_unscale {q : ENNReal} {f : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : MemLp (c • f) q volume) : MemLp f q volume := by
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h.const_smul c⁻¹

end

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_153420.main := by
  intro h1 h2 h3 a b p z _ _ hp
  let A := matrix a b z
  have hA : Continuous A := matrix_cont a b z
  have hzero : 0 < p := by linarith
  let E := wave A (1, 0)
  let O := wave A (0, 1)
  let e : ℝ → ℂ := fun x => (E x).1
  let o : ℝ → ℂ := fun x => (O x).1
  have initE : E 0 = (1, 0) := (h1 A hA (1, 0)).1
  have initO : O 0 = (0, 1) := (h1 A hA (0, 1)).1
  have sysE : ∀ x, HasDerivAt E (A x (E x)) x := (h1 A hA (1, 0)).2.1
  have sysO : ∀ x, HasDerivAt O (A x (O x)) x := (h1 A hA (0, 1)).2.1
  have lpE : MemLp e (ENNReal.ofReal p) volume ↔ test A p (1, 0) := wave_test h1 h3 hA _ p hzero
  have lpO : MemLp o (ENNReal.ofReal p) volume ↔ test A p (0, 1) := wave_test h1 h3 hA _ p hzero
  have uniq : ∀ f g : ℝ → ℂ, solves a b z f → solves a b z g →
      (f 0, deriv f 0) = (g 0, deriv g 0) → f = g := by
    intro f g hf hg heq
    have hh := h2 A hA (fun x => (f x, deriv f x)) (fun x => (g x, deriv g x))
      (to_system hf) (to_system hg) heq
    exact funext (fun x => congrArg Prod.fst (congrFun hh x))
  have allData (v : V) : ∃! f : ℝ → ℂ, solves a b z f ∧ (f 0, deriv f 0) = v := by
    have hv := h1 A hA v
    have hs := from_system hv.2.1
    have hi : ((wave A v 0).1, deriv (fun x => (wave A v x).1) 0) = v := by
      rw [hs.2]
      exact hv.1
    exact ⟨_, ⟨hs.1, hi⟩, fun g hg => uniq g _ hg.1 hs.1 (hg.2.trans hi.symm)⟩
  have criterion (f : ℝ → ℂ) (hf : solves a b z f) :
      MemLp f (ENNReal.ofReal p) volume ↔
        (f 0 ≠ 0 → test A p (1, 0)) ∧ (deriv f 0 ≠ 0 → test A p (0, 1)) := by
    let u : ℝ → V := fun x => (f x, deriv f x)
    let r : ℝ → V := fun x => ((u (-x)).1, -(u (-x)).2)
    have hu : ∀ x, HasDerivAt u (A x (u x)) x := to_system hf
    have hr : ∀ x, HasDerivAt r (A x (r x)) x := system_reflect hu
    constructor
    · intro hlp
      have hlpr : MemLp (fun x : ℝ => f (-x)) (ENNReal.ofReal p) volume :=
        hlp.comp_measurePreserving (Measure.measurePreserving_neg volume)
      constructor
      · intro hne
        let c : ℂ := 2 * f 0
        have hx : u + r = c • E := by
          apply h2 A hA _ _ (system_add hu hr) (system_smul sysE c)
          ext <;> simp [u, r, c, initE, two_mul]
        have hh : MemLp (c • e) (ENNReal.ofReal p) volume := by
          have h := hlp.add hlpr
          have hfun : f + (fun x : ℝ => f (-x)) = c • e := by
            exact funext fun x => congrArg Prod.fst (congrFun hx x)
          exact hfun ▸ h
        exact lpE.mp (lp_unscale (by dsimp [c]; exact mul_ne_zero (by norm_num) hne) hh)
      · intro hne
        let c : ℂ := 2 * deriv f 0
        have hx : u - r = c • O := by
          apply h2 A hA _ _ (system_sub hu hr) (system_smul sysO c)
          ext <;> simp [u, r, c, initO, two_mul, sub_neg_eq_add]
        have hh : MemLp (c • o) (ENNReal.ofReal p) volume := by
          have h := hlp.sub hlpr
          have hfun : f - (fun x : ℝ => f (-x)) = c • o := by
            exact funext fun x => congrArg Prod.fst (congrFun hx x)
          exact hfun ▸ h
        exact lpO.mp (lp_unscale (by dsimp [c]; exact mul_ne_zero (by norm_num) hne) hh)
    · rintro ⟨he, ho⟩
      have hx : u = f 0 • E + deriv f 0 • O := by
        apply h2 A hA _ _ hu (system_add (system_smul sysE _) (system_smul sysO _))
        ext <;> simp [u, initE, initO]
      have hfun : f = f 0 • e + deriv f 0 • o :=
        funext fun x => congrArg Prod.fst (congrFun hx x)
      have hme : MemLp (f 0 • e) (ENNReal.ofReal p) volume := by
        by_cases hn : f 0 = 0
        · simp [hn, MemLp.zero]
        · exact (lpE.mpr (he hn)).const_smul _
      have hmo : MemLp (deriv f 0 • o) (ENNReal.ofReal p) volume := by
        by_cases hn : deriv f 0 = 0
        · simp [hn, MemLp.zero]
        · exact (lpO.mpr (ho hn)).const_smul _
      rw [hfun]
      exact hme.add hmo
  refine ⟨?_, allData, criterion⟩
  constructor
  · rintro ⟨f, hne, hlp, hf⟩
    obtain ⟨he, ho⟩ := (criterion f hf).mp hlp
    by_cases h : f 0 = 0
    · right
      apply ho
      intro hd
      have hz : solves a b z (0 : ℝ → ℂ) := by
        refine ⟨differentiable_const _, ?_, ?_⟩ <;> simp
      exact hne (uniq f 0 hf hz (by simp [h, hd]))
    · exact Or.inl (he h)
  · rintro (he | ho)
    · refine ⟨e, ?_, lpE.mpr he, (from_system sysE).1⟩
      intro h
      have hx : e 0 = 1 := congrArg Prod.fst initE
      rw [h] at hx
      exact zero_ne_one hx
    · refine ⟨o, ?_, lpO.mpr ho, (from_system sysO).1⟩
      intro h
      have hx : deriv o 0 = 1 := by
        rw [(from_system sysO).2]
        exact congrArg Prod.snd initO
      rw [h] at hx
      simpa using hx

end OMA.R_mo_153420_R1
