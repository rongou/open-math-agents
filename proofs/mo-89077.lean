import OMAStatements.S_mo_89077
import Mathlib

namespace W268

noncomputable def phi : OMA.S_mo_89077.RatI →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨Complex.I, by simp⟩

lemma phi_apply (z : OMA.S_mo_89077.RatI) : phi z = ⟨(z.re : ℝ), (z.im : ℝ)⟩ := by
  apply Complex.ext <;> simp [phi]

noncomputable def fp (p : Polynomial ℤ) (x : ℝ × ℝ) : ℝ :=
  Complex.normSq ((p.map (Int.castRingHom ℂ)).eval (⟨x.1, x.2⟩ : ℂ))

lemma fp_cont (p : Polynomial ℤ) : Continuous (fp p) := by
  have h : (fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ)) = fun x => (x.1 : ℂ) + x.2 * Complex.I := by
    funext x; apply Complex.ext <;> simp
  unfold fp
  refine Complex.continuous_normSq.comp ((Polynomial.continuous _).comp ?_)
  rw [h]; fun_prop

lemma fp_nonneg (p : Polynomial ℤ) (x : ℝ × ℝ) : 0 ≤ fp p x := Complex.normSq_nonneg _

lemma root_iff (p : Polynomial ℤ) (x : ℝ × ℝ) : OMA.S_mo_89077.root p x ↔ fp p x = 0 := by
  simp [OMA.S_mo_89077.root, fp]

lemma bridge (p : Polynomial ℤ) (u v : ℚ) :
    ((((OMA.S_mo_89077.qEval p u v).re ^ 2 + (OMA.S_mo_89077.qEval p u v).im ^ 2 : ℚ)) : ℝ)
      = fp p ((u : ℝ), (v : ℝ)) := by
  have h : phi (OMA.S_mo_89077.qEval p u v) =
      (p.map (Int.castRingHom ℂ)).eval (⟨(u : ℝ), (v : ℝ)⟩ : ℂ) := by
    unfold OMA.S_mo_89077.qEval
    rw [Polynomial.eval_map, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext_int _ _
    · rw [AlgHom.coe_toRingHom, phi_apply]
  unfold fp
  rw [← h, phi_apply, Complex.normSq_mk]
  push_cast; ring

lemma distq (u v a b : ℚ) :
    dist ((u : ℝ), (v : ℝ)) ((a : ℝ), (b : ℝ)) = ((max |u - a| |v - b| : ℚ) : ℝ) := by
  simp [Prod.dist_eq, Real.dist_eq]

lemma testIff (p : Polynomial ℤ) (a b r : ℚ) :
    OMA.S_mo_89077.test p a b r ↔ ∃ x, fp p x = 0 ∧ dist x ((a : ℝ), (b : ℝ)) < r := by
  constructor
  · rintro ⟨s, hs0, hsr, h⟩
    by_contra hno
    push Not at hno
    have hK := isCompact_closedBall ((a : ℝ), (b : ℝ)) (s : ℝ)
    have hne : (Metric.closedBall ((a : ℝ), (b : ℝ)) (s : ℝ)).Nonempty :=
      ⟨_, Metric.mem_closedBall_self (by exact_mod_cast hs0.le)⟩
    obtain ⟨x0, hx0K, hmin⟩ := hK.exists_isMinOn hne (fp_cont p).continuousOn
    rcases (fp_nonneg p x0).eq_or_lt with h0 | hpos
    · have := hno x0 h0.symm
      have : dist x0 ((a : ℝ), (b : ℝ)) ≤ s := hx0K
      have : (s : ℝ) < r := by exact_mod_cast hsr
      linarith
    · obtain ⟨ε, hε0, hεm⟩ := exists_rat_btwn hpos
      obtain ⟨u, v, hd, hf⟩ := h ε (by exact_mod_cast hε0)
      have hmem : ((u : ℝ), (v : ℝ)) ∈ Metric.closedBall ((a : ℝ), (b : ℝ)) (s : ℝ) := by
        rw [Metric.mem_closedBall, distq]
        exact_mod_cast hd.le
      have h1 := isMinOn_iff.mp hmin _ hmem
      have h2 : fp p ((u : ℝ), (v : ℝ)) < ε := by
        rw [← bridge]; exact_mod_cast hf
      linarith
  · rintro ⟨x, hx0, hxd⟩
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn hxd
    refine ⟨s, ?_, ?_, ?_⟩
    · exact_mod_cast (dist_nonneg.trans_lt hs1)
    · exact_mod_cast hs2
    · intro ε hε
      obtain ⟨δ, hδ, hδf⟩ := Metric.continuous_iff.mp (fp_cont p) x ε (by exact_mod_cast hε)
      set η := min δ (s - dist x ((a : ℝ), (b : ℝ))) with hη
      have hη0 : 0 < η := lt_min hδ (by linarith)
      obtain ⟨u, hu1, hu2⟩ := exists_rat_btwn (show x.1 - η < x.1 + η by linarith)
      obtain ⟨v, hv1, hv2⟩ := exists_rat_btwn (show x.2 - η < x.2 + η by linarith)
      have hux : dist ((u : ℝ), (v : ℝ)) x < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only at * <;> linarith
      refine ⟨u, v, ?_, ?_⟩
      · have h3 := dist_triangle ((u : ℝ), (v : ℝ)) x ((a : ℝ), (b : ℝ))
        have h4 : η ≤ s - dist x ((a : ℝ), (b : ℝ)) := min_le_right _ _
        have : dist ((u : ℝ), (v : ℝ)) ((a : ℝ), (b : ℝ)) < s := by linarith
        rw [distq] at this
        exact_mod_cast this
      · have h5 := hδf _ (hux.trans_le (min_le_left _ _))
        rw [hx0, Real.dist_eq, sub_zero] at h5
        have h6 := (le_abs_self _).trans_lt h5
        rw [← bridge] at h6
        exact_mod_cast h6

end W268

open W268 in
theorem OMA.solution : type_of% @OMA.S_mo_89077.main := by
  intro S q
  constructor
  · intro hsub a b r ht
    obtain ⟨x, hx, hxd⟩ := (testIff q a b r).1 ht
    have hc : x ∈ closure {x | ∃ p ∈ S, OMA.S_mo_89077.root p x} := hsub ((root_iff q x).2 hx)
    rw [Metric.mem_closure_iff] at hc
    obtain ⟨y, ⟨p, hpS, hpy⟩, hxy⟩ := hc (r - dist x ((a : ℝ), (b : ℝ))) (by linarith)
    refine ⟨p, hpS, (testIff p a b r).2 ⟨y, (root_iff p y).1 hpy, ?_⟩⟩
    have := dist_triangle y x ((a : ℝ), (b : ℝ))
    rw [dist_comm y x] at this
    linarith
  · intro h x hx
    rw [Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x.1 - ε / 4 < x.1 + ε / 4 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x.2 - ε / 4 < x.2 + ε / 4 by linarith)
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    have hxc : dist x ((a : ℝ), (b : ℝ)) < ε / 4 := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only at * <;> linarith
    have ht : OMA.S_mo_89077.test q a b r :=
      (testIff q a b r).2 ⟨x, (root_iff q x).1 hx, by linarith⟩
    obtain ⟨p, hpS, htp⟩ := h a b r ht
    obtain ⟨y, hy, hyd⟩ := (testIff p a b r).1 htp
    refine ⟨y, ⟨p, hpS, (root_iff p y).2 hy⟩, ?_⟩
    have := dist_triangle x ((a : ℝ), (b : ℝ)) y
    rw [dist_comm ((a : ℝ), (b : ℝ)) y] at this
    linarith
