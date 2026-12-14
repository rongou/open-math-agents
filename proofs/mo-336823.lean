import OMAStatements.S_mo_336823
import Mathlib

open scoped Manifold ContDiff

open OMA.S_mo_336823 in
theorem OMA.smul_aux (U : Set Sphere) (hU : IsOpen U) (f : Sphere → Plane)
    (hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U) (c : ℝ) (p : Sphere) (hp : p ∈ U)
    (v : TangentSpace (𝓡 2) p) :
    mvfderiv (𝓡 2) (fun q => c • f q) p v = c • mvfderiv (𝓡 2) f p v := by
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) f p :=
    (hf.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun _ : Sphere => c) p := mdifferentiableAt_const
  rw [mvfderiv_fun_smul hc hd, mvfderiv_const]
  simp

open OMA.S_mo_336823 in
theorem OMA.roundNorm_pos (p : Sphere) : ∃ v : TangentSpace (𝓡 2) p, 0 < roundNorm p v := by
  refine ⟨EuclideanSpace.single 0 1, ?_⟩
  unfold roundNorm
  rw [norm_pos_iff]
  intro h
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hinj := injective_mvfderiv_subtypeVal_sphere (n := 2) (E := Space) p
  have : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    apply hinj
    refine h.trans ?_
    exact (map_zero _).symm
  have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) this
  simp at h2
open OMA.S_mo_336823 in
theorem OMA.solution : type_of% @OMA.S_mo_336823.main := by
  intro U hU
  constructor
  · rintro ⟨ε, hε, ⟨f0, hf0⟩, H⟩
    by_contra hne
    obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
    obtain ⟨v, hv⟩ := OMA.roundNorm_pos p
    set δ : ℝ := max (1 - ε) 0 with hδ
    have hδ0 : 0 ≤ δ := le_max_right _ _
    have hδ1 : δ < 1 := max_lt (by linarith) one_pos
    have hδε : 1 - ε ≤ δ := le_max_left _ _
    have key : ∀ n : ℕ, ∀ f, AdmissibleMap U ε f → ∀ q ∈ U, ∀ w : TangentSpace (𝓡 2) q,
        roundNorm q w ≤ δ ^ n * ‖mvfderiv (𝓡 2) f q w‖ := by
      intro n
      induction n with
      | zero => intro f hf q hq w; simpa using H f hf q hq w
      | succ n ih =>
        intro f hf q hq w
        have hg : AdmissibleMap U ε (fun x => δ • f x) := by
          refine ⟨?_, fun x hx u => ?_⟩
          · have hc : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : Sphere => δ) U := contMDiffOn_const
            have := hc.smul hf.1
            exact this
          rw [OMA.smul_aux U hU f hf.1 δ x hx u, norm_smul, Real.norm_of_nonneg hδ0]
          have h1 := H f hf x hx u
          have h2 := (hf.2 x hx u).2
          have h3 : 0 ≤ roundNorm x u := norm_nonneg _
          have h4 : 0 ≤ ‖mvfderiv (𝓡 2) f x u‖ := norm_nonneg _
          constructor
          · nlinarith
          · nlinarith
        have := ih _ hg q hq w
        rw [OMA.smul_aux U hU f hf.1 δ q hq w, norm_smul, Real.norm_of_nonneg hδ0] at this
        rw [pow_succ]; linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2 * (1 + ε)) by positivity) hδ1
    have h1 := key n f0 hf0 p hp v
    have h2 := (hf0.2 p hp v).2
    have h3 : 0 ≤ δ ^ n := pow_nonneg hδ0 n
    have h4 : δ ^ n * (2 * (1 + ε)) < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hn; linarith
    nlinarith
  · rintro rfl
    refine ⟨1, one_pos, ⟨0, ?_, fun p hp => hp.elim⟩, fun f _ p hp => hp.elim⟩
    exact contMDiffOn_empty
