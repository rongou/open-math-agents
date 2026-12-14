import OMAStatements.S_mo_314276

open OMA.S_mo_314276

namespace OMA.P_mo_314276

def c : V 1 := ((1 : ℝ), fun _ => (1 : ℝ))
def j : V 1 := ((1 : ℝ), fun _ => (0 : ℝ))

theorem hγ (t : ℝ) : HasDerivAt (fun s : ℝ => s • c) c t := by
  simpa using (hasDerivAt_id t).smul_const c

theorem hd : deriv (fun s : ℝ => s • c) = fun _ => c := funext fun t => (hγ t).deriv

theorem hJ : deriv (fun _ : ℝ => j) = fun _ => 0 := funext fun t => deriv_const t j

theorem zγ : ZeroAcceleration (fun s : ℝ => s • c) := by
  unfold ZeroAcceleration
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [hd]; exact hγ t
  · rw [hd]; exact hasDerivAt_const t c

theorem zJ : ZeroAcceleration (fun _ : ℝ => j) := by
  unfold ZeroAcceleration
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [hJ]; exact hasDerivAt_const t j
  · rw [hJ]; exact hasDerivAt_const t 0

theorem hc : c ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  simp [c] at this

theorem hm : metric c c = 0 := by
  norm_num [metric, c]

theorem h4 (a : ℝ) : metric (j - a • c) c = -1 := by
  simp [metric, c, j] <;> ring

theorem part1 : ¬ (∀ (n : ℕ), 1 ≤ n → ∀ γ J : ℝ → V n,
    ZeroAcceleration γ →
    (∀ t, deriv γ t ≠ 0 ∧ metric (deriv γ t) (deriv γ t) = 0) →
    ZeroAcceleration J →
    ∃ P N : ℝ → V n, (∀ t, J t = P t + N t) ∧
      (∀ t, ∃ a : ℝ, P t = a • deriv γ t) ∧
      (∀ t, metric (N t) (deriv γ t) = 0)) := by
  intro h
  have hnull : ∀ t : ℝ, deriv (fun s : ℝ => s • c) t ≠ 0 ∧
      metric (deriv (fun s : ℝ => s • c) t) (deriv (fun s : ℝ => s • c) t) = 0 := by
    intro t
    rw [hd]
    exact ⟨hc, hm⟩
  obtain ⟨P, N, h1, h2, h3⟩ := h 1 le_rfl (fun s : ℝ => s • c) (fun _ : ℝ => j) zγ hnull zJ
  obtain ⟨a, ha⟩ := h2 0
  have h3' := h3 0
  rw [hd] at ha h3'
  have e : j = P 0 + N 0 := h1 0
  have ha' : P 0 = a • c := ha
  have hN : N 0 = j - a • c := by rw [e, ha']; simp
  have h5 : metric (N 0) c = 0 := h3'
  rw [hN, h4] at h5
  norm_num at h5

theorem part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) (A : ℝ → E →L[ℝ] E)
    (hA : ∀ t, A t v = 0) (S : Submodule ℝ E) (hS : S = Submodule.span ℝ {v}) :
    (∀ x y : E, S.mkQ x = S.mkQ y ↔ ∃ a : ℝ, x - y = a • v) ∧
    ∃ B : ℝ → (E ⧸ S) →ₗ[ℝ] (E ⧸ S),
      (∀ t x, B t (S.mkQ x) = S.mkQ (A t x)) ∧
      (∀ C : ℝ → (E ⧸ S) →ₗ[ℝ] (E ⧸ S),
        (∀ t x, C t (S.mkQ x) = S.mkQ (A t x)) → C = B) ∧
      (∀ J K : ℝ → E,
        (∀ t, HasDerivAt J (K t) t) →
        (∀ t, HasDerivAt K (-A t (J t)) t) →
        (∀ t, S.mkQ (deriv J t) = S.mkQ (K t)) ∧
        (∀ t, S.mkQ (deriv K t) = -(B t (S.mkQ (J t))))) := by
  subst hS
  have hle : ∀ t, Submodule.span ℝ {v} ≤ (Submodule.span ℝ {v}).comap (A t : E →ₗ[ℝ] E) :=
    fun t => (Submodule.span_singleton_le_iff_mem _ _).2 (by simp [hA t])
  refine ⟨fun x y => ?_, fun t => Submodule.mapQ _ _ (A t : E →ₗ[ℝ] E) (hle t),
    fun t x => rfl, fun C hC => ?_, fun J K hJ hK => ⟨fun t => ?_, fun t => ?_⟩⟩
  · rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  · funext t
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := (Submodule.span ℝ {v}).mkQ_surjective y
    exact hC t x
  · rw [(hJ t).deriv]
  · rw [(hK t).deriv, map_neg]
    all_goals rfl

end OMA.P_mo_314276

theorem OMA.solution : type_of% @OMA.S_mo_314276.main := by
  refine ⟨OMA.P_mo_314276.part1, ?_⟩
  intro E _ _ _ v A hA
  exact OMA.P_mo_314276.part2 E v A hA _ rfl
