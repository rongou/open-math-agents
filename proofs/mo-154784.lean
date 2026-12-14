import OMAStatements.S_mo_154784
import Mathlib

theorem OMA.S_mo_154784.key_281 {L ι : Type*} (ℏ : ℝ) (hℏ : 0 < ℏ)
    (Λ : ι → Set L) (S : ι → ℝ → L → ℝ)
    (hS : ∀ α x, x ∈ Λ α → Differentiable ℝ (fun t => S α t x))
    (m : ι → ι → ℝ → L → ℤ)
    (hBS : ∀ α β t x, x ∈ Λ α → x ∈ Λ β →
      ∃ k : ℤ, S α t x - S β t x =
        Real.pi * ℏ / 2 * (m α β t x : ℝ) + 2 * Real.pi * ℏ * (k : ℝ))
    (α β : ι) (t : ℝ) (x : L) (hα : x ∈ Λ α) (hβ : x ∈ Λ β) :
    HasDerivAt (fun s => S β s x) (deriv (fun s => S α s x) t) t := by
  set c : ℝ := Real.pi * ℏ / 2 with hc
  have hcpos : 0 < c := by positivity
  set g : ℝ → ℝ := fun s => S α s x - S β s x with hg
  have gcont : Continuous g :=
    ((hS α x hα).continuous).sub ((hS β x hβ).continuous)
  have hev : ∀ᶠ s in nhds t, |g s - g t| < c := by
    have := (gcont.tendsto t).eventually (Metric.ball_mem_nhds (g t) hcpos)
    filter_upwards [this] with s hs
    simpa [Real.dist_eq] using hs
  have hev2 : (fun s => S β s x) =ᶠ[nhds t] (fun s => S α s x - g t) := by
    filter_upwards [hev] with s hs
    obtain ⟨k1, hk1⟩ := hBS α β s x hα hβ
    obtain ⟨k2, hk2⟩ := hBS α β t x hα hβ
    have hgs : g s - g t = c * (((m α β s x - m α β t x + 4 * (k1 - k2) : ℤ)) : ℝ) := by
      simp only [hg]
      rw [hk1, hk2, hc]; push_cast; ring
    set n : ℤ := m α β s x - m α β t x + 4 * (k1 - k2)
    rw [hgs, abs_mul, abs_of_pos hcpos] at hs
    have h1 : |(n : ℝ)| < 1 := by
      by_contra hh
      have hh' := not_lt.mp hh
      nlinarith
    have h2 : |n| < 1 := by exact_mod_cast h1
    have hn : n = 0 := by
      rw [abs_lt] at h2; omega
    have : g s = g t := by
      have := hgs; rw [hn] at this; simp at this; linarith
    simp only [hg] at this ⊢
    linarith
  have hd : HasDerivAt (fun s => S α s x - g t) (deriv (fun s => S α s x) t) t :=
    ((hS α x hα) t).hasDerivAt.sub_const (g t)
  exact hd.congr_of_eventuallyEq hev2

theorem OMA.solution : type_of% @OMA.S_mo_154784.main := by
  intro L ι _ ℏ hℏ Λ hΛopen hΛcover S hS m hBS
  have hx : ∀ x : L, ∃ α, x ∈ Λ α := by
    intro x
    have : x ∈ ⋃ α, Λ α := by rw [hΛcover]; trivial
    simpa using this
  choose idx hidx using hx
  refine ⟨fun t x => deriv (fun s => S (idx x) s x) t, ?_, ?_⟩
  · intro α t x hα
    exact OMA.S_mo_154784.key_281 ℏ hℏ Λ S hS m hBS (idx x) α t x (hidx x) hα
  · intro hc
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    have hU : Set.univ ×ˢ Λ (idx x) ∈ nhds (t, x) :=
      (isOpen_univ.prod (hΛopen (idx x))).mem_nhds ⟨trivial, hidx x⟩
    have hca := (hc (idx x)).continuousAt hU
    apply hca.congr
    filter_upwards [hU] with q hq
    have := OMA.S_mo_154784.key_281 ℏ hℏ Λ S hS m hBS (idx q.2) (idx x) q.1 q.2 (hidx q.2) hq.2
    exact this.deriv
