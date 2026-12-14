-- Upstream: statements/mo-368381.lean (declaration OMA.S_mo_368381.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_368381
import Mathlib

open OMA.S_mo_368381

theorem OMA.solution : type_of% @OMA.S_mo_368381.main := by
  intro U hU
  have hfin : ∀ N : ℕ, ∀ᶠ n in (U : Filter ℕ), N < n := fun N =>
    hU (Filter.eventually_cofinite.mpr ((Set.finite_Iic N).subset (fun n hn => by simpa using hn)))
  have hε : ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in (U : Filter ℕ), (1 : ℝ) / ((n : ℝ) + 1) < r := by
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
    filter_upwards [hfin N] with n hn
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hr] at hN
    have : (N : ℝ) < n := by exact_mod_cast hn
    nlinarith
  have hω : ∀ r : ℝ, ∀ᶠ n : ℕ in (U : Filter ℕ), r < (n : ℝ) := by
    intro r
    obtain ⟨N, hN⟩ := exists_nat_gt r
    filter_upwards [hfin N] with n hn
    have : (N : ℝ) < n := by exact_mod_cast hn
    linarith
  have hε' : (0 : Filter.Germ (U : Filter ℕ) ℝ) < ((fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) := by
    show ((fun _ => (0:ℝ) : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) < _
    rw [Filter.Germ.coe_lt]
    exact Filter.Eventually.of_forall (fun n => by positivity)
  obtain ⟨E, hE⟩ : ∃ E : ℝ →+* Filter.Germ (U : Filter ℕ) ℝ,
      ∀ r, E r = ((fun _ => r : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) :=
    ⟨(Filter.Germ.coeRingHom (U : Filter ℕ)).comp (Pi.constRingHom ℕ ℝ), fun r => rfl⟩
  have hεr : ∀ r : ℝ, 0 < r → ((fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) < E r := by
    intro r hr
    rw [hE, Filter.Germ.coe_lt]
    exact hε r hr
  have hωlt : ∀ r : ℝ, E r < ((fun n : ℕ => (n : ℝ) : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ) := by
    intro r
    rw [hE, Filter.Germ.coe_lt]
    exact hω r
  refine ⟨E, ?_, ?_, ⟨_, hε', hεr⟩, ⟨_, hωlt⟩⟩
  · intro a b hab
    rw [hE, hE, Filter.Germ.coe_lt]
    exact Filter.Eventually.of_forall (fun _ => hab)
  · intro hs
    obtain ⟨r, hr⟩ := hs ((fun n : ℕ => (n : ℝ) : ℕ → ℝ) : Filter.Germ (U : Filter ℕ) ℝ)
    have := hωlt r
    rw [hr] at this
    exact lt_irrefl _ this
