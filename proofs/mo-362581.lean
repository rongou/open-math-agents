import OMAStatements.S_mo_362581
import Mathlib

open OMA.S_mo_362581

theorem OMA.solution : type_of% @OMA.S_mo_362581.main := by
  intro g hg b Q hs hp hi ε hε
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro p ⟨m,n,rfl⟩ q ⟨u,v,rfl⟩
    obtain ⟨a,ha⟩ := hi m v
    obtain ⟨c,hc⟩ := hi u n
    refine ⟨a-c, ?_⟩
    simp only [riemann, map_smul, smul_eq_mul, ha, hc, Int.cast_sub]
    apply (div_eq_iff hε.ne').2
    ring
  · intro p q
    simp only [riemann, rot, map_neg, LinearMap.neg_apply]
    rw [hs p.2 q.1, hs q.2 p.1]
    ring
  · intro p h
    have nn (x : V g) : 0 ≤ Q x x := by
      by_cases hx : x = 0
      · simp [hx]
      · exact (hp x hx).le
    apply div_pos _ hε
    simp only [rot, map_neg, LinearMap.neg_apply, sub_neg_eq_add]
    by_cases h1 : p.1 = 0
    · have h2 : p.2 ≠ 0 := fun hz => h (Prod.ext h1 hz)
      linarith [hp _ h2, nn p.1]
    · linarith [hp _ h1, nn p.2]
  · intro p q r
    constructor
    · rintro ⟨l, ⟨m,n,rfl⟩, h⟩
      exact ⟨m, (le_max_left _ _).trans h⟩
    · rintro ⟨m,hm⟩
      let n : Fin g → ℤ := fun i => ⌊(p.2 i - q.2 i) / ε⌋
      refine ⟨_, ⟨m,n,rfl⟩, max_le (hm.trans (le_max_left _ _)) ?_⟩
      apply le_trans _ (le_max_right r ε)
      apply (pi_norm_le_iff_of_nonneg hε.le).2
      intro i
      change |p.2 i - q.2 i - ε * (n i : ℝ)| ≤ ε
      have h₁ := Int.floor_le ((p.2 i - q.2 i) / ε)
      have h₂ := Int.lt_floor_add_one ((p.2 i - q.2 i) / ε)
      change (n i : ℝ) ≤ _ at h₁
      change _ < (n i : ℝ) + 1 at h₂
      have hl := (le_div_iff₀ hε).mp h₁
      have hu := (div_lt_iff₀ hε).mp h₂
      apply abs_le.mpr
      constructor <;> linarith only [hl, hu, hε]
