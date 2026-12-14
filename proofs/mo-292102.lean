import OMAStatements.S_mo_292102
import Mathlib
open OMA.S_mo_292102 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_292102.main := by
  classical
  intro c hc
  by_contra! h
  have step (a : I) (b : Bool) : ∃ p : I × I, a ≤ p.1 ∧ p.1 < p.2 ∧ c p ≠ b :=
    let ⟨x,y,hx,hy,hh⟩ := h a b; ⟨(x,y),hx,hy,hh⟩
  choose f hf using step
  let a : I := ⟨Ordinal.omega0, Ordinal.omega0_lt_omega_one⟩
  let p : ℕ → I × I := Nat.rec (f a true) (fun _ q => f q.2 (c q))
  have h1 (n : ℕ) : (p n).1 < (p n).2 := by cases n <;> exact (hf _ _).2.1
  have h2 (n : ℕ) : (p n).2 ≤ (p (n+1)).1 := (hf _ _).1
  have h3 (n : ℕ) : c (p (n+1)) ≠ c (p n) := (hf _ _).2.2
  let g (n : ℕ) := (p n).2.val
  have hm : Monotone g := monotone_nat_of_le_succ fun n => (h2 n).trans (h1 (n+1)).le
  let z : I := ⟨⨆ n, g n, Ordinal.iSup_lt_omega_one (fun n => (p n).2.property)⟩
  have ht := tendsto_atTop_ciSup hm (Ordinal.bddAbove_range g)
  have ht1 : Tendsto (fun n => (p n).1) atTop (𝓝 z) := tendsto_subtype_rng.2 <| (tendsto_add_atTop_iff_nat 1).1 <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le ht ((tendsto_add_atTop_iff_nat 1).mpr ht) h2 (fun n => (h1 (n+1)).le)
  have hh : Tendsto (fun n => c (p n)) atTop (𝓝 (c (z,z))) := (hc.tendsto _).comp (ht1.prodMk_nhds (tendsto_subtype_rng.2 ht))
  have he : ∀ᶠ n in atTop, c (p n) = c (z,z) := hh.eventually (p := (· = c (z,z))) (by simp)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  exact h3 N ((hN _ (Nat.le_succ _)).trans (hN _ le_rfl).symm)
