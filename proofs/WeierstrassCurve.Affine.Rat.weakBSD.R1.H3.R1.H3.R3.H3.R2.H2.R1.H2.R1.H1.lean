import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1_H2_R1
import Mathlib

/-!
# Normalized dyadic torsion growth forces a power-of-two base

Let `K n = G[2^n]` and `I n = 2^n • G[2^(n+1)]` for an abelian group `G`. If
`Nat.card (K n) / l^n` converges to a positive real `c`, then:

* every `K n` is finite (the ratios are eventually positive, and `K n ≤ K (n + m)`);
* `Nat.card (K (n+1)) = Nat.card (I n) * Nat.card (K n)` by the first isomorphism theorem
  for `2^n : K (n+1) → G`, whose kernel is `K n`;
* `I (n+1) ≤ I n`, so the sizes `Nat.card (I n)` are antitone and hence eventually equal
  to some `m`;
* for large `n` the normalized counts satisfy `f (n+1) = (m / l) * f n`, so passing to the
  limit gives `c = (m / l) * c`, hence `m = l`;
* `I n` is killed by `2`, so it is a finite `ZMod 2`-vector space and `m = 2 ^ r`.
-/

open Filter
open scoped Topology

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R2_H2_R1_H2_R1.H1 := by
  intro G _ l c hl hc K I hlim
  classical
  have memK : ∀ (n : ℕ) (x : G), x ∈ K n ↔ 2 ^ n • x = 0 := fun n x => by
    simp [K]
  have Kmono : ∀ n m : ℕ, n ≤ m → K n ≤ K m := by
    intro n m hnm x hx
    rw [memK] at hx ⊢
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm, ← smul_smul, hx, smul_zero]
  -- eventually positive ratios
  have hpos : ∀ᶠ n in atTop, (0 : ℝ) < (Nat.card (K n) : ℝ) / (l : ℝ) ^ n :=
    hlim.eventually_const_lt hc
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hpos
  have finK : ∀ n, Finite (K n) := by
    intro n
    have h1 := hN0 (n + N0) (by omega)
    have h2 : Nat.card (K (n + N0)) ≠ 0 := by
      intro h
      rw [h] at h1
      simp at h1
    have := Nat.finite_of_card_ne_zero h2
    exact Finite.of_injective _ (AddSubgroup.inclusion_injective (Kmono n (n + N0) (by omega)))
  -- the cardinality recursion
  have cardrel : ∀ n, Nat.card (K (n + 1)) = Nat.card (I n) * Nat.card (K n) := by
    intro n
    let φ : K (n + 1) →+ G := (nsmulAddMonoidHom (α := G) (2 ^ n)).comp (K (n + 1)).subtype
    have hker : φ.ker = (K n).addSubgroupOf (K (n + 1)) := by
      ext x
      simp [φ, AddSubgroup.mem_addSubgroupOf, memK]
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, hker,
      Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (Kmono n (n + 1) (by omega))).toEquiv]
  have Imono : ∀ n, I (n + 1) ≤ I n := by
    intro n y hy
    obtain ⟨⟨x, hx⟩, rfl⟩ := AddMonoidHom.mem_range.1 hy
    refine AddMonoidHom.mem_range.2 ⟨⟨2 • x, ?_⟩, ?_⟩
    · rw [memK] at hx ⊢
      rw [smul_smul, ← pow_succ]
      exact hx
    · simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
        nsmulAddMonoidHom_apply]
      rw [smul_smul, ← pow_succ]
  have Itwo : ∀ n, ∀ y ∈ I n, 2 • y = 0 := by
    intro n y hy
    obtain ⟨⟨x, hx⟩, rfl⟩ := AddMonoidHom.mem_range.1 hy
    rw [memK] at hx
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype,
      nsmulAddMonoidHom_apply]
    rw [smul_smul, ← pow_succ']
    exact hx
  have finI : ∀ n, Finite (I n) := by
    intro n
    have hle : I n ≤ K 1 := fun y hy => (memK 1 y).2 (by simpa using Itwo n y hy)
    have := finK 1
    exact Finite.of_injective _ (AddSubgroup.inclusion_injective hle)
  -- the image sizes are antitone, hence eventually constant
  have anti : Antitone (fun n => Nat.card (I n)) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have := finI n
    exact AddSubgroup.card_le_of_le (Imono n)
  have hP : ∃ k, ∃ n, Nat.card (I n) = k := ⟨_, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hP
  have hconst : ∀ n ≥ N, Nat.card (I n) = Nat.find hP := by
    intro n hn
    refine le_antisymm ?_ (Nat.find_min' hP ⟨n, rfl⟩)
    rw [← hN]
    exact anti hn
  -- compare consecutive normalized counts
  set f : ℕ → ℝ := fun n => (Nat.card (K n) : ℝ) / (l : ℝ) ^ n with hf
  have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hrec : ∀ n ≥ N, f (n + 1) = ((Nat.find hP : ℝ) / l) * f n := by
    intro n hn
    simp only [hf]
    rw [cardrel n, hconst n hn]
    push_cast
    field_simp
    ring
  have t1 : Tendsto (fun n => f (n + 1)) atTop (𝓝 c) := (tendsto_add_atTop_iff_nat 1).2 hlim
  have t2 : Tendsto (fun n => f (n + 1)) atTop (𝓝 (((Nat.find hP : ℝ) / l) * c)) := by
    refine (hlim.const_mul ((Nat.find hP : ℝ) / l)).congr' ?_
    exact eventually_atTop.2 ⟨N, fun n hn => (hrec n hn).symm⟩
  have heq := tendsto_nhds_unique t1 t2
  have hkl : (Nat.find hP : ℝ) = l := by
    have : (Nat.find hP : ℝ) / l = 1 := by
      have h3 : ((Nat.find hP : ℝ) / l - 1) * c = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · linarith
      · exact absurd h hc.ne'
    field_simp at this
    linarith
  have hkl' : Nat.find hP = l := by exact_mod_cast hkl
  -- the stable image is an elementary abelian 2-group
  have := finI N
  let _ : Module (ZMod 2) (I N) := AddCommGroup.zmodModule (n := 2) (fun y => by
    apply Subtype.ext
    simpa using Itwo N y y.2)
  have : Module.Finite (ZMod 2) (I N) := Module.Finite.of_finite
  have hcard : Nat.card (I N) = 2 ^ Module.finrank (ZMod 2) (I N) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  refine ⟨Module.finrank (ZMod 2) (I N), N, ?_, finK, fun n hn => (hconst n hn).trans hkl'⟩
  rw [← hkl', ← hN, hcard]
