import OMAStatements.S_mo_92030
import Mathlib

-- Problem: mo-92030
-- Upstream: https://mathoverflow.net/questions/92030
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_92030

open scoped BigOperators
open OMA.S_mo_92030

variable {K L I H A : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [Ring A] [Algebra K A]

theorem coeff_zero (b : Module.Basis I K L) (d : H → LieDerivation K L L)
    (weight : I ↪ (H → K)) (hd : ∀ h i, d h (b i) = weight i h • b i)
    (i j k : I) (hk : weight k ≠ weight i + weight j) :
    b.repr ⁅b i, b j⁆ k = 0 := by
  classical
  by_contra hn
  apply hk
  funext h
  have coord_d : (b.coord k).comp (d h).toLinearMap = weight k h • b.coord k := by
    apply b.ext
    intro l
    change b.coord k (d h (b l)) = weight k h * b.coord k (b l)
    rw [hd, map_smul]
    by_cases hl : l = k
    · subst l
      rfl
    · simp [Module.Basis.coord_apply, hl]
  have eigen : d h ⁅b i, b j⁆ = (weight i h + weight j h) • ⁅b i, b j⁆ := by
    rw [LieDerivation.apply_lie_eq_add, hd h i, hd h j, lie_smul, smul_lie, add_smul, add_comm]
  have hc := LinearMap.congr_fun coord_d ⁅b i, b j⁆
  change b.coord k (d h ⁅b i, b j⁆) = weight k h * b.coord k ⁅b i, b j⁆ at hc
  rw [eigen, map_smul] at hc
  change (weight i h + weight j h) * b.repr ⁅b i, b j⁆ k =
    weight k h * b.repr ⁅b i, b j⁆ k at hc
  exact (mul_right_cancel₀ hn hc).symm

variable [Fintype I]

theorem rootBracket_eq_sum (b : Module.Basis I K L) (d : H → LieDerivation K L L)
    (weight : I ↪ (H → K)) (hd : ∀ h i, d h (b i) = weight i h • b i)
    (x : I → ℕ → A) (i j : I) :
    rootBracket b weight x i j = ∑ k, b.repr ⁅b i, b j⁆ k • x k 1 := by
  classical
  unfold rootBracket
  split
  next h =>
    symm
    apply Finset.sum_eq_single h.choose
    · intro k _ hne
      rw [coeff_zero b d weight hd i j k, zero_smul]
      intro hk
      exact hne (weight.injective (hk.trans h.choose_spec.symm))
    · simp
  next h =>
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [coeff_zero b d weight hd i j k, zero_smul]
    exact fun hk => h ⟨k, hk⟩

theorem dividedPower_one (z : A) : dividedPower (K := K) z 1 = z := by
  simp [dividedPower]

theorem map_dividedPower {B : Type*} [Ring B] [Algebra K B]
    (f : A →ₐ[K] B) (z : A) (n : ℕ) :
    f (dividedPower (K := K) z n) = dividedPower (K := K) (f z) n := by
  simp [dividedPower]

theorem relations_iff (b : Module.Basis I K L) (d : H → LieDerivation K L L)
    (weight : I ↪ (H → K)) (hd : ∀ h i, d h (b i) = weight i h • b i)
    (x : I → ℕ → A) : RootRelations b weight x ↔ Relations b x := by
  unfold RootRelations Relations
  simp only [rootBracket_eq_sum b d weight hd]

theorem map_repr_sum {B : Type*} [AddCommMonoid B] [Module K B]
    (b : Module.Basis I K L) (g : L →ₗ[K] B) (z : L) :
    g z = ∑ k, b.repr z k • g (b k) := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [map_sum, map_smul]

local instance (priority := 100) {B : Type*} [Ring B] : LieRing B :=
  LieRing.ofAssociativeRing

noncomputable def lieMap (b : Module.Basis I K L) (x : I → ℕ → A) (hx : Relations b x) :
    L →ₗ⁅K⁆ A := by
  let g : L →ₗ[K] A := b.constr K (fun i => x i 1)
  have hg (i : I) : g (b i) = x i 1 := b.constr_basis K _ i
  have hl (i j : I) : g ⁅b i, b j⁆ = ⁅g (b i), g (b j)⁆ := by
    rw [map_repr_sum b g ⁅b i, b j⁆]
    simp only [hg, LieRing.of_associative_ring_bracket, hx.2]
  refine { g with map_lie' := ?_ }
  intro u v
  change g ⁅u, v⁆ = ⁅g u, g v⁆
  rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [sum_lie_sum, smul_lie, lie_smul, map_sum, map_smul, hl]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [LieAlgebra.lie_smul]
  exact smul_comm _ _ _

theorem canonical_relations (b : Module.Basis I K L) :
    Relations b (fun i => dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i))) := by
  let g := UniversalEnvelopingAlgebra.ι K (L := L)
  constructor
  · intro i n
    simp only [dividedPower_one]
  · intro i j
    simp only [dividedPower_one]
    change ⁅g (b i), g (b j)⁆ = ∑ k, b.repr ⁅b i, b j⁆ k • g (b k)
    rw [← g.map_lie]
    exact map_repr_sum b g.toLinearMap _

theorem relations_iff_lift (b : Module.Basis I K L) (x : I → ℕ → A) :
    Relations b x ↔
      ∃! f : UniversalEnvelopingAlgebra K L →ₐ[K] A,
        ∀ i n, f (dividedPower (K := K) (UniversalEnvelopingAlgebra.ι K (b i)) n) = x i n := by
  let ι := UniversalEnvelopingAlgebra.ι K (L := L)
  constructor
  · intro hx
    let g := lieMap b x hx
    have hg (i : I) : g (b i) = x i 1 := by
      change (b.constr K (fun j => x j 1)) (b i) = x i 1
      exact b.constr_basis K _ i
    refine ⟨UniversalEnvelopingAlgebra.lift K g, ?_, ?_⟩
    · intro i n
      simp only [map_dividedPower, UniversalEnvelopingAlgebra.lift_ι_apply, hg, hx.1 i n]
    · intro f hf
      apply (UniversalEnvelopingAlgebra.lift_unique K g f).mp
      have hlin : f.toLinearMap.comp ι.toLinearMap = g.toLinearMap := by
        apply b.ext
        intro i
        change f (ι (b i)) = g (b i)
        rw [hg]
        simpa only [dividedPower_one] using hf i 1
      funext z
      exact LinearMap.congr_fun hlin z
  · rintro ⟨f, hf, _⟩
    have hf1 (i : I) : f (UniversalEnvelopingAlgebra.ι K (b i)) = x i 1 := by
      simpa only [dividedPower_one] using hf i 1
    constructor
    · intro i n
      rw [← hf i n, map_dividedPower, hf1]
    · intro i j
      have hc := congrArg f ((canonical_relations b).2 i j)
      simpa only [dividedPower_one, map_sub, map_mul, map_sum, map_smul, hf1] using hc

end OMA.Aux_mo_92030

theorem OMA.solution : type_of% @OMA.S_mo_92030.main := by
  intro K L I H _ _ _ _ _ b d weight hd
  constructor
  · exact (OMA.Aux_mo_92030.relations_iff b d weight hd _).mpr
      (OMA.Aux_mo_92030.canonical_relations b)
  · intro A _ _ x
    exact (OMA.Aux_mo_92030.relations_iff b d weight hd x).trans
      (OMA.Aux_mo_92030.relations_iff_lift b x)
