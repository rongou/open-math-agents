import OMAStatements.S_mo_34023
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Proof of MO 34023: Spectral Sequence for Reduced Homology

We prove `OMA.S_mo_34023.main` by:
1. Constructing the tensor product augmented chain complex `tensorComplex C D` on
   `TensorIdx dC dD` via bilinear elementary tensors `tensorVec` and the Koszul sign rule.
2. Extracting a strong deformation retract `(p, h)` on any finite-dimensional chain complex
   over `ℚ` (`d h + h d = id - p`, `p² = p`, `d p = 0`, `p d = 0`, `finrank (range p) = betti`),
   and forming the tensor retract `(pC ⊗ pD, hC ⊗ id + pC ⊗_signed hD)` on `tensorComplex C D`.
3. Deducing the unreduced Künneth formula `betti T n = ∑_{p+q=n} betti C p * betti D q`,
   the exact reduced correction `redBetti T n = redBetti C n + redBetti D n + naiveRedSerreDim C D n`,
   the exact convergence criterion, and the path-connected reduced Serre page formula.
4. Computing the homology of the concrete simplicial models `pointComplex` (`Δ⁰`) and
   `circleComplex` (`∂Δ² ≃ S¹`) to obtain both explicit counterexamples.
-/

namespace OMA.P_mo_34023

open OMA.S_mo_34023

/-! ### Section 1: Elementary Betti / Reduced Betti Relations -/

private lemma boundaries_le_cycles {idx : ℕ → Type} (C : AugChainComplex idx) (n : ℕ) :
    boundaries C n ≤ cycles C n := by
  cases n with
  | zero => exact le_top
  | succ k =>
    rintro y ⟨x, rfl⟩
    change C.d k (C.d (k + 1) x) = 0
    have h := LinearMap.congr_fun (C.d_comp_d k) x
    simpa [LinearMap.comp_apply] using h

private lemma boundaries_le_redCycles {idx : ℕ → Type} (C : AugChainComplex idx) (n : ℕ) :
    boundaries C n ≤ redCycles C n := by
  cases n with
  | zero =>
    rintro y ⟨x, rfl⟩
    change C.aug (C.d 0 x) = 0
    have h := LinearMap.congr_fun C.aug_comp_d x
    simpa [LinearMap.comp_apply] using h
  | succ k =>
    exact boundaries_le_cycles C (k + 1)

private lemma redBetti_zero_add_one {idx : ℕ → Type} [Fintype (idx 0)]
    (C : AugChainComplex idx) :
    redBetti C 0 + 1 = betti C 0 := by
  have hrange : LinearMap.range C.aug = ⊤ := LinearMap.range_eq_top.mpr C.aug_surj
  have hfr_range : Module.finrank ℚ (LinearMap.range C.aug) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker C.aug
  rw [hfr_range] at hrn
  have hcyc : Module.finrank ℚ (cycles C 0) = Module.finrank ℚ (idx 0 → ℚ) := by
    rw [cycles, finrank_top]
  have hle : Module.finrank ℚ (boundaries C 0) ≤ Module.finrank ℚ (LinearMap.ker C.aug) :=
    Submodule.finrank_mono (boundaries_le_redCycles C 0)
  change Module.finrank ℚ (LinearMap.ker C.aug) - Module.finrank ℚ (boundaries C 0) + 1 =
    Module.finrank ℚ (cycles C 0) - Module.finrank ℚ (boundaries C 0)
  rw [hcyc, ← hrn]
  omega

private lemma redBetti_succ {idx : ℕ → Type} (C : AugChainComplex idx) (n : ℕ) :
    redBetti C (n + 1) = betti C (n + 1) := rfl

/-! ### Section 2: Elementary Tensors and `tensorComplex` -/

private def tensorVec {dC dD : ℕ → ℕ} {n : ℕ} (p q : ℕ) (hpq : p + q = n)
    (u : Fin (dC p) → ℚ) (v : Fin (dD q) → ℚ) : TensorIdx dC dD n → ℚ :=
  fun s =>
    if h : s.1.val = p then
      u (s.2.1.cast (congrArg dC h)) * v (s.2.2.cast (congrArg dD (by omega)))
    else 0

private lemma tensorVec_apply_eq {dC dD : ℕ → ℕ} {n p q : ℕ} (hpq : p + q = n)
    (u : Fin (dC p) → ℚ) (v : Fin (dD q) → ℚ)
    (i : Fin (dC p)) (j : Fin (dD q)) :
    tensorVec p q hpq u v ⟨⟨p, by omega⟩, (i, j.cast (congrArg dD (by dsimp; omega)))⟩ = u i * v j := by
  simp [tensorVec]

private lemma tensorVec_apply_ne {dC dD : ℕ → ℕ} {n p q : ℕ} (hpq : p + q = n)
    (u : Fin (dC p) → ℚ) (v : Fin (dD q) → ℚ)
    (s : TensorIdx dC dD n) (hne : s.1.val ≠ p) :
    tensorVec p q hpq u v s = 0 := by
  simp [tensorVec, hne]

private lemma tensorVec_add_left {dC dD : ℕ → ℕ} {n p q : ℕ} (hpq : p + q = n)
    (u₁ u₂ : Fin (dC p) → ℚ) (v : Fin (dD q) → ℚ) :
    tensorVec p q hpq (u₁ + u₂) v = tensorVec p q hpq u₁ v + tensorVec p q hpq u₂ v := by
  ext s
  by_cases h : s.1.val = p
  · simp [tensorVec, h, add_mul]
  · simp [tensorVec, h]

private lemma tensorVec_add_right {dC dD : ℕ → ℕ} {n p q : ℕ} (hpq : p + q = n)
    (u : Fin (dC p) → ℚ) (v₁ v₂ : Fin (dD q) → ℚ) :
    tensorVec p q hpq u (v₁ + v₂) = tensorVec p q hpq u v₁ + tensorVec p q hpq u v₂ := by
  ext s
  by_cases h : s.1.val = p
  · simp [tensorVec, h, mul_add]
  · simp [tensorVec, h]

private lemma tensorVec_smul_left {dC dD : ℕ → ℕ} {n p q : ℕ} (hpq : p + q = n)
    (c : ℚ) (u : Fin (dC p) → ℚ) (v : Fin (dD q) → ℚ) :
    tensorVec p q hpq (c • u) v = c • tensorVec p q hpq u v := by
  ext s
  by_cases h : s.1.val = p
  · simp [tensorVec, h, mul_assoc]
  · simp [tensorVec, h]

private lemma tensorVec_smul_right {dC dD : ℕ → ℕ} {n p q : ℕ} (hpq : p + q = n)
    (c : ℚ) (u : Fin (dC p) → ℚ) (v : Fin (dD q) → ℚ) :
    tensorVec p q hpq u (c • v) = c • tensorVec p q hpq u v := by
  ext s
  by_cases h : s.1.val = p
  · simp [tensorVec, h]; ring
  · simp [tensorVec, h]

private lemma tensorVec_zero_left {dC dD : ℕ → ℕ} {n p q : ℕ} (hpq : p + q = n)
    (v : Fin (dD q) → ℚ) :
    tensorVec p q hpq (0 : Fin (dC p) → ℚ) v = 0 := by
  ext s
  by_cases h : s.1.val = p <;> simp [tensorVec, h]

private lemma tensorVec_zero_right {dC dD : ℕ → ℕ} {n p q : ℕ} (hpq : p + q = n)
    (u : Fin (dC p) → ℚ) :
    tensorVec p q hpq u (0 : Fin (dD q) → ℚ) = 0 := by
  ext s
  by_cases h : s.1.val = p <;> simp [tensorVec, h]


private lemma tensorVec_sum_left {dC dD : ℕ → ℕ} {n p q : ℕ} (hpq : p + q = n)
    {ι : Type*} (s : Finset ι) (f : ι → Fin (dC p) → ℚ) (v : Fin (dD q) → ℚ) :
    tensorVec p q hpq (∑ a ∈ s, f a) v = ∑ a ∈ s, tensorVec p q hpq (f a) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorVec_zero_left]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, tensorVec_add_left, ih]

private lemma tensorVec_sum_right {dC dD : ℕ → ℕ} {n p q : ℕ} (hpq : p + q = n)
    {ι : Type*} (s : Finset ι) (u : Fin (dC p) → ℚ) (g : ι → Fin (dD q) → ℚ) :
    tensorVec p q hpq u (∑ b ∈ s, g b) = ∑ b ∈ s, tensorVec p q hpq u (g b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tensorVec_zero_right]
  | insert b t hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, tensorVec_add_right, ih]

private lemma single_eq_tensorVec {dC dD : ℕ → ℕ} {n : ℕ}
    (s : TensorIdx dC dD n) :
    (Pi.single s (1 : ℚ) : TensorIdx dC dD n → ℚ) =
      tensorVec s.1.val (n - s.1.val) (by omega)
        (Pi.single s.2.1 1) (Pi.single s.2.2 1) := by
  rcases s with ⟨⟨p, hp⟩, i, j⟩
  ext ⟨⟨p', hp'⟩, i', j'⟩
  by_cases hp_eq : p' = p
  · subst hp_eq
    by_cases hi : i' = i
    · subst hi
      by_cases hj : j' = j
      · subst hj; simp [tensorVec]
      · simp [tensorVec, hj]
    · simp [tensorVec, Pi.single_apply, hi]
  · simp [tensorVec, hp_eq]

private lemma linearMap_apply_eq_sum_single {m k : ℕ}
    (f : (Fin m → ℚ) →ₗ[ℚ] (Fin k → ℚ)) (u : Fin m → ℚ) (i : Fin k) :
    f u i = ∑ a : Fin m, u a * f (Pi.single a 1) i := by
  have hu : u = ∑ a : Fin m, u a • Pi.single a (1 : ℚ) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  simp [map_sum, map_smul, Finset.sum_apply]

private lemma linearMap_rat_apply_eq_sum_single {m : ℕ}
    (f : (Fin m → ℚ) →ₗ[ℚ] ℚ) (u : Fin m → ℚ) :
    f u = ∑ a : Fin m, u a * f (Pi.single a 1) := by
  have hu : u = ∑ a : Fin m, u a • Pi.single a (1 : ℚ) := by
    ext b
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  simp [map_sum, map_smul]

private lemma linearMap_ext_tensorVec {dC dD : ℕ → ℕ} {n : ℕ} {W : Type}
    [AddCommGroup W] [Module ℚ W]
    (F G : (TensorIdx dC dD n → ℚ) →ₗ[ℚ] W)
    (h : ∀ (p q : ℕ) (hpq : p + q = n) (u : Fin (dC p) → ℚ) (v : Fin (dD q) → ℚ),
      F (tensorVec p q hpq u v) = G (tensorVec p q hpq u v)) :
    F = G := by
  apply LinearMap.ext
  intro x
  have hx : x = ∑ s : TensorIdx dC dD n, x s • Pi.single s (1 : ℚ) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, map_smul, single_eq_tensorVec s, h]

private lemma tensorDiffMap_tensorVec_zero_left {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n)))
    {n q : ℕ} (hq : 0 + (q + 1) = n + 1)
    (u : Fin (dC 0) → ℚ) (v : Fin (dD (q + 1)) → ℚ) :
    tensorDiffMap C D n (tensorVec 0 (q + 1) hq u v) =
      tensorVec 0 q (by omega) u (D.d q v) := by
  ext ⟨⟨p, hp⟩, i, j⟩
  have h1 : ∀ a : Fin (dC (p + 1)),
      tensorVec 0 (q + 1) hq u v
        ⟨⟨p + 1, by omega⟩, (a, j.cast (congrArg dD (by dsimp; omega)))⟩ = 0 := by
    intro a
    exact tensorVec_apply_ne hq u v _ (by simp)
  simp only [tensorDiffMap, LinearMap.coe_mk, AddHom.coe_mk, h1, zero_mul, Finset.sum_const_zero,
    zero_add]
  by_cases hp0 : p = 0
  · subst hp0
    have hqn : q = n := by omega
    subst hqn
    simp only [Nat.sub_zero, pow_zero, one_mul, tensorVec, ↓reduceDIte, Fin.cast_refl, id_eq]
    rw [linearMap_apply_eq_sum_single (D.d q) v j, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp [mul_assoc]
  · have h2 : ∀ b : Fin (dD (n - p + 1)),
        tensorVec 0 (q + 1) hq u v
          ⟨⟨p, by omega⟩, (i, b.cast (congrArg dD (by dsimp; omega)))⟩ = 0 := by
      intro b
      exact tensorVec_apply_ne hq u v _ (by simpa using hp0)
    simp [tensorVec, hp0]

private lemma tensorDiffMap_tensorVec_zero_right {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n)))
    {n p : ℕ} (hp : (p + 1) + 0 = n + 1)
    (u : Fin (dC (p + 1)) → ℚ) (v : Fin (dD 0) → ℚ) :
    tensorDiffMap C D n (tensorVec (p + 1) 0 hp u v) =
      tensorVec p 0 (by omega) (C.d p u) v := by
  ext ⟨⟨p', hp'⟩, i, j⟩
  have h2 : ∀ b : Fin (dD (n - p' + 1)),
      tensorVec (p + 1) 0 hp u v
        ⟨⟨p', by omega⟩, (i, b.cast (congrArg dD (by dsimp; omega)))⟩ = 0 := by
    intro b
    exact tensorVec_apply_ne hp u v _ (by dsimp; omega)
  simp only [tensorDiffMap, LinearMap.coe_mk, AddHom.coe_mk, h2, zero_mul, Finset.sum_const_zero,
    mul_zero, add_zero]
  by_cases hpeq : p' = p
  · rcases hpeq with rfl
    have hpn : p' = n := by omega
    rcases hpn with rfl
    simp only [tensorVec, ↓reduceDIte, Fin.cast_refl, id_eq]
    rw [linearMap_apply_eq_sum_single (C.d p') u i, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Fin.cast_cast]
    ring
  · have h1 : ∀ a : Fin (dC (p' + 1)),
        tensorVec (p + 1) 0 hp u v
          ⟨⟨p' + 1, by omega⟩, (a, j.cast (congrArg dD (by dsimp; omega)))⟩ = 0 := by
      intro a
      exact tensorVec_apply_ne hp u v _ (by dsimp; omega)
    simp [tensorVec, hpeq]

private lemma tensorDiffMap_tensorVec_succ_succ {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n)))
    {n p q : ℕ} (hpq : (p + 1) + (q + 1) = n + 1)
    (u : Fin (dC (p + 1)) → ℚ) (v : Fin (dD (q + 1)) → ℚ) :
    tensorDiffMap C D n (tensorVec (p + 1) (q + 1) hpq u v) =
      tensorVec p (q + 1) (by omega) (C.d p u) v +
        ((-1 : ℚ) ^ (p + 1)) • tensorVec (p + 1) q (by omega) u (D.d q v) := by
  ext ⟨⟨p', hp'⟩, i, j⟩
  simp only [tensorDiffMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases h1 : p' = p
  · rcases h1 with rfl
    have h2 : ∀ b : Fin (dD (n - p' + 1)),
        tensorVec (p' + 1) (q + 1) hpq u v
          ⟨⟨p', by omega⟩, (i, b.cast (congrArg dD (by dsimp; omega)))⟩ = 0 := by
      intro b
      exact tensorVec_apply_ne hpq u v _ (by dsimp; omega)
    simp only [h2, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
    have hne : p' ≠ p' + 1 := by omega
    simp only [tensorVec, ↓reduceDIte, hne, mul_zero, add_zero, Fin.cast_refl, id_eq]
    rw [linearMap_apply_eq_sum_single (C.d p') u i, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Fin.cast_cast]
    ring
  · by_cases h2 : p' = p + 1
    · rcases h2 with rfl
      have h1' : ∀ a : Fin (dC (p + 1 + 1)),
          tensorVec (p + 1) (q + 1) hpq u v
            ⟨⟨p + 1 + 1, by omega⟩, (a, j.cast (congrArg dD (by dsimp; omega)))⟩ = 0 := by
        intro a
        exact tensorVec_apply_ne hpq u v _ (by dsimp; omega)
      simp only [h1', zero_mul, Finset.sum_const_zero, zero_add]
      have hne : p + 1 ≠ p := by omega
      simp only [tensorVec, ↓reduceDIte, hne, zero_add, Fin.cast_refl, id_eq]
      have hq : q = n - (p + 1) := by omega
      subst hq
      simp only [Fin.cast_cast, Fin.cast_refl, id_eq]
      rw [linearMap_apply_eq_sum_single (D.d (n - (p + 1))) v j, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    · simp [tensorVec, h1, h2]

private lemma tensorDiffMap_comp {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n))) (n : ℕ) :
    (tensorDiffMap C D n).comp (tensorDiffMap C D (n + 1)) = 0 := by
  apply linearMap_ext_tensorVec
  intro p q hpq u v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  have hC : ∀ k x, C.d k (C.d (k + 1) x) = 0 := fun k x => by
    have := LinearMap.congr_fun (C.d_comp_d k) x
    simpa [LinearMap.comp_apply] using this
  have hD : ∀ k y, D.d k (D.d (k + 1) y) = 0 := fun k y => by
    have := LinearMap.congr_fun (D.d_comp_d k) y
    simpa [LinearMap.comp_apply] using this
  match p, q with
  | 0, 0 => omega
  | 0, 1 => omega
  | 1, 0 => omega
  | 0, q + 2 =>
    rw [tensorDiffMap_tensorVec_zero_left C D hpq u v,
      tensorDiffMap_tensorVec_zero_left C D (by omega) u (D.d (q + 1) v),
      hD q v, tensorVec_zero_right]
  | p + 2, 0 =>
    rw [tensorDiffMap_tensorVec_zero_right C D hpq u v,
      tensorDiffMap_tensorVec_zero_right C D (by omega) (C.d (p + 1) u) v,
      hC p u, tensorVec_zero_left]
  | 1, 1 =>
    rw [tensorDiffMap_tensorVec_succ_succ C D hpq u v, map_add, map_smul,
      tensorDiffMap_tensorVec_zero_left C D (by omega),
      tensorDiffMap_tensorVec_zero_right C D (by omega)]
    simp [pow_one]
  | 1, q + 2 =>
    rw [tensorDiffMap_tensorVec_succ_succ C D hpq u v, map_add, map_smul,
      tensorDiffMap_tensorVec_zero_left C D (by omega),
      tensorDiffMap_tensorVec_succ_succ C D (by omega),
      hD q v, tensorVec_zero_right, smul_zero, add_zero]
    simp [pow_one]
  | p + 2, 1 =>
    rw [tensorDiffMap_tensorVec_succ_succ C D hpq u v, map_add, map_smul,
      tensorDiffMap_tensorVec_succ_succ C D (by omega),
      tensorDiffMap_tensorVec_zero_right C D (by omega),
      hC p u, tensorVec_zero_left, zero_add]
    ext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [pow_succ]
    ring
  | p + 2, q + 2 =>
    rw [tensorDiffMap_tensorVec_succ_succ C D hpq u v, map_add, map_smul,
      tensorDiffMap_tensorVec_succ_succ C D (by omega),
      tensorDiffMap_tensorVec_succ_succ C D (by omega),
      hC p u, hD q v, tensorVec_zero_left, tensorVec_zero_right, zero_add, smul_zero, add_zero]
    ext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [pow_succ]
    ring

private lemma tensorAugMap_tensorVec {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n)))
    (u : Fin (dC 0) → ℚ) (v : Fin (dD 0) → ℚ) :
    tensorAugMap C D (tensorVec 0 0 rfl u v) = C.aug u * D.aug v := by
  simp only [tensorAugMap, LinearMap.coe_mk, AddHom.coe_mk, tensorVec, ↓reduceDIte, Fin.cast_refl, id_eq]
  rw [linearMap_rat_apply_eq_sum_single C.aug u, linearMap_rat_apply_eq_sum_single D.aug v,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma tensorAugMap_comp {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n))) :
    (tensorAugMap C D).comp (tensorDiffMap C D 0) = 0 := by
  apply linearMap_ext_tensorVec
  intro p q hpq u v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  match p, q with
  | 0, 1 =>
    rw [tensorDiffMap_tensorVec_zero_left C D hpq u v, tensorAugMap_tensorVec]
    have hD : D.aug (D.d 0 v) = 0 := by
      have := LinearMap.congr_fun D.aug_comp_d v
      simpa [LinearMap.comp_apply] using this
    rw [hD, mul_zero]
  | 1, 0 =>
    rw [tensorDiffMap_tensorVec_zero_right C D hpq u v, tensorAugMap_tensorVec]
    have hC : C.aug (C.d 0 u) = 0 := by
      have := LinearMap.congr_fun C.aug_comp_d u
      simpa [LinearMap.comp_apply] using this
    rw [hC, zero_mul]
  | 0, 0 => omega
  | 0, _ + 2 => omega
  | _ + 1, _ + 1 => omega
  | _ + 2, 0 => omega

private lemma tensorAugMap_surj {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n))) :
    Function.Surjective (tensorAugMap C D) := by
  intro q
  obtain ⟨u, hu⟩ := C.aug_surj q
  obtain ⟨v, hv⟩ := D.aug_surj 1
  refine ⟨tensorVec 0 0 rfl u v, ?_⟩
  rw [tensorAugMap_tensorVec, hu, hv, mul_one]

private def tensorComplex {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n))) :
    AugChainComplex (TensorIdx dC dD) where
  d := tensorDiffMap C D
  d_comp_d := tensorDiffMap_comp C D
  aug := tensorAugMap C D
  aug_comp_d := tensorAugMap_comp C D
  aug_surj := tensorAugMap_surj C D

/-! ### Section 3: Strong Deformation Retract of a Finite-Dimensional Chain Complex -/

private structure ChainRetract {idx : ℕ → Type} (C : AugChainComplex idx) where
  p : ∀ n, (idx n → ℚ) →ₗ[ℚ] (idx n → ℚ)
  h : ∀ n, (idx n → ℚ) →ₗ[ℚ] (idx (n + 1) → ℚ)
  p_idem : ∀ n x, p n (p n x) = p n x
  d_p : ∀ n x, C.d n (p (n + 1) x) = 0
  p_d : ∀ n x, p n (C.d n x) = 0
  homotopy_zero : ∀ x, C.d 0 (h 0 x) = x - p 0 x
  homotopy_succ : ∀ n x, C.d (n + 1) (h (n + 1) x) + h n (C.d n x) = x - p (n + 1) x

private lemma finrank_range_p_eq_betti {idx : ℕ → Type} [∀ n, Fintype (idx n)]
    {C : AugChainComplex idx} (R : ChainRetract C) (n : ℕ) :
    Module.finrank ℚ (LinearMap.range (R.p n)) = betti C n := by
  have hle_cyc : LinearMap.range (R.p n) ≤ cycles C n := by
    rintro y ⟨x, rfl⟩
    cases n with
    | zero => trivial
    | succ k =>
      change C.d k (R.p (k + 1) x) = 0
      exact R.d_p k x
  have hdisj : Disjoint (boundaries C n) (LinearMap.range (R.p n)) := by
    rw [Submodule.disjoint_def]
    rintro y ⟨x, rfl⟩ ⟨z, hz⟩
    have h1 : R.p n (C.d n x) = 0 := R.p_d n x
    have h2 : R.p n (C.d n x) = R.p n (R.p n z) := congrArg (R.p n) hz.symm
    rw [R.p_idem, hz] at h2
    exact h2.symm.trans h1
  have hsup : boundaries C n ⊔ LinearMap.range (R.p n) = cycles C n := by
    apply le_antisymm (sup_le (boundaries_le_cycles C n) hle_cyc)
    intro x hx
    cases n with
    | zero =>
      have h0 : x = C.d 0 (R.h 0 x) + R.p 0 x := by
        rw [R.homotopy_zero x]
        abel
      rw [h0]
      exact Submodule.add_mem_sup ⟨R.h 0 x, rfl⟩ ⟨x, rfl⟩
    | succ k =>
      have hdx : C.d k x = 0 := hx
      have h1 : x = C.d (k + 1) (R.h (k + 1) x) + R.p (k + 1) x := by
        have := R.homotopy_succ k x
        rw [hdx, map_zero, add_zero] at this
        exact eq_add_of_sub_eq this.symm
      rw [h1]
      exact Submodule.add_mem_sup ⟨R.h (k + 1) x, rfl⟩ ⟨x, rfl⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (boundaries C n) (LinearMap.range (R.p n))
  rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at hdim
  simp only [betti]
  omega

private noncomputable def buildRetract {idx : ℕ → Type} [∀ n, Fintype (idx n)]
    (C : AugChainComplex idx) : ChainRetract C := by
  classical
  -- For each n, decompose V_n = B_n ⊕ H_n ⊕ L_n
  have hcomplH : ∀ n, ∃ H : Submodule ℚ (idx n → ℚ),
      H ≤ cycles C n ∧ Disjoint (boundaries C n) H ∧ boundaries C n ⊔ H = cycles C n := by
    intro n
    let B' : Submodule ℚ (cycles C n) := (boundaries C n).comap (cycles C n).subtype
    obtain ⟨H', hH'⟩ := Submodule.exists_isCompl B'
    refine ⟨H'.map (cycles C n).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      rintro y hyB ⟨⟨z, hzC⟩, hzH, rfl⟩
      have hzB : (⟨z, hzC⟩ : cycles C n) ∈ B' := hyB
      have hbot : (⟨z, hzC⟩ : cycles C n) ∈ B' ⊓ H' := ⟨hzB, hzH⟩
      rw [hH'.inf_eq_bot, Submodule.mem_bot] at hbot
      exact congrArg Subtype.val hbot
    · apply le_antisymm (sup_le (boundaries_le_cycles C n) (Submodule.map_subtype_le _ _))
      intro y hyC
      have hmem : (⟨y, hyC⟩ : cycles C n) ∈ B' ⊔ H' := by
        rw [hH'.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨⟨b, hbC⟩, hbB, ⟨h, hhC⟩, hhH, hsum⟩
      have heq : y = b + h := (congrArg Subtype.val hsum).symm
      rw [heq]
      exact Submodule.add_mem_sup hbB ⟨⟨h, hhC⟩, hhH, rfl⟩
  choose H hH_le hH_disj hH_sup using hcomplH
  have hcomplL : ∀ n, ∃ L : Submodule ℚ (idx n → ℚ), IsCompl (cycles C n) L :=
    fun n => Submodule.exists_isCompl (cycles C n)
  choose L hL using hcomplL
  -- Projection p_n onto H_n along B_n ⊕ L_n
  have hBL_compl : ∀ n, IsCompl (H n) (boundaries C n ⊔ L n) := by
    intro n
    constructor
    · rw [Submodule.disjoint_def]
      rintro y hyH hyBL
      rcases Submodule.mem_sup.mp hyBL with ⟨b, hb, l, hl, hbl⟩
      have hlC : l ∈ cycles C n := by
        have hyl : l = y - b := by rw [← hbl]; abel
        rw [hyl]
        exact Submodule.sub_mem _ (hH_le n hyH) (boundaries_le_cycles C n hb)
      have hl0 : l = 0 := by
        have hbot : l ∈ cycles C n ⊓ L n := ⟨hlC, hl⟩
        rw [(hL n).inf_eq_bot, Submodule.mem_bot] at hbot
        exact hbot
      rw [hl0, add_zero] at hbl
      subst hbl
      exact (Submodule.disjoint_def.mp (hH_disj n)) b hb hyH
    · rw [codisjoint_iff]
      calc
        H n ⊔ (boundaries C n ⊔ L n) = (boundaries C n ⊔ H n) ⊔ L n := by
          rw [sup_comm (H n), sup_assoc, sup_comm (L n), ← sup_assoc]
        _ = cycles C n ⊔ L n := by rw [hH_sup n]
        _ = ⊤ := (hL n).sup_eq_top
  -- Contracting homotopy h_n: inverse of d_n : L_{n+1} ≃ₗ B_n on B_n, 0 on H_n ⊔ L_n
  have hHL_compl : ∀ n, IsCompl (boundaries C n) (H n ⊔ L n) := by
    intro n
    constructor
    · rw [Submodule.disjoint_def]
      rintro y hyB hyHL
      rcases Submodule.mem_sup.mp hyHL with ⟨h, hh, l, hl, hhl⟩
      have hlC : l ∈ cycles C n := by
        have hyl : l = y - h := by rw [← hhl]; abel
        rw [hyl]
        exact Submodule.sub_mem _ (boundaries_le_cycles C n hyB) (hH_le n hh)
      have hl0 : l = 0 := by
        have hbot : l ∈ cycles C n ⊓ L n := ⟨hlC, hl⟩
        rw [(hL n).inf_eq_bot, Submodule.mem_bot] at hbot
        exact hbot
      rw [hl0, add_zero] at hhl
      subst hhl
      exact (Submodule.disjoint_def.mp (hH_disj n)) h hyB hh
    · rw [codisjoint_iff]
      calc
        boundaries C n ⊔ (H n ⊔ L n) = (boundaries C n ⊔ H n) ⊔ L n := (sup_assoc _ _ _).symm
        _ = cycles C n ⊔ L n := by rw [hH_sup n]
        _ = ⊤ := (hL n).sup_eq_top
  let dIso : ∀ n, L (n + 1) ≃ₗ[ℚ] boundaries C n := fun n =>
    LinearEquiv.ofBijective
      ((C.d n).codRestrict (boundaries C n) (fun x => ⟨x, rfl⟩) |>.comp (L (n + 1)).subtype)
      ⟨by
        rintro ⟨x, hxL⟩ ⟨y, hyL⟩ hxy
        apply Subtype.ext
        have hsub : C.d n (x - y) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val hxy
        have hmem : x - y ∈ cycles C (n + 1) ⊓ L (n + 1) :=
          ⟨hsub, Submodule.sub_mem _ hxL hyL⟩
        rw [(hL (n + 1)).inf_eq_bot, Submodule.mem_bot] at hmem
        exact sub_eq_zero.mp hmem,
      by
        rintro ⟨y, ⟨x, rfl⟩⟩
        have hx : x ∈ cycles C (n + 1) ⊔ L (n + 1) := by
          rw [(hL (n + 1)).sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨z, hzC, l, hlL, hzl⟩
        refine ⟨⟨l, hlL⟩, Subtype.ext ?_⟩
        change C.d n l = C.d n x
        rw [← hzl, map_add, hzC, zero_add]⟩
  let p : ∀ n, (idx n → ℚ) →ₗ[ℚ] (idx n → ℚ) := fun n =>
    (H n).subtype.comp (Submodule.projectionOnto (H n) (boundaries C n ⊔ L n) (hBL_compl n))
  let h : ∀ n, (idx n → ℚ) →ₗ[ℚ] (idx (n + 1) → ℚ) := fun n =>
    ((L (n + 1)).subtype.comp (dIso n).symm.toLinearMap).comp
      (Submodule.projectionOnto (boundaries C n) (H n ⊔ L n) (hHL_compl n))
  have hp_mem : ∀ n x, p n x ∈ H n := fun n x => (Submodule.projectionOnto _ _ _ x).2
  have hp_of_H : ∀ n {x}, x ∈ H n → p n x = x := by
    intro n x hx
    simp [p, hx]
  have hp_of_BL : ∀ n {x}, x ∈ boundaries C n ⊔ L n → p n x = 0 := by
    intro n x hx
    simp [p, Submodule.projectionOnto_apply_right (hBL_compl n) ⟨x, hx⟩]
  have hh_of_B : ∀ n {x}, x ∈ boundaries C n → C.d n (h n x) = x := by
    intro n x hx
    have hproj : Submodule.projectionOnto (boundaries C n) (H n ⊔ L n) (hHL_compl n) x =
        ⟨x, hx⟩ := Submodule.projectionOnto_apply_left (hHL_compl n) ⟨x, hx⟩
    have h1 : h n x = ((dIso n).symm ⟨x, hx⟩).1 := by
      simp [h, hproj]
    rw [h1]
    have h2 := (dIso n).apply_symm_apply ⟨x, hx⟩
    exact congrArg Subtype.val h2
  have hh_of_HL : ∀ n {x}, x ∈ H n ⊔ L n → h n x = 0 := by
    intro n x hx
    change ((L (n + 1)).subtype.comp (dIso n).symm.toLinearMap)
      (Submodule.projectionOnto (boundaries C n) (H n ⊔ L n) (hHL_compl n) x) = 0
    rw [Submodule.projectionOnto_apply_right (hHL_compl n) ⟨x, hx⟩, map_zero]
  have hh_d_of_L : ∀ n {x}, x ∈ L (n + 1) → h n (C.d n x) = x := by
    intro n x hx
    have hB : C.d n x ∈ boundaries C n := ⟨x, rfl⟩
    have hproj : Submodule.projectionOnto (boundaries C n) (H n ⊔ L n) (hHL_compl n) (C.d n x) =
        dIso n ⟨x, hx⟩ :=
      Submodule.projectionOnto_apply_left (hHL_compl n) ⟨C.d n x, hB⟩
    have h1 : h n (C.d n x) = ((dIso n).symm (dIso n ⟨x, hx⟩)).1 := by
      simp [h, hproj]
    rw [h1, LinearEquiv.symm_apply_apply]
  refine
    { p := p
      h := h
      p_idem := fun n x => hp_of_H n (hp_mem n x)
      d_p := fun n x => hH_le (n + 1) (hp_mem (n + 1) x)
      p_d := fun n x => hp_of_BL n (Submodule.mem_sup_left ⟨x, rfl⟩)
      homotopy_zero := fun x => by
        have hx : x ∈ boundaries C 0 ⊔ H 0 := by
          rw [hH_sup 0]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨b, hb, y, hy, rfl⟩
        simp only [map_add]
        rw [hh_of_B 0 hb, hh_of_HL 0 (Submodule.mem_sup_left hy), map_zero,
          hp_of_BL 0 (Submodule.mem_sup_left hb), hp_of_H 0 hy]
        abel
      homotopy_succ := fun n x => by
        have hx : x ∈ cycles C (n + 1) ⊔ L (n + 1) := by
          rw [(hL (n + 1)).sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hx with ⟨z, hz, l, hl, rfl⟩
        rw [← hH_sup (n + 1)] at hz
        rcases Submodule.mem_sup.mp hz with ⟨b, hb, y, hy, rfl⟩
        have hbC : C.d n b = 0 := boundaries_le_cycles C (n + 1) hb
        have hyC : C.d n y = 0 := hH_le (n + 1) hy
        simp only [map_add]
        rw [
          hh_of_B (n + 1) hb, hh_of_HL (n + 1) (Submodule.mem_sup_left hy),
          hh_of_HL (n + 1) (Submodule.mem_sup_right hl),
          hbC, hyC, map_zero, map_zero, hh_d_of_L n hl,
          hp_of_BL (n + 1) (Submodule.mem_sup_left hb),
          hp_of_H (n + 1) hy,
          hp_of_BL (n + 1) (Submodule.mem_sup_right hl)]
        abel }

/-! ### Section 4: Tensor Product of Retracts & Künneth Formula -/

private def tensorBilin {dC dD : ℕ → ℕ} {n m : ℕ}
    (f : ∀ (p : Fin (n + 1)),
      (Fin (dC p.val) → ℚ) → (Fin (dD (n - p.val)) → ℚ) → (TensorIdx dC dD m → ℚ)) :
    (TensorIdx dC dD n → ℚ) →ₗ[ℚ] (TensorIdx dC dD m → ℚ) where
  toFun := fun x =>
    ∑ s : TensorIdx dC dD n, x s • f s.1 (Pi.single s.2.1 1) (Pi.single s.2.2 1)
  map_add' := fun x y => by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' := fun c x => by
    simp [Finset.smul_sum, smul_smul]

private lemma tensorBilin_tensorVec {dC dD : ℕ → ℕ} {n m : ℕ}
    (f : ∀ (p : Fin (n + 1)),
      (Fin (dC p.val) → ℚ) → (Fin (dD (n - p.val)) → ℚ) → (TensorIdx dC dD m → ℚ))
    (hf_add_l : ∀ p u₁ u₂ v, f p (u₁ + u₂) v = f p u₁ v + f p u₂ v)
    (hf_smul_l : ∀ p (c : ℚ) u v, f p (c • u) v = c • f p u v)
    (hf_add_r : ∀ p u v₁ v₂, f p u (v₁ + v₂) = f p u v₁ + f p u v₂)
    (hf_smul_r : ∀ p (c : ℚ) u v, f p u (c • v) = c • f p u v)
    {p q : ℕ} (hpq : p + q = n) (u : Fin (dC p) → ℚ) (v : Fin (dD q) → ℚ) :
    tensorBilin f (tensorVec p q hpq u v) =
      f ⟨p, by omega⟩ u (v.comp (Fin.cast (congrArg dD (by dsimp; omega)))) := by
  have hu : u = ∑ a : Fin (dC p), u a • Pi.single a (1 : ℚ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ b : Fin (dD q), v b • Pi.single b (1 : ℚ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hlin_l : ∀ (p' : Fin (n + 1)) (u' : Fin (dC p'.val) → ℚ) (v' : Fin (dD (n - p'.val)) → ℚ),
      f p' u' v' = ∑ a : Fin (dC p'.val), u' a • f p' (Pi.single a 1) v' := by
    intro p' u' v'
    let g : (Fin (dC p'.val) → ℚ) →ₗ[ℚ] (TensorIdx dC dD m → ℚ) :=
      { toFun := fun w => f p' w v'
        map_add' := fun w₁ w₂ => hf_add_l p' w₁ w₂ v'
        map_smul' := fun c w => hf_smul_l p' c w v' }
    have hu' : u' = ∑ a : Fin (dC p'.val), u' a • Pi.single a (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    change g u' = _
    conv_lhs => rw [hu']
    simp [map_sum, map_smul, g]
  have hlin_r : ∀ (p' : Fin (n + 1)) (u' : Fin (dC p'.val) → ℚ) (v' : Fin (dD (n - p'.val)) → ℚ),
      f p' u' v' = ∑ b : Fin (dD (n - p'.val)), v' b • f p' u' (Pi.single b 1) := by
    intro p' u' v'
    let g : (Fin (dD (n - p'.val)) → ℚ) →ₗ[ℚ] (TensorIdx dC dD m → ℚ) :=
      { toFun := fun w => f p' u' w
        map_add' := fun w₁ w₂ => hf_add_r p' u' w₁ w₂
        map_smul' := fun c w => hf_smul_r p' c u' w }
    have hv' : v' = ∑ b : Fin (dD (n - p'.val)), v' b • Pi.single b (1 : ℚ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    change g v' = _
    conv_lhs => rw [hv']
    simp [map_sum, map_smul, g]
  simp only [tensorBilin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
  · rw [Fintype.sum_prod_type]
    rw [hlin_l ⟨p, by omega⟩ u _]
    apply Finset.sum_congr rfl
    intro a _
    rw [hlin_r ⟨p, by omega⟩ (Pi.single a 1) _, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp [tensorVec, smul_smul, Function.comp_apply]
  · intro p' _ hne
    apply Finset.sum_eq_zero
    intro ij _
    have hval : p'.val ≠ p := fun h => hne (Fin.ext h)
    simp [tensorVec, hval]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private noncomputable def tensorRetract {dC dD : ℕ → ℕ}
    {C : AugChainComplex (fun n => Fin (dC n))}
    {D : AugChainComplex (fun n => Fin (dD n))}
    (RC : ChainRetract C) (RD : ChainRetract D) :
    ChainRetract (tensorComplex C D) := by
  let pT : ∀ n, (TensorIdx dC dD n → ℚ) →ₗ[ℚ] (TensorIdx dC dD n → ℚ) := fun n =>
    tensorBilin (m := n)
      (fun p u v => tensorVec p.val (n - p.val) (by omega) (RC.p p.val u) (RD.p (n - p.val) v))
  let hT : ∀ n, (TensorIdx dC dD n → ℚ) →ₗ[ℚ] (TensorIdx dC dD (n + 1) → ℚ) := fun n =>
    tensorBilin (m := n + 1)
      (fun p u v =>
        tensorVec (p.val + 1) (n - p.val) (by omega) (RC.h p.val u) v +
        ((-1 : ℚ) ^ p.val) •
          tensorVec p.val (n - p.val + 1) (by omega) (RC.p p.val u) (RD.h (n - p.val) v))
  have hpT_vec : ∀ {n p q : ℕ} (hpq : p + q = n) u v,
      pT n (tensorVec p q hpq u v) = tensorVec p q hpq (RC.p p u) (RD.p q v) := by
    intro n p q hpq u v
    have hq : q = n - p := by omega
    subst hq
    have h := tensorBilin_tensorVec (m := n)
      (fun p' u' v' => tensorVec p'.val (n - p'.val) (by omega) (RC.p p'.val u') (RD.p (n - p'.val) v'))
      (fun p' u₁ u₂ v' => by rw [map_add, tensorVec_add_left])
      (fun p' c u' v' => by rw [map_smul, tensorVec_smul_left])
      (fun p' u' v₁ v₂ => by rw [map_add, tensorVec_add_right])
      (fun p' c u' v' => by rw [map_smul, tensorVec_smul_right])
      hpq u v
    simpa [pT] using h
  have hhT_vec : ∀ {n p q : ℕ} (hpq : p + q = n) u v,
      hT n (tensorVec p q hpq u v) =
        tensorVec (p + 1) q (by omega) (RC.h p u) v +
        ((-1 : ℚ) ^ p) • tensorVec p (q + 1) (by omega) (RC.p p u) (RD.h q v) := by
    intro n p q hpq u v
    have hq : q = n - p := by omega
    subst hq
    have h := tensorBilin_tensorVec (m := n + 1)
      (fun p' u' v' =>
        tensorVec (p'.val + 1) (n - p'.val) (by omega) (RC.h p'.val u') v' +
        ((-1 : ℚ) ^ p'.val) •
          tensorVec p'.val (n - p'.val + 1) (by omega) (RC.p p'.val u') (RD.h (n - p'.val) v'))
      (fun p' u₁ u₂ v' => by
        rw [map_add, map_add, tensorVec_add_left, tensorVec_add_left, smul_add]; abel)
      (fun p' c u' v' => by
        rw [map_smul, map_smul, tensorVec_smul_left, tensorVec_smul_left, smul_add, smul_comm])
      (fun p' u' v₁ v₂ => by
        rw [map_add, tensorVec_add_right, tensorVec_add_right, smul_add]; abel)
      (fun p' c u' v' => by
        rw [map_smul, tensorVec_smul_right, tensorVec_smul_right, smul_add, smul_comm])
      hpq u v
    simpa [hT] using h
  refine
    { p := pT
      h := hT
      p_idem := fun n x => by
        have heq : (pT n).comp (pT n) = pT n := by
          apply linearMap_ext_tensorVec
          intro p q hpq u v
          simp only [LinearMap.comp_apply]
          rw [hpT_vec hpq u v, hpT_vec hpq, RC.p_idem, RD.p_idem]
        exact LinearMap.congr_fun heq x
      d_p := fun n x => by
        have heq : ((tensorComplex C D).d n).comp (pT (n + 1)) = 0 := by
          apply linearMap_ext_tensorVec
          intro p q hpq u v
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, tensorComplex]
          rw [hpT_vec hpq u v]
          match p, q with
          | 0, q + 1 =>
            rw [tensorDiffMap_tensorVec_zero_left, RD.d_p, tensorVec_zero_right]
          | p + 1, 0 =>
            rw [tensorDiffMap_tensorVec_zero_right, RC.d_p, tensorVec_zero_left]
          | p + 1, q + 1 =>
            rw [tensorDiffMap_tensorVec_succ_succ, RC.d_p, RD.d_p,
              tensorVec_zero_left, tensorVec_zero_right, smul_zero, add_zero]
        exact LinearMap.congr_fun heq x
      p_d := fun n x => by
        have heq : (pT n).comp ((tensorComplex C D).d n) = 0 := by
          apply linearMap_ext_tensorVec
          intro p q hpq u v
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, tensorComplex]
          match p, q with
          | 0, q + 1 =>
            rw [tensorDiffMap_tensorVec_zero_left, hpT_vec, RD.p_d, tensorVec_zero_right]
          | p + 1, 0 =>
            rw [tensorDiffMap_tensorVec_zero_right, hpT_vec, RC.p_d, tensorVec_zero_left]
          | p + 1, q + 1 =>
            rw [tensorDiffMap_tensorVec_succ_succ, map_add, map_smul, hpT_vec, hpT_vec,
              RC.p_d, RD.p_d, tensorVec_zero_left, tensorVec_zero_right, smul_zero, add_zero]
        exact LinearMap.congr_fun heq x
      homotopy_zero := fun x => by
        have heq : ((tensorComplex C D).d 0).comp (hT 0) = LinearMap.id - pT 0 := by
          apply linearMap_ext_tensorVec
          intro p q hpq u v
          have hp0 : p = 0 := by omega
          have hq0 : q = 0 := by omega
          subst hp0; subst hq0
          simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, tensorComplex]
          rw [hhT_vec rfl u v, hpT_vec rfl u v, map_add, map_smul,
            tensorDiffMap_tensorVec_zero_right, tensorDiffMap_tensorVec_zero_left,
            RC.homotopy_zero, RD.homotopy_zero]
          simp only [pow_zero, one_smul]
          have hsub1 : tensorVec 0 0 rfl (u - RC.p 0 u) v =
              tensorVec 0 0 rfl u v - tensorVec 0 0 rfl (RC.p 0 u) v := by
            rw [sub_eq_add_neg, tensorVec_add_left, ← neg_one_smul ℚ (RC.p 0 u),
              tensorVec_smul_left, neg_one_smul, ← sub_eq_add_neg]
          have hsub2 : tensorVec 0 0 rfl (RC.p 0 u) (v - RD.p 0 v) =
              tensorVec 0 0 rfl (RC.p 0 u) v - tensorVec 0 0 rfl (RC.p 0 u) (RD.p 0 v) := by
            rw [sub_eq_add_neg, tensorVec_add_right, ← neg_one_smul ℚ (RD.p 0 v),
              tensorVec_smul_right, neg_one_smul, ← sub_eq_add_neg]
          rw [hsub1, hsub2]
          abel
        exact LinearMap.congr_fun heq x
      homotopy_succ := fun n x => by
        have heq : ((tensorComplex C D).d (n + 1)).comp (hT (n + 1)) +
            (hT n).comp ((tensorComplex C D).d n) = LinearMap.id - pT (n + 1) := by
          apply linearMap_ext_tensorVec
          intro p q hpq u v
          simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
            LinearMap.id_apply, tensorComplex]
          have hsubL : ∀ {m p' q'} (h' : p' + q' = m) (u₁ u₂ : Fin (dC p') → ℚ) (v' : Fin (dD q') → ℚ),
              tensorVec p' q' h' (u₁ - u₂) v' =
                tensorVec p' q' h' u₁ v' - tensorVec p' q' h' u₂ v' := by
            intro m p' q' h' u₁ u₂ v'
            rw [sub_eq_add_neg, tensorVec_add_left, ← neg_one_smul ℚ u₂,
              tensorVec_smul_left, neg_one_smul, ← sub_eq_add_neg]
          have hsubR : ∀ {m p' q'} (h' : p' + q' = m) (u' : Fin (dC p') → ℚ) (v₁ v₂ : Fin (dD q') → ℚ),
              tensorVec p' q' h' u' (v₁ - v₂) =
                tensorVec p' q' h' u' v₁ - tensorVec p' q' h' u' v₂ := by
            intro m p' q' h' u' v₁ v₂
            rw [sub_eq_add_neg, tensorVec_add_right, ← neg_one_smul ℚ v₂,
              tensorVec_smul_right, neg_one_smul, ← sub_eq_add_neg]
          match p, q with
          | 0, q + 1 =>
            rw [hhT_vec hpq u v, hpT_vec hpq u v, map_add, map_smul,
              tensorDiffMap_tensorVec_succ_succ, tensorDiffMap_tensorVec_zero_left,
              tensorDiffMap_tensorVec_zero_left, hhT_vec (by omega),
              RC.homotopy_zero]
            simp only [pow_zero, pow_one, one_smul, neg_one_smul, zero_add]
            have hD : tensorVec 0 (q + 1) hpq (RC.p 0 u) (D.d (q + 1) (RD.h (q + 1) v)) +
                tensorVec 0 (q + 1) hpq (RC.p 0 u) (RD.h q (D.d q v)) =
                tensorVec 0 (q + 1) hpq (RC.p 0 u) (v - RD.p (q + 1) v) := by
              rw [← tensorVec_add_right, RD.homotopy_succ]
            rw [hsubL]
            have hrearr :
                tensorVec 0 (q + 1) hpq u v - tensorVec 0 (q + 1) hpq (RC.p 0 u) v +
                  -(tensorVec 1 q (by omega) (RC.h 0 u) (D.d q v)) +
                  tensorVec 0 (q + 1) hpq (RC.p 0 u) (D.d (q + 1) (RD.h (q + 1) v)) +
                (tensorVec 1 q (by omega) (RC.h 0 u) (D.d q v) +
                  tensorVec 0 (q + 1) hpq (RC.p 0 u) (RD.h q (D.d q v))) =
                tensorVec 0 (q + 1) hpq u v - tensorVec 0 (q + 1) hpq (RC.p 0 u) v +
                  (tensorVec 0 (q + 1) hpq (RC.p 0 u) (D.d (q + 1) (RD.h (q + 1) v)) +
                    tensorVec 0 (q + 1) hpq (RC.p 0 u) (RD.h q (D.d q v))) := by abel
            rw [hrearr, hD, hsubR]
            abel
          | p + 1, 0 =>
            rw [hhT_vec hpq u v, hpT_vec hpq u v, map_add, map_smul,
              tensorDiffMap_tensorVec_zero_right, tensorDiffMap_tensorVec_succ_succ,
              tensorDiffMap_tensorVec_zero_right, hhT_vec (by omega),
              RC.d_p, RC.p_d, tensorVec_zero_left]
            have heven : (-1 : ℚ) ^ ((p + 1) + (p + 1)) = 1 := by
              rw [← two_mul, pow_mul]; norm_num
            simp only [smul_zero, zero_add, add_zero, smul_smul, ← pow_add, heven, one_smul]
            rw [RD.homotopy_zero]
            have hC : tensorVec (p + 1) 0 hpq (C.d (p + 1) (RC.h (p + 1) u)) v +
                tensorVec (p + 1) 0 hpq (RC.h p (C.d p u)) v =
                tensorVec (p + 1) 0 hpq (u - RC.p (p + 1) u) v := by
              rw [← tensorVec_add_left, RC.homotopy_succ]
            have hrearr :
                tensorVec (p + 1) 0 hpq (C.d (p + 1) (RC.h (p + 1) u)) v +
                  tensorVec (p + 1) 0 hpq (RC.p (p + 1) u) (v - RD.p 0 v) +
                tensorVec (p + 1) 0 hpq (RC.h p (C.d p u)) v =
                (tensorVec (p + 1) 0 hpq (C.d (p + 1) (RC.h (p + 1) u)) v +
                  tensorVec (p + 1) 0 hpq (RC.h p (C.d p u)) v) +
                tensorVec (p + 1) 0 hpq (RC.p (p + 1) u) (v - RD.p 0 v) := by abel
            rw [hrearr, hC, hsubL, hsubR]
            abel
          | p + 1, q + 1 =>
            rw [hhT_vec hpq u v, hpT_vec hpq u v, map_add, map_smul,
              tensorDiffMap_tensorVec_succ_succ, tensorDiffMap_tensorVec_succ_succ,
              tensorDiffMap_tensorVec_succ_succ, map_add, map_smul,
              hhT_vec (by omega), hhT_vec (by omega),
              RC.d_p, RC.p_d, tensorVec_zero_left]
            have heven : (-1 : ℚ) ^ ((p + 1) + (p + 1)) = 1 := by
              rw [← two_mul, pow_mul]; norm_num
            have hsign : (-1 : ℚ) ^ (p + 1 + 1) + (-1 : ℚ) ^ (p + 1) = 0 := by
              rw [pow_succ]; ring
            simp only [smul_zero, zero_add, add_zero, smul_add, smul_smul, ← pow_add, heven,
              one_smul]
            have hcancel :
                ((-1 : ℚ) ^ (p + 1 + 1)) •
                  tensorVec (n := n + 1) (p + 1 + 1) q (by omega) (RC.h (p + 1) u) (D.d q v) +
                ((-1 : ℚ) ^ (p + 1)) •
                  tensorVec (n := n + 1) (p + 1 + 1) q (by omega) (RC.h (p + 1) u) (D.d q v) = 0 := by
              rw [← add_smul, hsign, zero_smul]
            have hC : tensorVec (p + 1) (q + 1) hpq (C.d (p + 1) (RC.h (p + 1) u)) v +
                tensorVec (p + 1) (q + 1) hpq (RC.h p (C.d p u)) v =
                tensorVec (p + 1) (q + 1) hpq (u - RC.p (p + 1) u) v := by
              rw [← tensorVec_add_left, RC.homotopy_succ]
            have hD : tensorVec (p + 1) (q + 1) hpq (RC.p (p + 1) u) (D.d (q + 1) (RD.h (q + 1) v)) +
                tensorVec (p + 1) (q + 1) hpq (RC.p (p + 1) u) (RD.h q (D.d q v)) =
                tensorVec (p + 1) (q + 1) hpq (RC.p (p + 1) u) (v - RD.p (q + 1) v) := by
              rw [← tensorVec_add_right, RD.homotopy_succ]
            have hrearr :
                (tensorVec (p + 1) (q + 1) hpq (C.d (p + 1) (RC.h (p + 1) u)) v +
                  (-1 : ℚ) ^ (p + 1 + 1) •
                    tensorVec (p + 1 + 1) q (by omega) (RC.h (p + 1) u) (D.d q v) +
                  tensorVec (p + 1) (q + 1) hpq (RC.p (p + 1) u) (D.d (q + 1) (RD.h (q + 1) v))) +
                (tensorVec (p + 1) (q + 1) hpq (RC.h p (C.d p u)) v +
                  ((-1 : ℚ) ^ (p + 1) •
                    tensorVec (p + 1 + 1) q (by omega) (RC.h (p + 1) u) (D.d q v) +
                    tensorVec (p + 1) (q + 1) hpq (RC.p (p + 1) u) (RD.h q (D.d q v)))) =
                (tensorVec (p + 1) (q + 1) hpq (C.d (p + 1) (RC.h (p + 1) u)) v +
                  tensorVec (p + 1) (q + 1) hpq (RC.h p (C.d p u)) v) +
                (tensorVec (p + 1) (q + 1) hpq (RC.p (p + 1) u) (D.d (q + 1) (RD.h (q + 1) v)) +
                  tensorVec (p + 1) (q + 1) hpq (RC.p (p + 1) u) (RD.h q (D.d q v))) +
                ((-1 : ℚ) ^ (p + 1 + 1) •
                    tensorVec (p + 1 + 1) q (by omega) (RC.h (p + 1) u) (D.d q v) +
                  (-1 : ℚ) ^ (p + 1) •
                    tensorVec (p + 1 + 1) q (by omega) (RC.h (p + 1) u) (D.d q v)) := by
              abel
            rw [hrearr, hC, hD, hcancel, add_zero, hsubL, hsubR]
            abel
        exact LinearMap.congr_fun heq x }

private lemma tensorRetract_p_tensorVec {dC dD : ℕ → ℕ}
    {C : AugChainComplex (fun n => Fin (dC n))}
    {D : AugChainComplex (fun n => Fin (dD n))}
    (RC : ChainRetract C) (RD : ChainRetract D)
    {n p q : ℕ} (hpq : p + q = n) (u : Fin (dC p) → ℚ) (v : Fin (dD q) → ℚ) :
    (tensorRetract RC RD).p n (tensorVec p q hpq u v) =
      tensorVec p q hpq (RC.p p u) (RD.p q v) := by
  have hq : q = n - p := by omega
  subst hq
  have h := tensorBilin_tensorVec (m := n)
    (fun p' u' v' => tensorVec p'.val (n - p'.val) (by omega) (RC.p p'.val u') (RD.p (n - p'.val) v'))
    (fun p' u₁ u₂ v' => by rw [map_add, tensorVec_add_left])
    (fun p' c u' v' => by rw [map_smul, tensorVec_smul_left])
    (fun p' u' v₁ v₂ => by rw [map_add, tensorVec_add_right])
    (fun p' c u' v' => by rw [map_smul, tensorVec_smul_right])
    hpq u v
  simpa [tensorRetract] using h

private lemma kunneth_betti_of_retract {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n)))
    (RC : ChainRetract C) (RD : ChainRetract D) (n : ℕ) :
    betti (tensorComplex C D) n =
      ∑ p ∈ Finset.range (n + 1), betti C p * betti D (n - p) := by
  rw [← finrank_range_p_eq_betti (tensorRetract RC RD) n]
  -- Construct an explicit linear equivalence between
  -- `(p : Fin (n+1)) → (Fin (betti C p) × Fin (betti D (n - p)) → ℚ)` and `range ((tensorRetract RC RD).p n)`
  let bC : ∀ p, Module.Basis (Fin (Module.finrank ℚ (LinearMap.range (RC.p p)))) ℚ
      (LinearMap.range (RC.p p)) := fun p => Module.finBasis ℚ (LinearMap.range (RC.p p))
  let bD : ∀ q, Module.Basis (Fin (Module.finrank ℚ (LinearMap.range (RD.p q)))) ℚ
      (LinearMap.range (RD.p q)) := fun q => Module.finBasis ℚ (LinearMap.range (RD.p q))
  let Idx := Σ p : Fin (n + 1),
    Fin (Module.finrank ℚ (LinearMap.range (RC.p p.val))) ×
    Fin (Module.finrank ℚ (LinearMap.range (RD.p (n - p.val))))
  let Φ : (Idx → ℚ) →ₗ[ℚ] (TensorIdx dC dD n → ℚ) :=
    { toFun := fun c =>
        ∑ t : Idx,
          c t • tensorVec t.1.val (n - t.1.val) (by omega)
            ((bC t.1.val t.2.1).1) ((bD (n - t.1.val) t.2.2).1)
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    ext ⟨p, a, b⟩
    -- Evaluate hc at each coordinate of block p
    have hblock :
        ∑ a' : Fin (Module.finrank ℚ (LinearMap.range (RC.p p.val))),
          ∑ b' : Fin (Module.finrank ℚ (LinearMap.range (RD.p (n - p.val)))),
            c ⟨p, a', b'⟩ •
              (fun i : Fin (dC p.val) => fun j : Fin (dD (n - p.val)) =>
                (bC p.val a').1 i * (bD (n - p.val) b').1 j) = 0 := by
      ext i j
      have h0 := congrFun hc ⟨p, (i, j)⟩
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at h0 ⊢
      rw [Fintype.sum_sigma] at h0
      rw [Finset.sum_eq_single p] at h0
      · rw [Fintype.sum_prod_type] at h0
        simpa [tensorVec] using h0
      · intro p' _ hne
        apply Finset.sum_eq_zero
        intro ab _
        have hval : p.val ≠ p'.val := fun h => hne (Fin.ext h.symm)
        simp [tensorVec, hval]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    -- First fix j: ∑ a', (∑ b', c(p,a',b') * bD(b')(j)) • bC(a') = 0
    have hfor_j : ∀ j : Fin (dD (n - p.val)),
        ∑ b' : Fin (Module.finrank ℚ (LinearMap.range (RD.p (n - p.val)))),
          c ⟨p, a, b'⟩ * (bD (n - p.val) b').1 j = 0 := by
      intro j
      have hlin : ∑ a' : Fin (Module.finrank ℚ (LinearMap.range (RC.p p.val))),
          (∑ b', c ⟨p, a', b'⟩ * (bD (n - p.val) b').1 j) • (bC p.val a') = 0 := by
        apply Subtype.ext
        ext i
        have hij := congrFun (congrFun hblock i) j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ZeroMemClass.coe_zero] at hij ⊢
        rw [← hij]
        apply Finset.sum_congr rfl
        intro a' _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b' _
        ring
      have hcoeff := Fintype.linearIndependent_iff.mp (bC p.val).linearIndependent _ hlin a
      exact hcoeff
    -- Now ∑ b', c(p,a,b') • bD(b') = 0
    have hlinD : ∑ b' : Fin (Module.finrank ℚ (LinearMap.range (RD.p (n - p.val)))),
        c ⟨p, a, b'⟩ • (bD (n - p.val) b') = 0 := by
      apply Subtype.ext
      ext j
      simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply] using hfor_j j
    exact Fintype.linearIndependent_iff.mp (bD (n - p.val)).linearIndependent _ hlinD b
  have hΦ_range : LinearMap.range Φ = LinearMap.range ((tensorRetract RC RD).p n) := by
    apply le_antisymm
    · rintro y ⟨c, rfl⟩
      refine ⟨Φ c, ?_⟩
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro ⟨p, a, b⟩ _
      congr 1
      have ha : RC.p p.val (bC p.val a).1 = (bC p.val a).1 := by
        rcases (bC p.val a).2 with ⟨u, hu⟩
        rw [← hu, RC.p_idem]
      have hb : RD.p (n - p.val) (bD (n - p.val) b).1 = (bD (n - p.val) b).1 := by
        rcases (bD (n - p.val) b).2 with ⟨v, hv⟩
        rw [← hv, RD.p_idem]
      rw [tensorRetract_p_tensorVec RC RD (by omega) (bC p.val a).1 (bD (n - p.val) b).1, ha, hb]
    · rintro y ⟨x, rfl⟩
      have hx : x = ∑ s : TensorIdx dC dD n, x s • Pi.single s (1 : ℚ) := by
        ext t; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum]
      apply Submodule.sum_mem
      intro s _
      rw [map_smul]
      apply Submodule.smul_mem
      rw [single_eq_tensorVec s]
      rw [tensorRetract_p_tensorVec RC RD (by omega) (Pi.single s.2.1 1) (Pi.single s.2.2 1)]
      let u0 : LinearMap.range (RC.p s.1.val) := ⟨RC.p s.1.val (Pi.single s.2.1 1), ⟨_, rfl⟩⟩
      let v0 : LinearMap.range (RD.p (n - s.1.val)) :=
        ⟨RD.p (n - s.1.val) (Pi.single s.2.2 1), ⟨_, rfl⟩⟩
      have hΦ_single : ∀ (a : Fin (Module.finrank ℚ (LinearMap.range (RC.p s.1.val))))
          (b : Fin (Module.finrank ℚ (LinearMap.range (RD.p (n - s.1.val))))),
          Φ (Pi.single (⟨s.1, (a, b)⟩ : Idx) 1) =
            tensorVec s.1.val (n - s.1.val) (by omega)
              (bC s.1.val a).1 (bD (n - s.1.val) b).1 := by
        intro a b
        simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single (⟨s.1, (a, b)⟩ : Idx)]
        · simp
        · intro t _ hne; simp [Pi.single_eq_of_ne hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hu0 : u0.1 = ∑ a, (bC s.1.val).repr u0 a • (bC s.1.val a).1 := by
        have hval : (∑ a, (bC s.1.val).repr u0 a • (bC s.1.val a).1) = u0.1 := by
          simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
            congrArg Subtype.val ((bC s.1.val).sum_repr u0)
        exact hval.symm
      have hv0 : v0.1 = ∑ b, (bD (n - s.1.val)).repr v0 b • (bD (n - s.1.val) b).1 := by
        have hval : (∑ b, (bD (n - s.1.val)).repr v0 b • (bD (n - s.1.val) b).1) = v0.1 := by
          simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using
            congrArg Subtype.val ((bD (n - s.1.val)).sum_repr v0)
        exact hval.symm
      have hmem_ab : ∀ a b,
          tensorVec s.1.val (n - s.1.val) (by omega)
            ((bC s.1.val).repr u0 a • (bC s.1.val a).1)
            ((bD (n - s.1.val)).repr v0 b • (bD (n - s.1.val) b).1) ∈ LinearMap.range Φ := by
        intro a b
        rw [tensorVec_smul_left, tensorVec_smul_right, smul_smul, ← hΦ_single a b]
        exact Submodule.smul_mem _ _ ⟨Pi.single ⟨s.1, (a, b)⟩ 1, rfl⟩
      have hmem_a : ∀ a,
          tensorVec s.1.val (n - s.1.val) (by omega)
            ((bC s.1.val).repr u0 a • (bC s.1.val a).1) v0.1 ∈ LinearMap.range Φ := by
        intro a
        rw [hv0, tensorVec_sum_right]
        exact Submodule.sum_mem _ (fun b _ => hmem_ab a b)
      change tensorVec s.1.val (n - s.1.val) (by omega) u0.1 v0.1 ∈ LinearMap.range Φ
      rw [hu0, tensorVec_sum_left]
      exact Submodule.sum_mem _ (fun a _ => hmem_a a)
  rw [← hΦ_range, LinearMap.finrank_range_of_inj hΦ_inj, Module.finrank_fintype_fun_eq_card]
  simp only [Idx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun p =>
    Module.finrank ℚ (LinearMap.range (RC.p p)) *
      Module.finrank ℚ (LinearMap.range (RD.p (n - p)))) (n + 1)]
  apply Finset.sum_congr rfl
  intro p _
  rw [finrank_range_p_eq_betti RC p, finrank_range_p_eq_betti RD (n - p)]

private lemma kunneth_betti {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n))) (n : ℕ) :
    betti (tensorComplex C D) n =
      ∑ p ∈ Finset.range (n + 1), betti C p * betti D (n - p) :=
  kunneth_betti_of_retract C D (buildRetract C) (buildRetract D) n

/-! ### Section 5: Reduced Künneth Correction Formula and Consequences -/

private lemma redBetti_tensorComplex {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n))) (n : ℕ) :
    redBetti (tensorComplex C D) n =
      redBetti C n + redBetti D n + naiveRedSerreDim C D n := by
  have hk := kunneth_betti C D n
  have hC0 := redBetti_zero_add_one C
  have hD0 := redBetti_zero_add_one D
  have hT0 := redBetti_zero_add_one (tensorComplex C D)
  cases n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, naiveRedSerreDim] at hk ⊢
    nlinarith
  | succ m =>
    rw [redBetti_succ, hk]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [naiveRedSerreDim]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid :
        ∑ k ∈ Finset.range m, betti C (k + 1) * betti D (m + 1 - (k + 1)) =
        ∑ k ∈ Finset.range m, redBetti C (k + 1) * redBetti D (m + 1 - (k + 1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkm : k < m := Finset.mem_range.mp hk
      have hsub : m + 1 - (k + 1) = (m - k - 1) + 1 := by omega
      rw [hsub, redBetti_succ, redBetti_succ]
    rw [hmid]
    simp only [Nat.sub_self, Nat.sub_zero, redBetti_succ]
    rw [← hC0, ← hD0]
    ring

private lemma naiveRedSerreDim_iff {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n))) (n : ℕ) :
    naiveRedSerreDim C D n = redBetti (tensorComplex C D) n ↔
      redBetti C n = 0 ∧ redBetti D n = 0 := by
  rw [redBetti_tensorComplex C D n]
  omega

private lemma trueRedSerreDim_of_connected {dC dD : ℕ → ℕ}
    (C : AugChainComplex (fun n => Fin (dC n)))
    (D : AugChainComplex (fun n => Fin (dD n)))
    (hC : betti C 0 = 1) (hD : betti D 0 = 1) (n : ℕ) :
    redBetti (tensorComplex C D) n = trueRedSerreDim C D n := by
  have hC0 : redBetti C 0 = 0 := by have := redBetti_zero_add_one C; omega
  have hD0 : redBetti D 0 = 0 := by have := redBetti_zero_add_one D; omega
  cases n with
  | zero =>
    rw [redBetti_tensorComplex C D 0]
    simp [trueRedSerreDim, naiveRedSerreDim, hC0, hD0]
  | succ m =>
    rw [redBetti_succ, kunneth_betti C D (m + 1)]
    simp [trueRedSerreDim]

/-! ### Section 6: Concrete Simplicial Models `pointComplex` and `circleComplex` -/

private lemma redBetti_pointComplex (n : ℕ) : redBetti pointComplex n = 0 := by
  cases n with
  | zero =>
    have hker : redCycles pointComplex 0 = ⊥ := by
      ext f
      simp only [redCycles, LinearMap.mem_ker, Submodule.mem_bot]
      constructor
      · intro h
        ext i
        fin_cases i
        exact h
      · intro h
        rw [h]; rfl
    rw [redBetti, hker, finrank_bot, Nat.zero_sub]
  | succ m =>
    have hsub : Subsingleton (Fin (pointDim (m + 1)) → ℚ) := by
      simp only [pointDim]
      infer_instance
    have hcyc : Module.finrank ℚ (redCycles pointComplex (m + 1)) = 0 :=
      Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
    simp [redBetti, hcyc]

private lemma redBetti_circleComplex_zero : redBetti circleComplex 0 = 0 := by
  have hker : LinearMap.ker circleDiff = Submodule.span ℚ {fun _ : Fin 3 => (1 : ℚ)} := by
    apply le_antisymm
    · intro e he
      have h0 : e 2 - e 0 = 0 := congrFun he 0
      have h1 : e 0 - e 1 = 0 := congrFun he 1
      have heq : e = e 0 • (fun _ : Fin 3 => (1 : ℚ)) := by
        ext v
        fin_cases v
        · simp
        · simp; linarith
        · simp; linarith
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      ext v
      fin_cases v <;> simp [circleDiff]
  have hne : (fun _ : Fin 3 => (1 : ℚ)) ≠ 0 := by
    intro h; have := congrFun h 0; norm_num at this
  have hfr_ker : Module.finrank ℚ (LinearMap.ker circleDiff) = 1 := by
    rw [hker, finrank_span_singleton hne]
  have hrn := LinearMap.finrank_range_add_finrank_ker circleDiff
  rw [hfr_ker, Module.finrank_fin_fun] at hrn
  have hfr_range : Module.finrank ℚ (boundaries circleComplex 0) = 2 := by
    change Module.finrank ℚ (LinearMap.range circleDiff) = 2
    omega
  have hbetti0 : betti circleComplex 0 = 1 := by
    have hcyc : Module.finrank ℚ (cycles circleComplex 0) = 3 := by
      rw [cycles, finrank_top, Module.finrank_fin_fun]
    simp only [betti, hcyc, hfr_range]
  have h0 := redBetti_zero_add_one circleComplex
  omega

private lemma redBetti_circleComplex_one : redBetti circleComplex 1 = 1 := by
  have hker : LinearMap.ker circleDiff = Submodule.span ℚ {fun _ : Fin 3 => (1 : ℚ)} := by
    apply le_antisymm
    · intro e he
      have h0 : e 2 - e 0 = 0 := congrFun he 0
      have h1 : e 0 - e 1 = 0 := congrFun he 1
      have heq : e = e 0 • (fun _ : Fin 3 => (1 : ℚ)) := by
        ext v
        fin_cases v
        · simp
        · simp; linarith
        · simp; linarith
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      ext v
      fin_cases v <;> simp [circleDiff]
  have hne : (fun _ : Fin 3 => (1 : ℚ)) ≠ 0 := by
    intro h; have := congrFun h 0; norm_num at this
  have hfr_ker : Module.finrank ℚ (redCycles circleComplex 1) = 1 := by
    change Module.finrank ℚ (LinearMap.ker circleDiff) = 1
    rw [hker, finrank_span_singleton hne]
  have hfr_bd : Module.finrank ℚ (boundaries circleComplex 1) = 0 := by
    have : boundaries circleComplex 1 = ⊥ := by
      simp [boundaries, circleComplex]
    rw [this, finrank_bot]
  simp [redBetti, hfr_ker, hfr_bd]

lemma main_part1 :
    ∀ (dC dD : ℕ → ℕ)
      (C : AugChainComplex (fun n => Fin (dC n)))
      (D : AugChainComplex (fun n => Fin (dD n))),
      ∃ T : AugChainComplex (TensorIdx dC dD),
        (∀ n, T.d n = tensorDiffMap C D n) ∧
        T.aug = tensorAugMap C D ∧
        (∀ n, betti T n = ∑ p ∈ Finset.range (n + 1), betti C p * betti D (n - p)) ∧
        (∀ n, redBetti T n =
          redBetti C n + redBetti D n + naiveRedSerreDim C D n) ∧
        (∀ n, naiveRedSerreDim C D n = redBetti T n ↔
          redBetti C n = 0 ∧ redBetti D n = 0) ∧
        (betti C 0 = 1 → betti D 0 = 1 →
          ∀ n, redBetti T n = trueRedSerreDim C D n) :=
  fun _ _ C D =>
    ⟨tensorComplex C D,
     fun _ => rfl,
     rfl,
     kunneth_betti C D,
     redBetti_tensorComplex C D,
     naiveRedSerreDim_iff C D,
     trueRedSerreDim_of_connected C D⟩

lemma main_part2 :
    ∃ T₁ : AugChainComplex (TensorIdx circleDim pointDim),
      (∀ n, T₁.d n = tensorDiffMap circleComplex pointComplex n) ∧
      T₁.aug = tensorAugMap circleComplex pointComplex ∧
      (∀ n, naiveRedSerreDim circleComplex pointComplex n = 0) ∧
      redBetti T₁ 1 = 1 := by
  refine ⟨tensorComplex circleComplex pointComplex, fun _ => rfl, rfl, ?_, ?_⟩
  · intro n
    simp [naiveRedSerreDim, redBetti_pointComplex]
  · rw [redBetti_tensorComplex circleComplex pointComplex 1]
    simp [naiveRedSerreDim, redBetti_pointComplex, redBetti_circleComplex_one]

lemma main_part3 :
    ∃ T₂ : AugChainComplex (TensorIdx circleDim circleDim),
      (∀ n, T₂.d n = tensorDiffMap circleComplex circleComplex n) ∧
      T₂.aug = tensorAugMap circleComplex circleComplex ∧
      naiveRedSerreDim circleComplex circleComplex 1 = 0 ∧
      redBetti T₂ 1 = 2 := by
  refine ⟨tensorComplex circleComplex circleComplex, fun _ => rfl, rfl, ?_, ?_⟩
  · simp [naiveRedSerreDim, Finset.sum_range_succ, redBetti_circleComplex_zero]
  · rw [redBetti_tensorComplex circleComplex circleComplex 1]
    simp [naiveRedSerreDim, Finset.sum_range_succ, redBetti_circleComplex_zero,
      redBetti_circleComplex_one]

end OMA.P_mo_34023

theorem OMA.solution : type_of% @OMA.S_mo_34023.main :=
  ⟨OMA.P_mo_34023.main_part1, OMA.P_mo_34023.main_part2, OMA.P_mo_34023.main_part3⟩
