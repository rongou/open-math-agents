import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Module.Pi

namespace OMA.S_mo_260441

/-!
# Action of the Weight Stabilizer on $\mathrm{GL}_n$-Weight Spaces (mo-260441)

Given partitions $\lambda$ and $\mu$ of $d$ with at most $n$ parts, where $\mu = 0^{n_0} 1^{n_1} 2^{n_2} \cdots$
($\sum_k n_k = n$), the weight stabilizer $W_\mu \le S_n$ acts naturally on the $\mu$-weight space
$V_n(\lambda)_\mu$ of the irreducible polynomial $\mathrm{GL}_n$-representation $V_n(\lambda)$.
Via Schur--Weyl duality ($V_n(\lambda) = \mathrm{Hom}_{S_d}(S^\lambda, (K^n)^{\otimes d})$),
this file formalizes:
1. The product decomposition $W_\mu \cong \prod_{k \in \mathbb{N}} S_{n_k}$.
2. Triviality of the $S_{n_0}$-factor on $V_n(\lambda)_\mu$.
3. Stabilization of $V_n(\lambda)_\mu$ as a $W_\mu^+$-representation when padding $\mu$ with zeros.
4. The split wreath-product exact sequence $1 \to S_\mu \to N_\mu \to W_\mu^+ \to 1$.
5. Gay's theorem: $V_n(\lambda)_\mu \cong_{W_\mu^+} \mathrm{Hom}_{S_\mu}(S^\lambda, K)$.
6. Plethysm / Frobenius reciprocity:
   $\mathrm{Hom}_{W_\mu^+}(U, V_n(\lambda)_\mu) \cong \mathrm{Hom}_{S_d}(S^\lambda, \mathrm{CoInd}_{N_\mu}^{S_d}(\mathrm{Infl}(U)^*))$,
   and the Kostant--Gay special case $\mu = (1^d, 0^{n-d})$ giving $V_n(\lambda)_\mu \cong_{S_d} (S^\lambda)^*$.
-/

/-- An integer partition of `d` represented as a weakly decreasing list of positive parts. -/
structure Partition (d : ℕ) where
  parts : List ℕ
  pos : ∀ p ∈ parts, 0 < p
  antitone : parts.Pairwise (· ≥ ·)
  sum_eq : parts.sum = d

/-- Row and column coordinates `(row, col)` of the `k`-th box in the row-major Young diagram. -/
def cellOfParts : List ℕ → ℕ → ℕ × ℕ
  | [], _ => (0, 0)
  | p :: ps, k =>
    if k < p then (0, k)
    else
      let rc := cellOfParts ps (k - p)
      (rc.1 + 1, rc.2)

/-- Left regular action of `S_d` on the group algebra `Equiv.Perm (Fin d) → K`. -/
def leftRegAct (K : Type*) {d : ℕ} (π : Equiv.Perm (Fin d))
    (f : Equiv.Perm (Fin d) → K) : Equiv.Perm (Fin d) → K :=
  fun τ => f (π⁻¹ * τ)

/-- The Young symmetrizer `c_λ = ∑_{π ∈ R_λ, σ ∈ C_λ} sgn(σ) π σ` in `K[S_d]`. -/
noncomputable def youngSymm (K : Type*) [CommRing K] {d : ℕ} (lam : Partition d) :
    Equiv.Perm (Fin d) → K :=
  fun τ =>
    ∑ π : Equiv.Perm (Fin d),
      if (∀ t : Fin d, (cellOfParts lam.parts (π t).val).1 = (cellOfParts lam.parts t.val).1) ∧
         (∀ t : Fin d, (cellOfParts lam.parts ((π⁻¹ * τ) t).val).2 = (cellOfParts lam.parts t.val).2) then
        ((Equiv.Perm.sign (π⁻¹ * τ) : ℤ) : K)
      else 0

/-- The Specht module `S^λ = K[S_d] c_λ` as a `K`-submodule of `K[S_d]`. -/
noncomputable def SpechtModule (K : Type*) [CommRing K] {d : ℕ} (lam : Partition d) :
    Submodule K (Equiv.Perm (Fin d) → K) :=
  Submodule.span K (Set.range fun π : Equiv.Perm (Fin d) => leftRegAct K π (youngSymm K lam))

/-- Left `S_d`-action on the Specht module `S^λ`. -/
noncomputable def spechtAct (K : Type*) [CommRing K] {d : ℕ} (lam : Partition d)
    (π : Equiv.Perm (Fin d)) (x : SpechtModule K lam) : SpechtModule K lam :=
  ⟨leftRegAct K π x.1, by
    have hlin : ∀ v ∈ SpechtModule K lam, leftRegAct K π v ∈ SpechtModule K lam := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨ρ, rfl⟩
        refine Submodule.subset_span ⟨π * ρ, ?_⟩
        funext τ
        simp [leftRegAct, mul_assoc]
      · exact (SpechtModule K lam).zero_mem
      · intro a b _ _ ha hb
        exact (SpechtModule K lam).add_mem ha hb
      · intro c a _ ha
        exact (SpechtModule K lam).smul_mem c ha
    exact hlin x.1 x.2⟩

/-- Content (multiplicity vector) of a word `w : Fin d → Fin n`. -/
def wordContent {d n : ℕ} (w : Fin d → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun t : Fin d => w t = i).card

/-- Words of length `d` in alphabet `Fin n` having exact content `μ`. -/
abbrev WeightWord {d n : ℕ} (μ : Fin n → ℕ) : Type :=
  {w : Fin d → Fin n // wordContent w = μ}

/-- The `μ`-weight space `(K^n)^{⊗ d}_μ` of the tensor power `T_n^d`. -/
abbrev TensorWeightSpace (K : Type*) {d n : ℕ} (μ : Fin n → ℕ) : Type _ :=
  WeightWord (d := d) μ → K

/-- Left `S_d`-action on `(K^n)^{⊗ d}_μ` by pre-composition on words. -/
def tensorSdAct (K : Type*) {d n : ℕ} (μ : Fin n → ℕ)
    (τ : Equiv.Perm (Fin d)) (f : TensorWeightSpace K (d := d) μ) :
    TensorWeightSpace K (d := d) μ :=
  fun w => f ⟨w.1 ∘ τ, by
    funext i
    trans wordContent w.1 i
    · unfold wordContent
      refine Finset.card_bij (fun t _ => τ t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ht ⊢
        exact ht
      · intro t1 _ t2 _ h
        exact τ.injective h
      · intro s hs
        refine ⟨τ⁻¹ s, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hs ⊢
        simpa using hs
    · exact congrFun w.2 i⟩

/-- The weight stabilizer `W_μ = {σ ∈ S_n | μ ∘ σ = μ}`. -/
def WeightStab {n : ℕ} (μ : Fin n → ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ i : Fin n, μ (σ i) = μ i}
  mul_mem' h1 h2 i := by rw [Equiv.Perm.mul_apply, h1, h2]
  one_mem' _ := rfl
  inv_mem' := fun {σ} h i => by
    have h' := h (σ⁻¹ i)
    simpa using h'.symm

/-- The zero-part factor `S_{n_0} ≤ W_μ` fixing all indices with `μ i ≠ 0`. -/
def ZeroPartStab {n : ℕ} (μ : Fin n → ℕ) : Subgroup (WeightStab μ) where
  carrier := {σ | ∀ i : Fin n, μ i ≠ 0 → σ.1 i = i}
  mul_mem' := fun {σ τ} h1 h2 i hi => by
    change σ.1 (τ.1 i) = i
    rw [h2 i hi, h1 i hi]
  one_mem' _ _ := rfl
  inv_mem' := fun {σ} h i hi => by
    have h' := h i hi
    change (σ.1 : Equiv.Perm (Fin n))⁻¹ i = i
    exact (Equiv.Perm.inv_eq_iff_eq).2 h'.symm

/-- The nonzero-part factor `W_μ^+ = S_{n_1} × S_{n_2} × ... ≤ W_μ` fixing all `i` with `μ i = 0`. -/
def PosPartStab {n : ℕ} (μ : Fin n → ℕ) : Subgroup (WeightStab μ) where
  carrier := {σ | ∀ i : Fin n, μ i = 0 → σ.1 i = i}
  mul_mem' := fun {σ τ} h1 h2 i hi => by
    change σ.1 (τ.1 i) = i
    rw [h2 i hi, h1 i hi]
  one_mem' _ _ := rfl
  inv_mem' := fun {σ} h i hi => by
    have h' := h i hi
    change (σ.1 : Equiv.Perm (Fin n))⁻¹ i = i
    exact (Equiv.Perm.inv_eq_iff_eq).2 h'.symm

/-- Left `W_μ`-action on `(K^n)^{⊗ d}_μ` by post-composition on words. -/
def tensorWAct (K : Type*) {d n : ℕ} (μ : Fin n → ℕ)
    (σ : WeightStab μ) (f : TensorWeightSpace K (d := d) μ) :
    TensorWeightSpace K (d := d) μ :=
  fun w => f ⟨fun t => (σ.1 : Equiv.Perm (Fin n))⁻¹ (w.1 t), by
    funext i
    trans wordContent w.1 (σ.1 i)
    · unfold wordContent
      congr 1
      ext t
      simp [Equiv.symm_apply_eq]
    · rw [congrFun w.2 (σ.1 i), σ.2 i]⟩

/-- A `G`-equivariant `K`-linear map with respect to explicit actions `actM` and `actN`. -/
structure EquivLinearMap {G K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (actM : G → M → M) (actN : G → N → N) where
  toLinearMap : M →ₗ[K] N
  map_act : ∀ g x, toLinearMap (actM g x) = actN g (toLinearMap x)

/-- A `G`-equivariant `K`-linear isomorphism. -/
structure EquivLinearEquiv {G K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (actM : G → M → M) (actN : G → N → N) where
  toLinearEquiv : M ≃ₗ[K] N
  map_act : ∀ g x, toLinearEquiv (actM g x) = actN g (toLinearEquiv x)

/-- The `μ`-weight space `V_n(λ)_μ = Hom_{S_d}(S^λ, (K^n)^{⊗ d}_μ)` as a `K`-submodule. -/
noncomputable def WeightSpace (K : Type*) [CommRing K] {d n : ℕ}
    (lam : Partition d) (μ : Fin n → ℕ) :
    Submodule K (SpechtModule K lam →ₗ[K] TensorWeightSpace K (d := d) μ) where
  carrier := {φ | ∀ τ x, φ (spechtAct K lam τ x) = tensorSdAct K μ τ (φ x)}
  zero_mem' _ _ := rfl
  add_mem' h1 h2 τ x := by
    simp only [LinearMap.add_apply, h1 τ x, h2 τ x]; rfl
  smul_mem' c _ h τ x := by
    simp only [LinearMap.smul_apply, h τ x]; rfl

/-- Left `W_μ`-action on `V_n(λ)_μ` induced by the commuting `W_μ`-action on `(K^n)^{⊗ d}_μ`. -/
noncomputable def weightSpaceAct (K : Type*) [CommRing K] {d n : ℕ}
    {lam : Partition d} {μ : Fin n → ℕ}
    (σ : WeightStab μ) (φ : WeightSpace K lam μ) : WeightSpace K lam μ :=
  ⟨{ toFun := fun x => tensorWAct K μ σ (φ.1 x)
     map_add' := fun x y => by funext w; simp [tensorWAct]
     map_smul' := fun c x => by funext w; simp [tensorWAct] },
   fun τ x => by
     change tensorWAct K μ σ (φ.1 (spechtAct K lam τ x)) =
       tensorSdAct K μ τ (tensorWAct K μ σ (φ.1 x))
     rw [φ.2 τ x]
     funext w
     rfl⟩

/-- Restricted `W_μ^+`-action on `V_n(λ)_μ`. -/
noncomputable def weightSpacePosAct (K : Type*) [CommRing K] {d n : ℕ}
    {lam : Partition d} {μ : Fin n → ℕ}
    (σ : PosPartStab μ) (φ : WeightSpace K lam μ) : WeightSpace K lam μ :=
  weightSpaceAct K σ.1 φ

/-- Padding a weight `μ : Fin n → ℕ` with `m` trailing zeros. -/
def padZero {n : ℕ} (μ : Fin n → ℕ) (m : ℕ) : Fin (n + m) → ℕ :=
  fun i => if h : i.val < n then μ ⟨i.val, h⟩ else 0

/-- Canonical embedding `W_μ^+ →* W_{padZero μ m}^+` acting trivially on the `m` added zero slots. -/
def padPosStab {n : ℕ} (μ : Fin n → ℕ) (m : ℕ) :
    PosPartStab μ →* PosPartStab (padZero μ m) where
  toFun σ :=
    ⟨⟨{ toFun := fun i => if h : i.val < n then ⟨(σ.1.1 ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (σ.1.1 ⟨i.val, h⟩).isLt (Nat.le_add_right n m)⟩ else i
        invFun := fun i => if h : i.val < n then ⟨((σ.1.1 : Equiv.Perm (Fin n))⁻¹ ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le ((σ.1.1 : Equiv.Perm (Fin n))⁻¹ ⟨i.val, h⟩).isLt (Nat.le_add_right n m)⟩ else i
        left_inv := fun i => by by_cases h : i.val < n <;> simp [h]
        right_inv := fun i => by by_cases h : i.val < n <;> simp [h] },
      fun i => by
        by_cases h : i.val < n
        · simp [padZero, h, σ.1.2 ⟨i.val, h⟩]
        · simp [padZero, h]⟩,
    fun i hi => by
      by_cases h : i.val < n
      · simp only [padZero, h, ↓reduceDIte] at hi
        ext
        simp [h, σ.2 ⟨i.val, h⟩ hi]
      · simp [h]⟩
  map_one' := by
    ext i
    by_cases h : i.val < n <;> simp
  map_mul' σ1 σ2 := by
    ext i
    by_cases h : i.val < n <;> simp [h]

/-- Prefix sums `∑_{j < i} μ j` used to define the canonical word of content `μ`. -/
def prefixSum {n : ℕ} (μ : Fin n → ℕ) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n => j.val < i).sum μ

/-- The canonical non-decreasing word `w_μ : Fin d → Fin n` of content `μ`. -/
def canonWordFun {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) (t : Fin d) : Fin n :=
  ⟨(Finset.univ.filter fun i : Fin n => prefixSum μ (i.val + 1) ≤ t.val).card, by
    have hlt : (Finset.univ.filter fun i : Fin n => prefixSum μ (i.val + 1) ≤ t.val).card < n := by
      have hsub : (Finset.univ.filter fun i : Fin n => prefixSum μ (i.val + 1) ≤ t.val) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, ?_⟩
        intro heq
        have hn0 : 0 < n := by
          by_contra hn0
          have : n = 0 := Nat.eq_zero_of_not_pos hn0
          subst this
          simp at hμ
          have := t.isLt; omega
        let last : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
        have hmem : last ∈ Finset.univ.filter (fun i : Fin n => prefixSum μ (i.val + 1) ≤ t.val) := by
          rw [heq]; exact Finset.mem_univ _
        have hle : prefixSum μ (last.val + 1) ≤ t.val := (Finset.mem_filter.1 hmem).2
        have hfull : prefixSum μ (last.val + 1) = d := by
          unfold prefixSum
          have hlast : last.val + 1 = n := Nat.sub_add_cancel hn0
          rw [hlast]
          have : (Finset.univ.filter fun j : Fin n => j.val < n) = Finset.univ := by
            ext j; simp
          rw [this, hμ]
        exact Nat.not_lt_of_ge (hfull ▸ hle) t.isLt
      simpa using Finset.card_lt_card hsub
    exact hlt⟩

/-- The Young subgroup `S_μ ≤ S_d` stabilizing the canonical word `w_μ`. -/
def YoungSubgroup {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    Subgroup (Equiv.Perm (Fin d)) where
  carrier := {τ | ∀ t : Fin d, canonWordFun μ hμ (τ t) = canonWordFun μ hμ t}
  mul_mem' h1 h2 t := by rw [Equiv.Perm.mul_apply, h1, h2]
  one_mem' _ := rfl
  inv_mem' := fun {τ} h t => by
    have h' := h (τ⁻¹ t)
    simpa using h'.symm

/-- The wreath-product normalizer `N_μ ≤ S_d` of `S_μ` corresponding to `W_μ^+`. -/
def WreathNormalizer {d n : ℕ} (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    Subgroup (Equiv.Perm (Fin d)) where
  carrier := {τ | ∃ σ : PosPartStab μ, ∀ t : Fin d, canonWordFun μ hμ (τ t) = σ.1.1 (canonWordFun μ hμ t)}
  mul_mem' := by
    rintro τ1 τ2 ⟨σ1, h1⟩ ⟨σ2, h2⟩
    refine ⟨σ1 * σ2, fun t => ?_⟩
    rw [Equiv.Perm.mul_apply, h1, h2]
    rfl
  one_mem' := ⟨1, fun _ => rfl⟩
  inv_mem' := by
    rintro τ ⟨σ, h⟩
    refine ⟨σ⁻¹, fun t => ?_⟩
    have h' := h (τ⁻¹ t)
    simp at h'
    have h'' := congrArg (fun x => (σ.1.1 : Equiv.Perm (Fin n))⁻¹ x) h'
    simpa using h''.symm

/-- The `S_μ`-invariant dual `Hom_{S_μ}(S^λ, K)` as a `K`-submodule of `(S^λ)^*`. -/
noncomputable def YoungInvariantDual (K : Type*) [CommRing K] {d n : ℕ} (lam : Partition d)
    (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d) :
    Submodule K (SpechtModule K lam →ₗ[K] K) where
  carrier := {f | ∀ τ : YoungSubgroup μ hμ, ∀ x, f (spechtAct K lam τ.1 x) = f x}
  zero_mem' _ _ := rfl
  add_mem' h1 h2 τ x := by
    simp only [LinearMap.add_apply, h1 τ x, h2 τ x]
  smul_mem' c _ h τ x := by
    simp only [LinearMap.smul_apply, h τ x]

/-- A linear `G`-representation packaged with its `K`-linear action axioms. -/
structure LinearRep (G K U : Type*) [Group G] [CommRing K] [AddCommGroup U] [Module K U] where
  act : G → U → U
  act_one : ∀ u, act 1 u = u
  act_mul : ∀ g1 g2 u, act (g1 * g2) u = act g1 (act g2 u)
  act_add : ∀ g u v, act g (u + v) = act g u + act g v
  act_smul : ∀ g (c : K) u, act g (c • u) = c • act g u

/-- Coinduced `S_d`-module `CoInd_{N}^{S_d}(W)` as a `K`-submodule of `S_d → W`. -/
def CoIndSpace (d : ℕ) (N : Subgroup (Equiv.Perm (Fin d))) (K W : Type*)
    [CommRing K] [AddCommGroup W] [Module K W] (R : LinearRep N K W) :
    Submodule K (Equiv.Perm (Fin d) → W) where
  carrier := {f | ∀ (η : N) (τ : Equiv.Perm (Fin d)), f (η.1 * τ) = R.act η (f τ)}
  zero_mem' η _ := by
    have h0 : R.act η 0 = 0 := by simpa using R.act_smul η 0 0
    exact h0.symm
  add_mem' h1 h2 η τ := by
    simp only [Pi.add_apply, h1 η τ, h2 η τ, R.act_add]
  smul_mem' c _ h η τ := by
    simp only [Pi.smul_apply, h η τ, R.act_smul]

/-- Left `S_d`-action on `CoInd_{N}^{S_d}(W)` by right multiplication in the argument. -/
def coIndAct {d : ℕ} {N : Subgroup (Equiv.Perm (Fin d))} {K W : Type*}
    [CommRing K] [AddCommGroup W] [Module K W] {R : LinearRep N K W}
    (τ1 : Equiv.Perm (Fin d)) (f : CoIndSpace d N K W R) : CoIndSpace d N K W R :=
  ⟨fun τ2 => f.1 (τ2 * τ1), fun η τ2 => by dsimp only; rw [mul_assoc, f.2]⟩

/-- Dual representation `U^* = Hom_K(U, K)` inflated along a group homomorphism `π : N →* G`. -/
def dualInflRep {G N K U : Type*} [Group G] [Group N] [CommRing K]
    [AddCommGroup U] [Module K U]
    (π : N →* G) (R : LinearRep G K U) : LinearRep N K (U →ₗ[K] K) where
  act η α :=
    { toFun := fun u => α (R.act (π η)⁻¹ u)
      map_add' := fun u v => by rw [R.act_add, map_add]
      map_smul' := fun c u => by simp [R.act_smul] }
  act_one α := by ext u; simp [R.act_one]
  act_mul η1 η2 α := by
    ext u
    change α (R.act (π (η1 * η2))⁻¹ u) = α (R.act (π η2)⁻¹ (R.act (π η1)⁻¹ u))
    rw [map_mul, mul_inv_rev, R.act_mul]
  act_add _ _ _ := by ext u; rfl
  act_smul _ _ _ := by ext u; rfl

/-- The weight `(1^d, 0^{n-d})` for `d ≤ n`. -/
def oneWeight (d n : ℕ) : Fin n → ℕ :=
  fun i => if i.val < d then 1 else 0

/-- Contragredient `S_d`-action on the dual Specht module `(S^λ)^* = Hom_K(S^λ, K)`. -/
noncomputable def spechtDualAct (K : Type*) [CommRing K] {d : ℕ} (lam : Partition d)
    (τ : Equiv.Perm (Fin d)) (α : SpechtModule K lam →ₗ[K] K) : SpechtModule K lam →ₗ[K] K where
  toFun x := α (spechtAct K lam τ⁻¹ x)
  map_add' x y := by
    have h : spechtAct K lam τ⁻¹ (x + y) = spechtAct K lam τ⁻¹ x + spechtAct K lam τ⁻¹ y := by
      apply Subtype.ext; funext ρ; rfl
    rw [h, map_add]
  map_smul' c x := by
    have h : spechtAct K lam τ⁻¹ (c • x) = c • spechtAct K lam τ⁻¹ x := by
      apply Subtype.ext; funext ρ; rfl
    simp [h]

/--
Complete structural characterization of the weight-stabilizer action on `V_n(λ)_μ` (mo-260441):
1. `W_μ ≃* ∏_{k : ℕ} Perm {i : Fin n // μ i = k}` (product of symmetric groups `S_{n_k}`).
2. The `S_{n_0}` factor acts trivially on `V_n(λ)_μ`.
3. Padding `μ` with `m` zeros induces a `W_μ^+`-equivariant linear isomorphism
   `V_n(λ)_μ ≃ₗ[K] V_{n+m}(λ)_{μ'}` (stabilization in `n`).
4. There exists a surjective wreath projection `π : N_μ →* W_μ^+` with kernel `S_μ` and a
   group-homomorphism section `s : W_μ^+ →* N_μ` (`N_μ ≅ S_μ ⋊ W_μ^+`).
5. Gay's theorem: with `W_μ^+` acting on `Hom_{S_μ}(S^λ, K)` via `s`, there is a `W_μ^+`-equivariant
   `K`-linear isomorphism `V_n(λ)_μ ≃ₗ[K] Hom_{S_μ}(S^λ, K)`.
6. Plethysm / Frobenius reciprocity: for every `K`-linear `W_μ^+`-representation `U`,
   `Hom_{W_μ^+}(U, V_n(λ)_μ) ≃ Hom_{S_d}(S^λ, CoInd_{N_μ}^{S_d}(Infl_π(U)^*))`.
7. Kostant--Gay special case: for `d ≤ n` and `μ = (1^d, 0^{n-d})`, there is an `S_d`-equivariant
   `K`-linear isomorphism `V_n(λ)_{(1^d, 0^{n-d})} ≃ₗ[K] (S^λ)^*`.
-/
theorem main :
    ∀ {K : Type} [Field K] [CharZero K] {d n : ℕ}
      (lam : Partition d) (μ : Fin n → ℕ) (hμ : (∑ i : Fin n, μ i) = d),
      -- (1) Decomposition W_μ ≅ ∏_k S_{n_k}
      Nonempty (WeightStab μ ≃* ∀ k : ℕ, Equiv.Perm {i : Fin n // μ i = k}) ∧
      -- (2) Triviality of S_{n_0} on V_n(λ)_μ
      (∀ (σ : ZeroPartStab μ) (φ : WeightSpace K lam μ), weightSpaceAct K σ.1 φ = φ) ∧
      -- (3) Stabilization in n under padding by m zeros
      (∀ m : ℕ,
        Nonempty (EquivLinearEquiv (K := K)
          (weightSpacePosAct K (lam := lam) (μ := μ))
          (fun σ : PosPartStab μ => weightSpacePosAct K (lam := lam) (padPosStab μ m σ)))) ∧
      -- (4)-(6) Split wreath exact sequence, Gay's theorem, and Plethysm Frobenius reciprocity
      (∃ (π : WreathNormalizer μ hμ →* PosPartStab μ)
         (s : PosPartStab μ →* WreathNormalizer μ hμ),
        Function.Surjective π ∧
        (∀ τ : WreathNormalizer μ hμ, π τ = 1 ↔ τ.1 ∈ YoungSubgroup μ hμ) ∧
        (∀ σ : PosPartStab μ, π (s σ) = σ) ∧
        Nonempty (EquivLinearEquiv (K := K)
          (weightSpacePosAct K (lam := lam) (μ := μ))
          (fun (σ : PosPartStab μ) (α : YoungInvariantDual K lam μ hμ) =>
            ⟨{ toFun := fun x => α.1 (spechtAct K lam (s σ).1⁻¹ x)
               map_add' := fun x y => by
                 have h : spechtAct K lam (s σ).1⁻¹ (x + y) =
                     spechtAct K lam (s σ).1⁻¹ x + spechtAct K lam (s σ).1⁻¹ y :=
                   Subtype.ext rfl
                 rw [h, map_add]
               map_smul' := fun c x => by
                 have h : spechtAct K lam (s σ).1⁻¹ (c • x) = c • spechtAct K lam (s σ).1⁻¹ x :=
                   Subtype.ext rfl
                 simp [h] },
             fun τ x => by
               have hconj : (s σ).1⁻¹ * τ.1 * (s σ).1 ∈ YoungSubgroup μ hμ := by
                 intro t
                 have hsinv := (s σ)⁻¹.2
                 rcases hsinv with ⟨σ', hσ'⟩
                 have hτ := τ.2
                 have h1 := hσ' (τ.1 ((s σ).1 t))
                 have h2 := hτ ((s σ).1 t)
                 have h3 := hσ' ((s σ).1 t)
                 change canonWordFun μ hμ ((s σ).1⁻¹ (τ.1 ((s σ).1 t))) = canonWordFun μ hμ t
                 change canonWordFun μ hμ ((s σ).1⁻¹ (τ.1 ((s σ).1 t))) =
                   σ'.1.1 (canonWordFun μ hμ (τ.1 ((s σ).1 t))) at h1
                 change canonWordFun μ hμ ((s σ).1⁻¹ ((s σ).1 t)) =
                   σ'.1.1 (canonWordFun μ hμ ((s σ).1 t)) at h3
                 simp at h3
                 rw [h1, h2, ← h3]
               have hstep : spechtAct K lam (s σ).1⁻¹ (spechtAct K lam τ.1 x) =
                   spechtAct K lam ((s σ).1⁻¹ * τ.1 * (s σ).1) (spechtAct K lam (s σ).1⁻¹ x) := by
                 apply Subtype.ext; funext ρ
                 simp [spechtAct, leftRegAct, mul_assoc]
               change α.1 (spechtAct K lam (s σ).1⁻¹ (spechtAct K lam τ.1 x)) =
                 α.1 (spechtAct K lam (s σ).1⁻¹ x)
               rw [hstep]
               exact α.2 ⟨_, hconj⟩ (spechtAct K lam (s σ).1⁻¹ x)⟩)) ∧
        (∀ {U : Type} [AddCommGroup U] [Module K U] (R : LinearRep (PosPartStab μ) K U),
          Nonempty (EquivLinearMap (K := K) R.act (weightSpacePosAct K (lam := lam) (μ := μ)) ≃
            EquivLinearMap (K := K) (spechtAct K lam)
              (coIndAct (R := dualInflRep π R))))) ∧
      -- (7) Kostant--Gay special case μ = (1^d, 0^{n-d}) for d ≤ n
      (∀ (hdn : d ≤ n),
        Nonempty (EquivLinearEquiv (K := K)
          (fun τ : Equiv.Perm (Fin d) =>
            weightSpaceAct K (lam := lam) (μ := oneWeight d n)
              ⟨{ toFun := fun i => if h : i.val < d then ⟨(τ ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (τ ⟨i.val, h⟩).isLt hdn⟩ else i
                 invFun := fun i => if h : i.val < d then ⟨(τ⁻¹ ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (τ⁻¹ ⟨i.val, h⟩).isLt hdn⟩ else i
                 left_inv := fun i => by by_cases h : i.val < d <;> simp [h]
                 right_inv := fun i => by by_cases h : i.val < d <;> simp [h] },
               fun i => by by_cases h : i.val < d <;> simp [oneWeight, h]⟩)
          (spechtDualAct K lam))) := by
  sorry

end OMA.S_mo_260441
