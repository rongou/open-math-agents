import OMAStatements.S_mo_200141
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Choose.Dvd

open OMA.S_mo_200141

namespace OMA_mo_200141_Proof

/-! ### Section 1: `EquivRep` algebra and nilpotent Jordan-block splitting -/

private lemma q0 (K : Type*) [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] (σ : V →ₗ[K] V) : EquivRep K σ σ :=
  ⟨⟨LinearEquiv.refl K V, fun _ => rfl⟩⟩

private lemma q1 {K : Type*} [Field K] {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {σV : V →ₗ[K] V} {σW : W →ₗ[K] W} (h : EquivRep K σV σW) : EquivRep K σW σV := by
  rcases h with ⟨⟨e, he⟩⟩
  refine ⟨⟨e.symm, fun w => ?_⟩⟩
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

private lemma q2 {K : Type*} [Field K] {U V W : Type*}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {σU : U →ₗ[K] U} {σV : V →ₗ[K] V} {σW : W →ₗ[K] W}
    (h1 : EquivRep K σU σV) (h2 : EquivRep K σV σW) : EquivRep K σU σW := by
  rcases h1 with ⟨⟨e1, he1⟩⟩
  rcases h2 with ⟨⟨e2, he2⟩⟩
  exact ⟨⟨e1.trans e2, fun u => by simp [he1, he2]⟩⟩

private lemma q3 {K : Type*} [Field K] {V₁ V₂ W₁ W₂ : Type*}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂]
    {σV₁ : V₁ →ₗ[K] V₁} {σV₂ : V₂ →ₗ[K] V₂} {σW₁ : W₁ →ₗ[K] W₁} {σW₂ : W₂ →ₗ[K] W₂}
    (h1 : EquivRep K σV₁ σW₁) (h2 : EquivRep K σV₂ σW₂) :
    EquivRep K (σV₁.prodMap σV₂) (σW₁.prodMap σW₂) := by
  rcases h1 with ⟨⟨e1, he1⟩⟩
  rcases h2 with ⟨⟨e2, he2⟩⟩
  refine ⟨⟨LinearEquiv.prodCongr e1 e2, fun ⟨v1, v2⟩ => Prod.ext (he1 v1) (he2 v2)⟩⟩

private lemma q4 {K : Type*} [Field K] {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (σV : V →ₗ[K] V) (σW : W →ₗ[K] W) :
    EquivRep K σV σW ↔ EquivRep K (σV - LinearMap.id) (σW - LinearMap.id) := by
  constructor
  · rintro ⟨⟨e, he⟩⟩
    exact ⟨⟨e, fun v => by simp [he]⟩⟩
  · rintro ⟨⟨e, he⟩⟩
    refine ⟨⟨e, fun v => ?_⟩⟩
    have h := he v
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub] at h
    exact sub_left_inj.mp h

private def q5 (K : Type*) [Field K] (d : ℕ) : (Fin d → K) →ₗ[K] (Fin d → K) :=
  jordanAction K d - LinearMap.id

private lemma q6 (K : Type*) [Field K] (d : ℕ) (v : Fin d → K) (i : Fin d) :
    q5 K d v i = if h : 0 < i.1 then v ⟨i.1 - 1, by omega⟩ else 0 := by
  simp [q5, jordanAction]

private lemma q7 (K : Type*) [Field K] (d k : ℕ) (v : Fin d → K) (i : Fin d) :
    (q5 K d ^ k) v i = if h : k ≤ i.1 then v ⟨i.1 - k, by omega⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, q6]
    by_cases h0 : 0 < i.1
    · simp only [h0, ↓reduceDIte]
      rw [ih ⟨i.1 - 1, by omega⟩]
      by_cases hk : k + 1 ≤ i.1
      · have hk' : k ≤ i.1 - 1 := by omega
        simp only [hk, hk', ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      · have hk' : ¬ (k ≤ i.1 - 1) := by omega
        simp [hk, hk']
    · have hk : ¬ (k + 1 ≤ i.1) := by omega
      simp [h0, hk]

private lemma q8 (K : Type*) [Field K] {d k : ℕ} (hdk : d ≤ k) :
    q5 K d ^ k = 0 := by
  apply LinearMap.ext; intro v; ext i
  rw [q7]
  have : ¬ (k ≤ i.1) := by omega
  simp [this]

private def q9 (K : Type*) [Field K] (p r : ℕ) :
    (Fin r → Fin p → K) →ₗ[K] (Fin r → Fin p → K) :=
  freeAction K p r - LinearMap.id

private lemma q10 (K : Type*) [Field K] (p r : ℕ) (f : Fin r → Fin p → K) (j : Fin r) :
    q9 K p r f j = q5 K p (f j) := rfl

private lemma q11 (K : Type*) [Field K] (p r k : ℕ)
    (f : Fin r → Fin p → K) (j : Fin r) :
    (q9 K p r ^ k) f j = (q5 K p ^ k) (f j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, q10, ih]

private lemma q12 (K : Type*) [Field K] (p r : ℕ) :
    q9 K p r ^ p = 0 := by
  apply LinearMap.ext; intro f; ext j i
  rw [q11, q8 K (le_refl p)]
  rfl

private lemma q13 (K : Type*) [Field K] {p : ℕ} (hp : 1 ≤ p) :
    Module.finrank K (LinearMap.range (q5 K p ^ (p - 1))) = 1 := by
  let last : Fin p := ⟨p - 1, by omega⟩
  have hrange : LinearMap.range (q5 K p ^ (p - 1)) =
      Submodule.span K ({Pi.single last (1 : K)} : Set (Fin p → K)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨v ⟨0, hp⟩, ?_⟩
      ext i
      rw [q7]
      by_cases hi : i = last
      · subst hi
        simp only [last, le_refl, ↓reduceDIte, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        congr 1; apply Fin.ext; dsimp; omega
      · have hnot : ¬ (p - 1 ≤ i.1) := by
          intro hle; apply hi; apply Fin.ext; dsimp [last]; omega
        simp [hnot, hi]
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single ⟨0, hp⟩ 1, ?_⟩
      ext i
      rw [q7]
      by_cases hi : i = last
      · subst hi
        simp only [last, le_refl, ↓reduceDIte, Pi.single_eq_same]
        have h0 : (⟨p - 1 - (p - 1), by omega⟩ : Fin p) = ⟨0, hp⟩ := by
          apply Fin.ext; dsimp; omega
        rw [h0, Pi.single_eq_same]
      · have hnot : ¬ (p - 1 ≤ i.1) := by
          intro hle; apply hi; apply Fin.ext; dsimp [last]; omega
        simp [hnot, hi]
  rw [hrange]
  exact finrank_span_singleton (fun h => (one_ne_zero : (1 : K) ≠ 0) (by have := congrFun h last; simp at this))

private lemma q14 (K : Type*) [Field K] {p : ℕ} (hp : 1 ≤ p) (r : ℕ) :
    Module.finrank K (LinearMap.range (q9 K p r ^ (p - 1))) = r := by
  let last : Fin p := ⟨p - 1, by omega⟩
  let e : (Fin r → K) →ₗ[K] LinearMap.range (q9 K p r ^ (p - 1)) :=
    { toFun := fun c => ⟨fun j => Pi.single last (c j), by
        refine ⟨fun j => Pi.single ⟨0, hp⟩ (c j), ?_⟩
        ext j i
        rw [q11, q7]
        by_cases hi : i = last
        · subst hi
          simp only [last, le_refl, ↓reduceDIte, Pi.single_eq_same]
          have h0 : (⟨p - 1 - (p - 1), by omega⟩ : Fin p) = ⟨0, hp⟩ := by
            apply Fin.ext; dsimp; omega
          rw [h0, Pi.single_eq_same]
        · have hnot : ¬ (p - 1 ≤ i.1) := by
            intro hle; apply hi; apply Fin.ext; dsimp [last]; omega
          simp [hnot, hi]⟩
      map_add' := fun u v => by
        apply Subtype.ext; ext j i; simp [Pi.single_add]
      map_smul' := fun a v => by
        apply Subtype.ext; ext j i; by_cases hi : i = last <;> simp [hi] }
  have he_bij : Function.Bijective e := by
    constructor
    · intro u v huv
      ext j
      have h := congrFun (congrFun (congrArg Subtype.val huv) j) last
      simpa [e] using h
    · rintro ⟨_, ⟨f, rfl⟩⟩
      refine ⟨fun j => f j ⟨0, hp⟩, ?_⟩
      apply Subtype.ext; ext j i
      change (Pi.single last (f j ⟨0, hp⟩) : Fin p → K) i = (q9 K p r ^ (p - 1)) f j i
      rw [q11, q7]
      by_cases hi : i = last
      · subst hi
        simp only [last, le_refl, ↓reduceDIte, Pi.single_eq_same]
        congr 1; apply Fin.ext; dsimp; omega
      · have hnot : ¬ (p - 1 ≤ i.1) := by
          intro hle; apply hi; apply Fin.ext; dsimp [last]; omega
        simp [hnot, hi]
  rw [← (LinearEquiv.ofBijective e he_bij).finrank_eq, Module.finrank_fin_fun]

private lemma q15 {K : Type*} [Field K] {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {TV : V →ₗ[K] V} {TW : W →ₗ[K] W} (h : EquivRep K TV TW) (k : ℕ) :
    Module.finrank K (LinearMap.range (TV ^ k)) = Module.finrank K (LinearMap.range (TW ^ k)) := by
  rcases h with ⟨⟨e, he⟩⟩
  have hpow : ∀ m (v : V), e ((TV ^ m) v) = (TW ^ m) (e v) := by
    intro m; induction m with
    | zero => intro v; rfl
    | succ m ih =>
      intro v
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, he, ih]
  have hmap : Submodule.map e.toLinearMap (LinearMap.range (TV ^ k)) = LinearMap.range (TW ^ k) := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨e v, (hpow k v).symm⟩
    · rintro ⟨v, rfl⟩; refine ⟨(TV ^ k) (e.symm v), ⟨e.symm v, rfl⟩, ?_⟩
      rw [hpow k (e.symm v), e.apply_symm_apply]
  rw [← hmap]
  exact (e.submoduleMap (LinearMap.range (TV ^ k))).finrank_eq

private lemma q16 {K : Type*} [Field K] {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (TV : V →ₗ[K] V) (TW : W →ₗ[K] W) (k : ℕ) :
    Module.finrank K (LinearMap.range ((TV.prodMap TW) ^ k)) =
      Module.finrank K (LinearMap.range (TV ^ k)) +
      Module.finrank K (LinearMap.range (TW ^ k)) := by
  have hpow : (TV.prodMap TW) ^ k = (TV ^ k).prodMap (TW ^ k) := by
    induction k with
    | zero => apply LinearMap.ext; rintro ⟨v, w⟩; rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', pow_succ', ih]
      apply LinearMap.ext; rintro ⟨v, w⟩; rfl
  rw [hpow, LinearMap.range_prodMap]
  let eProd : ↥((TV ^ k).range.prod (TW ^ k).range) ≃ₗ[K] ↥(TV ^ k).range × ↥(TW ^ k).range :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [eProd.finrank_eq, Module.finrank_prod]

/-- **Claim 1 (Injectivity of `J_p`)**: Any `w : V` with `T ^ (p - 1) w ≠ 0` (where `T ^ p = 0`)
generates a `T`-invariant direct summand of `V` isomorphic to `J_p`. -/
private lemma q17 {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p)
    {V : Type*} [AddCommGroup V] [Module K V] (T : V →ₗ[K] V) (hTp : T ^ p = 0)
    (w : V) (hw : (T ^ (p - 1)) w ≠ 0) :
    ∃ (W : Submodule K V) (hW : ∀ v ∈ W, T v ∈ W),
      EquivRep K T ((q5 K p).prodMap (T.restrict hW)) ∧
      ∃ (e : V ≃ₗ[K] (Fin p → K) × W),
        (∀ v, e (T v) = ((q5 K p).prodMap (T.restrict hW)) (e v)) ∧
        e ((T ^ (p - 1)) w) = (Pi.single ⟨p - 1, by omega⟩ 1, 0) ∧
        (∀ u : Fin p → K, e (∑ k : Fin p, u k • (T ^ k.1) w) = (u, 0)) := by
  classical
  -- Build a K-linear functional φ : V →ₗ[K] K with φ ((T ^ (p - 1)) w) = 1
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (Submodule.span K ({(T ^ (p - 1)) w} : Set V))
  let proj : V →ₗ[K] Submodule.span K ({(T ^ (p - 1)) w} : Set V) :=
    Submodule.projectionOnto _ _ hU
  let basis1 : (Submodule.span K ({(T ^ (p - 1)) w} : Set V)) ≃ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K V ((T ^ (p - 1)) w) hw).symm
  let φ : V →ₗ[K] K := basis1.toLinearMap.comp proj
  have hφ : φ ((T ^ (p - 1)) w) = 1 := by
    dsimp only [φ, proj, basis1]
    rw [LinearMap.comp_apply]
    have hmem : (T ^ (p - 1)) w ∈ Submodule.span K ({(T ^ (p - 1)) w} : Set V) :=
      Submodule.subset_span (Set.mem_singleton _)
    have hproj : Submodule.projectionOnto _ _ hU ((T ^ (p - 1)) w) = ⟨(T ^ (p - 1)) w, hmem⟩ :=
      Submodule.projectionOnto_apply_left hU ⟨(T ^ (p - 1)) w, hmem⟩
    rw [hproj]
    have h1 : (⟨(T ^ (p - 1)) w, hmem⟩ : Submodule.span K ({(T ^ (p - 1)) w} : Set V)) =
        LinearEquiv.toSpanNonzeroSingleton K V ((T ^ (p - 1)) w) hw 1 := by
      apply Subtype.ext; simp
    rw [h1]
    exact (LinearEquiv.toSpanNonzeroSingleton K V ((T ^ (p - 1)) w) hw).symm_apply_apply 1
  -- Embedding f : J_p →ₗ[K] V, e_k ↦ T^k w
  let f : (Fin p → K) →ₗ[K] V :=
    { toFun := fun x => ∑ k : Fin p, x k • (T ^ k.1) w
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
  have hf_eq : ∀ x, f (q5 K p x) = T (f x) := by
    intro x
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    have hstep : ∀ k : Fin p, T ((T ^ k.1) w) = (T ^ (k.1 + 1)) w := fun k => by
      rw [pow_succ', Module.End.mul_apply]
    simp_rw [hstep, q6]
    have h1 : ∑ k : Fin p, (if h : 0 < k.1 then x ⟨k.1 - 1, by omega⟩ else 0) • (T ^ k.1) w =
        ∑ k ∈ Finset.univ.filter (fun k : Fin p => 0 < k.1), x ⟨k.1 - 1, by omega⟩ • (T ^ k.1) w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : 0 < k.1 <;> simp [h]
    have h2 : ∑ k : Fin p, x k • (T ^ (k.1 + 1)) w =
        ∑ k ∈ Finset.univ.filter (fun k : Fin p => k.1 + 1 < p), x k • (T ^ (k.1 + 1)) w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : k.1 + 1 < p
      · simp [h]
      · have hkp : k.1 + 1 = p := by omega
        simp [hkp, hTp]
    rw [h1, h2]
    refine Finset.sum_bij (fun k hk => ⟨k.1 - 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      apply Fin.ext; have := congrArg Fin.val heq; dsimp at this; omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 + 1, hj⟩, by simp, by apply Fin.ext; dsimp⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hk1 : k.1 - 1 + 1 = k.1 := by omega
      rw [hk1]
  -- Retraction Ψ : V →ₗ[K] J_p, (Ψ v)_j = φ (T^(p - 1 - j) v)
  let Ψ : V →ₗ[K] (Fin p → K) :=
    { toFun := fun v j => φ ((T ^ (p - 1 - j.1)) v)
      map_add' := fun u v => by ext j; simp
      map_smul' := fun c v => by ext j; simp }
  have hΨ_eq : ∀ v, Ψ (T v) = q5 K p (Ψ v) := by
    intro v
    ext j
    rw [q6]
    dsimp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hj : 0 < j.1
    · simp only [hj, ↓reduceDIte]
      have hexp : p - 1 - j.1 + 1 = p - 1 - (j.1 - 1) := by omega
      rw [← Module.End.mul_apply, ← pow_succ, hexp]
    · simp only [hj, ↓reduceDIte]
      have hexp : p - 1 - j.1 + 1 = p := by omega
      rw [← Module.End.mul_apply, ← pow_succ, hexp, hTp, LinearMap.zero_apply, map_zero]
  -- Show Ψ ∘ f is injective (lower-triangular with 1s on diagonal)
  have hcomp_inj : Function.Injective (Ψ.comp f) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hex : ∃ k : ℕ, ∃ hk : k < p, x ⟨k, hk⟩ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hx0; ext i; exact hall i.1 i.2
    let k0 := Nat.find hex
    have hk0_spec := Nat.find_spec hex
    rcases hk0_spec with ⟨hk0_lt, hk0_ne⟩
    have hlt_zero : ∀ j : Fin p, j.1 < k0 → x j = 0 := by
      intro j hj
      by_contra hne
      exact Nat.find_min hex hj ⟨j.2, hne⟩
    have hval := congrFun hx ⟨k0, hk0_lt⟩
    simp only [LinearMap.comp_apply, Ψ, f, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    have hsum : ∑ k : Fin p, x k * φ ((T ^ (p - 1 - k0)) ((T ^ k.1) w)) = x ⟨k0, hk0_lt⟩ := by
      rw [Finset.sum_eq_single ⟨k0, hk0_lt⟩]
      · rw [← Module.End.mul_apply, ← pow_add]
        have hexp : p - 1 - k0 + k0 = p - 1 := by omega
        rw [hexp, hφ, mul_one]
      · intro k _ hne
        by_cases hlt : k.1 < k0
        · rw [hlt_zero k hlt, zero_mul]
        · have hgt : k0 < k.1 := by
            have : k.1 ≠ k0 := fun heq => hne (Fin.ext heq)
            omega
          rw [← Module.End.mul_apply, ← pow_add]
          have hge : p ≤ p - 1 - k0 + k.1 := by omega
          have hzero : T ^ (p - 1 - k0 + k.1) = 0 := by
            rw [← Nat.add_sub_of_le hge, pow_add, hTp, zero_mul]
          rw [hzero, LinearMap.zero_apply, map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hval
    exact hk0_ne hval
  have hcomp_bij : Function.Bijective (Ψ.comp f) :=
    (LinearMap.injective_iff_surjective.mp hcomp_inj) |> fun hsurj => ⟨hcomp_inj, hsurj⟩
  let gEquiv : (Fin p → K) ≃ₗ[K] (Fin p → K) := LinearEquiv.ofBijective (Ψ.comp f) hcomp_bij
  have hg_eq : ∀ x, gEquiv (q5 K p x) = q5 K p (gEquiv x) := fun x => by
    change Ψ (f (q5 K p x)) = q5 K p (Ψ (f x))
    rw [hf_eq, hΨ_eq]
  let π : V →ₗ[K] (Fin p → K) := gEquiv.symm.toLinearMap.comp Ψ
  have hπf : ∀ x, π (f x) = x := fun x => gEquiv.symm_apply_apply x
  have hπ_eq : ∀ v, π (T v) = q5 K p (π v) := fun v => by
    apply gEquiv.injective
    dsimp only [π]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, gEquiv.apply_symm_apply, hΨ_eq, hg_eq]
    congr 1
    exact (gEquiv.apply_symm_apply (Ψ v)).symm
  -- W = ker π is T-invariant and V ≃ J_p × W
  let W : Submodule K V := LinearMap.ker π
  have hW : ∀ v ∈ W, T v ∈ W := fun v hv => by
    simp only [W, LinearMap.mem_ker] at hv ⊢
    rw [hπ_eq, hv, map_zero]
  let toFun : V →ₗ[K] (Fin p → K) × W :=
    LinearMap.prod π
      { toFun := fun v => ⟨v - f (π v), by simp [W, LinearMap.mem_ker, hπf]⟩
        map_add' := fun u v => by apply Subtype.ext; simp [sub_add_sub_comm]
        map_smul' := fun c v => by apply Subtype.ext; simp [smul_sub] }
  let invFun : (Fin p → K) × W →ₗ[K] V :=
    f.comp (LinearMap.fst K (Fin p → K) W) + W.subtype.comp (LinearMap.snd K (Fin p → K) W)
  let e : V ≃ₗ[K] (Fin p → K) × W :=
    { toFun := toFun
      invFun := invFun
      map_add' := toFun.map_add
      map_smul' := toFun.map_smul
      left_inv := fun v => by simp [toFun, invFun]
      right_inv := fun ⟨x, ⟨v, hv⟩⟩ => by
        apply Prod.ext
        · simp [toFun, invFun, hπf, LinearMap.mem_ker.mp hv]
        · apply Subtype.ext
          simp [toFun, invFun, hπf, LinearMap.mem_ker.mp hv] }
  have he_eq : ∀ v, e (T v) = ((q5 K p).prodMap (T.restrict hW)) (e v) := by
    intro v
    apply Prod.ext
    · exact hπ_eq v
    · apply Subtype.ext
      change T v - f (π (T v)) = T (v - f (π v))
      rw [hπ_eq, hf_eq, map_sub]
  have he_last : e ((T ^ (p - 1)) w) = (Pi.single ⟨p - 1, by omega⟩ 1, 0) := by
    have hflast : f (Pi.single ⟨p - 1, by omega⟩ 1) = (T ^ (p - 1)) w := by
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ⟨p - 1, by omega⟩]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    apply Prod.ext
    · change π ((T ^ (p - 1)) w) = Pi.single ⟨p - 1, by omega⟩ 1
      rw [← hflast, hπf]
    · apply Subtype.ext
      change (T ^ (p - 1)) w - f (π ((T ^ (p - 1)) w)) = 0
      rw [← hflast, hπf, sub_self]
  have he_block : ∀ u : Fin p → K, e (∑ k : Fin p, u k • (T ^ k.1) w) = (u, 0) := by
    intro u
    apply Prod.ext
    · exact hπf u
    · apply Subtype.ext
      change f u - f (π (f u)) = 0
      rw [hπf, sub_self]
  exact ⟨W, hW, ⟨⟨e, he_eq⟩⟩, e, he_eq, he_last, he_block⟩

private lemma q18 (K : Type*) [Field K] (p r : ℕ) :
    EquivRep K ((q5 K p).prodMap (q9 K p r)) (q9 K p (r + 1)) := by
  let e : ((Fin p → K) × (Fin r → Fin p → K)) ≃ₗ[K] (Fin (r + 1) → Fin p → K) :=
    { toFun := fun ⟨v, f⟩ j => if h : j.1 < r then f ⟨j.1, h⟩ else v
      invFun := fun g => (g ⟨r, by omega⟩, fun j => g ⟨j.1, by omega⟩)
      map_add' := fun ⟨v1, f1⟩ ⟨v2, f2⟩ => by
        ext j i; by_cases h : j.1 < r <;> simp [h]
      map_smul' := fun c ⟨v, f⟩ => by
        ext j i; by_cases h : j.1 < r <;> simp [h]
      left_inv := fun ⟨v, f⟩ => by
        apply Prod.ext
        · simp
        · ext j i; simp [j.2]
      right_inv := fun g => by
        ext j i
        by_cases h : j.1 < r
        · simp [h]
        · have hj : j = ⟨r, by omega⟩ := Fin.ext (by have := j.2; dsimp; omega)
          simp [hj] }
  refine ⟨⟨e, fun ⟨v, f⟩ => ?_⟩⟩
  ext j i
  by_cases h : j.1 < r
  · simp [e, h, q10]
  · simp [e, h, q10]

private lemma q19 (K : Type*) [Field K] (p a b : ℕ) :
    EquivRep K ((q9 K p a).prodMap (q9 K p b)) (q9 K p (a + b)) := by
  induction a with
  | zero =>
    let e : ((Fin 0 → Fin p → K) × (Fin b → Fin p → K)) ≃ₗ[K] (Fin b → Fin p → K) :=
      { toFun := fun x => x.2
        invFun := fun f => (Fin.elim0, f)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨g, _⟩ => Prod.ext (funext fun i => Fin.elim0 i) rfl
        right_inv := fun _ => rfl }
    rw [zero_add]; exact ⟨⟨e, fun _ => rfl⟩⟩
  | succ a ih =>
    have h1 : EquivRep K (q9 K p (a + 1)) ((q5 K p).prodMap (q9 K p a)) :=
      q1 (q18 K p a)
    have h2 := q3 h1 (q0 K (q9 K p b))
    let assoc : (((Fin p → K) × (Fin a → Fin p → K)) × (Fin b → Fin p → K)) ≃ₗ[K]
        (Fin p → K) × ((Fin a → Fin p → K) × (Fin b → Fin p → K)) :=
      { toFun := fun ⟨⟨u, v⟩, w⟩ => (u, (v, w))
        invFun := fun ⟨u, ⟨v, w⟩⟩ => ((u, v), w)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h3 : EquivRep K (((q5 K p).prodMap (q9 K p a)).prodMap (q9 K p b))
        ((q5 K p).prodMap ((q9 K p a).prodMap (q9 K p b))) :=
      ⟨⟨assoc, fun _ => rfl⟩⟩
    have h4 := q3 (q0 K (q5 K p)) ih
    have h5 := q18 K p (a + b)
    have hadd : a + 1 + b = a + b + 1 := by omega
    rw [hadd]
    exact q2 h2 (q2 h3 (q2 h4 h5))

/-- **Claim 2**: Every finite-dimensional `(V, T)` with `T ^ p = 0` decomposes as
`M₀ × (Fin c → Fin p → K)` with `T|_{M₀} ^ (p - 1) = 0`. -/
private lemma q20 {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p) :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (T : V →ₗ[K] V), T ^ p = 0 → Module.finrank K V ≤ d →
      ∃ (M₀ : Submodule K V) (hM₀ : ∀ v ∈ M₀, T v ∈ M₀) (c : ℕ),
        (T.restrict hM₀) ^ (p - 1) = 0 ∧
        EquivRep K T ((T.restrict hM₀).prodMap (q9 K p c)) := by
  intro d
  induction d with
  | zero =>
    intro V _ _ _ T _ hle
    have hfin0 : Module.finrank K V = 0 := Nat.eq_zero_of_le_zero hle
    have hsub : Subsingleton V := Module.finrank_zero_iff.mp hfin0
    refine ⟨⊥, fun v _ => by rw [Subsingleton.elim (T v) 0]; exact Submodule.zero_mem _, 0, ?_, ?_⟩
    · apply LinearMap.ext; intro x; exact Subtype.ext (Subsingleton.elim _ _)
    · let e : V ≃ₗ[K] (⊥ : Submodule K V) × (Fin 0 → Fin p → K) :=
        { toFun := fun _ => (0, Fin.elim0)
          invFun := fun _ => 0
          map_add' := fun _ _ => Prod.ext (by simp) (funext fun i => Fin.elim0 i)
          map_smul' := fun _ _ => Prod.ext (by simp) (funext fun i => Fin.elim0 i)
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun ⟨⟨x, hx⟩, g⟩ =>
            Prod.ext (Subtype.ext (by rw [Submodule.mem_bot] at hx; exact hx.symm)) (funext fun i => Fin.elim0 i) }
      exact ⟨⟨e, fun _ => Prod.ext (Subsingleton.elim _ _) (funext fun i => Fin.elim0 i)⟩⟩
  | succ d ih =>
    intro V _ _ _ T hTp hle
    by_cases hzero : T ^ (p - 1) = 0
    · refine ⟨⊤, fun _ _ => Submodule.mem_top, 0, ?_, ?_⟩
      · ext ⟨v, _⟩
        have hpow : ∀ k (x : (⊤ : Submodule K V)),
            (((T.restrict (fun _ _ => Submodule.mem_top)) ^ k) x).1 = (T ^ k) x.1 := by
          intro k; induction k with
          | zero => intro x; rfl
          | succ k ihk =>
            intro x
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
            exact congrArg T (ihk x)
        rw [hpow, hzero]; rfl
      · let e : V ≃ₗ[K] (⊤ : Submodule K V) × (Fin 0 → Fin p → K) :=
          { toFun := fun v => (⟨v, trivial⟩, Fin.elim0)
            invFun := fun x => x.1.1
            map_add' := fun _ _ => Prod.ext rfl (funext fun i => Fin.elim0 i)
            map_smul' := fun _ _ => Prod.ext rfl (funext fun i => Fin.elim0 i)
            left_inv := fun _ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i) }
        exact ⟨⟨e, fun _ => Prod.ext rfl (funext fun i => Fin.elim0 i)⟩⟩
    · have hex : ∃ w : V, (T ^ (p - 1)) w ≠ 0 := by
        by_contra hall; push Not at hall
        apply hzero; ext w; exact hall w
      rcases hex with ⟨w, hw⟩
      rcases q17 hp T hTp w hw with ⟨W, hW, hsplit, _, _, _, _⟩
      have hTpW : (T.restrict hW) ^ p = 0 := by
        ext ⟨v, hv⟩
        have hpow : ∀ k (x : W), (((T.restrict hW) ^ k) x).1 = (T ^ k) x.1 := by
          intro k; induction k with
          | zero => intro x; rfl
          | succ k ihk =>
            intro x
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
            exact congrArg T (ihk x)
        rw [hpow, hTp]; rfl
      have hdim : Module.finrank K V = p + Module.finrank K W := by
        rcases hsplit with ⟨⟨e, _⟩⟩
        rw [e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun]
      have hleW : Module.finrank K W ≤ d := by omega
      rcases ih (T.restrict hW) hTpW hleW with ⟨M₀', hM₀', c, hM₀_nilp, hW_eq⟩
      let M₀ : Submodule K V := M₀'.map W.subtype
      have hM₀ : ∀ v ∈ M₀, T v ∈ M₀ := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨T.restrict hW x, hM₀' x hx, rfl⟩
      let eM : M₀' ≃ₗ[K] M₀ := LinearEquiv.ofInjective (W.subtype.comp M₀'.subtype)
        (W.injective_subtype.comp M₀'.injective_subtype) |>.trans
        (LinearEquiv.ofEq _ _ (by
          ext v; simp [M₀, Submodule.mem_map, LinearMap.mem_range]))
      have heM_eq : ∀ x, eM ((T.restrict hW).restrict hM₀' x) = T.restrict hM₀ (eM x) := fun x => by
        apply Subtype.ext; rfl
      have hM₀_nilp' : (T.restrict hM₀) ^ (p - 1) = 0 := by
        ext x
        have hpow : ∀ k (y : M₀'), eM ((((T.restrict hW).restrict hM₀') ^ k) y) =
            ((T.restrict hM₀) ^ k) (eM y) := by
          intro k; induction k with
          | zero => intro y; rfl
          | succ k ihk =>
            intro y
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, heM_eq, ihk]
        have hx := hpow (p - 1) (eM.symm x)
        rw [hM₀_nilp, LinearMap.zero_apply, map_zero, eM.apply_symm_apply] at hx
        exact congrArg Subtype.val hx.symm
      refine ⟨M₀, hM₀, c + 1, hM₀_nilp', ?_⟩
      have h1 := q2 hsplit (q3 (q0 K (q5 K p)) hW_eq)
      let rearr : ((Fin p → K) × (M₀' × (Fin c → Fin p → K))) ≃ₗ[K]
          M₀ × ((Fin p → K) × (Fin c → Fin p → K)) :=
        { toFun := fun ⟨u, ⟨m, f⟩⟩ => (eM m, (u, f))
          invFun := fun ⟨m, ⟨u, f⟩⟩ => (u, (eM.symm m, f))
          map_add' := fun _ _ => by simp
          map_smul' := fun _ _ => by simp
          left_inv := fun ⟨_, ⟨m, _⟩⟩ => by simp
          right_inv := fun ⟨m, ⟨_, _⟩⟩ => by simp }
      have h2 : EquivRep K
          ((q5 K p).prodMap (((T.restrict hW).restrict hM₀').prodMap (q9 K p c)))
          ((T.restrict hM₀).prodMap ((q5 K p).prodMap (q9 K p c))) :=
        ⟨⟨rearr, fun ⟨u, ⟨m, f⟩⟩ => Prod.ext (heM_eq m) rfl⟩⟩
      have h3 := q3 (q0 K (T.restrict hM₀)) (q18 K p c)
      exact q2 h1 (q2 h2 h3)

private lemma q21 (K : Type*) [Field K] (r p : ℕ) :
    Module.finrank K (Fin r → Fin p → K) = r * p := by
  simp [Module.finrank_pi_fintype]

/-- **Claim 3a (Free cancellation from a free module)**. -/
private lemma q22 {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p)
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (TM : M →ₗ[K] M) (hTMp : TM ^ p = 0) {a b : ℕ}
    (h : EquivRep K ((q9 K p a).prodMap TM) (q9 K p b)) :
    a ≤ b ∧ EquivRep K TM (q9 K p (b - a)) := by
  rcases q20 hp (Module.finrank K M) TM hTMp (le_refl _) with
    ⟨M₀, hM₀, c, hM₀_nilp, hM_dec⟩
  have hcomp := q2 (q3 (q0 K (q9 K p a)) hM_dec)
    (q0 K _)
  -- Compare finrank of range of T^(p-1)
  have hrank_eq : a + c = b := by
    have h1 := q15 h (p - 1)
    rw [q16, q14 K hp a,
      q14 K hp b] at h1
    have h2 := q15 hM_dec (p - 1)
    rw [q16, hM₀_nilp, LinearMap.range_zero, finrank_bot, zero_add,
      q14 K hp c] at h2
    omega
  -- Compare total finrank to deduce finrank M₀ = 0
  have hdim_M₀ : Module.finrank K M₀ = 0 := by
    rcases h with ⟨⟨e, _⟩⟩
    rcases hM_dec with ⟨⟨eM, _⟩⟩
    have hd1 := e.finrank_eq
    have hd2 := eM.finrank_eq
    simp only [Module.finrank_prod, q21] at hd1 hd2
    have : a * p + (Module.finrank K M₀ + c * p) = b * p := by omega
    have hmul : (a + c) * p = b * p := by rw [hrank_eq]
    rw [add_mul] at hmul
    omega
  have hsub : Subsingleton M₀ := Module.finrank_zero_iff.mp hdim_M₀
  have hdrop : EquivRep K ((TM.restrict hM₀).prodMap (q9 K p c)) (q9 K p c) := by
    let e : (M₀ × (Fin c → Fin p → K)) ≃ₗ[K] (Fin c → Fin p → K) :=
      { toFun := fun x => x.2
        invFun := fun f => (0, f)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨m, _⟩ => Prod.ext (Subsingleton.elim _ _) rfl
        right_inv := fun _ => rfl }
    exact ⟨⟨e, fun _ => rfl⟩⟩
  have hc : c = b - a := by omega
  subst hc
  exact ⟨by omega, q2 hM_dec hdrop⟩

/-- **Claim 3b (Free cancellation from `J_1 ⊕ J_p^b`)**. -/
private lemma q23 {K : Type*} [Field K] {p : ℕ} (hp : 2 ≤ p)
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (TM : M →ₗ[K] M) (hTMp : TM ^ p = 0) {a b : ℕ}
    (h : EquivRep K ((q9 K p a).prodMap TM)
      ((q5 K 1).prodMap (q9 K p b))) :
    a ≤ b ∧ EquivRep K TM ((q5 K 1).prodMap (q9 K p (b - a))) := by
  have hp1 : 1 ≤ p := by omega
  rcases q20 hp1 (Module.finrank K M) TM hTMp (le_refl _) with
    ⟨M₀, hM₀, c, hM₀_nilp, hM_dec⟩
  have hrank_eq : a + c = b := by
    have h1 := q15 h (p - 1)
    rw [q16, q16,
      q14 K hp1 a, q14 K hp1 b,
      q8 K (by omega : 1 ≤ p - 1), LinearMap.range_zero, finrank_bot,
      zero_add] at h1
    have h2 := q15 hM_dec (p - 1)
    rw [q16, hM₀_nilp, LinearMap.range_zero, finrank_bot, zero_add,
      q14 K hp1 c] at h2
    omega
  have hdim_M₀ : Module.finrank K M₀ = 1 := by
    rcases h with ⟨⟨e, _⟩⟩
    rcases hM_dec with ⟨⟨eM, _⟩⟩
    have hd1 := e.finrank_eq
    have hd2 := eM.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_fin_fun, q21] at hd1 hd2
    have hmul : (a + c) * p = b * p := by rw [hrank_eq]
    rw [add_mul] at hmul
    omega
  -- Any 1-dimensional nilpotent operator is zero, hence M₀ ≃ J_1
  have hTM₀_zero : TM.restrict hM₀ = 0 := by
    have h1 : ∃ v : M₀, v ≠ 0 := by
      by_contra hall; push Not at hall
      have : Subsingleton M₀ := ⟨fun x y => by rw [hall x, hall y]⟩
      have := Module.finrank_zero_of_subsingleton (R := K) (M := M₀)
      omega
    rcases h1 with ⟨v, hv⟩
    have hspan : Submodule.span K ({v} : Set M₀) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hdim_M₀.symm)
    have hTv_mem : TM.restrict hM₀ v ∈ Submodule.span K ({v} : Set M₀) := by rw [hspan]; trivial
    rcases Submodule.mem_span_singleton.mp hTv_mem with ⟨lam, hlam⟩
    have hpow : ∀ k, ((TM.restrict hM₀) ^ k) v = lam ^ k • v := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, ← hlam, smul_smul, ← pow_succ]
    have hlam0 : lam = 0 := by
      have h0 : ((TM.restrict hM₀) ^ (p - 1)) v = 0 := by rw [hM₀_nilp]; rfl
      rw [hpow (p - 1)] at h0
      rcases smul_eq_zero.mp h0 with hpow0 | hv0
      · exact eq_zero_of_pow_eq_zero hpow0
      · exact absurd hv0 hv
    ext x
    have hx : x ∈ Submodule.span K ({v} : Set M₀) := by rw [hspan]; trivial
    rcases Submodule.mem_span_singleton.mp hx with ⟨μ, rfl⟩
    rw [map_smul, ← hlam, hlam0, zero_smul, smul_zero]; rfl
  have hM₀_equiv : EquivRep K (TM.restrict hM₀) (q5 K 1) := by
    have h1 : ∃ v : M₀, v ≠ 0 := by
      by_contra hall; push Not at hall
      have : Subsingleton M₀ := ⟨fun x y => by rw [hall x, hall y]⟩
      have := Module.finrank_zero_of_subsingleton (R := K) (M := M₀)
      omega
    rcases h1 with ⟨v, hv⟩
    have hspan : Submodule.span K ({v} : Set M₀) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hdim_M₀.symm)
    let e1 : K ≃ₗ[K] M₀ := (LinearEquiv.toSpanNonzeroSingleton K M₀ v hv).trans
      (LinearEquiv.ofTop _ hspan)
    let e2 : K ≃ₗ[K] (Fin 1 → K) := LinearEquiv.funUnique (Fin 1) K K |>.symm
    refine ⟨⟨e1.symm.trans e2, fun x => ?_⟩⟩
    rw [hTM₀_zero, LinearMap.zero_apply, map_zero]
    have hj1 : q5 K 1 = 0 := q8 K (le_refl 1) |> fun h => by
      simpa using h
    rw [hj1, LinearMap.zero_apply]
  have hc : c = b - a := by omega
  subst hc
  exact ⟨by omega, q2 hM_dec (q3 hM₀_equiv (q0 K _))⟩

/-- **Claim 4**: Quotient of a free `ℤ/pℤ`-module `J_p^r` by a 1-dimensional invariant line `K ∙ v`
is isomorphic to `J_{p-1} ⊕ J_p^{r-1}`. -/
private lemma q24 {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p) {r : ℕ}
    (v : Fin r → Fin p → K) (hv : v ≠ 0) (hTv : q9 K p r v = 0) :
    1 ≤ r ∧
    EquivRep K
      (Submodule.mapQ (Submodule.span K ({v} : Set _)) (Submodule.span K ({v} : Set _))
        (q9 K p r) (by
          rw [Submodule.span_singleton_le_iff_mem]
          simp [Submodule.mem_comap, hTv]))
      ((q5 K (p - 1)).prodMap (q9 K p (r - 1))) := by
  have hr : 1 ≤ r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    subst hr0
    exact hv (funext fun j => Fin.elim0 j)
  -- Construct w with (q9^(p-1)) w = v
  let last : Fin p := ⟨p - 1, by omega⟩
  let w : Fin r → Fin p → K := fun j i => if i.1 = 0 then v j last else 0
  have hTv_zero : ∀ (j : Fin r) (i : Fin p), i.1 + 1 < p → v j i = 0 := by
    intro j i hi
    have h := congrFun (congrFun hTv j) ⟨i.1 + 1, hi⟩
    rw [q10, q6] at h
    have hpos : 0 < i.1 + 1 := by omega
    simp only [hpos, ↓reduceDIte, Pi.zero_apply] at h
    simpa [Nat.add_sub_cancel] using h
  have hTw : (q9 K p r ^ (p - 1)) w = v := by
    ext j i
    rw [q11, q7]
    by_cases hi : i = last
    · subst hi
      simp [w, last]
    · have hnot : ¬ (p - 1 ≤ i.1) := by
        intro hle; apply hi; apply Fin.ext; dsimp [last]; omega
      simp only [hnot, ↓reduceDIte]
      exact (hTv_zero j i (by omega)).symm
  have hw_ne : (q9 K p r ^ (p - 1)) w ≠ 0 := by rw [hTw]; exact hv
  rcases q17 hp (q9 K p r) (q12 K p r) w hw_ne with
    ⟨W, hW, hsplit, e, he_eq, he_last, _⟩
  rw [hTw] at he_last
  -- W is free of rank r - 1 by Claim 3a
  have hTpW : (q9 K p r).restrict hW ^ p = 0 := by
    ext ⟨u, hu⟩
    have hpow : ∀ k (x : W), ((((q9 K p r).restrict hW) ^ k) x).1 = (q9 K p r ^ k) x.1 := by
      intro k; induction k with
      | zero => intro x; rfl
      | succ k ihk =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        exact congrArg (q9 K p r) (ihk x)
    rw [hpow, q12]; rfl
  have h1_free : EquivRep K (q5 K p) (q9 K p 1) := by
    let e1 : (Fin p → K) ≃ₗ[K] (Fin 1 → Fin p → K) :=
      (LinearEquiv.funUnique (Fin 1) K (Fin p → K)).symm
    exact ⟨⟨e1, fun _ => rfl⟩⟩
  have hW_free : EquivRep K ((q9 K p r).restrict hW) (q9 K p (r - 1)) := by
    have hstep : EquivRep K ((q9 K p 1).prodMap ((q9 K p r).restrict hW)) (q9 K p r) :=
      q2 (q3 (q1 h1_free) (q0 K _))
        (q1 hsplit)
    exact (q22 hp _ hTpW hstep).2
  -- Quotient of J_p by K ∙ e_{p-1} is J_{p-1}
  let qJ : (Fin p → K) →ₗ[K] (Fin (p - 1) → K) :=
    { toFun := fun u i => u ⟨i.1, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hqJ_eq : ∀ u, qJ (q5 K p u) = q5 K (p - 1) (qJ u) := by
    intro u; ext i
    simp only [qJ, LinearMap.coe_mk, AddHom.coe_mk, q6]
  have hqJ_ker : LinearMap.ker qJ = Submodule.span K ({Pi.single last (1 : K)} : Set (Fin p → K)) := by
    ext u
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hu
      refine ⟨u last, ?_⟩
      ext i
      by_cases hi : i = last
      · subst hi; simp
      · have hlt : i.1 < p - 1 := by
          have : i.1 ≠ p - 1 := fun heq => hi (Fin.ext heq)
          omega
        have h0 : u i = 0 := congrFun hu ⟨i.1, hlt⟩
        simp [hi, h0]
    · rintro ⟨c, rfl⟩
      ext i
      have hne : (⟨i.1, by omega⟩ : Fin p) ≠ last := by
        intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
      simp [qJ, hne]
  have hqJ_surj : Function.Surjective qJ := by
    intro u
    refine ⟨fun i => if h : i.1 < p - 1 then u ⟨i.1, h⟩ else 0, ?_⟩
    ext i; simp [qJ, i.2]
  -- Combine qJ × id_W composed with e : V ≃ J_p × W
  let Φ : (Fin r → Fin p → K) →ₗ[K] (Fin (p - 1) → K) × W :=
    (qJ.prodMap LinearMap.id).comp e.toLinearMap
  have hΦ_ker : LinearMap.ker Φ = Submodule.span K ({v} : Set _) := by
    ext u
    simp only [LinearMap.mem_ker, Φ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.prodMap_apply, LinearMap.id_apply, Prod.mk_eq_zero]
    rw [← LinearMap.mem_ker, hqJ_ker, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨c, hc⟩, h2⟩
      refine ⟨c, ?_⟩
      apply e.injective
      rw [map_smul, he_last]
      exact Prod.ext (by simpa [last] using hc) (by simpa using h2.symm)
    · rintro ⟨c, rfl⟩
      rw [map_smul, he_last]
      exact ⟨⟨c, by simp [last]⟩, by simp⟩
  have hΦ_surj : Function.Surjective Φ := by
    intro ⟨u, y⟩
    rcases hqJ_surj u with ⟨u', rfl⟩
    exact ⟨e.symm (u', y), by simp [Φ]⟩
  let desc : ((Fin r → Fin p → K) ⧸ Submodule.span K ({v} : Set _)) ≃ₗ[K] (Fin (p - 1) → K) × W :=
    LinearEquiv.ofBijective
      (Submodule.liftQ (Submodule.span K ({v} : Set _)) Φ (by rw [← hΦ_ker]))
      ⟨LinearMap.ker_eq_bot.mp (by
        rw [Submodule.ker_liftQ, hΦ_ker]
        exact eq_bot_iff.mpr fun x hx => by
          rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero _).mpr hy),
        by
          intro y
          rcases hΦ_surj y with ⟨x, rfl⟩
          exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
  have hdesc_eq : EquivRep K
      (Submodule.mapQ (Submodule.span K ({v} : Set _)) (Submodule.span K ({v} : Set _))
        (q9 K p r) (by rw [Submodule.span_singleton_le_iff_mem]; simp [Submodule.mem_comap, hTv]))
      ((q5 K (p - 1)).prodMap ((q9 K p r).restrict hW)) := by
    refine ⟨⟨desc, fun x => ?_⟩⟩
    induction x using Submodule.Quotient.induction_on with
    | H u =>
      change Φ (q9 K p r u) = ((q5 K (p - 1)).prodMap ((q9 K p r).restrict hW)) (Φ u)
      dsimp only [Φ]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he_eq]
      exact Prod.ext (hqJ_eq (e u).1) rfl
  exact ⟨hr, q2 hdesc_eq (q3 (q0 K _) hW_free)⟩

/-! ### Section 2: Characteristic `p` nilpotency and regular / reduced regular representations -/

private lemma q25 {K : Type*} [Field K] {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (σV : V →ₗ[K] V) (σW : W →ₗ[K] W) :
    σV.prodMap σW - LinearMap.id = (σV - LinearMap.id).prodMap (σW - LinearMap.id) := by
  apply LinearMap.ext
  rintro ⟨v, w⟩
  exact Prod.ext rfl rfl

private lemma q26 {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {V : Type*} [AddCommGroup V] [Module K V] (σ : V →ₗ[K] V) (hσ : σ ^ p = 1) :
    (σ - LinearMap.id) ^ p = 0 := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hcomm : Commute σ (-1 : Module.End K V) := (Commute.one_right σ).neg_right
  change (σ - 1 : Module.End K V) ^ p = 0
  rw [sub_eq_add_neg, hcomm.add_pow]
  have hzero_mid : ∀ k ∈ Finset.range (p + 1), k ≠ 0 → k ≠ p →
      σ ^ k * (-1 : Module.End K V) ^ (p - k) * (p.choose k : Module.End K V) = 0 := by
    intro k hk hne0 hnep
    have hlt : k < p := by
      have := Finset.mem_range.mp hk
      omega
    have hdvd : p ∣ p.choose k := Nat.Prime.dvd_choose_self hp hne0 hlt
    rcases hdvd with ⟨t, ht⟩
    have hcast : (p.choose k : Module.End K V) = 0 := by
      rw [ht]
      apply LinearMap.ext; intro v
      simp only [Nat.cast_mul, Module.End.mul_apply, LinearMap.zero_apply]
      change (p : ℕ) • ((t : ℕ) • v) = 0
      rw [← Nat.cast_smul_eq_nsmul K p, CharP.cast_eq_zero K p, zero_smul]
    rw [hcast, mul_zero]
  have hsum : ∑ k ∈ Finset.range (p + 1),
        σ ^ k * (-1 : Module.End K V) ^ (p - k) * (p.choose k : Module.End K V) =
      (-1 : Module.End K V) ^ p + σ ^ p := by
    have hsub : p = (p - 1) + 1 := by omega
    have hmid : ∑ k ∈ Finset.range (p - 1),
        σ ^ (k + 1) * (-1 : Module.End K V) ^ (p - (k + 1)) * (p.choose (k + 1) : Module.End K V) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hk' : k < p - 1 := Finset.mem_range.mp hk
      exact hzero_mid (k + 1) (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
    rw [Finset.sum_range_succ]
    have hfirst : ∑ k ∈ Finset.range p,
        σ ^ k * (-1 : Module.End K V) ^ (p - k) * (p.choose k : Module.End K V) =
        (-1 : Module.End K V) ^ p := by
      conv_lhs => rw [hsub, Finset.sum_range_succ']
      have hmid' : ∑ k ∈ Finset.range (p - 1),
          σ ^ (k + 1) * (-1 : Module.End K V) ^ ((p - 1) + 1 - (k + 1)) *
            (((p - 1) + 1).choose (k + 1) : Module.End K V) = 0 := by
        simpa [← hsub] using hmid
      rw [hmid', zero_add, ← hsub]
      simp
    rw [hfirst]
    simp
  rw [hsum, hσ]
  rcases hp.eq_two_or_odd with rfl | hodd
  · apply LinearMap.ext; intro v
    have h2 : (1 + 1 : K) = 0 := by
      rw [one_add_one_eq_two]
      exact_mod_cast CharP.cast_eq_zero K 2
    simp only [even_two, Even.neg_pow, one_pow, LinearMap.add_apply, Module.End.one_apply,
      LinearMap.zero_apply]
    have : v + v = (1 + 1 : K) • v := by rw [add_smul, one_smul]
    rw [this, h2, zero_smul]
  · have hneg : (-1 : Module.End K V) ^ p = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hodd)
    rw [hneg, neg_add_cancel]

private lemma q27 (K : Type*) [Field K] (p : ℕ) [NeZero p] (k : ℕ)
    (v : ZMod p → K) (i : ZMod p) :
    (regAction K p ^ k) v i = v (i + k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (regAction K p ^ k) v (i + 1) = v (i + (k + 1 : ℕ))
    rw [ih (i + 1), Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ZMod p) (k : ZMod p)]

private lemma q28 (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    regAction K p ^ p = 1 := by
  apply LinearMap.ext; intro v; ext i
  rw [q27, ZMod.natCast_self, add_zero]
  rfl

private lemma q29 (K : Type*) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] :
    EquivRep K (regAction K p) (jordanAction K p) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [q4]
  let T : (ZMod p → K) →ₗ[K] (ZMod p → K) := regAction K p - LinearMap.id
  have hTp : T ^ p = 0 := q26 (regAction K p) (q28 K p)
  -- Witness vector w = Pi.single (p - 1 : ZMod p) 1 has T^(p-1) w 0 = 1 ≠ 0
  let w : ZMod p → K := Pi.single ((p - 1 : ℕ) : ZMod p) 1
  have hTw_ne : (T ^ (p - 1)) w ≠ 0 := by
    intro hzero
    have h0 : (T ^ (p - 1)) w 0 = 0 := congrFun hzero 0
    have hcomm : Commute (regAction K p : Module.End K (ZMod p → K)) (-1) :=
      (Commute.one_right (regAction K p : Module.End K (ZMod p → K))).neg_right
    have hexp : (T ^ (p - 1)) w 0 =
        ∑ k ∈ Finset.range p,
          ((-1 : K) ^ (p - 1 - k) * ((p - 1).choose k : K)) * w (k : ZMod p) := by
      have h1 : T ^ (p - 1) =
          ∑ k ∈ Finset.range ((p - 1) + 1),
            (regAction K p) ^ k * (-1 : Module.End K (ZMod p → K)) ^ (p - 1 - k) *
              ((p - 1).choose k : Module.End K (ZMod p → K)) := by
        change (regAction K p - 1 : Module.End K (ZMod p → K)) ^ (p - 1) = _
        rw [sub_eq_add_neg, hcomm.add_pow]
      rw [h1, Nat.sub_add_cancel hp1, LinearMap.sum_apply, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      have hterm : ((regAction K p) ^ k * (-1 : Module.End K (ZMod p → K)) ^ (p - 1 - k) *
          ((p - 1).choose k : Module.End K (ZMod p → K))) w 0 =
          ((-1 : K) ^ (p - 1 - k) * ((p - 1).choose k : K)) * w (0 + k) := by
        have hnegpow : ∀ n (v : ZMod p → K),
            ((-1 : Module.End K (ZMod p → K)) ^ n) v = (-1 : K) ^ n • v := by
          intro n; induction n with
          | zero => intro v; simp
          | succ n ihn =>
            intro v
            rw [pow_succ', pow_succ', Module.End.mul_apply, ihn, LinearMap.neg_apply,
              Module.End.one_apply, neg_one_mul, neg_smul]
        rw [Module.End.mul_apply, Module.End.mul_apply]
        have hcast : (((p - 1).choose k : ℕ) : Module.End K (ZMod p → K)) w =
            (((p - 1).choose k : ℕ) : K) • w := by
          rw [Module.End.natCast_apply, Nat.cast_smul_eq_nsmul]
        rw [hcast, hnegpow, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply,
          q27, smul_eq_mul, smul_eq_mul, mul_assoc]
      rw [hterm, zero_add]
    rw [hexp, Finset.sum_eq_single (p - 1)] at h0
    · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, w,
        Pi.single_eq_same] at h0
      exact one_ne_zero h0
    · intro k hk hne
      have hk_lt : k < p := Finset.mem_range.mp hk
      have hne_zmod : (k : ZMod p) ≠ ((p - 1 : ℕ) : ZMod p) := by
        intro heq
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hk_lt, ZMod.val_natCast_of_lt (by omega)] at hval
        exact hne hval
      simp [w, Pi.single_eq_of_ne hne_zmod]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rcases q17 hp1 T hTp w hTw_ne with ⟨W, hW, hsplit, _, _, _, _⟩
  rcases hsplit with ⟨⟨e, he⟩⟩
  have hfin := LinearEquiv.finrank_eq e
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, ZMod.card, Fintype.card_fin] at hfin
  have hW0 : Module.finrank K W = 0 := by omega
  have : Subsingleton W := Module.finrank_zero_iff.mp hW0
  let proj1 : ((Fin p → K) × W) ≃ₗ[K] (Fin p → K) :=
    { toFun := fun x => x.1
      invFun := fun u => (u, 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨_, y⟩ => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }
  exact q2 ⟨⟨e, he⟩⟩ ⟨⟨proj1, fun _ => rfl⟩⟩

private lemma q30 (K : Type*) [Field K] (p : ℕ)
    [Fact p.Prime] [CharP K p] :
    EquivRep K (reducedRegAction K p) (jordanAction K (p - 1)) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [q4]
  have hreg := (q4 (regAction K p) (jordanAction K p)).mp
    (q29 K p)
  rcases hreg with ⟨⟨e, he⟩⟩
  let T : (ZMod p → K) →ₗ[K] (ZMod p → K) := regAction K p - LinearMap.id
  -- First show range (q5 K p) is isomorphic to (Fin (p - 1) → K) intertwining q5
  let eJ : LinearMap.range (q5 K p) ≃ₗ[K] (Fin (p - 1) → K) :=
    { toFun := fun u i => u.1 ⟨i.1 + 1, by omega⟩
      invFun := fun v => ⟨fun j => if h : 0 < j.1 then v ⟨j.1 - 1, by omega⟩ else 0, by
        refine ⟨fun j => if h : j.1 + 1 < p then v ⟨j.1, by omega⟩ else 0, ?_⟩
        ext j
        rw [q6]
        by_cases hj : 0 < j.1
        · have hj1 : j.1 - 1 + 1 < p := by omega
          simp [hj, hj1]
        · simp [hj]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨u, hu⟩ => by
        apply Subtype.ext; ext j
        rcases hu with ⟨v, rfl⟩
        by_cases hj : 0 < j.1
        · simp only [hj, ↓reduceDIte]
          exact congrArg (q5 K p v) (Fin.ext (by dsimp; omega))
        · simp only [hj, ↓reduceDIte]
          rw [q6]; simp [hj]
      right_inv := fun v => by
        ext i
        have hpos : 0 < i.1 + 1 := by omega
        simp [hpos] }
  have hT_range_le : LinearMap.range T ≤ ReducedRegRep K p := by
    rintro _ ⟨v, rfl⟩
    simp only [ReducedRegRep, LinearMap.mem_ker, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.proj_apply, T, LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply,
      regAction, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib]
    rw [show (∑ i : ZMod p, v (i + 1)) = ∑ i : ZMod p, v i from
      Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) v, sub_self]
  -- e maps range T onto range (q5 K p)
  have he_range : (LinearMap.range T).map e.toLinearMap = LinearMap.range (q5 K p) := by
    ext u
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨e v, (he v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨T (e.symm v), ⟨e.symm v, rfl⟩, by rw [he, e.apply_symm_apply]; rfl⟩
  have hfin_range : Module.finrank K (LinearMap.range T) = p - 1 := by
    have h1 : Module.finrank K (LinearMap.range T) =
        Module.finrank K ((LinearMap.range T).map e.toLinearMap) :=
      (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq
    rw [h1, he_range, eJ.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hred_ne_top : ReducedRegRep K p ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single (0 : ZMod p) (1 : K)) ∈ ReducedRegRep K p := by
      rw [htop]; trivial
    simp [ReducedRegRep, LinearMap.mem_ker] at hmem
  have hfin_red_lt : Module.finrank K (ReducedRegRep K p) < p := by
    have hlt := Submodule.finrank_lt hred_ne_top
    rw [Module.finrank_pi, ZMod.card] at hlt
    exact hlt
  have hrange_eq : LinearMap.range T = ReducedRegRep K p :=
    Submodule.eq_of_le_of_finrank_le hT_range_le (by omega)
  -- Build equivalence ReducedRegRep K p ≃ range (q5 K p) ≃ Fin (p - 1) → K
  let e1 : ReducedRegRep K p ≃ₗ[K] LinearMap.range (q5 K p) :=
    (LinearEquiv.ofEq (ReducedRegRep K p) (LinearMap.range T) hrange_eq.symm).trans
      ((Submodule.equivMapOfInjective e.toLinearMap e.injective (LinearMap.range T)).trans
        (LinearEquiv.ofEq _ _ he_range))
  refine ⟨⟨e1.trans eJ, fun ⟨v, hv⟩ => ?_⟩⟩
  ext i
  change (e (T v)) ⟨i.1 + 1, by omega⟩ = q5 K (p - 1) (fun j => (e v) ⟨j.1 + 1, by omega⟩) i
  rw [he v]
  change q5 K p (e v) ⟨i.1 + 1, by omega⟩ =
    q5 K (p - 1) (fun j => (e v) ⟨j.1 + 1, by omega⟩) i
  rw [q6, q6]
  by_cases hi : 0 < i.1
  · have hpos : 0 < i.1 + 1 := by omega
    simp only [hpos, hi, ↓reduceDIte]
    exact congrArg (e v) (Fin.ext (by dsimp; omega))
  · have hpos : 0 < i.1 + 1 := by omega
    have hi0 : i.1 = 0 := by omega
    simp only [hpos, hi, ↓reduceDIte]
    have hmem : e v ∈ LinearMap.range (q5 K p) := by
      rw [← he_range]
      refine Submodule.mem_map.mpr ⟨v, ?_, rfl⟩
      rw [hrange_eq]; exact hv
    rcases hmem with ⟨u, hu⟩
    have h0 : (e v) ⟨0, hp1⟩ = 0 := by
      rw [← hu, q6]; simp
    convert h0 using 2
    apply Fin.ext; dsimp; omega

/-! ### Section 3: Homogeneous polynomials `q31` and cyclic orbit decomposition -/

private abbrev q31 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) :
    Submodule K (MvPolynomial (ZMod p) K) :=
  MvPolynomial.homogeneousSubmodule (ZMod p) K m

private noncomputable def q32 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) :
    q31 K p m →ₗ[K] q31 K p m :=
  (MvPolynomial.rename (fun i : ZMod p => i + 1)).toLinearMap.restrict fun _ hf =>
    hf.rename_isHomogeneous

private lemma q33 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m k : ℕ)
    (f : q31 K p m) :
    ((q32 K p m ^ k) f).1 = MvPolynomial.rename (fun i : ZMod p => i + k) f.1 := by
  induction k with
  | zero =>
    simp only [pow_zero, Module.End.one_apply, Nat.cast_zero, add_zero]
    have hid : (fun i : ZMod p => i) = id := rfl
    rw [hid]
    exact (congrArg (fun φ : MvPolynomial (ZMod p) K →ₐ[K] MvPolynomial (ZMod p) K => φ f.1)
      MvPolynomial.rename_id).symm
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    change MvPolynomial.rename (fun i : ZMod p => i + 1) ((q32 K p m ^ k) f).1 = _
    rw [ih, MvPolynomial.rename_rename]
    congr 1; ext i; simp

private lemma q34 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) :
    q32 K p m ^ p = 1 := by
  apply LinearMap.ext; intro f; apply Subtype.ext
  rw [q33]
  have hfun : (fun i : ZMod p => i + (p : ZMod p)) = id := by
    ext i; simp
  rw [hfun]
  exact congrArg (fun φ : MvPolynomial (ZMod p) K →ₐ[K] MvPolynomial (ZMod p) K => φ f.1)
    MvPolynomial.rename_id

private abbrev q35 (p m : ℕ) [NeZero p] :=
  { d : ZMod p → ℕ // ∑ i : ZMod p, d i = m }

private lemma q36 (n m : ℕ) :
    Finite { d : Fin n → ℕ // ∑ i : Fin n, d i = m } := by
  refine Finite.of_injective
    (f := fun d : { d : Fin n → ℕ // ∑ i : Fin n, d i = m } =>
      fun i : Fin n => (⟨d.1 i, Nat.lt_succ_of_le (by
        have hle : d.1 i ≤ ∑ j : Fin n, d.1 j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact hle.trans d.2.le)⟩ : Fin (m + 1))) ?_
  intro d1 d2 h
  apply Subtype.ext; ext i
  exact congrArg Fin.val (congrFun h i)

private noncomputable instance instFintypeTupleSum (n m : ℕ) :
    Fintype { d : Fin n → ℕ // ∑ i : Fin n, d i = m } :=
  haveI := q36 n m
  Fintype.ofFinite _

private lemma q37 (p m : ℕ) [NeZero p] : Finite (q35 p m) := by
  refine Finite.of_injective
    (f := fun d : q35 p m =>
      fun i : ZMod p => (⟨d.1 i, Nat.lt_succ_of_le (by
        have hle : d.1 i ≤ ∑ j : ZMod p, d.1 j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact hle.trans d.2.le)⟩ : Fin (m + 1))) ?_
  intro d1 d2 h
  apply Subtype.ext; ext i
  exact congrArg Fin.val (congrFun h i)

private noncomputable instance instFintypeMonomDeg (p m : ℕ) [NeZero p] :
    Fintype (q35 p m) :=
  haveI := q37 p m
  Fintype.ofFinite _

private lemma q38 : ∀ (n m : ℕ), 1 ≤ n →
    Fintype.card { d : Fin n → ℕ // ∑ i : Fin n, d i = m } = (m + n - 1).choose m := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ihn =>
    cases n with
    | zero =>
      intro m _
      have huniq : Unique { d : Fin 1 → ℕ // ∑ i : Fin 1, d i = m } :=
        { default := ⟨fun _ => m, by simp⟩
          uniq := fun ⟨d, hd⟩ => by
            apply Subtype.ext; ext i
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi; simpa using hd }
      rw [Fintype.card_unique]
      simp
    | succ n =>
      intro m _
      induction m with
      | zero =>
        have huniq : Unique { d : Fin (n + 2) → ℕ // ∑ i : Fin (n + 2), d i = 0 } :=
          { default := ⟨fun _ => 0, by simp⟩
            uniq := fun ⟨d, hd⟩ => by
              apply Subtype.ext; ext i
              have hle : d i ≤ ∑ j : Fin (n + 2), d j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              exact Nat.eq_zero_of_le_zero (hle.trans hd.le) }
        rw [Fintype.card_unique, Nat.choose_zero_right]
      | succ m ihm =>
        -- Partition by d 0 = 0 vs d 0 ≥ 1
        let A := { d : Fin (n + 1) → ℕ // ∑ i : Fin (n + 1), d i = m + 1 }
        let B := { d : Fin (n + 2) → ℕ // ∑ i : Fin (n + 2), d i = m }
        let e : { d : Fin (n + 2) → ℕ // ∑ i : Fin (n + 2), d i = m + 1 } ≃ A ⊕ B :=
          { toFun := fun d =>
              if h : d.1 0 = 0 then
                Sum.inl ⟨fun i => d.1 i.succ, by
                  have := d.2
                  rw [Fin.sum_univ_succ, h, zero_add] at this
                  exact this⟩
              else
                Sum.inr ⟨fun i => if i = 0 then d.1 0 - 1 else d.1 i, by
                  have hpos : 1 ≤ d.1 0 := Nat.pos_of_ne_zero h
                  have hsum := d.2
                  rw [Fin.sum_univ_succ] at hsum ⊢
                  simp only [↓reduceIte, Fin.succ_ne_zero]
                  omega⟩
            invFun := fun s =>
              match s with
              | Sum.inl a => ⟨Fin.cons 0 a.1, by rw [Fin.sum_univ_succ]; simp [a.2]⟩
              | Sum.inr b => ⟨fun i => if i = 0 then b.1 0 + 1 else b.1 i, by
                  have hsum := b.2
                  rw [Fin.sum_univ_succ] at hsum ⊢
                  simp only [↓reduceIte, Fin.succ_ne_zero]
                  omega⟩
            left_inv := fun d => by
              by_cases h : d.1 0 = 0
              · simp only [h, ↓reduceDIte]
                apply Subtype.ext; ext i
                refine Fin.cases ?_ ?_ i
                · simp [h]
                · intro j; simp
              · simp only [h, ↓reduceDIte]
                apply Subtype.ext; ext i
                by_cases hi : i = 0
                · subst hi; simp only [↓reduceIte]; omega
                · simp [hi]
            right_inv := fun s => by
              cases s with
              | inl a =>
                simp only [Fin.cons_zero, ↓reduceDIte, Sum.inl.injEq]
                apply Subtype.ext; ext i; simp
              | inr b =>
                have hne : b.1 0 + 1 ≠ 0 := Nat.succ_ne_zero _
                simp only [↓reduceIte, hne, ↓reduceDIte, Sum.inr.injEq]
                apply Subtype.ext; ext i
                by_cases hi : i = 0
                · subst hi; simp
                · simp [hi] }
        rw [Fintype.card_congr e, Fintype.card_sum, ihn (m + 1) (by omega), ihm]
        have h1 : m + 1 + (n + 1) - 1 = m + n + 1 := by omega
        have h2 : m + (n + 2) - 1 = m + n + 1 := by omega
        have h3 : m + 1 + (n + 2) - 1 = (m + n + 1) + 1 := by omega
        rw [h1, h2, h3, add_comm]
        exact (Nat.choose_succ_succ (m + n + 1) m).symm

private lemma q39 (p m : ℕ) [NeZero p] :
    Fintype.card (q35 p m) = (m + p - 1).choose m := by
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  let eqv : ZMod p ≃ Fin p := Fintype.equivFinOfCardEq (ZMod.card p)
  let e : q35 p m ≃ { d : Fin p → ℕ // ∑ i : Fin p, d i = m } :=
    { toFun := fun d => ⟨d.1 ∘ eqv.symm, (Equiv.sum_comp eqv.symm d.1).trans d.2⟩
      invFun := fun d => ⟨d.1 ∘ eqv, (Equiv.sum_comp eqv d.1).trans d.2⟩
      left_inv := fun d => by apply Subtype.ext; ext i; simp
      right_inv := fun d => by apply Subtype.ext; ext i; simp }
  rw [Fintype.card_congr e, q38 p m hp]

private def q40 (p m : ℕ) [NeZero p] (k : ZMod p) (d : q35 p m) : q35 p m :=
  ⟨fun i => d.1 (i + k), (Equiv.sum_comp (Equiv.addRight k) d.1).trans d.2⟩

private lemma q41 (p m : ℕ) [NeZero p] (d : q35 p m) :
    q40 p m 0 d = d := by
  apply Subtype.ext; ext i; simp [q40]

private lemma q42 (p m : ℕ) [NeZero p] (k₁ k₂ : ZMod p) (d : q35 p m) :
    q40 p m k₁ (q40 p m k₂ d) = q40 p m (k₁ + k₂) d := by
  apply Subtype.ext; ext i; simp [q40, add_assoc]

private def q43 (K : Type*) [Field K] (p m : ℕ) [NeZero p] :
    (q35 p m → K) →ₗ[K] (q35 p m → K) where
  toFun c d := c (q40 p m 1 d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def q44 (K : Type*) [Field K] (p m : ℕ) [NeZero p] :
    q31 K p m ≃ₗ[K] (q35 p m → K) where
  toFun f d := MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d.1) f.1
  invFun c := ⟨∑ d : q35 p m,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm d.1) (c d), by
    refine Submodule.sum_mem _ fun d _ => ?_
    intro e he
    rw [MvPolynomial.coeff_monomial] at he
    split_ifs at he with h
    · subst h
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact d.2
    · exact absurd rfl he⟩
  map_add' f g := by ext d; simp
  map_smul' a f := by ext d; simp
  left_inv f := by
    apply Subtype.ext
    ext e
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hdeg : ∑ i : ZMod p, e i = m
    · let d₀ : q35 p m := ⟨e, hdeg⟩
      rw [Finset.sum_eq_single d₀]
      · have heq : Finsupp.equivFunOnFinite.symm d₀.1 = e := by
          ext i; rfl
        simp [heq]
      · intro d _ hne
        have hne' : Finsupp.equivFunOnFinite.symm d.1 ≠ e := by
          intro heq
          apply hne; apply Subtype.ext; ext i
          exact congrFun (congrArg DFunLike.coe heq) i
        simp [hne']
      · intro hmem; exact absurd (Finset.mem_univ d₀) hmem
    · have hzero : ∀ d : q35 p m, Finsupp.equivFunOnFinite.symm d.1 ≠ e := by
        intro d heq
        apply hdeg
        rw [← d.2]
        apply Finset.sum_congr rfl
        intro i _
        exact (congrFun (congrArg DFunLike.coe heq) i).symm
      rw [Finset.sum_eq_zero (fun d _ => by simp [hzero d])]
      symm
      by_contra hne
      have hhom := f.2 hne
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hhom
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hhom
      exact hdeg hhom
  right_inv c := by
    ext d
    dsimp only
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single d]
    · simp
    · intro d' _ hne
      have hne' : Finsupp.equivFunOnFinite.symm d'.1 ≠ Finsupp.equivFunOnFinite.symm d.1 := by
        intro heq
        apply hne; apply Subtype.ext; ext i
        exact congrFun (congrArg DFunLike.coe heq) i
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ d) hmem

private lemma q45 (K : Type*) [Field K] (p m : ℕ) [NeZero p] :
    EquivRep K (q32 K p m) (q43 K p m) := by
  refine ⟨⟨q44 K p m, fun f => ?_⟩⟩
  ext d
  change MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm d.1)
      (MvPolynomial.rename (fun i : ZMod p => i + 1) f.1) =
    MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (q40 p m 1 d).1) f.1
  have hbi : Function.Bijective (fun i : ZMod p => i + 1) :=
    (Equiv.addRight (1 : ZMod p)).bijective
  -- Prove for any polynomial g by induction
  have hgen : ∀ (g : MvPolynomial (ZMod p) K) (e : ZMod p → ℕ),
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm e)
        (MvPolynomial.rename (fun i : ZMod p => i + 1) g) =
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm (fun i => e (i + 1))) g := by
    intro g
    induction g using MvPolynomial.induction_on' with
    | monomial s a =>
      intro e
      rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.mapDomain (fun i : ZMod p => i + 1) s =
            Finsupp.equivFunOnFinite.symm e ↔
          s = Finsupp.equivFunOnFinite.symm (fun i => e (i + 1)) := by
        constructor
        · intro h
          ext i
          have hi := congrFun (congrArg DFunLike.coe h) (i + 1)
          change (Finsupp.mapDomain (fun j : ZMod p => j + 1) s) (i + 1) = e (i + 1) at hi
          rw [Finsupp.mapDomain_apply hbi.1] at hi
          exact hi
        · intro h
          ext i
          rw [h]
          have heq : i = (i - 1) + 1 := by ring
          conv_lhs => rw [heq]
          rw [Finsupp.mapDomain_apply hbi.1]
          change e ((i - 1) + 1) = e i
          rw [← heq]
      by_cases h : s = Finsupp.equivFunOnFinite.symm (fun i => e (i + 1))
      · rw [if_pos (hiff.mpr h), if_pos h]
      · have h' : Finsupp.mapDomain (fun i : ZMod p => i + 1) s ≠
            Finsupp.equivFunOnFinite.symm e := fun heq => h (hiff.mp heq)
        rw [if_neg h', if_neg h]
    | add g1 g2 ih1 ih2 =>
      intro e
      simp [map_add, ih1, ih2]
  exact hgen f.1 d.1

private lemma q46 (K : Type*) [Field K] (p m : ℕ) [NeZero p] :
    FiniteDimensional K (q31 K p m) :=
  (q44 K p m).symm.finiteDimensional

private lemma q47 (K : Type*) [Field K] (p m : ℕ) [NeZero p] :
    Module.finrank K (q31 K p m) = (m + p - 1).choose m := by
  rw [(q44 K p m).finrank_eq, Module.finrank_pi, q39]

private lemma q48 (p m : ℕ) [NeZero p] (d : q35 p m) :
    q40 p m 1 d = d ↔ ∀ i : ZMod p, d.1 i = d.1 0 := by
  constructor
  · intro h i
    have hstep : ∀ n : ℕ, d.1 (n : ZMod p) = d.1 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have := congrFun (congrArg Subtype.val h) (n : ZMod p)
        simpa [q40, Nat.cast_add, Nat.cast_one] using this.trans ih
    have hi : ((i.val : ℕ) : ZMod p) = i := ZMod.natCast_zmod_val i
    rw [← hi]
    exact hstep i.val
  · intro h
    apply Subtype.ext; ext i
    simp [q40, h (i + 1), h i]

private lemma q49 {p m : ℕ} [Fact p.Prime] (d : q35 p m)
    (hne : q40 p m 1 d ≠ d) :
    Function.Injective (fun k : ZMod p => q40 p m k d) := by
  intro k₁ k₂ h
  by_contra hne_k
  have ha : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hne_k
  have hfix_a : q40 p m (k₁ - k₂) d = d := by
    have h1 := congrArg (q40 p m (-k₂)) h
    rw [q42, q42, neg_add_cancel, q41] at h1
    simpa [sub_eq_add_neg, add_comm] using h1
  have hfix_nat : ∀ n : ℕ, q40 p m ((n : ZMod p) * (k₁ - k₂)) d = d := by
    intro n
    induction n with
    | zero => simp [q41]
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← q42, hfix_a, ih]
  let inv_a : ZMod p := (k₁ - k₂)⁻¹
  have h1 := hfix_nat inv_a.val
  rw [ZMod.natCast_zmod_val] at h1
  dsimp only [inv_a] at h1
  have hp : p.Prime := Fact.out
  have hval_pos : 0 < (k₁ - k₂).val := Nat.pos_of_ne_zero fun hz => ha ((ZMod.val_eq_zero _).mp hz)
  have hval_lt : (k₁ - k₂).val < p := ZMod.val_lt (k₁ - k₂)
  have hcop : Nat.Coprime (k₁ - k₂).val p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hval_pos hval_lt)).symm
  have hinv : (k₁ - k₂)⁻¹ * (k₁ - k₂) = 1 := by
    rw [mul_comm, ZMod.mul_inv_eq_gcd, hcop.gcd_eq_one, Nat.cast_one]
  rw [hinv] at h1
  exact hne h1

private def q50 (p m : ℕ) [NeZero p] :
    Setoid { d : q35 p m // q40 p m 1 d ≠ d } where
  r x y := ∃ k : ZMod p, q40 p m k x.1 = y.1
  iseqv :=
    { refl := fun x => ⟨0, q41 p m x.1⟩
      symm := fun {x y} ⟨k, hk⟩ => ⟨-k, by rw [← hk, q42, neg_add_cancel, q41]⟩
      trans := fun {x y z} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ =>
        ⟨k₂ + k₁, by rw [← hk₂, ← hk₁, q42]⟩ }

private lemma q51 (K : Type*) [Field K] (p m : ℕ)
    [Fact p.Prime] [CharP K p] :
    (m % p = 0 → ∃ c : ℕ, 1 + c * p = (m + p - 1).choose m ∧
      EquivRep K (q32 K p m) ((jordanAction K 1).prodMap (freeAction K p c))) ∧
    (m % p ≠ 0 → ∃ c : ℕ, c * p = (m + p - 1).choose m ∧
      EquivRep K (q32 K p m) (freeAction K p c)) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let NF := { d : q35 p m // q40 p m 1 d ≠ d }
  let Q := Quotient (q50 p m)
  have : Fintype NF := Fintype.ofFinite NF
  have : Fintype Q := Fintype.ofFinite Q
  let c : ℕ := Fintype.card Q
  let eqQ : Q ≃ Fin c := Fintype.equivFin Q
  -- Build bijection NF ≃ Fin c × ZMod p intertwining q40 1 with (j, k) ↦ (j, k + 1)
  have hshift_nf : ∀ (x : NF) (k : ZMod p), q40 p m 1 (q40 p m k x.1) ≠ q40 p m k x.1 := by
    intro x k h
    apply x.2
    have h1 := congrArg (q40 p m (-k)) h
    rw [q42, q42, q42] at h1
    have h2 : -k + 1 + k = 1 := by ring
    have h3 : -k + k = 0 := neg_add_cancel k
    rw [h2, h3, q41] at h1
    exact h1
  let toNF : Fin c × ZMod p → NF := fun ⟨j, k⟩ =>
    ⟨q40 p m k (Quotient.out (eqQ.symm j)).1, hshift_nf _ k⟩
  have htoNF_bij : Function.Bijective toNF := by
    constructor
    · intro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
      have hval : q40 p m k₁ (Quotient.out (eqQ.symm j₁)).1 =
          q40 p m k₂ (Quotient.out (eqQ.symm j₂)).1 := congrArg Subtype.val h
      have hrel : (q50 p m).r
          (Quotient.out (eqQ.symm j₁)) (Quotient.out (eqQ.symm j₂)) :=
        ⟨-k₂ + k₁, by rw [← q42, hval, q42, neg_add_cancel, q41]⟩
      have hq : eqQ.symm j₁ = eqQ.symm j₂ := by
        rw [← Quotient.out_eq (eqQ.symm j₁), ← Quotient.out_eq (eqQ.symm j₂)]
        exact Quotient.sound hrel
      have hj : j₁ = j₂ := eqQ.symm.injective hq
      subst hj
      have hk : k₁ = k₂ := q49 _ (Quotient.out (eqQ.symm j₁)).2 hval
      exact Prod.ext rfl hk
    · intro x
      let q : Q := Quotient.mk (q50 p m) x
      have hrel : (q50 p m).r (Quotient.out q) x :=
        Quotient.exact (Quotient.out_eq q)
      rcases hrel with ⟨k, hk⟩
      refine ⟨(eqQ q, k), ?_⟩
      apply Subtype.ext
      simpa [toNF, eqQ.symm_apply_apply] using hk
  let eNF : Fin c × ZMod p ≃ NF := Equiv.ofBijective toNF htoNF_bij
  -- Action on NF → K is equivalent to freeAction K p c
  let nfAction : (NF → K) →ₗ[K] (NF → K) :=
    { toFun := fun f x => f ⟨q40 p m 1 x.1, hshift_nf x 1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hnf_free : EquivRep K nfAction (freeAction K p c) := by
    let e1 : (NF → K) ≃ₗ[K] (Fin c → ZMod p → K) :=
      { toFun := fun f j k => f (eNF (j, k))
        invFun := fun g x => g (eNF.symm x).1 (eNF.symm x).2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => by ext x; simp
        right_inv := fun g => by ext j k; simp }
    have h1 : EquivRep K nfAction
        ({ toFun := fun (g : Fin c → ZMod p → K) j => regAction K p (g j)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : (Fin c → ZMod p → K) →ₗ[K] (Fin c → ZMod p → K)) := by
      refine ⟨⟨e1, fun f => ?_⟩⟩
      ext j k
      change f ⟨q40 p m 1 (eNF (j, k)).1, _⟩ = f (eNF (j, k + 1))
      congr 1
      apply Subtype.ext
      change q40 p m 1 (q40 p m k (Quotient.out (eqQ.symm j)).1) =
        q40 p m (k + 1) (Quotient.out (eqQ.symm j)).1
      rw [q42, add_comm]
    rcases q29 K p with ⟨⟨eReg, heReg⟩⟩
    let e2 : (Fin c → ZMod p → K) ≃ₗ[K] (Fin c → Fin p → K) :=
      { toFun := fun g j => eReg (g j)
        invFun := fun g j => eReg.symm (g j)
        map_add' := fun g1 g2 => by ext j i; simp
        map_smul' := fun a g => by ext j i; simp
        left_inv := fun g => by ext j i; simp
        right_inv := fun g => by ext j i; simp }
    have h2 : EquivRep K
        ({ toFun := fun (g : Fin c → ZMod p → K) j => regAction K p (g j)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } : (Fin c → ZMod p → K) →ₗ[K] (Fin c → ZMod p → K))
        (freeAction K p c) :=
      ⟨⟨e2, fun g => by ext j i; exact congrFun (heReg (g j)) i⟩⟩
    exact q2 h1 h2
  constructor
  · intro hmod
    have hdvd : p ∣ m := Nat.dvd_of_mod_eq_zero hmod
    let d₀ : q35 p m := ⟨fun _ => m / p, by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      exact Nat.mul_div_cancel' hdvd⟩
    have hd₀_fix : q40 p m 1 d₀ = d₀ := by
      apply Subtype.ext; ext i; rfl
    have huniq_fix : ∀ d : q35 p m, q40 p m 1 d = d → d = d₀ := by
      intro d hd
      have hconst := (q48 p m d).mp hd
      have hsum : p * d.1 0 = m := by
        have := d.2
        rw [Finset.sum_congr rfl (fun i _ => hconst i), Finset.sum_const, Finset.card_univ,
          ZMod.card, smul_eq_mul] at this
        exact this
      apply Subtype.ext; ext i
      rw [hconst i]
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      have hdiv : d.1 0 = (p * d.1 0) / p := (Nat.mul_div_cancel_left _ hp_pos).symm
      exact hdiv.trans (congrArg (· / p) hsum)
    let eSplit : (q35 p m → K) ≃ₗ[K] (Fin 1 → K) × (NF → K) :=
      { toFun := fun f => (fun _ => f d₀, fun x => f x.1)
        invFun := fun ⟨u, g⟩ d => if h : q40 p m 1 d = d then u 0 else g ⟨d, h⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => by
          ext d
          by_cases h : q40 p m 1 d = d
          · simp [huniq_fix d h]
          · simp [h]
        right_inv := fun ⟨u, g⟩ => by
          apply Prod.ext
          · ext i
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi; simp [hd₀_fix]
          · ext x; simp [x.2] }
    have hsplit_eq : EquivRep K (q43 K p m) ((jordanAction K 1).prodMap nfAction) := by
      refine ⟨⟨eSplit, fun f => ?_⟩⟩
      apply Prod.ext
      · ext i
        change f (q40 p m 1 d₀) = f d₀ + if h : 0 < i.1 then _ else 0
        simp [hd₀_fix]
      · ext x; rfl
    have heq := q2 (q45 K p m)
      (q2 hsplit_eq (q3 (q0 K _) hnf_free))
    refine ⟨c, ?_, heq⟩
    rcases heq with ⟨⟨eAll, _⟩⟩
    have hfin := LinearEquiv.finrank_eq eAll
    rw [q47, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
      q21] at hfin
    exact hfin.symm
  · intro hmod
    have hno_fix : ∀ d : q35 p m, q40 p m 1 d ≠ d := by
      intro d hd
      have hconst := (q48 p m d).mp hd
      have hsum : p * d.1 0 = m := by
        have := d.2
        rw [Finset.sum_congr rfl (fun i _ => hconst i), Finset.sum_const, Finset.card_univ,
          ZMod.card, smul_eq_mul] at this
        exact this
      exact hmod (Nat.mod_eq_zero_of_dvd ⟨d.1 0, hsum.symm⟩)
    let eAllNF : (q35 p m → K) ≃ₗ[K] (NF → K) :=
      { toFun := fun f x => f x.1
        invFun := fun g d => g ⟨d, hno_fix d⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have heq := q2 (q45 K p m)
      (q2 ⟨⟨eAllNF, fun _ => rfl⟩⟩ hnf_free)
    refine ⟨c, ?_, heq⟩
    rcases heq with ⟨⟨eAll, _⟩⟩
    have hfin := LinearEquiv.finrank_eq eAll
    rw [q47, q21] at hfin
    exact hfin.symm

/-! ### Section 4: Splitting free submodules, exact sequence, and symmetric-power decomposition -/

private lemma q52 {K : Type*} [Field K] {p : ℕ} (hp : 1 ≤ p) :
    ∀ (a : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (T : V →ₗ[K] V), T ^ p = 0 →
      ∀ (f : (Fin a → Fin p → K) →ₗ[K] V),
        Function.Injective f →
        (hf_eq : ∀ x, f (q9 K p a x) = T (f x)) →
        EquivRep K T
          ((q9 K p a).prodMap
            (Submodule.mapQ (LinearMap.range f) (LinearMap.range f) T
              (by
                rintro _ ⟨x, rfl⟩
                exact ⟨q9 K p a x, hf_eq x⟩))) := by
  intro a
  induction a with
  | zero =>
    intro V _ _ _ T _ f _ hf_eq
    have hbot : LinearMap.range f = ⊥ := by
      ext v
      simp only [LinearMap.mem_range, Submodule.mem_bot]
      constructor
      · rintro ⟨x, rfl⟩
        have hx : x = 0 := funext fun i => Fin.elim0 i
        rw [hx, map_zero]
      · rintro rfl; exact ⟨0, map_zero f⟩
    let qEq : (V ⧸ LinearMap.range f) ≃ₗ[K] V :=
      Submodule.quotEquivOfEqBot (LinearMap.range f) hbot
    let e : V ≃ₗ[K] (Fin 0 → Fin p → K) × (V ⧸ LinearMap.range f) :=
      { toFun := fun v => (Fin.elim0, Submodule.Quotient.mk v)
        invFun := fun x => qEq x.2
        map_add' := fun _ _ => Prod.ext (funext fun i => Fin.elim0 i) rfl
        map_smul' := fun _ _ => Prod.ext (funext fun i => Fin.elim0 i) rfl
        left_inv := fun v => by simp [qEq]
        right_inv := fun ⟨_, y⟩ => by
          apply Prod.ext (funext fun i => Fin.elim0 i)
          induction y using Submodule.Quotient.induction_on with
          | H v => simp [qEq] }
    refine ⟨⟨e, fun v => ?_⟩⟩
    exact Prod.ext (funext fun i => Fin.elim0 i) rfl
  | succ a ih =>
    intro V _ _ _ T hTp f hf_inj hf_eq
    have hf_pow : ∀ k x, f ((q9 K p (a + 1) ^ k) x) = (T ^ k) (f x) := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ihk =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hf_eq, ihk]
    let lastA : Fin (a + 1) := ⟨a, by omega⟩
    let e0 : Fin p → K := Pi.single ⟨0, hp⟩ 1
    let w : V := f (Pi.single lastA e0)
    have hTw_ne : (T ^ (p - 1)) w ≠ 0 := by
      intro hzero
      rw [← hf_pow] at hzero
      have harg : (q9 K p (a + 1) ^ (p - 1)) (Pi.single lastA e0) = 0 :=
        hf_inj (hzero.trans (map_zero f).symm)
      have hval := congrFun (congrFun harg lastA) ⟨p - 1, by omega⟩
      rw [q11, q7] at hval
      simp only [le_refl, ↓reduceDIte, Pi.single_eq_same, e0, Pi.zero_apply] at hval
      have h0 : (⟨p - 1 - (p - 1), by omega⟩ : Fin p) = ⟨0, hp⟩ := by
        apply Fin.ext; dsimp; omega
      rw [h0, Pi.single_eq_same] at hval
      exact one_ne_zero hval
    rcases q17 hp T hTp w hTw_ne with ⟨W, hW, hsplit, e, he_eq, _, he_block⟩
    -- Express f (Pi.single lastA u) as ∑ k, u k • T^k w
    have hf_single : ∀ u : Fin p → K, f (Pi.single lastA u) = ∑ k : Fin p, u k • (T ^ k.1) w := by
      intro u
      have hu : u = ∑ k : Fin p, u k • (q5 K p ^ k.1) e0 := by
        ext i
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · rw [Pi.smul_apply, q7]
          simp only [le_refl, ↓reduceDIte, smul_eq_mul, e0]
          have h0 : (⟨i.1 - i.1, by omega⟩ : Fin p) = ⟨0, hp⟩ := by
            apply Fin.ext; dsimp; omega
          rw [h0, Pi.single_eq_same, mul_one]
        · intro k _ hne
          rw [Pi.smul_apply, q7]
          by_cases hk : k.1 ≤ i.1
          · simp only [hk, ↓reduceDIte, smul_eq_mul, e0]
            have hne0 : (⟨i.1 - k.1, by omega⟩ : Fin p) ≠ ⟨0, hp⟩ := by
              intro heq; apply hne; apply Fin.ext
              have := congrArg Fin.val heq; dsimp at this; omega
            rw [Pi.single_eq_of_ne hne0, mul_zero]
          · simp [hk]
        · intro hmem; exact absurd (Finset.mem_univ i) hmem
      have hvec : Pi.single lastA u =
          ∑ k : Fin p, u k • (q9 K p (a + 1) ^ k.1) (Pi.single lastA e0) := by
        ext j i
        rw [Finset.sum_apply, Finset.sum_apply]
        by_cases hj : j = lastA
        · subst hj
          simp only [Pi.single_eq_same]
          conv_lhs => rw [hu]
          rw [Finset.sum_apply]
          apply Finset.sum_congr rfl
          intro k _
          simp [q11]
        · simp only [Pi.single_eq_of_ne hj]
          symm
          apply Finset.sum_eq_zero
          intro k _
          simp only [Pi.smul_apply, q11, Pi.single_eq_of_ne hj, map_zero,
            Pi.zero_apply, smul_zero]
      rw [hvec, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, hf_pow]
    have he_single : ∀ u : Fin p → K, e (f (Pi.single lastA u)) = (u, 0) := fun u => by
      rw [hf_single u]; exact he_block u
    -- Pad (Fin a → Fin p → K) into (Fin (a + 1) → Fin p → K) with 0 at lastA
    let pad : (Fin a → Fin p → K) →ₗ[K] (Fin (a + 1) → Fin p → K) :=
      { toFun := fun g j => if h : j.1 < a then g ⟨j.1, h⟩ else 0
        map_add' := fun g1 g2 => by ext j i; by_cases h : j.1 < a <;> simp [h]
        map_smul' := fun c g => by ext j i; by_cases h : j.1 < a <;> simp [h] }
    have hpad_eq : ∀ g, pad (q9 K p a g) = q9 K p (a + 1) (pad g) := by
      intro g; ext j i
      by_cases h : j.1 < a
      · simp [pad, h, q10]
      · simp [pad, h, q10]
    let f' : (Fin a → Fin p → K) →ₗ[K] W :=
      (LinearMap.snd K (Fin p → K) W).comp (e.toLinearMap.comp (f.comp pad))
    have hf'_eq : ∀ g, f' (q9 K p a g) = (T.restrict hW) (f' g) := by
      intro g
      change (e (f (pad (q9 K p a g)))).2 = (T.restrict hW) (e (f (pad g))).2
      rw [hpad_eq, hf_eq, he_eq]
      rfl
    have hf'_inj : Function.Injective f' := by
      intro g1 g2 h
      have h0 : f' (g1 - g2) = 0 := by rw [map_sub, h, sub_self]
      have hprod : e (f (pad (g1 - g2))) = ((e (f (pad (g1 - g2)))).1, 0) :=
        Prod.ext rfl h0
      rw [← he_single (e (f (pad (g1 - g2)))).1] at hprod
      have heq : pad (g1 - g2) = Pi.single lastA (e (f (pad (g1 - g2)))).1 :=
        hf_inj (e.injective hprod)
      have hsub0 : g1 - g2 = 0 := by
        ext j i
        have hj_ne : (⟨j.1, by omega⟩ : Fin (a + 1)) ≠ lastA := by
          intro hcon; have := congrArg Fin.val hcon; dsimp [lastA] at this; omega
        have hval := congrFun (congrFun heq ⟨j.1, by omega⟩) i
        simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, j.2, ↓reduceDIte,
          Pi.single_eq_of_ne hj_ne, Pi.zero_apply] at hval
        exact hval
      exact sub_eq_zero.mp hsub0
    -- Show T.restrict hW has p-th power 0
    have hTpW : (T.restrict hW) ^ p = 0 := by
      ext ⟨v, hv⟩
      have hpow : ∀ k (x : W), (((T.restrict hW) ^ k) x).1 = (T ^ k) x.1 := by
        intro k; induction k with
        | zero => intro x; rfl
        | succ k ihk =>
          intro x
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          exact congrArg T (ihk x)
      rw [hpow, hTp]; rfl
    -- Apply IH to (W, T.restrict hW, f')
    have hW_ih := ih (T.restrict hW) hTpW f' hf'_inj hf'_eq
    -- Show V ⧸ range f ≃ W ⧸ range f' equivariantly via Ψ v = mk (e v).2
    let Ψ : V →ₗ[K] (W ⧸ LinearMap.range f') :=
      (LinearMap.range f').mkQ.comp ((LinearMap.snd K (Fin p → K) W).comp e.toLinearMap)
    have hΨ_ker : LinearMap.ker Ψ = LinearMap.range f := by
      ext v
      simp only [LinearMap.mem_ker, Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.snd_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        LinearMap.mem_range]
      constructor
      · rintro ⟨g, hg⟩
        let u : Fin p → K := (e v).1 - (e (f (pad g))).1
        refine ⟨Pi.single lastA u + pad g, ?_⟩
        apply e.injective
        rw [map_add, map_add, he_single]
        apply Prod.ext
        · simp [u]
        · simp only [Prod.snd_add, zero_add]
          exact hg
      · rintro ⟨x, rfl⟩
        let g : Fin a → Fin p → K := fun j => x ⟨j.1, by omega⟩
        have hx_split : x = Pi.single lastA (x lastA) + pad g := by
          ext j i
          by_cases h : j.1 < a
          · have hne : j ≠ lastA := by
              intro hcon; have := congrArg Fin.val hcon; dsimp [lastA] at this; omega
            simp [pad, h, hne, g]
          · have hj : j = lastA := Fin.ext (by have := j.2; dsimp [lastA]; omega)
            subst hj; simp [pad, h]
        refine ⟨g, ?_⟩
        conv_rhs => rw [hx_split, map_add, map_add, he_single]
        simp [f']
    have hΨ_surj : Function.Surjective Ψ := by
      intro y
      induction y using Submodule.Quotient.induction_on with
      | H w0 =>
        refine ⟨e.symm (0, w0), ?_⟩
        simp [Ψ]
    let eQ : (V ⧸ LinearMap.range f) ≃ₗ[K] (W ⧸ LinearMap.range f') :=
      LinearEquiv.ofBijective
        (Submodule.liftQ (LinearMap.range f) Ψ (by rw [← hΨ_ker]))
        ⟨LinearMap.ker_eq_bot.mp (by
          rw [Submodule.ker_liftQ, hΨ_ker]
          exact eq_bot_iff.mpr fun x hx => by
            rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
            exact (Submodule.Quotient.mk_eq_zero _).mpr hy),
          by
            intro y
            rcases hΨ_surj y with ⟨x, rfl⟩
            exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
    have hQ_eq : EquivRep K
        (Submodule.mapQ (LinearMap.range f) (LinearMap.range f) T
          (by rintro _ ⟨x, rfl⟩; exact ⟨q9 K p (a + 1) x, hf_eq x⟩))
        (Submodule.mapQ (LinearMap.range f') (LinearMap.range f') (T.restrict hW)
          (by rintro _ ⟨g, rfl⟩; exact ⟨q9 K p a g, hf'_eq g⟩)) := by
      refine ⟨⟨eQ, fun x => ?_⟩⟩
      induction x using Submodule.Quotient.induction_on with
      | H v =>
        change Submodule.Quotient.mk (e (T v)).2 =
          Submodule.Quotient.mk ((T.restrict hW) (e v).2)
        rw [he_eq]
        rfl
    -- Combine: T ≃ J_p × W ≃ J_p × (J_p^a × (W / range f')) ≃ J_p^(a+1) × (V / range f)
    have h1 : EquivRep K T
        ((q5 K p).prodMap
          ((q9 K p a).prodMap
            (Submodule.mapQ (LinearMap.range f') (LinearMap.range f') (T.restrict hW)
              (by rintro _ ⟨g, rfl⟩; exact ⟨q9 K p a g, hf'_eq g⟩)))) :=
      q2 hsplit (q3 (q0 K _) hW_ih)
    let assoc : ((Fin p → K) × ((Fin a → Fin p → K) × (W ⧸ LinearMap.range f'))) ≃ₗ[K]
        (((Fin p → K) × (Fin a → Fin p → K)) × (W ⧸ LinearMap.range f')) :=
      { toFun := fun ⟨u, ⟨v, w0⟩⟩ => ((u, v), w0)
        invFun := fun ⟨⟨u, v⟩, w0⟩ => (u, (v, w0))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h2 : EquivRep K
        ((q5 K p).prodMap
          ((q9 K p a).prodMap
            (Submodule.mapQ (LinearMap.range f') (LinearMap.range f') (T.restrict hW)
              (by rintro _ ⟨g, rfl⟩; exact ⟨q9 K p a g, hf'_eq g⟩))))
        (((q5 K p).prodMap (q9 K p a)).prodMap
          (Submodule.mapQ (LinearMap.range f') (LinearMap.range f') (T.restrict hW)
            (by rintro _ ⟨g, rfl⟩; exact ⟨q9 K p a g, hf'_eq g⟩))) :=
      ⟨⟨assoc, fun _ => rfl⟩⟩
    have h3 := q3 (q18 K p a) (q1 hQ_eq)
    exact q2 h1 (q2 h2 h3)

private lemma q53 (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    sumLinearForm K p ≠ 0 := by
  intro h
  have h0 := congrArg (MvPolynomial.coeff (Finsupp.single (0 : ZMod p) 1)) h
  simp only [sumLinearForm, MvPolynomial.coeff_sum, MvPolynomial.coeff_X, MvPolynomial.coeff_zero] at h0
  rw [Finset.sum_eq_single (0 : ZMod p)] at h0
  · simp at h0
  · intro i _ hi
    have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single (0 : ZMod p) 1 := by
      intro heq
      have := congrFun (congrArg DFunLike.coe heq) i
      simp [hi] at this
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ (0 : ZMod p)) hmem

private lemma q54 (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    (sumLinearForm K p).IsHomogeneous 1 := by
  unfold sumLinearForm
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_X K i

private lemma q55 (K : Type*) [Field K] (p : ℕ) [NeZero p] :
    MvPolynomial.rename (fun i : ZMod p => i + 1) (sumLinearForm K p) = sumLinearForm K p := by
  simp only [sumLinearForm, map_sum, MvPolynomial.rename_X]
  exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) MvPolynomial.X

private noncomputable def q56 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) (hm : 1 ≤ m) :
    q31 K p (m - 1) →ₗ[K] q31 K p m where
  toFun f := ⟨f.1 * sumLinearForm K p, by
    simpa [Nat.sub_add_cancel hm] using f.2.mul (q54 K p)⟩
  map_add' f g := by apply Subtype.ext; exact add_mul f.1 g.1 _
  map_smul' c f := by apply Subtype.ext; exact smul_mul_assoc c f.1 _

private lemma q57 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) (hm : 1 ≤ m) :
    Function.Injective (q56 K p m hm) := by
  intro f g h
  apply Subtype.ext
  have h1 : f.1 * sumLinearForm K p = g.1 * sumLinearForm K p := congrArg Subtype.val h
  exact mul_right_cancel₀ (q53 K p) h1

private lemma q58 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) (hm : 1 ≤ m)
    (f : q31 K p (m - 1)) :
    q56 K p m hm (q32 K p (m - 1) f) = q32 K p m (q56 K p m hm f) := by
  apply Subtype.ext
  change MvPolynomial.rename (fun i : ZMod p => i + 1) f.1 * sumLinearForm K p =
    MvPolynomial.rename (fun i : ZMod p => i + 1) (f.1 * sumLinearForm K p)
  rw [map_mul, q55]

private noncomputable def q59 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) :
    q31 K p m →ₗ[K] SymPowReducedReg K p m where
  toFun f := ⟨Ideal.Quotient.mk (Ideal.span {sumLinearForm K p}) f.1,
    Submodule.mem_map.mpr ⟨f.1, f.2, rfl⟩⟩
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' c f := by
    apply Subtype.ext
    change Ideal.Quotient.mk _ (c • f.1) = c • Ideal.Quotient.mk _ f.1
    exact map_smul (Ideal.Quotient.mkₐ K (Ideal.span {sumLinearForm K p})) c f.1

private lemma q60 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) :
    Function.Surjective (q59 K p m) := by
  rintro ⟨x, hx⟩
  rcases Submodule.mem_map.mp hx with ⟨f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, Subtype.ext rfl⟩

private lemma q61 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ)
    (f : q31 K p m) :
    q59 K p m (q32 K p m f) = symPowAction K p m (q59 K p m f) :=
  Subtype.ext rfl

private lemma q62 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) (hm : 1 ≤ m) :
    LinearMap.ker (q59 K p m) = LinearMap.range (q56 K p m hm) := by
  ext f
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hf
    have hmem : f.1 ∈ Ideal.span {sumLinearForm K p} := by
      have h0 : Ideal.Quotient.mk (Ideal.span {sumLinearForm K p}) f.1 = 0 :=
        congrArg Subtype.val hf
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨g, hg⟩
    let g₀ : MvPolynomial (ZMod p) K := MvPolynomial.homogeneousComponent (m - 1) g
    have hg₀ : g₀.IsHomogeneous (m - 1) := MvPolynomial.homogeneousComponent_isHomogeneous (m - 1) g
    refine ⟨⟨g₀, hg₀⟩, ?_⟩
    apply Subtype.ext
    change g₀ * sumLinearForm K p = f.1
    ext d
    by_cases hdeg : (Finsupp.weight (1 : ZMod p → ℕ)) d = m
    · rw [hg, mul_comm (sumLinearForm K p) g]
      simp only [sumLinearForm, Finset.mul_sum, MvPolynomial.coeff_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
      by_cases hi : i ∈ d.support
      · simp only [hi, ↓reduceIte]
        have hpos : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
        let d' : ZMod p →₀ ℕ := d - Finsupp.single i (1 : ℕ)
        have hsubdeg : (Finsupp.weight (1 : ZMod p → ℕ)) d' = m - 1 := by
          simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg ⊢
          have hstep : ∑ j : ZMod p, d' j + 1 = ∑ j : ZMod p, d j := by
            rw [← Finset.add_sum_erase _ (fun j => d' j) (Finset.mem_univ i),
              ← Finset.add_sum_erase _ (fun j => d j) (Finset.mem_univ i)]
            have herase : ∑ j ∈ Finset.univ.erase i, d' j =
                ∑ j ∈ Finset.univ.erase i, d j := by
              apply Finset.sum_congr rfl
              intro j hj
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              change d j - (Finsupp.single i (1 : ℕ)) j = d j
              rw [Finsupp.single_eq_of_ne hne, Nat.sub_zero]
            rw [herase]
            have hdi : d' i = d i - 1 := by
              change d i - (Finsupp.single i (1 : ℕ)) i = d i - 1
              rw [Finsupp.single_eq_same]
            rw [hdi]
            omega
          omega
        have hsubdeg' : Finsupp.degree d' = m - 1 := by
          change d'.sum (fun _ n => n) = m - 1
          simpa [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] using hsubdeg
        change MvPolynomial.coeff d' (MvPolynomial.homogeneousComponent (m - 1) g) = _
        rw [MvPolynomial.coeff_homogeneousComponent, if_pos hsubdeg']
      · simp [hi]
    · have h1 : MvPolynomial.coeff d (g₀ * sumLinearForm K p) = 0 := by
        by_contra hne
        have hhom := (hg₀.mul (q54 K p)) hne
        rw [Nat.sub_add_cancel hm] at hhom
        exact hdeg hhom
      have h2 : MvPolynomial.coeff d f.1 = 0 := by
        by_contra hne
        exact hdeg (f.2 hne)
      rw [h1, h2]
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    change Ideal.Quotient.mk (Ideal.span {sumLinearForm K p}) (g.1 * sumLinearForm K p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨g.1, mul_comm _ _⟩

private lemma q63 (K : Type*) [Field K] (p : ℕ) [NeZero p] (m : ℕ) (hm : 1 ≤ m) :
    EquivRep K (symPowAction K p m)
      (Submodule.mapQ (LinearMap.range (q56 K p m hm)) (LinearMap.range (q56 K p m hm))
        (q32 K p m)
        (by
          rintro _ ⟨g, rfl⟩
          exact ⟨q32 K p (m - 1) g, q58 K p m hm g⟩)) := by
  let e : (q31 K p m ⧸ LinearMap.range (q56 K p m hm)) ≃ₗ[K] SymPowReducedReg K p m :=
    LinearEquiv.ofBijective
      (Submodule.liftQ (LinearMap.range (q56 K p m hm)) (q59 K p m)
        (by rw [← q62 K p m hm]))
      ⟨LinearMap.ker_eq_bot.mp (by
        rw [Submodule.ker_liftQ, q62 K p m hm]
        exact eq_bot_iff.mpr fun x hx => by
          rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero _).mpr hy),
        by
          intro y
          rcases q60 K p m y with ⟨x, rfl⟩
          exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
  refine q1 ⟨⟨e, fun x => ?_⟩⟩
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    exact (q61 K p m f).symm

private lemma q64 (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    EquivRep K (symPowAction K p 0)
      ((jordanAction K 1).prodMap (freeAction K p (freeMultiplicity p 0))) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfm : freeMultiplicity p 0 = 0 := by
    simp [freeMultiplicity]
  rw [hfm]
  -- Show q59 K p 0 is bijective
  have hq0_inj : Function.Injective (q59 K p 0) := by
    intro f g h
    have hsub : q59 K p 0 (f - g) = 0 := by rw [map_sub, h, sub_self]
    have hmem : (f - g).1 ∈ Ideal.span {sumLinearForm K p} := by
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hsub)
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨u, hu⟩
    have hev : MvPolynomial.eval (fun _ : ZMod p => (0 : K)) (f - g).1 = 0 := by
      rw [hu, map_mul]
      have hs0 : MvPolynomial.eval (fun _ : ZMod p => (0 : K)) (sumLinearForm K p) = 0 := by
        simp [sumLinearForm]
      rw [hs0, zero_mul]
    have hfg0 : (f - g).1 = 0 := by
      ext d
      by_cases hd : d = 0
      · subst hd
        rw [MvPolynomial.coeff_zero]
        have hconst : MvPolynomial.eval (fun _ : ZMod p => (0 : K)) (f - g).1 =
            MvPolynomial.coeff 0 (f - g).1 := by
          have hhom : (f - g).1.IsHomogeneous 0 := (f - g).2
          rw [MvPolynomial.eval_eq']
          have hsupp : (f - g).1.support ⊆ {0} := by
            intro e he
            rw [Finset.mem_singleton]
            have hdeg := hhom (MvPolynomial.mem_support_iff.mp he)
            ext i
            simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
            have hle : e i ≤ ∑ j : ZMod p, e j :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            exact Nat.eq_zero_of_le_zero (hle.trans hdeg.le)
          rw [Finset.sum_subset hsupp]
          · simp
          · intro e _ he
            have h0 : MvPolynomial.coeff e (f - g).1 = 0 := MvPolynomial.notMem_support_iff.mp he
            rw [h0, zero_mul]
        rw [← hconst, hev]
      · by_contra hne
        have hdeg := (f - g).2 hne
        apply hd
        ext i
        simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
        have hle : d i ≤ ∑ j : ZMod p, d j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact Nat.eq_zero_of_le_zero (hle.trans hdeg.le)
    exact sub_eq_zero.mp (Subtype.ext hfg0)
  let e0 : q31 K p 0 ≃ₗ[K] SymPowReducedReg K p 0 :=
    LinearEquiv.ofBijective (q59 K p 0) ⟨hq0_inj, q60 K p 0⟩
  have h1 : EquivRep K (symPowAction K p 0) (q32 K p 0) :=
    q1 ⟨⟨e0, fun f => (q61 K p 0 f).symm⟩⟩
  -- q31 K p 0 ≃ (Fin 1 → K) × (Fin 0 → Fin p → K)
  let e1 : q31 K p 0 ≃ₗ[K] (Fin 1 → K) × (Fin 0 → Fin p → K) :=
    { toFun := fun f => (fun _ => MvPolynomial.coeff 0 f.1, Fin.elim0)
      invFun := fun x => ⟨MvPolynomial.C (x.1 0), MvPolynomial.isHomogeneous_C (ZMod p) (x.1 0)⟩
      map_add' := fun _ _ => Prod.ext (by ext _; simp) (funext fun i => Fin.elim0 i)
      map_smul' := fun _ _ => Prod.ext (by ext _; simp) (funext fun i => Fin.elim0 i)
      left_inv := fun f => by
        apply Subtype.ext; ext d
        by_cases hd : d = 0
        · subst hd; simp [MvPolynomial.coeff_C]
        · simp only [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
          symm
          by_contra hne
          have hdeg := f.2 hne
          apply hd; ext i
          simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
          have hle : d i ≤ ∑ j : ZMod p, d j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          exact Nat.eq_zero_of_le_zero (hle.trans hdeg.le)
      right_inv := fun ⟨u, _⟩ => by
        apply Prod.ext
        · ext i
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; simp [MvPolynomial.coeff_C]
        · exact funext fun i => Fin.elim0 i }
  have h2 : EquivRep K (q32 K p 0) ((jordanAction K 1).prodMap (freeAction K p 0)) := by
    refine ⟨⟨e1, fun f => ?_⟩⟩
    apply Prod.ext
    · ext i
      have hi : ¬ (0 < i.1) := by omega
      change MvPolynomial.coeff 0 (MvPolynomial.rename (fun j : ZMod p => j + 1) f.1) =
        MvPolynomial.coeff 0 f.1 + if h : 0 < i.1 then _ else 0
      simp only [hi, ↓reduceDIte, add_zero]
      have hfC : f.1 = MvPolynomial.C (MvPolynomial.coeff 0 f.1) :=
        (congrArg Subtype.val (e1.left_inv f)).symm
      conv_lhs => rw [hfC, MvPolynomial.rename_C, MvPolynomial.coeff_C]
      simp
    · exact funext fun i => Fin.elim0 i
  exact q2 h1 h2

private lemma q65 {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    (m + p - 1).choose m = (m + p - 2).choose (m - 1) + (m + p - 2).choose m := by
  have h1 : (m + p - 2) + 1 = m + p - 1 := by omega
  have h2 : (m - 1) + 1 = m := by omega
  have h := Nat.choose_succ_succ (m + p - 2) (m - 1)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, h1, h2] at h
  exact h

private lemma q66 {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (h : m % p = 0) :
    (m - 1) % p ≠ 0 := by
  intro h1
  have hd1 : p ∣ m := Nat.dvd_of_mod_eq_zero h
  have hd2 : p ∣ m - 1 := Nat.dvd_of_mod_eq_zero h1
  have hd : p ∣ m - (m - 1) := Nat.dvd_sub hd1 hd2
  have hsub : m - (m - 1) = 1 := by omega
  rw [hsub] at hd
  have := Nat.le_of_dvd (by omega) hd
  omega

private lemma q67 {p m : ℕ} (h : 2 ≤ m % p) : 1 ≤ m := by
  by_contra h0
  have hm0 : m = 0 := by omega
  subst hm0
  simp at h

private lemma q68 {p m : ℕ} (hp : 2 ≤ p) (h : 2 ≤ m % p) :
    (m - 1) % p ≠ 0 := by
  have hlt : m % p < p := Nat.mod_lt m (by omega)
  have hdiv : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
  have hsub : m - 1 = p * (m / p) + (m % p - 1) := by omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma q69 {p m : ℕ} (h : m % p = 1) : 1 ≤ m := by
  by_contra h0
  have hm0 : m = 0 := by omega
  subst hm0
  simp at h

private lemma q70 {p m : ℕ} (h : m % p = 1) :
    (m - 1) % p = 0 := by
  have hdiv : m = p * (m / p) + m % p := (Nat.div_add_mod m p).symm
  have hsub : m - 1 = p * (m / p) := by omega
  rw [hsub, Nat.mul_mod_right]

private lemma q71 (K : Type*) [Field K] (p m : ℕ)
    [Fact p.Prime] [CharP K p] (hmod : m % p = 0) :
    p ∣ ((m + p - 2).choose m - 1) ∧
    EquivRep K (symPowAction K p m)
      ((jordanAction K 1).prodMap (freeAction K p (freeMultiplicity p m))) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨by simp, q64 K p⟩
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hprev_mod : (m - 1) % p ≠ 0 := q66 hp2 hm hmod
    rcases (q51 K p (m - 1)).2 hprev_mod with ⟨a, ha_card, ha_eq⟩
    rcases (q51 K p m).1 hmod with ⟨b, hb_card, hb_eq⟩
    have : FiniteDimensional K (q31 K p m) := q46 K p m
    let T : q31 K p m →ₗ[K] q31 K p m := q32 K p m - LinearMap.id
    have hTp : T ^ p = 0 :=
      q26 (q32 K p m) (q34 K p m)
    -- Compose q56 with equiv (freeAction K p a ≃ q32 K p (m - 1))
    rcases q1 ha_eq with ⟨⟨ePrev, hePrev⟩⟩
    let f : (Fin a → Fin p → K) →ₗ[K] q31 K p m :=
      (q56 K p m hm).comp ePrev.toLinearMap
    have hf_inj : Function.Injective f := (q57 K p m hm).comp ePrev.injective
    have hf_eq : ∀ x, f (q9 K p a x) = T (f x) := by
      intro x
      change q56 K p m hm (ePrev (freeAction K p a x - x)) =
        q32 K p m (q56 K p m hm (ePrev x)) - q56 K p m hm (ePrev x)
      rw [map_sub, map_sub, hePrev, q58]
    have hrange_eq : LinearMap.range f = LinearMap.range (q56 K p m hm) := by
      ext y
      simp only [LinearMap.mem_range, f, LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨ePrev x, rfl⟩
      · rintro ⟨g, rfl⟩; exact ⟨ePrev.symm g, by simp⟩
    have hsplit := q52 hp1 a T hTp f hf_inj hf_eq
    -- Identify mapQ (range f) with symPowAction K p m - id
    have hsym_q : EquivRep K
        (Submodule.mapQ (LinearMap.range f) (LinearMap.range f) T
          (by rintro _ ⟨x, rfl⟩; exact ⟨q9 K p a x, hf_eq x⟩))
        (symPowAction K p m - LinearMap.id) := by
      have hq1 : EquivRep K
          (Submodule.mapQ (LinearMap.range f) (LinearMap.range f) (q32 K p m)
            (by
              rintro _ ⟨x, rfl⟩
              rw [hrange_eq]
              exact ⟨q32 K p (m - 1) (ePrev x), q58 K p m hm (ePrev x)⟩))
          (Submodule.mapQ (LinearMap.range (q56 K p m hm)) (LinearMap.range (q56 K p m hm))
            (q32 K p m)
            (by rintro _ ⟨g, rfl⟩; exact ⟨q32 K p (m - 1) g, q58 K p m hm g⟩)) := by
        refine ⟨⟨Submodule.quotEquivOfEq _ _ hrange_eq, fun x => ?_⟩⟩
        induction x using Submodule.Quotient.induction_on with
        | H y => rfl
      have hq2 := q2 hq1 (q1 (q63 K p m hm))
      rw [q4] at hq2
      refine q2 ?_ hq2
      refine ⟨⟨LinearEquiv.refl K _, fun x => ?_⟩⟩
      induction x using Submodule.Quotient.induction_on with
      | H y => rfl
    -- Now: (q9 a × (symPowAction m - id)) ≃ (q32 m - id) ≃ (q5 1 × q9 b)
    have hcomb : EquivRep K ((q9 K p a).prodMap (symPowAction K p m - LinearMap.id))
        ((q5 K 1).prodMap (q9 K p b)) := by
      have h1 := q1 (q2 hsplit (q3 (q0 K _) hsym_q))
      have h2 := (q4 _ _).mp hb_eq
      rw [q25] at h2
      exact q2 h1 h2
    have : FiniteDimensional K (SymPowReducedReg K p m) :=
      Module.Finite.of_surjective (q59 K p m) (q60 K p m)
    have hTpSym : (symPowAction K p m - LinearMap.id) ^ p = 0 := by
      have hpow : symPowAction K p m ^ p = 1 := by
        ext x
        rcases q60 K p m x with ⟨g, rfl⟩
        have hstep : ∀ k, (symPowAction K p m ^ k) (q59 K p m g) =
            q59 K p m ((q32 K p m ^ k) g) := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
            rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihk,
              q61]
        rw [hstep, q34]; rfl
      exact q26 (symPowAction K p m) hpow
    rcases q23 hp2 (symPowAction K p m - LinearMap.id) hTpSym hcomb with ⟨hle, hres⟩
    have hpascal := q65 hp2 hm
    have hprev_idx : m - 1 + p - 1 = m + p - 2 := by omega
    rw [hprev_idx] at ha_card
    have hchoose : (m + p - 2).choose m = 1 + (b - a) * p := by
      have : a * p + (m + p - 2).choose m = 1 + b * p := by rw [ha_card, ← hpascal, ← hb_card]
      rw [Nat.sub_mul]
      have : a * p ≤ b * p := Nat.mul_le_mul_right p hle
      omega
    have hfm : freeMultiplicity p m = b - a := by
      unfold freeMultiplicity
      simp only [hmod, ↓reduceIte, hchoose, Nat.add_sub_cancel_left]
      exact Nat.mul_div_cancel _ hp.pos
    refine ⟨⟨b - a, by rw [hchoose, Nat.add_sub_cancel_left, mul_comm]⟩, ?_⟩
    rw [hfm, q4, q25]
    exact hres

private lemma q72 (K : Type*) [Field K] (p m : ℕ)
    [Fact p.Prime] [CharP K p] (hmod : 2 ≤ m % p) :
    p ∣ (m + p - 2).choose m ∧
    EquivRep K (symPowAction K p m) (freeAction K p (freeMultiplicity p m)) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm : 1 ≤ m := q67 hmod
  have hmod_ne0 : m % p ≠ 0 := by omega
  have hmod_ne1 : m % p ≠ 1 := by omega
  have hprev_mod : (m - 1) % p ≠ 0 := q68 hp2 hmod
  rcases (q51 K p (m - 1)).2 hprev_mod with ⟨a, ha_card, ha_eq⟩
  rcases (q51 K p m).2 hmod_ne0 with ⟨b, hb_card, hb_eq⟩
  have : FiniteDimensional K (q31 K p m) := q46 K p m
  let T : q31 K p m →ₗ[K] q31 K p m := q32 K p m - LinearMap.id
  have hTp : T ^ p = 0 :=
    q26 (q32 K p m) (q34 K p m)
  rcases q1 ha_eq with ⟨⟨ePrev, hePrev⟩⟩
  let f : (Fin a → Fin p → K) →ₗ[K] q31 K p m :=
    (q56 K p m hm).comp ePrev.toLinearMap
  have hf_inj : Function.Injective f := (q57 K p m hm).comp ePrev.injective
  have hf_eq : ∀ x, f (q9 K p a x) = T (f x) := by
    intro x
    change q56 K p m hm (ePrev (freeAction K p a x - x)) =
      q32 K p m (q56 K p m hm (ePrev x)) - q56 K p m hm (ePrev x)
    rw [map_sub, map_sub, hePrev, q58]
  have hrange_eq : LinearMap.range f = LinearMap.range (q56 K p m hm) := by
    ext y
    simp only [LinearMap.mem_range, f, LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨ePrev x, rfl⟩
    · rintro ⟨g, rfl⟩; exact ⟨ePrev.symm g, by simp⟩
  have hsplit := q52 hp1 a T hTp f hf_inj hf_eq
  have hsym_q : EquivRep K
      (Submodule.mapQ (LinearMap.range f) (LinearMap.range f) T
        (by rintro _ ⟨x, rfl⟩; exact ⟨q9 K p a x, hf_eq x⟩))
      (symPowAction K p m - LinearMap.id) := by
    have hq1 : EquivRep K
        (Submodule.mapQ (LinearMap.range f) (LinearMap.range f) (q32 K p m)
          (by
            rintro _ ⟨x, rfl⟩
            rw [hrange_eq]
            exact ⟨q32 K p (m - 1) (ePrev x), q58 K p m hm (ePrev x)⟩))
        (Submodule.mapQ (LinearMap.range (q56 K p m hm)) (LinearMap.range (q56 K p m hm))
          (q32 K p m)
          (by rintro _ ⟨g, rfl⟩; exact ⟨q32 K p (m - 1) g, q58 K p m hm g⟩)) := by
      refine ⟨⟨Submodule.quotEquivOfEq _ _ hrange_eq, fun x => ?_⟩⟩
      induction x using Submodule.Quotient.induction_on with
      | H y => rfl
    have hq2 := q2 hq1 (q1 (q63 K p m hm))
    rw [q4] at hq2
    refine q2 ?_ hq2
    refine ⟨⟨LinearEquiv.refl K _, fun x => ?_⟩⟩
    induction x using Submodule.Quotient.induction_on with
    | H y => rfl
  have hcomb : EquivRep K ((q9 K p a).prodMap (symPowAction K p m - LinearMap.id))
      (q9 K p b) := by
    have h1 := q1 (q2 hsplit (q3 (q0 K _) hsym_q))
    have h2 := (q4 _ _).mp hb_eq
    exact q2 h1 h2
  have : FiniteDimensional K (SymPowReducedReg K p m) :=
    Module.Finite.of_surjective (q59 K p m) (q60 K p m)
  have hTpSym : (symPowAction K p m - LinearMap.id) ^ p = 0 := by
    have hpow : symPowAction K p m ^ p = 1 := by
      ext x
      rcases q60 K p m x with ⟨g, rfl⟩
      have hstep : ∀ k, (symPowAction K p m ^ k) (q59 K p m g) =
          q59 K p m ((q32 K p m ^ k) g) := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihk,
            q61]
      rw [hstep, q34]; rfl
    exact q26 (symPowAction K p m) hpow
  rcases q22 hp1 (symPowAction K p m - LinearMap.id) hTpSym hcomb with ⟨hle, hres⟩
  have hpascal := q65 hp2 hm
  have hprev_idx : m - 1 + p - 1 = m + p - 2 := by omega
  rw [hprev_idx] at ha_card
  have hchoose : (m + p - 2).choose m = (b - a) * p := by
    have : a * p + (m + p - 2).choose m = b * p := by rw [ha_card, ← hpascal, ← hb_card]
    rw [Nat.sub_mul]
    have : a * p ≤ b * p := Nat.mul_le_mul_right p hle
    omega
  have hfm : freeMultiplicity p m = b - a := by
    unfold freeMultiplicity
    simp only [hmod_ne0, hmod_ne1, ↓reduceIte, Nat.sub_zero, hchoose]
    exact Nat.mul_div_cancel _ hp.pos
  refine ⟨⟨b - a, by rw [hchoose, mul_comm]⟩, ?_⟩
  rw [hfm, q4]
  exact hres

private lemma q73 (K : Type*) [Field K] (p m : ℕ)
    [Fact p.Prime] [CharP K p] (hmod : m % p = 1) :
    p ∣ ((m + p - 2).choose m - (p - 1)) ∧
    EquivRep K (symPowAction K p m)
      ((jordanAction K (p - 1)).prodMap (freeAction K p (freeMultiplicity p m))) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp1 : 1 ≤ p := by omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm : 1 ≤ m := q69 hmod
  have hmod_ne0 : m % p ≠ 0 := by omega
  have hprev_mod : (m - 1) % p = 0 := q70 hmod
  rcases (q51 K p (m - 1)).1 hprev_mod with ⟨a, ha_card, ha_eq⟩
  rcases (q51 K p m).2 hmod_ne0 with ⟨b, hb_card, hb_eq⟩
  have : FiniteDimensional K (q31 K p m) := q46 K p m
  let T : q31 K p m →ₗ[K] q31 K p m := q32 K p m - LinearMap.id
  have hTp : T ^ p = 0 := q26 (q32 K p m) (q34 K p m)
  rcases q1 ha_eq with ⟨⟨ePrev, hePrev⟩⟩
  -- Free part f : J_p^a → q31 K p m
  let f : (Fin a → Fin p → K) →ₗ[K] q31 K p m :=
    (q56 K p m hm).comp (ePrev.toLinearMap.comp (LinearMap.inr K (Fin 1 → K) (Fin a → Fin p → K)))
  have hf_inj : Function.Injective f :=
    (q57 K p m hm).comp (ePrev.injective.comp fun x y h => congrArg Prod.snd h)
  have hf_eq : ∀ x, f (q9 K p a x) = T (f x) := by
    intro x
    have hstep : ePrev (0, freeAction K p a x - x) =
        q32 K p (m - 1) (ePrev (0, x)) - ePrev (0, x) := by
      have h1 := hePrev (0, x)
      have h0 : jordanAction K 1 (0 : Fin 1 → K) = 0 := map_zero _
      simp only [LinearMap.prodMap_apply, h0] at h1
      rw [← h1, ← map_sub]
      congr 1
      exact Prod.ext (by simp) rfl
    change q56 K p m hm (ePrev (0, freeAction K p a x - x)) =
      q32 K p m (q56 K p m hm (ePrev (0, x))) - q56 K p m hm (ePrev (0, x))
    rw [hstep, map_sub, q58]
  -- Split off f from q31 K p m
  have hsplit := q52 hp1 a T hTp f hf_inj hf_eq
  let Tmid := Submodule.mapQ (LinearMap.range f) (LinearMap.range f) T
    (by rintro _ ⟨x, rfl⟩; exact ⟨q9 K p a x, hf_eq x⟩)
  have hcomb : EquivRep K ((q9 K p a).prodMap Tmid) (q9 K p b) :=
    q2 (q1 hsplit) ((q4 _ _).mp hb_eq)
  have hTpMid : Tmid ^ p = 0 := by
    apply LinearMap.ext; intro x
    induction x using Submodule.Quotient.induction_on with
    | H g =>
      have hpow : ∀ k, (Tmid ^ k) (Submodule.Quotient.mk g) = Submodule.Quotient.mk ((T ^ k) g) := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ihk]; rfl
      rw [hpow, hTp]; rfl
  rcases q22 hp1 Tmid hTpMid hcomb with ⟨hle, hmid_free⟩
  rcases hmid_free with ⟨⟨eMid, heMid⟩⟩
  -- Image of the J_1 summand in (Fin (b - a) → Fin p → K)
  let v₀ : q31 K p m := q56 K p m hm (ePrev (fun _ => 1, 0))
  let v : Fin (b - a) → Fin p → K := eMid (Submodule.Quotient.mk v₀)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hmk0 : (Submodule.Quotient.mk v₀ : q31 K p m ⧸ LinearMap.range f) = 0 :=
      eMid.injective (hv0.trans (map_zero eMid).symm)
    rw [Submodule.Quotient.mk_eq_zero] at hmk0
    rcases hmk0 with ⟨g, hg⟩
    have heq : (0, g) = ((fun _ : Fin 1 => (1 : K)), (0 : Fin a → Fin p → K)) :=
      ePrev.injective (q57 K p m hm hg)
    have h01 := congrFun (congrArg Prod.fst heq) 0
    exact zero_ne_one h01
  have hTv : q9 K p (b - a) v = 0 := by
    have hTv₀ : T v₀ = 0 := by
      change q32 K p m (q56 K p m hm (ePrev (fun _ => 1, 0))) -
        q56 K p m hm (ePrev (fun _ => 1, 0)) = 0
      rw [← q58]
      have hfix : q32 K p (m - 1) (ePrev (fun _ => 1, 0)) = ePrev (fun _ => 1, 0) := by
        have h1 := (hePrev (fun _ => 1, 0)).symm
        have hj1 : jordanAction K 1 (fun _ : Fin 1 => (1 : K)) = fun _ => 1 := by
          ext i
          simp [jordanAction]
        have hf0 : freeAction K p a 0 = 0 := map_zero _
        simpa [LinearMap.prodMap_apply, hj1, hf0] using h1
      rw [hfix, sub_self]
    rw [← heMid]
    have hmid0 : Tmid (Submodule.Quotient.mk v₀) = 0 := by
      change Submodule.Quotient.mk (T v₀) = 0
      rw [hTv₀]; rfl
    rw [hmid0, map_zero]
  -- Quotient of (Fin (b - a) → Fin p → K) by K ∙ v is J_{p-1} × J_p^{b - a - 1}
  rcases q24 hp1 v hv_ne hTv with ⟨hba_pos, hquot_res⟩
  -- Connect SymPowReducedReg K p m to (Fin (b - a) → Fin p → K) ⧸ K ∙ v
  let π : q31 K p m →ₗ[K] ((Fin (b - a) → Fin p → K) ⧸ Submodule.span K ({v} : Set _)) :=
    (Submodule.span K ({v} : Set _)).mkQ.comp (eMid.toLinearMap.comp (LinearMap.range f).mkQ)
  have hπ_ker : LinearMap.ker π = LinearMap.range (q56 K p m hm) := by
    ext y
    simp only [LinearMap.mem_ker, π, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton,
      LinearMap.mem_range]
    constructor
    · rintro ⟨c, hc⟩
      have hmk : (Submodule.Quotient.mk (y - c • v₀) : q31 K p m ⧸ LinearMap.range f) = 0 := by
        apply eMid.injective
        rw [map_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, map_sub, map_smul]
        exact sub_eq_zero.mpr hc.symm
      rw [Submodule.Quotient.mk_eq_zero] at hmk
      rcases hmk with ⟨g, hg⟩
      refine ⟨ePrev (fun _ => c, g), ?_⟩
      have hdecomp : (fun _ : Fin 1 => c, g) = c • (fun _ => 1, 0) + (0, g) := by
        apply Prod.ext
        · ext _; simp
        · simp
      rw [hdecomp, map_add, map_smul, map_add, map_smul]
      change c • v₀ + f g = y
      rw [hg, add_sub_cancel]
    · rintro ⟨u, rfl⟩
      let pair := ePrev.symm u
      have hu : u = ePrev pair := (ePrev.apply_symm_apply u).symm
      have hdecomp : pair = pair.1 0 • (fun _ => 1, 0) + (0, pair.2) := by
        apply Prod.ext
        · ext i
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; simp
        · simp
      refine ⟨pair.1 0, ?_⟩
      conv_rhs => rw [hu, hdecomp, map_add, map_smul, map_add, map_smul]
      change pair.1 0 • v = eMid (Submodule.Quotient.mk (pair.1 0 • v₀ + f pair.2))
      have hmk_f : (Submodule.Quotient.mk (f pair.2) : q31 K p m ⧸ LinearMap.range f) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨pair.2, rfl⟩
      rw [Submodule.Quotient.mk_add, hmk_f, add_zero, Submodule.Quotient.mk_smul, map_smul]
  have hπ_surj : Function.Surjective π := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | H w0 =>
      induction h : eMid.symm w0 using Submodule.Quotient.induction_on with
      | H y =>
        refine ⟨y, ?_⟩
        change Submodule.Quotient.mk (eMid (Submodule.Quotient.mk y)) = Submodule.Quotient.mk w0
        rw [← h, eMid.apply_symm_apply]
  let eDesc : (q31 K p m ⧸ LinearMap.range (q56 K p m hm)) ≃ₗ[K]
      ((Fin (b - a) → Fin p → K) ⧸ Submodule.span K ({v} : Set _)) :=
    LinearEquiv.ofBijective
      (Submodule.liftQ (LinearMap.range (q56 K p m hm)) π (by rw [← hπ_ker]))
      ⟨LinearMap.ker_eq_bot.mp (by
        rw [Submodule.ker_liftQ, hπ_ker]
        exact eq_bot_iff.mpr fun x hx => by
          rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero _).mpr hy),
        by
          intro z
          rcases hπ_surj z with ⟨y, rfl⟩
          exact ⟨Submodule.Quotient.mk y, rfl⟩⟩
  have hdesc_eq : EquivRep K
      (Submodule.mapQ (LinearMap.range (q56 K p m hm)) (LinearMap.range (q56 K p m hm)) T
        (by
          rintro _ ⟨g, rfl⟩
          refine ⟨q32 K p (m - 1) g - g, ?_⟩
          rw [map_sub, q58]; rfl))
      (Submodule.mapQ (Submodule.span K ({v} : Set _)) (Submodule.span K ({v} : Set _))
        (q9 K p (b - a))
        (by rw [Submodule.span_singleton_le_iff_mem]; simp [Submodule.mem_comap, hTv])) := by
    refine ⟨⟨eDesc, fun x => ?_⟩⟩
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      change Submodule.Quotient.mk (eMid (Submodule.Quotient.mk (T y))) =
        Submodule.Quotient.mk (q9 K p (b - a) (eMid (Submodule.Quotient.mk y)))
      rw [← heMid]
      rfl
  have hsym_nilp : EquivRep K (symPowAction K p m - LinearMap.id)
      ((q5 K (p - 1)).prodMap (q9 K p (b - a - 1))) := by
    have hq := (q4 _ _).mp (q63 K p m hm)
    have hq' : EquivRep K (symPowAction K p m - LinearMap.id)
        (Submodule.mapQ (LinearMap.range (q56 K p m hm)) (LinearMap.range (q56 K p m hm)) T
          (by
            rintro _ ⟨g, rfl⟩
            refine ⟨q32 K p (m - 1) g - g, ?_⟩
            rw [map_sub, q58]; rfl)) := by
      refine q2 hq ⟨⟨LinearEquiv.refl K _, fun x => ?_⟩⟩
      induction x using Submodule.Quotient.induction_on with
      | H y => rfl
    exact q2 hq' (q2 hdesc_eq hquot_res)
  -- Arithmetic
  have hpascal := q65 hp2 hm
  have hprev_idx : m - 1 + p - 1 = m + p - 2 := by omega
  rw [hprev_idx] at ha_card
  have hchoose : (m + p - 2).choose m = (p - 1) + (b - a - 1) * p := by
    have h1 : (1 + a * p) + (m + p - 2).choose m = b * p := by
      rw [ha_card, ← hpascal, ← hb_card]
    have h2 : (b - a - 1) * p + p = (b - a) * p := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hba_pos]
    have h3 : (b - a) * p + a * p = b * p := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hle]
    omega
  have hfm : freeMultiplicity p m = b - a - 1 := by
    unfold freeMultiplicity
    simp only [hmod, one_ne_zero, ↓reduceIte, hchoose, Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel _ hp.pos
  refine ⟨⟨b - a - 1, by rw [hchoose, Nat.add_sub_cancel_left, mul_comm]⟩, ?_⟩
  rw [hfm, q4, q25]
  exact hsym_nilp

end OMA_mo_200141_Proof

/-! ### Section 5: Final theorem `OMA.solution` -/

theorem OMA.solution : type_of% @OMA.S_mo_200141.main := by
  intro p hp K hF hC
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hred : EquivRep K (reducedRegAction K p) (jordanAction K (p - 1)) :=
    OMA_mo_200141_Proof.q30 K p
  have hsym1 : EquivRep K (symPowAction K p 1) (reducedRegAction K p) := by
    have hmod1 : 1 % p = 1 := Nat.mod_eq_of_lt hp_prime.one_lt
    have h1 := (OMA_mo_200141_Proof.q73 K p 1 hmod1).2
    have hfm1 : freeMultiplicity p 1 = 0 := by
      unfold freeMultiplicity
      have hc : (1 + p - 2).choose 1 = p - 1 := by
        rw [Nat.choose_one_right]; omega
      simp [hmod1, hc]
    rw [hfm1] at h1
    let drop0 : ((Fin (p - 1) → K) × (Fin 0 → Fin p → K)) ≃ₗ[K] (Fin (p - 1) → K) :=
      { toFun := fun x => x.1
        invFun := fun u => (u, Fin.elim0)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i)
        right_inv := fun _ => rfl }
    have hdrop : EquivRep K ((jordanAction K (p - 1)).prodMap (freeAction K p 0))
        (jordanAction K (p - 1)) := ⟨⟨drop0, fun _ => rfl⟩⟩
    exact OMA_mo_200141_Proof.q2 h1
      (OMA_mo_200141_Proof.q2 hdrop (OMA_mo_200141_Proof.q1 hred))
  refine ⟨⟨hsym1, hred⟩, fun m => ⟨?_, ?_, ?_⟩⟩
  · exact OMA_mo_200141_Proof.q71 K p m
  · exact OMA_mo_200141_Proof.q73 K p m
  · exact OMA_mo_200141_Proof.q72 K p m
