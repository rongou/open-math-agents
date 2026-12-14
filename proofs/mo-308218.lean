import OMAStatements.S_mo_308218

namespace OMA.P_mo_308218

open OMA.S_mo_308218

universe u

noncomputable section

/-- A group is complete if its conjugation homomorphism `G →* MulAut G` is bijective. -/
def IsComplete (G : Type u) [Group G] : Prop :=
  Function.Bijective (MulAut.conj (G := G))

/-- A group is nonabelian if it has two elements that do not commute. -/
def Nonabelian (G : Type u) [Group G] : Prop :=
  ∃ x y : G, x * y ≠ y * x

/-- Pushing an isomorphism `A ≃* B` to `MulAut A ≃* MulAut B`. -/
def mulAutCongr {A B : Type u} [Group A] [Group B] (e : A ≃* B) :
    MulAut A ≃* MulAut B where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv φ := by ext a; simp
  right_inv ψ := by ext b; simp
  map_mul' φ₁ φ₂ := by ext b; simp

lemma mulAutCongr_conj {A B : Type u} [Group A] [Group B] (e : A ≃* B) (a : A) :
    mulAutCongr e (MulAut.conj a) = MulAut.conj (e a) := by
  ext b
  simp [mulAutCongr, MulAut.conj_apply]

lemma isComplete_of_mulEquiv {A B : Type u} [Group A] [Group B] (e : A ≃* B)
    (hA : IsComplete A) : IsComplete B := by
  have hcomp : (mulAutCongr e).toMonoidHom.comp (MulAut.conj (G := A)) =
      (MulAut.conj (G := B)).comp e.toMonoidHom := by
    ext a b
    simpa [MonoidHom.comp_apply] using congrArg (fun φ : MulAut B => φ b) (mulAutCongr_conj e a)
  have hbij : Function.Bijective ((MulAut.conj (G := B)).comp e.toMonoidHom) := by
    rw [← hcomp]
    exact (mulAutCongr e).bijective.comp hA
  exact (Function.Bijective.of_comp_iff (MulAut.conj (G := B)) e.bijective).mp hbij

lemma subgroup_map_normal_of_mulEquiv {G H : Type u} [Group G] [Group H]
    (N : Subgroup G) [N.Normal] (φ : G ≃* H) : (N.map φ.toMonoidHom).Normal := by
  constructor
  rintro _ ⟨a, ha, rfl⟩ h
  refine ⟨φ.symm h * a * (φ.symm h)⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› a ha (φ.symm h), ?_⟩
  simp

lemma conj_mul_eq {G : Type u} [Group G] (φ : MulAut G) (x : G) :
    φ * MulAut.conj x * φ⁻¹ = MulAut.conj (φ x) := by
  ext y
  change φ (x * φ.symm y * x⁻¹) = φ x * y * (φ x)⁻¹
  simp

section Burnside

variable {M : Type u} [Group M]

lemma center_eq_bot_of_simple_nonabelian [IsSimpleGroup M] (hM : Nonabelian M) :
    Subgroup.center M = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center M) inferInstance with h | h
  · exact h
  · exfalso
    obtain ⟨x, y, hxy⟩ := hM
    have hx : x ∈ Subgroup.center M := h.symm ▸ Subgroup.mem_top x
    exact hxy (Subgroup.mem_center_iff.mp hx y).symm

lemma conj_injective_of_simple_nonabelian [IsSimpleGroup M] (hM : Nonabelian M) :
    Function.Injective (MulAut.conj (G := M)) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  ext x
  simp only [MonoidHom.mem_ker, Subgroup.mem_bot]
  constructor
  · intro hx
    have hxc : x ∈ Subgroup.center M := Subgroup.mem_center_iff.mpr fun y => by
      have h1 := DFunLike.congr_fun hx y
      simp only [MulAut.conj_apply, MulAut.one_apply] at h1
      exact eq_mul_inv_iff_mul_eq.mp h1.symm
    rw [center_eq_bot_of_simple_nonabelian hM] at hxc
    exact hxc
  · rintro rfl; simp

/-- The inner automorphism subgroup `Inn(M) ≤ MulAut M`. -/
def innSubgroup (M : Type u) [Group M] : Subgroup (MulAut M) :=
  (MulAut.conj (G := M)).range

lemma innSubgroup_normal (M : Type u) [Group M] : (innSubgroup M).Normal := by
  constructor
  intro f hf φ
  rcases hf with ⟨x, rfl⟩
  exact ⟨φ x, (conj_mul_eq φ x).symm⟩

lemma centralizer_inn_eq_bot [IsSimpleGroup M] (hM : Nonabelian M) :
    Subgroup.centralizer (innSubgroup M : Set (MulAut M)) = ⊥ := by
  ext φ
  simp only [Subgroup.mem_centralizer_iff, SetLike.mem_coe, Subgroup.mem_bot]
  constructor
  · intro hφ
    ext x
    have hcomm : MulAut.conj x * φ = φ * MulAut.conj x := hφ _ ⟨x, rfl⟩
    have hconj : MulAut.conj (φ x) = MulAut.conj x := by
      rw [← conj_mul_eq φ x, ← hcomm]
      group
    exact conj_injective_of_simple_nonabelian hM hconj
  · rintro rfl _ _; simp

lemma inn_le_of_normal_ne_bot [IsSimpleGroup M] (hM : Nonabelian M)
    (N : Subgroup (MulAut M)) [N.Normal] (hN : N ≠ ⊥) :
    innSubgroup M ≤ N := by
  have hne : ∃ φ ∈ N, φ ≠ 1 := by
    by_contra h
    push Not at h
    apply hN
    ext φ
    simp only [Subgroup.mem_bot]
    exact ⟨h φ, fun h1 => h1 ▸ N.one_mem⟩
  obtain ⟨φ, hφN, hφ1⟩ := hne
  have hnotc : φ ∉ Subgroup.centralizer (innSubgroup M : Set (MulAut M)) := by
    rw [centralizer_inn_eq_bot hM, Subgroup.mem_bot]
    exact hφ1
  rw [Subgroup.mem_centralizer_iff] at hnotc
  push Not at hnotc
  obtain ⟨ψ, ⟨x, rfl⟩, hcomm⟩ := hnotc
  let c : MulAut M := φ * MulAut.conj x * φ⁻¹ * (MulAut.conj x)⁻¹
  have hc_ne : c ≠ 1 := by
    intro h1
    apply hcomm
    have h2 : φ * MulAut.conj x * φ⁻¹ = MulAut.conj x := mul_inv_eq_one.mp h1
    calc MulAut.conj x * φ = (φ * MulAut.conj x * φ⁻¹) * φ := by rw [h2]
      _ = φ * MulAut.conj x := by group
  have hc_N : c ∈ N := by
    have h1 : φ ∈ N := hφN
    have h2 : MulAut.conj x * φ⁻¹ * (MulAut.conj x)⁻¹ ∈ N :=
      Subgroup.Normal.conj_mem ‹N.Normal› φ⁻¹ (N.inv_mem hφN) (MulAut.conj x)
    have h3 : φ * (MulAut.conj x * φ⁻¹ * (MulAut.conj x)⁻¹) = c := by
      dsimp [c]; group
    rw [← h3]
    exact N.mul_mem h1 h2
  have hc_inn : c ∈ innSubgroup M := by
    refine ⟨φ x * x⁻¹, ?_⟩
    rw [map_mul, map_inv, ← conj_mul_eq φ x]
  let K : Subgroup M := N.comap (MulAut.conj (G := M))
  have hKn : K.Normal := Subgroup.Normal.comap ‹N.Normal› _
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    apply hc_ne
    rcases hc_inn with ⟨y, hy⟩
    have hyK : y ∈ K := by
      change MulAut.conj y ∈ N
      rw [hy]
      exact hc_N
    rw [hbot, Subgroup.mem_bot] at hyK
    rw [← hy, hyK, map_one]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K hKn with hbot | htop
  · exact absurd hbot hK_ne
  · rintro _ ⟨y, rfl⟩
    have hyK : y ∈ K := htop.symm ▸ Subgroup.mem_top y
    exact hyK

/-- Burnside's theorem: for every simple nonabelian group `M`, `MulAut M` is complete. -/
lemma isComplete_mulAut_of_simple [IsSimpleGroup M] (hM : Nonabelian M) :
    IsComplete (MulAut M) := by
  have _ : (innSubgroup M).Normal := innSubgroup_normal M
  have hinj_conj : Function.Injective (MulAut.conj (G := M)) :=
    conj_injective_of_simple_nonabelian hM
  have hcenter : Subgroup.center (MulAut M) = ⊥ := by
    ext φ
    simp only [Subgroup.mem_bot]
    constructor
    · intro hφ
      have hmem : φ ∈ Subgroup.centralizer (innSubgroup M : Set (MulAut M)) :=
        Subgroup.mem_centralizer_iff.mpr fun ψ _ => Subgroup.mem_center_iff.mp hφ ψ
      rwa [centralizer_inn_eq_bot hM, Subgroup.mem_bot] at hmem
    · rintro rfl; exact Subgroup.one_mem _
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff]
    ext φ
    simp only [MonoidHom.mem_ker, Subgroup.mem_bot]
    constructor
    · intro hφ
      have hmem : φ ∈ Subgroup.center (MulAut M) := Subgroup.mem_center_iff.mpr fun ψ => by
        have h1 := DFunLike.congr_fun hφ ψ
        simp only [MulAut.conj_apply, MulAut.one_apply] at h1
        exact eq_mul_inv_iff_mul_eq.mp h1.symm
      rwa [hcenter, Subgroup.mem_bot] at hmem
    · rintro rfl; simp
  · intro Φ
    -- Φ preserves the unique minimal normal subgroup `innSubgroup M`
    have hmap_norm : ((innSubgroup M).map Φ.toMonoidHom).Normal :=
      subgroup_map_normal_of_mulEquiv (innSubgroup M) Φ
    have hmap_ne : (innSubgroup M).map Φ.toMonoidHom ≠ ⊥ := by
      intro hbot
      obtain ⟨x, y, hxy⟩ := hM
      have hx1 : x ≠ 1 := by rintro rfl; exact hxy (by simp)
      have hmem : Φ (MulAut.conj x) ∈ (innSubgroup M).map Φ.toMonoidHom :=
        ⟨MulAut.conj x, ⟨x, rfl⟩, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      have hcx : MulAut.conj x = 1 := Φ.injective (hmem.trans (map_one Φ).symm)
      exact hx1 (hinj_conj (hcx.trans (map_one _).symm))
    have hle1 : innSubgroup M ≤ (innSubgroup M).map Φ.toMonoidHom :=
      inn_le_of_normal_ne_bot hM _ hmap_ne
    have hmap_norm' : ((innSubgroup M).map Φ.symm.toMonoidHom).Normal :=
      subgroup_map_normal_of_mulEquiv (innSubgroup M) Φ.symm
    have hmap_ne' : (innSubgroup M).map Φ.symm.toMonoidHom ≠ ⊥ := by
      intro hbot
      obtain ⟨x, y, hxy⟩ := hM
      have hx1 : x ≠ 1 := by rintro rfl; exact hxy (by simp)
      have hmem : Φ.symm (MulAut.conj x) ∈ (innSubgroup M).map Φ.symm.toMonoidHom :=
        ⟨MulAut.conj x, ⟨x, rfl⟩, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      have hcx : MulAut.conj x = 1 := Φ.symm.injective (hmem.trans (map_one Φ.symm).symm)
      exact hx1 (hinj_conj (hcx.trans (map_one _).symm))
    have hle2 : innSubgroup M ≤ (innSubgroup M).map Φ.symm.toMonoidHom :=
      inn_le_of_normal_ne_bot hM _ hmap_ne'
    have hfix : ∀ x : M, Φ (MulAut.conj x) ∈ innSubgroup M := by
      intro x
      have hmem : MulAut.conj x ∈ (innSubgroup M).map Φ.symm.toMonoidHom := hle2 ⟨x, rfl⟩
      rcases hmem with ⟨α, hα, hαeq⟩
      change Φ.symm α = MulAut.conj x at hαeq
      have : Φ (MulAut.conj x) = α := by
        calc Φ (MulAut.conj x) = Φ (Φ.symm α) := by rw [← hαeq]
          _ = α := Φ.apply_symm_apply α
      rw [this]
      exact hα
    have hfix_symm : ∀ x : M, Φ.symm (MulAut.conj x) ∈ innSubgroup M := by
      intro x
      have hmem : MulAut.conj x ∈ (innSubgroup M).map Φ.toMonoidHom := hle1 ⟨x, rfl⟩
      rcases hmem with ⟨α, hα, hαeq⟩
      change Φ α = MulAut.conj x at hαeq
      have : Φ.symm (MulAut.conj x) = α := by
        calc Φ.symm (MulAut.conj x) = Φ.symm (Φ α) := by rw [← hαeq]
          _ = α := Φ.symm_apply_apply α
      rw [this]
      exact hα
    -- Build `ψ : MulAut M` such that `Φ (conj x) = conj (ψ x)`
    let eInn : M ≃* innSubgroup M := MulEquiv.ofBijective
      ((MulAut.conj (G := M)).rangeRestrict)
      ⟨fun a b h => hinj_conj (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    let ψ : MulAut M :=
      { toFun := fun x => eInn.symm ⟨Φ (MulAut.conj x), hfix x⟩
        invFun := fun x => eInn.symm ⟨Φ.symm (MulAut.conj x), hfix_symm x⟩
        left_inv := fun x => by
          apply hinj_conj
          have h1 : MulAut.conj (eInn.symm ⟨Φ (MulAut.conj x), hfix x⟩) = Φ (MulAut.conj x) :=
            congrArg Subtype.val (eInn.apply_symm_apply ⟨Φ (MulAut.conj x), hfix x⟩)
          have h2 : MulAut.conj (eInn.symm ⟨Φ.symm (MulAut.conj (eInn.symm ⟨Φ (MulAut.conj x), hfix x⟩)),
              hfix_symm _⟩) = Φ.symm (MulAut.conj (eInn.symm ⟨Φ (MulAut.conj x), hfix x⟩)) :=
            congrArg Subtype.val (eInn.apply_symm_apply _)
          rw [h2, h1, Φ.symm_apply_apply]
        right_inv := fun x => by
          apply hinj_conj
          have h1 : MulAut.conj (eInn.symm ⟨Φ.symm (MulAut.conj x), hfix_symm x⟩) =
              Φ.symm (MulAut.conj x) :=
            congrArg Subtype.val (eInn.apply_symm_apply _)
          have h2 : MulAut.conj (eInn.symm ⟨Φ (MulAut.conj (eInn.symm ⟨Φ.symm (MulAut.conj x), hfix_symm x⟩)),
              hfix _⟩) = Φ (MulAut.conj (eInn.symm ⟨Φ.symm (MulAut.conj x), hfix_symm x⟩)) :=
            congrArg Subtype.val (eInn.apply_symm_apply _)
          rw [h2, h1, Φ.apply_symm_apply]
        map_mul' := fun x y => by
          apply hinj_conj
          have h1 : MulAut.conj (eInn.symm ⟨Φ (MulAut.conj (x * y)), hfix (x * y)⟩) =
              Φ (MulAut.conj (x * y)) := congrArg Subtype.val (eInn.apply_symm_apply _)
          have hx : MulAut.conj (eInn.symm ⟨Φ (MulAut.conj x), hfix x⟩) = Φ (MulAut.conj x) :=
            congrArg Subtype.val (eInn.apply_symm_apply _)
          have hy : MulAut.conj (eInn.symm ⟨Φ (MulAut.conj y), hfix y⟩) = Φ (MulAut.conj y) :=
            congrArg Subtype.val (eInn.apply_symm_apply _)
          rw [h1, map_mul, map_mul, map_mul, hx, hy] }
    have hψ_spec : ∀ x : M, Φ (MulAut.conj x) = MulAut.conj (ψ x) := fun x =>
      (congrArg Subtype.val (eInn.apply_symm_apply ⟨Φ (MulAut.conj x), hfix x⟩)).symm
    refine ⟨ψ, ?_⟩
    ext α x
    have hconj_eq : MulAut.conj ((MulAut.conj ψ α) x) = MulAut.conj (Φ α x) := by
      have h1 : MulAut.conj (Φ α x) = Φ α * MulAut.conj x * (Φ α)⁻¹ := (conj_mul_eq (Φ α) x).symm
      have h2 : Φ (MulAut.conj (α (ψ.symm x))) =
          Φ α * Φ (MulAut.conj (ψ.symm x)) * (Φ α)⁻¹ := by
        rw [← map_inv, ← map_mul, ← map_mul, conj_mul_eq α (ψ.symm x)]
      have h3 : Φ (MulAut.conj (ψ.symm x)) = MulAut.conj x := by
        rw [hψ_spec (ψ.symm x), ψ.apply_symm_apply]
      rw [h1, ← h3, ← h2, hψ_spec (α (ψ.symm x))]
      rfl
    exact hinj_conj hconj_eq

end Burnside

section WeakAndFullProd

variable {I : Type u} (M : I → Type u) [∀ i, Group (M i)]

/-- The restricted (weak) direct product of a family of groups `M i`. -/
def weakProd : Subgroup (∀ i, M i) where
  carrier := {f | {i | f i ≠ 1}.Finite}
  mul_mem' {f g} hf hg := by
    refine (hf.union hg).subset fun i hi => ?_
    simp only [Set.mem_ofPred_eq, Pi.mul_apply, ne_eq] at hi
    simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq]
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2, mul_one])
  one_mem' := by simp
  inv_mem' {f} hf := by
    refine hf.subset fun i hi => ?_
    simp only [Set.mem_ofPred_eq, Pi.inv_apply, ne_eq, inv_eq_one] at hi
    exact hi

/-- Embedding the `i`-th factor into `weakProd M`. -/
def weakProdIn (i : I) : M i →* weakProd M :=
  haveI := Classical.decEq I
  { toFun := fun x => ⟨Pi.mulSingle i x, by
      refine (Set.finite_singleton i).subset fun j hj => ?_
      simp only [Set.mem_ofPred_eq, ne_eq] at hj
      by_contra hji
      exact hj (Pi.mulSingle_eq_of_ne hji x)⟩
    map_one' := Subtype.ext (by ext j; simp)
    map_mul' := fun x y => Subtype.ext (by
      ext j
      by_cases h : j = i
      · subst h; simp
      · simp [Pi.mulSingle_eq_of_ne h]) }

/-- A subgroup `N` of `G` is a minimal normal subgroup if it is normal, nontrivial, and
contains no strictly smaller nontrivial normal subgroup. -/
def IsMinNormal {G : Type u} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧ ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N

lemma isMinNormal_map {G H : Type u} [Group G] [Group H] (φ : G ≃* H)
    {N : Subgroup G} (hN : IsMinNormal N) : IsMinNormal (N.map φ.toMonoidHom) := by
  obtain ⟨hnorm, hne, hmin⟩ := hN
  refine ⟨subgroup_map_normal_of_mulEquiv N φ, ?_, ?_⟩
  · intro hbot
    apply hne
    ext g
    simp only [Subgroup.mem_bot]
    constructor
    · intro hg
      have : φ g ∈ N.map φ.toMonoidHom := ⟨g, hg, rfl⟩
      rw [hbot, Subgroup.mem_bot] at this
      exact φ.injective (this.trans (map_one φ).symm)
    · rintro rfl; exact N.one_mem
  · intro K hKn hKle
    let K' := K.comap φ.toMonoidHom
    have hK'n : K'.Normal := Subgroup.Normal.comap hKn _
    have hK'le : K' ≤ N := fun g hg => by
      have : φ g ∈ N.map φ.toMonoidHom := hKle hg
      rcases this with ⟨a, ha, haeq⟩
      rwa [← φ.injective haeq]
    rcases hmin K' hK'n hK'le with hbot | heq
    · left
      ext h
      simp only [Subgroup.mem_bot]
      constructor
      · intro hh
        have : φ.symm h ∈ K' := by change φ (φ.symm h) ∈ K; simpa using hh
        rw [hbot, Subgroup.mem_bot] at this
        have := congrArg φ this
        simpa using this
      · rintro rfl; exact K.one_mem
    · right
      ext h
      constructor
      · intro hh; exact hKle hh
      · rintro ⟨g, hg, rfl⟩
        have : g ∈ K' := heq.symm ▸ hg
        exact this

lemma weakProdIn_injective (i : I) : Function.Injective (weakProdIn M i) := by
  classical
  intro x y h
  have h1 := congrFun (congrArg Subtype.val h) i
  simpa [weakProdIn] using h1

lemma weakProdIn_range_normal (i : I) : (weakProdIn M i).range.Normal := by
  classical
  constructor
  rintro _ ⟨x, rfl⟩ g
  refine ⟨g.1 i * x * (g.1 i)⁻¹, Subtype.ext ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj; simp [weakProdIn]
  · simp [weakProdIn, Pi.mulSingle_eq_of_ne hj]

lemma weakProdIn_range_le_of_normal [∀ i, IsSimpleGroup (M i)] (hM : ∀ i, Nonabelian (M i))
    (N : Subgroup (weakProd M)) [N.Normal] (hN : N ≠ ⊥) :
    ∃ i : I, (weakProdIn M i).range ≤ N := by
  classical
  have hne : ∃ f ∈ N, f ≠ 1 := by
    by_contra h
    push Not at h
    apply hN
    ext f
    simp only [Subgroup.mem_bot]
    exact ⟨h f, fun hf => hf ▸ N.one_mem⟩
  obtain ⟨f, hfN, hf1⟩ := hne
  have hex_i : ∃ i : I, f.1 i ≠ 1 := by
    by_contra h
    push Not at h
    exact hf1 (Subtype.ext (funext h))
  obtain ⟨i, hfi⟩ := hex_i
  have hnotc : f.1 i ∉ Subgroup.center (M i) := by
    rw [center_eq_bot_of_simple_nonabelian (hM i), Subgroup.mem_bot]
    exact hfi
  rw [Subgroup.mem_center_iff] at hnotc
  push Not at hnotc
  obtain ⟨y, hy⟩ := hnotc
  let c : weakProd M := f * weakProdIn M i y * f⁻¹ * (weakProdIn M i y)⁻¹
  have hcN : c ∈ N := by
    have h1 : weakProdIn M i y * f⁻¹ * (weakProdIn M i y)⁻¹ ∈ N :=
      Subgroup.Normal.conj_mem ‹N.Normal› f⁻¹ (N.inv_mem hfN) (weakProdIn M i y)
    have h2 : f * (weakProdIn M i y * f⁻¹ * (weakProdIn M i y)⁻¹) = c := by dsimp [c]; group
    rw [← h2]
    exact N.mul_mem hfN h1
  have hc_val : c = weakProdIn M i (f.1 i * y * (f.1 i)⁻¹ * y⁻¹) := by
    apply Subtype.ext
    ext j
    by_cases hj : j = i
    · subst hj; simp [c, weakProdIn]
    · simp [c, weakProdIn, Pi.mulSingle_eq_of_ne hj]
  have hcomm_ne : f.1 i * y * (f.1 i)⁻¹ * y⁻¹ ≠ 1 := by
    intro h1
    apply hy
    have h2 : f.1 i * y * (f.1 i)⁻¹ = y := mul_inv_eq_one.mp h1
    calc y * f.1 i = (f.1 i * y * (f.1 i)⁻¹) * f.1 i := by rw [h2]
      _ = f.1 i * y := by group
  let K : Subgroup (M i) := N.comap (weakProdIn M i)
  have hKn : K.Normal := Subgroup.Normal.comap ‹N.Normal› _
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    have hmem : f.1 i * y * (f.1 i)⁻¹ * y⁻¹ ∈ K := by
      change weakProdIn M i _ ∈ N
      rw [← hc_val]
      exact hcN
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hcomm_ne hmem
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K hKn with hbot | htop
  · exact absurd hbot hK_ne
  · refine ⟨i, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ K := htop.symm ▸ Subgroup.mem_top x
    exact hx

lemma isMinNormal_weakProd_iff [∀ i, IsSimpleGroup (M i)] (hM : ∀ i, Nonabelian (M i))
    (N : Subgroup (weakProd M)) :
    IsMinNormal N ↔ ∃ i : I, N = (weakProdIn M i).range := by
  constructor
  · rintro ⟨hnorm, hne, hmin⟩
    have _ := hnorm
    obtain ⟨i, hle⟩ := weakProdIn_range_le_of_normal M hM N hne
    have hne_i : (weakProdIn M i).range ≠ ⊥ := by
      intro hbot
      obtain ⟨x, y, hxy⟩ := hM i
      have hx1 : x ≠ 1 := by rintro rfl; exact hxy (by simp)
      have hmem : weakProdIn M i x ∈ (weakProdIn M i).range := ⟨x, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hx1 (weakProdIn_injective M i (hmem.trans (map_one _).symm))
    rcases hmin _ (weakProdIn_range_normal M i) hle with hbot | heq
    · exact absurd hbot hne_i
    · exact ⟨i, heq.symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨weakProdIn_range_normal M i, ?_, ?_⟩
    · intro hbot
      obtain ⟨x, y, hxy⟩ := hM i
      have hx1 : x ≠ 1 := by rintro rfl; exact hxy (by simp)
      have hmem : weakProdIn M i x ∈ (weakProdIn M i).range := ⟨x, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hx1 (weakProdIn_injective M i (hmem.trans (map_one _).symm))
    · intro K hKn hKle
      let e : M i ≃* (weakProdIn M i).range :=
        MulEquiv.ofBijective (weakProdIn M i).rangeRestrict
          ⟨fun a b h => weakProdIn_injective M i (congrArg Subtype.val h),
           fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
      let K' : Subgroup (M i) := K.comap (weakProdIn M i)
      have hK'n : K'.Normal := Subgroup.Normal.comap hKn _
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K' hK'n with hbot | htop
      · left
        ext g
        simp only [Subgroup.mem_bot]
        constructor
        · intro hg
          rcases hKle hg with ⟨x, rfl⟩
          have hx : x ∈ K' := hg
          rw [hbot, Subgroup.mem_bot] at hx
          rw [hx, map_one]
        · rintro rfl; exact K.one_mem
      · right
        ext g
        constructor
        · exact fun hg => hKle hg
        · rintro ⟨x, rfl⟩
          have hx : x ∈ K' := htop.symm ▸ Subgroup.mem_top x
          exact hx

lemma weakProd_eq_iSup_ranges (M : I → Type u) [∀ i, Group (M i)] :
    (⨆ i : I, (weakProdIn M i).range) = ⊤ := by
  classical
  ext f
  simp only [Subgroup.mem_top, iff_true]
  have hfin : {i | f.1 i ≠ 1}.Finite := f.2
  generalize hs : hfin.toFinset = s
  have hsupp : ∀ i, f.1 i ≠ 1 → i ∈ s := by
    intro i hi
    rw [← hs, Set.Finite.mem_toFinset]
    exact hi
  clear hs hfin
  induction s using Finset.induction generalizing f with
  | empty =>
    have hf1 : f = 1 := Subtype.ext (funext fun i => by
      by_contra h
      exact Finset.notMem_empty i (hsupp i h))
    rw [hf1]
    exact Subgroup.one_mem _
  | @insert a s ha ih =>
    let g : weakProd M := ⟨Function.update f.1 a 1, by
      refine f.2.subset fun i hi => ?_
      simp only [Set.mem_ofPred_eq, ne_eq] at hi ⊢
      by_cases hia : i = a
      · subst hia; simp at hi
      · simpa [Function.update_of_ne hia] using hi⟩
    have hg_supp : ∀ i, g.1 i ≠ 1 → i ∈ s := by
      intro i hi
      by_cases hia : i = a
      · subst hia; simp [g] at hi
      · have hfi : f.1 i ≠ 1 := by simpa [g, Function.update_of_ne hia] using hi
        rcases Finset.mem_insert.mp (hsupp i hfi) with rfl | his
        · exact absurd rfl hia
        · exact his
    have hg_mem : g ∈ ⨆ i : I, (weakProdIn M i).range := ih g hg_supp
    have ha_mem : weakProdIn M a (f.1 a) ∈ ⨆ i : I, (weakProdIn M i).range :=
      Subgroup.mem_iSup_of_mem a ⟨f.1 a, rfl⟩
    have hfg : weakProdIn M a (f.1 a) * g = f := by
      apply Subtype.ext
      ext j
      by_cases hja : j = a
      · subst hja; simp [weakProdIn, g]
      · simp [weakProdIn, g, Pi.mulSingle_eq_of_ne hja, Function.update_of_ne hja]
    rw [← hfg]
    exact Subgroup.mul_mem _ ha_mem hg_mem

/-- For pairwise non-isomorphic simple nonabelian groups `M i`, `Aut(⨁ M i) ≃* ∏ Aut(M i)`. -/
def autWeakProdIso [∀ i, IsSimpleGroup (M i)] (hM : ∀ i, Nonabelian (M i))
    (hnoniso : ∀ i j, Nonempty (M i ≃* M j) → i = j) :
    MulAut (weakProd M) ≃* (∀ i, MulAut (M i)) := by
  classical
  have hpres : ∀ (φ : MulAut (weakProd M)) (i : I),
      (weakProdIn M i).range.map φ.toMonoidHom = (weakProdIn M i).range := by
    intro φ i
    have hmin : IsMinNormal ((weakProdIn M i).range.map φ.toMonoidHom) :=
      isMinNormal_map φ ((isMinNormal_weakProd_iff M hM _).mpr ⟨i, rfl⟩)
    obtain ⟨j, hj⟩ := (isMinNormal_weakProd_iff M hM _).mp hmin
    have e1 : M i ≃* (weakProdIn M i).range :=
      MulEquiv.ofBijective (weakProdIn M i).rangeRestrict
        ⟨fun a b h => weakProdIn_injective M i (congrArg Subtype.val h),
         fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    have e2 : (weakProdIn M i).range ≃* ((weakProdIn M i).range.map φ.toMonoidHom) :=
      MulEquiv.subgroupMap φ (weakProdIn M i).range
    have e3 : ((weakProdIn M i).range.map φ.toMonoidHom) ≃* (weakProdIn M j).range :=
      MulEquiv.subgroupCongr hj
    have e4 : M j ≃* (weakProdIn M j).range :=
      MulEquiv.ofBijective (weakProdIn M j).rangeRestrict
        ⟨fun a b h => weakProdIn_injective M j (congrArg Subtype.val h),
         fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    have hij : i = j := hnoniso i j ⟨(e1.trans e2).trans (e3.trans e4.symm)⟩
    subst hij
    exact hj
  let eRange : ∀ i : I, M i ≃* (weakProdIn M i).range := fun i =>
    MulEquiv.ofBijective (weakProdIn M i).rangeRestrict
      ⟨fun a b h => weakProdIn_injective M i (congrArg Subtype.val h),
       fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let toFun : MulAut (weakProd M) → (∀ i, MulAut (M i)) := fun φ i =>
    ((eRange i).trans
      ((MulEquiv.subgroupMap φ (weakProdIn M i).range).trans
        (MulEquiv.subgroupCongr (hpres φ i)))).trans (eRange i).symm
  let invFun : (∀ i, MulAut (M i)) → MulAut (weakProd M) := fun α =>
    { toFun := fun f => ⟨fun i => α i (f.1 i), by
        refine f.2.subset fun i hi => ?_
        simp only [Set.mem_ofPred_eq, ne_eq] at hi ⊢
        intro h1
        exact hi (by rw [h1, map_one])⟩
      invFun := fun f => ⟨fun i => (α i).symm (f.1 i), by
        refine f.2.subset fun i hi => ?_
        simp only [Set.mem_ofPred_eq, ne_eq] at hi ⊢
        intro h1
        exact hi (by rw [h1, map_one])⟩
      left_inv := fun f => Subtype.ext (funext fun i => (α i).symm_apply_apply (f.1 i))
      right_inv := fun f => Subtype.ext (funext fun i => (α i).apply_symm_apply (f.1 i))
      map_mul' := fun f g => Subtype.ext (funext fun i => map_mul (α i) (f.1 i) (g.1 i)) }
  have htoFun_spec : ∀ (φ : MulAut (weakProd M)) (i : I) (x : M i),
      weakProdIn M i (toFun φ i x) = φ (weakProdIn M i x) := by
    intro φ i x
    have hmem : φ (weakProdIn M i x) ∈ (weakProdIn M i).range :=
      (hpres φ i) ▸ ⟨weakProdIn M i x, ⟨x, rfl⟩, rfl⟩
    exact congrArg Subtype.val ((eRange i).apply_symm_apply ⟨φ (weakProdIn M i x), hmem⟩)
  have hinvFun_spec : ∀ (α : ∀ i, MulAut (M i)) (i : I) (x : M i),
      invFun α (weakProdIn M i x) = weakProdIn M i (α i x) := by
    intro α i x
    apply Subtype.ext
    ext j
    by_cases hji : j = i
    · subst hji; simp [invFun, weakProdIn]
    · simp [invFun, weakProdIn, Pi.mulSingle_eq_of_ne hji]
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun φ => by
        apply MulEquiv.ext
        intro f
        have hEq : (MonoidHom.eqLocus (invFun (toFun φ)).toMonoidHom φ.toMonoidHom) = ⊤ := by
          rw [eq_top_iff, ← weakProd_eq_iSup_ranges M, iSup_le_iff]
          intro i
          rintro _ ⟨x, rfl⟩
          change invFun (toFun φ) (weakProdIn M i x) = φ (weakProdIn M i x)
          rw [hinvFun_spec, htoFun_spec]
        have hf : f ∈ MonoidHom.eqLocus (invFun (toFun φ)).toMonoidHom φ.toMonoidHom :=
          hEq.symm ▸ Subgroup.mem_top f
        exact hf
      right_inv := fun α => by
        funext i
        ext x
        apply weakProdIn_injective M i
        rw [htoFun_spec, hinvFun_spec]
      map_mul' := fun φ₁ φ₂ => by
        funext i
        ext x
        apply weakProdIn_injective M i
        rw [htoFun_spec]
        change φ₁ (φ₂ (weakProdIn M i x)) = weakProdIn M i (toFun φ₁ i (toFun φ₂ i x))
        rw [htoFun_spec, htoFun_spec] }

/-- The `i`-th inner-automorphism factor `H_i ≤ ∏ Aut(M j)`. -/
def piInnFactor (i : I) : Subgroup (∀ j, MulAut (M j)) :=
  haveI := Classical.decEq I
  (innSubgroup (M i)).map (MonoidHom.mulSingle (fun j => MulAut (M j)) i)

/-- The `i`-th full factor `K_i ≤ ∏ Aut(M j)`. -/
def piAutFactor (i : I) : Subgroup (∀ j, MulAut (M j)) :=
  haveI := Classical.decEq I
  (MonoidHom.mulSingle (fun j => MulAut (M j)) i).range

lemma piInnFactor_normal (i : I) : (piInnFactor M i).Normal := by
  classical
  have _ := innSubgroup_normal (M i)
  constructor
  rintro _ ⟨α, hα, rfl⟩ g
  refine ⟨g i * α * (g i)⁻¹, Subgroup.Normal.conj_mem (innSubgroup_normal (M i)) α hα (g i), ?_⟩
  ext j
  by_cases hji : j = i
  · subst hji; simp [MonoidHom.mulSingle_apply]
  · simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hji]

lemma piInnFactor_le_of_normal [∀ i, IsSimpleGroup (M i)] (hM : ∀ i, Nonabelian (M i))
    (N : Subgroup (∀ i, MulAut (M i))) [N.Normal] (hN : N ≠ ⊥) :
    ∃ i : I, piInnFactor M i ≤ N := by
  classical
  have hne : ∃ f ∈ N, f ≠ 1 := by
    by_contra h
    push Not at h
    apply hN
    ext f
    simp only [Subgroup.mem_bot]
    exact ⟨h f, fun hf => hf ▸ N.one_mem⟩
  obtain ⟨f, hfN, hf1⟩ := hne
  have hex_i : ∃ i : I, f i ≠ 1 := by
    by_contra h
    push Not at h
    exact hf1 (funext h)
  obtain ⟨i, hfi⟩ := hex_i
  have hnotc : f i ∉ Subgroup.centralizer (innSubgroup (M i) : Set (MulAut (M i))) := by
    rw [centralizer_inn_eq_bot (hM i), Subgroup.mem_bot]
    exact hfi
  rw [Subgroup.mem_centralizer_iff] at hnotc
  push Not at hnotc
  obtain ⟨ψ, ⟨x, rfl⟩, hcomm⟩ := hnotc
  let s : ∀ j, MulAut (M j) := MonoidHom.mulSingle (fun j => MulAut (M j)) i (MulAut.conj x)
  let c : ∀ j, MulAut (M j) := f * s * f⁻¹ * s⁻¹
  have hcN : c ∈ N := by
    have h1 : s * f⁻¹ * s⁻¹ ∈ N := Subgroup.Normal.conj_mem ‹N.Normal› f⁻¹ (N.inv_mem hfN) s
    have h2 : f * (s * f⁻¹ * s⁻¹) = c := by dsimp [c]; group
    rw [← h2]
    exact N.mul_mem hfN h1
  have hc_eq : c = MonoidHom.mulSingle (fun j => MulAut (M j)) i
      (f i * MulAut.conj x * (f i)⁻¹ * (MulAut.conj x)⁻¹) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [c, s, MonoidHom.mulSingle_apply]
    · simp [c, s, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hji]
  have hcomm_ne : f i * MulAut.conj x * (f i)⁻¹ * (MulAut.conj x)⁻¹ ≠ 1 := by
    intro h1
    apply hcomm
    have h2 : f i * MulAut.conj x * (f i)⁻¹ = MulAut.conj x := mul_inv_eq_one.mp h1
    calc MulAut.conj x * f i = (f i * MulAut.conj x * (f i)⁻¹) * f i := by rw [h2]
      _ = f i * MulAut.conj x := by group
  let K : Subgroup (MulAut (M i)) := N.comap (MonoidHom.mulSingle (fun j => MulAut (M j)) i)
  have hKn : K.Normal := by
    constructor
    intro α hα β
    change MonoidHom.mulSingle (fun j => MulAut (M j)) i (β * α * β⁻¹) ∈ N
    have h1 : MonoidHom.mulSingle (fun j => MulAut (M j)) i (β * α * β⁻¹) =
        MonoidHom.mulSingle (fun j => MulAut (M j)) i β *
          MonoidHom.mulSingle (fun j => MulAut (M j)) i α *
          (MonoidHom.mulSingle (fun j => MulAut (M j)) i β)⁻¹ := by
      simp [map_mul, map_inv]
    rw [h1]
    exact Subgroup.Normal.conj_mem ‹N.Normal› _ hα _
  have _ : K.Normal := hKn
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    have hmem : f i * MulAut.conj x * (f i)⁻¹ * (MulAut.conj x)⁻¹ ∈ K := by
      change MonoidHom.mulSingle (fun j => MulAut (M j)) i _ ∈ N
      rw [← hc_eq]
      exact hcN
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hcomm_ne hmem
  have hinn_le : innSubgroup (M i) ≤ K := inn_le_of_normal_ne_bot (hM i) K hK_ne
  refine ⟨i, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  exact hinn_le hα

lemma isMinNormal_piMulAut_iff [∀ i, IsSimpleGroup (M i)] (hM : ∀ i, Nonabelian (M i))
    (N : Subgroup (∀ i, MulAut (M i))) :
    IsMinNormal N ↔ ∃ i : I, N = piInnFactor M i := by
  classical
  constructor
  · rintro ⟨hnorm, hne, hmin⟩
    have _ := hnorm
    obtain ⟨i, hle⟩ := piInnFactor_le_of_normal M hM N hne
    have hne_i : piInnFactor M i ≠ ⊥ := by
      intro hbot
      obtain ⟨x, y, hxy⟩ := hM i
      have hx1 : x ≠ 1 := by rintro rfl; exact hxy (by simp)
      have hmem : MonoidHom.mulSingle (fun j => MulAut (M j)) i (MulAut.conj x) ∈ piInnFactor M i :=
        ⟨MulAut.conj x, ⟨x, rfl⟩, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      have h1 := congrFun hmem i
      simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, Pi.one_apply] at h1
      exact hx1 (conj_injective_of_simple_nonabelian (hM i) (h1.trans (map_one _).symm))
    rcases hmin _ (piInnFactor_normal M i) hle with hbot | heq
    · exact absurd hbot hne_i
    · exact ⟨i, heq.symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨piInnFactor_normal M i, ?_, ?_⟩
    · intro hbot
      obtain ⟨x, y, hxy⟩ := hM i
      have hx1 : x ≠ 1 := by rintro rfl; exact hxy (by simp)
      have hmem : MonoidHom.mulSingle (fun j => MulAut (M j)) i (MulAut.conj x) ∈ piInnFactor M i :=
        ⟨MulAut.conj x, ⟨x, rfl⟩, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      have h1 := congrFun hmem i
      simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, Pi.one_apply] at h1
      exact hx1 (conj_injective_of_simple_nonabelian (hM i) (h1.trans (map_one _).symm))
    · intro K hKn hKle
      let φi : M i →* (∀ j, MulAut (M j)) :=
        (MonoidHom.mulSingle (fun j => MulAut (M j)) i).comp (MulAut.conj (G := M i))
      have hφi_inj : Function.Injective φi := by
        intro a b hab
        have h1 := congrFun hab i
        simp only [φi, MonoidHom.comp_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] at h1
        exact conj_injective_of_simple_nonabelian (hM i) h1
      let K' : Subgroup (M i) := K.comap φi
      have hK'n : K'.Normal := Subgroup.Normal.comap hKn _
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K' hK'n with hbot | htop
      · left
        ext g
        simp only [Subgroup.mem_bot]
        constructor
        · intro hg
          rcases hKle hg with ⟨_, ⟨x, rfl⟩, rfl⟩
          have hx : x ∈ K' := hg
          rw [hbot, Subgroup.mem_bot] at hx
          simp [hx]
        · rintro rfl; exact K.one_mem
      · right
        ext g
        constructor
        · exact fun hg => hKle hg
        · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
          have hx : x ∈ K' := htop.symm ▸ Subgroup.mem_top x
          exact hx

lemma piInnFactor_iso [∀ i, IsSimpleGroup (M i)] (hM : ∀ i, Nonabelian (M i)) (i : I) :
    Nonempty (M i ≃* piInnFactor M i) := by
  classical
  let φi : M i →* (∀ j, MulAut (M j)) :=
    (MonoidHom.mulSingle (fun j => MulAut (M j)) i).comp (MulAut.conj (G := M i))
  have hrange : φi.range = piInnFactor M i := by
    ext g
    simp [φi, piInnFactor, innSubgroup]
  have hinj : Function.Injective φi := by
    intro a b hab
    have h1 := congrFun hab i
    simp only [φi, MonoidHom.comp_apply, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] at h1
    exact conj_injective_of_simple_nonabelian (hM i) h1
  refine ⟨(MulEquiv.ofBijective φi.rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩).trans
    (MulEquiv.subgroupCongr hrange)⟩

lemma centralizer_piInnFactor [∀ i, IsSimpleGroup (M i)] (hM : ∀ i, Nonabelian (M i)) (i : I) :
    Subgroup.centralizer (piInnFactor M i : Set (∀ j, MulAut (M j))) =
      (Pi.evalMonoidHom (fun j => MulAut (M j)) i).ker := by
  classical
  ext f
  simp only [Subgroup.mem_centralizer_iff, SetLike.mem_coe, MonoidHom.mem_ker,
    Pi.evalMonoidHom_apply]
  constructor
  · intro hf
    have hmem : f i ∈ Subgroup.centralizer (innSubgroup (M i) : Set (MulAut (M i))) := by
      rw [Subgroup.mem_centralizer_iff]
      intro α hα
      have h1 := congrFun (hf _ ⟨α, hα, rfl⟩) i
      simpa [MonoidHom.mulSingle_apply] using h1
    rwa [centralizer_inn_eq_bot (hM i), Subgroup.mem_bot] at hmem
  · intro hfi g hg
    rcases hg with ⟨α, _, rfl⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [MonoidHom.mulSingle_apply, hfi]
    · simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hji]

/-- The full direct product `∏ Aut(M i)` of automorphism groups of pairwise non-isomorphic
simple nonabelian groups is complete. -/
lemma isComplete_piMulAut [∀ i, IsSimpleGroup (M i)] (hM : ∀ i, Nonabelian (M i))
    (hnoniso : ∀ i j, Nonempty (M i ≃* M j) → i = j) :
    IsComplete (∀ i, MulAut (M i)) := by
  classical
  have hcenter : Subgroup.center (∀ i, MulAut (M i)) = ⊥ := by
    ext f
    simp only [Subgroup.mem_bot]
    constructor
    · intro hf
      funext i
      have hmem : f ∈ Subgroup.centralizer (piInnFactor M i : Set (∀ j, MulAut (M j))) :=
        Subgroup.mem_centralizer_iff.mpr fun g _ => Subgroup.mem_center_iff.mp hf g
      rw [centralizer_piInnFactor M hM i] at hmem
      exact hmem
    · rintro rfl; exact Subgroup.one_mem _
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff]
    ext f
    simp only [MonoidHom.mem_ker, Subgroup.mem_bot]
    constructor
    · intro hf
      have hmem : f ∈ Subgroup.center (∀ i, MulAut (M i)) := Subgroup.mem_center_iff.mpr fun g => by
        have h1 := DFunLike.congr_fun hf g
        simp only [MulAut.conj_apply, MulAut.one_apply] at h1
        exact eq_mul_inv_iff_mul_eq.mp h1.symm
      rwa [hcenter, Subgroup.mem_bot] at hmem
    · rintro rfl; simp
  · intro Φ
    -- Φ fixes every `piInnFactor M i`
    have hfix_inn : ∀ i : I, (piInnFactor M i).map Φ.toMonoidHom = piInnFactor M i := by
      intro i
      have hmin := isMinNormal_map Φ ((isMinNormal_piMulAut_iff M hM _).mpr ⟨i, rfl⟩)
      obtain ⟨j, hj⟩ := (isMinNormal_piMulAut_iff M hM _).mp hmin
      obtain ⟨ei⟩ := piInnFactor_iso M hM i
      obtain ⟨ej⟩ := piInnFactor_iso M hM j
      have e1 : piInnFactor M i ≃* (piInnFactor M i).map Φ.toMonoidHom :=
        MulEquiv.subgroupMap Φ (piInnFactor M i)
      have e2 : (piInnFactor M i).map Φ.toMonoidHom ≃* piInnFactor M j :=
        MulEquiv.subgroupCongr hj
      have hij : i = j := hnoniso i j ⟨(ei.trans e1).trans (e2.trans ej.symm)⟩
      subst hij
      exact hj
    -- Hence Φ fixes every `ker (eval i)`
    have hfix_ker : ∀ i : I,
        (Pi.evalMonoidHom (fun j => MulAut (M j)) i).ker.map Φ.toMonoidHom =
          (Pi.evalMonoidHom (fun j => MulAut (M j)) i).ker := by
      intro i
      rw [← centralizer_piInnFactor M hM i]
      ext g
      constructor
      · rintro ⟨f, hf, rfl⟩
        change f ∈ Subgroup.centralizer (piInnFactor M i : Set (∀ j, MulAut (M j))) at hf
        rw [Subgroup.mem_centralizer_iff] at hf ⊢
        intro h hh
        have hmem : h ∈ (piInnFactor M i).map Φ.toMonoidHom := (hfix_inn i).symm ▸ hh
        rcases hmem with ⟨k, hk, rfl⟩
        have hfk := hf k hk
        simpa [map_mul] using congrArg Φ hfk
      · intro hg
        refine ⟨Φ.symm g, ?_, Φ.apply_symm_apply g⟩
        change Φ.symm g ∈ Subgroup.centralizer (piInnFactor M i : Set (∀ j, MulAut (M j)))
        rw [Subgroup.mem_centralizer_iff] at hg ⊢
        intro k hk
        have hΦk : Φ k ∈ piInnFactor M i := (hfix_inn i) ▸ ⟨k, hk, rfl⟩
        have := hg (Φ k) hΦk
        apply Φ.injective
        simpa [map_mul] using this
    -- Hence Φ fixes every `piAutFactor M i`
    have hfix_aut : ∀ i : I, (piAutFactor M i).map Φ.toMonoidHom = piAutFactor M i := by
      intro i
      have hchar : ∀ f : ∀ j, MulAut (M j), f ∈ piAutFactor M i ↔ ∀ j, j ≠ i → f j = 1 := by
        intro f
        constructor
        · rintro ⟨α, rfl⟩ j hji
          simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hji]
        · intro hf
          refine ⟨f i, ?_⟩
          ext j
          by_cases hji : j = i
          · subst hji; simp [MonoidHom.mulSingle_apply]
          · simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hji, hf j hji]
      ext g
      constructor
      · rintro ⟨f, hf, rfl⟩
        rw [hchar]
        intro j hji
        have hfj : f ∈ (Pi.evalMonoidHom (fun k => MulAut (M k)) j).ker := (hchar f).mp hf j hji
        have hΦf : Φ f ∈ (Pi.evalMonoidHom (fun k => MulAut (M k)) j).ker :=
          (hfix_ker j) ▸ ⟨f, hfj, rfl⟩
        exact hΦf
      · intro hg
        refine ⟨Φ.symm g, ?_, Φ.apply_symm_apply g⟩
        change Φ.symm g ∈ piAutFactor M i
        rw [hchar]
        intro j hji
        have hgj : g ∈ (Pi.evalMonoidHom (fun k => MulAut (M k)) j).ker := (hchar g).mp hg j hji
        have hmem : g ∈ (Pi.evalMonoidHom (fun k => MulAut (M k)) j).ker.map Φ.toMonoidHom :=
          (hfix_ker j).symm ▸ hgj
        rcases hmem with ⟨f, hf, hfg⟩
        change Φ f = g at hfg
        have : Φ.symm g = f := by rw [← hfg, Φ.symm_apply_apply]
        rw [this]
        exact hf
    -- On each `piAutFactor M i ≃* MulAut (M i)`, by Burnside's theorem `Φ` is conjugation by `g i`
    let eAut : ∀ i : I, MulAut (M i) ≃* piAutFactor M i := fun i =>
      MulEquiv.ofBijective (MonoidHom.mulSingle (fun j => MulAut (M j)) i).rangeRestrict
        ⟨fun a b h => by
            have h1 : (MonoidHom.mulSingle (fun j => MulAut (M j)) i a) i =
                (MonoidHom.mulSingle (fun j => MulAut (M j)) i b) i :=
              congrFun (congrArg Subtype.val h) i
            simpa [MonoidHom.mulSingle_apply] using h1,
         fun ⟨_, α, hα⟩ => ⟨α, Subtype.ext hα⟩⟩
    let Φ_i : ∀ i : I, MulAut (MulAut (M i)) := fun i =>
      ((eAut i).trans
        ((MulEquiv.subgroupMap Φ (piAutFactor M i)).trans
          (MulEquiv.subgroupCongr (hfix_aut i)))).trans (eAut i).symm
    have hΦ_i_spec : ∀ (i : I) (α : MulAut (M i)),
        MonoidHom.mulSingle (fun j => MulAut (M j)) i (Φ_i i α) =
          Φ (MonoidHom.mulSingle (fun j => MulAut (M j)) i α) := by
      intro i α
      have hmem : Φ (MonoidHom.mulSingle (fun j => MulAut (M j)) i α) ∈ piAutFactor M i :=
        (hfix_aut i) ▸ ⟨MonoidHom.mulSingle (fun j => MulAut (M j)) i α, ⟨α, rfl⟩, rfl⟩
      exact congrArg Subtype.val ((eAut i).apply_symm_apply ⟨_, hmem⟩)
    have hsurj : ∀ i : I, ∃ g : MulAut (M i), MulAut.conj g = Φ_i i := fun i =>
      (isComplete_mulAut_of_simple (hM i)).2 (Φ_i i)
    let g : ∀ i, MulAut (M i) := fun i => (hsurj i).choose
    have hg : ∀ i : I, MulAut.conj (g i) = Φ_i i := fun i => (hsurj i).choose_spec
    refine ⟨g, ?_⟩
    apply MulEquiv.ext
    intro f
    funext i
    -- Compare `(MulAut.conj g f) i` and `(Φ f) i` using `ker (eval i)`
    let s : ∀ j, MulAut (M j) := MonoidHom.mulSingle (fun j => MulAut (M j)) i (f i)
    have hdiff_ker : f * s⁻¹ ∈ (Pi.evalMonoidHom (fun j => MulAut (M j)) i).ker := by
      simp [s]
    have hΦdiff : Φ (f * s⁻¹) ∈ (Pi.evalMonoidHom (fun j => MulAut (M j)) i).ker :=
      (hfix_ker i) ▸ ⟨f * s⁻¹, hdiff_ker, rfl⟩
    have hΦs : Φ s = MonoidHom.mulSingle (fun j => MulAut (M j)) i (MulAut.conj (g i) (f i)) := by
      rw [hg i, hΦ_i_spec i (f i)]
    have h1 : (Φ f) i * ((Φ s) i)⁻¹ = 1 := by
      simpa [map_mul, map_inv] using hΦdiff
    have h2 : (Φ f) i = (Φ s) i := mul_inv_eq_one.mp h1
    change (MulAut.conj g f) i = (Φ f) i
    rw [h2, hΦs]
    simp [MonoidHom.mulSingle_apply, MulAut.conj_apply]

/-- The set `S` is uniquely recovered from the isomorphism type of `∏_{i ∈ S} Aut(M i)`. -/
lemma subset_eq_of_piMulAut_iso [∀ i, IsSimpleGroup (M i)] (hM : ∀ i, Nonabelian (M i))
    (hnoniso : ∀ i j, Nonempty (M i ≃* M j) → i = j)
    {S T : Set I}
    (e : (∀ i : S, MulAut (M i.1)) ≃* (∀ j : T, MulAut (M j.1))) :
    S = T := by
  have hsub : ∀ {A B : Set I}
      (φ : (∀ i : A, MulAut (M i.1)) ≃* (∀ j : B, MulAut (M j.1))), A ⊆ B := by
    intro A B φ a ha
    have hmin : IsMinNormal ((piInnFactor (fun i : A => M i.1) ⟨a, ha⟩).map φ.toMonoidHom) :=
      isMinNormal_map φ ((isMinNormal_piMulAut_iff (fun i : A => M i.1)
        (fun i => hM i.1) _).mpr ⟨⟨a, ha⟩, rfl⟩)
    obtain ⟨⟨b, hb⟩, hbeq⟩ := (isMinNormal_piMulAut_iff (fun j : B => M j.1)
      (fun j => hM j.1) _).mp hmin
    obtain ⟨ea⟩ := piInnFactor_iso (fun i : A => M i.1) (fun i => hM i.1) ⟨a, ha⟩
    obtain ⟨eb⟩ := piInnFactor_iso (fun j : B => M j.1) (fun j => hM j.1) ⟨b, hb⟩
    have e1 := MulEquiv.subgroupMap φ (piInnFactor (fun i : A => M i.1) ⟨a, ha⟩)
    have e2 := MulEquiv.subgroupCongr hbeq
    have hab : a = b := hnoniso a b ⟨(ea.trans e1).trans (e2.trans eb.symm)⟩
    exact hab ▸ hb
  exact Set.Subset.antisymm (hsub e) (hsub e.symm)

/-- Cardinality of `weakProd M` when `I` is infinite and `1 < #M i ≤ #I`. -/
lemma card_weakProd [Infinite I]
    (hM_nt : ∀ i, Nontrivial (M i))
    (hM_le : ∀ i, Cardinal.mk (M i) ≤ Cardinal.mk I) :
    Cardinal.mk (weakProd M) = Cardinal.mk I := by
  classical
  apply le_antisymm
  · -- Upper bound: inject `weakProd M` into `Finset (Σ i, M i)`
    let emb : weakProd M → Finset (Σ i : I, M i) := fun f =>
      f.2.toFinset.image (fun i => ⟨i, f.1 i⟩)
    have hemb : Function.Injective emb := by
      intro f g hfg
      apply Subtype.ext
      funext i
      by_cases hf : f.1 i = 1
      · by_cases hg : g.1 i = 1
        · rw [hf, hg]
        · have hmem : (⟨i, g.1 i⟩ : Σ j, M j) ∈ emb g :=
            Finset.mem_image.mpr ⟨i, g.2.mem_toFinset.mpr hg, rfl⟩
          rw [← hfg, Finset.mem_image] at hmem
          rcases hmem with ⟨j, hj, hjeq⟩
          have hij : j = i := congrArg Sigma.fst hjeq
          subst hij
          exact absurd hf (f.2.mem_toFinset.mp hj)
      · have hmem : (⟨i, f.1 i⟩ : Σ j, M j) ∈ emb f :=
          Finset.mem_image.mpr ⟨i, f.2.mem_toFinset.mpr hf, rfl⟩
        rw [hfg, Finset.mem_image] at hmem
        rcases hmem with ⟨j, _, hjeq⟩
        have hij : j = i := congrArg Sigma.fst hjeq
        subst hij
        exact (Sigma.mk.inj_iff.mp hjeq).2 |> eq_of_heq |> Eq.symm
    calc Cardinal.mk (weakProd M)
        ≤ Cardinal.mk (Finset (Σ i : I, M i)) := Cardinal.mk_le_of_injective hemb
      _ ≤ max (Cardinal.mk (Σ i : I, M i)) Cardinal.aleph0 := by
          by_cases hfin : Infinite (Σ i : I, M i)
          · rw [Cardinal.mk_finset_of_infinite]
            exact le_max_left _ _
          · have _ : Finite (Σ i : I, M i) := not_infinite_iff_finite.mp hfin
            exact le_trans (Cardinal.lt_aleph0_of_finite _).le (le_max_right _ _)
      _ ≤ Cardinal.mk I := by
          apply max_le
          · rw [Cardinal.mk_sigma]
            calc Cardinal.sum (fun i : I => Cardinal.mk (M i))
                ≤ Cardinal.sum (fun _ : I => Cardinal.mk I) := Cardinal.sum_le_sum _ _ hM_le
              _ = Cardinal.mk I * Cardinal.mk I := by simp [Cardinal.sum_const]
              _ = Cardinal.mk I := Cardinal.mul_eq_self (Cardinal.aleph0_le_mk I)
          · exact Cardinal.aleph0_le_mk I
  · -- Lower bound: pick a non-identity element in each `M i`
    have hex : ∀ i, ∃ x : M i, x ≠ 1 := fun i => exists_ne (1 : M i)
    let inj : I → weakProd M := fun i => weakProdIn M i (hex i).choose
    have hinj : Function.Injective inj := by
      intro i j hij
      by_contra hne
      have h1 := congrFun (congrArg Subtype.val hij) i
      simp only [inj, weakProdIn, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mulSingle_eq_same,
        Pi.mulSingle_eq_of_ne hne] at h1
      exact (hex i).choose_spec h1
    exact Cardinal.mk_le_of_injective hinj

end WeakAndFullProd

/-- The ordered value group `Γ α := Colex (α.ToType →₀ ℚ)`. -/
abbrev ValGrp (α : Ordinal.{u}) : Type u :=
  Colex (α.ToType →₀ ℚ)

/-- The ordered Hahn series field `H α := Lex (HahnSeries (ValGrp α) ℝ)`. -/
abbrev HahnFld (α : Ordinal.{u}) : Type u :=
  Lex (HahnSeries (ValGrp α) ℝ)

lemma half_valGrp_add (α : Ordinal.{u}) (g : ValGrp α) :
    toColex ((1 / 2 : ℚ) • ofColex g) + toColex ((1 / 2 : ℚ) • ofColex g) = g := by
  apply ofColex.injective
  ext i
  change ((1 / 2 : ℚ) * (ofColex g) i) + ((1 / 2 : ℚ) * (ofColex g) i) = (ofColex g) i
  ring

lemma hahn_orderTopSubOnePos_pow_one {Γ : Type u} [LinearOrder Γ] [AddCommGroup Γ]
    [IsOrderedCancelAddMonoid Γ]
    (u : HahnSeries.orderTopSubOnePos Γ ℝ) :
    (u ^ (1 : ℝ)).val.val = u.val.val := by
  ext g
  simp only [HahnSeries.binomial_power, HahnSeries.val_toOrderTopSubOnePos_coe,
    HahnSeries.SummableFamily.coeff_hsum]
  have h01 : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) →
      (HahnSeries.SummableFamily.binomialFamily u.val.val (1 : ℝ) n).coeff g = 0 := by
    intro n hn
    rw [Finset.mem_insert, Finset.mem_singleton] at hn
    push Not at hn
    rw [HahnSeries.SummableFamily.binomialFamily_apply u.2]
    have hch : Ring.choose (1 : ℝ) n = 0 := by
      have h1 : Ring.choose (1 : ℝ) n = ((Nat.choose 1 n : ℕ) : ℝ) := by
        simpa using Ring.choose_natCast (R := ℝ) 1 n
      rw [h1, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    simp [hch]
  rw [finsum_eq_sum_of_support_subset _ (s := {0, 1}) (fun n hn => by
    by_contra hnot
    exact hn (h01 n hnot))]
  rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  rw [HahnSeries.SummableFamily.binomialFamily_apply u.2,
      HahnSeries.SummableFamily.binomialFamily_apply u.2]
  have hc0 : Ring.choose (1 : ℝ) 0 = 1 := by simp
  have hc1 : Ring.choose (1 : ℝ) 1 = 1 := by simp
  rw [hc0, hc1]
  simp

lemma hahn_orderTop_eq_coe_order {Γ : Type u} [PartialOrder Γ] [Zero Γ]
    {x : HahnSeries Γ ℝ} (hx : x ≠ 0) : x.orderTop = (x.order : WithTop Γ) := by
  rw [HahnSeries.orderTop_of_ne_zero hx, HahnSeries.order_of_ne hx]

lemma hahn_exists_sqrt_pos {α : Ordinal.{u}} {x : HahnFld α} (hx : 0 < x) :
    ∃ y : HahnFld α, y ^ 2 = x := by
  have hx_ne : ofLex x ≠ 0 := by
    intro h0
    have : x = 0 := ofLex.injective h0
    rw [this] at hx
    exact lt_irrefl 0 hx
  have hc_pos : 0 < (ofLex x).leadingCoeff := HahnSeries.leadingCoeff_pos_iff.mpr hx
  have hc_ne : (ofLex x).leadingCoeff ≠ 0 := ne_of_gt hc_pos
  set c : ℝ := (ofLex x).leadingCoeff
  set g : ValGrp α := (ofLex x).order
  set u : HahnSeries (ValGrp α) ℝ := HahnSeries.single (-g) c⁻¹ * ofLex x
  have hu_pos : 0 < (u - 1).orderTop := by
    have hcoeff_le : ∀ k : ValGrp α, k ≤ 0 → (u - 1).coeff k = 0 := by
      intro k hk
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_mul]
      have h1 : (1 : HahnSeries (ValGrp α) ℝ).coeff k = if k = 0 then 1 else 0 := by
        rw [HahnSeries.coeff_one]
        split_ifs with h <;> simp
      rcases lt_or_eq_of_le hk with hlt | rfl
      · have hne0 : k ≠ 0 := ne_of_lt hlt
        have hlt_g : k - (-g) < g := by
          have : k - (-g) = k + g := sub_neg_eq_add k g
          rw [this]
          exact add_lt_of_neg_left g hlt
        have hcx : (ofLex x).coeff (k - (-g)) = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_order hlt_g
        rw [h1, if_neg hne0, hcx, mul_zero, sub_zero]
      · have hsub : (0 : ValGrp α) - (-g) = g := by simp
        rw [hsub, h1, if_pos rfl]
        have hcg : (ofLex x).coeff g = c := by
          exact (HahnSeries.leadingCoeff_eq (x := ofLex x)).symm
        rw [hcg, inv_mul_cancel₀ hc_ne, sub_self]
    by_cases hu0 : u - 1 = 0
    · rw [hu0, HahnSeries.orderTop_zero]
      exact WithTop.coe_lt_top 0
    · rw [hahn_orderTop_eq_coe_order hu0]
      apply WithTop.coe_lt_coe.mpr
      by_contra hle
      push Not at hle
      have hne : (u - 1).coeff (u - 1).order ≠ 0 := by
        rw [← HahnSeries.leadingCoeff_eq]
        exact HahnSeries.leadingCoeff_ne_zero.mpr hu0
      exact hne (hcoeff_le _ hle)
  let uPos : HahnSeries.orderTopSubOnePos (ValGrp α) ℝ := HahnSeries.toOrderTopSubOnePos hu_pos
  let v : HahnSeries (ValGrp α) ℝ := (uPos ^ (1 / 2 : ℝ)).val.val
  have hv_sq : v * v = u := by
    have hmul : (uPos ^ (1 / 2 : ℝ)) * (uPos ^ (1 / 2 : ℝ)) = uPos := by
      rw [← HahnSeries.pow_add]
      have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
      rw [hhalf]
      apply SetLike.coe_eq_coe.mp
      apply Units.val_inj.mp
      exact hahn_orderTopSubOnePos_pow_one uPos
    have hval := congrArg (fun z : HahnSeries.orderTopSubOnePos (ValGrp α) ℝ => z.val.val) hmul
    simpa [v, uPos, HahnSeries.val_toOrderTopSubOnePos_coe] using hval
  let g₂ : ValGrp α := toColex ((1 / 2 : ℚ) • ofColex g)
  let y : HahnFld α := toLex (HahnSeries.single g₂ (Real.sqrt c) * v)
  refine ⟨y, ?_⟩
  apply ofLex.injective
  change (HahnSeries.single g₂ (Real.sqrt c) * v) ^ 2 = ofLex x
  rw [sq]
  calc (HahnSeries.single g₂ (Real.sqrt c) * v) * (HahnSeries.single g₂ (Real.sqrt c) * v)
      = (HahnSeries.single g₂ (Real.sqrt c) * HahnSeries.single g₂ (Real.sqrt c)) * (v * v) := by
          ring
    _ = HahnSeries.single (g₂ + g₂) (Real.sqrt c * Real.sqrt c) * u := by
          rw [HahnSeries.single_mul_single, hv_sq]
    _ = HahnSeries.single g c * (HahnSeries.single (-g) c⁻¹ * ofLex x) := by
          rw [half_valGrp_add α g, Real.mul_self_sqrt (le_of_lt hc_pos)]
    _ = (HahnSeries.single g c * HahnSeries.single (-g) c⁻¹) * ofLex x := by
          rw [mul_assoc]
    _ = HahnSeries.single (g + (-g)) (c * c⁻¹) * ofLex x := by
          rw [HahnSeries.single_mul_single]
    _ = HahnSeries.single 0 1 * ofLex x := by
          rw [add_neg_cancel, mul_inv_cancel₀ hc_ne]
    _ = ofLex x := by
          rw [HahnSeries.single_zero_one, one_mul]

/-- A chosen square root function on `HahnFld α` (sending `x ≥ 0` to `y` with `y^2 = x`). -/
def hahnSqrt {α : Ordinal.{u}} (x : HahnFld α) : HahnFld α :=
  if h : 0 < x then (hahn_exists_sqrt_pos h).choose else 0

lemma hahnSqrt_sq {α : Ordinal.{u}} {x : HahnFld α} (hx : 0 ≤ x) :
    (hahnSqrt x) ^ 2 = x := by
  rcases lt_or_eq_of_le hx with hpos | rfl
  · simp only [hahnSqrt, dif_pos hpos]
    exact (hahn_exists_sqrt_pos hpos).choose_spec
  · simp [hahnSqrt]

/-- The `n`-th stage of the Euclidean closure inside `HahnFld α` generated by all monomials. -/
def eucStage (α : Ordinal.{u}) : ℕ → Set (HahnFld α)
  | 0 => Set.range (fun g : ValGrp α => toLex (HahnSeries.single g (1 : ℝ))) ∪ {0}
  | n + 1 =>
      eucStage α n ∪
      (fun p : HahnFld α × HahnFld α => p.1 + p.2) '' (eucStage α n ×ˢ eucStage α n) ∪
      (fun x : HahnFld α => -x) '' eucStage α n ∪
      (fun p : HahnFld α × HahnFld α => p.1 * p.2) '' (eucStage α n ×ˢ eucStage α n) ∪
      (fun x : HahnFld α => x⁻¹) '' eucStage α n ∪
      hahnSqrt '' eucStage α n

lemma eucStage_mono (α : Ordinal.{u}) {m n : ℕ} (h : m ≤ n) :
    eucStage α m ⊆ eucStage α n := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step k _ ih =>
    intro x hx
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (ih hx)))))

/-- The small Euclidean ordered subfield `E_α ⊆ HahnFld α`. -/
def eucSubfield (α : Ordinal.{u}) : Subfield (HahnFld α) where
  carrier := ⋃ n : ℕ, eucStage α n
  zero_mem' := Set.mem_iUnion.mpr ⟨0, Or.inr rfl⟩
  one_mem' := Set.mem_iUnion.mpr ⟨0, Or.inl ⟨0, by
    apply ofLex.injective
    exact HahnSeries.single_zero_one⟩⟩
  add_mem' {a b} ha hb := by
    rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hb with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨(a, b), ⟨eucStage_mono α (le_max_left m n) hm, eucStage_mono α (le_max_right m n) hn⟩, rfl⟩))))
  neg_mem' {a} ha := by
    rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
    refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, hm, rfl⟩)))
  mul_mem' {a b} ha hb := by
    rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hb with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨max m n + 1, ?_⟩
    exact Or.inl (Or.inl (Or.inr
      ⟨(a, b), ⟨eucStage_mono α (le_max_left m n) hm, eucStage_mono α (le_max_right m n) hn⟩, rfl⟩))
  inv_mem' {a} ha := by
    rcases Set.mem_iUnion.mp ha with ⟨m, hm⟩
    refine Set.mem_iUnion.mpr ⟨m + 1, ?_⟩
    exact Or.inl (Or.inr ⟨a, hm, rfl⟩)

/-- The type of our Euclidean ordered field `E α`. -/
abbrev EucFld (α : Ordinal.{u}) : Type u := eucSubfield α

/-- Every nonnegative element of `EucFld α` is a square. -/
lemma eucFld_isEuclidean (α : Ordinal.{u}) (x : EucFld α) (hx : 0 ≤ x) :
    ∃ y : EucFld α, y ^ 2 = x := by
  rcases Set.mem_iUnion.mp x.2 with ⟨m, hm⟩
  have hmem : hahnSqrt x.1 ∈ eucSubfield α :=
    Set.mem_iUnion.mpr ⟨m + 1, Or.inr ⟨x.1, hm, rfl⟩⟩
  refine ⟨⟨hahnSqrt x.1, hmem⟩, Subtype.ext ?_⟩
  exact hahnSqrt_sq hx

/-- The monomial `t^g ∈ EucFld α`. -/
def eucMonom (α : Ordinal.{u}) (g : ValGrp α) : EucFld α :=
  ⟨toLex (HahnSeries.single g (1 : ℝ)), Set.mem_iUnion.mpr ⟨0, Or.inl ⟨g, rfl⟩⟩⟩

lemma eucMonom_ne_zero (α : Ordinal.{u}) (g : ValGrp α) : eucMonom α g ≠ 0 := by
  intro h
  have h1 := congrArg (fun z : EucFld α => (ofLex z.1).coeff g) h
  simp [eucMonom] at h1

lemma eucMonom_mul (α : Ordinal.{u}) (g₁ g₂ : ValGrp α) :
    eucMonom α g₁ * eucMonom α g₂ = eucMonom α (g₁ + g₂) := by
  apply Subtype.ext
  apply ofLex.injective
  change HahnSeries.single g₁ (1 : ℝ) * HahnSeries.single g₂ (1 : ℝ) =
    HahnSeries.single (g₁ + g₂) (1 : ℝ)
  rw [HahnSeries.single_mul_single, one_mul]

/-- Cardinality of `ValGrp α = Colex (α.ToType →₀ ℚ)`. -/
lemma card_valGrp_le (α : Ordinal.{u}) :
    Cardinal.mk (ValGrp α) ≤ max Cardinal.aleph0 (Cardinal.mk α.ToType) := by
  classical
  let emb : ValGrp α → Finset (α.ToType × ℚ) := fun f =>
    (ofColex f).support.image (fun i => (i, (ofColex f) i))
  have hemb : Function.Injective emb := by
    intro f g hfg
    apply ofColex.injective
    ext i
    by_cases hf : (ofColex f) i = 0
    · by_cases hg : (ofColex g) i = 0
      · rw [hf, hg]
      · have hmem : (i, (ofColex g) i) ∈ emb g :=
          Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr hg, rfl⟩
        rw [← hfg, Finset.mem_image] at hmem
        rcases hmem with ⟨j, hj, hjeq⟩
        have hij : j = i := congrArg Prod.fst hjeq
        subst hij
        exact absurd hf (Finsupp.mem_support_iff.mp hj)
    · have hmem : (i, (ofColex f) i) ∈ emb f :=
        Finset.mem_image.mpr ⟨i, Finsupp.mem_support_iff.mpr hf, rfl⟩
      rw [hfg, Finset.mem_image] at hmem
      rcases hmem with ⟨j, _, hjeq⟩
      have hij : j = i := congrArg Prod.fst hjeq
      subst hij
      exact (congrArg Prod.snd hjeq).symm
  have hQ : Cardinal.mk ℚ = Cardinal.aleph0 := Cardinal.mk_denumerable ℚ
  have hprod : Cardinal.mk (α.ToType × ℚ) ≤ max Cardinal.aleph0 (Cardinal.mk α.ToType) := by
    rw [Cardinal.mk_prod, Cardinal.lift_id', hQ, Cardinal.lift_aleph0]
    calc Cardinal.mk α.ToType * Cardinal.aleph0
        ≤ max Cardinal.aleph0 (Cardinal.mk α.ToType) *
            max Cardinal.aleph0 (Cardinal.mk α.ToType) :=
          mul_le_mul' (le_max_right _ _) (le_max_left _ _)
      _ = max Cardinal.aleph0 (Cardinal.mk α.ToType) :=
          Cardinal.mul_eq_self (le_max_left _ _)
  calc Cardinal.mk (ValGrp α)
      ≤ Cardinal.mk (Finset (α.ToType × ℚ)) := Cardinal.mk_le_of_injective hemb
    _ ≤ max (Cardinal.mk (α.ToType × ℚ)) Cardinal.aleph0 := by
        by_cases hinf : Infinite (α.ToType × ℚ)
        · rw [Cardinal.mk_finset_of_infinite]
          exact le_max_left _ _
        · have _ : Finite (α.ToType × ℚ) := not_infinite_iff_finite.mp hinf
          exact le_trans (Cardinal.lt_aleph0_of_finite _).le (le_max_right _ _)
    _ ≤ max Cardinal.aleph0 (Cardinal.mk α.ToType) :=
        max_le hprod (le_max_left _ _)

/-- Cardinality of `EucFld α`. -/
lemma card_eucFld_le (α : Ordinal.{u}) :
    Cardinal.mk (EucFld α) ≤ max Cardinal.aleph0 (Cardinal.mk α.ToType) := by
  set c : Cardinal.{u} := max Cardinal.aleph0 (Cardinal.mk α.ToType)
  have hc_inf : Cardinal.aleph0 ≤ c := le_max_left _ _
  have hc_add : c + c = c := Cardinal.add_eq_self hc_inf
  have hc_mul : c * c = c := Cardinal.mul_eq_self hc_inf
  have hstage : ∀ n : ℕ, Cardinal.mk (eucStage α n) ≤ c := by
    intro n
    induction n with
    | zero =>
      calc Cardinal.mk (eucStage α 0)
          ≤ Cardinal.mk (Set.range (fun g : ValGrp α => toLex (HahnSeries.single g (1 : ℝ)))) +
              Cardinal.mk ({(0 : HahnFld α)} : Set (HahnFld α)) :=
            Cardinal.mk_union_le _ _
        _ ≤ Cardinal.mk (ValGrp α) + 1 := by
            gcongr
            · exact Cardinal.mk_range_le
            · simp
        _ ≤ c + c := by
            gcongr
            · exact card_valGrp_le α
            · exact le_trans (le_of_lt Cardinal.one_lt_aleph0) hc_inf
        _ = c := hc_add
    | succ k ih =>
      have himg : ∀ (f : HahnFld α → HahnFld α),
          Cardinal.mk (f '' eucStage α k) ≤ c := fun f =>
        le_trans Cardinal.mk_image_le ih
      have himg2 : ∀ (f : HahnFld α × HahnFld α → HahnFld α),
          Cardinal.mk (f '' (eucStage α k ×ˢ eucStage α k)) ≤ c := fun f => by
        calc Cardinal.mk (f '' (eucStage α k ×ˢ eucStage α k))
            ≤ Cardinal.mk (eucStage α k ×ˢ eucStage α k : Set _) := Cardinal.mk_image_le
          _ = Cardinal.mk (eucStage α k) * Cardinal.mk (eucStage α k) := by
              rw [Cardinal.mk_congr (Equiv.Set.prod _ _), Cardinal.mk_prod]
              simp
          _ ≤ c * c := mul_le_mul' ih ih
          _ = c := hc_mul
      have hU : ∀ {A B : Set (HahnFld α)},
          Cardinal.mk A ≤ c → Cardinal.mk B ≤ c → Cardinal.mk (A ∪ B : Set _) ≤ c :=
        fun {A B} hA hB =>
          le_trans (Cardinal.mk_union_le A B) (by rw [← hc_add]; exact add_le_add hA hB)
      exact hU (hU (hU (hU (hU ih (himg2 _)) (himg _)) (himg2 _)) (himg _)) (himg _)
  have heq_u : (⋃ n : ℕ, eucStage α n) = ⋃ n : ULift.{u} ℕ, eucStage α n.down := by
    ext x
    simp
  calc Cardinal.mk (EucFld α)
      = Cardinal.mk (⋃ n : ULift.{u} ℕ, eucStage α n.down : Set _) := by
          change Cardinal.mk (⋃ n : ℕ, eucStage α n : Set _) = _
          rw [heq_u]
    _ ≤ Cardinal.sum (fun n : ULift.{u} ℕ => Cardinal.mk (eucStage α n.down)) :=
          Cardinal.mk_iUnion_le_sum_mk
    _ ≤ Cardinal.sum (fun _ : ULift.{u} ℕ => c) :=
          Cardinal.sum_le_sum _ _ (fun n => hstage n.down)
    _ = Cardinal.aleph0 * c := by
          rw [Cardinal.sum_const, Cardinal.mk_uLift, Cardinal.mk_denumerable,
            Cardinal.lift_aleph0, Cardinal.lift_id, Cardinal.lift_id]
    _ ≤ c * c := mul_le_mul' hc_inf le_rfl
    _ = c := hc_mul

/-- Every ring isomorphism between Euclidean ordered fields is order-preserving. -/
lemma ringEquiv_le_iff_of_euclidean {α β : Ordinal.{u}} (φ : EucFld α ≃+* EucFld β)
    (x y : EucFld α) : x ≤ y ↔ φ x ≤ φ y := by
  have hnonneg : ∀ {γ : Ordinal.{u}} (z : EucFld γ), 0 ≤ z ↔ ∃ w : EucFld γ, w ^ 2 = z := by
    intro γ z
    constructor
    · exact eucFld_isEuclidean γ z
    · rintro ⟨w, rfl⟩; exact sq_nonneg w
  rw [← sub_nonneg (a := y), ← sub_nonneg (a := φ y), ← map_sub, hnonneg, hnonneg]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨φ w, by rw [← map_pow, hw]⟩
  · rintro ⟨w, hw⟩
    refine ⟨φ.symm w, ?_⟩
    apply φ.injective
    rw [map_pow, φ.apply_symm_apply, hw]

lemma ringEquiv_map_abs {α β : Ordinal.{u}} (φ : EucFld α ≃+* EucFld β) (x : EucFld α) :
    φ |x| = |φ x| := by
  rcases le_total 0 x with hx | hx
  · have hφx : 0 ≤ φ x := by
      simpa [map_zero] using (ringEquiv_le_iff_of_euclidean φ 0 x).mp hx
    rw [abs_of_nonneg hx, abs_of_nonneg hφx]
  · have hφx : φ x ≤ 0 := by
      simpa [map_zero] using (ringEquiv_le_iff_of_euclidean φ x 0).mp hx
    rw [abs_of_nonpos hx, abs_of_nonpos hφx, map_neg]

/-- Archimedean characterization of `order` on nonzero elements of `EucFld α`. -/
lemma order_le_order_iff_exists_nsmul {α : Ordinal.{u}} {x y : EucFld α}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    (ofLex x.1).order ≤ (ofLex y.1).order ↔ ∃ n : ℕ, |y| ≤ n • |x| := by
  have hx1 : ofLex x.1 ≠ 0 := fun h => hx (Subtype.ext (ofLex.injective h))
  have hy1 : ofLex y.1 ≠ 0 := fun h => hy (Subtype.ext (ofLex.injective h))
  have harch : ArchimedeanClass.mk x.1 ≤ ArchimedeanClass.mk y.1 ↔
      ∃ n : ℕ, |y| ≤ n • |x| := by
    rw [ArchimedeanClass.mk_le_mk]
    rfl
  rw [← harch, HahnSeries.archimedeanClassMk_le_archimedeanClassMk_iff]
  rw [hahn_orderTop_eq_coe_order hx1, hahn_orderTop_eq_coe_order hy1]
  have hcoeff : ArchimedeanClass.mk (ofLex x.1).leadingCoeff ≤
      ArchimedeanClass.mk (ofLex y.1).leadingCoeff := by
    rw [ArchimedeanClass.mk_le_mk]
    have hcx : 0 < |(ofLex x.1).leadingCoeff| :=
      abs_pos.mpr (HahnSeries.leadingCoeff_ne_zero.mpr hx1)
    exact Archimedean.arch |(ofLex y.1).leadingCoeff| hcx
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl (WithTop.coe_lt_coe.mpr hlt)
    · exact Or.inr ⟨congrArg WithTop.some heq, hcoeff⟩
  · rintro (hlt | ⟨heq, _⟩)
    · exact le_of_lt (WithTop.coe_lt_coe.mp hlt)
    · exact le_of_eq (WithTop.coe_inj.mp heq)

/-- A ring isomorphism `EucFld α ≃+* EucFld β` induces an order-preserving additive group
isomorphism `ValGrp α ≃+o ValGrp β`. -/
lemma valGrp_orderAddMonoidIso_of_ringEquiv {α β : Ordinal.{u}} (φ : EucFld α ≃+* EucFld β) :
    Nonempty (ValGrp α ≃+o ValGrp β) := by
  let ψ : ValGrp α → ValGrp β := fun g => (ofLex (φ (eucMonom α g)).1).order
  let ψ' : ValGrp β → ValGrp α := fun h => (ofLex (φ.symm (eucMonom β h)).1).order
  have hφ_ne : ∀ g : ValGrp α, φ (eucMonom α g) ≠ 0 := fun g h =>
    eucMonom_ne_zero α g (φ.injective (h.trans (map_zero φ).symm))
  have hφ'_ne : ∀ h : ValGrp β, φ.symm (eucMonom β h) ≠ 0 := fun h h0 =>
    eucMonom_ne_zero β h (φ.symm.injective (h0.trans (map_zero φ.symm).symm))
  have hord_monom : ∀ {γ : Ordinal.{u}} (g : ValGrp γ),
      (ofLex (eucMonom γ g).1).order = g := fun g =>
    HahnSeries.order_single one_ne_zero
  have hmap_le : ∀ g₁ g₂ : ValGrp α, g₁ ≤ g₂ ↔ ψ g₁ ≤ ψ g₂ := by
    intro g₁ g₂
    have h1 : g₁ ≤ g₂ ↔ ∃ n : ℕ, |eucMonom α g₂| ≤ n • |eucMonom α g₁| := by
      have h := order_le_order_iff_exists_nsmul (eucMonom_ne_zero α g₁) (eucMonom_ne_zero α g₂)
      rwa [hord_monom g₁, hord_monom g₂] at h
    rw [h1]
    rw [show ψ g₁ ≤ ψ g₂ ↔ ∃ n : ℕ, |φ (eucMonom α g₂)| ≤ n • |φ (eucMonom α g₁)| from
      order_le_order_iff_exists_nsmul (hφ_ne g₁) (hφ_ne g₂)]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← ringEquiv_map_abs φ, ← ringEquiv_map_abs φ, ← map_nsmul]
      exact (ringEquiv_le_iff_of_euclidean φ _ _).mp hn
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← ringEquiv_map_abs φ, ← ringEquiv_map_abs φ, ← map_nsmul] at hn
      exact (ringEquiv_le_iff_of_euclidean φ _ _).mpr hn
  have hleft : ∀ g : ValGrp α, ψ' (ψ g) = g := by
    intro g
    apply le_antisymm
    · have h1 := order_le_order_iff_exists_nsmul (hφ'_ne (ψ g)) (eucMonom_ne_zero α g)
      rw [hord_monom g] at h1
      rw [h1]
      have hsame : (ofLex (eucMonom β (ψ g)).1).order ≤ (ofLex (φ (eucMonom α g)).1).order := by
        rw [hord_monom]
      obtain ⟨n, hn⟩ :=
        (order_le_order_iff_exists_nsmul (eucMonom_ne_zero β (ψ g)) (hφ_ne g)).mp hsame
      refine ⟨n, ?_⟩
      have h2 := (ringEquiv_le_iff_of_euclidean φ.symm _ _).mp hn
      rw [ringEquiv_map_abs, map_nsmul, ringEquiv_map_abs, φ.symm_apply_apply] at h2
      exact h2
    · have h1 := order_le_order_iff_exists_nsmul (eucMonom_ne_zero α g) (hφ'_ne (ψ g))
      rw [hord_monom g] at h1
      rw [h1]
      have hsame : (ofLex (φ (eucMonom α g)).1).order ≤ (ofLex (eucMonom β (ψ g)).1).order := by
        rw [hord_monom]
      obtain ⟨n, hn⟩ :=
        (order_le_order_iff_exists_nsmul (hφ_ne g) (eucMonom_ne_zero β (ψ g))).mp hsame
      refine ⟨n, ?_⟩
      have h2 := (ringEquiv_le_iff_of_euclidean φ.symm _ _).mp hn
      rw [ringEquiv_map_abs, map_nsmul, ringEquiv_map_abs, φ.symm_apply_apply] at h2
      exact h2
  have hright : ∀ h : ValGrp β, ψ (ψ' h) = h := by
    intro h
    apply le_antisymm
    · have h1 := order_le_order_iff_exists_nsmul (hφ_ne (ψ' h)) (eucMonom_ne_zero β h)
      rw [hord_monom h] at h1
      rw [h1]
      have hsame : (ofLex (eucMonom α (ψ' h)).1).order ≤ (ofLex (φ.symm (eucMonom β h)).1).order := by
        rw [hord_monom]
      obtain ⟨n, hn⟩ :=
        (order_le_order_iff_exists_nsmul (eucMonom_ne_zero α (ψ' h)) (hφ'_ne h)).mp hsame
      refine ⟨n, ?_⟩
      have h2 := (ringEquiv_le_iff_of_euclidean φ _ _).mp hn
      rw [ringEquiv_map_abs, map_nsmul, ringEquiv_map_abs, φ.apply_symm_apply] at h2
      exact h2
    · have h1 := order_le_order_iff_exists_nsmul (eucMonom_ne_zero β h) (hφ_ne (ψ' h))
      rw [hord_monom h] at h1
      rw [h1]
      have hsame : (ofLex (φ.symm (eucMonom β h)).1).order ≤ (ofLex (eucMonom α (ψ' h)).1).order := by
        rw [hord_monom]
      obtain ⟨n, hn⟩ :=
        (order_le_order_iff_exists_nsmul (hφ'_ne h) (eucMonom_ne_zero α (ψ' h))).mp hsame
      refine ⟨n, ?_⟩
      have h2 := (ringEquiv_le_iff_of_euclidean φ _ _).mp hn
      rw [ringEquiv_map_abs, map_nsmul, ringEquiv_map_abs, φ.apply_symm_apply] at h2
      exact h2
  have hmap_add : ∀ g₁ g₂ : ValGrp α, ψ (g₁ + g₂) = ψ g₁ + ψ g₂ := by
    intro g₁ g₂
    dsimp [ψ]
    rw [← eucMonom_mul, map_mul]
    have h1 : ofLex (φ (eucMonom α g₁)).1 ≠ 0 := fun h => hφ_ne g₁ (Subtype.ext (ofLex.injective h))
    have h2 : ofLex (φ (eucMonom α g₂)).1 ≠ 0 := fun h => hφ_ne g₂ (Subtype.ext (ofLex.injective h))
    exact HahnSeries.order_mul h1 h2
  exact ⟨{
    toFun := ψ
    invFun := ψ'
    left_inv := hleft
    right_inv := hright
    map_add' := hmap_add
    map_le_map_iff' := fun {a b} => (hmap_le a b).symm }⟩

/-- The largest coordinate in the support of a nonzero element of `ValGrp α`. -/
def topIdx {α : Ordinal.{u}} (f : ValGrp α) (hf : f ≠ 0) : α.ToType :=
  (ofColex f).support.max' (Finsupp.support_nonempty_iff.mpr (fun h => hf (ofColex.injective h)))

lemma topIdx_single {α : Ordinal.{u}} (a : α.ToType) :
    topIdx (toColex (Finsupp.single a (1 : ℚ))) (by
      intro h
      have h1 := congrArg (fun z : ValGrp α => (ofColex z) a) h
      simp at h1) = a := by
  dsimp [topIdx]
  have hs : (Finsupp.single a (1 : ℚ)).support = {a} := by simp
  simp only [hs, Finset.max'_singleton]

lemma colex_pos_iff_topIdx_pos {α : Ordinal.{u}} (f : ValGrp α) (hf : f ≠ 0) :
    0 < f ↔ 0 < (ofColex f) (topIdx f hf) := by
  have hmax_mem : topIdx f hf ∈ (ofColex f).support := Finset.max'_mem _ _
  have hmax_ne : (ofColex f) (topIdx f hf) ≠ 0 := Finsupp.mem_support_iff.mp hmax_mem
  have hgt_zero : ∀ j : α.ToType, topIdx f hf < j → (ofColex f) j = 0 := by
    intro j hj
    by_contra hne
    have hmem : j ∈ (ofColex f).support := Finsupp.mem_support_iff.mpr hne
    exact not_lt_of_ge (Finset.le_max' _ j hmem) hj
  rw [Finsupp.Colex.lt_iff]
  constructor
  · rintro ⟨i, hhi, hlt⟩
    have hi_ne : (ofColex f) i ≠ 0 := ne_of_gt (by simpa using hlt)
    have hi_le : i ≤ topIdx f hf := Finset.le_max' _ i (Finsupp.mem_support_iff.mpr hi_ne)
    rcases lt_or_eq_of_le hi_le with hlt_i | rfl
    · have := hhi (topIdx f hf) hlt_i
      exact absurd this.symm hmax_ne
    · simpa using hlt
  · intro hpos
    refine ⟨topIdx f hf, ?_, ?_⟩
    · intro j hj
      simp [hgt_zero j hj]
    · simpa using hpos

lemma topIdx_abs {α : Ordinal.{u}} (f : ValGrp α) (hf : f ≠ 0) :
    topIdx |f| (abs_ne_zero.mpr hf) = topIdx f hf := by
  have hsupp : (ofColex |f|).support = (ofColex f).support := by
    rcases le_total 0 f with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      ext i
      simp [Finsupp.mem_support_iff]
  dsimp [topIdx]
  congr 1

lemma topIdx_le_iff_exists_nsmul {α : Ordinal.{u}} {f g : ValGrp α} (hf : f ≠ 0) (hg : g ≠ 0) :
    topIdx f hf ≤ topIdx g hg ↔ ∃ n : ℕ, |f| ≤ n • |g| := by
  have hfa : |f| ≠ 0 := abs_ne_zero.mpr hf
  have hga : |g| ≠ 0 := abs_ne_zero.mpr hg
  have hf_pos : 0 < (ofColex |f|) (topIdx f hf) := by
    rw [← topIdx_abs f hf]
    exact (colex_pos_iff_topIdx_pos |f| hfa).mp (abs_pos.mpr hf)
  have hg_pos : 0 < (ofColex |g|) (topIdx g hg) := by
    rw [← topIdx_abs g hg]
    exact (colex_pos_iff_topIdx_pos |g| hga).mp (abs_pos.mpr hg)
  have hf_gt : ∀ j : α.ToType, topIdx f hf < j → (ofColex |f|) j = 0 := by
    intro j hj
    by_contra hne
    have hmem : j ∈ (ofColex |f|).support := Finsupp.mem_support_iff.mpr hne
    have hle : j ≤ topIdx |f| hfa := Finset.le_max' (ofColex |f|).support j hmem
    rw [topIdx_abs f hf] at hle
    exact not_lt_of_ge hle hj
  have hg_gt : ∀ j : α.ToType, topIdx g hg < j → (ofColex |g|) j = 0 := by
    intro j hj
    by_contra hne
    have hmem : j ∈ (ofColex |g|).support := Finsupp.mem_support_iff.mpr hne
    have hle : j ≤ topIdx |g| hga := Finset.le_max' (ofColex |g|).support j hmem
    rw [topIdx_abs g hg] at hle
    exact not_lt_of_ge hle hj
  constructor
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · refine ⟨1, ?_⟩
      rw [one_nsmul]
      apply le_of_lt
      rw [Finsupp.Colex.lt_iff]
      refine ⟨topIdx g hg, ?_, ?_⟩
      · intro j hj
        rw [hf_gt j (lt_trans hlt hj), hg_gt j hj]
      · rw [hf_gt (topIdx g hg) hlt]
        exact hg_pos
    · obtain ⟨n, hn⟩ := Archimedean.arch ((ofColex |f|) (topIdx f hf) + 1) hg_pos
      refine ⟨n, ?_⟩
      apply le_of_lt
      rw [Finsupp.Colex.lt_iff]
      refine ⟨topIdx g hg, ?_, ?_⟩
      · intro j hj
        change (ofColex |f|) j = n • (ofColex |g|) j
        rw [hf_gt j (heq ▸ hj), hg_gt j hj, smul_zero]
      · change (ofColex |f|) (topIdx g hg) < n • (ofColex |g|) (topIdx g hg)
        rw [← heq] at hn ⊢
        rw [nsmul_eq_mul] at hn ⊢
        linarith
  · rintro ⟨n, hn⟩
    by_contra hgt
    push Not at hgt
    have hlt : n • |g| < |f| := by
      rw [Finsupp.Colex.lt_iff]
      refine ⟨topIdx f hf, ?_, ?_⟩
      · intro j hj
        change n • (ofColex |g|) j = (ofColex |f|) j
        rw [hg_gt j (lt_trans hgt hj), hf_gt j hj, smul_zero]
      · change n • (ofColex |g|) (topIdx f hf) < (ofColex |f|) (topIdx f hf)
        rw [hg_gt (topIdx f hf) hgt, smul_zero]
        exact hf_pos
    exact not_lt_of_ge hn hlt

/-- An order-preserving additive group isomorphism `ValGrp α ≃+o ValGrp β` implies `α = β`. -/
lemma ord_eq_of_valGrp_iso {α β : Ordinal.{u}} (ψ : ValGrp α ≃+o ValGrp β) : α = β := by
  have hsingle_ne : ∀ {γ : Ordinal.{u}} (a : γ.ToType),
      toColex (Finsupp.single a (1 : ℚ)) ≠ 0 := by
    intro γ a h
    have h1 := congrArg (fun z : ValGrp γ => (ofColex z) a) h
    simp at h1
  have hψ_ne : ∀ a : α.ToType, ψ (toColex (Finsupp.single a (1 : ℚ))) ≠ 0 := fun a h =>
    hsingle_ne a (ψ.injective (h.trans (map_zero ψ).symm))
  have hψ'_ne : ∀ b : β.ToType, ψ.symm (toColex (Finsupp.single b (1 : ℚ))) ≠ 0 := fun b h =>
    hsingle_ne b (ψ.symm.injective (h.trans (map_zero ψ.symm).symm))
  have hmap_abs : ∀ {γ δ : Ordinal.{u}} (e : ValGrp γ ≃+o ValGrp δ) (x : ValGrp γ),
      e |x| = |e x| := by
    intro γ δ e x
    rcases le_total 0 x with hx | hx
    · have hex : 0 ≤ e x := by simpa [map_zero] using (map_le_map_iff e).mpr hx
      rw [abs_of_nonneg hx, abs_of_nonneg hex]
    · have hex : e x ≤ 0 := by simpa [map_zero] using (map_le_map_iff e).mpr hx
      rw [abs_of_nonpos hx, abs_of_nonpos hex, map_neg]
  let θ : α.ToType → β.ToType := fun a => topIdx _ (hψ_ne a)
  let θ' : β.ToType → α.ToType := fun b => topIdx _ (hψ'_ne b)
  have hmap_le : ∀ a₁ a₂ : α.ToType, a₁ ≤ a₂ ↔ θ a₁ ≤ θ a₂ := by
    intro a₁ a₂
    have h1 : a₁ ≤ a₂ ↔ ∃ n : ℕ,
        |toColex (Finsupp.single a₁ (1 : ℚ))| ≤ n • |toColex (Finsupp.single a₂ (1 : ℚ))| := by
      have h := topIdx_le_iff_exists_nsmul (hsingle_ne a₁) (hsingle_ne a₂)
      rwa [topIdx_single a₁, topIdx_single a₂] at h
    rw [h1]
    rw [show θ a₁ ≤ θ a₂ ↔ ∃ n : ℕ, |ψ (toColex (Finsupp.single a₁ 1))| ≤
        n • |ψ (toColex (Finsupp.single a₂ 1))| from
      topIdx_le_iff_exists_nsmul (hψ_ne a₁) (hψ_ne a₂)]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← hmap_abs ψ, ← hmap_abs ψ, ← map_nsmul]
      exact (map_le_map_iff ψ).mpr hn
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [← hmap_abs ψ, ← hmap_abs ψ, ← map_nsmul] at hn
      exact (map_le_map_iff ψ).mp hn
  have hleft : ∀ a : α.ToType, θ' (θ a) = a := by
    intro a
    apply le_antisymm
    · have h1 := topIdx_le_iff_exists_nsmul (hψ'_ne (θ a)) (hsingle_ne a)
      rw [topIdx_single a] at h1
      rw [h1]
      have hsame : topIdx (toColex (Finsupp.single (θ a) 1)) (hsingle_ne (θ a)) ≤
          topIdx (ψ (toColex (Finsupp.single a 1))) (hψ_ne a) := by
        rw [topIdx_single]
      obtain ⟨n, hn⟩ := (topIdx_le_iff_exists_nsmul (hsingle_ne (θ a)) (hψ_ne a)).mp hsame
      refine ⟨n, ?_⟩
      have h2 := (map_le_map_iff ψ.symm).mpr hn
      rw [hmap_abs, map_nsmul, hmap_abs, ψ.symm_apply_apply] at h2
      exact h2
    · have h1 := topIdx_le_iff_exists_nsmul (hsingle_ne a) (hψ'_ne (θ a))
      rw [topIdx_single a] at h1
      rw [h1]
      have hsame : topIdx (ψ (toColex (Finsupp.single a 1))) (hψ_ne a) ≤
          topIdx (toColex (Finsupp.single (θ a) 1)) (hsingle_ne (θ a)) := by
        rw [topIdx_single]
      obtain ⟨n, hn⟩ := (topIdx_le_iff_exists_nsmul (hψ_ne a) (hsingle_ne (θ a))).mp hsame
      refine ⟨n, ?_⟩
      have h2 := (map_le_map_iff ψ.symm).mpr hn
      rw [hmap_abs, map_nsmul, hmap_abs, ψ.symm_apply_apply] at h2
      exact h2
  have hright : ∀ b : β.ToType, θ (θ' b) = b := by
    intro b
    apply le_antisymm
    · have h1 := topIdx_le_iff_exists_nsmul (hψ_ne (θ' b)) (hsingle_ne b)
      rw [topIdx_single b] at h1
      rw [h1]
      have hsame : topIdx (toColex (Finsupp.single (θ' b) 1)) (hsingle_ne (θ' b)) ≤
          topIdx (ψ.symm (toColex (Finsupp.single b 1))) (hψ'_ne b) := by
        rw [topIdx_single]
      obtain ⟨n, hn⟩ := (topIdx_le_iff_exists_nsmul (hsingle_ne (θ' b)) (hψ'_ne b)).mp hsame
      refine ⟨n, ?_⟩
      have h2 := (map_le_map_iff ψ).mpr hn
      rw [hmap_abs, map_nsmul, hmap_abs, ψ.apply_symm_apply] at h2
      exact h2
    · have h1 := topIdx_le_iff_exists_nsmul (hsingle_ne b) (hψ_ne (θ' b))
      rw [topIdx_single b] at h1
      rw [h1]
      have hsame : topIdx (ψ.symm (toColex (Finsupp.single b 1))) (hψ'_ne b) ≤
          topIdx (toColex (Finsupp.single (θ' b) 1)) (hsingle_ne (θ' b)) := by
        rw [topIdx_single]
      obtain ⟨n, hn⟩ := (topIdx_le_iff_exists_nsmul (hψ'_ne b) (hsingle_ne (θ' b))).mp hsame
      refine ⟨n, ?_⟩
      have h2 := (map_le_map_iff ψ).mpr hn
      rw [hmap_abs, map_nsmul, hmap_abs, ψ.apply_symm_apply] at h2
      exact h2
  let e : α.ToType ≃o β.ToType :=
    { toFun := θ
      invFun := θ'
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {a₁ a₂} => (hmap_le a₁ a₂).symm }
  rw [← Ordinal.type_toType α, ← Ordinal.type_toType β, Ordinal.type_eq]
  exact ⟨e.toRelIsoLT⟩

/-- Main theorem of Module B: the Euclidean ordered fields `EucFld α` are pairwise non-isomorphic. -/
lemma ord_eq_of_eucFld_ringEquiv {α β : Ordinal.{u}} (h : Nonempty (EucFld α ≃+* EucFld β)) :
    α = β := by
  obtain ⟨φ⟩ := h
  obtain ⟨ψ⟩ := valGrp_orderAddMonoidIso_of_ringEquiv φ
  exact ord_eq_of_valGrp_iso ψ

/-- `SL(2, F)` for a field `F`. -/
abbrev SL2 (F : Type u) [Field F] : Type u :=
  Matrix.SpecialLinearGroup (Fin 2) F

/-- `PSL(2, F) = SL(2, F) / Z(SL(2, F))`. -/
abbrev PSL2 (F : Type u) [Field F] : Type u :=
  SL2 F ⧸ Subgroup.center (SL2 F)

/-- Canonical projection `SL(2, F) →* PSL(2, F)`. -/
def pslMk {F : Type u} [Field F] : SL2 F →* PSL2 F :=
  QuotientGroup.mk' (Subgroup.center (SL2 F))

/-- Entry accessor for `SL(2, F)` avoiding `Subtype.val` vs `Coe` mismatches. -/
def sl2Val {F : Type u} [Field F] (A : SL2 F) : Matrix (Fin 2) (Fin 2) F :=
  (A : Matrix (Fin 2) (Fin 2) F)

/-- Upper-triangular unipotent matrix `[[1, t], [0, 1]]`. -/
def matE12 {F : Type u} [Field F] (t : F) : SL2 F :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- Lower-triangular unipotent matrix `[[1, 0], [t, 1]]`. -/
def matE21 {F : Type u} [Field F] (t : F) : SL2 F :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

/-- Diagonal matrix `[[a, 0], [0, a⁻¹]]` for `a ≠ 0`. -/
def matD {F : Type u} [Field F] (a : F) (ha : a ≠ 0) : SL2 F :=
  ⟨!![a, 0; 0, a⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ha]⟩

/-- Weyl element `[[0, 1], [-1, 0]]`. -/
def matW {F : Type u} [Field F] : SL2 F :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

/-- Negative identity matrix `[[-1, 0], [0, -1]]`. -/
def matNegI {F : Type u} [Field F] : SL2 F :=
  ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩

lemma sl2_ext {F : Type u} [Field F] {A B : SL2 F}
    (h00 : sl2Val A 0 0 = sl2Val B 0 0) (h01 : sl2Val A 0 1 = sl2Val B 0 1)
    (h10 : sl2Val A 1 0 = sl2Val B 1 0) (h11 : sl2Val A 1 1 = sl2Val B 1 1) : A = B := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma sl2_det_eq {F : Type u} [Field F] (A : SL2 F) :
    sl2Val A 0 0 * sl2Val A 1 1 - sl2Val A 0 1 * sl2Val A 1 0 = 1 := by
  have h := A.2
  rwa [Matrix.det_fin_two] at h

lemma sl2_mul_entry {F : Type u} [Field F] (A B : SL2 F) (i j : Fin 2) :
    sl2Val (A * B) i j = sl2Val A i 0 * sl2Val B 0 j + sl2Val A i 1 * sl2Val B 1 j := by
  simp [sl2Val, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

lemma sl2_inv_entry_00 {F : Type u} [Field F] (A : SL2 F) :
    sl2Val A⁻¹ 0 0 = sl2Val A 1 1 := by
  simp [sl2Val, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma sl2_inv_entry_01 {F : Type u} [Field F] (A : SL2 F) :
    sl2Val A⁻¹ 0 1 = -sl2Val A 0 1 := by
  simp [sl2Val, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma sl2_inv_entry_10 {F : Type u} [Field F] (A : SL2 F) :
    sl2Val A⁻¹ 1 0 = -sl2Val A 1 0 := by
  simp [sl2Val, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma sl2_inv_entry_11 {F : Type u} [Field F] (A : SL2 F) :
    sl2Val A⁻¹ 1 1 = sl2Val A 0 0 := by
  simp [sl2Val, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

lemma sl2_one_entry_00 {F : Type u} [Field F] : sl2Val (1 : SL2 F) 0 0 = 1 := by
  simp [sl2Val]

lemma sl2_one_entry_01 {F : Type u} [Field F] : sl2Val (1 : SL2 F) 0 1 = 0 := by
  simp [sl2Val]

lemma sl2_one_entry_10 {F : Type u} [Field F] : sl2Val (1 : SL2 F) 1 0 = 0 := by
  simp [sl2Val]

lemma sl2_one_entry_11 {F : Type u} [Field F] : sl2Val (1 : SL2 F) 1 1 = 1 := by
  simp [sl2Val]

lemma matE12_val {F : Type u} [Field F] (t : F) :
    sl2Val (matE12 t) = !![1, t; 0, 1] := rfl

lemma matE21_val {F : Type u} [Field F] (t : F) :
    sl2Val (matE21 t) = !![1, 0; t, 1] := rfl

lemma matD_val {F : Type u} [Field F] (a : F) (ha : a ≠ 0) :
    sl2Val (matD a ha) = !![a, 0; 0, a⁻¹] := rfl

lemma matW_val {F : Type u} [Field F] :
    sl2Val (matW (F := F)) = !![0, 1; -1, 0] := rfl

lemma matNegI_val {F : Type u} [Field F] :
    sl2Val (matNegI (F := F)) = !![-1, 0; 0, -1] := rfl

lemma matE12_zero {F : Type u} [Field F] : matE12 (0 : F) = 1 := by
  apply sl2_ext <;>
    simp [matE12_val, sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10, sl2_one_entry_11]

lemma matE12_mul {F : Type u} [Field F] (s t : F) :
    matE12 s * matE12 t = matE12 (s + t) := by
  apply sl2_ext <;> (simp [sl2_mul_entry, matE12_val]; try ring)

lemma matE12_inv {F : Type u} [Field F] (t : F) :
    (matE12 t)⁻¹ = matE12 (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [matE12_mul, add_neg_cancel, matE12_zero]

lemma matE21_zero {F : Type u} [Field F] : matE21 (0 : F) = 1 := by
  apply sl2_ext <;>
    simp [matE21_val, sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10, sl2_one_entry_11]

lemma matE21_mul {F : Type u} [Field F] (s t : F) :
    matE21 s * matE21 t = matE21 (s + t) := by
  apply sl2_ext <;> simp [sl2_mul_entry, matE21_val]

lemma matE21_inv {F : Type u} [Field F] (t : F) :
    (matE21 t)⁻¹ = matE21 (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [matE21_mul, add_neg_cancel, matE21_zero]

lemma matD_inv {F : Type u} [Field F] (a : F) (ha : a ≠ 0) :
    (matD a ha)⁻¹ = matD a⁻¹ (inv_ne_zero ha) := by
  apply inv_eq_of_mul_eq_one_right
  apply sl2_ext <;>
    simp [sl2_mul_entry, matD_val, sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10,
      sl2_one_entry_11, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha]

lemma matD_conj_matE12 {F : Type u} [Field F] (a : F) (ha : a ≠ 0) (t : F) :
    matD a ha * matE12 t * (matD a ha)⁻¹ = matE12 (a ^ 2 * t) := by
  rw [matD_inv]
  apply sl2_ext <;> simp [sl2_mul_entry, matD_val, matE12_val] <;> field_simp

lemma matW_conj_matE12 {F : Type u} [Field F] (t : F) :
    matW * matE12 (-t) * matW⁻¹ = matE21 t := by
  apply sl2_ext <;>
    simp [sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_01, sl2_inv_entry_10, sl2_inv_entry_11,
      matW_val, matE12_val, matE21_val]

lemma matW_inv_conj_matE21 {F : Type u} [Field F] (t : F) :
    matW⁻¹ * matE21 t * matW = matE12 (-t) := by
  apply sl2_ext <;>
    simp [sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_01, sl2_inv_entry_10, sl2_inv_entry_11,
      matW_val, matE12_val, matE21_val]

lemma matNegI_mem_center {F : Type u} [Field F] :
    matNegI (F := F) ∈ Subgroup.center (SL2 F) := by
  rw [Subgroup.mem_center_iff]
  intro B
  apply sl2_ext <;> simp [sl2_mul_entry, matNegI_val]

lemma mem_center_sl2_iff {F : Type u} [Field F] (A : SL2 F) :
    A ∈ Subgroup.center (SL2 F) ↔ A = 1 ∨ A = matNegI := by
  constructor
  · intro hA
    have h1 := Subgroup.mem_center_iff.mp hA (matE12 1)
    have h2 := Subgroup.mem_center_iff.mp hA (matE21 1)
    have hc : sl2Val A 1 0 = 0 := by
      have h00 := congrArg (fun M : SL2 F => sl2Val M 0 0) h1
      simp only [sl2_mul_entry, matE12_val, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
      linear_combination h00
    have had : sl2Val A 0 0 = sl2Val A 1 1 := by
      have h01 := congrArg (fun M : SL2 F => sl2Val M 0 1) h1
      simp only [sl2_mul_entry, matE12_val, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
      linear_combination -h01
    have hb : sl2Val A 0 1 = 0 := by
      have h00 := congrArg (fun M : SL2 F => sl2Val M 0 0) h2
      simp only [sl2_mul_entry, matE21_val, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
      linear_combination -h00
    have hd := sl2_det_eq A
    rw [hc, hb, ← had] at hd
    have ha2 : (sl2Val A 0 0 - 1) * (sl2Val A 0 0 + 1) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp ha2 with ha1 | ham1
    · left
      have ha : sl2Val A 0 0 = 1 := sub_eq_zero.mp ha1
      apply sl2_ext <;>
        simp [sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10, sl2_one_entry_11,
          ha, ← had, hb, hc]
    · right
      have ha : sl2Val A 0 0 = -1 := eq_neg_of_add_eq_zero_left ham1
      apply sl2_ext <;> simp [matNegI_val, ha, ← had, hb, hc]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact matNegI_mem_center

lemma pslMk_eq_iff {F : Type u} [Field F] (A B : SL2 F) :
    pslMk A = pslMk B ↔ A = B ∨ A = matNegI * B := by
  change QuotientGroup.mk' _ A = QuotientGroup.mk' _ B ↔ _
  rw [QuotientGroup.mk'_eq_mk']
  have hsq : matNegI (F := F) * matNegI = 1 := by
    apply sl2_ext <;>
      simp [sl2_mul_entry, matNegI_val, sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10,
        sl2_one_entry_11]
  constructor
  · rintro ⟨z, hz, hAB⟩
    rw [mem_center_sl2_iff] at hz
    rcases hz with rfl | rfl
    · left; simpa using hAB
    · right
      have hcomm : A * matNegI = matNegI * A := Subgroup.mem_center_iff.mp matNegI_mem_center A
      calc A = (matNegI * matNegI) * A := by rw [hsq, one_mul]
        _ = matNegI * (matNegI * A) := mul_assoc _ _ _
        _ = matNegI * B := by rw [← hcomm, hAB]
  · rintro (rfl | rfl)
    · exact ⟨1, Subgroup.one_mem _, mul_one _⟩
    · refine ⟨matNegI, matNegI_mem_center, ?_⟩
      have hcomm : matNegI * B = B * matNegI := (Subgroup.mem_center_iff.mp matNegI_mem_center B).symm
      rw [hcomm, mul_assoc, hsq, mul_one]

lemma pslMk_eq_one_iff {F : Type u} [Field F] (A : SL2 F) :
    pslMk A = 1 ↔ A = 1 ∨ A = matNegI := by
  simpa [map_one] using pslMk_eq_iff A 1

lemma pslMk_matE12_injective {F : Type u} [Field F] [CharZero F] :
    Function.Injective (fun t : F => pslMk (matE12 t)) := by
  intro s t h
  rcases (pslMk_eq_iff (matE12 s) (matE12 t)).mp h with heq | hneg
  · have h01 := congrArg (fun M : SL2 F => sl2Val M 0 1) heq
    simpa [matE12_val] using h01
  · exfalso
    have h00 := congrArg (fun M : SL2 F => sl2Val M 0 0) hneg
    simp only [sl2_mul_entry, matE12_val, matNegI_val, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
    have h2 : (2 : F) = 0 := by linear_combination h00
    exact two_ne_zero h2

lemma psl2_nonabelian {F : Type u} [Field F] [CharZero F] :
    ∃ x y : PSL2 F, x * y ≠ y * x := by
  refine ⟨pslMk (matE12 1), pslMk (matE21 1), ?_⟩
  intro h
  rw [← map_mul, ← map_mul, pslMk_eq_iff] at h
  rcases h with h1 | h2
  · have h00 := congrArg (fun M : SL2 F => sl2Val M 0 0) h1
    simp only [sl2_mul_entry, matE12_val, matE21_val, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
    have h10 : (1 : F) = 0 := by linear_combination h00
    exact one_ne_zero h10
  · have h00 := congrArg (fun M : SL2 F => sl2Val M 0 0) h2
    simp only [sl2_mul_entry, matE12_val, matE21_val, matNegI_val, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
    have h3 : (3 : F) = 0 := by linear_combination h00
    norm_num at h3

lemma sl2_mem_of_matE12_matE21 {F : Type u} [Field F] (N : Subgroup (SL2 F))
    (h12 : ∀ t : F, matE12 t ∈ N) (h21 : ∀ t : F, matE21 t ∈ N) : N = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have hcase_c : ∀ B : SL2 F, sl2Val B 1 0 ≠ 0 → B ∈ N := by
    intro B hc
    have hd := sl2_det_eq B
    have hfac : B = matE12 ((sl2Val B 0 0 - 1) / sl2Val B 1 0) * matE21 (sl2Val B 1 0) *
        matE12 ((sl2Val B 1 1 - 1) / sl2Val B 1 0) := by
      apply sl2_ext <;>
        simp only [sl2_mul_entry, matE12_val, matE21_val, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        field_simp <;> (first | ring1 | linear_combination hd | linear_combination -hd)
    rw [hfac]
    exact N.mul_mem (N.mul_mem (h12 _) (h21 _)) (h12 _)
  by_cases hc : sl2Val A 1 0 = 0
  · have hd := sl2_det_eq A
    rw [hc, mul_zero, sub_zero] at hd
    have ha : sl2Val A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
    have hB : sl2Val (matE21 1 * A) 1 0 ≠ 0 := by
      simp [sl2_mul_entry, matE21_val, hc, ha]
    have hmem : matE21 1 * A ∈ N := hcase_c (matE21 1 * A) hB
    have hEq : A = (matE21 1)⁻¹ * (matE21 1 * A) := by group
    rw [hEq]
    exact N.mul_mem (N.inv_mem (h21 1)) hmem
  · exact hcase_c A hc

lemma sl2_eq_top_of_normal_matE12 {F : Type u} [Field F] [CharZero F]
    (N : Subgroup (SL2 F)) [N.Normal] {t₀ : F} (ht₀ : t₀ ≠ 0) (hmem : matE12 t₀ ∈ N) :
    N = ⊤ := by
  have hsq : ∀ r : F, matE12 (r ^ 2 * t₀) ∈ N := by
    intro r
    by_cases hr : r = 0
    · rw [hr]; simp [matE12_zero]
    · rw [← matD_conj_matE12 r hr t₀]
      exact Subgroup.Normal.conj_mem ‹N.Normal› _ hmem (matD r hr)
  have h12 : ∀ u : F, matE12 u ∈ N := by
    intro u
    let s : F := u / t₀
    have hu : u = ((s + 1) / 2) ^ 2 * t₀ + (-(((s - 1) / 2) ^ 2 * t₀)) := by
      dsimp [s]; field_simp; ring
    rw [hu, ← matE12_mul, ← matE12_inv]
    exact N.mul_mem (hsq ((s + 1) / 2)) (N.inv_mem (hsq ((s - 1) / 2)))
  have h21 : ∀ u : F, matE21 u ∈ N := by
    intro u
    rw [← matW_conj_matE12 u]
    exact Subgroup.Normal.conj_mem ‹N.Normal› _ (h12 (-u)) matW
  exact sl2_mem_of_matE12_matE21 N h12 h21

lemma sl2_normal_le_center_or_eq_top {F : Type u} [Field F] [CharZero F]
    (N : Subgroup (SL2 F)) [N.Normal] :
    N ≤ Subgroup.center (SL2 F) ∨ N = ⊤ := by
  by_cases hle : N ≤ Subgroup.center (SL2 F)
  · exact Or.inl hle
  · right
    have hex : ∃ A ∈ N, A ∉ Subgroup.center (SL2 F) := by
      by_contra h
      push Not at h
      exact hle h
    obtain ⟨A, hAN, hAnc⟩ := hex
    -- Step 1: produce `B ∈ N` with `sl2Val B 1 0 ≠ 0`
    have hexB : ∃ B ∈ N, sl2Val B 1 0 ≠ 0 := by
      by_cases hc : sl2Val A 1 0 ≠ 0
      · exact ⟨A, hAN, hc⟩
      · push Not at hc
        by_cases hb : sl2Val A 0 1 ≠ 0
        · refine ⟨matW * A * matW⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› A hAN matW, ?_⟩
          simp [sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_10, matW_val, hb]
        · push Not at hb
          have hd := sl2_det_eq A
          rw [hc, hb, mul_zero, sub_zero] at hd
          have hne_ad : sl2Val A 0 0 ≠ sl2Val A 1 1 := by
            intro had
            apply hAnc
            rw [mem_center_sl2_iff]
            rw [← had] at hd
            have ha2 : (sl2Val A 0 0 - 1) * (sl2Val A 0 0 + 1) = 0 := by linear_combination hd
            rcases mul_eq_zero.mp ha2 with ha1 | ham1
            · left
              have ha : sl2Val A 0 0 = 1 := sub_eq_zero.mp ha1
              apply sl2_ext <;>
                simp [sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10, sl2_one_entry_11,
                  ha, ← had, hb, hc]
            · right
              have ha : sl2Val A 0 0 = -1 := eq_neg_of_add_eq_zero_left ham1
              apply sl2_ext <;> simp [matNegI_val, ha, ← had, hb, hc]
          refine ⟨matE21 1 * A * (matE21 1)⁻¹,
            Subgroup.Normal.conj_mem ‹N.Normal› A hAN (matE21 1), ?_⟩
          rw [matE21_inv]
          have hval : sl2Val (matE21 1 * A * matE21 (-1)) 1 0 = sl2Val A 0 0 - sl2Val A 1 1 := by
            simp only [sl2_mul_entry, matE21_val, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hb, hc]
            ring
          rw [hval]
          exact sub_ne_zero.mpr hne_ad
    obtain ⟨B, hBN, hBc⟩ := hexB
    -- Step 2: conjugate by `matE12 (-B 0 0 / B 1 0)` so `(0,0) = 0`
    let B₁ : SL2 F := matE12 (-sl2Val B 0 0 / sl2Val B 1 0) * B *
      (matE12 (-sl2Val B 0 0 / sl2Val B 1 0))⁻¹
    have hB₁N : B₁ ∈ N := Subgroup.Normal.conj_mem ‹N.Normal› B hBN _
    set c : F := sl2Val B 1 0
    set t : F := sl2Val B 0 0 + sl2Val B 1 1
    have hB₁_val : sl2Val B₁ = !![0, -c⁻¹; c, t] := by
      have hd := sl2_det_eq B
      have hBc' : sl2Val B 1 0 ≠ 0 := hBc
      change sl2Val (matE12 (-sl2Val B 0 0 / sl2Val B 1 0) * B *
        (matE12 (-sl2Val B 0 0 / sl2Val B 1 0))⁻¹) = _
      rw [matE12_inv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, sl2_mul_entry, matE12_val, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          c, t] <;>
        field_simp [hBc'] <;> (first | ring1 | linear_combination hd | linear_combination -hd)
    -- Step 3: `C = B₁ * D 2 * B₁⁻¹ * (D 2)⁻¹ = !![1/4, 0; 3*c*t/4, 4] ∈ N`
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    let C : SL2 F := B₁ * matD 2 h2 * B₁⁻¹ * (matD 2 h2)⁻¹
    have hCN : C ∈ N := by
      have h1 : matD 2 h2 * B₁⁻¹ * (matD 2 h2)⁻¹ ∈ N :=
        Subgroup.Normal.conj_mem ‹N.Normal› B₁⁻¹ (N.inv_mem hB₁N) (matD 2 h2)
      have hEq : B₁ * (matD 2 h2 * B₁⁻¹ * (matD 2 h2)⁻¹) = C := by dsimp [C]; group
      rw [← hEq]
      exact N.mul_mem hB₁N h1
    have hC_val : sl2Val C = !![(1 : F) / 4, 0; 3 * c * t / 4, 4] := by
      change sl2Val (B₁ * matD 2 h2 * B₁⁻¹ * (matD 2 h2)⁻¹) = _
      rw [matD_inv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_01,
          sl2_inv_entry_10, sl2_inv_entry_11, hB₁_val, matD_val, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        field_simp <;> ring
    -- Step 4: `C * E21 1 * C⁻¹ * E21 (-1) = E21 15 ∈ N`
    have hE21_15 : matE21 (15 : F) ∈ N := by
      have h1 : matE21 1 * C⁻¹ * (matE21 1)⁻¹ ∈ N :=
        Subgroup.Normal.conj_mem ‹N.Normal› C⁻¹ (N.inv_mem hCN) (matE21 1)
      have hcommN : C * (matE21 1 * C⁻¹ * (matE21 1)⁻¹) ∈ N := N.mul_mem hCN h1
      have hcalc : C * (matE21 1 * C⁻¹ * (matE21 1)⁻¹) = matE21 (15 : F) := by
        rw [matE21_inv]
        apply sl2_ext <;>
          simp only [sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_01, sl2_inv_entry_10,
            sl2_inv_entry_11, hC_val, matE21_val, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
          ring
      rwa [hcalc] at hcommN
    have hE12_m15 : matE12 (-15 : F) ∈ N := by
      rw [← matW_inv_conj_matE21 (15 : F)]
      have hinv : matW⁻¹ * matE21 (15 : F) * (matW⁻¹)⁻¹ ∈ N :=
        Subgroup.Normal.conj_mem ‹N.Normal› _ hE21_15 matW⁻¹
      simpa using hinv
    exact sl2_eq_top_of_normal_matE12 N (by norm_num : (-15 : F) ≠ 0) hE12_m15

/-- `PSL(2, F)` is a simple group for every field `F` of characteristic 0. -/
lemma isSimpleGroup_psl2 (F : Type u) [Field F] [CharZero F] :
    IsSimpleGroup (PSL2 F) := by
  have hnt : Nontrivial (PSL2 F) := by
    obtain ⟨x, y, hxy⟩ := psl2_nonabelian (F := F)
    exact ⟨⟨x, 1, by rintro rfl; exact hxy (by simp)⟩⟩
  refine { eq_bot_or_eq_top_of_normal := fun H hHn => ?_ }
  let N : Subgroup (SL2 F) := H.comap pslMk
  have hNn : N.Normal := Subgroup.Normal.comap hHn pslMk
  have _ : N.Normal := hNn
  rcases sl2_normal_le_center_or_eq_top N with hle | htop
  · left
    ext g
    simp only [Subgroup.mem_bot]
    constructor
    · intro hg
      obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F)) g
      have hA : A ∈ Subgroup.center (SL2 F) := hle hg
      exact (QuotientGroup.eq_one_iff A).mpr hA
    · rintro rfl; exact H.one_mem
  · right
    ext g
    simp only [Subgroup.mem_top, iff_true]
    obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F)) g
    have hA : A ∈ N := htop.symm ▸ Subgroup.mem_top A
    exact hA

/-- Cardinality of `PSL(2, F)` is at most `max ℵ₀ #F`. -/
lemma card_psl2_le (F : Type u) [Field F] :
    Cardinal.mk (PSL2 F) ≤ max Cardinal.aleph0 (Cardinal.mk F) := by
  set c : Cardinal.{u} := max Cardinal.aleph0 (Cardinal.mk F)
  have hc_inf : Cardinal.aleph0 ≤ c := le_max_left _ _
  have hc_mul : c * c = c := Cardinal.mul_eq_self hc_inf
  have hF_le : Cardinal.mk F ≤ c := le_max_right _ _
  have hsurj : Function.Surjective (pslMk (F := F)) :=
    QuotientGroup.mk'_surjective (Subgroup.center (SL2 F))
  let emb : SL2 F → (F × F) × (F × F) :=
    fun A => ((sl2Val A 0 0, sl2Val A 0 1), (sl2Val A 1 0, sl2Val A 1 1))
  have hemb : Function.Injective emb := by
    intro A B h
    have h00 : sl2Val A 0 0 = sl2Val B 0 0 := congrArg (fun p => p.1.1) h
    have h01 : sl2Val A 0 1 = sl2Val B 0 1 := congrArg (fun p => p.1.2) h
    have h10 : sl2Val A 1 0 = sl2Val B 1 0 := congrArg (fun p => p.2.1) h
    have h11 : sl2Val A 1 1 = sl2Val B 1 1 := congrArg (fun p => p.2.2) h
    exact sl2_ext h00 h01 h10 h11
  calc Cardinal.mk (PSL2 F)
      ≤ Cardinal.mk (SL2 F) := Cardinal.mk_le_of_surjective hsurj
    _ ≤ Cardinal.mk ((F × F) × (F × F)) := Cardinal.mk_le_of_injective hemb
    _ = (Cardinal.mk F * Cardinal.mk F) * (Cardinal.mk F * Cardinal.mk F) := by
        simp [Cardinal.mk_prod]
    _ ≤ (c * c) * (c * c) := mul_le_mul' (mul_le_mul' hF_le hF_le) (mul_le_mul' hF_le hF_le)
    _ = c := by rw [hc_mul, hc_mul]

section FieldRecovery

/-- Trace of an element of `SL(2, F)`. -/
def sl2Tr {F : Type u} [Field F] (A : SL2 F) : F :=
  sl2Val A 0 0 + sl2Val A 1 1

lemma sl2Tr_conj {F : Type u} [Field F] (H A : SL2 F) :
    sl2Tr (H * A * H⁻¹) = sl2Tr A := by
  have hd := sl2_det_eq H
  dsimp [sl2Tr]
  simp only [sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_01, sl2_inv_entry_10,
    sl2_inv_entry_11]
  linear_combination (sl2Val A 0 0 + sl2Val A 1 1) * hd

lemma sl2Tr_negI_mul {F : Type u} [Field F] (A : SL2 F) :
    sl2Tr (matNegI * A) = -sl2Tr A := by
  dsimp [sl2Tr]
  simp only [sl2_mul_entry, matNegI_val, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

lemma sl2_pow_two_entry {F : Type u} [Field F] (A : SL2 F) (i j : Fin 2) :
    sl2Val (A ^ 2) i j = sl2Tr A * sl2Val A i j - sl2Val (1 : SL2 F) i j := by
  have hd := sl2_det_eq A
  rw [sq]
  dsimp [sl2Tr]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sl2_mul_entry, sl2_one_entry_00, sl2_one_entry_01,
      sl2_one_entry_10, sl2_one_entry_11] <;>
    (first | ring1 | linear_combination -hd)

lemma sl2_pow_three_entry {F : Type u} [Field F] (A : SL2 F) (i j : Fin 2) :
    sl2Val (A ^ 3) i j = ((sl2Tr A) ^ 2 - 1) * sl2Val A i j -
      sl2Tr A * sl2Val (1 : SL2 F) i j := by
  have hpow : A ^ 3 = A ^ 2 * A := by group
  rw [hpow, sl2_mul_entry, sl2_pow_two_entry, sl2_pow_two_entry]
  have h200 := sl2_pow_two_entry A 0 0
  have h201 := sl2_pow_two_entry A 0 1
  have h210 := sl2_pow_two_entry A 1 0
  have h211 := sl2_pow_two_entry A 1 1
  simp only [sq, sl2_mul_entry, sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10,
    sl2_one_entry_11] at h200 h201 h210 h211
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10,
      sl2_one_entry_11] <;>
    first | linear_combination sl2Tr A * h200
          | linear_combination sl2Tr A * h201
          | linear_combination sl2Tr A * h210
          | linear_combination sl2Tr A * h211

lemma sl2_pow_four_entry {F : Type u} [Field F] (A : SL2 F) (i j : Fin 2) :
    sl2Val (A ^ 4) i j = ((sl2Tr A) ^ 3 - 2 * sl2Tr A) * sl2Val A i j -
      ((sl2Tr A) ^ 2 - 1) * sl2Val (1 : SL2 F) i j := by
  have hpow : A ^ 4 = A ^ 3 * A := by group
  rw [hpow, sl2_mul_entry, sl2_pow_three_entry, sl2_pow_three_entry]
  have h200 := sl2_pow_two_entry A 0 0
  have h201 := sl2_pow_two_entry A 0 1
  have h210 := sl2_pow_two_entry A 1 0
  have h211 := sl2_pow_two_entry A 1 1
  simp only [sq, sl2_mul_entry, sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10,
    sl2_one_entry_11] at h200 h201 h210 h211
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10,
      sl2_one_entry_11] <;>
    first | linear_combination ((sl2Tr A) ^ 2 - 1) * h200
          | linear_combination ((sl2Tr A) ^ 2 - 1) * h201
          | linear_combination ((sl2Tr A) ^ 2 - 1) * h210
          | linear_combination ((sl2Tr A) ^ 2 - 1) * h211

lemma sl2_pow_five_entry {F : Type u} [Field F] (A : SL2 F) (i j : Fin 2) :
    sl2Val (A ^ 5) i j = ((sl2Tr A) ^ 4 - 3 * (sl2Tr A) ^ 2 + 1) * sl2Val A i j -
      ((sl2Tr A) ^ 3 - 2 * sl2Tr A) * sl2Val (1 : SL2 F) i j := by
  have hpow : A ^ 5 = A ^ 4 * A := by group
  rw [hpow, sl2_mul_entry, sl2_pow_four_entry, sl2_pow_four_entry]
  have h200 := sl2_pow_two_entry A 0 0
  have h201 := sl2_pow_two_entry A 0 1
  have h210 := sl2_pow_two_entry A 1 0
  have h211 := sl2_pow_two_entry A 1 1
  simp only [sq, sl2_mul_entry, sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10,
    sl2_one_entry_11] at h200 h201 h210 h211
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, sl2_one_entry_00, sl2_one_entry_01, sl2_one_entry_10,
      sl2_one_entry_11] <;>
    first | linear_combination ((sl2Tr A) ^ 3 - 2 * sl2Tr A) * h200
          | linear_combination ((sl2Tr A) ^ 3 - 2 * sl2Tr A) * h201
          | linear_combination ((sl2Tr A) ^ 3 - 2 * sl2Tr A) * h210
          | linear_combination ((sl2Tr A) ^ 3 - 2 * sl2Tr A) * h211

lemma sl2Tr_pow_four {F : Type u} [Field F] (A : SL2 F) :
    sl2Tr (A ^ 4) = (sl2Tr A) ^ 4 - 4 * (sl2Tr A) ^ 2 + 2 := by
  have h00 := sl2_pow_four_entry A 0 0
  have h11 := sl2_pow_four_entry A 1 1
  rw [sl2_one_entry_00] at h00
  rw [sl2_one_entry_11] at h11
  change sl2Val (A ^ 4) 0 0 + sl2Val (A ^ 4) 1 1 = _
  rw [h00, h11]
  dsimp [sl2Tr]
  ring

/-- Purely group-theoretic characterization of nontrivial unipotent elements in `PSL(2, F)`. -/
def IsUnipotent {G : Type u} [Group G] (g : G) : Prop :=
  g ≠ 1 ∧ g ^ 3 ≠ 1 ∧ g ^ 5 ≠ 1 ∧ ∃ h : G, h * g * h⁻¹ = g ^ 4

lemma isUnipotent_map {G H : Type u} [Group G] [Group H] (φ : G ≃* H) {g : G}
    (hg : IsUnipotent g) : IsUnipotent (φ g) := by
  obtain ⟨h1, h3, h5, ⟨x, hx⟩⟩ := hg
  refine ⟨fun h => h1 (φ.injective (h.trans (map_one φ).symm)),
    fun h => h3 (φ.injective (by simpa [map_pow, map_one] using h)),
    fun h => h5 (φ.injective (by simpa [map_pow, map_one] using h)),
    ⟨φ x, by simpa [map_mul, map_inv, map_pow] using congrArg φ hx⟩⟩

lemma isUnipotent_matE12_one {F : Type u} [Field F] [CharZero F] :
    IsUnipotent (pslMk (matE12 (1 : F))) := by
  have hpow : ∀ n : ℕ, (matE12 (1 : F)) ^ n = matE12 (n : F) := by
    intro n
    induction n with
    | zero => simp [matE12_zero]
    | succ k ih => rw [pow_succ, ih, matE12_mul]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h0 : pslMk (matE12 (1 : F)) = pslMk (matE12 0) := by rwa [matE12_zero, map_one]
    exact one_ne_zero (pslMk_matE12_injective h0)
  · intro h
    rw [← map_pow, hpow] at h
    have h0 : pslMk (matE12 (3 : F)) = pslMk (matE12 0) := by
      simpa [matE12_zero, map_one] using h
    have := pslMk_matE12_injective h0
    norm_num at this
  · intro h
    rw [← map_pow, hpow] at h
    have h0 : pslMk (matE12 (5 : F)) = pslMk (matE12 0) := by
      simpa [matE12_zero, map_one] using h
    have := pslMk_matE12_injective h0
    norm_num at this
  · refine ⟨pslMk (matD 2 two_ne_zero), ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, matD_conj_matE12, hpow]
    norm_num

lemma tr_eq_two_or_neg_two_of_isUnipotent {F : Type u} [Field F] {A : SL2 F}
    (h : IsUnipotent (pslMk A)) : sl2Tr A = 2 ∨ sl2Tr A = -2 := by
  obtain ⟨_, h3, h5, ⟨k, hk⟩⟩ := h
  obtain ⟨H, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F)) k
  change pslMk H * pslMk A * (pslMk H)⁻¹ = (pslMk A) ^ 4 at hk
  rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, pslMk_eq_iff] at hk
  set t : F := sl2Tr A with ht_def
  have ht_ne1 : t ≠ 1 := by
    intro ht1
    apply h3
    rw [← map_pow, pslMk_eq_one_iff]
    right
    apply sl2_ext <;>
      simp [sl2_pow_three_entry, ← ht_def, ht1, matNegI_val, sl2_one_entry_00, sl2_one_entry_01,
        sl2_one_entry_10, sl2_one_entry_11]
  have ht_nem1 : t ≠ -1 := by
    intro htm1
    apply h3
    rw [← map_pow, pslMk_eq_one_iff]
    left
    apply sl2_ext <;>
      simp [sl2_pow_three_entry, ← ht_def, htm1, sl2_one_entry_00, sl2_one_entry_01,
        sl2_one_entry_10, sl2_one_entry_11]
  have ht_quad1 : t ^ 2 + t - 1 ≠ 0 := by
    intro hq
    apply h5
    rw [← map_pow, pslMk_eq_one_iff]
    left
    have h4 : t ^ 4 - 3 * t ^ 2 + 1 = 0 := by linear_combination (t ^ 2 - t - 1) * hq
    have h3c : t ^ 3 - 2 * t = -1 := by linear_combination (t - 1) * hq
    apply sl2_ext <;>
      simp [sl2_pow_five_entry, ← ht_def, h4, h3c, sl2_one_entry_00, sl2_one_entry_01,
        sl2_one_entry_10, sl2_one_entry_11]
  have ht_quad2 : t ^ 2 - t - 1 ≠ 0 := by
    intro hq
    apply h5
    rw [← map_pow, pslMk_eq_one_iff]
    right
    have h4 : t ^ 4 - 3 * t ^ 2 + 1 = 0 := by linear_combination (t ^ 2 + t - 1) * hq
    have h3c : t ^ 3 - 2 * t = 1 := by linear_combination (t + 1) * hq
    apply sl2_ext <;>
      simp [sl2_pow_five_entry, ← ht_def, h4, h3c, matNegI_val, sl2_one_entry_00, sl2_one_entry_01,
        sl2_one_entry_10, sl2_one_entry_11]
  rcases hk with heq | hneg
  · have htr := congrArg sl2Tr heq
    rw [sl2Tr_conj, sl2Tr_pow_four] at htr
    have hfac : (t - 2) * (t + 1) * (t ^ 2 + t - 1) = 0 := by linear_combination -htr
    rcases mul_eq_zero.mp hfac with h12 | hq
    · rcases mul_eq_zero.mp h12 with h2 | hm1
      · exact Or.inl (sub_eq_zero.mp h2)
      · exact absurd (eq_neg_of_add_eq_zero_left hm1) ht_nem1
    · exact absurd hq ht_quad1
  · have htr := congrArg sl2Tr hneg
    rw [sl2Tr_conj, sl2Tr_negI_mul, sl2Tr_pow_four] at htr
    have hfac : (t + 2) * (t - 1) * (t ^ 2 - t - 1) = 0 := by linear_combination htr
    rcases mul_eq_zero.mp hfac with h12 | hq
    · rcases mul_eq_zero.mp h12 with hm2 | h1
      · exact Or.inr (eq_neg_of_add_eq_zero_left hm2)
      · exact absurd (sub_eq_zero.mp h1) ht_ne1
    · exact absurd hq ht_quad2

/-- In a Euclidean ordered field, every nontrivial unipotent element of `PSL(2, F)` is conjugate
to `pslMk (matE12 1)` or `pslMk (matE12 (-1))`. -/
lemma exists_conj_eq_matE12_pm_one {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (hEuc : ∀ x : F, 0 ≤ x → ∃ y : F, y ^ 2 = x)
    {g : PSL2 F} (hg : IsUnipotent g) :
    ∃ (h : PSL2 F) (ε : F), (ε = 1 ∨ ε = -1) ∧ h * g * h⁻¹ = pslMk (matE12 ε) := by
  obtain ⟨A₀, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F)) g
  change IsUnipotent (pslMk A₀) at hg
  have htr0 := tr_eq_two_or_neg_two_of_isUnipotent hg
  have hexA : ∃ A : SL2 F, pslMk A = pslMk A₀ ∧ sl2Tr A = 2 := by
    rcases htr0 with h2 | hm2
    · exact ⟨A₀, rfl, h2⟩
    · refine ⟨matNegI * A₀, (pslMk_eq_iff _ _).mpr (Or.inr rfl), ?_⟩
      rw [sl2Tr_negI_mul, hm2, neg_neg]
  obtain ⟨A, hA_eq, hA_tr⟩ := hexA
  change ∃ h ε, (ε = 1 ∨ ε = -1) ∧ h * pslMk A₀ * h⁻¹ = pslMk (matE12 ε)
  rw [← hA_eq] at hg ⊢
  -- First conjugate `A` to `matE12 t` for some `t ≠ 0`
  have hexP : ∃ (P : SL2 F) (t : F), t ≠ 0 ∧ P * A * P⁻¹ = matE12 t := by
    have hd := sl2_det_eq A
    have hbc : sl2Val A 0 1 * sl2Val A 1 0 = -(sl2Val A 0 0 - 1) ^ 2 := by
      dsimp [sl2Tr] at hA_tr
      linear_combination sl2Val A 0 0 * hA_tr - hd
    by_cases hc : sl2Val A 1 0 = 0
    · rw [hc, mul_zero] at hbc
      have ha : sl2Val A 0 0 = 1 := by
        have hsq : (sl2Val A 0 0 - 1) ^ 2 = 0 := by linear_combination hbc
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have h11 : sl2Val A 1 1 = 1 := by dsimp [sl2Tr] at hA_tr; linear_combination hA_tr - ha
      have hA_e12 : A = matE12 (sl2Val A 0 1) := by apply sl2_ext <;> simp [matE12_val, ha, h11, hc]
      have hb_ne : sl2Val A 0 1 ≠ 0 := by
        intro hb0
        apply hg.1
        rw [hA_e12, hb0, matE12_zero, map_one]
      exact ⟨1, sl2Val A 0 1, hb_ne, by rw [one_mul, inv_one, mul_one]; exact hA_e12⟩
    · refine ⟨matW⁻¹ * matE12 (-(sl2Val A 0 0 - 1) / sl2Val A 1 0),
        -sl2Val A 1 0, neg_ne_zero.mpr hc, ?_⟩
      have hconj : matE12 (-(sl2Val A 0 0 - 1) / sl2Val A 1 0) * A *
          (matE12 (-(sl2Val A 0 0 - 1) / sl2Val A 1 0))⁻¹ = matE21 (sl2Val A 1 0) := by
        rw [matE12_inv]
        apply sl2_ext <;>
          simp only [sl2_mul_entry, matE12_val, matE21_val, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
          dsimp [sl2Tr] at hA_tr <;>
          field_simp <;>
          (first | ring1
                 | linear_combination hA_tr - hd
                 | linear_combination sl2Val A 1 0 * hA_tr)
      calc (matW⁻¹ * matE12 (-(sl2Val A 0 0 - 1) / sl2Val A 1 0)) * A *
            (matW⁻¹ * matE12 (-(sl2Val A 0 0 - 1) / sl2Val A 1 0))⁻¹
          = matW⁻¹ * (matE12 (-(sl2Val A 0 0 - 1) / sl2Val A 1 0) * A *
              (matE12 (-(sl2Val A 0 0 - 1) / sl2Val A 1 0))⁻¹) * matW := by group
        _ = matW⁻¹ * matE21 (sl2Val A 1 0) * matW := by rw [hconj]
        _ = matE12 (-sl2Val A 1 0) := matW_inv_conj_matE21 (sl2Val A 1 0)
  obtain ⟨P, t, ht_ne, hP⟩ := hexP
  rcases lt_or_gt_of_ne ht_ne with hneg | hpos
  · obtain ⟨r, hr⟩ := hEuc (-t) (by linarith)
    have hr_ne : r ≠ 0 := by rintro rfl; simp at hr; exact ht_ne (by linarith)
    refine ⟨pslMk (matD r⁻¹ (inv_ne_zero hr_ne) * P), -1, Or.inr rfl, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    calc (matD r⁻¹ (inv_ne_zero hr_ne) * P) * A * (matD r⁻¹ (inv_ne_zero hr_ne) * P)⁻¹
        = matD r⁻¹ (inv_ne_zero hr_ne) * (P * A * P⁻¹) * (matD r⁻¹ (inv_ne_zero hr_ne))⁻¹ := by
            group
      _ = matD r⁻¹ (inv_ne_zero hr_ne) * matE12 t * (matD r⁻¹ (inv_ne_zero hr_ne))⁻¹ := by
            rw [hP]
      _ = matE12 ((r⁻¹) ^ 2 * t) := matD_conj_matE12 r⁻¹ (inv_ne_zero hr_ne) t
      _ = matE12 (-1) := by
            congr 1
            have ht_eq : t = -r ^ 2 := by linarith
            rw [ht_eq]
            field_simp
  · obtain ⟨r, hr⟩ := hEuc t (le_of_lt hpos)
    have hr_ne : r ≠ 0 := by rintro rfl; simp at hr; exact ht_ne hr.symm
    refine ⟨pslMk (matD r⁻¹ (inv_ne_zero hr_ne) * P), 1, Or.inl rfl, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    calc (matD r⁻¹ (inv_ne_zero hr_ne) * P) * A * (matD r⁻¹ (inv_ne_zero hr_ne) * P)⁻¹
        = matD r⁻¹ (inv_ne_zero hr_ne) * (P * A * P⁻¹) * (matD r⁻¹ (inv_ne_zero hr_ne))⁻¹ := by
            group
      _ = matD r⁻¹ (inv_ne_zero hr_ne) * matE12 t * (matD r⁻¹ (inv_ne_zero hr_ne))⁻¹ := by
            rw [hP]
      _ = matE12 ((r⁻¹) ^ 2 * t) := matD_conj_matE12 r⁻¹ (inv_ne_zero hr_ne) t
      _ = matE12 1 := by
            congr 1
            rw [← hr]
            field_simp

/-- Centralizer of `pslMk (matE12 ε)` (`ε ≠ 0`) is `{pslMk (matE12 t) | t ∈ F}`. -/
lemma commute_pslMk_matE12_iff {F : Type u} [Field F] [CharZero F]
    {ε : F} (hε : ε ≠ 0) (g : PSL2 F) :
    g * pslMk (matE12 ε) = pslMk (matE12 ε) * g ↔ ∃ t : F, g = pslMk (matE12 t) := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F)) g
  change pslMk M * pslMk (matE12 ε) = pslMk (matE12 ε) * pslMk M ↔
    ∃ t : F, pslMk M = pslMk (matE12 t)
  constructor
  · intro hcomm
    rw [← map_mul, ← map_mul, pslMk_eq_iff] at hcomm
    rcases hcomm with h1 | h2
    · have hc : sl2Val M 1 0 = 0 := by
        have h00 := congrArg (fun X : SL2 F => sl2Val X 0 0) h1
        simp only [sl2_mul_entry, matE12_val, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00
        have hmul : ε * sl2Val M 1 0 = 0 := by linear_combination -h00
        exact (mul_eq_zero.mp hmul).resolve_left hε
      have had : sl2Val M 0 0 = sl2Val M 1 1 := by
        have h01 := congrArg (fun X : SL2 F => sl2Val X 0 1) h1
        simp only [sl2_mul_entry, matE12_val, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01
        have hmul : ε * (sl2Val M 0 0 - sl2Val M 1 1) = 0 := by linear_combination h01
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hε)
      have hd := sl2_det_eq M
      rw [hc, mul_zero, sub_zero, ← had] at hd
      have ha2 : (sl2Val M 0 0 - 1) * (sl2Val M 0 0 + 1) = 0 := by linear_combination hd
      rcases mul_eq_zero.mp ha2 with ha1 | ham1
      · refine ⟨sl2Val M 0 1, congrArg pslMk ?_⟩
        have ha : sl2Val M 0 0 = 1 := sub_eq_zero.mp ha1
        apply sl2_ext <;> simp [matE12_val, ha, ← had, hc]
      · refine ⟨-sl2Val M 0 1, (pslMk_eq_iff _ _).mpr (Or.inr ?_)⟩
        have ha : sl2Val M 0 0 = -1 := eq_neg_of_add_eq_zero_left ham1
        apply sl2_ext <;> simp [sl2_mul_entry, matE12_val, matNegI_val, ha, ← had, hc]
    · exfalso
      have hc : sl2Val M 1 0 = 0 := by
        have h10 := congrArg (fun X : SL2 F => sl2Val X 1 0) h2
        simp only [sl2_mul_entry, matE12_val, matNegI_val, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10
        have h2c : (2 : F) * sl2Val M 1 0 = 0 := by linear_combination h10
        exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
      have ha : sl2Val M 0 0 = 0 := by
        have h00 := congrArg (fun X : SL2 F => sl2Val X 0 0) h2
        simp only [sl2_mul_entry, matE12_val, matNegI_val, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc] at h00
        have h2a : (2 : F) * sl2Val M 0 0 = 0 := by linear_combination h00
        exact (mul_eq_zero.mp h2a).resolve_left two_ne_zero
      have hd := sl2_det_eq M
      rw [ha, hc] at hd
      simp at hd
  · rintro ⟨t, ht⟩
    rw [ht, ← map_mul, ← map_mul, matE12_mul, matE12_mul, add_comm]

/-- Any `M : SL2 F` normalizing `{pslMk (matE12 t)}` acts on it by scaling by a square `a^2`. -/
lemma conj_matE12_of_normalizes {F : Type u} [Field F]
    {M : SL2 F} {s : F} (h : pslMk (M * matE12 1 * M⁻¹) = pslMk (matE12 s)) :
    ∃ a : F, a ≠ 0 ∧ ∀ u : F, M * matE12 u * M⁻¹ = matE12 (a ^ 2 * u) := by
  have hc : sl2Val M 1 0 = 0 := by
    have h10_lhs : sl2Val (M * matE12 1 * M⁻¹) 1 0 = -(sl2Val M 1 0) ^ 2 := by
      simp only [sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_10, matE12_val,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [pslMk_eq_iff] at h
    rcases h with h1 | h2
    · have h10 := congrArg (fun X : SL2 F => sl2Val X 1 0) h1
      rw [h10_lhs] at h10
      simp only [matE12_val, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10
      exact sq_eq_zero_iff.mp (neg_eq_zero.mp h10)
    · have h10 := congrArg (fun X : SL2 F => sl2Val X 1 0) h2
      rw [h10_lhs] at h10
      simp only [sl2_mul_entry, matE12_val, matNegI_val, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10
      have hsq : (sl2Val M 1 0) ^ 2 = 0 := by linear_combination -h10
      exact sq_eq_zero_iff.mp hsq
  have hd := sl2_det_eq M
  rw [hc, mul_zero, sub_zero] at hd
  have ha : sl2Val M 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
  refine ⟨sl2Val M 0 0, ha, fun u => ?_⟩
  apply sl2_ext <;>
    simp only [sl2_mul_entry, sl2_inv_entry_00, sl2_inv_entry_01, sl2_inv_entry_10,
      sl2_inv_entry_11, matE12_val, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc] <;>
    first | linear_combination hd | linear_combination -hd | ring

/-- Main theorem of Module C: an isomorphism `PSL(2, F₁) ≃* PSL(2, F₂)` between Euclidean
ordered fields induces a ring isomorphism `F₁ ≃+* F₂`. -/
lemma ringEquiv_of_psl2_iso
    {F₁ F₂ : Type u} [Field F₁] [LinearOrder F₁] [IsStrictOrderedRing F₁]
    [Field F₂] [LinearOrder F₂] [IsStrictOrderedRing F₂]
    (hEuc₁ : ∀ x : F₁, 0 ≤ x → ∃ y : F₁, y ^ 2 = x)
    (hEuc₂ : ∀ x : F₂, 0 ≤ x → ∃ y : F₂, y ^ 2 = x)
    (φ : PSL2 F₁ ≃* PSL2 F₂) : Nonempty (F₁ ≃+* F₂) := by
  have huni : IsUnipotent (φ (pslMk (matE12 (1 : F₁)))) :=
    isUnipotent_map φ isUnipotent_matE12_one
  obtain ⟨h, ε, hε_pm, hh⟩ := exists_conj_eq_matE12_pm_one hEuc₂ huni
  have hε_ne : ε ≠ 0 := by rcases hε_pm with rfl | rfl <;> norm_num
  have hε_sq : ε * ε = 1 := by rcases hε_pm with rfl | rfl <;> norm_num
  let ψ : PSL2 F₁ ≃* PSL2 F₂ := φ.trans (MulAut.conj h)
  have hψ1 : ψ (pslMk (matE12 (1 : F₁))) = pslMk (matE12 ε) := by
    simpa [ψ, MulAut.conj_apply] using hh
  -- `ψ` restricts to a bijection between the unipotent subgroups `U₁` and `U₂`
  have hψ_mem : ∀ t : F₁, ∃ u : F₂, ψ (pslMk (matE12 t)) = pslMk (matE12 u) := by
    intro t
    rw [← commute_pslMk_matE12_iff hε_ne]
    rw [← hψ1, ← map_mul, ← map_mul]
    rw [← map_mul, ← map_mul, matE12_mul, matE12_mul, add_comm]
  have hψ'_mem : ∀ u : F₂, ∃ t : F₁, ψ.symm (pslMk (matE12 u)) = pslMk (matE12 t) := by
    intro u
    rw [← commute_pslMk_matE12_iff (one_ne_zero : (1 : F₁) ≠ 0)]
    have hψ'ε : ψ.symm (pslMk (matE12 ε)) = pslMk (matE12 1) := by
      rw [← hψ1, ψ.symm_apply_apply]
    rw [← hψ'ε, ← map_mul, ← map_mul]
    rw [← map_mul, ← map_mul, matE12_mul, matE12_mul, add_comm]
  let f : F₁ → F₂ := fun t => (hψ_mem t).choose
  let f' : F₂ → F₁ := fun u => (hψ'_mem u).choose
  have hf_spec : ∀ t : F₁, ψ (pslMk (matE12 t)) = pslMk (matE12 (f t)) :=
    fun t => (hψ_mem t).choose_spec
  have hf'_spec : ∀ u : F₂, ψ.symm (pslMk (matE12 u)) = pslMk (matE12 (f' u)) :=
    fun u => (hψ'_mem u).choose_spec
  have hf_one : f 1 = ε := pslMk_matE12_injective (by dsimp only; rw [← hf_spec 1, hψ1])
  have hf_add : ∀ s t : F₁, f (s + t) = f s + f t := by
    intro s t
    apply pslMk_matE12_injective
    dsimp only
    rw [← matE12_mul, map_mul, ← hf_spec s, ← hf_spec t, ← map_mul, ← map_mul, matE12_mul, hf_spec]
  have hf_left : ∀ t : F₁, f' (f t) = t := by
    intro t
    apply pslMk_matE12_injective
    dsimp only
    rw [← hf'_spec (f t), ← hf_spec t, ψ.symm_apply_apply]
  have hf_right : ∀ u : F₂, f (f' u) = u := by
    intro u
    apply pslMk_matE12_injective
    dsimp only
    rw [← hf_spec (f' u), ← hf'_spec u, ψ.apply_symm_apply]
  let g : F₁ → F₂ := fun t => ε * f t
  let g' : F₂ → F₁ := fun u => f' (ε * u)
  have hg_add : ∀ s t : F₁, g (s + t) = g s + g t := by
    intro s t; dsimp [g]; rw [hf_add, mul_add]
  have hg_zero : g 0 = 0 := by
    have h := hg_add 0 0
    rw [add_zero] at h
    linear_combination -h
  have hg_neg : ∀ t : F₁, g (-t) = -g t := by
    intro t
    have h := hg_add t (-t)
    rw [add_neg_cancel, hg_zero] at h
    linear_combination -h
  have hg_one : g 1 = 1 := by
    dsimp [g]; rw [hf_one, hε_sq]
  have hg_mul_pos : ∀ s : F₁, 0 < s → ∀ t : F₁, g (s * t) = g s * g t := by
    intro s hs
    obtain ⟨a, ha_sq⟩ := hEuc₁ s (le_of_lt hs)
    have ha_ne : a ≠ 0 := by rintro rfl; simp at ha_sq; exact (ne_of_gt hs) ha_sq.symm
    obtain ⟨M, hM⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F₂)) (ψ (pslMk (matD a ha_ne)))
    change pslMk M = ψ (pslMk (matD a ha_ne)) at hM
    have hM_conj : ∀ t : F₁, pslMk (M * matE12 (f t) * M⁻¹) = pslMk (matE12 (f (s * t))) := by
      intro t
      rw [map_mul, map_mul, map_inv, hM, ← hf_spec t, ← hf_spec (s * t),
        ← map_inv, ← map_mul, ← map_mul]
      congr 1
      rw [← map_inv, ← map_mul, ← map_mul, matD_conj_matE12, ha_sq]
    have hM_norm : ∃ u : F₂, pslMk (M * matE12 1 * M⁻¹) = pslMk (matE12 u) := by
      rcases hε_pm with rfl | rfl
      · refine ⟨f s, ?_⟩
        have h1 := hM_conj 1
        rwa [hf_one, mul_one] at h1
      · refine ⟨-f s, ?_⟩
        have h1 := hM_conj 1
        rw [hf_one, mul_one] at h1
        have h2 : pslMk (M * matE12 (-1) * M⁻¹)⁻¹ = pslMk (matE12 (f s))⁻¹ := by
          rw [map_inv, map_inv, h1]
        have h3 : (M * matE12 (-1) * M⁻¹)⁻¹ = M * matE12 1 * M⁻¹ := by
          have : (matE12 (-1 : F₂))⁻¹ = matE12 1 := by rw [matE12_inv, neg_neg]
          calc (M * matE12 (-1) * M⁻¹)⁻¹ = M * (matE12 (-1))⁻¹ * M⁻¹ := by group
            _ = M * matE12 1 * M⁻¹ := by rw [this]
        rw [h3, matE12_inv] at h2
        exact h2
    obtain ⟨u0, hu0⟩ := hM_norm
    obtain ⟨a', _, ha'⟩ := conj_matE12_of_normalizes hu0
    have hscale : ∀ t : F₁, g (s * t) = (a') ^ 2 * g t := by
      intro t
      have h1 := hM_conj t
      rw [ha' (f t)] at h1
      have h2 : (a') ^ 2 * f t = f (s * t) := pslMk_matE12_injective h1
      dsimp [g]
      rw [← h2]
      ring
    have hgs : g s = (a') ^ 2 := by
      have h1 := hscale 1
      rwa [mul_one, hg_one, mul_one] at h1
    intro t
    rw [hscale t, hgs]
  have hg_mul : ∀ s t : F₁, g (s * t) = g s * g t := by
    intro s t
    rcases lt_trichotomy s 0 with hneg | rfl | hpos
    · have h1 := hg_mul_pos (-s) (neg_pos.mpr hneg) t
      rw [neg_mul, hg_neg, hg_neg] at h1
      linear_combination -h1
    · rw [zero_mul, hg_zero, zero_mul]
    · exact hg_mul_pos s hpos t
  exact ⟨{
    toFun := g
    invFun := g'
    left_inv := fun t => by dsimp [g, g']; rw [← mul_assoc, hε_sq, one_mul, hf_left]
    right_inv := fun u => by dsimp [g, g']; rw [hf_right, ← mul_assoc, hε_sq, one_mul]
    map_mul' := hg_mul
    map_add' := hg_add }⟩

end FieldRecovery

lemma castEquiv_rfl {A : SmallGroup.{u}} :
    SmallGroup.castEquiv (rfl : A = A) = MulEquiv.refl A.carrier := rfl

lemma castEquiv_self {A : SmallGroup.{u}} (h : A = A) (a : A.carrier) :
    SmallGroup.castEquiv h a = a := rfl

lemma castEquiv_apply_comp {A B C : SmallGroup.{u}} (h₁ : A = B) (h₂ : B = C) (x : A.carrier) :
    SmallGroup.castEquiv h₂ (SmallGroup.castEquiv h₁ x) = SmallGroup.castEquiv (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma castEquiv_injective {A B : SmallGroup.{u}} (h : A = B) :
    Function.Injective (SmallGroup.castEquiv h) :=
  (SmallGroup.castEquiv h).injective

lemma monoidHom_heq_of_cast {A₁ A₂ B₁ B₂ : SmallGroup.{u}} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (f : A₁.carrier →* B₁.carrier) (g : A₂.carrier →* B₂.carrier)
    (h : ∀ a, SmallGroup.castEquiv hB (f a) = g (SmallGroup.castEquiv hA a)) :
    HEq f g := by
  subst hA; subst hB
  exact heq_of_eq (MonoidHom.ext h)

lemma comp_heq_cast {A₁ A₂ B₁ B₂ : SmallGroup.{u}} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (m₁ : A₁.carrier →* B₁.carrier) (m₂ : A₂.carrier →* B₂.carrier)
    (hm : HEq m₁ m₂) (a : A₁.carrier) :
    SmallGroup.castEquiv hB (m₁ a) = m₂ (SmallGroup.castEquiv hA a) := by
  subst hA; subst hB; cases eq_of_heq hm; rfl

lemma directedGrpSys_ext {o : Ordinal.{u}} {S₁ S₂ : DirectedGrpSys o}
    (hobj : ∀ x, S₁.obj x = S₂.obj x)
    (hmap : ∀ {x y : Set.Iio o} (hxy : x ≤ y), HEq (S₁.map hxy) (S₂.map hxy)) :
    S₁ = S₂ := by
  cases S₁ with | mk o₁ m₁ i₁ c₁ =>
  cases S₂ with | mk o₂ m₂ i₂ c₂ =>
  have ho : o₁ = o₂ := funext hobj
  subst ho
  congr 1
  funext x y hxy
  exact eq_of_heq (hmap hxy)

lemma directedGrpSys_map_cast {o : Ordinal.{u}} (S : DirectedGrpSys o)
    {x x' y y' : Set.Iio o} (hx : x = x') (hy : y = y') (hxy : x ≤ y) (hxy' : x' ≤ y')
    (a : (S.obj x).carrier) :
    SmallGroup.castEquiv (congrArg S.obj hy) (S.map hxy a) =
      S.map hxy' (SmallGroup.castEquiv (congrArg S.obj hx) a) := by
  subst hx; subst hy; rfl

lemma map_heq_of_eq {G : SmallGroup.{u}} {α : Ordinal.{u}} {T₁ T₂ : AutTowerUpTo G α}
    (h : T₁ = T₂) {x y : Set.Iic α} (hxy : x ≤ y) : HEq (T₁.map hxy) (T₂.map hxy) := by
  subst h; rfl

lemma map_succ_transport {A₁ A₂ B₁ B₂ : SmallGroup.{u}} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (hA1 : B₁ = ⟨MulAut A₁.carrier⟩) (hA2 : B₂ = ⟨MulAut A₂.carrier⟩)
    (m₁ : A₁.carrier →* B₁.carrier) (m₂ : A₂.carrier →* B₂.carrier) (hm : HEq m₁ m₂)
    (h : (SmallGroup.castEquiv hA2).toMonoidHom.comp m₂ = MulAut.conj) :
    (SmallGroup.castEquiv hA1).toMonoidHom.comp m₁ = MulAut.conj := by
  subst hA; subst hB; cases eq_of_heq hm; exact h

lemma limitMap_eq_of_sys_eq {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    {S₁ S₂ : DirectedGrpSys o} (hS : S₁ = S₂)
    {A : SmallGroup.{u}}
    (hL1 : A = limitGroup o ho S₁) (hL2 : A = limitGroup o ho S₂)
    (x : Set.Iio o)
    (m₁ : (S₁.obj x).carrier →* A.carrier) (m₂ : (S₂.obj x).carrier →* A.carrier)
    (hm1 : (SmallGroup.castEquiv hL1).toMonoidHom.comp m₁ = limitMap o ho S₁ x)
    (hm2 : (SmallGroup.castEquiv hL2).toMonoidHom.comp m₂ = limitMap o ho S₂ x) :
    HEq m₁ m₂ := by
  subst hS
  apply heq_of_eq
  ext a
  exact castEquiv_injective hL1 ((DFunLike.congr_fun hm1 a).trans (DFunLike.congr_fun hm2 a).symm)

lemma map_limit_transport {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    {S₁ S₂ : DirectedGrpSys o} (hS : S₁ = S₂)
    {A₁ A₂ : SmallGroup.{u}} (hA : A₁ = A₂)
    (hL1 : A₁ = limitGroup o ho S₁) (hL2 : A₂ = limitGroup o ho S₂)
    (x : Set.Iio o)
    (m₁ : (S₁.obj x).carrier →* A₁.carrier) (m₂ : (S₂.obj x).carrier →* A₂.carrier)
    (hm : HEq m₁ m₂)
    (h : (SmallGroup.castEquiv hL2).toMonoidHom.comp m₂ = limitMap o ho S₂ x) :
    (SmallGroup.castEquiv hL1).toMonoidHom.comp m₁ = limitMap o ho S₁ x := by
  subst hS; subst hA; cases eq_of_heq hm; exact h

lemma limitMap_comp {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) (S : DirectedGrpSys o)
    {x y : Set.Iio o} (hxy : x ≤ y) :
    (limitMap o ho S y).comp (S.map hxy) = limitMap o ho S x := by
  have : Nonempty o.ToType := ⟨Ordinal.ToType.mk ⟨0, ho.bot_lt⟩⟩
  ext a
  change @Quotient.mk' _ (DirectLimit.setoid (fun i j h => limitSysMap o S i j h))
      ⟨Ordinal.ToType.mk y, toLimitCarrier o S y (S.map hxy a)⟩ =
    @Quotient.mk' _ (DirectLimit.setoid (fun i j h => limitSysMap o S i j h))
      ⟨Ordinal.ToType.mk x, toLimitCarrier o S x a⟩
  have hle : Ordinal.ToType.mk x ≤ Ordinal.ToType.mk y := Ordinal.ToType.mk.monotone hxy
  have hstep : toLimitCarrier o S y (S.map hxy a) =
      limitSysMap o S (Ordinal.ToType.mk x) (Ordinal.ToType.mk y) hle (toLimitCarrier o S x a) :=
    directedGrpSys_map_cast S (Ordinal.ToType.mk.symm_apply_apply x).symm
      (Ordinal.ToType.mk.symm_apply_apply y).symm hxy (Ordinal.ToType.mk.symm.monotone hle) a
  rw [hstep]
  exact DirectLimit.mk_apply (Ordinal.ToType.mk x) (Ordinal.ToType.mk y)
    (toLimitCarrier o S x a) hle

/-- Restrict a partial tower `AutTowerUpTo G α` to any `β ≤ α`. -/
def restrictTower {G : SmallGroup.{u}} {α β : Ordinal.{u}}
    (T : AutTowerUpTo G α) (hβα : β ≤ α) : AutTowerUpTo G β where
  obj x := T.obj ⟨x.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp x.2).trans hβα)⟩
  map hij := T.map hij
  map_id x := T.map_id ⟨x.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp x.2).trans hβα)⟩
  map_comp h₁ h₂ := T.map_comp h₁ h₂
  obj_zero := T.obj_zero
  obj_succ γ h := T.obj_succ γ (h.trans hβα)
  map_succ γ h := T.map_succ γ (h.trans hβα)
  obj_limit o ho h := T.obj_limit o ho (h.trans hβα)
  map_limit o ho h x := T.map_limit o ho (h.trans hβα) x

/-- Every partial automorphism tower `AutTowerUpTo G α` is unique. -/
lemma autTowerUpTo_subsingleton (G : SmallGroup.{u}) (α : Ordinal.{u}) :
    Subsingleton (AutTowerUpTo G α) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    constructor
    intro T₁ T₂
    have hobj : T₁.obj = T₂.obj := by
      funext ⟨x, hx⟩
      have hx0 : x = 0 := le_antisymm (Set.mem_Iic.mp hx) bot_le
      subst hx0
      exact T₁.obj_zero.trans T₂.obj_zero.symm
    cases T₁ with | mk obj₁ map₁ map_id₁ map_comp₁ obj_zero₁ obj_succ₁ map_succ₁ obj_limit₁ map_limit₁ =>
    cases T₂ with | mk obj₂ map₂ map_id₂ map_comp₂ obj_zero₂ obj_succ₂ map_succ₂ obj_limit₂ map_limit₂ =>
    dsimp only at hobj
    subst hobj
    congr 1
    funext ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hx0 : x = 0 := le_antisymm (Set.mem_Iic.mp hx) bot_le
    have hy0 : y = 0 := le_antisymm (Set.mem_Iic.mp hy) bot_le
    subst hx0; subst hy0
    exact (map_id₁ ⟨0, hx⟩).trans (map_id₂ ⟨0, hx⟩).symm
  | add_one β ih =>
    rw [← Order.succ_eq_add_one]
    constructor
    intro T₁ T₂
    have hres : restrictTower T₁ (Order.le_succ β) = restrictTower T₂ (Order.le_succ β) :=
      @Subsingleton.elim _ ih _ _
    have hobj_le : ∀ (x : Ordinal.{u}) (hx : x ≤ β),
        T₁.obj ⟨x, Set.mem_Iic.mpr (hx.trans (Order.le_succ β))⟩ =
        T₂.obj ⟨x, Set.mem_Iic.mpr (hx.trans (Order.le_succ β))⟩ :=
      fun x hx => congrFun (congrArg AutTowerUpTo.obj hres) ⟨x, Set.mem_Iic.mpr hx⟩
    have hobj : T₁.obj = T₂.obj := by
      funext ⟨x, hx⟩
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hlt | rfl
      · exact hobj_le x (Order.le_of_lt_succ hlt)
      · rw [T₁.obj_succ β le_rfl, T₂.obj_succ β le_rfl, hobj_le β le_rfl]
    have hmap_le : ∀ {x y : Set.Iic β} (hxy : x ≤ y),
        HEq (T₁.map (x := ⟨x.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp x.2).trans (Order.le_succ β))⟩)
                    (y := ⟨y.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp y.2).trans (Order.le_succ β))⟩) hxy)
            (T₂.map (x := ⟨x.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp x.2).trans (Order.le_succ β))⟩)
                    (y := ⟨y.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp y.2).trans (Order.le_succ β))⟩) hxy) :=
      fun {x y} hxy => map_heq_of_eq hres hxy
    cases T₁ with | mk obj₁ map₁ map_id₁ map_comp₁ obj_zero₁ obj_succ₁ map_succ₁ obj_limit₁ map_limit₁ =>
    cases T₂ with | mk obj₂ map₂ map_id₂ map_comp₂ obj_zero₂ obj_succ₂ map_succ₂ obj_limit₂ map_limit₂ =>
    dsimp only at hobj hmap_le
    subst hobj
    congr 1
    funext ⟨x, hx⟩ ⟨y, hy⟩ hxy
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hy) with hylt | rfl
    · have hy' : y ≤ β := Order.le_of_lt_succ hylt
      have hx' : x ≤ β := (show x ≤ y from hxy).trans hy'
      exact eq_of_heq (hmap_le (x := ⟨x, Set.mem_Iic.mpr hx'⟩) (y := ⟨y, Set.mem_Iic.mpr hy'⟩) hxy)
    · rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hxlt | rfl
      · have hx' : x ≤ β := Order.le_of_lt_succ hxlt
        have hstep : map₁ (x := ⟨β, Set.mem_Iic.mpr (Order.le_succ β)⟩)
              (y := ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩) (Order.le_succ β) =
            map₂ (x := ⟨β, Set.mem_Iic.mpr (Order.le_succ β)⟩)
              (y := ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩) (Order.le_succ β) := by
          ext a
          apply castEquiv_injective (obj_succ₁ β le_rfl)
          have hm1 := DFunLike.congr_fun (map_succ₁ β le_rfl) a
          have hm2 := DFunLike.congr_fun (map_succ₂ β le_rfl) a
          exact hm1.trans hm2.symm
        have hcomp1 := map_comp₁ (x := ⟨x, hx⟩) (y := ⟨β, Set.mem_Iic.mpr (Order.le_succ β)⟩)
          (z := ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩) hx' (Order.le_succ β)
        have hcomp2 := map_comp₂ (x := ⟨x, hx⟩) (y := ⟨β, Set.mem_Iic.mpr (Order.le_succ β)⟩)
          (z := ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩) hx' (Order.le_succ β)
        have hprev : map₁ (x := ⟨x, hx⟩) (y := ⟨β, Set.mem_Iic.mpr (Order.le_succ β)⟩) hx' =
            map₂ (x := ⟨x, hx⟩) (y := ⟨β, Set.mem_Iic.mpr (Order.le_succ β)⟩) hx' :=
          eq_of_heq (hmap_le (x := ⟨x, Set.mem_Iic.mpr hx'⟩) (y := ⟨β, Set.mem_Iic.mpr le_rfl⟩) hx')
        rw [hcomp1, hcomp2, hstep, hprev]
      · exact (map_id₁ ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩).trans
          (map_id₂ ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩).symm
  | limit o ho ih =>
    constructor
    intro T₁ T₂
    have hres : ∀ (γ : Ordinal.{u}) (hγ : γ < o),
        restrictTower T₁ (le_of_lt hγ) = restrictTower T₂ (le_of_lt hγ) :=
      fun γ hγ => @Subsingleton.elim _ (ih γ hγ) _ _
    have hobj_lt : ∀ (x : Ordinal.{u}) (hx : x < o),
        T₁.obj ⟨x, Set.mem_Iic.mpr (le_of_lt hx)⟩ = T₂.obj ⟨x, Set.mem_Iic.mpr (le_of_lt hx)⟩ :=
      fun x hx => congrFun (congrArg AutTowerUpTo.obj (hres x hx)) ⟨x, Set.mem_Iic.mpr le_rfl⟩
    have hmap_lt : ∀ {x y : Set.Iio o} (hxy : x ≤ y),
        HEq (T₁.map (x := ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩)
                    (y := ⟨y.1, Set.mem_Iic.mpr (le_of_lt y.2)⟩) hxy)
            (T₂.map (x := ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩)
                    (y := ⟨y.1, Set.mem_Iic.mpr (le_of_lt y.2)⟩) hxy) := fun {x y} hxy =>
      map_heq_of_eq (hres y.1 y.2) (x := ⟨x.1, Set.mem_Iic.mpr hxy⟩)
        (y := ⟨y.1, Set.mem_Iic.mpr le_rfl⟩) hxy
    have hSys :
        ({ obj := fun x : Set.Iio o => T₁.obj ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩
           map := fun hij => T₁.map hij
           map_id := fun x => T₁.map_id ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩
           map_comp := fun h₁ h₂ => T₁.map_comp h₁ h₂ } : DirectedGrpSys o) =
        { obj := fun x : Set.Iio o => T₂.obj ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩
          map := fun hij => T₂.map hij
          map_id := fun x => T₂.map_id ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩
          map_comp := fun h₁ h₂ => T₂.map_comp h₁ h₂ } :=
      directedGrpSys_ext (fun x => hobj_lt x.1 x.2) (fun hxy => hmap_lt hxy)
    have hobj : T₁.obj = T₂.obj := by
      funext ⟨x, hx⟩
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hlt | heq
      · exact hobj_lt x hlt
      · subst x
        rw [T₁.obj_limit o ho le_rfl, T₂.obj_limit o ho le_rfl, hSys]
    cases T₁ with | mk obj₁ map₁ map_id₁ map_comp₁ obj_zero₁ obj_succ₁ map_succ₁ obj_limit₁ map_limit₁ =>
    cases T₂ with | mk obj₂ map₂ map_id₂ map_comp₂ obj_zero₂ obj_succ₂ map_succ₂ obj_limit₂ map_limit₂ =>
    dsimp only at hobj hmap_lt hSys
    subst hobj
    congr 1
    funext ⟨x, hx⟩ ⟨y, hy⟩ hxy
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hy) with hylt | hyo
    · have hxlt : x < o := lt_of_le_of_lt hxy hylt
      exact eq_of_heq (hmap_lt (x := ⟨x, hxlt⟩) (y := ⟨y, hylt⟩) hxy)
    · subst y
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hxlt | hxo
      · exact eq_of_heq (limitMap_eq_of_sys_eq ho hSys (obj_limit₁ o ho le_rfl)
          (obj_limit₂ o ho le_rfl) ⟨x, hxlt⟩ _ _ (map_limit₁ o ho le_rfl ⟨x, hxlt⟩)
          (map_limit₂ o ho le_rfl ⟨x, hxlt⟩))
      · subst x
        exact (map_id₁ ⟨o, Set.mem_Iic.mpr le_rfl⟩).trans
          (map_id₂ ⟨o, Set.mem_Iic.mpr le_rfl⟩).symm

/-- Existence of the partial automorphism tower `AutTowerUpTo G α` for every ordinal `α`. -/
lemma autTowerUpTo_nonempty (G : SmallGroup.{u}) (α : Ordinal.{u}) :
    Nonempty (AutTowerUpTo G α) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    refine ⟨{
      obj := fun _ => G
      map := fun _ => MonoidHom.id G.carrier
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      obj_zero := rfl
      obj_succ := fun β h => absurd (lt_of_lt_of_le (Order.lt_succ β) h) (not_lt_of_ge bot_le)
      map_succ := fun β h => absurd (lt_of_lt_of_le (Order.lt_succ β) h) (not_lt_of_ge bot_le)
      obj_limit := fun o ho h => absurd (lt_of_lt_of_le ho.bot_lt h) (lt_irrefl 0)
      map_limit := fun o ho h => absurd (lt_of_lt_of_le ho.bot_lt h) (lt_irrefl 0) }⟩
  | add_one β ih =>
    rw [← Order.succ_eq_add_one]
    obtain ⟨T⟩ := ih
    let topGrp : SmallGroup.{u} := ⟨MulAut (T.obj ⟨β, Set.mem_Iic.mpr le_rfl⟩).carrier⟩
    let obj' : Set.Iic (Order.succ β) → SmallGroup.{u} := fun x =>
      if h : x.1 ≤ β then T.obj ⟨x.1, Set.mem_Iic.mpr h⟩ else topGrp
    have hobj_le : ∀ (x : Set.Iic (Order.succ β)) (hx : x.1 ≤ β),
        obj' x = T.obj ⟨x.1, Set.mem_Iic.mpr hx⟩ := fun x hx => dif_pos hx
    have hobj_top : obj' ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩ = topGrp :=
      dif_neg (not_le_of_gt (Order.lt_succ β))
    let map' : ∀ {x y : Set.Iic (Order.succ β)}, x ≤ y → (obj' x).carrier →* (obj' y).carrier :=
      fun {x y} hxy =>
        if hy : y.1 ≤ β then
          have hx : x.1 ≤ β := (show x.1 ≤ y.1 from hxy).trans hy
          ((SmallGroup.castEquiv (hobj_le y hy).symm).toMonoidHom.comp
            (T.map (x := ⟨x.1, Set.mem_Iic.mpr hx⟩) (y := ⟨y.1, Set.mem_Iic.mpr hy⟩) hxy)).comp
            (SmallGroup.castEquiv (hobj_le x hx)).toMonoidHom
        else if hx : x.1 ≤ β then
          have hyeq : y = ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩ :=
            Subtype.ext (le_antisymm (Set.mem_Iic.mp y.2) (Order.succ_le_of_lt (lt_of_not_ge hy)))
          have hytop : obj' y = topGrp := by rw [hyeq, hobj_top]
          ((SmallGroup.castEquiv hytop.symm).toMonoidHom.comp
            ((MulAut.conj (G := (T.obj ⟨β, Set.mem_Iic.mpr le_rfl⟩).carrier)).comp
              (T.map (x := ⟨x.1, Set.mem_Iic.mpr hx⟩) (y := ⟨β, Set.mem_Iic.mpr le_rfl⟩) hx))).comp
            (SmallGroup.castEquiv (hobj_le x hx)).toMonoidHom
        else
          have hxeq : x = y := Subtype.ext (le_antisymm hxy
            (le_trans (Set.mem_Iic.mp y.2) (Order.succ_le_of_lt (lt_of_not_ge hx))))
          (SmallGroup.castEquiv (congrArg obj' hxeq)).toMonoidHom
    have hmap_le_heq : ∀ {x y : Set.Iic (Order.succ β)} (hx : x.1 ≤ β) (hy : y.1 ≤ β) (hxy : x ≤ y),
        HEq (map' hxy)
            (T.map (x := ⟨x.1, Set.mem_Iic.mpr hx⟩) (y := ⟨y.1, Set.mem_Iic.mpr hy⟩) hxy) := by
      intro x y hx hy hxy
      apply monoidHom_heq_of_cast (hobj_le x hx) (hobj_le y hy)
      intro a
      dsimp only [map']
      rw [dif_pos hy]
      simp [castEquiv_apply_comp, castEquiv_self]
    have hmap_id' : ∀ x : Set.Iic (Order.succ β), map' (le_refl x) = MonoidHom.id _ := by
      intro x
      dsimp only [map']
      by_cases hx : x.1 ≤ β
      · rw [dif_pos hx, T.map_id]
        ext a
        simp [castEquiv_apply_comp, castEquiv_self]
      · rw [dif_neg hx, dif_neg hx]
        rfl
    have hmap_comp' : ∀ {x y z : Set.Iic (Order.succ β)} (h₁ : x ≤ y) (h₂ : y ≤ z),
        map' (h₁.trans h₂) = (map' h₂).comp (map' h₁) := by
      intro x y z h₁ h₂
      dsimp only [map']
      by_cases hz : z.1 ≤ β
      · have hy : y.1 ≤ β := (show y.1 ≤ z.1 from h₂).trans hz
        have hx : x.1 ≤ β := (show x.1 ≤ y.1 from h₁).trans hy
        simp only [dif_pos hz, dif_pos hy]
        ext a
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          castEquiv_apply_comp, castEquiv_self]
        have hc := DFunLike.congr_fun (T.map_comp (x := ⟨x.1, Set.mem_Iic.mpr hx⟩)
          (y := ⟨y.1, Set.mem_Iic.mpr hy⟩) (z := ⟨z.1, Set.mem_Iic.mpr hz⟩) h₁ h₂)
          (SmallGroup.castEquiv (hobj_le x hx) a)
        exact congrArg (SmallGroup.castEquiv (hobj_le z hz).symm) hc
      · simp only [dif_neg hz]
        by_cases hy : y.1 ≤ β
        · have hx : x.1 ≤ β := (show x.1 ≤ y.1 from h₁).trans hy
          simp only [dif_pos hx, dif_pos hy]
          ext a
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            castEquiv_apply_comp, castEquiv_self]
          have hc := DFunLike.congr_fun (T.map_comp (x := ⟨x.1, Set.mem_Iic.mpr hx⟩)
            (y := ⟨y.1, Set.mem_Iic.mpr hy⟩) (z := ⟨β, Set.mem_Iic.mpr le_rfl⟩) h₁ hy)
            (SmallGroup.castEquiv (hobj_le x hx) a)
          exact congrArg (fun u => SmallGroup.castEquiv (A := topGrp) _ (MulAut.conj u)) hc
        · simp only [dif_neg hy]
          have hyz : y = z := Subtype.ext (le_antisymm h₂
            (le_trans (Set.mem_Iic.mp z.2) (Order.succ_le_of_lt (lt_of_not_ge hy))))
          subst hyz
          by_cases hx : x.1 ≤ β
          · simp only [dif_pos hx]
            ext a; simp [castEquiv_self]
          · simp only [dif_neg hx]
            ext a; simp [castEquiv_self]
    refine ⟨{
      obj := obj'
      map := map'
      map_id := hmap_id'
      map_comp := hmap_comp'
      obj_zero := (hobj_le _ bot_le).trans T.obj_zero
      obj_succ := fun γ h => by
        by_cases hγ : Order.succ γ ≤ β
        · rw [hobj_le _ hγ, hobj_le _ ((Order.le_succ γ).trans hγ)]
          exact T.obj_succ γ hγ
        · have hγeq : γ = β :=
            le_antisymm (Order.le_of_succ_le_succ h) (Order.le_of_lt_succ (lt_of_not_ge hγ))
          subst hγeq
          rw [hobj_top, hobj_le _ le_rfl]
      map_succ := fun γ h => by
        by_cases hγ : Order.succ γ ≤ β
        · exact map_succ_transport (hobj_le _ ((Order.le_succ γ).trans hγ)) (hobj_le _ hγ)
            _ (T.obj_succ γ hγ) _ _
            (hmap_le_heq ((Order.le_succ γ).trans hγ) hγ (Order.le_succ γ))
            (T.map_succ γ hγ)
        · have hγeq : γ = β :=
            le_antisymm (Order.le_of_succ_le_succ h) (Order.le_of_lt_succ (lt_of_not_ge hγ))
          subst hγeq
          have hm : HEq
              (map' (x := ⟨γ, Set.mem_Iic.mpr (Order.le_succ γ)⟩)
                    (y := ⟨Order.succ γ, Set.mem_Iic.mpr le_rfl⟩) (Order.le_succ γ))
              (MulAut.conj (G := (T.obj ⟨γ, Set.mem_Iic.mpr le_rfl⟩).carrier)) := by
            apply monoidHom_heq_of_cast (hobj_le _ le_rfl) hobj_top
            intro a
            dsimp only [map']
            rw [dif_neg (not_le_of_gt (Order.lt_succ γ)), dif_pos le_rfl]
            simp [T.map_id, castEquiv_apply_comp, castEquiv_self]
          exact map_succ_transport (hobj_le _ le_rfl) hobj_top _ rfl _ _ hm rfl
      obj_limit := fun o ho h => by
        have ho_le : o ≤ β := by
          rcases lt_or_eq_of_le h with hlt | rfl
          · exact Order.le_of_lt_succ hlt
          · exact absurd ho.isSuccPrelimit (Order.not_isSuccPrelimit_succ β)
        have hSys :
            ({ obj := fun x : Set.Iio o => obj' ⟨x.1, Set.mem_Iic.mpr (le_of_lt (lt_of_lt_of_le x.2 h))⟩
               map := fun hij => map' hij
               map_id := fun x => hmap_id' _
               map_comp := fun h₁ h₂ => hmap_comp' h₁ h₂ } : DirectedGrpSys o) =
            { obj := fun x : Set.Iio o => T.obj ⟨x.1, Set.mem_Iic.mpr (le_of_lt (lt_of_lt_of_le x.2 ho_le))⟩
              map := fun hij => T.map hij
              map_id := fun x => T.map_id _
              map_comp := fun h₁ h₂ => T.map_comp h₁ h₂ } :=
          directedGrpSys_ext
            (fun x => hobj_le _ (le_of_lt (lt_of_lt_of_le x.2 ho_le)))
            (fun {x y} hxy => hmap_le_heq (le_of_lt (lt_of_lt_of_le x.2 ho_le))
              (le_of_lt (lt_of_lt_of_le y.2 ho_le)) hxy)
        rw [hobj_le _ ho_le, hSys]
        exact T.obj_limit o ho ho_le
      map_limit := fun o ho h x => by
        have ho_le : o ≤ β := by
          rcases lt_or_eq_of_le h with hlt | rfl
          · exact Order.le_of_lt_succ hlt
          · exact absurd ho.isSuccPrelimit (Order.not_isSuccPrelimit_succ β)
        have hSys :
            ({ obj := fun z : Set.Iio o => obj' ⟨z.1, Set.mem_Iic.mpr (le_of_lt (lt_of_lt_of_le z.2 h))⟩
               map := fun hij => map' hij
               map_id := fun z => hmap_id' _
               map_comp := fun h₁ h₂ => hmap_comp' h₁ h₂ } : DirectedGrpSys o) =
            { obj := fun z : Set.Iio o => T.obj ⟨z.1, Set.mem_Iic.mpr (le_of_lt (lt_of_lt_of_le z.2 ho_le))⟩
              map := fun hij => T.map hij
              map_id := fun z => T.map_id _
              map_comp := fun h₁ h₂ => T.map_comp h₁ h₂ } :=
          directedGrpSys_ext
            (fun z => hobj_le _ (le_of_lt (lt_of_lt_of_le z.2 ho_le)))
            (fun {x₁ y₁} hxy => hmap_le_heq (le_of_lt (lt_of_lt_of_le x₁.2 ho_le))
              (le_of_lt (lt_of_lt_of_le y₁.2 ho_le)) hxy)
        exact map_limit_transport ho hSys (hobj_le _ ho_le) _ (T.obj_limit o ho ho_le) x _ _
          (hmap_le_heq (le_of_lt (lt_of_lt_of_le x.2 ho_le)) ho_le (le_of_lt x.2))
          (T.map_limit o ho ho_le x) }⟩
  | limit o ho ih =>
    let T : ∀ γ : Set.Iio o, AutTowerUpTo G γ.1 := fun γ => (ih γ.1 γ.2).some
    have hcompat : ∀ {x y : Set.Iio o} (hxy : x ≤ y),
        restrictTower (T y) hxy = T x := fun {x y} hxy =>
      @Subsingleton.elim _ (autTowerUpTo_subsingleton G x.1) _ _
    have hobj_compat : ∀ {x y : Set.Iio o} (hxy : x ≤ y),
        (T x).obj ⟨x.1, Set.mem_Iic.mpr le_rfl⟩ = (T y).obj ⟨x.1, Set.mem_Iic.mpr hxy⟩ :=
      fun {x y} hxy =>
        (congrFun (congrArg AutTowerUpTo.obj (hcompat hxy)) ⟨x.1, Set.mem_Iic.mpr le_rfl⟩).symm
    let S : DirectedGrpSys o :=
      { obj := fun x => (T x).obj ⟨x.1, Set.mem_Iic.mpr le_rfl⟩
        map := fun {x y} hxy =>
          ((T y).map (x := ⟨x.1, Set.mem_Iic.mpr hxy⟩) (y := ⟨y.1, Set.mem_Iic.mpr le_rfl⟩) hxy).comp
            (SmallGroup.castEquiv (hobj_compat hxy)).toMonoidHom
        map_id := fun x => by
          ext a
          simp [(T x).map_id, castEquiv_self]
        map_comp := fun {x y z} h₁ h₂ => by
          have hcomp_z := (T z).map_comp
            (x := ⟨x.1, Set.mem_Iic.mpr (h₁.trans h₂)⟩)
            (y := ⟨y.1, Set.mem_Iic.mpr h₂⟩)
            (z := ⟨z.1, Set.mem_Iic.mpr le_rfl⟩) h₁ h₂
          have hmap_yz : HEq
              ((T y).map (x := ⟨x.1, Set.mem_Iic.mpr h₁⟩) (y := ⟨y.1, Set.mem_Iic.mpr le_rfl⟩) h₁)
              ((T z).map (x := ⟨x.1, Set.mem_Iic.mpr (h₁.trans h₂)⟩) (y := ⟨y.1, Set.mem_Iic.mpr h₂⟩) h₁) :=
            (map_heq_of_eq (hcompat h₂) (x := ⟨x.1, Set.mem_Iic.mpr h₁⟩)
              (y := ⟨y.1, Set.mem_Iic.mpr le_rfl⟩) h₁).symm
          have hox : (T y).obj ⟨x.1, Set.mem_Iic.mpr h₁⟩ =
              (T z).obj ⟨x.1, Set.mem_Iic.mpr (h₁.trans h₂)⟩ :=
            (congrFun (congrArg AutTowerUpTo.obj (hcompat h₂)) ⟨x.1, Set.mem_Iic.mpr h₁⟩).symm
          have hoy : (T y).obj ⟨y.1, Set.mem_Iic.mpr le_rfl⟩ =
              (T z).obj ⟨y.1, Set.mem_Iic.mpr h₂⟩ :=
            (congrFun (congrArg AutTowerUpTo.obj (hcompat h₂)) ⟨y.1, Set.mem_Iic.mpr le_rfl⟩).symm
          ext a
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hcomp_z]
          congr 1
          have hc := comp_heq_cast hox hoy _ _ hmap_yz (SmallGroup.castEquiv (hobj_compat h₁) a)
          rw [castEquiv_apply_comp] at hc
          exact hc.symm }
    let obj' : Set.Iic o → SmallGroup.{u} := fun x =>
      if h : x.1 < o then S.obj ⟨x.1, h⟩ else limitGroup o ho S
    have hobj_lt : ∀ (x : Set.Iic o) (hx : x.1 < o), obj' x = S.obj ⟨x.1, hx⟩ :=
      fun x hx => dif_pos hx
    have hobj_top : obj' ⟨o, Set.mem_Iic.mpr le_rfl⟩ = limitGroup o ho S := dif_neg (lt_irrefl o)
    let map' : ∀ {x y : Set.Iic o}, x ≤ y → (obj' x).carrier →* (obj' y).carrier :=
      fun {x y} hxy =>
        if hy : y.1 < o then
          have hx : x.1 < o := lt_of_le_of_lt hxy hy
          ((SmallGroup.castEquiv (hobj_lt y hy).symm).toMonoidHom.comp
            (S.map (x := ⟨x.1, hx⟩) (y := ⟨y.1, hy⟩) hxy)).comp
            (SmallGroup.castEquiv (hobj_lt x hx)).toMonoidHom
        else if hx : x.1 < o then
          have hyeq : y = ⟨o, Set.mem_Iic.mpr le_rfl⟩ :=
            Subtype.ext (le_antisymm (Set.mem_Iic.mp y.2) (le_of_not_gt hy))
          have hytop : obj' y = limitGroup o ho S := by rw [hyeq, hobj_top]
          ((SmallGroup.castEquiv hytop.symm).toMonoidHom.comp
            (limitMap o ho S ⟨x.1, hx⟩)).comp
            (SmallGroup.castEquiv (hobj_lt x hx)).toMonoidHom
        else
          have hxeq : x = y := Subtype.ext (le_antisymm hxy
            (le_trans (Set.mem_Iic.mp y.2) (le_of_not_gt hx)))
          (SmallGroup.castEquiv (congrArg obj' hxeq)).toMonoidHom
    have hmap_id' : ∀ x : Set.Iic o, map' (le_refl x) = MonoidHom.id _ := by
      intro x
      dsimp only [map']
      by_cases hx : x.1 < o
      · rw [dif_pos hx, S.map_id]
        ext a; simp [castEquiv_apply_comp, castEquiv_self]
      · rw [dif_neg hx, dif_neg hx]; rfl
    have hmap_comp' : ∀ {x y z : Set.Iic o} (h₁ : x ≤ y) (h₂ : y ≤ z),
        map' (h₁.trans h₂) = (map' h₂).comp (map' h₁) := by
      intro x y z h₁ h₂
      dsimp only [map']
      by_cases hz : z.1 < o
      · have hy : y.1 < o := lt_of_le_of_lt h₂ hz
        have hx : x.1 < o := lt_of_le_of_lt h₁ hy
        simp only [dif_pos hz, dif_pos hy]
        ext a
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          castEquiv_apply_comp, castEquiv_self]
        exact congrArg (SmallGroup.castEquiv _)
          (DFunLike.congr_fun (S.map_comp (x := ⟨x.1, hx⟩) (y := ⟨y.1, hy⟩)
            (z := ⟨z.1, hz⟩) h₁ h₂) _)
      · simp only [dif_neg hz]
        by_cases hy : y.1 < o
        · have hx : x.1 < o := lt_of_le_of_lt h₁ hy
          simp only [dif_pos hx, dif_pos hy]
          ext a
          simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            castEquiv_apply_comp, castEquiv_self]
          have hlm := DFunLike.congr_fun (limitMap_comp ho S (x := ⟨x.1, hx⟩) (y := ⟨y.1, hy⟩) h₁)
            (SmallGroup.castEquiv (hobj_lt x hx) a)
          exact congrArg (SmallGroup.castEquiv _) hlm.symm
        · simp only [dif_neg hy]
          have hyz : y = z := Subtype.ext (le_antisymm h₂
            (le_trans (Set.mem_Iic.mp z.2) (le_of_not_gt hy)))
          subst hyz
          by_cases hx : x.1 < o
          · simp only [dif_pos hx]
            ext a; simp [castEquiv_self]
          · simp only [dif_neg hx]
            ext a; simp [castEquiv_self]
    have hSys_eq :
        ({ obj := fun x : Set.Iio o => obj' ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩
           map := fun hij => map' hij
           map_id := fun x => hmap_id' _
           map_comp := fun h₁ h₂ => hmap_comp' h₁ h₂ } : DirectedGrpSys o) = S := by
      refine directedGrpSys_ext (fun x => hobj_lt _ x.2) (fun {x y} hxy => ?_)
      apply monoidHom_heq_of_cast (hobj_lt _ x.2) (hobj_lt _ y.2)
      intro a
      dsimp only [map']
      rw [dif_pos (Set.mem_Iio.mp y.2)]
      simp [castEquiv_apply_comp, castEquiv_self]
    have hobj_T : ∀ (γ : Set.Iio o) (x : Set.Iic γ.1),
        obj' ⟨x.1, Set.mem_Iic.mpr (le_of_lt (lt_of_le_of_lt (Set.mem_Iic.mp x.2) γ.2))⟩ =
          (T γ).obj x := by
      intro γ x
      rw [hobj_lt _ (lt_of_le_of_lt (Set.mem_Iic.mp x.2) γ.2)]
      exact hobj_compat (x := ⟨x.1, lt_of_le_of_lt (Set.mem_Iic.mp x.2) γ.2⟩) (y := γ) x.2
    have hmap_T : ∀ (γ : Set.Iio o) {x y : Set.Iic γ.1} (hxy : x ≤ y),
        HEq (map' (x := ⟨x.1, Set.mem_Iic.mpr (le_of_lt (lt_of_le_of_lt (Set.mem_Iic.mp x.2) γ.2))⟩)
                  (y := ⟨y.1, Set.mem_Iic.mpr (le_of_lt (lt_of_le_of_lt (Set.mem_Iic.mp y.2) γ.2))⟩) hxy)
            ((T γ).map hxy) := by
      intro γ x y hxy
      have hy_lt : y.1 < o := lt_of_le_of_lt (Set.mem_Iic.mp y.2) γ.2
      have hx_lt : x.1 < o := lt_of_le_of_lt (Set.mem_Iic.mp x.2) γ.2
      have hres_y : restrictTower (T γ) (Set.mem_Iic.mp y.2) = T ⟨y.1, hy_lt⟩ :=
        hcompat (x := ⟨y.1, hy_lt⟩) (y := γ) (Set.mem_Iic.mp y.2)
      have hmy : HEq ((T ⟨y.1, hy_lt⟩).map (x := ⟨x.1, Set.mem_Iic.mpr hxy⟩)
            (y := ⟨y.1, Set.mem_Iic.mpr le_rfl⟩) hxy) ((T γ).map hxy) :=
        (map_heq_of_eq hres_y (x := ⟨x.1, Set.mem_Iic.mpr hxy⟩)
          (y := ⟨y.1, Set.mem_Iic.mpr le_rfl⟩) hxy).symm
      have hox3 : (T ⟨y.1, hy_lt⟩).obj ⟨x.1, Set.mem_Iic.mpr hxy⟩ = (T γ).obj x :=
        (congrFun (congrArg AutTowerUpTo.obj hres_y) ⟨x.1, Set.mem_Iic.mpr hxy⟩).symm
      have hoy3 : (T ⟨y.1, hy_lt⟩).obj ⟨y.1, Set.mem_Iic.mpr le_rfl⟩ = (T γ).obj y :=
        (congrFun (congrArg AutTowerUpTo.obj hres_y) ⟨y.1, Set.mem_Iic.mpr le_rfl⟩).symm
      apply monoidHom_heq_of_cast (hobj_T γ x) (hobj_T γ y)
      intro a
      dsimp only [map']
      rw [dif_pos hy_lt]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, S]
      rw [castEquiv_apply_comp, castEquiv_apply_comp]
      have hc := comp_heq_cast hox3 hoy3 _ _ hmy
        (SmallGroup.castEquiv (hobj_compat (x := ⟨x.1, hx_lt⟩) (y := ⟨y.1, hy_lt⟩) hxy)
          (SmallGroup.castEquiv (hobj_lt _ hx_lt) a))
      rw [castEquiv_apply_comp, castEquiv_apply_comp] at hc
      exact hc
    refine ⟨{
      obj := obj'
      map := map'
      map_id := hmap_id'
      map_comp := hmap_comp'
      obj_zero := (hobj_T ⟨0, ho.bot_lt⟩ ⟨0, Set.mem_Iic.mpr le_rfl⟩).trans
        (T ⟨0, ho.bot_lt⟩).obj_zero
      obj_succ := fun β h => by
        have hlt : Order.succ β < o := by
          rcases lt_or_eq_of_le h with hlt | heq
          · exact hlt
          · exact absurd (heq ▸ ho.isSuccPrelimit) (Order.not_isSuccPrelimit_succ β)
        let γ : Set.Iio o := ⟨Order.succ β, hlt⟩
        rw [hobj_T γ ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩,
            hobj_T γ ⟨β, Set.mem_Iic.mpr (Order.le_succ β)⟩]
        exact (T γ).obj_succ β le_rfl
      map_succ := fun β h => by
        have hlt : Order.succ β < o := by
          rcases lt_or_eq_of_le h with hlt | heq
          · exact hlt
          · exact absurd (heq ▸ ho.isSuccPrelimit) (Order.not_isSuccPrelimit_succ β)
        let γ : Set.Iio o := ⟨Order.succ β, hlt⟩
        exact map_succ_transport
          (hobj_T γ ⟨β, Set.mem_Iic.mpr (Order.le_succ β)⟩)
          (hobj_T γ ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩)
          _ ((T γ).obj_succ β le_rfl) _ _
          (hmap_T γ (x := ⟨β, Set.mem_Iic.mpr (Order.le_succ β)⟩)
            (y := ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩) (Order.le_succ β))
          ((T γ).map_succ β le_rfl)
      obj_limit := fun o' ho' h => by
        rcases lt_or_eq_of_le h with hlt | rfl
        · let γ : Set.Iio o := ⟨o', hlt⟩
          have hSys' :
              ({ obj := fun x : Set.Iio o' => obj' ⟨x.1, Set.mem_Iic.mpr (le_of_lt (lt_of_lt_of_le x.2 h))⟩
                 map := fun hij => map' hij
                 map_id := fun x => hmap_id' _
                 map_comp := fun h₁ h₂ => hmap_comp' h₁ h₂ } : DirectedGrpSys o') =
              { obj := fun x : Set.Iio o' => (T γ).obj ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩
                map := fun hij => (T γ).map hij
                map_id := fun x => (T γ).map_id _
                map_comp := fun h₁ h₂ => (T γ).map_comp h₁ h₂ } :=
            directedGrpSys_ext
              (fun x => hobj_T γ ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩)
              (fun {x y} hxy => hmap_T γ (x := ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩)
                (y := ⟨y.1, Set.mem_Iic.mpr (le_of_lt y.2)⟩) hxy)
          rw [hobj_T γ ⟨o', Set.mem_Iic.mpr le_rfl⟩, hSys']
          exact (T γ).obj_limit o' ho' le_rfl
        · rw [hobj_top, hSys_eq]
      map_limit := fun o' ho' h x => by
        rcases lt_or_eq_of_le h with hlt | heq
        · let γ : Set.Iio o := ⟨o', hlt⟩
          have hSys' :
              ({ obj := fun z : Set.Iio o' => obj' ⟨z.1, Set.mem_Iic.mpr (le_of_lt (lt_of_lt_of_le z.2 h))⟩
                 map := fun hij => map' hij
                 map_id := fun z => hmap_id' _
                 map_comp := fun h₁ h₂ => hmap_comp' h₁ h₂ } : DirectedGrpSys o') =
              { obj := fun z : Set.Iio o' => (T γ).obj ⟨z.1, Set.mem_Iic.mpr (le_of_lt z.2)⟩
                map := fun hij => (T γ).map hij
                map_id := fun z => (T γ).map_id _
                map_comp := fun h₁ h₂ => (T γ).map_comp h₁ h₂ } :=
            directedGrpSys_ext
              (fun z => hobj_T γ ⟨z.1, Set.mem_Iic.mpr (le_of_lt z.2)⟩)
              (fun {x₁ y₁} hxy => hmap_T γ (x := ⟨x₁.1, Set.mem_Iic.mpr (le_of_lt x₁.2)⟩)
                (y := ⟨y₁.1, Set.mem_Iic.mpr (le_of_lt y₁.2)⟩) hxy)
          exact map_limit_transport ho' hSys' (hobj_T γ ⟨o', Set.mem_Iic.mpr le_rfl⟩) _
            ((T γ).obj_limit o' ho' le_rfl) x _ _
            (hmap_T γ (x := ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩)
              (y := ⟨o', Set.mem_Iic.mpr le_rfl⟩) (le_of_lt x.2))
            ((T γ).map_limit o' ho' le_rfl x)
        · subst o'
          have hm : HEq
              (map' (x := ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩)
                    (y := ⟨o, Set.mem_Iic.mpr le_rfl⟩) (le_of_lt x.2))
              (limitMap o ho S x) := by
            apply monoidHom_heq_of_cast (hobj_lt _ x.2) hobj_top
            intro a
            dsimp only [map']
            rw [dif_neg (lt_irrefl o), dif_pos (Set.mem_Iio.mp x.2)]
            simp [castEquiv_apply_comp, castEquiv_self]
          exact map_limit_transport ho hSys_eq hobj_top _ rfl x _ _ hm rfl }⟩

/-- The unique partial automorphism tower of `G` up to `α`. -/
def theTower (G : SmallGroup.{u}) (α : Ordinal.{u}) : AutTowerUpTo G α :=
  (autTowerUpTo_nonempty G α).some

/-- The `α`-th group `G_α` in the transfinite automorphism tower of `G`. -/
def towerObj (G : SmallGroup.{u}) (α : Ordinal.{u}) : SmallGroup.{u} :=
  (theTower G α).obj ⟨α, Set.mem_Iic.mpr le_rfl⟩

lemma towerObj_eq_of_tower {G : SmallGroup.{u}} {α β : Ordinal.{u}}
    (T : AutTowerUpTo G β) (hαβ : α ≤ β) :
    T.obj ⟨α, Set.mem_Iic.mpr hαβ⟩ = towerObj G α := by
  have h : restrictTower T hαβ = theTower G α :=
    @Subsingleton.elim _ (autTowerUpTo_subsingleton G α) _ _
  exact congrFun (congrArg AutTowerUpTo.obj h) ⟨α, Set.mem_Iic.mpr le_rfl⟩

/-- The canonical transition homomorphism `G_α →* G_β` for `α ≤ β`. -/
def towerMap (G : SmallGroup.{u}) {α β : Ordinal.{u}} (hαβ : α ≤ β) :
    (towerObj G α).carrier →* (towerObj G β).carrier :=
  ((theTower G β).map (x := ⟨α, Set.mem_Iic.mpr hαβ⟩) (y := ⟨β, Set.mem_Iic.mpr le_rfl⟩) hαβ).comp
    (SmallGroup.castEquiv (towerObj_eq_of_tower (theTower G β) hαβ).symm).toMonoidHom

lemma towerMap_id (G : SmallGroup.{u}) (α : Ordinal.{u}) :
    towerMap G (le_refl α) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro a
  change ((theTower G α).map (x := ⟨α, Set.mem_Iic.mpr le_rfl⟩) (y := ⟨α, Set.mem_Iic.mpr le_rfl⟩) le_rfl)
    (SmallGroup.castEquiv (towerObj_eq_of_tower (theTower G α) le_rfl).symm a) = a
  rw [(theTower G α).map_id, MonoidHom.id_apply]
  exact castEquiv_self (A := towerObj G α) _ a

lemma towerMap_comp (G : SmallGroup.{u}) {α β γ : Ordinal.{u}}
    (h₁ : α ≤ β) (h₂ : β ≤ γ) :
    towerMap G (h₁.trans h₂) = (towerMap G h₂).comp (towerMap G h₁) := by
  have hres : restrictTower (theTower G γ) h₂ = theTower G β :=
    @Subsingleton.elim _ (autTowerUpTo_subsingleton G β) _ _
  have hcomp := (theTower G γ).map_comp
    (x := ⟨α, Set.mem_Iic.mpr (h₁.trans h₂)⟩)
    (y := ⟨β, Set.mem_Iic.mpr h₂⟩)
    (z := ⟨γ, Set.mem_Iic.mpr le_rfl⟩) h₁ h₂
  have hm : HEq
      ((theTower G β).map (x := ⟨α, Set.mem_Iic.mpr h₁⟩) (y := ⟨β, Set.mem_Iic.mpr le_rfl⟩) h₁)
      ((theTower G γ).map (x := ⟨α, Set.mem_Iic.mpr (h₁.trans h₂)⟩) (y := ⟨β, Set.mem_Iic.mpr h₂⟩) h₁) :=
    (map_heq_of_eq hres (x := ⟨α, Set.mem_Iic.mpr h₁⟩) (y := ⟨β, Set.mem_Iic.mpr le_rfl⟩) h₁).symm
  have hox : (theTower G β).obj ⟨α, Set.mem_Iic.mpr h₁⟩ =
      (theTower G γ).obj ⟨α, Set.mem_Iic.mpr (h₁.trans h₂)⟩ :=
    (congrFun (congrArg AutTowerUpTo.obj hres) ⟨α, Set.mem_Iic.mpr h₁⟩).symm
  have hoy : (theTower G β).obj ⟨β, Set.mem_Iic.mpr le_rfl⟩ =
      (theTower G γ).obj ⟨β, Set.mem_Iic.mpr h₂⟩ :=
    (congrFun (congrArg AutTowerUpTo.obj hres) ⟨β, Set.mem_Iic.mpr le_rfl⟩).symm
  apply MonoidHom.ext
  intro a
  change ((theTower G γ).map (h₁.trans h₂)) (SmallGroup.castEquiv _ a) =
    ((theTower G γ).map h₂) (SmallGroup.castEquiv _
      (((theTower G β).map h₁) (SmallGroup.castEquiv _ a)))
  rw [hcomp, MonoidHom.comp_apply]
  congr 1
  have hc := comp_heq_cast hox hoy _ _ hm
    (SmallGroup.castEquiv (towerObj_eq_of_tower (theTower G β) h₁).symm a)
  rw [castEquiv_apply_comp] at hc
  exact hc.symm

lemma towerObj_zero (G : SmallGroup.{u}) : towerObj G 0 = G :=
  (theTower G 0).obj_zero

lemma towerObj_succ (G : SmallGroup.{u}) (β : Ordinal.{u}) :
    towerObj G (Order.succ β) = ⟨MulAut (towerObj G β).carrier⟩ := by
  dsimp only [towerObj]
  rw [(theTower G (Order.succ β)).obj_succ β le_rfl,
      towerObj_eq_of_tower (theTower G (Order.succ β)) (Order.le_succ β)]
  rfl

lemma towerMap_succ (G : SmallGroup.{u}) (β : Ordinal.{u}) :
    (SmallGroup.castEquiv (towerObj_succ G β)).toMonoidHom.comp
      (towerMap G (Order.le_succ β)) = MulAut.conj := by
  have hβ := towerObj_eq_of_tower (theTower G (Order.succ β)) (Order.le_succ β)
  have hm : HEq (towerMap G (Order.le_succ β))
      ((theTower G (Order.succ β)).map
        (x := ⟨β, Set.mem_Iic.mpr (Order.le_succ β)⟩)
        (y := ⟨Order.succ β, Set.mem_Iic.mpr le_rfl⟩) (Order.le_succ β)) := by
    apply monoidHom_heq_of_cast hβ.symm rfl
    intro a; rfl
  exact map_succ_transport hβ.symm rfl (towerObj_succ G β)
    ((theTower G (Order.succ β)).obj_succ β le_rfl) _ _ hm
    ((theTower G (Order.succ β)).map_succ β le_rfl)

/-- Directed system of `towerObj G` below a limit ordinal `o`. -/
def towerSys (G : SmallGroup.{u}) (o : Ordinal.{u}) : DirectedGrpSys o where
  obj x := towerObj G x.1
  map hij := towerMap G hij
  map_id x := towerMap_id G x.1
  map_comp h₁ h₂ := towerMap_comp G h₁ h₂

lemma towerSys_eq_tower (G : SmallGroup.{u}) (o : Ordinal.{u}) :
    ({ obj := fun x : Set.Iio o => (theTower G o).obj ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩
       map := fun hij => (theTower G o).map hij
       map_id := fun _ => (theTower G o).map_id _
       map_comp := fun h₁ h₂ => (theTower G o).map_comp h₁ h₂ } : DirectedGrpSys o) =
      towerSys G o := by
  refine directedGrpSys_ext (fun x => towerObj_eq_of_tower (theTower G o) (le_of_lt x.2))
    (fun {x y} hxy => ?_)
  have hres : restrictTower (theTower G o) (le_of_lt y.2) = theTower G y.1 :=
    @Subsingleton.elim _ (autTowerUpTo_subsingleton G y.1) _ _
  have hm : HEq
      ((theTower G o).map (x := ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩)
        (y := ⟨y.1, Set.mem_Iic.mpr (le_of_lt y.2)⟩) hxy)
      ((theTower G y.1).map (x := ⟨x.1, Set.mem_Iic.mpr hxy⟩)
        (y := ⟨y.1, Set.mem_Iic.mpr le_rfl⟩) hxy) :=
    map_heq_of_eq hres (x := ⟨x.1, Set.mem_Iic.mpr hxy⟩) (y := ⟨y.1, Set.mem_Iic.mpr le_rfl⟩) hxy
  have hox : (theTower G o).obj ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩ =
      (theTower G y.1).obj ⟨x.1, Set.mem_Iic.mpr hxy⟩ :=
    congrFun (congrArg AutTowerUpTo.obj hres) ⟨x.1, Set.mem_Iic.mpr hxy⟩
  have hoy : (theTower G o).obj ⟨y.1, Set.mem_Iic.mpr (le_of_lt y.2)⟩ =
      (theTower G y.1).obj ⟨y.1, Set.mem_Iic.mpr le_rfl⟩ :=
    congrFun (congrArg AutTowerUpTo.obj hres) ⟨y.1, Set.mem_Iic.mpr le_rfl⟩
  apply monoidHom_heq_of_cast (towerObj_eq_of_tower (theTower G o) (le_of_lt x.2))
    (towerObj_eq_of_tower (theTower G o) (le_of_lt y.2))
  intro a
  have hc := comp_heq_cast hox hoy _ _ hm a
  change SmallGroup.castEquiv (towerObj_eq_of_tower (theTower G o) (le_of_lt y.2)) _ =
    ((theTower G y.1).map (x := ⟨x.1, Set.mem_Iic.mpr hxy⟩) (y := ⟨y.1, Set.mem_Iic.mpr le_rfl⟩) hxy)
      (SmallGroup.castEquiv (towerObj_eq_of_tower (theTower G y.1) hxy).symm
        (SmallGroup.castEquiv (towerObj_eq_of_tower (theTower G o) (le_of_lt x.2)) a))
  rw [castEquiv_apply_comp]
  exact hc

lemma towerObj_limit (G : SmallGroup.{u}) (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) :
    towerObj G o = limitGroup o ho (towerSys G o) := by
  dsimp only [towerObj]
  rw [(theTower G o).obj_limit o ho le_rfl, towerSys_eq_tower G o]

lemma towerMap_limit (G : SmallGroup.{u}) (o : Ordinal.{u}) (ho : Order.IsSuccLimit o)
    (x : Set.Iio o) :
    (SmallGroup.castEquiv (towerObj_limit G o ho)).toMonoidHom.comp
      (towerMap G (le_of_lt x.2)) = limitMap o ho (towerSys G o) x := by
  have hx := towerObj_eq_of_tower (theTower G o) (le_of_lt x.2)
  have hm : HEq (towerMap G (le_of_lt x.2))
      ((theTower G o).map (x := ⟨x.1, Set.mem_Iic.mpr (le_of_lt x.2)⟩)
        (y := ⟨o, Set.mem_Iic.mpr le_rfl⟩) (le_of_lt x.2)) := by
    apply monoidHom_heq_of_cast hx.symm rfl
    intro a; rfl
  exact map_limit_transport ho (towerSys_eq_tower G o).symm rfl (towerObj_limit G o ho)
    ((theTower G o).obj_limit o ho le_rfl) x _ _ hm
    ((theTower G o).map_limit o ho le_rfl x)

/-- Lifting a compatible family of homomorphisms out of `limitGroup o ho S`. -/
def limitLift {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) (S : DirectedGrpSys o)
    {H : Type u} [Group H]
    (g : ∀ x : Set.Iio o, (S.obj x).carrier →* H)
    (hcompat : ∀ {x y : Set.Iio o} (hxy : x ≤ y), (g y).comp (S.map hxy) = g x) :
    (limitGroup o ho S).carrier →* H :=
  have : Nonempty o.ToType := ⟨Ordinal.ToType.mk ⟨0, ho.bot_lt⟩⟩
  let g' : ∀ i : o.ToType, limitCarrier o S i →* H := fun i => g (Ordinal.ToType.mk.symm i)
  have hg' : ∀ i j (hij : i ≤ j) (a : limitCarrier o S i),
      g' i a = g' j (limitSysMap o S i j hij a) := fun _ _ hij a =>
    (DFunLike.congr_fun (hcompat (Ordinal.ToType.mk.symm.monotone hij)) a).symm
  { toFun := DirectLimit.lift (fun i j h => limitSysMap o S i j h) (fun i => ⇑(g' i)) hg'
    map_one' := DirectLimit.lift_one (f := fun i j h => limitSysMap o S i j h) g' hg'
    map_mul' := DirectLimit.lift_mul (f := fun i j h => limitSysMap o S i j h) g' hg' }

lemma limitLift_comp_limitMap {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) (S : DirectedGrpSys o)
    {H : Type u} [Group H]
    (g : ∀ x : Set.Iio o, (S.obj x).carrier →* H)
    (hcompat : ∀ {x y : Set.Iio o} (hxy : x ≤ y), (g y).comp (S.map hxy) = g x)
    (x : Set.Iio o) :
    (limitLift ho S g hcompat).comp (limitMap o ho S x) = g x := by
  ext a
  change g (Ordinal.ToType.mk.symm (Ordinal.ToType.mk x)) (toLimitCarrier o S x a) = g x a
  have htr : ∀ {x' : Set.Iio o} (hx : x = x'),
      g x' (SmallGroup.castEquiv (congrArg S.obj hx) a) = g x a := by
    intro x' hx; subst hx; rfl
  exact htr (Ordinal.ToType.mk.symm_apply_apply x).symm

lemma limit_hom_ext {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) (S : DirectedGrpSys o)
    {H : Type u} [Group H]
    {f₁ f₂ : (limitGroup o ho S).carrier →* H}
    (h : ∀ x : Set.Iio o, f₁.comp (limitMap o ho S x) = f₂.comp (limitMap o ho S x)) :
    f₁ = f₂ := by
  have : Nonempty o.ToType := ⟨Ordinal.ToType.mk ⟨0, ho.bot_lt⟩⟩
  ext q
  refine DirectLimit.induction (fun i j h => limitSysMap o S i j h) (fun i a => ?_) q
  let x : Set.Iio o := Ordinal.ToType.mk.symm i
  have hix : Ordinal.ToType.mk x = i := Ordinal.ToType.mk.apply_symm_apply i
  have hval : limitMap o ho S x a =
      @Quotient.mk' _ (DirectLimit.setoid (fun i j h => limitSysMap o S i j h)) ⟨i, a⟩ := by
    change @Quotient.mk' _ (DirectLimit.setoid (fun i j h => limitSysMap o S i j h))
        ⟨Ordinal.ToType.mk x, toLimitCarrier o S x a⟩ =
      @Quotient.mk' _ (DirectLimit.setoid (fun i j h => limitSysMap o S i j h)) ⟨i, a⟩
    congr 1
    have hsigma : ∀ {i' : o.ToType} (hi : i = i') (ha : S.obj (Ordinal.ToType.mk.symm i) = S.obj (Ordinal.ToType.mk.symm i')),
        (⟨i', SmallGroup.castEquiv ha a⟩ : Σ j, limitCarrier o S j) = ⟨i, a⟩ := by
      intro i' hi ha; subst hi; rfl
    exact hsigma hix.symm _
  have h1 := DFunLike.congr_fun (h x) a
  change f₁ (limitMap o ho S x a) = f₂ (limitMap o ho S x a) at h1
  rwa [hval] at h1

/-- If `G_β` is complete, then `towerMap G (β ≤ γ)` is bijective for every `γ ≥ β`. -/
lemma towerMap_bijective_of_complete (G : SmallGroup.{u}) {β : Ordinal.{u}}
    (hcomp : Function.Bijective (MulAut.conj (G := (towerObj G β).carrier))) :
    ∀ (γ : Ordinal.{u}) (hβγ : β ≤ γ), Function.Bijective (towerMap G hβγ) := by
  intro γ
  induction γ using Ordinal.limitRecOn with
  | zero =>
    intro hβ0
    have h0 : β = 0 := le_antisymm hβ0 bot_le
    subst h0
    rw [towerMap_id]
    exact Function.bijective_id
  | add_one δ ih =>
    rw [← Order.succ_eq_add_one]
    intro hβs
    rcases lt_or_eq_of_le hβs with hlt | rfl
    · have hβδ : β ≤ δ := Order.le_of_lt_succ hlt
      have hbij_δ : Function.Bijective (towerMap G hβδ) := ih hβδ
      let e : (towerObj G β).carrier ≃* (towerObj G δ).carrier :=
        MulEquiv.ofBijective (towerMap G hβδ) hbij_δ
      have hcomp_δ : Function.Bijective (MulAut.conj (G := (towerObj G δ).carrier)) := by
        have h1 : (mulAutCongr e).toMonoidHom.comp (MulAut.conj (G := (towerObj G β).carrier)) =
            (MulAut.conj (G := (towerObj G δ).carrier)).comp e.toMonoidHom := by
          ext a b
          simpa [MonoidHom.comp_apply] using congrArg (fun φ => φ b) (mulAutCongr_conj e a)
        have h2 : Function.Bijective ((MulAut.conj (G := (towerObj G δ).carrier)).comp e.toMonoidHom) := by
          rw [← h1]
          exact (mulAutCongr e).bijective.comp hcomp
        exact (Function.Bijective.of_comp_iff (MulAut.conj (G := (towerObj G δ).carrier)) e.bijective).mp h2
      have hbij_step : Function.Bijective (towerMap G (Order.le_succ δ)) := by
        have hms := towerMap_succ G δ
        have h3 : Function.Bijective
            ((SmallGroup.castEquiv (towerObj_succ G δ)).toMonoidHom.comp (towerMap G (Order.le_succ δ))) := by
          rw [hms]; exact hcomp_δ
        exact (Function.Bijective.of_comp_iff' (SmallGroup.castEquiv (towerObj_succ G δ)).bijective _).mp h3
      rw [towerMap_comp G hβδ (Order.le_succ δ)]
      exact hbij_step.comp hbij_δ
    · rw [towerMap_id]
      exact Function.bijective_id
  | limit o ho ih =>
    intro hβo
    rcases lt_or_eq_of_le hβo with hlt | rfl
    · have : Nonempty o.ToType := ⟨Ordinal.ToType.mk ⟨0, ho.bot_lt⟩⟩
      have hml := towerMap_limit G o ho ⟨β, hlt⟩
      suffices hbij_lm : Function.Bijective (limitMap o ho (towerSys G o) ⟨β, hlt⟩) by
        rw [← hml] at hbij_lm
        exact (Function.Bijective.of_comp_iff'
          (SmallGroup.castEquiv (towerObj_limit G o ho)).bijective _).mp hbij_lm
      constructor
      · intro a b hab
        change @Quotient.mk' _ (DirectLimit.setoid (fun i j h => limitSysMap o (towerSys G o) i j h))
            ⟨Ordinal.ToType.mk ⟨β, hlt⟩, toLimitCarrier o (towerSys G o) ⟨β, hlt⟩ a⟩ =
          @Quotient.mk' _ (DirectLimit.setoid (fun i j h => limitSysMap o (towerSys G o) i j h))
            ⟨Ordinal.ToType.mk ⟨β, hlt⟩, toLimitCarrier o (towerSys G o) ⟨β, hlt⟩ b⟩ at hab
        rw [Quotient.eq'] at hab
        rcases hab with ⟨k, hk1, hk2, heq⟩
        let x : Set.Iio o := Ordinal.ToType.mk.symm k
        have hβx : β ≤ x.1 := by
          have := Ordinal.ToType.mk.symm.monotone hk1
          rwa [Ordinal.ToType.mk.symm_apply_apply] at this
        have hbij_x : Function.Bijective (towerMap G hβx) := ih x.1 x.2 hβx
        have hsame : ∀ c : (towerObj G β).carrier,
            limitSysMap o (towerSys G o) (Ordinal.ToType.mk ⟨β, hlt⟩) k hk1
              (toLimitCarrier o (towerSys G o) ⟨β, hlt⟩ c) =
            towerMap G hβx c := fun c =>
          (directedGrpSys_map_cast (towerSys G o)
            (Ordinal.ToType.mk.symm_apply_apply (⟨β, hlt⟩ : Set.Iio o)).symm rfl hβx
            (Ordinal.ToType.mk.symm.monotone hk1) c).symm
        have heq' : towerMap G hβx a = towerMap G hβx b := by
          rw [hsame a, hsame b] at heq
          exact heq
        exact hbij_x.1 heq'
      · intro q
        refine DirectLimit.induction (fun i j h => limitSysMap o (towerSys G o) i j h)
          (fun i y => ?_) q
        let x : Set.Iio o := Ordinal.ToType.mk.symm i
        let m : Ordinal.{u} := max β x.1
        have hm_lt : m < o := max_lt hlt x.2
        have hβm : β ≤ m := le_max_left β x.1
        have hxm : x.1 ≤ m := le_max_right β x.1
        have hbij_m : Function.Bijective (towerMap G hβm) := ih m hm_lt hβm
        obtain ⟨a, ha⟩ := hbij_m.2 (towerMap G hxm y)
        refine ⟨a, ?_⟩
        have h1 : limitMap o ho (towerSys G o) ⟨β, hlt⟩ a =
            limitMap o ho (towerSys G o) ⟨m, hm_lt⟩ (towerMap G hβm a) :=
          (DFunLike.congr_fun (limitMap_comp ho (towerSys G o)
            (x := ⟨β, hlt⟩) (y := ⟨m, hm_lt⟩) hβm) a).symm
        have h2 : limitMap o ho (towerSys G o) ⟨m, hm_lt⟩ (towerMap G hxm y) =
            limitMap o ho (towerSys G o) x y :=
          DFunLike.congr_fun (limitMap_comp ho (towerSys G o) (x := x) (y := ⟨m, hm_lt⟩) hxm) y
        rw [h1, ha, h2]
        have hix : Ordinal.ToType.mk x = i := Ordinal.ToType.mk.apply_symm_apply i
        change @Quotient.mk' _ (DirectLimit.setoid (fun i j h => limitSysMap o (towerSys G o) i j h))
            ⟨Ordinal.ToType.mk x, toLimitCarrier o (towerSys G o) x y⟩ =
          @Quotient.mk' _ (DirectLimit.setoid (fun i j h => limitSysMap o (towerSys G o) i j h))
            ⟨i, y⟩
        congr 1
        have hsigma : ∀ {i' : o.ToType} (hi : i = i')
            (ha : (towerSys G o).obj (Ordinal.ToType.mk.symm i) = (towerSys G o).obj (Ordinal.ToType.mk.symm i')),
            (⟨i', SmallGroup.castEquiv ha y⟩ : Σ j, limitCarrier o (towerSys G o) j) = ⟨i, y⟩ := by
          intro i' hi ha; subst hi; rfl
        exact hsigma hix.symm _
    · rw [towerMap_id]
      exact Function.bijective_id

lemma ord_add_succ (a b : Ordinal.{u}) : a + Order.succ b = Order.succ (a + b) := by
  rw [Order.succ_eq_add_one, ← add_assoc, Order.succ_eq_add_one]

/-- Identification `(towerObj G (α + succ δ)) ≃* MulAut (towerObj G (α + δ))`. -/
def succCastEquiv (G : SmallGroup.{u}) (α δ : Ordinal.{u}) :
    (towerObj G (α + Order.succ δ)).carrier ≃* MulAut (towerObj G (α + δ)).carrier :=
  (SmallGroup.castEquiv (congrArg (towerObj G) (ord_add_succ α δ))).trans
    (SmallGroup.castEquiv (towerObj_succ G (α + δ)))

lemma towerMap_cast_right (G : SmallGroup.{u}) {a b b' : Ordinal.{u}}
    (hb : b = b') (h1 : a ≤ b) (h2 : a ≤ b') (x : (towerObj G a).carrier) :
    SmallGroup.castEquiv (congrArg (towerObj G) hb) (towerMap G h1 x) = towerMap G h2 x := by
  subst hb; rfl

lemma succCastEquiv_comp_towerMap (G : SmallGroup.{u}) (α δ : Ordinal.{u}) :
    (succCastEquiv G α δ).toMonoidHom.comp
      (towerMap G ((add_le_add_iff_left α).mpr (Order.le_succ δ))) =
      MulAut.conj := by
  apply MonoidHom.ext
  intro a
  simp only [succCastEquiv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply]
  rw [towerMap_cast_right G (ord_add_succ α δ) _ (Order.le_succ (α + δ)) a]
  exact DFunLike.congr_fun (towerMap_succ G (α + δ)) a

/-- A compatible family of isomorphisms between shifted automorphism towers `G_{α + δ}` and
`H_{β + δ}` for all `δ ≤ γ`. -/
structure ShiftIso (G H : SmallGroup.{u}) (α β γ : Ordinal.{u}) where
  iso : ∀ x : Set.Iic γ, (towerObj G (α + x.1)).carrier ≃* (towerObj H (β + x.1)).carrier
  comm : ∀ {x y : Set.Iic γ} (hxy : x ≤ y),
    (iso y).toMonoidHom.comp (towerMap G ((add_le_add_iff_left α).mpr hxy)) =
      (towerMap H ((add_le_add_iff_left β).mpr hxy)).comp (iso x).toMonoidHom
  iso_succ : ∀ (δ : Ordinal.{u}) (h : Order.succ δ ≤ γ),
    iso ⟨Order.succ δ, Set.mem_Iic.mpr h⟩ =
      ((succCastEquiv G α δ).trans
        (mulAutCongr (iso ⟨δ, Set.mem_Iic.mpr ((Order.le_succ δ).trans h)⟩))).trans
        (succCastEquiv H β δ).symm

def restrictShiftIso {G H : SmallGroup.{u}} {α β γ δ : Ordinal.{u}}
    (S : ShiftIso G H α β γ) (hδγ : δ ≤ γ) : ShiftIso G H α β δ where
  iso x := S.iso ⟨x.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp x.2).trans hδγ)⟩
  comm {x y} hxy := S.comm (x := ⟨x.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp x.2).trans hδγ)⟩)
    (y := ⟨y.1, Set.mem_Iic.mpr ((Set.mem_Iic.mp y.2).trans hδγ)⟩) hxy
  iso_succ η h := S.iso_succ η (h.trans hδγ)

lemma ord_le_add_sub (z α : Ordinal.{u}) : z ≤ α + (z - α) := by
  rcases le_total α z with h | h
  · rw [Ordinal.add_sub_cancel_of_le h]
  · exact le_trans h le_self_add

lemma ord_sub_lt_of_lt_add {z α o : Ordinal.{u}} (ho : 0 < o) (hz : z < α + o) :
    z - α < o := by
  rcases le_total α z with h | h
  · by_contra hge
    push Not at hge
    have h1 : α + o ≤ α + (z - α) := (add_le_add_iff_left α).mpr hge
    rw [Ordinal.add_sub_cancel_of_le h] at h1
    exact not_lt_of_ge h1 hz
  · have h0 : z - α = 0 := Ordinal.sub_eq_zero_iff_le.mpr h
    rwa [h0]

lemma ord_sub_le_sub_right {a b : Ordinal.{u}} (h : a ≤ b) (c : Ordinal.{u}) :
    a - c ≤ b - c := by
  rcases le_total c a with hca | hca
  · exact (add_le_add_iff_left c).mp
      (by rw [Ordinal.add_sub_cancel_of_le hca, Ordinal.add_sub_cancel_of_le (hca.trans h)]; exact h)
  · rw [Ordinal.sub_eq_zero_iff_le.mpr hca]
    exact bot_le

/-- Uniqueness of `ShiftIso` once the base isomorphism at `0` is fixed. -/
lemma shiftIso_eq_of_zero {G H : SmallGroup.{u}} {α β γ : Ordinal.{u}}
    (S₁ S₂ : ShiftIso G H α β γ)
    (h0 : S₁.iso ⟨0, Set.mem_Iic.mpr bot_le⟩ = S₂.iso ⟨0, Set.mem_Iic.mpr bot_le⟩) :
    S₁ = S₂ := by
  have hiso : ∀ (x : Ordinal.{u}) (hx : x ≤ γ),
      S₁.iso ⟨x, Set.mem_Iic.mpr hx⟩ = S₂.iso ⟨x, Set.mem_Iic.mpr hx⟩ := by
    intro x
    induction x using Ordinal.limitRecOn with
    | zero => intro _; exact h0
    | add_one δ ih =>
      rw [← Order.succ_eq_add_one]
      intro hx
      have hδ : δ ≤ γ := (Order.le_succ δ).trans hx
      rw [S₁.iso_succ δ hx, S₂.iso_succ δ hx, ih hδ]
    | limit o ho ih =>
      intro hx
      have hoα : Order.IsSuccLimit (α + o) := Ordinal.isSuccLimit_add α ho
      have hcast := towerObj_limit G (α + o) hoα
      suffices hhom :
          ((S₁.iso ⟨o, Set.mem_Iic.mpr hx⟩).toMonoidHom.comp (SmallGroup.castEquiv hcast).symm.toMonoidHom) =
          ((S₂.iso ⟨o, Set.mem_Iic.mpr hx⟩).toMonoidHom.comp (SmallGroup.castEquiv hcast).symm.toMonoidHom) by
        apply MulEquiv.ext
        intro a
        have h1 := DFunLike.congr_fun hhom (SmallGroup.castEquiv hcast a)
        simpa [MonoidHom.comp_apply] using h1
      apply limit_hom_ext hoα (towerSys G (α + o))
      intro z
      have hz_lt : z.1 - α < o := ord_sub_lt_of_lt_add ho.bot_lt z.2
      have hle_z : z.1 ≤ α + (z.1 - α) := ord_le_add_sub z.1 α
      have hle_o : z.1 - α ≤ o := le_of_lt hz_lt
      have hle_αo : α + (z.1 - α) ≤ α + o := (add_le_add_iff_left α).mpr hle_o
      have hml' : (SmallGroup.castEquiv hcast).symm.toMonoidHom.comp
          (limitMap (α + o) hoα (towerSys G (α + o)) z) =
          towerMap G (le_of_lt z.2) := by
        rw [← towerMap_limit G (α + o) hoα z]
        apply MonoidHom.ext
        intro a
        change (SmallGroup.castEquiv hcast).symm (SmallGroup.castEquiv hcast (towerMap G (le_of_lt z.2) a)) = _
        exact (SmallGroup.castEquiv hcast).symm_apply_apply _
      apply MonoidHom.ext
      intro (a : (towerObj G z.1).carrier)
      change (S₁.iso ⟨o, Set.mem_Iic.mpr hx⟩)
          (((SmallGroup.castEquiv hcast).symm.toMonoidHom.comp
            (limitMap (α + o) hoα (towerSys G (α + o)) z)) a) =
        (S₂.iso ⟨o, Set.mem_Iic.mpr hx⟩)
          (((SmallGroup.castEquiv hcast).symm.toMonoidHom.comp
            (limitMap (α + o) hoα (towerSys G (α + o)) z)) a)
      rw [hml', towerMap_comp G hle_z hle_αo]
      change (S₁.iso ⟨o, Set.mem_Iic.mpr hx⟩) (towerMap G hle_αo (towerMap G hle_z a)) =
        (S₂.iso ⟨o, Set.mem_Iic.mpr hx⟩) (towerMap G hle_αo (towerMap G hle_z a))
      have h1 := DFunLike.congr_fun
        (S₁.comm (x := ⟨z.1 - α, Set.mem_Iic.mpr (hle_o.trans hx)⟩)
          (y := ⟨o, Set.mem_Iic.mpr hx⟩) hle_o) (towerMap G hle_z a)
      have h2 := DFunLike.congr_fun
        (S₂.comm (x := ⟨z.1 - α, Set.mem_Iic.mpr (hle_o.trans hx)⟩)
          (y := ⟨o, Set.mem_Iic.mpr hx⟩) hle_o) (towerMap G hle_z a)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h1 h2
      rw [h1, h2, ih (z.1 - α) hz_lt (hle_o.trans hx)]
  cases S₁; cases S₂
  congr
  funext ⟨x, hx⟩
  exact hiso x (Set.mem_Iic.mp hx)

/-- Existence of `ShiftIso` extending any base isomorphism `G_α ≃* H_β`. -/
lemma shiftIso_exists {G H : SmallGroup.{u}} {α β : Ordinal.{u}}
    (e : (towerObj G α).carrier ≃* (towerObj H β).carrier) (γ : Ordinal.{u}) :
    ∃ S : ShiftIso G H α β γ,
      S.iso ⟨0, Set.mem_Iic.mpr bot_le⟩ =
        ((SmallGroup.castEquiv (congrArg (towerObj G) (add_zero α))).trans e).trans
          (SmallGroup.castEquiv (congrArg (towerObj H) (add_zero β))).symm := by
  let e0 : (towerObj G (α + 0)).carrier ≃* (towerObj H (β + 0)).carrier :=
    ((SmallGroup.castEquiv (congrArg (towerObj G) (add_zero α))).trans e).trans
      (SmallGroup.castEquiv (congrArg (towerObj H) (add_zero β))).symm
  induction γ using Ordinal.limitRecOn with
  | zero =>
    refine ⟨{
      iso := fun x =>
        have hx0 : x.1 = 0 := le_antisymm (Set.mem_Iic.mp x.2) bot_le
        ((SmallGroup.castEquiv (congrArg (fun t => towerObj G (α + t)) hx0)).trans e0).trans
          (SmallGroup.castEquiv (congrArg (fun t => towerObj H (β + t)) hx0)).symm
      comm := fun {x y} hxy => by
        have hx0 : x.1 = 0 := le_antisymm (Set.mem_Iic.mp x.2) bot_le
        have hy0 : y.1 = 0 := le_antisymm (Set.mem_Iic.mp y.2) bot_le
        have hxy_eq : x = y := Subtype.ext (hx0.trans hy0.symm)
        subst hxy_eq
        rw [towerMap_id, towerMap_id]
        rfl
      iso_succ := fun δ h => absurd (lt_of_lt_of_le (Order.lt_succ δ) h) (not_lt_of_ge bot_le) }, ?_⟩
    ext a
    rfl
  | add_one δ ih =>
    rw [← Order.succ_eq_add_one]
    obtain ⟨S, hS0⟩ := ih
    let topIso : (towerObj G (α + Order.succ δ)).carrier ≃*
        (towerObj H (β + Order.succ δ)).carrier :=
      ((succCastEquiv G α δ).trans (mulAutCongr (S.iso ⟨δ, Set.mem_Iic.mpr le_rfl⟩))).trans
        (succCastEquiv H β δ).symm
    have hstep_comm :
        topIso.toMonoidHom.comp (towerMap G ((add_le_add_iff_left α).mpr (Order.le_succ δ))) =
        (towerMap H ((add_le_add_iff_left β).mpr (Order.le_succ δ))).comp
          (S.iso ⟨δ, Set.mem_Iic.mpr le_rfl⟩).toMonoidHom := by
      ext a
      apply (succCastEquiv H β δ).injective
      have hL : succCastEquiv H β δ
            (topIso (towerMap G ((add_le_add_iff_left α).mpr (Order.le_succ δ)) a)) =
          mulAutCongr (S.iso ⟨δ, Set.mem_Iic.mpr le_rfl⟩)
            (succCastEquiv G α δ (towerMap G ((add_le_add_iff_left α).mpr (Order.le_succ δ)) a)) := by
        simp [topIso]
      have hG := DFunLike.congr_fun (succCastEquiv_comp_towerMap G α δ) a
      have hH := DFunLike.congr_fun (succCastEquiv_comp_towerMap H β δ)
        (S.iso ⟨δ, Set.mem_Iic.mpr le_rfl⟩ a)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hG hH ⊢
      rw [hL, hG, mulAutCongr_conj, ← hH]
    let iso' : ∀ x : Set.Iic (Order.succ δ),
        (towerObj G (α + x.1)).carrier ≃* (towerObj H (β + x.1)).carrier := fun x =>
      if h : x.1 ≤ δ then S.iso ⟨x.1, Set.mem_Iic.mpr h⟩
      else
        have hxeq : x.1 = Order.succ δ :=
          le_antisymm (Set.mem_Iic.mp x.2) (Order.succ_le_of_lt (lt_of_not_ge h))
        ((SmallGroup.castEquiv (congrArg (fun t => towerObj G (α + t)) hxeq)).trans topIso).trans
          (SmallGroup.castEquiv (congrArg (fun t => towerObj H (β + t)) hxeq)).symm
    have hiso'_le : ∀ (x : Set.Iic (Order.succ δ)) (hx : x.1 ≤ δ),
        iso' x = S.iso ⟨x.1, Set.mem_Iic.mpr hx⟩ := fun x hx => dif_pos hx
    have hiso'_top : iso' ⟨Order.succ δ, Set.mem_Iic.mpr le_rfl⟩ = topIso := by
      dsimp only [iso']
      rw [dif_neg (not_le_of_gt (Order.lt_succ δ))]
      ext a; rfl
    refine ⟨{
      iso := iso'
      comm := fun {x y} hxy => by
        by_cases hy : y.1 ≤ δ
        · have hx : x.1 ≤ δ := (show x.1 ≤ y.1 from hxy).trans hy
          rw [hiso'_le y hy, hiso'_le x hx]
          exact S.comm (x := ⟨x.1, Set.mem_Iic.mpr hx⟩) (y := ⟨y.1, Set.mem_Iic.mpr hy⟩) hxy
        · have hyeq : y = ⟨Order.succ δ, Set.mem_Iic.mpr le_rfl⟩ :=
            Subtype.ext (le_antisymm (Set.mem_Iic.mp y.2) (Order.succ_le_of_lt (lt_of_not_ge hy)))
          subst hyeq
          by_cases hx : x.1 ≤ δ
          · rw [hiso'_top, hiso'_le x hx]
            have hfacG : towerMap G ((add_le_add_iff_left α).mpr hxy) =
                (towerMap G ((add_le_add_iff_left α).mpr (Order.le_succ δ))).comp
                  (towerMap G ((add_le_add_iff_left α).mpr hx)) :=
              towerMap_comp G ((add_le_add_iff_left α).mpr hx)
                ((add_le_add_iff_left α).mpr (Order.le_succ δ))
            have hfacH : towerMap H ((add_le_add_iff_left β).mpr hxy) =
                (towerMap H ((add_le_add_iff_left β).mpr (Order.le_succ δ))).comp
                  (towerMap H ((add_le_add_iff_left β).mpr hx)) :=
              towerMap_comp H ((add_le_add_iff_left β).mpr hx)
                ((add_le_add_iff_left β).mpr (Order.le_succ δ))
            rw [hfacG, hfacH, ← MonoidHom.comp_assoc, hstep_comm, MonoidHom.comp_assoc,
              S.comm (x := ⟨x.1, Set.mem_Iic.mpr hx⟩) (y := ⟨δ, Set.mem_Iic.mpr le_rfl⟩) hx,
              MonoidHom.comp_assoc]
          · have hxeq : x = ⟨Order.succ δ, Set.mem_Iic.mpr le_rfl⟩ :=
              Subtype.ext (le_antisymm (Set.mem_Iic.mp x.2) (Order.succ_le_of_lt (lt_of_not_ge hx)))
            subst hxeq
            rw [towerMap_id, towerMap_id]; rfl
      iso_succ := fun η h => by
        by_cases hη : Order.succ η ≤ δ
        · rw [hiso'_le _ hη, hiso'_le _ ((Order.le_succ η).trans hη)]
          exact S.iso_succ η hη
        · have hηeq : η = δ :=
            le_antisymm (Order.le_of_succ_le_succ h) (Order.le_of_lt_succ (lt_of_not_ge hη))
          subst hηeq
          rw [hiso'_top, hiso'_le _ le_rfl] }, ?_⟩
    change iso' ⟨0, Set.mem_Iic.mpr bot_le⟩ = e0
    rw [hiso'_le _ bot_le, hS0]
  | limit o ho ih =>
    let S : ∀ γ : Set.Iio o, ShiftIso G H α β γ.1 := fun γ => (ih γ.1 γ.2).choose
    have hS0 : ∀ γ : Set.Iio o, (S γ).iso ⟨0, Set.mem_Iic.mpr bot_le⟩ = e0 :=
      fun γ => (ih γ.1 γ.2).choose_spec
    have hcompat : ∀ {x y : Set.Iio o} (hxy : x ≤ y), restrictShiftIso (S y) hxy = S x :=
      fun {x y} hxy =>
        shiftIso_eq_of_zero (restrictShiftIso (S y) hxy) (S x) ((hS0 y).trans (hS0 x).symm)
    have hiso_compat : ∀ {x y : Set.Iio o} (hxy : x ≤ y),
        (S y).iso ⟨x.1, Set.mem_Iic.mpr hxy⟩ = (S x).iso ⟨x.1, Set.mem_Iic.mpr le_rfl⟩ :=
      fun {x y} hxy =>
        congrFun (congrArg ShiftIso.iso (hcompat hxy)) ⟨x.1, Set.mem_Iic.mpr le_rfl⟩
    let iso_lt : ∀ x : Set.Iio o, (towerObj G (α + x.1)).carrier ≃* (towerObj H (β + x.1)).carrier :=
      fun x => (S x).iso ⟨x.1, Set.mem_Iic.mpr le_rfl⟩
    have hiso_lt_comm : ∀ {x y : Set.Iio o} (hxy : x ≤ y),
        (iso_lt y).toMonoidHom.comp (towerMap G ((add_le_add_iff_left α).mpr hxy)) =
          (towerMap H ((add_le_add_iff_left β).mpr hxy)).comp (iso_lt x).toMonoidHom := by
      intro x y hxy
      have hc := (S y).comm (x := ⟨x.1, Set.mem_Iic.mpr hxy⟩) (y := ⟨y.1, Set.mem_Iic.mpr le_rfl⟩) hxy
      rwa [hiso_compat hxy] at hc
    have hoα : Order.IsSuccLimit (α + o) := Ordinal.isSuccLimit_add α ho
    have hoβ : Order.IsSuccLimit (β + o) := Ordinal.isSuccLimit_add β ho
    let toFunSys : ∀ z : Set.Iio (α + o), (towerObj G z.1).carrier →* (towerObj H (β + o)).carrier :=
      fun z =>
        let x : Set.Iio o := ⟨z.1 - α, ord_sub_lt_of_lt_add ho.bot_lt z.2⟩
        ((towerMap H ((add_le_add_iff_left β).mpr (le_of_lt x.2))).comp
          (iso_lt x).toMonoidHom).comp
          (towerMap G (ord_le_add_sub z.1 α))
    have htoFun_compat : ∀ {z₁ z₂ : Set.Iio (α + o)} (hz : z₁ ≤ z₂),
        (toFunSys z₂).comp (towerMap G hz) = toFunSys z₁ := by
      intro z₁ z₂ hz
      let x₁ : Set.Iio o := ⟨z₁.1 - α, ord_sub_lt_of_lt_add ho.bot_lt z₁.2⟩
      let x₂ : Set.Iio o := ⟨z₂.1 - α, ord_sub_lt_of_lt_add ho.bot_lt z₂.2⟩
      have hx : x₁ ≤ x₂ := ord_sub_le_sub_right (show z₁.1 ≤ z₂.1 from hz) α
      apply MonoidHom.ext
      intro a
      change towerMap H ((add_le_add_iff_left β).mpr (le_of_lt x₂.2))
          (iso_lt x₂ (towerMap G (ord_le_add_sub z₂.1 α) (towerMap G hz a))) =
        towerMap H ((add_le_add_iff_left β).mpr (le_of_lt x₁.2))
          (iso_lt x₁ (towerMap G (ord_le_add_sub z₁.1 α) a))
      have hG1 : towerMap G (ord_le_add_sub z₂.1 α) (towerMap G hz a) =
          towerMap G ((add_le_add_iff_left α).mpr hx) (towerMap G (ord_le_add_sub z₁.1 α) a) := by
        have hc1 := DFunLike.congr_fun (towerMap_comp G hz (ord_le_add_sub z₂.1 α)) a
        have hc2 := DFunLike.congr_fun (towerMap_comp G (ord_le_add_sub z₁.1 α)
          ((add_le_add_iff_left α).mpr hx)) a
        exact hc1.symm.trans hc2
      rw [hG1]
      have hcomm := DFunLike.congr_fun (hiso_lt_comm hx) (towerMap G (ord_le_add_sub z₁.1 α) a)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hcomm
      rw [hcomm]
      exact (DFunLike.congr_fun (towerMap_comp H ((add_le_add_iff_left β).mpr hx)
        ((add_le_add_iff_left β).mpr (le_of_lt x₂.2))) _).symm
    let invFunSys : ∀ w : Set.Iio (β + o), (towerObj H w.1).carrier →* (towerObj G (α + o)).carrier :=
      fun w =>
        let x : Set.Iio o := ⟨w.1 - β, ord_sub_lt_of_lt_add ho.bot_lt w.2⟩
        ((towerMap G ((add_le_add_iff_left α).mpr (le_of_lt x.2))).comp
          (iso_lt x).symm.toMonoidHom).comp
          (towerMap H (ord_le_add_sub w.1 β))
    have hinvFun_compat : ∀ {w₁ w₂ : Set.Iio (β + o)} (hw : w₁ ≤ w₂),
        (invFunSys w₂).comp (towerMap H hw) = invFunSys w₁ := by
      intro w₁ w₂ hw
      let x₁ : Set.Iio o := ⟨w₁.1 - β, ord_sub_lt_of_lt_add ho.bot_lt w₁.2⟩
      let x₂ : Set.Iio o := ⟨w₂.1 - β, ord_sub_lt_of_lt_add ho.bot_lt w₂.2⟩
      have hx : x₁ ≤ x₂ := ord_sub_le_sub_right (show w₁.1 ≤ w₂.1 from hw) β
      have hsymm_comm : ∀ b : (towerObj H (β + x₁.1)).carrier,
          (iso_lt x₂).symm (towerMap H ((add_le_add_iff_left β).mpr hx) b) =
            towerMap G ((add_le_add_iff_left α).mpr hx) ((iso_lt x₁).symm b) := by
        intro b
        apply (iso_lt x₂).injective
        have hc := DFunLike.congr_fun (hiso_lt_comm hx) ((iso_lt x₁).symm b)
        simpa [MonoidHom.comp_apply] using hc.symm
      apply MonoidHom.ext
      intro b
      change towerMap G ((add_le_add_iff_left α).mpr (le_of_lt x₂.2))
          ((iso_lt x₂).symm (towerMap H (ord_le_add_sub w₂.1 β) (towerMap H hw b))) =
        towerMap G ((add_le_add_iff_left α).mpr (le_of_lt x₁.2))
          ((iso_lt x₁).symm (towerMap H (ord_le_add_sub w₁.1 β) b))
      have hH1 : towerMap H (ord_le_add_sub w₂.1 β) (towerMap H hw b) =
          towerMap H ((add_le_add_iff_left β).mpr hx) (towerMap H (ord_le_add_sub w₁.1 β) b) := by
        have hc1 := DFunLike.congr_fun (towerMap_comp H hw (ord_le_add_sub w₂.1 β)) b
        have hc2 := DFunLike.congr_fun (towerMap_comp H (ord_le_add_sub w₁.1 β)
          ((add_le_add_iff_left β).mpr hx)) b
        exact hc1.symm.trans hc2
      rw [hH1, hsymm_comm]
      exact (DFunLike.congr_fun (towerMap_comp G ((add_le_add_iff_left α).mpr hx)
        ((add_le_add_iff_left α).mpr (le_of_lt x₂.2))) _).symm
    let toHom : (towerObj G (α + o)).carrier →* (towerObj H (β + o)).carrier :=
      (limitLift hoα (towerSys G (α + o)) toFunSys htoFun_compat).comp
        (SmallGroup.castEquiv (towerObj_limit G (α + o) hoα)).toMonoidHom
    let invHom : (towerObj H (β + o)).carrier →* (towerObj G (α + o)).carrier :=
      (limitLift hoβ (towerSys H (β + o)) invFunSys hinvFun_compat).comp
        (SmallGroup.castEquiv (towerObj_limit H (β + o) hoβ)).toMonoidHom
    have htoHom_z : ∀ z : Set.Iio (α + o),
        toHom.comp (towerMap G (le_of_lt z.2)) = toFunSys z := by
      intro z
      apply MonoidHom.ext
      intro a
      change (limitLift hoα (towerSys G (α + o)) toFunSys htoFun_compat)
        (((SmallGroup.castEquiv (towerObj_limit G (α + o) hoα)).toMonoidHom.comp
          (towerMap G (le_of_lt z.2))) a) = toFunSys z a
      rw [towerMap_limit G (α + o) hoα z]
      exact DFunLike.congr_fun (limitLift_comp_limitMap hoα (towerSys G (α + o)) toFunSys htoFun_compat z) a
    have hinvHom_w : ∀ w : Set.Iio (β + o),
        invHom.comp (towerMap H (le_of_lt w.2)) = invFunSys w := by
      intro w
      apply MonoidHom.ext
      intro b
      change (limitLift hoβ (towerSys H (β + o)) invFunSys hinvFun_compat)
        (((SmallGroup.castEquiv (towerObj_limit H (β + o) hoβ)).toMonoidHom.comp
          (towerMap H (le_of_lt w.2))) b) = invFunSys w b
      rw [towerMap_limit H (β + o) hoβ w]
      exact DFunLike.congr_fun (limitLift_comp_limitMap hoβ (towerSys H (β + o)) invFunSys hinvFun_compat w) b
    have htoHom_x : ∀ x : Set.Iio o,
        toHom.comp (towerMap G ((add_le_add_iff_left α).mpr (le_of_lt x.2))) =
          (towerMap H ((add_le_add_iff_left β).mpr (le_of_lt x.2))).comp (iso_lt x).toMonoidHom := by
      intro x
      have hxlt : α + x.1 < α + o := (add_lt_add_iff_left α).mpr x.2
      have h1 := htoHom_z ⟨α + x.1, hxlt⟩
      have hsub : α + x.1 - α = x.1 := Ordinal.add_sub_cancel α x.1
      rw [h1]
      have htr : ∀ {x' : Set.Iio o} (hx : x' = x) (hle : α + x.1 ≤ α + x'.1),
          ((towerMap H ((add_le_add_iff_left β).mpr (le_of_lt x'.2))).comp
            (iso_lt x').toMonoidHom).comp (towerMap G hle) =
          (towerMap H ((add_le_add_iff_left β).mpr (le_of_lt x.2))).comp (iso_lt x).toMonoidHom := by
        intro x' hx hle; subst hx
        rw [towerMap_id, MonoidHom.comp_id]
      exact htr (Subtype.ext hsub) (ord_le_add_sub (α + x.1) α)
    have hinvHom_x : ∀ x : Set.Iio o,
        invHom.comp (towerMap H ((add_le_add_iff_left β).mpr (le_of_lt x.2))) =
          (towerMap G ((add_le_add_iff_left α).mpr (le_of_lt x.2))).comp (iso_lt x).symm.toMonoidHom := by
      intro x
      have hxlt : β + x.1 < β + o := (add_lt_add_iff_left β).mpr x.2
      have h1 := hinvHom_w ⟨β + x.1, hxlt⟩
      have hsub : β + x.1 - β = x.1 := Ordinal.add_sub_cancel β x.1
      rw [h1]
      have htr : ∀ {x' : Set.Iio o} (hx : x' = x) (hle : β + x.1 ≤ β + x'.1),
          ((towerMap G ((add_le_add_iff_left α).mpr (le_of_lt x'.2))).comp
            (iso_lt x').symm.toMonoidHom).comp (towerMap H hle) =
          (towerMap G ((add_le_add_iff_left α).mpr (le_of_lt x.2))).comp (iso_lt x).symm.toMonoidHom := by
        intro x' hx hle; subst hx
        rw [towerMap_id, MonoidHom.comp_id]
      exact htr (Subtype.ext hsub) (ord_le_add_sub (β + x.1) β)
    have hleft : invHom.comp toHom = MonoidHom.id _ := by
      have hcast := towerObj_limit G (α + o) hoα
      suffices h1 : ((invHom.comp toHom).comp (SmallGroup.castEquiv hcast).symm.toMonoidHom) =
          (MonoidHom.id _).comp (SmallGroup.castEquiv hcast).symm.toMonoidHom by
        ext a
        have h2 := DFunLike.congr_fun h1 (SmallGroup.castEquiv hcast a)
        simpa [MonoidHom.comp_apply] using h2
      apply limit_hom_ext hoα (towerSys G (α + o))
      intro z
      have hml' : (SmallGroup.castEquiv hcast).symm.toMonoidHom.comp
          (limitMap (α + o) hoα (towerSys G (α + o)) z) =
          towerMap G (le_of_lt z.2) := by
        rw [← towerMap_limit G (α + o) hoα z]
        apply MonoidHom.ext
        intro a
        change (SmallGroup.castEquiv hcast).symm (SmallGroup.castEquiv hcast (towerMap G (le_of_lt z.2) a)) = _
        exact (SmallGroup.castEquiv hcast).symm_apply_apply _
      apply MonoidHom.ext
      intro (a : (towerObj G z.1).carrier)
      change invHom (toHom (((SmallGroup.castEquiv hcast).symm.toMonoidHom.comp
          (limitMap (α + o) hoα (towerSys G (α + o)) z)) a)) =
        ((SmallGroup.castEquiv hcast).symm.toMonoidHom.comp
          (limitMap (α + o) hoα (towerSys G (α + o)) z)) a
      rw [hml']
      have htz : invHom (toHom (towerMap G (le_of_lt z.2) a)) = invHom (toFunSys z a) :=
        congrArg invHom (DFunLike.congr_fun (htoHom_z z) a)
      refine htz.trans ?_
      change invHom (towerMap H ((add_le_add_iff_left β).mpr (le_of_lt (ord_sub_lt_of_lt_add ho.bot_lt z.2)))
        (iso_lt ⟨z.1 - α, ord_sub_lt_of_lt_add ho.bot_lt z.2⟩ (towerMap G (ord_le_add_sub z.1 α) a))) =
        towerMap G (le_of_lt z.2) a
      have hix := DFunLike.congr_fun (hinvHom_x ⟨z.1 - α, ord_sub_lt_of_lt_add ho.bot_lt z.2⟩)
        (iso_lt ⟨z.1 - α, ord_sub_lt_of_lt_add ho.bot_lt z.2⟩ (towerMap G (ord_le_add_sub z.1 α) a))
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hix
      rw [hix]
      exact (DFunLike.congr_fun (towerMap_comp G (ord_le_add_sub z.1 α)
        ((add_le_add_iff_left α).mpr (le_of_lt (ord_sub_lt_of_lt_add ho.bot_lt z.2)))) a).symm
    have hright : toHom.comp invHom = MonoidHom.id _ := by
      have hcast := towerObj_limit H (β + o) hoβ
      suffices h1 : ((toHom.comp invHom).comp (SmallGroup.castEquiv hcast).symm.toMonoidHom) =
          (MonoidHom.id _).comp (SmallGroup.castEquiv hcast).symm.toMonoidHom by
        ext a
        have h2 := DFunLike.congr_fun h1 (SmallGroup.castEquiv hcast a)
        simpa [MonoidHom.comp_apply] using h2
      apply limit_hom_ext hoβ (towerSys H (β + o))
      intro w
      have hml' : (SmallGroup.castEquiv hcast).symm.toMonoidHom.comp
          (limitMap (β + o) hoβ (towerSys H (β + o)) w) =
          towerMap H (le_of_lt w.2) := by
        rw [← towerMap_limit H (β + o) hoβ w]
        apply MonoidHom.ext
        intro b
        change (SmallGroup.castEquiv hcast).symm (SmallGroup.castEquiv hcast (towerMap H (le_of_lt w.2) b)) = _
        exact (SmallGroup.castEquiv hcast).symm_apply_apply _
      apply MonoidHom.ext
      intro (b : (towerObj H w.1).carrier)
      change toHom (invHom (((SmallGroup.castEquiv hcast).symm.toMonoidHom.comp
          (limitMap (β + o) hoβ (towerSys H (β + o)) w)) b)) =
        ((SmallGroup.castEquiv hcast).symm.toMonoidHom.comp
          (limitMap (β + o) hoβ (towerSys H (β + o)) w)) b
      rw [hml']
      have hiw : toHom (invHom (towerMap H (le_of_lt w.2) b)) = toHom (invFunSys w b) :=
        congrArg toHom (DFunLike.congr_fun (hinvHom_w w) b)
      refine hiw.trans ?_
      change toHom (towerMap G ((add_le_add_iff_left α).mpr (le_of_lt (ord_sub_lt_of_lt_add ho.bot_lt w.2)))
        ((iso_lt ⟨w.1 - β, ord_sub_lt_of_lt_add ho.bot_lt w.2⟩).symm (towerMap H (ord_le_add_sub w.1 β) b))) =
        towerMap H (le_of_lt w.2) b
      have htx := DFunLike.congr_fun (htoHom_x ⟨w.1 - β, ord_sub_lt_of_lt_add ho.bot_lt w.2⟩)
        ((iso_lt ⟨w.1 - β, ord_sub_lt_of_lt_add ho.bot_lt w.2⟩).symm (towerMap H (ord_le_add_sub w.1 β) b))
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at htx
      rw [htx]
      exact (DFunLike.congr_fun (towerMap_comp H (ord_le_add_sub w.1 β)
        ((add_le_add_iff_left β).mpr (le_of_lt (ord_sub_lt_of_lt_add ho.bot_lt w.2)))) b).symm
    let topIso : (towerObj G (α + o)).carrier ≃* (towerObj H (β + o)).carrier :=
      { toFun := toHom
        invFun := invHom
        left_inv := fun a => DFunLike.congr_fun hleft a
        right_inv := fun b => DFunLike.congr_fun hright b
        map_mul' := map_mul toHom }
    let iso' : ∀ x : Set.Iic o,
        (towerObj G (α + x.1)).carrier ≃* (towerObj H (β + x.1)).carrier := fun x =>
      if h : x.1 < o then iso_lt ⟨x.1, h⟩
      else
        have hxeq : x.1 = o := le_antisymm (Set.mem_Iic.mp x.2) (le_of_not_gt h)
        ((SmallGroup.castEquiv (congrArg (fun t => towerObj G (α + t)) hxeq)).trans topIso).trans
          (SmallGroup.castEquiv (congrArg (fun t => towerObj H (β + t)) hxeq)).symm
    have hiso'_lt : ∀ (x : Set.Iic o) (hx : x.1 < o),
        iso' x = iso_lt ⟨x.1, hx⟩ := fun x hx => dif_pos hx
    have hiso'_top : iso' ⟨o, Set.mem_Iic.mpr le_rfl⟩ = topIso := by
      dsimp only [iso']
      rw [dif_neg (lt_irrefl o)]
      ext a; rfl
    refine ⟨{
      iso := iso'
      comm := fun {x y} hxy => by
        by_cases hy : y.1 < o
        · have hx : x.1 < o := lt_of_le_of_lt hxy hy
          rw [hiso'_lt y hy, hiso'_lt x hx]
          exact hiso_lt_comm (x := ⟨x.1, hx⟩) (y := ⟨y.1, hy⟩) hxy
        · have hyeq : y = ⟨o, Set.mem_Iic.mpr le_rfl⟩ :=
            Subtype.ext (le_antisymm (Set.mem_Iic.mp y.2) (le_of_not_gt hy))
          subst hyeq
          by_cases hx : x.1 < o
          · rw [hiso'_top, hiso'_lt x hx]
            exact htoHom_x ⟨x.1, hx⟩
          · have hxeq : x = ⟨o, Set.mem_Iic.mpr le_rfl⟩ :=
              Subtype.ext (le_antisymm (Set.mem_Iic.mp x.2) (le_of_not_gt hx))
            subst hxeq
            rw [towerMap_id, towerMap_id]; rfl
      iso_succ := fun δ h => by
        have hlt : Order.succ δ < o := by
          rcases lt_or_eq_of_le h with hlt | heq
          · exact hlt
          · exact absurd (heq ▸ ho.isSuccPrelimit) (Order.not_isSuccPrelimit_succ δ)
        rw [hiso'_lt _ hlt, hiso'_lt _ (lt_of_le_of_lt (Order.le_succ δ) hlt)]
        have h1 := (S ⟨Order.succ δ, hlt⟩).iso_succ δ le_rfl
        have h2 : (S ⟨Order.succ δ, hlt⟩).iso ⟨δ, Set.mem_Iic.mpr (Order.le_succ δ)⟩ =
            iso_lt ⟨δ, lt_of_le_of_lt (Order.le_succ δ) hlt⟩ :=
          hiso_compat (x := ⟨δ, lt_of_le_of_lt (Order.le_succ δ) hlt⟩)
            (y := ⟨Order.succ δ, hlt⟩) (Order.le_succ δ)
        rwa [h2] at h1 }, ?_⟩
    change iso' ⟨0, Set.mem_Iic.mpr bot_le⟩ = e0
    rw [hiso'_lt ⟨0, Set.mem_Iic.mpr bot_le⟩ ho.bot_lt]
    exact hS0 ⟨0, ho.bot_lt⟩

lemma converges_iff_towerObj (G H : SmallGroup.{u}) :
    Converges G H ↔ ∃ α β : Ordinal.{u}, Nonempty ((towerObj G α).carrier ≃* (towerObj H β).carrier) := by
  constructor
  · rintro ⟨α, β, TG, TH, ⟨e⟩⟩
    have hG : TG.obj ⟨α, Set.mem_Iic.mpr le_rfl⟩ = towerObj G α := towerObj_eq_of_tower TG le_rfl
    have hH : TH.obj ⟨β, Set.mem_Iic.mpr le_rfl⟩ = towerObj H β := towerObj_eq_of_tower TH le_rfl
    exact ⟨α, β, ⟨((SmallGroup.castEquiv hG).symm.trans e).trans (SmallGroup.castEquiv hH)⟩⟩
  · rintro ⟨α, β, ⟨e⟩⟩
    exact ⟨α, β, theTower G α, theTower H β, ⟨e⟩⟩

lemma converges_equivalence : Equivalence (Converges.{u}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G
    rw [converges_iff_towerObj]
    exact ⟨0, 0, ⟨MulEquiv.refl _⟩⟩
  · intro G H h
    rw [converges_iff_towerObj] at h ⊢
    rcases h with ⟨α, β, ⟨e⟩⟩
    exact ⟨β, α, ⟨e.symm⟩⟩
  · intro A B C hAB hBC
    rw [converges_iff_towerObj] at hAB hBC ⊢
    rcases hAB with ⟨α, β, ⟨e₁⟩⟩
    rcases hBC with ⟨γ, δ, ⟨e₂⟩⟩
    let m : Ordinal.{u} := max β γ
    obtain ⟨S₁, _⟩ := shiftIso_exists e₁ (m - β)
    obtain ⟨S₂, _⟩ := shiftIso_exists e₂ (m - γ)
    have hβm : β + (m - β) = m := Ordinal.add_sub_cancel_of_le (le_max_left β γ)
    have hγm : γ + (m - γ) = m := Ordinal.add_sub_cancel_of_le (le_max_right β γ)
    refine ⟨α + (m - β), δ + (m - γ), ⟨?_⟩⟩
    exact ((S₁.iso ⟨m - β, Set.mem_Iic.mpr le_rfl⟩).trans
      ((SmallGroup.castEquiv (congrArg (towerObj B) hβm)).trans
        (SmallGroup.castEquiv (congrArg (towerObj B) hγm)).symm)).trans
      (S₂.iso ⟨m - γ, Set.mem_Iic.mpr le_rfl⟩)

/-- If `MulAut G` and `MulAut H` are complete and `Converges G H`, then `MulAut G ≃* MulAut H`. -/
lemma mulAut_iso_of_converges {G H : SmallGroup.{u}}
    (h1 : Function.Bijective (MulAut.conj (G := MulAut G.carrier)))
    (h2 : Function.Bijective (MulAut.conj (G := MulAut H.carrier)))
    (hconv : Converges G H) :
    Nonempty (MulAut G.carrier ≃* MulAut H.carrier) := by
  rw [converges_iff_towerObj] at hconv
  rcases hconv with ⟨α, β, ⟨e⟩⟩
  obtain ⟨S, _⟩ := shiftIso_exists e 1
  have hIso1 : (towerObj G (α + 1)).carrier ≃* (towerObj H (β + 1)).carrier :=
    S.iso ⟨1, Set.mem_Iic.mpr le_rfl⟩
  have hG1_eq : towerObj G 1 = ⟨MulAut G.carrier⟩ := by
    have h1eq : (1 : Ordinal.{u}) = Order.succ 0 := by rw [Order.succ_eq_add_one, zero_add]
    have h0 := towerObj_zero G
    rw [h1eq, towerObj_succ G 0, h0]
  have hH1_eq : towerObj H 1 = ⟨MulAut H.carrier⟩ := by
    have h1eq : (1 : Ordinal.{u}) = Order.succ 0 := by rw [Order.succ_eq_add_one, zero_add]
    have h0 := towerObj_zero H
    rw [h1eq, towerObj_succ H 0, h0]
  let eG1 : (towerObj G 1).carrier ≃* MulAut G.carrier := SmallGroup.castEquiv hG1_eq
  let eH1 : (towerObj H 1).carrier ≃* MulAut H.carrier := SmallGroup.castEquiv hH1_eq
  have hcompG1 : Function.Bijective (MulAut.conj (G := (towerObj G 1).carrier)) := by
    have hc : (mulAutCongr eG1).toMonoidHom.comp (MulAut.conj (G := (towerObj G 1).carrier)) =
        (MulAut.conj (G := MulAut G.carrier)).comp eG1.toMonoidHom := by
      apply MonoidHom.ext
      intro a
      exact mulAutCongr_conj eG1 a
    have hbij : Function.Bijective
        ((mulAutCongr eG1).toMonoidHom.comp (MulAut.conj (G := (towerObj G 1).carrier))) := by
      rw [hc]; exact h1.comp eG1.bijective
    exact (Function.Bijective.of_comp_iff' (mulAutCongr eG1).bijective _).mp hbij
  have hcompH1 : Function.Bijective (MulAut.conj (G := (towerObj H 1).carrier)) := by
    have hc : (mulAutCongr eH1).toMonoidHom.comp (MulAut.conj (G := (towerObj H 1).carrier)) =
        (MulAut.conj (G := MulAut H.carrier)).comp eH1.toMonoidHom := by
      apply MonoidHom.ext
      intro a
      exact mulAutCongr_conj eH1 a
    have hbij : Function.Bijective
        ((mulAutCongr eH1).toMonoidHom.comp (MulAut.conj (G := (towerObj H 1).carrier))) := by
      rw [hc]; exact h2.comp eH1.bijective
    exact (Function.Bijective.of_comp_iff' (mulAutCongr eH1).bijective _).mp hbij
  have h1leα : (1 : Ordinal.{u}) ≤ α + 1 := by
    calc (1 : Ordinal.{u}) = 0 + 1 := (zero_add 1).symm
      _ ≤ α + 1 := add_le_add_left (bot_le : (0 : Ordinal.{u}) ≤ α) 1
  have h1leβ : (1 : Ordinal.{u}) ≤ β + 1 := by
    calc (1 : Ordinal.{u}) = 0 + 1 := (zero_add 1).symm
      _ ≤ β + 1 := add_le_add_left (bot_le : (0 : Ordinal.{u}) ≤ β) 1
  let eG_col : (towerObj G 1).carrier ≃* (towerObj G (α + 1)).carrier :=
    MulEquiv.ofBijective (towerMap G h1leα) (towerMap_bijective_of_complete G hcompG1 (α + 1) h1leα)
  let eH_col : (towerObj H 1).carrier ≃* (towerObj H (β + 1)).carrier :=
    MulEquiv.ofBijective (towerMap H h1leβ) (towerMap_bijective_of_complete H hcompH1 (β + 1) h1leβ)
  exact ⟨((eG1.symm.trans eG_col).trans hIso1).trans (eH_col.symm.trans eH1)⟩

/-- If `MulAut G` and `MulAut H` are complete and `Relation.EqvGen Converges G H`, then
`MulAut G ≃* MulAut H`. -/
lemma mulAut_iso_of_eqvGen_converges {X : Type u} {g₁ g₂ : Group X}
    (h1 : Function.Bijective (MulAut.conj (G := @MulAut X g₁.toMul)))
    (h2 : Function.Bijective (MulAut.conj (G := @MulAut X g₂.toMul)))
    (hrel : (convergesSetoid X).r g₁ g₂) :
    Nonempty (@MulAut X g₁.toMul ≃* @MulAut X g₂.toMul) := by
  have hconv : Converges (@SmallGroup.mk X g₁) (@SmallGroup.mk X g₂) := by
    clear h1 h2
    induction hrel with
    | rel a b hab => exact hab
    | refl a => exact converges_equivalence.1 _
    | symm a b _ ih => exact converges_equivalence.2 ih
    | trans a b c _ _ ih1 ih2 => exact converges_equivalence.3 ih1 ih2
  exact mulAut_iso_of_converges (G := @SmallGroup.mk X g₁) (H := @SmallGroup.mk X g₂) h1 h2 hconv

/-- Upper bound: `#(Quotient (convergesSetoid X)) ≤ 2 ^ #X` for every infinite `X`. -/
lemma card_quotient_le (X : Type u) [Infinite X] :
    Cardinal.mk (Quotient (convergesSetoid X)) ≤ 2 ^ Cardinal.mk X := by
  let mulTable : Group X → (X × X → X) := fun g p => @HMul.hMul X X X (@instHMul X g.toMul) p.1 p.2
  have hmul_inj : Function.Injective mulTable := by
    intro g₁ g₂ htab
    exact Group.ext (funext fun a => funext fun b => congrFun htab (a, b))
  have hκ : Cardinal.aleph0 ≤ Cardinal.mk X := Cardinal.aleph0_le_mk X
  calc Cardinal.mk (Quotient (convergesSetoid X))
      ≤ Cardinal.mk (Group X) := Cardinal.mk_le_of_surjective Quotient.exists_rep
    _ ≤ Cardinal.mk (X × X → X) := Cardinal.mk_le_of_injective hmul_inj
    _ = (Cardinal.mk X) ^ (Cardinal.mk (X × X)) := by rw [Cardinal.mk_arrow]; simp
    _ = (Cardinal.mk X) ^ (Cardinal.mk X * Cardinal.mk X) := by
        rw [Cardinal.mk_prod]; simp
    _ = (Cardinal.mk X) ^ (Cardinal.mk X) := by rw [Cardinal.mul_eq_self hκ]
    _ ≤ (2 ^ Cardinal.mk X) ^ (Cardinal.mk X) :=
        Cardinal.power_le_power_right (le_of_lt (Cardinal.cantor (Cardinal.mk X)))
    _ = 2 ^ (Cardinal.mk X * Cardinal.mk X) := (Cardinal.power_mul (a := 2)).symm
    _ = 2 ^ Cardinal.mk X := by rw [Cardinal.mul_eq_self hκ]


section FinalAssembly

/-- Canonical isomorphism between `MulAut` of the transported group on `X` and `MulAut A`. -/
def mulAutTransport {A X : Type u} [Group A] (e : X ≃ A) :
    @MulAut X e.group.toMul ≃* MulAut A :=
  @mulAutCongr X A e.group _ e.mulEquiv

lemma isComplete_mulAut_transport {A X : Type u} [Group A] (e : X ≃ A)
    (hA : IsComplete (MulAut A)) :
    Function.Bijective (MulAut.conj (G := @MulAut X e.group.toMul)) :=
  isComplete_of_mulEquiv (mulAutTransport e).symm hA

def mulAut_iso_of_transport {A B X : Type u} [Group A] [Group B]
    (e₁ : X ≃ A) (e₂ : X ≃ B)
    (h : @MulAut X e₁.group.toMul ≃* @MulAut X e₂.group.toMul) :
    MulAut A ≃* MulAut B :=
  ((mulAutTransport e₁).symm.trans h).trans (mulAutTransport e₂)

lemma card_toType_eq (o : Ordinal.{u}) : Cardinal.mk o.ToType = o.card := by
  rw [← Ordinal.card_type (· < · : o.ToType → o.ToType → Prop), Ordinal.type_toType]

/-- Main theorem: for every infinite carrier `X : Type u`, `#(Quotient (convergesSetoid X)) = 2 ^ #X`. -/
lemma main_proof :
    ∀ (X : Type u) [Infinite X],
      Cardinal.mk (Quotient (convergesSetoid X)) = 2 ^ Cardinal.mk X := by
  intro X _
  apply le_antisymm (card_quotient_le X)
  set κ : Cardinal.{u} := Cardinal.mk X
  have hκ_inf : Cardinal.aleph0 ≤ κ := Cardinal.aleph0_le_mk X
  let I : Type u := κ.ord.ToType
  have hI_card : Cardinal.mk I = κ := by
    dsimp only [I]
    rw [card_toType_eq, Cardinal.card_ord]
  have hI_inf : Infinite I := Cardinal.infinite_iff.mpr (hI_card.symm ▸ hκ_inf)
  have hsum_card : Cardinal.mk (I ⊕ I) = Cardinal.mk I := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, hI_card, Cardinal.add_eq_self hκ_inf]
  let eSplit : I ⊕ I ≃ I := (Cardinal.eq.mp hsum_card).some
  -- Family of `κ` pairwise non-isomorphic simple nonabelian groups of size `≤ κ`
  let αOf : I → Ordinal.{u} := fun i => (Ordinal.ToType.mk.symm i).1
  let M : I → Type u := fun i => PSL2 (EucFld (αOf i))
  have hM_simple : ∀ i : I, IsSimpleGroup (M i) := fun i => isSimpleGroup_psl2 (EucFld (αOf i))
  have hM_nonab : ∀ i : I, Nonabelian (M i) := fun i => psl2_nonabelian
  have hM_nt : ∀ i : I, Nontrivial (M i) := fun i => (hM_simple i).toNontrivial
  have hM_noniso : ∀ i j : I, Nonempty (M i ≃* M j) → i = j := by
    intro i j ⟨φ⟩
    have hR : Nonempty (EucFld (αOf i) ≃+* EucFld (αOf j)) :=
      ringEquiv_of_psl2_iso (eucFld_isEuclidean (αOf i)) (eucFld_isEuclidean (αOf j)) φ
    have hα : αOf i = αOf j := ord_eq_of_eucFld_ringEquiv hR
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext hα)
  have hM_card : ∀ i : I, Cardinal.mk (M i) ≤ κ := by
    intro i
    have hlt : αOf i < κ.ord := (Ordinal.ToType.mk.symm i).2
    have hcard_lt : (αOf i).card < κ := Cardinal.lt_ord.mp hlt
    have hto_le : Cardinal.mk (αOf i).ToType ≤ κ := by
      rw [card_toType_eq]; exact le_of_lt hcard_lt
    have hE_le : Cardinal.mk (EucFld (αOf i)) ≤ κ :=
      le_trans (card_eucFld_le (αOf i)) (max_le hκ_inf hto_le)
    exact le_trans (card_psl2_le (EucFld (αOf i))) (max_le hκ_inf hE_le)
  -- Map each subset `T : Set I` to a subset `S T : Set I` of cardinality `κ`
  let S : Set I → Set I := fun T =>
    (eSplit '' (Sum.inl '' Set.univ)) ∪ (eSplit '' (Sum.inr '' T))
  have hS_inj : Function.Injective S := by
    intro T₁ T₂ hEq
    ext t
    have hmem : ∀ T : Set I, eSplit (Sum.inr t) ∈ S T ↔ t ∈ T := by
      intro T
      constructor
      · rintro (⟨_, ⟨a, _, rfl⟩, heq⟩ | ⟨_, ⟨a, ha, rfl⟩, heq⟩)
        · exact absurd (eSplit.injective heq) (by simp)
        · exact (Sum.inr.inj (eSplit.injective heq)) ▸ ha
      · intro ht
        exact Or.inr ⟨Sum.inr t, ⟨t, ht, rfl⟩, rfl⟩
    rw [← hmem T₁, ← hmem T₂, hEq]
  have hS_card : ∀ T : Set I, Cardinal.mk (S T) = κ := by
    intro T
    apply le_antisymm
    · exact le_trans (Cardinal.mk_subtype_le _) hI_card.le
    · let emb : I → S T := fun i => ⟨eSplit (Sum.inl i), Or.inl ⟨Sum.inl i, ⟨i, trivial, rfl⟩, rfl⟩⟩
      have hemb : Function.Injective emb := fun a b h =>
        Sum.inl.inj (eSplit.injective (congrArg Subtype.val h))
      rw [← hI_card]
      exact Cardinal.mk_le_of_injective hemb
  have hS_inf : ∀ T : Set I, Infinite (S T) := fun T =>
    Cardinal.infinite_iff.mpr (by rw [hS_card T]; exact hκ_inf)
  -- For each `T : Set I`, transport `weakProd (fun i : S T => M i.1)` onto `X`
  have hW_card : ∀ T : Set I, Cardinal.mk (weakProd (fun i : S T => M i.1)) = Cardinal.mk X := by
    intro T
    have _ : Infinite (S T) := hS_inf T
    rw [card_weakProd (fun i : S T => M i.1) (fun i => hM_nt i.1)
      (fun i => by rw [hS_card T]; exact hM_card i.1), hS_card T]
  let eOf : ∀ T : Set I, X ≃ weakProd (fun i : S T => M i.1) :=
    fun T => (Cardinal.eq.mp (hW_card T)).some.symm
  let grpOf : Set I → Group X := fun T => (eOf T).group
  have hAutIso : ∀ T : Set I,
      MulAut (weakProd (fun i : S T => M i.1)) ≃* (∀ i : S T, MulAut (M i.1)) := by
    intro T
    have _ : ∀ i : S T, IsSimpleGroup (M i.1) := fun i => hM_simple i.1
    exact autWeakProdIso (fun i : S T => M i.1) (fun i => hM_nonab i.1)
      (fun i j h => Subtype.ext (hM_noniso i.1 j.1 h))
  have hComp : ∀ T : Set I,
      Function.Bijective (MulAut.conj (G := @MulAut X (grpOf T).toMul)) := by
    intro T
    have _ : ∀ i : S T, IsSimpleGroup (M i.1) := fun i => hM_simple i.1
    have hpi : IsComplete (∀ i : S T, MulAut (M i.1)) :=
      isComplete_piMulAut (fun i : S T => M i.1) (fun i => hM_nonab i.1)
        (fun i j h => Subtype.ext (hM_noniso i.1 j.1 h))
    have hw : IsComplete (MulAut (weakProd (fun i : S T => M i.1))) :=
      isComplete_of_mulEquiv (hAutIso T).symm hpi
    exact isComplete_mulAut_transport (eOf T) hw
  let Φ : Set I → Quotient (convergesSetoid X) :=
    fun T => Quotient.mk (convergesSetoid X) (grpOf T)
  have hΦ_inj : Function.Injective Φ := by
    intro T₁ T₂ hEq
    have hrel : (convergesSetoid X).r (grpOf T₁) (grpOf T₂) := Quotient.exact hEq
    obtain ⟨hAutX⟩ := mulAut_iso_of_eqvGen_converges (hComp T₁) (hComp T₂) hrel
    have hAutW : MulAut (weakProd (fun i : S T₁ => M i.1)) ≃*
        MulAut (weakProd (fun i : S T₂ => M i.1)) :=
      mulAut_iso_of_transport (eOf T₁) (eOf T₂) hAutX
    have hPiIso : (∀ i : S T₁, MulAut (M i.1)) ≃* (∀ j : S T₂, MulAut (M j.1)) :=
      ((hAutIso T₁).symm.trans hAutW).trans (hAutIso T₂)
    have hST : S T₁ = S T₂ := subset_eq_of_piMulAut_iso M hM_nonab hM_noniso hPiIso
    exact hS_inj hST
  calc 2 ^ κ = 2 ^ Cardinal.mk I := by rw [hI_card]
    _ = Cardinal.mk (Set I) := (Cardinal.mk_set).symm
    _ ≤ Cardinal.mk (Quotient (convergesSetoid X)) := Cardinal.mk_le_of_injective hΦ_inj

end FinalAssembly


end

end OMA.P_mo_308218

theorem OMA.solution : type_of% @OMA.S_mo_308218.main :=
  @OMA.P_mo_308218.main_proof
