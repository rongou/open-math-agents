import OMAStatements.S_mo_337937

-- Credit: @bigdegenenergy.
open scoped TensorProduct
open OMA.S_mo_337937

namespace OMA.R_mo_337937_R1

/-- A bounded spanning subfamily of the simultaneous endomorphism tuples. -/
def H1 : Prop :=
  ∀ (n : ℕ) (d : Fin 4 → ℕ) (ι : Type) (A : ι → Endomorphisms n d),
    ∃ (k : ℕ) (s : Fin k → ι),
      k ≤ Module.finrank ℝ (Endomorphisms n d) ∧
      Submodule.span ℝ (Set.range (A ∘ s)) = Submodule.span ℝ (Set.range A)

/-- Compatible actions extend to the generated group, with the same intertwiners. -/
def H2 : Prop :=
  ∀ (n : ℕ) (d : Fin 4 → ℕ) (ι : Type) (e : Splitting n d) (p : ι → Actions n d),
    (∀ i, Compatible e (p i)) →
    let K := Subgroup.closure (Set.range fun i => (p i).1)
    ∃ σ : (j : Fin 4) → K →* Coordinates (d j) ≃ₗ[ℝ] Coordinates (d j),
      (∀ g : K, Compatible e (g.val, fun j => σ j g)) ∧
      (∀ (i : ι) (g : K), g.val = (p i).1 → ∀ j, σ j g = (p i).2 j) ∧
      (∀ u : Coordinates n ≃ₗ[ℝ] Coordinates (d 1),
        (∀ i, Intertwines u (p i)) → ∀ g : K, Intertwines u (g.val, fun j => σ j g))

/-- Trace, off-diagonal sums, traceless diagonal, and off-diagonal differences
provide the four blocks for the two tetrahedral generators. -/
def H3 : Prop :=
  ∃ (e : Splitting 3 tetraDims) (p : Bool → Actions 3 tetraDims),
    (p true).1 = tetraCycle ∧ (p false).1 = tetraFlip ∧
    HasParity e ∧ (∀ i, Compatible e (p i)) ∧
    IrreducibleFamily (fun i => (p i).1) ∧ (∀ j, IrreducibleFamily (fun i => (p i).2 j)) ∧
    (∃ u, ∀ i, Intertwines u (p i))

/-- Normal form from two commuting half-turns and a cyclic permutation of the axes. -/
def H4 : Prop :=
  ∀ g : tetrahedralGroup, ∃ (a b : Fin 2) (c : Fin 3),
    g.val = tetraFlip ^ a.val * (tetraCycle * tetraFlip * tetraCycle⁻¹) ^ b.val *
      tetraCycle ^ c.val

lemma block_surj {n : ℕ} {d : Fin 4 → ℕ} (e : Splitting n d) (j : Fin 4) :
    Function.Surjective (fun t => e t j) := by
  intro y
  refine ⟨e.symm (Pi.single j y), ?_⟩
  change e (e.symm (Pi.single j y)) j = y
  rw [e.apply_symm_apply, Pi.single_eq_same]

private lemma orbit_of_irred {G M : Type} [Group G] [AddCommGroup M] [Module ℝ M]
    (ρ : G →* M ≃ₗ[ℝ] M) (h : IrreducibleFamily ρ) : OrbitTest ρ := by
  intro x hx ℓ hℓ
  let U := Submodule.span ℝ (Set.range fun g : G => ρ g x)
  have hinv (g : G) (y : M) (hy : y ∈ U) : ρ g y ∈ U := by
    refine Submodule.span_induction (p := fun y _ => ρ g y ∈ U) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨a, rfl⟩
      refine Submodule.subset_span ⟨g * a, ?_⟩
      change ρ (g * a) x = ρ g (ρ a x)
      rw [map_mul]; rfl
    · rw [map_zero]; exact U.zero_mem
    · intro a b _ _ ha hb
      rw [map_add]; exact U.add_mem ha hb
    · intro r a _ ha
      rw [map_smul]; exact U.smul_mem r ha
  have hxU : x ∈ U := by
    refine Submodule.subset_span ⟨1, ?_⟩
    change ρ 1 x = x
    rw [map_one]; rfl
  have ht : U = ⊤ := (h U hinv).resolve_left (fun hb => hx (by simpa [hb] using hxU))
  by_contra! hz
  have hk : U ≤ LinearMap.ker ℓ := Submodule.span_le.mpr (by
    rintro _ ⟨g, rfl⟩
    exact LinearMap.mem_ker.mpr (hz g))
  apply hℓ
  ext y
  exact LinearMap.mem_ker.mp (hk (by simp [ht] : y ∈ U))

private lemma irred_of_orbit {G M : Type} [AddCommGroup M] [Module ℝ M]
    (f : G → M ≃ₗ[ℝ] M) (h : OrbitTest f) : IrreducibleFamily f := by
  intro U hU
  by_cases hu : U = ⊥
  · exact Or.inl hu
  · right
    by_contra ht
    rcases U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr ht) with ⟨ℓ, hℓ, hk⟩
    have hx : ∃ x ∈ U, x ≠ (0 : M) := by
      by_contra! hn
      exact hu ((Submodule.eq_bot_iff U).mpr hn)
    rcases hx with ⟨x, hx, hx0⟩
    rcases h x hx0 ℓ hℓ with ⟨g, hg⟩
    exact hg (LinearMap.mem_ker.mp (hk (hU g x hx)))

private lemma detect {ι κ M : Type} [AddCommGroup M] [Module ℝ M]
    (A : ι → M) (s : κ → ι)
    (hs : Submodule.span ℝ (Set.range (A ∘ s)) = Submodule.span ℝ (Set.range A))
    (L : M →ₗ[ℝ] ℝ) (h : ∃ i, L (A i) ≠ 0) : ∃ i, L (A (s i)) ≠ 0 := by
  by_contra! hz
  have hk : Submodule.span ℝ (Set.range (A ∘ s)) ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (hz i))
  rw [hs] at hk
  obtain ⟨i, hi⟩ := h
  exact hi (LinearMap.mem_ker.mp (hk (Submodule.subset_span ⟨i, rfl⟩)))

private lemma to_matrix (h1 : H1) (n : ℕ) (d : Fin 4 → ℕ) (self : Bool) :
    Realizes n d self → MatrixTest n d self := by
  rintro ⟨G, _, ρ, hn, hd, hp, σ, e, _, he, hc, hr, hb, hu⟩
  let A : G → Endomorphisms n d := fun g => ((ρ g).toLinearMap, fun j => (σ j g).toLinearMap)
  obtain ⟨k, s, hk, hs⟩ := h1 n d G A
  refine ⟨hn, hd, hp, e, k, fun i => (ρ (s i), fun j => σ j (s i)), hk, he,
    fun i => hc (s i), ?_, ?_, ?_⟩
  · intro x hx ℓ hℓ
    let E : Endomorphisms n d →ₗ[ℝ] Coordinates n := ⟨⟨fun a => a.1 x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact detect A s hs (ℓ.comp E) (orbit_of_irred ρ hr x hx ℓ hℓ)
  · intro j x hx ℓ hℓ
    let E : Endomorphisms n d →ₗ[ℝ] Coordinates (d j) :=
      ⟨⟨fun a => a.2 j x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    exact detect A s hs (ℓ.comp E) (orbit_of_irred (σ j) (hb j) x hx ℓ hℓ)
  · intro h
    obtain ⟨u, hu⟩ := hu h
    exact ⟨u, fun i => hu (s i)⟩

private lemma from_matrix (h2 : H2) (n : ℕ) (d : Fin 4 → ℕ) (self : Bool) :
    MatrixTest n d self → Realizes n d self := by
  rintro ⟨hn, hd, hp, e, k, p, _, he, hc, hr, hb, hu⟩
  let K := Subgroup.closure (Set.range fun i => (p i).1)
  let f (i : Fin k) : K := ⟨(p i).1, Subgroup.subset_closure ⟨i, rfl⟩⟩
  obtain ⟨σ, hc', hf, hext⟩ := h2 n d (Fin k) e p hc
  refine ⟨K, inferInstance, K.subtype, hn, hd, hp, σ, e, Subtype.val_injective,
    he, hc', irred_of_orbit _ ?_, fun j => irred_of_orbit _ ?_, ?_⟩
  · intro x hx ℓ hℓ
    obtain ⟨i, hi⟩ := hr x hx ℓ hℓ
    exact ⟨f i, hi⟩
  · intro x hx ℓ hℓ
    obtain ⟨i, hi⟩ := hb j x hx ℓ hℓ
    exact ⟨f i, by rw [hf i (f i) rfl j]; exact hi⟩
  · intro h
    obtain ⟨u, hu⟩ := hu h
    exact ⟨u, hext u hu⟩

private lemma not_one (d : Fin 4 → ℕ) (self : Bool) : ¬ Realizes 1 d self := by
  rintro ⟨G, _, ρ, _, _, hp, σ, e, _, he, _⟩
  have hflip (t : TensorSquare 1) : TensorProduct.comm ℝ (Coordinates 1) (Coordinates 1) t = t := by
    induction t using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add _ _ hx hy => rw [map_add, hx, hy]
    | tmul x y =>
      let v : Coordinates 1 := fun _ => 1
      have hx : x = x 0 • v := by funext i; fin_cases i; simp [v]
      have hy : y = y 0 • v := by funext i; fin_cases i; simp [v]
      rw [TensorProduct.comm_tmul, hx, hy, TensorProduct.smul_tmul_smul,
        TensorProduct.smul_tmul_smul, mul_comm (y 0) (x 0)]
  obtain ⟨t, ht⟩ := block_surj e 3 (fun _ => 1)
  change e t 3 = (fun _ => 1) at ht
  have hpar := he t 3
  rw [hflip, if_pos rfl, ht] at hpar
  have h := congrFun hpar (⟨0, hp 3⟩ : Fin (d 3))
  change (1 : ℝ) = -1 at h
  norm_num at h

private lemma tetra_example (h2 : H2) (h3 : H3) :
    RealizesOn (d := tetraDims) tetrahedralGroup.subtype true := by
  obtain ⟨e, p, hpC, hpF, he, hc, hr, hb, u, hu⟩ := h3
  have hs : Set.range (fun i => (p i).1) = {tetraCycle, tetraFlip} := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      cases i <;> simp [hpC, hpF]
    · intro ha
      rcases (show a = tetraCycle ∨ a = tetraFlip by simpa using ha) with rfl | rfl
      · exact ⟨true, hpC⟩
      · exact ⟨false, hpF⟩
  let K := Subgroup.closure (Set.range fun i => (p i).1)
  let f (i : Bool) : K := ⟨(p i).1, Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hK : K = tetrahedralGroup := congrArg Subgroup.closure hs
  have hex : RealizesOn (d := tetraDims) K.subtype true := by
    obtain ⟨σ, hc', hf, hExt⟩ := h2 3 tetraDims Bool e p hc
    refine ⟨by decide, by decide, ?_, σ, e, Subtype.val_injective, he, hc', ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;> decide
    · intro U hU
      exact hr U (fun i x hx => hU (f i) x hx)
    · intro j U hU
      apply hb j U
      intro i x hx
      change (p i).2 j x ∈ U
      rw [← hf i (f i) rfl j]
      exact hU (f i) x hx
    · intro _
      exact ⟨u, hExt u hu⟩
  rwa [hK] at hex

private lemma tetra_card (h4 : H4) : Nat.card tetrahedralGroup ≤ 12 := by
  classical
  have hh : ∀ g : tetrahedralGroup, ∃ q : Fin 2 × Fin 2 × Fin 3,
      g.val = tetraFlip ^ q.1.val * (tetraCycle * tetraFlip * tetraCycle⁻¹) ^ q.2.1.val *
        tetraCycle ^ q.2.2.val := by
    intro g
    obtain ⟨a,b,c,h⟩ := h4 g
    exact ⟨(a,b,c),h⟩
  choose f hf using hh
  have hi : Function.Injective f := by
    intro g g' H
    apply Subtype.ext
    rw [hf g, hf g', H]
  simpa [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective f hi

private lemma central {G : Type} [Group G] {n : ℕ} {d : Fin 4 → ℕ}
    (ρ : G →* Coordinates n ≃ₗ[ℝ] Coordinates n) (h : RealizesOn (d := d) ρ true)
    (z : G) (hz : ∀ g : G, z * g = g * z) (hz2 : z * z = 1) : z = 1 := by
  obtain ⟨_, _, _, σ, e, hinj, _, hc, hir, _, hu⟩ := h
  let U := LinearMap.ker ((ρ z).toLinearMap - LinearMap.id)
  have hm (x : Coordinates n) : x ∈ U ↔ ρ z x = x := by
    dsimp only [U, LinearMap.mem_ker]
    change ρ z x - x = 0 ↔ _
    exact sub_eq_zero
  have ha (x : Coordinates n) : ρ z (ρ z x) = x := by
    have H := congrArg ρ hz2
    rw [map_mul, map_one] at H
    exact LinearEquiv.congr_fun H x
  have hi (g : G) (x : Coordinates n) (hx : x ∈ U) : ρ g x ∈ U := by
    have H := congrArg ρ (hz g)
    rw [map_mul, map_mul] at H
    exact (hm _).mpr ((LinearEquiv.congr_fun H x).trans (congrArg (ρ g) ((hm _).mp hx)))
  have hid : ∀ x : Coordinates n, ρ z x = x := by
    rcases hir U hi with hb | ht
    · have hneg (x : Coordinates n) : ρ z x = -x := by
        have H : ρ z x + x ∈ U := (hm _).mpr (by rw [map_add, ha, add_comm])
        rw [hb, Submodule.mem_bot] at H
        exact eq_neg_of_add_eq_zero_left H
      have hten (t : TensorSquare n) : TensorProduct.congr (ρ z) (ρ z) t = t := by
        induction t using TensorProduct.induction_on with
        | zero => exact map_zero _
        | add _ _ hx hy => rw [map_add, hx, hy]
        | tmul x y => rw [TensorProduct.congr_tmul, hneg x, hneg y,
            TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
      have hblock (y : Coordinates (d 1)) : σ 1 z y = y := by
        obtain ⟨t, rfl⟩ := block_surj e 1 y
        exact ((hten t ▸ (hc z).2 t 1)).symm
      obtain ⟨u, hu⟩ := hu rfl
      intro x
      exact u.injective ((hu z x).trans (hblock (u x)))
    · intro x
      exact (hm x).mp (by simp [ht])
  apply hinj
  rw [map_one]
  ext x i
  exact congrFun (hid x) i

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_337937.main := by
  intro h1 h2 h3 h4
  exact ⟨fun n d self => ⟨to_matrix h1 n d self, from_matrix h2 n d self⟩,
    not_one, tetra_example h2 h3, tetra_card h4, fun _ _ _ _ ρ => central ρ⟩

end OMA.R_mo_337937_R1
