import OMAStatements.S_opg_cores_of_cayley_graphs
import Mathlib

-- Reduction opg-cores-of-cayley-graphs.R1 of Cores of Cayley graphs (cube-like case)
-- Credit: @minimumnz

namespace OMA.R_opg_cores_of_cayley_graphs_R1

open OMA.S_opg_cores_of_cayley_graphs (cay)

/-!
Layer 1: Characteristic-2 vector space arithmetic on `(ZMod 2)^k`, cubelike graph adjacency,
translation automorphisms, and linear-complement projection onto the connected component
`span_{F_2}(S \ {0})`.
-/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma zmod2_neg_eq_self (a : ZMod 2) : -a = a :=
  (eq_neg_iff_add_eq_zero.mpr (zmod2_add_self a)).symm

private lemma zmod2_sub_eq_one {a b : ZMod 2} (h : a ≠ b) : a - b = 1 := by
  have hne : a - b ≠ 0 := sub_ne_zero.mpr h
  generalize a - b = c at hne
  fin_cases c
  · exact (hne rfl).elim
  · rfl

lemma vec_neg_eq_self {k : ℕ} (x : Fin k → ZMod 2) : -x = x := by
  ext i
  exact zmod2_neg_eq_self (x i)

lemma vec_sub_eq_add {k : ℕ} (x y : Fin k → ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, vec_neg_eq_self]

lemma vec_sub_comm {k : ℕ} (x y : Fin k → ZMod 2) : x - y = y - x := by
  rw [vec_sub_eq_add, vec_sub_eq_add, add_comm]

lemma cay_adj_iff {k : ℕ} {S : Set (Fin k → ZMod 2)} {x y : Fin k → ZMod 2} :
    (cay k S).Adj x y ↔ x ≠ y ∧ x - y ∈ S := by
  simp only [cay, SimpleGraph.fromRel_adj]
  rw [vec_sub_comm y x, or_self]

lemma cay_diff_zero_eq {k : ℕ} (S : Set (Fin k → ZMod 2)) :
    cay k (S \ {0}) = cay k S := by
  ext x y
  simp only [cay_adj_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, hmem, _⟩
    exact ⟨hne, hmem⟩
  · rintro ⟨hne, hmem⟩
    exact ⟨hne, hmem, sub_ne_zero.mpr hne⟩

private def cayTranslateIso {k : ℕ} (S : Set (Fin k → ZMod 2)) (a : Fin k → ZMod 2) :
    cay k S ≃g cay k S where
  toFun x := x + a
  invFun x := x - a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, cay_adj_iff]
    have hdiff : (x + a) - (y + a) = x - y := add_sub_add_right_eq_sub x y a
    rw [hdiff]
    exact and_congr_left (fun _ => (add_left_injective a).ne_iff)

/-- Connected-subspace reduction over `F_2`: every cubelike graph `cay k S` is homomorphically
equivalent (and retracts) to a cubelike graph `cay r S₀` (`r ≤ k`) whose connection set `S₀`
satisfies `0 ∉ S₀` and spans `(ZMod 2)^r` over `ZMod 2`. -/
lemma cay_retract_to_spanning {k : ℕ} (S : Set (Fin k → ZMod 2)) :
    ∃ (r : ℕ) (S₀ : Set (Fin r → ZMod 2)),
      r ≤ k ∧
      (0 : Fin r → ZMod 2) ∉ S₀ ∧
      Submodule.span (ZMod 2) S₀ = ⊤ ∧
      Nonempty (cay k S →g cay r S₀) ∧
      Nonempty (cay r S₀ →g cay k S) := by
  let S' : Set (Fin k → ZMod 2) := S \ {0}
  let U : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) S'
  let r : ℕ := Module.finrank (ZMod 2) U
  have hr_le : r ≤ k := by
    have h1 : Module.finrank (ZMod 2) U ≤ Module.finrank (ZMod 2) (Fin k → ZMod 2) :=
      Submodule.finrank_le U
    simpa using h1
  have hfinrank_eq : Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) (Fin r → ZMod 2) := by
    simp [r]
  let eU : U ≃ₗ[ZMod 2] (Fin r → ZMod 2) :=
    LinearEquiv.ofFinrankEq U (Fin r → ZMod 2) hfinrank_eq
  rcases U.exists_isCompl with ⟨Q, hUQ⟩
  let proj : (Fin k → ZMod 2) →ₗ[ZMod 2] U := U.projectionOnto Q hUQ
  let π : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) := eU.toLinearMap.comp proj
  let ι : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := U.subtype.comp eU.symm.toLinearMap
  have hπ_on_U : ∀ u : U, π u.1 = eU u := by
    intro u
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    congr 1
    exact Submodule.projectionOnto_apply_left hUQ u
  have hπ_ι : ∀ z : Fin r → ZMod 2, π (ι z) = z := by
    intro z
    have h := hπ_on_U (eU.symm z)
    simpa [ι] using h
  let S₀ : Set (Fin r → ZMod 2) := {z | ι z ∈ S'}
  have h0_not_mem : (0 : Fin r → ZMod 2) ∉ S₀ := by
    intro h0
    have hmem : ι 0 ∈ S \ {0} := h0
    rw [map_zero] at hmem
    exact hmem.2 rfl
  have hS'_image : ∀ s ∈ S', ∃ z ∈ S₀, ι z = s := by
    intro s hs'
    have hsU : s ∈ U := Submodule.subset_span hs'
    refine ⟨eU ⟨s, hsU⟩, ?_, ?_⟩
    · change ι (eU ⟨s, hsU⟩) ∈ S'
      simp only [ι, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, Submodule.coe_subtype]
      exact hs'
    · simp [ι]
  have hspan_top : Submodule.span (ZMod 2) S₀ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    let u : U := eU.symm z
    have hu_mem : u.1 ∈ Submodule.span (ZMod 2) S' := u.2
    have htarget : z = π u.1 := by
      rw [hπ_on_U u]
      exact (eU.apply_symm_apply z).symm
    rw [htarget]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_mem
    · intro s hs'
      rcases hS'_image s hs' with ⟨w, hwS₀, hιw⟩
      rw [← hιw, hπ_ι]
      exact Submodule.subset_span hwS₀
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ c hx
  have hhom_fwd : cay k S →g cay r S₀ :=
    { toFun := π
      map_rel' := by
        intro x y hxy
        rw [← cay_diff_zero_eq S, cay_adj_iff] at hxy
        rcases hxy with ⟨hne, hdiff⟩
        rcases hS'_image (x - y) hdiff with ⟨w, hwS₀, hιw⟩
        rw [cay_adj_iff]
        have hπ_diff : π x - π y = w := by
          rw [← map_sub, ← hιw, hπ_ι]
        refine ⟨?_, ?_⟩
        · intro heq
          have hw0 : w = 0 := by rw [← hπ_diff, heq, sub_self]
          exact h0_not_mem (hw0 ▸ hwS₀)
        · rwa [hπ_diff] }
  have hhom_bwd : cay r S₀ →g cay k S :=
    { toFun := ι
      map_rel' := by
        intro z w hzw
        rw [cay_adj_iff] at hzw
        rcases hzw with ⟨hne, hdiff⟩
        rw [← cay_diff_zero_eq S, cay_adj_iff]
        have hι_inj : Function.Injective ι := fun a b hab => by
          have := congr_arg π hab
          rwa [hπ_ι, hπ_ι] at this
        refine ⟨hι_inj.ne hne, ?_⟩
        rw [← map_sub]
        exact hdiff }
  exact ⟨r, S₀, hr_le, h0_not_mem, hspan_top, ⟨hhom_fwd⟩, ⟨hhom_bwd⟩⟩

/-!
Layer 2: Finite graph core theory, automorphism inverse of bijective endomorphisms, idempotent
retraction onto an induced subgraph of `cay r S₀`, vertex-transitivity of `H`, and Welzl's
exact power-of-2 cardinality theorem `|W| = 2 ^ j`.
-/

private def iterHom {W : Type*} {H : SimpleGraph W} (f : H →g H) : ℕ → (H →g H)
  | 0 => SimpleGraph.Hom.id
  | m + 1 => f.comp (iterHom f m)

private lemma iterHom_apply_eq_perm_pow {W : Type*} {H : SimpleGraph W}
    (f : H →g H) (hf : Function.Bijective f) (m : ℕ) (w : W) :
    iterHom f m w = ((Equiv.ofBijective f hf) ^ m) w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change f (iterHom f m w) = (Equiv.ofBijective f hf) (((Equiv.ofBijective f hf) ^ m) w)
    rw [ih]
    rfl

lemma bijective_hom_has_inv {W : Type*} [Fintype W] {H : SimpleGraph W}
    (f : H →g H) (hf : Function.Bijective f) :
    ∃ g : H →g H, f.comp g = SimpleGraph.Hom.id ∧ g.comp f = SimpleGraph.Hom.id := by
  classical
  let σ : Equiv.Perm W := Equiv.ofBijective f hf
  let N : ℕ := Fintype.card (Equiv.Perm W)
  have hlt : Fintype.card (Equiv.Perm W) < Fintype.card (Fin (N + 1)) := by
    simp [N]
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (N + 1) => σ ^ i.val) hlt with
    ⟨i, j, hij, hpow⟩
  have hwlog : ∃ a b : ℕ, a < b ∧ σ ^ a = σ ^ b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h2
    · exact ⟨i.val, j.val, h1, hpow⟩
    · exact ⟨j.val, i.val, h2, hpow.symm⟩
  rcases hwlog with ⟨a, b, hab, heq_ab⟩
  let d : ℕ := b - a - 1
  have hb_eq : b = a + (d + 1) := by omega
  have hpow_one : σ ^ (d + 1) = 1 := by
    have hmul : σ ^ a * σ ^ (d + 1) = σ ^ a * 1 := by
      rw [← pow_add, ← hb_eq, ← heq_ab, mul_one]
    exact mul_left_cancel hmul
  refine ⟨iterHom f d, ?_, ?_⟩
  · ext w
    have h1 := iterHom_apply_eq_perm_pow f hf (d + 1) w
    rw [hpow_one] at h1
    exact h1
  · ext w
    have hcomm : σ ^ d * σ = σ ^ (d + 1) := (pow_succ σ d).symm
    rw [hpow_one] at hcomm
    change iterHom f d (f w) = w
    rw [iterHom_apply_eq_perm_pow f hf d (f w)]
    change (σ ^ d * σ) w = w
    rw [hcomm]
    rfl

private noncomputable def isoOfBijectiveHom {W : Type*} [Fintype W] {H : SimpleGraph W}
    (f : H →g H) (hf : Function.Bijective f) : H ≃g H := by
  classical
  let g := Classical.choose (bijective_hom_has_inv f hf)
  have hg := Classical.choose_spec (bijective_hom_has_inv f hf)
  exact
    { toFun := f
      invFun := g
      left_inv := fun w => congr_arg (fun h : H →g H => h w) hg.2
      right_inv := fun w => congr_arg (fun h : H →g H => h w) hg.1
      map_rel_iff' := by
        intro u v
        change H.Adj (f u) (f v) ↔ H.Adj u v
        constructor
        · intro hadj
          have h1 := g.map_rel hadj
          have hu : g (f u) = u := congr_arg (fun h : H →g H => h u) hg.2
          have hv : g (f v) = v := congr_arg (fun h : H →g H => h v) hg.2
          rwa [hu, hv] at h1
        · exact fun hadj => f.map_rel hadj }

lemma core_retraction_and_power_of_two
    {r : ℕ} {S₀ : Set (Fin r → ZMod 2)}
    {W : Type} [Fintype W] {H : SimpleGraph W}
    (φ₀ : cay r S₀ →g H) (ψ₀ : H →g cay r S₀)
    (hcore : ∀ f : H →g H, Function.Bijective f) :
    Nonempty W ∧
    (∀ u v : W, ∃ α : H ≃g H, α u = v) ∧
    ∃ (j : ℕ) (φ : cay r S₀ →g H) (ψ : H →g cay r S₀),
      j ≤ r ∧
      Fintype.card W = 2 ^ j ∧
      (∀ w : W, φ (ψ w) = w) ∧
      (∃ w₀ : W, ψ w₀ = 0) ∧
      (∀ u v : W, H.Adj u v ↔ (cay r S₀).Adj (ψ u) (ψ v)) := by
  classical
  let w₀ : W := φ₀ 0
  have hneW : Nonempty W := ⟨w₀⟩
  let e : H →g H := φ₀.comp ψ₀
  rcases bijective_hom_has_inv e (hcore e) with ⟨e_inv, he_right, _⟩
  let ψ₁ : H →g cay r S₀ := ψ₀.comp e_inv
  have hφ₀_ψ₁ : ∀ w : W, φ₀ (ψ₁ w) = w :=
    fun w => congr_arg (fun h : H →g H => h w) he_right
  let a₀ : Fin r → ZMod 2 := -(ψ₁ w₀)
  let τ : cay r S₀ ≃g cay r S₀ := cayTranslateIso S₀ a₀
  let ψ : H →g cay r S₀ := τ.toHom.comp ψ₁
  let φ : cay r S₀ →g H := φ₀.comp τ.symm.toHom
  have hφ_ψ : ∀ w : W, φ (ψ w) = w := by
    intro w
    change φ₀ (τ.symm (τ (ψ₁ w))) = w
    rw [τ.symm_apply_apply]
    exact hφ₀_ψ₁ w
  have hψ_w0 : ψ w₀ = 0 := by
    change ψ₁ w₀ + -(ψ₁ w₀) = 0
    exact add_neg_cancel (ψ₁ w₀)
  have hψ_emb : ∀ u v : W, H.Adj u v ↔ (cay r S₀).Adj (ψ u) (ψ v) := by
    intro u v
    constructor
    · exact fun h => ψ.map_rel h
    · intro h
      have h1 := φ.map_rel h
      rwa [hφ_ψ u, hφ_ψ v] at h1
  have hvtrans : ∀ u v : W, ∃ α : H ≃g H, α u = v := by
    intro u v
    let a : Fin r → ZMod 2 := ψ v - ψ u
    let fa : H →g H := φ.comp ((cayTranslateIso S₀ a).toHom.comp ψ)
    have hfa_bij : Function.Bijective fa := hcore fa
    refine ⟨isoOfBijectiveHom fa hfa_bij, ?_⟩
    change φ (ψ u + (ψ v - ψ u)) = v
    rw [add_sub_cancel, hφ_ψ v]
  let V := Fin r → ZMod 2
  let P := {aw : V × W // φ (ψ aw.2 + aw.1) = w₀}
  let Fib := {y : V // φ y = w₀}
  have hP_equiv_V : P ≃ V :=
    { toFun := fun p => p.1.1
      invFun := fun a =>
        let ga : H →g H := φ.comp ((cayTranslateIso S₀ a).toHom.comp ψ)
        let e_ga : W ≃ W := Equiv.ofBijective ga (hcore ga)
        ⟨(a, e_ga.symm w₀), by
          change ga (e_ga.symm w₀) = w₀
          exact e_ga.apply_symm_apply w₀⟩
      left_inv := by
        rintro ⟨⟨a, w⟩, hw⟩
        let ga : H →g H := φ.comp ((cayTranslateIso S₀ a).toHom.comp ψ)
        let e_ga : W ≃ W := Equiv.ofBijective ga (hcore ga)
        have hga_w : e_ga w = w₀ := hw
        have hw_eq : e_ga.symm w₀ = w := by rw [← hga_w, e_ga.symm_apply_apply]
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact hw_eq
      right_inv := fun _ => rfl }
  have hP_equiv_prod : P ≃ W × Fib :=
    { toFun := fun p => ⟨p.1.2, ⟨ψ p.1.2 + p.1.1, p.2⟩⟩
      invFun := fun wf => ⟨(wf.2.1 - ψ wf.1, wf.1), by
        dsimp only
        rw [add_sub_cancel]
        exact wf.2.2⟩
      left_inv := by
        rintro ⟨⟨a, w⟩, hw⟩
        ext <;> simp
      right_inv := by
        rintro ⟨w, ⟨y, hy⟩⟩
        ext <;> simp }
  have hcard_eq : Fintype.card W * Fintype.card Fib = 2 ^ r := by
    calc Fintype.card W * Fintype.card Fib
        = Fintype.card (W × Fib) := (Fintype.card_prod W Fib).symm
      _ = Fintype.card P := Fintype.card_congr hP_equiv_prod.symm
      _ = Fintype.card V := Fintype.card_congr hP_equiv_V
      _ = 2 ^ r := by simp [V]
  have hdvd : Fintype.card W ∣ 2 ^ r := ⟨Fintype.card Fib, hcard_eq.symm⟩
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, hj_le, hj_eq⟩
  exact ⟨hneW, hvtrans, j, φ, ψ, hj_le, hj_eq, hφ_ψ, ⟨w₀, hψ_w0⟩, hψ_emb⟩

/-!
Layer 3: Complete unconditional proofs of all regimes `j ∈ {0, 1, 2, r}`:
- `j = 0` (`|W| = 1`, all edgeless graphs),
- `j = 1` (`|W| = 2`, all non-edgeless bipartite cubelike graphs in every dimension `k`,
  including all hypercubes `Q_k`),
- `j = 2` (`|W| = 4`, all 4-vertex cores `K_4`),
- `j = r` (`|W| = 2 ^ r`, whenever the connected component `cay r S₀` is already a core).
-/

lemma iso_cay_of_card_one {W : Type} [Fintype W] (H : SimpleGraph W)
    (hcard : Fintype.card W = 1) :
    Nonempty (H ≃g cay 0 ∅) := by
  classical
  have hV0 : Fintype.card (Fin 0 → ZMod 2) = 1 := by simp
  let e : W ≃ (Fin 0 → ZMod 2) := Fintype.equivOfCardEq (hcard.trans hV0.symm)
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  have heq : u = v := e.injective (Subsingleton.elim (e u) (e v))
  constructor
  · intro hadj
    exact ((cay 0 ∅).ne_of_adj hadj (Subsingleton.elim _ _)).elim
  · intro hadj
    exact (H.irrefl (heq ▸ hadj)).elim

lemma iso_cay_of_card_two {W : Type} [Fintype W] (H : SimpleGraph W)
    (hcard : Fintype.card W = 2)
    (hcore : ∀ f : H →g H, Function.Bijective f) :
    Nonempty (H ≃g cay 1 {fun _ => 1}) := by
  classical
  have hV1 : Fintype.card (Fin 1 → ZMod 2) = 2 := by simp
  let e : W ≃ (Fin 1 → ZMod 2) := Fintype.equivOfCardEq (hcard.trans hV1.symm)
  have hadj_all : ∀ u v : W, u ≠ v → H.Adj u v := by
    intro u v huv
    by_contra hnot
    have huniv : ({u, v} : Finset W) = Finset.univ :=
      Finset.eq_univ_of_card _ ((Finset.card_pair huv).trans hcard.symm)
    have hno_edges : ∀ x y : W, ¬ H.Adj x y := by
      intro x y hxy
      have hx : x = u ∨ x = v := by
        have hmem : x ∈ ({u, v} : Finset W) := by rw [huniv]; exact Finset.mem_univ x
        simpa using hmem
      have hy : y = u ∨ y = v := by
        have hmem : y ∈ ({u, v} : Finset W) := by rw [huniv]; exact Finset.mem_univ y
        simpa using hmem
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact H.irrefl hxy
      · exact hnot hxy
      · exact hnot (H.adj_symm hxy)
      · exact H.irrefl hxy
    let cst : H →g H := { toFun := fun _ => u, map_rel' := fun h => (hno_edges _ _ h).elim }
    have hbij := hcore cst
    exact huv (hbij.1 (rfl : cst u = cst v))
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro u v
  change (cay 1 {fun _ => 1}).Adj (e u) (e v) ↔ H.Adj u v
  simp only [cay_adj_iff, Set.mem_singleton_iff]
  constructor
  · intro hne_adj
    exact hadj_all u v (fun h => hne_adj.1 (congr_arg e h))
  · intro hadj
    have huv : u ≠ v := H.ne_of_adj hadj
    have he_ne : e u ≠ e v := e.injective.ne huv
    refine ⟨he_ne, ?_⟩
    ext i
    fin_cases i
    have h0 : e u 0 ≠ e v 0 := fun h => he_ne (by ext j; fin_cases j; exact h)
    exact zmod2_sub_eq_one h0

lemma iso_cay_of_card_four {W : Type} [Fintype W] (H : SimpleGraph W)
    (hcard : Fintype.card W = 4)
    (hvtrans : ∀ u v : W, ∃ α : H ≃g H, α u = v)
    (hcore : ∀ f : H →g H, Function.Bijective f) :
    Nonempty (H ≃g cay 2 Set.univ) := by
  classical
  let e4 : W ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let H4 : SimpleGraph (Fin 4) := SimpleGraph.map e4 H
  have hH_iso_H4 : H ≃g H4 := SimpleGraph.Iso.map e4 H
  have hH4_core : ∀ f : H4 →g H4, Function.Bijective f := by
    intro f
    let fW : H →g H := hH_iso_H4.symm.toHom.comp (f.comp hH_iso_H4.toHom)
    have hfW : Function.Bijective fW := hcore fW
    have hcomp1 : Function.Bijective (hH_iso_H4.toHom.comp (fW.comp hH_iso_H4.symm.toHom)) :=
      hH_iso_H4.bijective.comp (hfW.comp hH_iso_H4.symm.bijective)
    have heq : (hH_iso_H4.toHom.comp (fW.comp hH_iso_H4.symm.toHom) : Fin 4 → Fin 4) = f := by
      ext x
      simp [fW]
    rwa [heq] at hcomp1
  have hH4_vtrans : ∀ a b : Fin 4, ∃ β : H4 ≃g H4, β a = b := by
    intro a b
    rcases hvtrans (hH_iso_H4.symm a) (hH_iso_H4.symm b) with ⟨α, hα⟩
    refine ⟨(hH_iso_H4.symm.trans α).trans hH_iso_H4, ?_⟩
    change hH_iso_H4 (α (hH_iso_H4.symm a)) = b
    rw [hα, hH_iso_H4.apply_symm_apply]
  have hH4_complete : ∀ a b : Fin 4, a ≠ b → H4.Adj a b := by
    have hreg : ∀ a : Fin 4,
        (Finset.univ.filter (fun z : Fin 4 => H4.Adj a z)).card =
        (Finset.univ.filter (fun z : Fin 4 => H4.Adj 0 z)).card := by
      intro a
      rcases hH4_vtrans 0 a with ⟨β, rfl⟩
      refine Finset.card_bij (fun z _ => β.symm z) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := β.symm.map_rel_iff.mpr hz.2
        rwa [β.symm_apply_apply] at h1
      · intro z₁ _ z₂ _ heq
        exact β.symm.injective heq
      · intro z hz
        rw [Finset.mem_filter] at hz
        refine ⟨β z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, β.map_rel_iff.mpr hz.2⟩,
          β.symm_apply_apply z⟩
    let d : ℕ := (Finset.univ.filter (fun z : Fin 4 => H4.Adj 0 z)).card
    have hd_le : d ≤ 3 := by
      have hsub : Finset.univ.filter (fun z : Fin 4 => H4.Adj 0 z) ⊆
          (Finset.univ : Finset (Fin 4)).erase 0 := by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact Finset.mem_erase.mpr ⟨(H4.ne_of_adj hz.2).symm, Finset.mem_univ z⟩
      exact le_trans (Finset.card_le_card hsub) (by decide)
    have hd_ne_zero : d ≠ 0 := by
      intro hd0
      have hno_edge : ∀ x y : Fin 4, ¬ H4.Adj x y := by
        intro x y hxy
        have hcx : (Finset.univ.filter (fun z : Fin 4 => H4.Adj x z)).card = 0 := by
          rw [hreg x]; exact hd0
        have hy_mem : y ∈ Finset.univ.filter (fun z : Fin 4 => H4.Adj x z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩
        rw [Finset.card_eq_zero.mp hcx] at hy_mem
        simp at hy_mem
      let cst : H4 →g H4 := { toFun := fun _ => 0, map_rel' := fun h => (hno_edge _ _ h).elim }
      have hbij := hH4_core cst
      have h01 : (0 : Fin 4) = 1 := hbij.1 (rfl : cst 0 = cst 1)
      exact absurd h01 (by decide)
    have hd_ne_one : d ≠ 1 := by
      intro hd1
      have hex0 : (Finset.univ.filter (fun z : Fin 4 => H4.Adj 0 z)).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hex0 with ⟨u, hu_mem⟩
      rw [Finset.mem_filter] at hu_mem
      have h0u : H4.Adj 0 u := hu_mem.2
      have h0_uniq : ∀ z : Fin 4, H4.Adj 0 z → z = u := by
        intro z hz
        have hc1 : (Finset.univ.filter (fun w : Fin 4 => H4.Adj 0 w)).card ≤ 1 := by omega
        exact Finset.card_le_one.mp hc1 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
          u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0u⟩)
      have hu_uniq : ∀ z : Fin 4, H4.Adj u z → z = 0 := by
        intro z hz
        have hc1 : (Finset.univ.filter (fun w : Fin 4 => H4.Adj u w)).card ≤ 1 := by
          rw [hreg u]; omega
        exact Finset.card_le_one.mp hc1 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
          0 (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, H4.adj_symm h0u⟩)
      let rem : Finset (Fin 4) := (Finset.univ.erase 0).erase u
      have hu_ne0 : u ≠ 0 := (H4.ne_of_adj h0u).symm
      have hrem_card : rem.card = 2 := by
        have hu_er : u ∈ (Finset.univ : Finset (Fin 4)).erase 0 :=
          Finset.mem_erase.mpr ⟨hu_ne0, Finset.mem_univ u⟩
        rw [Finset.card_erase_of_mem hu_er, Finset.card_erase_of_mem (Finset.mem_univ 0)]
        decide
      rcases Finset.card_eq_two.mp hrem_card with ⟨p, q, hpq, hrem_eq⟩
      have hp_mem : p ∈ rem := by rw [hrem_eq]; simp
      have hq_mem : q ∈ rem := by rw [hrem_eq]; simp
      have hp_ne_u : p ≠ u := (Finset.mem_erase.mp hp_mem).1
      have hp_ne_0 : p ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp_mem).2).1
      have hq_ne_u : q ≠ u := (Finset.mem_erase.mp hq_mem).1
      have hq_ne_0 : q ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_mem).2).1
      let f : H4 →g H4 :=
        { toFun := fun x => if x = 0 ∨ x = p then 0 else u
          map_rel' := by
            intro x y hxy
            by_cases hx : x = 0 ∨ x = p <;> by_cases hy : y = 0 ∨ y = p
            · exfalso
              rcases hx with rfl | hxp <;> rcases hy with rfl | hyp
              · exact H4.irrefl hxy
              · rw [hyp] at hxy; exact hp_ne_u (h0_uniq p hxy)
              · rw [hxp] at hxy; exact hp_ne_u (h0_uniq p (H4.adj_symm hxy))
              · rw [hxp, hyp] at hxy; exact H4.irrefl hxy
            · simp only [if_pos hx, if_neg hy]
              exact h0u
            · simp only [if_neg hx, if_pos hy]
              exact H4.adj_symm h0u
            · exfalso
              have hx_uq : x = u ∨ x = q := by
                by_cases hxu : x = u; · exact Or.inl hxu
                have hxr : x ∈ rem := Finset.mem_erase.mpr
                  ⟨hxu, Finset.mem_erase.mpr ⟨fun h => hx (Or.inl h), Finset.mem_univ x⟩⟩
                rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at hxr
                exact Or.inr (hxr.resolve_left (fun h => hx (Or.inr h)))
              have hy_uq : y = u ∨ y = q := by
                by_cases hyu : y = u; · exact Or.inl hyu
                have hyr : y ∈ rem := Finset.mem_erase.mpr
                  ⟨hyu, Finset.mem_erase.mpr ⟨fun h => hy (Or.inl h), Finset.mem_univ y⟩⟩
                rw [hrem_eq, Finset.mem_insert, Finset.mem_singleton] at hyr
                exact Or.inr (hyr.resolve_left (fun h => hy (Or.inr h)))
              rcases hx_uq with hx_u | hxq <;> rcases hy_uq with hy_u | hyq
              · rw [hx_u, hy_u] at hxy; exact H4.irrefl hxy
              · rw [hx_u, hyq] at hxy; exact hq_ne_0 (hu_uniq q hxy)
              · rw [hxq, hy_u] at hxy; exact hq_ne_0 (hu_uniq q (H4.adj_symm hxy))
              · rw [hxq, hyq] at hxy; exact H4.irrefl hxy }
      have hbij := hH4_core f
      have hf0p : f 0 = f p := by simp [f]
      exact hp_ne_0 (hbij.1 hf0p).symm
    have hd_ne_two : d ≠ 2 := by
      intro hd2
      have h_non_card : ((Finset.univ.erase (0 : Fin 4)).filter (fun z => ¬ H4.Adj 0 z)).card = 1 := by
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := Finset.univ.erase (0 : Fin 4)) (p := fun z => H4.Adj 0 z)
        have hpos_eq : ((Finset.univ.erase (0 : Fin 4)).filter (fun z => H4.Adj 0 z)) =
            Finset.univ.filter (fun z : Fin 4 => H4.Adj 0 z) := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          exact ⟨fun h => h.2, fun h => ⟨(H4.ne_of_adj h).symm, h⟩⟩
        rw [hpos_eq] at hsplit
        have her_card : (Finset.univ.erase (0 : Fin 4)).card = 3 := by decide
        omega
      rcases Finset.card_eq_one.mp h_non_card with ⟨w, hw_eq⟩
      have hw_mem : w ∈ (Finset.univ.erase (0 : Fin 4)).filter (fun z => ¬ H4.Adj 0 z) := by
        rw [hw_eq]; simp
      rw [Finset.mem_filter, Finset.mem_erase] at hw_mem
      have hw_ne0 : w ≠ 0 := hw_mem.1.1
      have hnot_0w : ¬ H4.Adj 0 w := hw_mem.2
      have h0_adj_iff : ∀ z : Fin 4, z ≠ 0 → z ≠ w → H4.Adj 0 z := by
        intro z hz0 hzw
        by_contra hnot
        have hz_in : z ∈ (Finset.univ.erase (0 : Fin 4)).filter (fun y => ¬ H4.Adj 0 y) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ z⟩, hnot⟩
        rw [hw_eq, Finset.mem_singleton] at hz_in
        exact hzw hz_in
      have hrem2_card : ((Finset.univ.erase (0 : Fin 4)).erase w).card = 2 := by
        have hw_er : w ∈ (Finset.univ : Finset (Fin 4)).erase 0 :=
          Finset.mem_erase.mpr ⟨hw_ne0, Finset.mem_univ w⟩
        rw [Finset.card_erase_of_mem hw_er]
        decide
      rcases Finset.card_eq_two.mp hrem2_card with ⟨b, c, hbc, hrem2_eq⟩
      have hb_mem : b ∈ (Finset.univ.erase (0 : Fin 4)).erase w := by rw [hrem2_eq]; simp
      have hc_mem : c ∈ (Finset.univ.erase (0 : Fin 4)).erase w := by rw [hrem2_eq]; simp
      have hb_new : b ≠ w := (Finset.mem_erase.mp hb_mem).1
      have hb_ne0 : b ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb_mem).2).1
      have hc_new : c ≠ w := (Finset.mem_erase.mp hc_mem).1
      have hc_ne0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
      have h0b : H4.Adj 0 b := h0_adj_iff b hb_ne0 hb_new
      have hwb : H4.Adj w b := by
        have hsub_w : Finset.univ.filter (fun z : Fin 4 => H4.Adj w z) ⊆ {b, c} := by
          intro z hz
          rw [Finset.mem_filter] at hz
          have hzw : z ≠ w := (H4.ne_of_adj hz.2).symm
          have hz0 : z ≠ 0 := fun h0 => hnot_0w (H4.adj_symm (h0 ▸ hz.2))
          have hz_er : z ∈ (Finset.univ.erase (0 : Fin 4)).erase w :=
            Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ z⟩⟩
          rwa [hrem2_eq] at hz_er
        have hcard_w : (Finset.univ.filter (fun z : Fin 4 => H4.Adj w z)).card = 2 := by
          rw [hreg w]; exact hd2
        have hcard_bc : ({b, c} : Finset (Fin 4)).card = 2 := Finset.card_pair hbc
        have heq_w : Finset.univ.filter (fun z : Fin 4 => H4.Adj w z) = {b, c} :=
          Finset.eq_of_subset_of_card_le hsub_w (by omega)
        have hbm : b ∈ Finset.univ.filter (fun z : Fin 4 => H4.Adj w z) := by rw [heq_w]; simp
        exact (Finset.mem_filter.mp hbm).2
      have hnot_bc : ¬ H4.Adj b c := by
        intro hbc_adj
        have hsub_b : ({0, w, c} : Finset (Fin 4)) ⊆
            Finset.univ.filter (fun z : Fin 4 => H4.Adj b z) := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Finset.mem_filter]
          rcases hz with rfl | rfl | rfl
          · exact ⟨Finset.mem_univ _, H4.adj_symm h0b⟩
          · exact ⟨Finset.mem_univ _, H4.adj_symm hwb⟩
          · exact ⟨Finset.mem_univ _, hbc_adj⟩
        have h3 : ({0, w, c} : Finset (Fin 4)).card = 3 := by
          have h0_not : (0 : Fin 4) ∉ ({w, c} : Finset (Fin 4)) := by
            simp [hw_ne0.symm, hc_ne0.symm]
          rw [Finset.card_insert_of_notMem h0_not, Finset.card_pair hc_new.symm]
        have hle2 : ({0, w, c} : Finset (Fin 4)).card ≤ 2 := by
          have hb_deg : (Finset.univ.filter (fun z : Fin 4 => H4.Adj b z)).card = 2 := by
            rw [hreg b]; exact hd2
          rw [← hb_deg]
          exact Finset.card_le_card hsub_b
        omega
      let f : H4 →g H4 :=
        { toFun := fun x => if x = 0 ∨ x = w then 0 else b
          map_rel' := by
            intro x y hxy
            by_cases hx : x = 0 ∨ x = w <;> by_cases hy : y = 0 ∨ y = w
            · exfalso
              rcases hx with rfl | hxw <;> rcases hy with rfl | hyw
              · exact H4.irrefl hxy
              · rw [hyw] at hxy; exact hnot_0w hxy
              · rw [hxw] at hxy; exact hnot_0w (H4.adj_symm hxy)
              · rw [hxw, hyw] at hxy; exact H4.irrefl hxy
            · simp only [if_pos hx, if_neg hy]
              exact h0b
            · simp only [if_neg hx, if_pos hy]
              exact H4.adj_symm h0b
            · exfalso
              have hx_er : x ∈ (Finset.univ.erase (0 : Fin 4)).erase w := by
                refine Finset.mem_erase.mpr ⟨fun h => hx (Or.inr h),
                  Finset.mem_erase.mpr ⟨fun h => hx (Or.inl h), Finset.mem_univ x⟩⟩
              have hy_er : y ∈ (Finset.univ.erase (0 : Fin 4)).erase w := by
                refine Finset.mem_erase.mpr ⟨fun h => hy (Or.inr h),
                  Finset.mem_erase.mpr ⟨fun h => hy (Or.inl h), Finset.mem_univ y⟩⟩
              rw [hrem2_eq, Finset.mem_insert, Finset.mem_singleton] at hx_er hy_er
              rcases hx_er with hxb | hxc <;> rcases hy_er with hyb | hyc
              · rw [hxb, hyb] at hxy; exact H4.irrefl hxy
              · rw [hxb, hyc] at hxy; exact hnot_bc hxy
              · rw [hxc, hyb] at hxy; exact hnot_bc (H4.adj_symm hxy)
              · rw [hxc, hyc] at hxy; exact H4.irrefl hxy }
      have hbij := hH4_core f
      have hf0w : f 0 = f w := by simp [f]
      exact hw_ne0 (hbij.1 hf0w).symm
    have hd_eq_3 : d = 3 := by omega
    intro a b hab
    have ha_card : (Finset.univ.filter (fun z : Fin 4 => H4.Adj a z)).card = 3 := by
      rw [hreg a]; exact hd_eq_3
    have hsub_a : Finset.univ.filter (fun z : Fin 4 => H4.Adj a z) ⊆ Finset.univ.erase a := by
      intro z hz
      rw [Finset.mem_filter] at hz
      exact Finset.mem_erase.mpr ⟨(H4.ne_of_adj hz.2).symm, Finset.mem_univ z⟩
    have her_a_card : (Finset.univ.erase a).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a)]
      decide
    have heq_a : Finset.univ.filter (fun z : Fin 4 => H4.Adj a z) = Finset.univ.erase a :=
      Finset.eq_of_subset_of_card_le hsub_a (by omega)
    have hb_in : b ∈ Finset.univ.filter (fun z : Fin 4 => H4.Adj a z) := by
      rw [heq_a]
      exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    exact (Finset.mem_filter.mp hb_in).2
  let eV2 : Fin 4 ≃ (Fin 2 → ZMod 2) := Fintype.equivOfCardEq (by simp)
  have hH4_iso_cay : H4 ≃g cay 2 Set.univ :=
    { toEquiv := eV2
      map_rel_iff' := by
        intro a b
        change (cay 2 Set.univ).Adj (eV2 a) (eV2 b) ↔ H4.Adj a b
        simp only [cay_adj_iff, Set.mem_univ, and_true]
        constructor
        · exact fun hne => hH4_complete a b (fun h => hne (congr_arg eV2 h))
        · exact fun hadj => eV2.injective.ne (H4.ne_of_adj hadj) }
  exact ⟨hH_iso_H4.trans hH4_iso_cay⟩

lemma iso_cay_of_card_eq_full {r : ℕ} {S₀ : Set (Fin r → ZMod 2)}
    {W : Type} [Fintype W] {H : SimpleGraph W}
    (ψ : H →g cay r S₀)
    (hψ_inj : Function.Injective ψ)
    (hψ_emb : ∀ u v : W, H.Adj u v ↔ (cay r S₀).Adj (ψ u) (ψ v))
    (hcard : Fintype.card W = 2 ^ r) :
    Nonempty (H ≃g cay r S₀) := by
  have hVr : Fintype.card (Fin r → ZMod 2) = 2 ^ r := by simp
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hcard.trans hVr.symm⟩
  exact ⟨{ toEquiv := Equiv.ofBijective ψ hbij
           map_rel_iff' := fun {u v} => (hψ_emb u v).symm }⟩

/-!
Layer 4: Clean two-hypothesis split of connected cubelike core retracts (`3 ≤ j < r`,
`0 ∉ S₀`, `span S₀ = ⊤`, idempotent retraction `ρ : cay r S₀ →g cay r S₀` with `ρ 0 = 0`)
at the published 32-vertex threshold of Mancinska-Pivotto-Roberson-Royle (arXiv:1808.02051).
- H1 covers core dimensions `3 ≤ j ≤ 5` (8, 16, or 32 vertices, published theorem).
- H2 covers core dimensions `6 ≤ j < r` (core size >= 64, host size >= 128, open frontier).
-/

/-- Published 32-vertex cubelike core theorem (Mancinska, Pivotto, Roberson, Royle,
arXiv:1808.02051): every core retract `Set.range ρ` of a connected cubelike graph `cay r S₀`
having `2 ^ j` vertices with `3 ≤ j ≤ 5` (`j < r`) is isomorphic to `cay j T` for some
connection set `T`. -/
def H1 : Prop :=
  ∀ (r j : ℕ) (S₀ : Set (Fin r → ZMod 2)),
    3 ≤ j → j ≤ 5 → j < r →
    (0 : Fin r → ZMod 2) ∉ S₀ →
    Submodule.span (ZMod 2) S₀ = ⊤ →
    ∀ (ρ : cay r S₀ →g cay r S₀) [Fintype (Set.range ρ)],
      (∀ x, ρ (ρ x) = ρ x) →
      ρ 0 = 0 →
      Fintype.card (Set.range ρ) = 2 ^ j →
      (∀ f : (cay r S₀).induce (Set.range ρ) →g (cay r S₀).induce (Set.range ρ),
        Function.Bijective f) →
      ∃ T : Set (Fin j → ZMod 2),
        Nonempty ((cay r S₀).induce (Set.range ρ) ≃g cay j T)

/-- High-dimension connected cubelike core retract classification (`6 ≤ j < r`, core size
at least `64` and host size at least `128`): every core retract `Set.range ρ` of a connected
cubelike graph `cay r S₀` having `2 ^ j` vertices with `6 ≤ j < r` is isomorphic to `cay j T`
for some connection set `T`. -/
def H2 : Prop :=
  ∀ (r j : ℕ) (S₀ : Set (Fin r → ZMod 2)),
    6 ≤ j → j < r →
    (0 : Fin r → ZMod 2) ∉ S₀ →
    Submodule.span (ZMod 2) S₀ = ⊤ →
    ∀ (ρ : cay r S₀ →g cay r S₀) [Fintype (Set.range ρ)],
      (∀ x, ρ (ρ x) = ρ x) →
      ρ 0 = 0 →
      Fintype.card (Set.range ρ) = 2 ^ j →
      (∀ f : (cay r S₀).induce (Set.range ρ) →g (cay r S₀).induce (Set.range ρ),
        Function.Bijective f) →
      ∃ T : Set (Fin j → ZMod 2),
        Nonempty ((cay r S₀).induce (Set.range ρ) ≃g cay j T)

theorem main : H1 → H2 → type_of% @OMA.S_opg_cores_of_cayley_graphs.main := by
  classical
  intro hH1 hH2 k S W _ H hfwd hbwd hcore
  rcases hfwd with ⟨φ_k⟩
  rcases hbwd with ⟨ψ_k⟩
  rcases cay_retract_to_spanning S with
    ⟨r, S₀, _hr_le, h0_not_mem, hspan_top, ⟨π_hom⟩, ⟨ι_hom⟩⟩
  let φ₀ : cay r S₀ →g H := φ_k.comp ι_hom
  let ψ₀ : H →g cay r S₀ := π_hom.comp ψ_k
  rcases core_retraction_and_power_of_two φ₀ ψ₀ hcore with
    ⟨_hneW, hvtrans, j, φ, ψ, hj_le, hcard_W, hφ_ψ, ⟨w₀, hψ_w0⟩, hψ_emb⟩
  have hψ_inj : Function.Injective ψ := fun u v huv => by
    have := congr_arg φ huv
    rwa [hφ_ψ, hφ_ψ] at this
  by_cases hj0 : j = 0
  · subst hj0
    exact ⟨0, ∅, iso_cay_of_card_one H hcard_W⟩
  · by_cases hj1 : j = 1
    · subst hj1
      exact ⟨1, {fun _ => 1}, iso_cay_of_card_two H hcard_W hcore⟩
    · by_cases hj2 : j = 2
      · subst hj2
        exact ⟨2, Set.univ, iso_cay_of_card_four H hcard_W hvtrans hcore⟩
      · by_cases hjr : j = r
        · subst hjr
          exact ⟨j, S₀, iso_cay_of_card_eq_full ψ hψ_inj hψ_emb hcard_W⟩
        · have hj_ge3 : 3 ≤ j := by omega
          have hj_lt_r : j < r := by omega
          let ρ : cay r S₀ →g cay r S₀ := ψ.comp φ
          have hρ_idem : ∀ x, ρ (ρ x) = ρ x := by
            intro x
            change ψ (φ (ψ (φ x))) = ψ (φ x)
            rw [hφ_ψ (φ x)]
          have hρ_zero : ρ 0 = 0 := by
            change ψ (φ 0) = 0
            rw [← hψ_w0, hφ_ψ w₀, hψ_w0]
          have hH_iso_ind : H ≃g (cay r S₀).induce (Set.range ρ) :=
            { toFun := fun w => ⟨ψ w, ⟨ψ w, by change ψ (φ (ψ w)) = ψ w; rw [hφ_ψ w]⟩⟩
              invFun := fun y => φ y.1
              left_inv := fun w => hφ_ψ w
              right_inv := by
                rintro ⟨y, x, rfl⟩
                apply Subtype.ext
                change ψ (φ (ψ (φ x))) = ψ (φ x)
                rw [hφ_ψ (φ x)]
              map_rel_iff' := by
                intro u v
                exact (hψ_emb u v).symm }
          have hcard_range : Fintype.card (Set.range ρ) = 2 ^ j := by
            rw [← Fintype.card_congr hH_iso_ind.toEquiv, hcard_W]
          have hind_core :
              ∀ f : (cay r S₀).induce (Set.range ρ) →g (cay r S₀).induce (Set.range ρ),
                Function.Bijective f := by
            intro f
            let fH : H →g H := hH_iso_ind.symm.toHom.comp (f.comp hH_iso_ind.toHom)
            have hfH : Function.Bijective fH := hcore fH
            have hcomp : Function.Bijective
                (hH_iso_ind.toHom.comp (fH.comp hH_iso_ind.symm.toHom)) :=
              hH_iso_ind.bijective.comp (hfH.comp hH_iso_ind.symm.bijective)
            have heq : ((hH_iso_ind.toHom.comp (fH.comp hH_iso_ind.symm.toHom) :
                Set.range ρ → Set.range ρ)) = f := by
              ext y
              simp [fH]
            rwa [heq] at hcomp
          by_cases hj5 : j ≤ 5
          · rcases hH1 r j S₀ hj_ge3 hj5 hj_lt_r h0_not_mem hspan_top ρ
                hρ_idem hρ_zero hcard_range hind_core with ⟨T, ⟨hiso_T⟩⟩
            exact ⟨j, T, ⟨hH_iso_ind.trans hiso_T⟩⟩
          · have hj6 : 6 ≤ j := by omega
            rcases hH2 r j S₀ hj6 hj_lt_r h0_not_mem hspan_top ρ
                hρ_idem hρ_zero hcard_range hind_core with ⟨T, ⟨hiso_T⟩⟩
            exact ⟨j, T, ⟨hH_iso_ind.trans hiso_T⟩⟩

end OMA.R_opg_cores_of_cayley_graphs_R1
