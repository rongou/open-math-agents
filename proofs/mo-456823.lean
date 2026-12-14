import OMAStatements.S_mo_456823

open CategoryTheory

namespace OMA.S_mo_456823

lemma webb_mem_neg (k : Type) [Field k] (m : ℕ) (f : ℕ → k) :
    f ∈ webbSubmodule k (-(m:ℝ)) ↔ ∀ n : ℕ, n < m → f n = 0 := by
  have h1 : ⌊(-(m:ℝ))⌋ = -(m:ℤ) := by
    rw [show (-(m:ℝ)) = ((-(m:ℤ) : ℤ) : ℝ) by push_cast; ring]; exact Int.floor_intCast _
  have h2 : min (-(m:ℤ)) 0 = -(m:ℤ) := min_eq_left (by omega)
  show (∀ n : ℕ, (n : ℤ) < -min ⌊(-(m:ℝ))⌋ 0 → f n = 0) ↔ _
  rw [h1, h2, neg_neg]
  exact ⟨fun h n hn => h n (by exact_mod_cast hn), fun h n hn => h n (by exact_mod_cast hn)⟩

lemma webb_mem_zero (k : Type) [Field k] (f : ℕ → k) : f ∈ webbSubmodule k 0 := by
  intro n hn; simp at hn; omega

lemma intervalMap_left (k : Type) [Field k] (J : Set ℝ) (s t : ℝ) (hs : s ∉ J) :
    intervalMap k J s t = 0 := by
  unfold intervalMap; split_ifs <;> rfl

lemma intervalMap_val (k : Type) [Field k] (J : Set ℝ) (s t : ℝ) (hs : s ∈ J) (ht : t ∈ J)
    (x : intervalFiber k J s) : (intervalMap k J s t x).1 = x.1 := by
  unfold intervalMap; rw [dif_pos ht, dif_pos hs]; rfl

lemma rank_big (k : Type) [Field k] : Cardinal.aleph0 < Module.rank k (ℕ → k) := by
  rw [rank_fun_infinite, ← Cardinal.power_def, Cardinal.mk_nat]
  have h2 : (2 : Cardinal) ≤ Cardinal.mk k := Cardinal.two_le_iff.2 ⟨0, 1, zero_ne_one⟩
  calc Cardinal.aleph0 < 2 ^ Cardinal.aleph0 := Cardinal.cantor _
    _ ≤ _ := Cardinal.power_le_power_right h2

theorem key (k : Type) [Field k] (ι : Type) (J : ι → Set ℝ) (hJ : ∀ i, Set.OrdConnected (J i))
    (φ : webbModule k ≅ directSumIntervals k J hJ) : False := by
  classical
  let ψ : (t : ℝ) → (DirectSum ι (fun i => intervalFiber k (J i) t)) →ₗ[k] webbSubmodule k t :=
    fun t => (φ.inv.app t).hom
  let χ : (t : ℝ) → webbSubmodule k t →ₗ[k] (DirectSum ι (fun i => intervalFiber k (J i) t)) :=
    fun t => (φ.hom.app t).hom
  have hχψ : ∀ t x, χ t (ψ t x) = x := by
    intro t x
    have := congrArg (fun g => g.hom x) (φ.inv_hom_id_app t)
    exact this
  have hψχ : ∀ t x, ψ t (χ t x) = x := by
    intro t x
    have := congrArg (fun g => g.hom x) (φ.hom_inv_id_app t)
    exact this
  have nat : ∀ s t (h : s ≤ t) (x : DirectSum ι (fun i => intervalFiber k (J i) s)),
      ((ψ t) (DirectSum.lmap (fun i => intervalMap k (J i) s t) x)).1 = (ψ s x).1 := by
    intro s t h x
    have := congrArg (fun g => (g.hom x).1) (φ.inv.naturality (homOfLE h))
    exact this
  have nat2 : ∀ s t (h : s ≤ t) (y : webbSubmodule k s) (z : webbSubmodule k t), z.1 = y.1 →
      χ t z = DirectSum.lmap (fun i => intervalMap k (J i) s t) (χ s y) := by
    intro s t h y z hz
    have := congrArg (fun g => g.hom y) (φ.hom.naturality (homOfLE h))
    have hz' : z = ((webbModule k).map (homOfLE h)).hom y := Subtype.ext hz
    rw [hz']
    exact this
  let e : (t : ℝ) → (i : ι) → t ∈ J i → DirectSum ι (fun i => intervalFiber k (J i) t) :=
    fun t i h => DirectSum.lof k ι (fun i => intervalFiber k (J i) t) i
      ⟨1, by simp [intervalFiber, h]⟩
  let cp : (t : ℝ) → ι → (DirectSum ι (fun i => intervalFiber k (J i) t) →ₗ[k] k) := fun t j =>
    (Submodule.subtype _) ∘ₗ DirectSum.component k ι (fun i => intervalFiber k (J i) t) j
  have cp_e : ∀ t i h j, cp t j (e t i h) = if i = j then 1 else 0 := by
    intro t i h j
    simp only [cp, e, LinearMap.comp_apply, DirectSum.component.of]
    split_ifs with hij
    · subst hij; rfl
    · rfl
  have cp_map : ∀ s t (x : DirectSum ι (fun i => intervalFiber k (J i) s)) j, s ∉ J j →
      cp t j (DirectSum.lmap (fun i => intervalMap k (J i) s t) x) = 0 := by
    intro s t x j hs
    show ((DirectSum.lmap (fun i => intervalMap k (J i) s t) x) j).1 = 0
    rw [DirectSum.lmap_apply, intervalMap_left k _ _ _ hs]
    rfl
  have stepA : ∀ i (h0 : (0:ℝ) ∈ J i), ∃ m : ℕ, -(m:ℝ) ∉ J i := by
    intro i h0
    by_contra hcon
    push_neg at hcon
    have hv : (ψ 0 (e 0 i h0)) = 0 := by
      apply Subtype.ext; funext n
      have hm := hcon (n+1)
      have hle : -((n+1 : ℕ):ℝ) ≤ 0 := by
        have : (0:ℝ) ≤ ((n+1 : ℕ):ℝ) := Nat.cast_nonneg _
        linarith
      have heq : DirectSum.lmap (fun j => intervalMap k (J j) _ 0) (e _ i hm) = e 0 i h0 := by
        simp only [e, DirectSum.lmap_lof]; congr 1; apply Subtype.ext
        exact intervalMap_val k _ _ _ hm h0 _
      rw [← heq, nat _ _ hle]
      have := (ψ _ (e _ i hm)).2
      rw [webb_mem_neg] at this
      exact this n (by omega)
    have := congrArg (fun x => cp 0 i (χ 0 x)) hv
    simp [hχψ, cp_e] at this
  have stepB : ∀ m : ℕ, Finite {i : ι // (0:ℝ) ∈ J i ∧ -(m:ℝ) ∉ J i} := by
    intro m
    let w : {i : ι // (0:ℝ) ∈ J i ∧ -(m:ℝ) ∉ J i} → (Fin m → k) :=
      fun i n => (ψ 0 (e 0 i.1 i.2.1)).1 n
    have hw : LinearIndependent k w := by
      rw [linearIndependent_iff']
      intro s g hg j hj
      let y := ∑ i ∈ s, g i • e 0 i.1 i.2.1
      have hy : ∀ n : ℕ, n < m → (ψ 0 y).1 n = 0 := by
        intro n hn
        have := congrFun hg ⟨n, hn⟩
        simpa [y, w, map_sum, map_smul, Submodule.coe_sum, Finset.sum_apply] using this
      have hle : -(m:ℝ) ≤ 0 := by
        have : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg _
        linarith
      let z : webbSubmodule k (-(m:ℝ)) := ⟨(ψ 0 y).1, (webb_mem_neg k m _).2 hy⟩
      have hyz : y = DirectSum.lmap (fun i => intervalMap k (J i) (-(m:ℝ)) 0) (χ _ z) := by
        rw [← nat2 _ _ hle z (ψ 0 y) rfl, hχψ]
      have h1 := congrArg (cp 0 j.1) hyz
      rw [cp_map _ _ _ _ j.2.2] at h1
      simp only [y, map_sum, map_smul, cp_e, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Subtype.val_inj] at h1
      rw [Finset.sum_ite_eq'] at h1
      simpa [hj] using h1
    exact hw.finite
  have hA : Countable {i : ι // (0:ℝ) ∈ J i} := by
    choose mm hmm using stepA
    let f : {i : ι // (0:ℝ) ∈ J i} → Σ m : ℕ, {i : ι // (0:ℝ) ∈ J i ∧ -(m:ℝ) ∉ J i} :=
      fun i => ⟨mm i.1 i.2, ⟨i.1, i.2, hmm i.1 i.2⟩⟩
    have hf : Function.Injective f := by
      intro a b hab
      have := congrArg (fun x => x.2.1) hab
      exact Subtype.ext this
    have := stepB
    exact hf.countable
  let V : {i : ι // (0:ℝ) ∈ J i} → (ℕ → k) := fun i => (ψ 0 (e 0 i.1 i.2)).1
  have hspan : ∀ x : DirectSum ι (fun i => intervalFiber k (J i) 0),
      (ψ 0 x).1 ∈ Submodule.span k (Set.range V) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i a =>
      by_cases h0 : (0:ℝ) ∈ J i
      · have : DirectSum.of _ i a = a.1 • e 0 i h0 := by
          simp only [e]
          rw [← DirectSum.lof_eq_of k, ← LinearMap.map_smul]
          congr 1; apply Subtype.ext; simp
        rw [this, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, h0⟩, rfl⟩)
      · have ha : a = 0 := by
          apply Subtype.ext
          have := a.2
          simp only [intervalFiber, if_neg h0] at this
          exact (Submodule.mem_bot k).1 this
        simp [ha]
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  have htop : Submodule.span k (Set.range V) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro f
    have := hspan (χ 0 ⟨f, webb_mem_zero k f⟩)
    rwa [hψχ] at this
  have hr := rank_span_le (R := k) (Set.range V)
  rw [htop, rank_top] at hr
  have : Module.rank k (ℕ → k) ≤ Cardinal.aleph0 :=
    hr.trans (Cardinal.mk_range_le.trans Cardinal.mk_le_aleph0)
  exact absurd this (not_le.2 (rank_big k))

end OMA.S_mo_456823

theorem OMA.solution : type_of% @OMA.S_mo_456823.main := by
  intro k _ ⟨ι, J, hJ, ⟨φ⟩⟩
  exact OMA.S_mo_456823.key k ι J hJ φ
