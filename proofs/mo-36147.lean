import OMAStatements.S_mo_36147
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky

namespace OMA.S_mo_36147
open Function Filter Cardinal
open scoped Cardinal Topology
universe u v

abbrev Rows := ((ℕ × ℕ) → ℝ) × (ℕ → (ℕ × ℕ) → ℝ) × (ℕ → ℝ)
abbrev Space := ULift.{v} (Rows ⊕ ℝ) → ℝ

noncomputable def guard (x : ℝ → ℝ) (r : Rows) : ℝ := by
  classical
  exact if h : ∃ n, r.2.1 n = x ∘ r.1 then r.2.2 (Classical.choose h) else 0

theorem guard_spec (x : ℕ → ℝ → ℝ) (hx : Injective x) (a : ℕ → ℝ) :
    ∃ r : Rows, ∀ n, guard (x n) r = a n := by
  classical
  have hsep (n m : ℕ) (h : n ≠ m) : ∃ y, x n y ≠ x m y := by
    by_contra hn
    push Not at hn
    exact h (hx (funext hn))
  let s : ℕ × ℕ → ℝ := fun p => if h : p.1 ≠ p.2 then (hsep _ _ h).choose else 0
  have hinj : Injective (fun n => x n ∘ s) := by
    intro n m he
    by_contra hn
    have hh := congrFun he (n,m)
    exact (hsep n m hn).choose_spec (by simpa [s, hn] using hh)
  refine ⟨(s, (fun n => x n ∘ s), a), fun n => ?_⟩
  unfold guard
  split
  next h => exact congrArg a (hinj (Classical.choose_spec h))
  next h => exact (h ⟨n, rfl⟩).elim

theorem guard_finite {ι : Type} (x : ι → ℝ → ℝ) (hx : Injective x) (a : ι → ℝ)
    (h : ∀ r : Rows, Tendsto (fun i => a i * guard (x i) r) cofinite (𝓝 0)) :
    (support a).Finite := by
  classical
  by_contra hn
  have hi : (support a).Infinite := hn
  let e : ℕ ↪ support a := hi.natEmbedding
  let f : ℕ → ι := fun n => (e n).1
  have hf : Injective f := Subtype.val_injective.comp e.injective
  obtain ⟨r, hr⟩ := guard_spec (x ∘ f) (hx.comp hf) (fun n => (a (f n))⁻¹)
  have hbad : ∀ n, a (f n) * guard (x (f n)) r = 1 := by
    intro n
    rw [show guard (x (f n)) r = (a (f n))⁻¹ from hr n, mul_inv_cancel₀ (e n).2]
  have ht : Tendsto (fun n => a (f n) * guard (x (f n)) r) cofinite (𝓝 0) :=
    (h r).comp hf.tendsto_cofinite
  simp only [hbad] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

noncomputable def unitVec (i : Rows ⊕ ℝ) : Space.{v} := by
  classical
  exact Pi.single (ULift.up i) 1

lemma unit_eval (i j : Rows ⊕ ℝ) [DecidableEq (Rows ⊕ ℝ)] :
    unitVec.{v} i (ULift.up j) = if i = j then 1 else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp [unitVec]
  · simp [unitVec, h, Ne.symm h]

lemma unit_sum (a : Rows ⊕ ℝ → ℝ) :
    HasSum (fun i => a i • unitVec.{v} i) (fun j => a j.down) := by
  classical
  apply Pi.hasSum.mpr
  rintro ⟨j⟩
  refine HasSum.congr_fun (hasSum_ite_eq j (a j)) fun i => ?_
  change a i * unitVec.{v} i (ULift.up j) = (if i = j then a j else 0)
  rw [unit_eval]
  split_ifs with h <;> simp [h]

lemma basis_range {ι : Type} (w : ι → Space.{v})
    (h0 : ∀ a : ι → ℝ, HasSum (fun i => a i • w i) 0 → ∀ i, a i = 0)
    (hs : ∀ y, ∃ a : ι → ℝ, HasSum (fun i => a i • w i) y) :
    Injective w ∧ IsSumBasis ℝ (Set.range w) := by
  classical
  have hd (i : ι) : HasSum (fun k => (if k = i then (1 : ℝ) else 0) • w k) (w i) := by
    refine HasSum.congr_fun (hasSum_ite_eq i (w i)) fun k => ?_
    split_ifs with h <;> simp [h]
  have hw : Injective w := by
    intro i j hij
    by_contra hne
    have h := (hd i).sub (hd j)
    rw [hij, sub_self] at h
    have hh := h0 (fun k => (if k = i then 1 else 0) - (if k = j then 1 else 0))
      (by simpa only [sub_smul] using h) i
    simp [hne] at hh
  refine ⟨hw, ?_⟩
  let e := Equiv.ofInjective w hw
  constructor
  · intro a ha k
    have hz := h0 (a ∘ e) (e.hasSum_iff.mpr ha) (e.symm k)
    simpa using hz
  · intro y
    obtain ⟨a, ha⟩ := hs y
    refine ⟨a ∘ e.symm, e.hasSum_iff.mp ?_⟩
    simpa [Function.comp_def, e] using ha

noncomputable def mixed {ι : Type} (b : Module.Basis ι ℝ (ℝ → ℝ)) : Rows ⊕ ι → Space.{v} :=
  Sum.elim (fun r => unitVec (.inl r)) (fun i j => Sum.elim (guard (b i)) (b i) j.down)

noncomputable def mixPart {ι : Type} (b : Module.Basis ι ℝ (ℝ → ℝ)) (c : ι →₀ ℝ) : Space.{v} :=
  c.sum fun i a => a • mixed b (.inr i)

lemma mix_eval {ι : Type} (b : Module.Basis ι ℝ (ℝ → ℝ)) (c : ι →₀ ℝ) (x : ℝ) :
    mixPart.{v} b c (ULift.up (.inr x)) = (b.repr.symm c) x := by
  rw [b.repr_symm_apply]
  simp only [mixPart, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
  rfl

lemma mix_sum {ι : Type} (b : Module.Basis ι ℝ (ℝ → ℝ)) (a : Rows → ℝ) (c : ι →₀ ℝ) :
    HasSum (fun i => Sum.elim a c i • mixed.{v} b i)
      ((fun j => Sum.elim a 0 j.down) + mixPart b c) := by
  classical
  apply HasSum.sum
  · apply Pi.hasSum.mpr
    rintro ⟨r | x⟩
    · refine HasSum.congr_fun (hasSum_ite_eq r (a r)) fun i => ?_
      change a i * unitVec.{v} (.inl i) (ULift.up (.inl r)) = (if i = r then a r else 0)
      rw [unit_eval]
      by_cases h : i = r <;> simp [h]
    · refine HasSum.congr_fun hasSum_zero fun i => ?_
      change a i * unitVec.{v} (.inl i) (ULift.up (.inr x)) = 0
      simp [unit_eval]
  · apply hasSum_sum_of_ne_finset_zero (s := c.support)
    intro i hi
    change c i • mixed b (.inr i) = 0
    simp [Finsupp.notMem_support_iff.mp hi]

lemma mix_zero {ι : Type} (b : Module.Basis ι ℝ (ℝ → ℝ)) (a : Rows ⊕ ι → ℝ)
    (ha : HasSum (fun i => a i • mixed.{v} b i) 0) : ∀ i, a i = 0 := by
  classical
  have hf : (support (a ∘ Sum.inr)).Finite := by
    apply guard_finite b b.injective
    intro r
    have ht := ((Pi.hasSum.mp ha) (ULift.up (.inl r))).summable.tendsto_cofinite_zero
    exact ht.comp (Sum.inr_injective.tendsto_cofinite)
  let c : ι →₀ ℝ := ⟨hf.toFinset, a ∘ Sum.inr, by intro i; simp [Function.mem_support]⟩
  have he : Sum.elim (a ∘ Sum.inl) c = a := by
    funext i
    cases i <;> rfl
  have hh := mix_sum.{v} b (a ∘ Sum.inl) c
  rw [he] at hh
  have hv := hh.unique ha
  have hc : b.repr.symm c = 0 := by
    funext x
    have hx := congrFun hv (ULift.up (.inr x))
    simpa only [Pi.add_apply, Sum.elim_inr, Pi.zero_apply, zero_add, mix_eval] using hx
  have hcz : c = 0 := b.repr.symm.injective (hc.trans (map_zero _).symm)
  rw [← he, hcz] at hv ⊢
  intro i
  cases i with
  | inr i => rfl
  | inl r =>
    have hr := congrFun hv (ULift.up (.inl r))
    simpa [mixPart, Function.comp_def] using hr

lemma mix_span {ι : Type} (b : Module.Basis ι ℝ (ℝ → ℝ)) (y : Space.{v}) :
    ∃ a : Rows ⊕ ι → ℝ, HasSum (fun i => a i • mixed.{v} b i) y := by
  let c := b.repr (fun x => y (ULift.up (.inr x)))
  let a (r : Rows) := y (ULift.up (.inl r)) - mixPart.{v} b c (ULift.up (.inl r))
  refine ⟨Sum.elim a c, ?_⟩
  convert mix_sum.{v} b a c using 1
  funext j
  rcases j with ⟨r | x⟩
  · change y (ULift.up (.inl r)) = a r + mixPart.{v} b c (ULift.up (.inl r))
    simp [a]
  · change y (ULift.up (.inr x)) = 0 + mixPart.{v} b c (ULift.up (.inr x))
    rw [zero_add, mix_eval]
    simp [c]

lemma rows_card : #Rows = 𝔠 := by
  simp [Rows, mk_prod, mk_real, continuum_power_aleph0, continuum_mul_self]

lemma index_lt {ι : Type} (b : Module.Basis ι ℝ (ℝ → ℝ)) : #(Rows ⊕ ℝ) < #ι := by
  have hb : #ι = Module.rank ℝ (ℝ → ℝ) := by simpa only [lift_id] using b.mk_eq_rank
  rw [mk_sum, rows_card, mk_real, lift_id, continuum_add_self, hb, rank_fun_infinite]
  have h : Cardinal.mk (Set ℝ) ≤ Cardinal.mk (ℝ → ℝ) := by
    classical
    apply Cardinal.mk_le_of_injective (f := fun s : Set ℝ => s.indicator (fun _ => (1 : ℝ)))
    intro s t he
    ext x
    have hh := congrFun he x
    by_cases hs : x ∈ s <;> by_cases ht : x ∈ t <;> simp_all
  have hc : 𝔠 < Cardinal.mk (Set ℝ) := by
    simpa only [mk_set, mk_real] using Cardinal.cantor (Cardinal.mk ℝ)
  exact hc.trans_le h

instance liftStar : Star (ULift.{u} ℝ) := ⟨id⟩
instance liftStarRing : StarRing (ULift.{u} ℝ) where
  star_involutive _ := rfl
  star_mul x y := mul_comm x y
  star_add _ _ := rfl

noncomputable instance liftNF : NormedField (ULift.{u} ℝ) where
  dist_eq x y := NormedField.dist_eq x.down y.down
  norm_mul x y := norm_mul x.down y.down

noncomputable instance liftDNF : DenselyNormedField (ULift.{u} ℝ) where
  lt_norm_lt x y hx hxy := by
    obtain ⟨r, hr⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) x y hx hxy
    exact ⟨ULift.up r, hr⟩

noncomputable instance liftNA : NormedAlgebra ℝ (ULift.{u} ℝ) where
  norm_smul_le r x := norm_smul_le r x.down

noncomputable instance liftRC : RCLike (ULift.{u} ℝ) where
  re := (AddEquiv.ulift : ULift.{u} ℝ ≃+ ℝ).toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax x := by
    have hx : x.down + 0 * 0 = x.down := by ring
    exact congrArg (ULift.up : ℝ → ULift.{u} ℝ) hx
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax x y := by change x.down * y.down = x.down * y.down - 0 * 0; simp
  mul_im_ax _ _ := by simp
  conj_re_ax _ := rfl
  conj_im_ax _ := by simp
  conj_I_ax := by change (0 : ULift.{u} ℝ) = -0; simp
  norm_sq_eq_def_ax x := calc
    ‖x.down‖ ^ 2 = x.down ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    _ = x.down * x.down + 0 * 0 := by ring
  mul_im_I_ax _ := by simp
  le_iff_re_im := by intro x y; change x.down ≤ y.down ↔ x.down ≤ y.down ∧ (0 : ℝ) = 0; simp

instance liftContinuous {V : Type v} [TopologicalSpace V] [SMul ℝ V] [ContinuousSMul ℝ V] :
    ContinuousSMul (ULift.{u} ℝ) V where
  continuous_smul := by
    change Continuous (fun p : ULift.{u} ℝ × V => p.1.down • p.2)
    exact (continuous_uliftDown.comp continuous_fst).smul continuous_snd

lemma lift_basis (B : Set Space.{v}) (h : IsSumBasis ℝ B) :
    IsSumBasis (ULift.{u} ℝ) B := by
  constructor
  · intro a ha i
    exact congrArg ULift.up (h.1 (fun j => (a j).down) ha i)
  · intro y
    obtain ⟨a, ha⟩ := h.2 y
    exact ⟨fun j => ULift.up (a j), ha⟩

end OMA.S_mo_36147

open OMA.S_mo_36147 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_36147.main) := by
  intro h
  let b := Module.Basis.ofVectorSpace ℝ (ℝ → ℝ)
  have h₁ := h (ULift ℝ) Space (Set.range unitVec) (Set.range (mixed b))
  obtain ⟨hU, hUB⟩ := basis_range unitVec (by
    intro a ha i
    exact congrFun ((unit_sum a).unique ha) (ULift.up i)) (fun y => ⟨fun i => y (ULift.up i), unit_sum _⟩)
  obtain ⟨hM, hMB⟩ := basis_range (mixed b) (mix_zero b) (mix_span b)
  obtain ⟨e⟩ := Cardinal.eq.mp (h₁ (lift_basis _ hUB) (lift_basis _ hMB))
  let e' := (Equiv.ofInjective (mixed b) hM).trans (e.symm.trans (Equiv.ofInjective unitVec hU).symm)
  exact (not_le_of_gt (index_lt b)) (Cardinal.mk_le_of_injective (e'.injective.comp Sum.inr_injective))
