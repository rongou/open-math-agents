import OMAStatements.S_arxiv_2604_23634

open OMA.S_arxiv_2604_23634

namespace OMA.P_arxiv_2604_23634

section PolymatroidBasics

lemma poly_nonneg {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsPolymatroid f) (A : Finset (Fin n)) :
    0 ≤ f A := by
  have h := hf.2.1 ∅ A (Finset.empty_subset A)
  rw [hf.1] at h
  exact h

lemma poly_zero {n : ℕ} : IsPolymatroid (0 : Finset (Fin n) → ℝ) := by
  refine ⟨rfl, fun _ _ _ => le_rfl, fun _ _ => by simp⟩

lemma poly_add {n : ℕ} {f g : Finset (Fin n) → ℝ} (hf : IsPolymatroid f) (hg : IsPolymatroid g) :
    IsPolymatroid (fun A => f A + g A) := by
  refine ⟨by simp [hf.1, hg.1], fun A B hAB => add_le_add (hf.2.1 A B hAB) (hg.2.1 A B hAB),
    fun A B => ?_⟩
  have h1 := hf.2.2 A B
  have h2 := hg.2.2 A B
  linarith

lemma poly_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) {f : Finset (Fin n) → ℝ} (hf : IsPolymatroid f) :
    IsPolymatroid (fun A => c * f A) := by
  refine ⟨by simp [hf.1], fun A B hAB => mul_le_mul_of_nonneg_left (hf.2.1 A B hAB) hc,
    fun A B => ?_⟩
  have h1 := hf.2.2 A B
  nlinarith

lemma poly_union_le_add {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsPolymatroid f)
    (A B : Finset (Fin n)) : f (A ∪ B) ≤ f A + f B := by
  have h1 := hf.2.2 A B
  have h2 := poly_nonneg hf (A ∩ B)
  linarith

lemma poly_subadd {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsPolymatroid f) (A : Finset (Fin n)) :
    f A ≤ ∑ i ∈ A, f {i} := by
  classical
  induction A using Finset.induction with
  | empty => simp [hf.1]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    have h1 := poly_union_le_add hf {x} s
    rw [Finset.singleton_union] at h1
    linarith

lemma poly_insert_le {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsPolymatroid f)
    (a : Fin n) (A : Finset (Fin n)) : f (insert a A) ≤ f A + f {a} := by
  have h1 := poly_union_le_add hf {a} A
  rw [Finset.singleton_union] at h1
  linarith

lemma poly_marginal_antitone {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : IsPolymatroid f)
    (a : Fin n) {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    f (insert a B) - f B ≤ f (insert a A) - f A := by
  have hsub := hf.2.2 (insert a A) B
  have hunion : insert a A ∪ B = insert a B := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ((rfl | hx) | hx)
      · exact Or.inl rfl
      · exact Or.inr (hAB hx)
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hx
  have hinter : A ⊆ insert a A ∩ B :=
    Finset.subset_inter (Finset.subset_insert a A) hAB
  have hmono := hf.2.1 A (insert a A ∩ B) hinter
  rw [hunion] at hsub
  linarith

lemma indepOf_iff_singleton_zero {n : ℕ} {a : Fin n} {h : Finset (Fin n) → ℝ}
    (hh : IsPolymatroid h) : IndepOf a h ↔ h {a} = 0 := by
  constructor
  · intro hi
    have h1 := hi ∅
    simpa [hh.1] using h1
  · intro h0 A
    have hle : h A ≤ h (insert a A) := hh.2.1 A (insert a A) (Finset.subset_insert a A)
    have hge : h (insert a A) ≤ h A + h {a} := poly_insert_le hh a A
    linarith

lemma reduced_smul {n : ℕ} {a : Fin n} {c : ℝ} (hc : 0 < c) {f : Finset (Fin n) → ℝ}
    (hf : IsReduced a f) : IsReduced a (fun A => c * f A) := by
  refine ⟨poly_smul (le_of_lt hc) hf.1, fun g h hg hh hind hEq => ?_⟩
  have hinv : 0 ≤ c⁻¹ := inv_nonneg.mpr (le_of_lt hc)
  have hres := hf.2 (fun A => c⁻¹ * g A) (fun A => c⁻¹ * h A)
    (poly_smul hinv hg) (poly_smul hinv hh)
    (fun A => by simp [hind A])
    (fun A => by
      have hA := hEq A
      have hc0 : c ≠ 0 := ne_of_gt hc
      field_simp [hc0] at hA ⊢
      linarith)
  intro A
  have hA := hres A
  exact (mul_eq_zero.mp hA).resolve_left (inv_ne_zero (ne_of_gt hc))

private lemma finrank_sub_congr {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {A B : Submodule R V} (h : A = B) : Module.finrank R ↥A = Module.finrank R ↥B := by
  subst h; rfl

lemma poly_subspace_rank {n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] (U : Fin n → Submodule (ZMod 2) V) :
    IsPolymatroid (fun A : Finset (Fin n) =>
      (Module.finrank (ZMod 2) ↥(A.sup U) : ℝ)) := by
  refine ⟨by simp, fun A B hAB => ?_, fun A B => ?_⟩
  · dsimp only
    have hle : A.sup U ≤ B.sup U := Finset.sup_mono hAB
    exact_mod_cast Submodule.finrank_mono hle
  · dsimp only
    have hsup : (A ∪ B).sup U = A.sup U ⊔ B.sup U := Finset.sup_union
    have hinf : (A ∩ B).sup U ≤ A.sup U ⊓ B.sup U :=
      le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right)
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (A.sup U) (B.sup U)
    have hle := Submodule.finrank_mono hinf
    rw [finrank_sub_congr hsup]
    have : Module.finrank (ZMod 2) ↥(A.sup U ⊔ B.sup U) +
        Module.finrank (ZMod 2) ↥((A ∩ B).sup U) ≤
        Module.finrank (ZMod 2) ↥(A.sup U) + Module.finrank (ZMod 2) ↥(B.sup U) := by
      omega
    exact_mod_cast this

end PolymatroidBasics

section Lemma2

/-- Lemma 2 of arXiv:2604.23634: Every polymatroid `f` with `f({a}) > 0` decomposes as
`f = g + h` with `g` `a`-reduced and `h` independent of `a`. -/
theorem exists_reduced_decomp {n : ℕ} (a : Fin n) (f : Finset (Fin n) → ℝ)
    (hf : IsPolymatroid f) (_hfa : 0 < f {a}) :
    ∃ g h : Finset (Fin n) → ℝ,
      IsReduced a g ∧ IsPolymatroid h ∧ IndepOf a h ∧ ∀ A, f A = g A + h A := by
  let K : Set (Finset (Fin n) → ℝ) :=
    { h | IsPolymatroid h ∧ h {a} = 0 ∧ IsPolymatroid (fun A => f A - h A) }
  have hK_nonempty : K.Nonempty := ⟨0, poly_zero, rfl, by simpa using hf⟩
  have hK_closed : IsClosed K := by
    have hclosed_poly : ∀ (φ : (Finset (Fin n) → ℝ) → (Finset (Fin n) → ℝ)),
        Continuous φ → IsClosed { h | IsPolymatroid (φ h) } := by
      intro φ hφ
      have h1 : IsClosed { h | φ h ∅ = 0 } :=
        isClosed_eq ((continuous_apply ∅).comp hφ) continuous_const
      have h2 : IsClosed { h | ∀ A B : Finset (Fin n), A ⊆ B → φ h A ≤ φ h B } := by
        simp only [Set.ofPred_forall]
        refine isClosed_iInter fun A => isClosed_iInter fun B => isClosed_iInter fun _ => ?_
        exact isClosed_le ((continuous_apply A).comp hφ) ((continuous_apply B).comp hφ)
      have h3 : IsClosed { h | ∀ A B : Finset (Fin n),
          φ h (A ∪ B) + φ h (A ∩ B) ≤ φ h A + φ h B } := by
        simp only [Set.ofPred_forall]
        refine isClosed_iInter fun A => isClosed_iInter fun B => ?_
        exact isClosed_le
          (((continuous_apply (A ∪ B)).comp hφ).add ((continuous_apply (A ∩ B)).comp hφ))
          (((continuous_apply A).comp hφ).add ((continuous_apply B).comp hφ))
      exact h1.inter (h2.inter h3)
    have hc1 := hclosed_poly id continuous_id
    have hc2 : IsClosed { h : Finset (Fin n) → ℝ | h {a} = 0 } :=
      isClosed_eq (continuous_apply {a}) continuous_const
    have hc3 := hclosed_poly (fun h A => f A - h A)
      (continuous_pi fun A => continuous_const.sub (continuous_apply A))
    exact hc1.inter (hc2.inter hc3)
  have hK_sub : K ⊆ Set.pi Set.univ (fun A : Finset (Fin n) => Set.Icc (0 : ℝ) (f A)) := by
    intro h ⟨hh, _, hfh⟩ A _
    refine ⟨poly_nonneg hh A, ?_⟩
    have hnn := poly_nonneg hfh A
    linarith
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  rcases hK_compact.exists_isMaxOn hK_nonempty (continuous_apply Finset.univ).continuousOn with
    ⟨h₀, hh₀K, hmax⟩
  rcases hh₀K with ⟨hh₀, hh₀a, hfh₀⟩
  let g : Finset (Fin n) → ℝ := fun A => f A - h₀ A
  have hg_red : IsReduced a g := by
    refine ⟨hfh₀, fun g' h' hg' hh' hind' hEq => ?_⟩
    have hh'a : h' {a} = 0 := (indepOf_iff_singleton_zero hh').mp hind'
    have hsum_mem : (fun A => h₀ A + h' A) ∈ K := by
      refine ⟨poly_add hh₀ hh', by simp [hh₀a, hh'a], ?_⟩
      have heq_fn : (fun A => f A - (h₀ A + h' A)) = g' := by
        funext A
        have hA := hEq A
        simp only [g] at hA
        linarith
      rw [heq_fn]
      exact hg'
    have hle : h₀ Finset.univ + h' Finset.univ ≤ h₀ Finset.univ := hmax hsum_mem
    have htop : h' Finset.univ ≤ 0 := by linarith
    intro A
    have h1 := poly_nonneg hh' A
    have h2 := hh'.2.1 A Finset.univ (Finset.subset_univ A)
    linarith
  refine ⟨g, h₀, hg_red, hh₀, (indepOf_iff_singleton_zero hh₀).mpr hh₀a, fun A => ?_⟩
  simp [g]

end Lemma2

section Hadamard

-- Note: the hand-built Gram-Schmidt development (`vecDot`, `vecDot_comm`, `vecDot_self_nonneg`,
-- `vecDot_self_eq_zero`, `vecDot_sub_left`, `vecDot_add_left`, `vecDot_smul_left`,
-- `vecDot_sum_left`, `gsVec`, `gsVec_def`, `gsVec_orth_lt`, `gsVec_orth`, `gsVec_norm_le`,
-- `det_updateRow_sub_sum`, `gsVec_det`) was removed; `hadamard_sq` (same statement) now has a
-- rewritten proof via Mathlib's `Orientation.abs_volumeForm_apply_le`.

/-- Hadamard's inequality: `(det A)^2 ≤ ∏ i, ∑ j, (A i j)^2`. -/
lemma hadamard_sq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (A.det) ^ 2 ≤ ∏ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h := b.toBasis.orientation.abs_volumeForm_apply_le (fun i => WithLp.toLp 2 (A i))
  rw [Orientation.volumeForm_robust' _ b, Module.Basis.det_apply, ← Matrix.det_transpose] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, ← Finset.prod_pow] at h2
  simp [EuclideanSpace.real_norm_sq_eq, b, Module.Basis.toMatrix_apply, Matrix.transpose] at h2
  exact h2

end Hadamard

section UpperBound

/-- Integer row vectors encoding the linear inequalities of the polymatroid cone on `Fin n`. -/
private def polyRows (n : ℕ) : Finset (Finset (Fin n) → ℤ) :=
  let rPoint : Finset (Finset (Fin n) → ℤ) := {Pi.single (∅ : Finset (Fin n)) (1 : ℤ)}
  let rMono : Finset (Finset (Fin n) → ℤ) :=
    ((Finset.univ : Finset (Finset (Fin n))) ×ˢ (Finset.univ : Finset (Finset (Fin n)))).filter
      (fun p => p.1 ⊆ p.2) |>.image
      (fun p => (Pi.single p.2 (1 : ℤ) : Finset (Fin n) → ℤ) - Pi.single p.1 (1 : ℤ))
  let rSub : Finset (Finset (Fin n) → ℤ) :=
    ((Finset.univ : Finset (Finset (Fin n))) ×ˢ (Finset.univ : Finset (Finset (Fin n)))).image
      (fun p =>
        (Pi.single p.1 (1 : ℤ) : Finset (Fin n) → ℤ) + Pi.single p.2 (1 : ℤ) -
        Pi.single (p.1 ∪ p.2) (1 : ℤ) - Pi.single (p.1 ∩ p.2) (1 : ℤ))
  rPoint ∪ rMono ∪ rSub

private def evalRow {n : ℕ} (r : Finset (Fin n) → ℤ) (v : Finset (Fin n) → ℝ) : ℝ :=
  ∑ A : Finset (Fin n), (r A : ℝ) * v A

private lemma evalRow_add {n : ℕ} (r : Finset (Fin n) → ℤ) (u v : Finset (Fin n) → ℝ) :
    evalRow r (u + v) = evalRow r u + evalRow r v := by
  unfold evalRow
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma evalRow_sub {n : ℕ} (r : Finset (Fin n) → ℤ) (u v : Finset (Fin n) → ℝ) :
    evalRow r (u - v) = evalRow r u - evalRow r v := by
  unfold evalRow
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma evalRow_smul {n : ℕ} (r : Finset (Fin n) → ℤ) (c : ℝ) (v : Finset (Fin n) → ℝ) :
    evalRow r (c • v) = c * evalRow r v := by
  unfold evalRow
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => by ring

private lemma evalRow_single {n : ℕ} (A : Finset (Fin n)) (v : Finset (Fin n) → ℝ) :
    evalRow (Pi.single A (1 : ℤ)) v = v A := by
  unfold evalRow
  rw [Finset.sum_eq_single A]
  · simp
  · intro B _ hBA
    simp [Pi.single_eq_of_ne hBA]
  · intro h; exact absurd (Finset.mem_univ A) h

private lemma evalRow_sub_single {n : ℕ} (A B : Finset (Fin n)) (v : Finset (Fin n) → ℝ) :
    evalRow ((Pi.single B (1 : ℤ) : Finset (Fin n) → ℤ) - Pi.single A (1 : ℤ)) v = v B - v A := by
  have h : evalRow ((Pi.single B (1 : ℤ) : Finset (Fin n) → ℤ) - Pi.single A (1 : ℤ)) v =
      evalRow (Pi.single B (1 : ℤ)) v - evalRow (Pi.single A (1 : ℤ)) v := by
    unfold evalRow
    simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h, evalRow_single, evalRow_single]

private lemma evalRow_submod {n : ℕ} (A B : Finset (Fin n)) (v : Finset (Fin n) → ℝ) :
    evalRow ((Pi.single A (1 : ℤ) : Finset (Fin n) → ℤ) + Pi.single B (1 : ℤ) -
      Pi.single (A ∪ B) (1 : ℤ) - Pi.single (A ∩ B) (1 : ℤ)) v =
    v A + v B - v (A ∪ B) - v (A ∩ B) := by
  have h : evalRow ((Pi.single A (1 : ℤ) : Finset (Fin n) → ℤ) + Pi.single B (1 : ℤ) -
      Pi.single (A ∪ B) (1 : ℤ) - Pi.single (A ∩ B) (1 : ℤ)) v =
      evalRow (Pi.single A (1 : ℤ)) v + evalRow (Pi.single B (1 : ℤ)) v -
      evalRow (Pi.single (A ∪ B) (1 : ℤ)) v - evalRow (Pi.single (A ∩ B) (1 : ℤ)) v := by
    unfold evalRow
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h, evalRow_single, evalRow_single, evalRow_single, evalRow_single]

private lemma isPolymatroid_iff_rows {n : ℕ} (f : Finset (Fin n) → ℝ) :
    IsPolymatroid f ↔ f ∅ = 0 ∧ ∀ r ∈ polyRows n, 0 ≤ evalRow r f := by
  constructor
  · intro hf
    refine ⟨hf.1, fun r hr => ?_⟩
    simp only [polyRows, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hr
    rcases hr with (rfl | ⟨⟨A, B⟩, hAB, rfl⟩) | ⟨⟨A, B⟩, rfl⟩
    · rw [evalRow_single, hf.1]
    · rw [evalRow_sub_single]; linarith [hf.2.1 A B hAB]
    · rw [evalRow_submod]; linarith [hf.2.2 A B]
  · rintro ⟨h0, hrows⟩
    refine ⟨h0, fun A B hAB => ?_, fun A B => ?_⟩
    · have hr : ((Pi.single B (1 : ℤ) : Finset (Fin n) → ℤ) - Pi.single A (1 : ℤ)) ∈
          polyRows n := by
        simp only [polyRows, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_product, Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨(A, B), hAB, rfl⟩)
      have h := hrows _ hr
      rw [evalRow_sub_single] at h
      linarith
    · have hr : ((Pi.single A (1 : ℤ) : Finset (Fin n) → ℤ) + Pi.single B (1 : ℤ) -
          Pi.single (A ∪ B) (1 : ℤ) - Pi.single (A ∩ B) (1 : ℤ)) ∈ polyRows n := by
        simp only [polyRows, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨(A, B), rfl⟩
      have h := hrows _ hr
      rw [evalRow_submod] at h
      linarith

private lemma polyRow_norm_sq_le {n : ℕ} {r : Finset (Fin n) → ℤ} (hr : r ∈ polyRows n) :
    ∑ X : Finset (Fin n), (r X : ℝ) ^ 2 ≤ 4 := by
  classical
  simp only [polyRows, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hr
  rcases hr with (rfl | ⟨⟨A, B⟩, _, rfl⟩) | ⟨⟨A, B⟩, rfl⟩
  · rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · norm_num
    · intro X _ hX; simp [Pi.single_eq_of_ne hX]
    · intro h; exact absurd (Finset.mem_univ _) h
  · set r : Finset (Fin n) → ℤ :=
      (Pi.single B (1 : ℤ) : Finset (Fin n) → ℤ) - Pi.single A (1 : ℤ)
    have hsub : ∑ X : Finset (Fin n), (r X : ℝ) ^ 2 =
        ∑ X ∈ ({A, B} : Finset (Finset (Fin n))), (r X : ℝ) ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun X _ hX => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hX
      simp [r, Pi.single_eq_of_ne hX.1, Pi.single_eq_of_ne hX.2]
    calc ∑ X : Finset (Fin n), (r X : ℝ) ^ 2
        = ∑ X ∈ ({A, B} : Finset (Finset (Fin n))), (r X : ℝ) ^ 2 := hsub
      _ ≤ ∑ _X ∈ ({A, B} : Finset (Finset (Fin n))), (1 : ℝ) := by
          refine Finset.sum_le_sum fun X _ => ?_
          by_cases hAB : A = B
          · subst hAB; simp [r]
          · by_cases hXA : X = A
            · subst hXA; simp [r, Pi.single_eq_of_ne hAB]
            · by_cases hXB : X = B
              · subst hXB; simp [r, Pi.single_eq_of_ne (Ne.symm hAB)]
              · simp [r, Pi.single_eq_of_ne hXA, Pi.single_eq_of_ne hXB]
      _ = ({A, B} : Finset (Finset (Fin n))).card := by simp
      _ ≤ 2 := by exact_mod_cast Finset.card_le_two
      _ ≤ 4 := by norm_num
  · set r : Finset (Fin n) → ℤ :=
      (Pi.single A (1 : ℤ) : Finset (Fin n) → ℤ) + Pi.single B (1 : ℤ) -
        Pi.single (A ∪ B) (1 : ℤ) - Pi.single (A ∩ B) (1 : ℤ)
    by_cases hAB : A ⊆ B
    · have hu : A ∪ B = B := Finset.union_eq_right.mpr hAB
      have hi : A ∩ B = A := Finset.inter_eq_left.mpr hAB
      have hz : ∑ X : Finset (Fin n), (r X : ℝ) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun X _ => ?_
        simp only [r, hu, hi, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
        ring
      linarith
    · by_cases hBA : B ⊆ A
      · have hu : A ∪ B = A := Finset.union_eq_left.mpr hBA
        have hi : A ∩ B = B := Finset.inter_eq_right.mpr hBA
        have hz : ∑ X : Finset (Fin n), (r X : ℝ) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun X _ => ?_
          simp only [r, hu, hi, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
          ring
        linarith
      · have hne_AB : A ≠ B := fun h => hAB (h ▸ Finset.Subset.refl _)
        have hne_Au : A ≠ A ∪ B := fun h => hBA (h ▸ Finset.subset_union_right)
        have hne_Bu : B ≠ A ∪ B := fun h => hAB (h ▸ Finset.subset_union_left)
        have hne_Ai : A ≠ A ∩ B := fun h => hAB (h ▸ Finset.inter_subset_right)
        have hne_Bi : B ≠ A ∩ B := fun h => hBA (h ▸ Finset.inter_subset_left)
        have hne_ui : A ∪ B ≠ A ∩ B := fun h =>
          hAB (Finset.subset_union_left.trans (h ▸ Finset.inter_subset_right))
        let S4 : Finset (Finset (Fin n)) := {A, B, A ∪ B, A ∩ B}
        have hsub : ∑ X : Finset (Fin n), (r X : ℝ) ^ 2 = ∑ X ∈ S4, (r X : ℝ) ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun X _ hX => ?_).symm
          simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hX
          simp [r, Pi.single_eq_of_ne hX.1, Pi.single_eq_of_ne hX.2.1,
            Pi.single_eq_of_ne hX.2.2.1, Pi.single_eq_of_ne hX.2.2.2]
        rw [hsub]
        have hterm : ∀ X ∈ S4, (r X : ℝ) ^ 2 ≤ 1 := by
          intro X hX
          simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl | rfl | rfl
          · simp [r, Pi.single_eq_of_ne hne_AB, Pi.single_eq_of_ne hne_Au,
              Pi.single_eq_of_ne hne_Ai]
          · simp [r, Pi.single_eq_of_ne hne_AB.symm, Pi.single_eq_of_ne hne_Bu,
              Pi.single_eq_of_ne hne_Bi]
          · simp [r, Pi.single_eq_of_ne hne_Au.symm, Pi.single_eq_of_ne hne_Bu.symm,
              Pi.single_eq_of_ne hne_ui]
          · simp [r, Pi.single_eq_of_ne hne_Ai.symm, Pi.single_eq_of_ne hne_Bi.symm,
              Pi.single_eq_of_ne hne_ui.symm]
        calc _ ≤ ∑ _X ∈ S4, (1 : ℝ) := Finset.sum_le_sum hterm
          _ = (S4.card : ℝ) := by simp
          _ ≤ 4 := by
              have hc : S4.card ≤ 4 := by
                calc S4.card ≤ 1 + ({B, A ∪ B, A ∩ B} : Finset (Finset (Fin n))).card :=
                      by simpa [S4, add_comm] using Finset.card_insert_le A {B, A ∪ B, A ∩ B}
                  _ ≤ 1 + (1 + ({A ∪ B, A ∩ B} : Finset (Finset (Fin n))).card) := by
                      have := Finset.card_insert_le B {A ∪ B, A ∩ B}; omega
                  _ ≤ 1 + (1 + 2) := by
                      have := Finset.card_le_two (a := A ∪ B) (b := A ∩ B); omega
                  _ = 4 := rfl
              exact_mod_cast hc

/-- The tight-constraint subspace `W(f)` of a polymatroid `f`. -/
private def tightSubspace {n : ℕ} (f : Finset (Fin n) → ℝ) :
    Submodule ℝ (Finset (Fin n) → ℝ) where
  carrier := { v | ∀ r ∈ polyRows n, evalRow r f = 0 → evalRow r v = 0 }
  add_mem' hu hv r hr hrf := by rw [evalRow_add, hu r hr hrf, hv r hr hrf, add_zero]
  zero_mem' r _ _ := by unfold evalRow; simp
  smul_mem' c _ hv r hr hrf := by rw [evalRow_smul, hv r hr hrf, mul_zero]

private lemma mem_tightSubspace_self {n : ℕ} (f : Finset (Fin n) → ℝ) :
    f ∈ tightSubspace f :=
  fun _ _ h => h

private lemma tightSubspace_empty_zero {n : ℕ} {f : Finset (Fin n) → ℝ} (hf : f ∅ = 0)
    {v : Finset (Fin n) → ℝ} (hv : v ∈ tightSubspace f) : v ∅ = 0 := by
  have hr : (Pi.single (∅ : Finset (Fin n)) (1 : ℤ)) ∈ polyRows n := by
    simp [polyRows]
  have hrf : evalRow (Pi.single (∅ : Finset (Fin n)) (1 : ℤ)) f = 0 := by
    rw [evalRow_single, hf]
  have hrv := hv _ hr hrf
  rwa [evalRow_single] at hrv

private lemma dot_orth_finrank_le {ι : Type*} [Fintype ι]
    (U V : Submodule ℝ (ι → ℝ))
    (horth : ∀ u ∈ U, ∀ v ∈ V, ∑ x : ι, u x * v x = 0) :
    Module.finrank ℝ U + Module.finrank ℝ V ≤ Fintype.card ι := by
  have hdisj : U ⊓ V = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxU, hxV⟩
    rw [Submodule.mem_bot]
    funext i
    have h0 := horth x hxU x hxV
    have hsq : x i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (x k)).mp h0 i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hsq
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hdisj, finrank_bot, add_zero] at hsum
  have hle : Module.finrank ℝ ↥(U ⊔ V) ≤ Module.finrank ℝ (ι → ℝ) := Submodule.finrank_le _
  rw [Module.finrank_fintype_fun_eq_card] at hle
  omega

/-- Base case: if `finrank (tightSubspace f) = 1` and `f({a}) = 1`, then `f({b}) ≤ 2^(2^n - 1)`. -/
private lemma bound_of_finrank_one {n : ℕ} (a b : Fin n) (f : Finset (Fin n) → ℝ)
    (hf : IsPolymatroid f) (hfa : f {a} = 1)
    (hdim : Module.finrank ℝ (tightSubspace f) = 1) :
    f {b} ≤ (2 : ℝ) ^ (2 ^ n - 1) := by
  classical
  by_cases hba : b = a
  · subst hba
    rw [hfa]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  let T : Finset (Finset (Fin n) → ℤ) := (polyRows n).filter (fun r => evalRow r f = 0)
  let rowVec : (Finset (Fin n) → ℤ) → (Finset (Fin n) → ℝ) := fun r A => (r A : ℝ)
  let U : Submodule ℝ (Finset (Fin n) → ℝ) := Submodule.span ℝ (rowVec '' (T : Set _))
  have hfinU : 2 ^ n - 1 ≤ Module.finrank ℝ U := by
    let Φ : (Finset (Fin n) → ℝ) →ₗ[ℝ] (U →ₗ[ℝ] ℝ) :=
      { toFun := fun v =>
          { toFun := fun u => ∑ A : Finset (Fin n), u.1 A * v A
            map_add' := fun u₁ u₂ => by simp [add_mul, Finset.sum_add_distrib]
            map_smul' := fun c u => by
              simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun A _ => by ring }
        map_add' := fun v₁ v₂ => by
          ext u; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext u
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => by ring }
    have hker : LinearMap.ker Φ = tightSubspace f := by
      ext v
      simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
      constructor
      · intro hv r hr hrf
        have hrT : r ∈ T := Finset.mem_filter.mpr ⟨hr, hrf⟩
        have hu : rowVec r ∈ U := Submodule.subset_span ⟨r, hrT, rfl⟩
        exact hv ⟨rowVec r, hu⟩
      · intro hv ⟨u, hu⟩
        show ∑ A : Finset (Fin n), u A * v A = 0
        induction hu using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨r, hrT, rfl⟩
          rcases Finset.mem_filter.mp hrT with ⟨hr, hrf⟩
          exact hv r hr hrf
        | zero => simp
        | add x y _ _ ihx ihy =>
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          rw [ihx, ihy, add_zero]
        | smul c x _ ihx =>
          simp only [Pi.smul_apply, smul_eq_mul]
          have : ∑ A : Finset (Fin n), c * x A * v A = c * ∑ A : Finset (Fin n), x A * v A := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by ring
          rw [this, ihx, mul_zero]
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hker, hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_finset, Fintype.card_fin] at hrk
    have hle : Module.finrank ℝ (LinearMap.range Φ) ≤ Module.finrank ℝ (U →ₗ[ℝ] ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_linearMap, Module.finrank_self, mul_one] at hle
    omega
  have horth_Uf : ∀ u ∈ U, ∑ A : Finset (Fin n), u A * f A = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨r, hrT, rfl⟩
      exact (Finset.mem_filter.mp hrT).2
    | zero => simp
    | add x y _ _ ihx ihy =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; linarith
    | smul c x _ ihx =>
      simp only [Pi.smul_apply, smul_eq_mul]
      have : ∑ A : Finset (Fin n), c * x A * f A = c * ∑ A : Finset (Fin n), x A * f A := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by ring
      rw [this, ihx, mul_zero]
  have hf_ne : f ≠ 0 := by
    intro h0; have := congrFun h0 {a}; simp [hfa] at this
  have hfinU_le : Module.finrank ℝ U ≤ 2 ^ n - 1 := by
    have h1 := dot_orth_finrank_le U (Submodule.span ℝ {f}) (by
      intro u hu v hv
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      have : ∑ A : Finset (Fin n), u A * (c * f A) = c * ∑ A : Finset (Fin n), u A * f A := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by ring
      rw [this, horth_Uf u hu, mul_zero])
    rw [Fintype.card_finset, Fintype.card_fin, finrank_span_singleton hf_ne] at h1
    omega
  have hfinU_eq : Module.finrank ℝ U = 2 ^ n - 1 := le_antisymm hfinU_le hfinU
  rcases exists_linearIndependent ℝ (rowVec '' (T : Set _)) with ⟨B_set, hBsub, hBspan, hBli⟩
  have hBfin : B_set.Finite := (T.finite_toSet.image rowVec).subset hBsub
  let B_fin : Finset (Finset (Fin n) → ℝ) := hBfin.toFinset
  have hBspan' : Submodule.span ℝ (B_fin : Set _) = U := by
    have : (B_fin : Set _) = B_set := hBfin.coe_toFinset
    rw [this, hBspan]
  have hBli' : LinearIndependent ℝ (fun x : ↥B_fin => x.1) := by
    have hEq : (B_fin : Set _) = B_set := hBfin.coe_toFinset
    exact hBli.comp (fun x : ↥B_fin => (⟨x.1, hEq ▸ x.2⟩ : ↥B_set))
      (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
  have hBcard : B_fin.card = 2 ^ n - 1 := by
    have h1 := finrank_span_eq_card hBli'
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hBspan', hfinU_eq, Fintype.card_coe] at h1
    exact h1.symm
  set D : ℕ := 2 ^ n - 1
  have hDpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  let eRow : Fin D ≃ ↥B_fin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])).symm
  have hpick : ∀ i : Fin D, ∃ r ∈ T, rowVec r = (eRow i).1 := by
    intro i
    have hmem : (eRow i).1 ∈ rowVec '' (T : Set _) :=
      hBsub (hBfin.mem_toFinset.mp (eRow i).2)
    rcases hmem with ⟨r, hr, hEq⟩
    exact ⟨r, hr, hEq⟩
  choose rRow hrRowT hrRowEq using hpick
  let S_no_a := { A : Finset (Fin n) // A ≠ {a} }
  have hcard_no_a : Fintype.card S_no_a = D := by
    have h1 : Fintype.card S_no_a = Fintype.card (Finset (Fin n)) - 1 := by
      simp [S_no_a, Fintype.card_subtype_compl]
    rw [h1, Fintype.card_finset, Fintype.card_fin]
  let eCol : Fin D ≃ S_no_a := (Fintype.equivFinOfCardEq hcard_no_a).symm
  let M_a : Matrix (Fin D) (Fin D) ℤ := Matrix.of fun i j => rRow i (eCol j).1
  let col_a : Fin D → ℤ := fun i => rRow i {a}
  let x : Fin D → ℝ := fun j => f (eCol j).1
  have hMx : (M_a.map (Int.cast : ℤ → ℝ)).mulVec x = -(fun i => (col_a i : ℝ)) := by
    funext i
    have h0 : evalRow (rRow i) f = 0 := (Finset.mem_filter.mp (hrRowT i)).2
    unfold evalRow at h0
    have hsplit : ∑ A : Finset (Fin n), (rRow i A : ℝ) * f A =
        (rRow i {a} : ℝ) * f {a} +
        ∑ A ∈ Finset.univ.erase ({a} : Finset (Fin n)), (rRow i A : ℝ) * f A :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ {a})).symm
    have hsum_eq : ∑ A ∈ Finset.univ.erase ({a} : Finset (Fin n)), (rRow i A : ℝ) * f A =
        ∑ j : Fin D, (rRow i (eCol j).1 : ℝ) * f (eCol j).1 := by
      symm
      refine Finset.sum_bij (fun j _ => (eCol j).1)
        (fun j _ => Finset.mem_erase.mpr ⟨(eCol j).2, Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => eCol.injective (Subtype.ext h))
        (fun A hA => ⟨eCol.symm ⟨A, (Finset.mem_erase.mp hA).1⟩, Finset.mem_univ _, by simp⟩)
        (fun _ _ => rfl)
    rw [hsplit, hfa, mul_one, hsum_eq] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M_a, Matrix.of_apply, Pi.neg_apply,
      col_a, x]
    linarith
  have hMdet_cast : (M_a.map (Int.cast : ℤ → ℝ)).det = (M_a.det : ℝ) := by
    change (M_a.map (Int.castRingHom ℝ)).det = (Int.castRingHom ℝ) M_a.det
    exact (RingHom.map_det (Int.castRingHom ℝ) M_a).symm
  have hdet_ne : (M_a.det : ℝ) ≠ 0 := by
    intro hdet0
    have hdet_real : (M_a.map (Int.cast : ℤ → ℝ)).det = 0 := by
      rw [hMdet_cast, hdet0]
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet_real with ⟨w, hw_ne, hMw⟩
    let w' : Finset (Fin n) → ℝ := fun A =>
      if h : A = {a} then 0 else w (eCol.symm ⟨A, h⟩)
    have hw'_ne : w' ≠ 0 := by
      intro h0
      apply hw_ne
      funext j
      have hj := congrFun h0 (eCol j).1
      simp only [w', dif_neg (eCol j).2, Pi.zero_apply] at hj
      simpa using hj
    have hfw'_li : LinearIndependent ℝ ![f, w'] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hca : c 0 * f {a} + c 1 * w' {a} = 0 := by
        have := congrFun hc {a}
        simpa [Fin.sum_univ_two] using this
      have hc0 : c 0 = 0 := by
        simp only [w', dif_pos rfl, mul_zero, add_zero, hfa, mul_one] at hca
        exact hca
      have hc1 : c 1 = 0 := by
        have h1 : c 1 • w' = 0 := by
          simpa [Fin.sum_univ_two, hc0] using hc
        exact (smul_eq_zero.mp h1).resolve_right hw'_ne
      fin_cases i <;> assumption
    have hdimV : Module.finrank ℝ (Submodule.span ℝ (Set.range ![f, w'])) = 2 := by
      rw [finrank_span_eq_card hfw'_li, Fintype.card_fin]
    have horth_w' : ∀ u ∈ U, ∑ A : Finset (Fin n), u A * w' A = 0 := by
      have hB_orth : ∀ i : Fin D, ∑ A : Finset (Fin n), (eRow i).1 A * w' A = 0 := by
        intro i
        rw [← hrRowEq i]
        have hsplit : ∑ A : Finset (Fin n), rowVec (rRow i) A * w' A =
            rowVec (rRow i) {a} * w' {a} +
            ∑ A ∈ Finset.univ.erase ({a} : Finset (Fin n)), rowVec (rRow i) A * w' A :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ {a})).symm
        rw [hsplit]
        simp only [w', dif_pos rfl, mul_zero, zero_add]
        have hsum_eq : ∑ A ∈ Finset.univ.erase ({a} : Finset (Fin n)),
            rowVec (rRow i) A * (if h : A = {a} then 0 else w (eCol.symm ⟨A, h⟩)) =
            ∑ j : Fin D, (rRow i (eCol j).1 : ℝ) * w j := by
          symm
          refine Finset.sum_bij (fun j _ => (eCol j).1)
            (fun j _ => Finset.mem_erase.mpr ⟨(eCol j).2, Finset.mem_univ _⟩)
            (fun j₁ _ j₂ _ h => eCol.injective (Subtype.ext h))
            (fun A hA => ⟨eCol.symm ⟨A, (Finset.mem_erase.mp hA).1⟩, Finset.mem_univ _, by simp⟩)
            (fun j _ => by simp [rowVec, dif_neg (eCol j).2])
        rw [hsum_eq]
        have hMi := congrFun hMw i
        simpa [Matrix.mulVec, dotProduct, M_a] using hMi
      intro u hu
      rw [← hBspan'] at hu
      induction hu using Submodule.span_induction with
      | mem z hz =>
        have hz' := hB_orth (eRow.symm ⟨z, hz⟩)
        simpa using hz'
      | zero => simp
      | add y z _ _ ihy ihz =>
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; linarith
      | smul c y _ ihy =>
        simp only [Pi.smul_apply, smul_eq_mul]
        have : ∑ A : Finset (Fin n), c * y A * w' A = c * ∑ A : Finset (Fin n), y A * w' A := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by ring
        rw [this, ihy, mul_zero]
    have hcontra := dot_orth_finrank_le U (Submodule.span ℝ (Set.range ![f, w'])) (by
      intro u hu v hv
      induction hv using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨k, rfl⟩
        fin_cases k
        · exact horth_Uf u hu
        · exact horth_w' u hu
      | zero => simp
      | add y z _ _ ihy ihz =>
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; linarith
      | smul c y _ ihy =>
        simp only [Pi.smul_apply, smul_eq_mul]
        have : ∑ A : Finset (Fin n), u A * (c * y A) = c * ∑ A : Finset (Fin n), u A * y A := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by ring
        rw [this, ihy, mul_zero])
    rw [hfinU_eq, hdimV, Fintype.card_finset, Fintype.card_fin] at hcontra
    omega
  have hdet_ge_one : (1 : ℝ) ≤ |(M_a.det : ℝ)| := by
    have hne_int : M_a.det ≠ 0 := by exact_mod_cast hdet_ne
    have h1 : (1 : ℤ) ≤ |M_a.det| := Int.one_le_abs hne_int
    exact_mod_cast h1
  have hba_set : ({b} : Finset (Fin n)) ≠ {a} := by
    intro h; exact hba (Finset.singleton_injective h)
  let jb : Fin D := eCol.symm ⟨{b}, hba_set⟩
  let M_b : Matrix (Fin D) (Fin D) ℝ :=
    Matrix.updateCol (M_a.map (Int.cast : ℤ → ℝ)) jb (-(fun i => (col_a i : ℝ)))
  have hcramer : M_b.det = (M_a.det : ℝ) * f {b} := by
    have hjb : Matrix.cramer (M_a.map (Int.cast : ℤ → ℝ))
        ((M_a.map (Int.cast : ℤ → ℝ)).mulVec x) jb =
        (M_a.map (Int.cast : ℤ → ℝ)).det * x jb := by
      have h1 : (M_a.map (Int.cast : ℤ → ℝ)).det • x =
          Matrix.cramer (M_a.map (Int.cast : ℤ → ℝ))
            ((M_a.map (Int.cast : ℤ → ℝ)).mulVec x) := by
        rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec]
      simpa [Pi.smul_apply, smul_eq_mul] using (congrFun h1 jb).symm
    rw [hMx] at hjb
    have hxb : x jb = f {b} := by simp [x, jb]
    rw [hMdet_cast, hxb] at hjb
    simpa [M_b, Matrix.cramer_apply] using hjb
  have hMb_had : (M_b.det) ^ 2 ≤ ((2 : ℝ) ^ D) ^ 2 := by
    have hh := hadamard_sq M_b
    have hrow : ∀ i : Fin D, ∑ j : Fin D, (M_b i j) ^ 2 ≤ 4 := by
      intro i
      let φ : Fin D → Finset (Fin n) := fun j => if j = jb then {a} else (eCol j).1
      have hφ_inj : Function.Injective φ := by
        intro j₁ j₂ h
        by_cases h1 : j₁ = jb <;> by_cases h2 : j₂ = jb
        · exact h1.trans h2.symm
        · simp only [φ, if_pos h1, if_neg h2] at h
          exact absurd h.symm (eCol j₂).2
        · simp only [φ, if_neg h1, if_pos h2] at h
          exact absurd h (eCol j₁).2
        · simp only [φ, if_neg h1, if_neg h2] at h
          exact eCol.injective (Subtype.ext h)
      have hsum_le : ∑ j : Fin D, (M_b i j) ^ 2 ≤
          ∑ A : Finset (Fin n), (rRow i A : ℝ) ^ 2 := by
        have hterm : ∀ j : Fin D, (M_b i j) ^ 2 = (rRow i (φ j) : ℝ) ^ 2 := by
          intro j
          by_cases hj : j = jb
          · subst hj
            simp [M_b, Matrix.updateCol_self, φ, col_a]
          · simp [M_b, M_a, φ, hj]
        simp_rw [hterm]
        rw [← Finset.sum_image (f := fun A => (rRow i A : ℝ) ^ 2)
          (g := φ) (fun j₁ _ j₂ _ h => hφ_inj h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun A => sq_nonneg _
      exact le_trans hsum_le (polyRow_norm_sq_le (Finset.mem_filter.mp (hrRowT i)).1)
    calc (M_b.det) ^ 2
        ≤ ∏ i : Fin D, ∑ j : Fin D, (M_b i j) ^ 2 := hh
      _ ≤ ∏ _i : Fin D, (4 : ℝ) :=
          Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
            (fun i _ => hrow i)
      _ = (4 : ℝ) ^ D := by simp
      _ = ((2 : ℝ) ^ D) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hMb_abs : |M_b.det| ≤ (2 : ℝ) ^ D := by
    have hsq : |M_b.det| ^ 2 ≤ ((2 : ℝ) ^ D) ^ 2 := by simpa [sq_abs] using hMb_had
    nlinarith [abs_nonneg M_b.det, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) D]
  have hfb_nn : 0 ≤ f {b} := poly_nonneg hf {b}
  have hprod : |(M_a.det : ℝ)| * f {b} = |M_b.det| := by
    rw [hcramer, abs_mul, abs_of_nonneg hfb_nn]
  calc f {b} = 1 * f {b} := (one_mul _).symm
    _ ≤ |(M_a.det : ℝ)| * f {b} := mul_le_mul_of_nonneg_right hdet_ge_one hfb_nn
    _ = |M_b.det| := hprod
    _ ≤ (2 : ℝ) ^ D := hMb_abs

/-- Strong induction on `dim (tightSubspace f)`: every `a`-reduced polymatroid `f` with
`f({a}) = 1` satisfies `f({b}) ≤ 2^(2^n - 1)`. -/
private lemma reduced_singleton_le_aux {n : ℕ} (a b : Fin n) :
    ∀ k : ℕ, ∀ f : Finset (Fin n) → ℝ,
      IsReduced a f → f {a} = 1 → Module.finrank ℝ (tightSubspace f) ≤ k →
      f {b} ≤ (2 : ℝ) ^ (2 ^ n - 1) := by
  intro k
  induction k with
  | zero =>
    intro f _ hfa hdim
    have hf_ne : f ≠ 0 := by intro h0; have := congrFun h0 {a}; simp [hfa] at this
    have h1 : 1 ≤ Module.finrank ℝ (tightSubspace f) := by
      have hsub : Submodule.span ℝ {f} ≤ tightSubspace f :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_tightSubspace_self f))
      have := Submodule.finrank_mono hsub
      rwa [finrank_span_singleton hf_ne] at this
    omega
  | succ k ih =>
    intro f hred hfa hdim
    by_cases hle : Module.finrank ℝ (tightSubspace f) ≤ k
    · exact ih f hred hfa hle
    have hdim_eq : Module.finrank ℝ (tightSubspace f) = k + 1 := by omega
    by_cases hk0 : k = 0
    · subst hk0
      exact bound_of_finrank_one a b f hred.1 hfa hdim_eq
    have hf_ne : f ≠ 0 := by intro h0; have := congrFun h0 {a}; simp [hfa] at this
    have hspan_lt : Submodule.span ℝ {f} < tightSubspace f := by
      refine lt_of_le_of_ne
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_tightSubspace_self f))) ?_
      intro hEq
      have h1 : Module.finrank ℝ (tightSubspace f) = 1 := by
        rw [← hEq, finrank_span_singleton hf_ne]
      omega
    have hex_v : ∃ v ∈ tightSubspace f, v ∉ Submodule.span ℝ {f} := by
      by_contra h
      push Not at h
      exact ne_of_lt hspan_lt (le_antisymm (le_of_lt hspan_lt) h)
    rcases hex_v with ⟨v₀, hv₀W, hv₀not⟩
    let v : Finset (Fin n) → ℝ := v₀ - (v₀ {a}) • f
    have hvW : v ∈ tightSubspace f :=
      (tightSubspace f).sub_mem hv₀W ((tightSubspace f).smul_mem _ (mem_tightSubspace_self f))
    have hva : v {a} = 0 := by simp [v, hfa]
    have hv0 : v ∅ = 0 := tightSubspace_empty_zero hred.1.1 hvW
    have hv_ne : v ≠ 0 := by
      intro h0
      apply hv₀not
      have : v₀ = (v₀ {a}) • f := sub_eq_zero.mp h0
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hnot_poly : ∀ w : Finset (Fin n) → ℝ,
        w ∈ tightSubspace f → w {a} = 0 → w ≠ 0 →
        ∃ r ∈ polyRows n, evalRow r w < 0 := by
      intro w hwW hwa hw_ne
      by_contra hall
      push Not at hall
      have hw_poly : IsPolymatroid w :=
        (isPolymatroid_iff_rows w).mpr ⟨tightSubspace_empty_zero hred.1.1 hwW, hall⟩
      let Spos := (polyRows n).filter (fun r => 0 < evalRow r w)
      have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ polyRows n, 0 ≤ evalRow r (f - ε • w) := by
        by_cases hS : Spos.Nonempty
        · let ε := Spos.inf' hS (fun r => evalRow r f / evalRow r w)
          have hε_pos : 0 < ε := by
            rw [Finset.lt_inf'_iff]
            intro r hr
            rcases Finset.mem_filter.mp hr with ⟨hrP, hrw⟩
            have hrf_nn : 0 ≤ evalRow r f := ((isPolymatroid_iff_rows f).mp hred.1).2 r hrP
            have hrf_ne : evalRow r f ≠ 0 := by
              intro h0; have := hwW r hrP h0; linarith
            exact div_pos (lt_of_le_of_ne hrf_nn hrf_ne.symm) hrw
          refine ⟨ε, hε_pos, fun r hrP => ?_⟩
          rw [evalRow_sub, evalRow_smul]
          by_cases hrw : 0 < evalRow r w
          · have hle_ε : ε ≤ evalRow r f / evalRow r w :=
              Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hrP, hrw⟩)
            have hmul := (le_div_iff₀ hrw).mp hle_ε
            linarith
          · have hrw0 : evalRow r w = 0 := le_antisymm (not_lt.mp hrw) (hall r hrP)
            have hrf_nn : 0 ≤ evalRow r f := ((isPolymatroid_iff_rows f).mp hred.1).2 r hrP
            rw [hrw0, mul_zero, sub_zero]
            exact hrf_nn
        · refine ⟨1, zero_lt_one, fun r hrP => ?_⟩
          rw [evalRow_sub, evalRow_smul]
          have hrw0 : evalRow r w = 0 := by
            have hnot : r ∉ Spos := fun h => hS ⟨r, h⟩
            simp only [Spos, Finset.mem_filter, hrP, true_and, not_lt] at hnot
            exact le_antisymm hnot (hall r hrP)
          have hrf_nn : 0 ≤ evalRow r f := ((isPolymatroid_iff_rows f).mp hred.1).2 r hrP
          rw [hrw0, mul_zero, sub_zero]
          exact hrf_nn
      rcases hε with ⟨ε, hε_pos, hε_rows⟩
      have hsub_poly : IsPolymatroid (f - ε • w) :=
        (isPolymatroid_iff_rows _).mpr ⟨by simp [hred.1.1, tightSubspace_empty_zero hred.1.1 hwW], hε_rows⟩
      have hεw_poly : IsPolymatroid (fun A => ε * w A) := poly_smul (le_of_lt hε_pos) hw_poly
      have hεw_ind : IndepOf a (fun A => ε * w A) :=
        (indepOf_iff_singleton_zero hεw_poly).mpr (by simp [hwa])
      have hzero := hred.2 (f - ε • w) (fun A => ε * w A) hsub_poly hεw_poly hεw_ind
        (fun A => by simp)
      apply hw_ne
      funext A
      exact (mul_eq_zero.mp (hzero A)).resolve_left (ne_of_gt hε_pos)
    have hneg_ex : ∃ r ∈ polyRows n, evalRow r v < 0 := hnot_poly v hvW hva hv_ne
    have hpos_ex : ∃ r ∈ polyRows n, 0 < evalRow r v := by
      rcases hnot_poly (-v) ((tightSubspace f).neg_mem hvW) (by simp [hva]) (neg_ne_zero.mpr hv_ne)
        with ⟨r, hr, hlt⟩
      refine ⟨r, hr, ?_⟩
      have hneg : evalRow r (-v) = - evalRow r v := by
        simpa [neg_one_smul] using evalRow_smul r (-1) v
      linarith
    let Sneg := (polyRows n).filter (fun r => evalRow r v < 0)
    let Spos := (polyRows n).filter (fun r => 0 < evalRow r v)
    have hSneg_ne : Sneg.Nonempty := by
      rcases hneg_ex with ⟨r, hr, hlt⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨hr, hlt⟩⟩
    have hSpos_ne : Spos.Nonempty := by
      rcases hpos_ex with ⟨r, hr, hgt⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨hr, hgt⟩⟩
    rcases Finset.exists_mem_eq_inf' hSneg_ne (fun r => evalRow r f / (-evalRow r v)) with
      ⟨r₁, hr₁S, ht₁_eq⟩
    rcases Finset.exists_mem_eq_inf' hSpos_ne (fun r => evalRow r f / evalRow r v) with
      ⟨r₂, hr₂S, ht₂_eq⟩
    let t₁ : ℝ := evalRow r₁ f / (-evalRow r₁ v)
    let t₂ : ℝ := evalRow r₂ f / evalRow r₂ v
    have hr₁P : r₁ ∈ polyRows n := (Finset.mem_filter.mp hr₁S).1
    have hr₁v : evalRow r₁ v < 0 := (Finset.mem_filter.mp hr₁S).2
    have hr₂P : r₂ ∈ polyRows n := (Finset.mem_filter.mp hr₂S).1
    have hr₂v : 0 < evalRow r₂ v := (Finset.mem_filter.mp hr₂S).2
    have ht₁_pos : 0 < t₁ := by
      have hrf_nn : 0 ≤ evalRow r₁ f := ((isPolymatroid_iff_rows f).mp hred.1).2 r₁ hr₁P
      have hrf_ne : evalRow r₁ f ≠ 0 := fun h0 => by have := hvW r₁ hr₁P h0; linarith
      exact div_pos (lt_of_le_of_ne hrf_nn hrf_ne.symm) (by linarith)
    have ht₂_pos : 0 < t₂ := by
      have hrf_nn : 0 ≤ evalRow r₂ f := ((isPolymatroid_iff_rows f).mp hred.1).2 r₂ hr₂P
      have hrf_ne : evalRow r₂ f ≠ 0 := fun h0 => by have := hvW r₂ hr₂P h0; linarith
      exact div_pos (lt_of_le_of_ne hrf_nn hrf_ne.symm) hr₂v
    let f₁ : Finset (Fin n) → ℝ := f + t₁ • v
    let f₂ : Finset (Fin n) → ℝ := f - t₂ • v
    have hf₁_poly : IsPolymatroid f₁ := by
      refine (isPolymatroid_iff_rows f₁).mpr ⟨by simp [f₁, hred.1.1, hv0], fun r hrP => ?_⟩
      rw [evalRow_add, evalRow_smul]
      by_cases hrv : evalRow r v < 0
      · have hle_t₁ : t₁ ≤ evalRow r f / (-evalRow r v) := by
          rw [show t₁ = Sneg.inf' hSneg_ne (fun r => evalRow r f / (-evalRow r v)) from ht₁_eq.symm]
          exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hrP, hrv⟩)
        have hmul := (le_div_iff₀ (by linarith : 0 < -evalRow r v)).mp hle_t₁
        linarith
      · have hrf_nn : 0 ≤ evalRow r f := ((isPolymatroid_iff_rows f).mp hred.1).2 r hrP
        have hrv_nn : 0 ≤ evalRow r v := not_lt.mp hrv
        nlinarith
    have hf₂_poly : IsPolymatroid f₂ := by
      refine (isPolymatroid_iff_rows f₂).mpr ⟨by simp [f₂, hred.1.1, hv0], fun r hrP => ?_⟩
      rw [evalRow_sub, evalRow_smul]
      by_cases hrv : 0 < evalRow r v
      · have hle_t₂ : t₂ ≤ evalRow r f / evalRow r v := by
          rw [show t₂ = Spos.inf' hSpos_ne (fun r => evalRow r f / evalRow r v) from ht₂_eq.symm]
          exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hrP, hrv⟩)
        have hmul := (le_div_iff₀ hrv).mp hle_t₂
        linarith
      · have hrf_nn : 0 ≤ evalRow r f := ((isPolymatroid_iff_rows f).mp hred.1).2 r hrP
        have hrv_np : evalRow r v ≤ 0 := not_lt.mp hrv
        nlinarith
    let α : ℝ := t₂ / (t₁ + t₂)
    let β : ℝ := t₁ / (t₁ + t₂)
    have hα_pos : 0 < α := div_pos ht₂_pos (by linarith)
    have hβ_pos : 0 < β := div_pos ht₁_pos (by linarith)
    have hαβ : α + β = 1 := by
      simp only [α, β]
      have hsum_ne : t₁ + t₂ ≠ 0 := by linarith
      field_simp [hsum_ne]
      ring
    have hconv : ∀ A, f A = α * f₁ A + β * f₂ A := by
      intro A
      simp only [α, β, f₁, f₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hsum_ne : t₁ + t₂ ≠ 0 := by linarith
      field_simp [hsum_ne]
      ring
    have hf₁_red : IsReduced a f₁ := by
      refine ⟨hf₁_poly, fun g h hg hh hind hEq => ?_⟩
      have hzero := hred.2
        (fun A => α * g A + β * f₂ A)
        (fun A => α * h A)
        (poly_add (poly_smul (le_of_lt hα_pos) hg) (poly_smul (le_of_lt hβ_pos) hf₂_poly))
        (poly_smul (le_of_lt hα_pos) hh)
        (fun A => by simp [hind A])
        (fun A => by rw [hconv A, hEq A]; ring)
      intro A
      exact (mul_eq_zero.mp (hzero A)).resolve_left (ne_of_gt hα_pos)
    have hf₂_red : IsReduced a f₂ := by
      refine ⟨hf₂_poly, fun g h hg hh hind hEq => ?_⟩
      have hzero := hred.2
        (fun A => α * f₁ A + β * g A)
        (fun A => β * h A)
        (poly_add (poly_smul (le_of_lt hα_pos) hf₁_poly) (poly_smul (le_of_lt hβ_pos) hg))
        (poly_smul (le_of_lt hβ_pos) hh)
        (fun A => by simp [hind A])
        (fun A => by rw [hconv A, hEq A]; ring)
      intro A
      exact (mul_eq_zero.mp (hzero A)).resolve_left (ne_of_gt hβ_pos)
    have hW₁_lt : tightSubspace f₁ < tightSubspace f := by
      refine lt_of_le_of_ne ?_ ?_
      · intro w hw r hrP hrf
        have hrf₁ : evalRow r f₁ = 0 := by
          rw [evalRow_add, evalRow_smul, hrf, hvW r hrP hrf]; ring
        exact hw r hrP hrf₁
      · intro hEq
        have hv₁ : v ∈ tightSubspace f₁ := hEq ▸ hvW
        have hrf₁ : evalRow r₁ f₁ = 0 := by
          rw [evalRow_add, evalRow_smul]
          simp only [t₁]
          have hne : evalRow r₁ v ≠ 0 := ne_of_lt hr₁v
          field_simp [hne]
          ring
        have := hv₁ r₁ hr₁P hrf₁
        linarith
    have hW₂_lt : tightSubspace f₂ < tightSubspace f := by
      refine lt_of_le_of_ne ?_ ?_
      · intro w hw r hrP hrf
        have hrf₂ : evalRow r f₂ = 0 := by
          rw [evalRow_sub, evalRow_smul, hrf, hvW r hrP hrf]; ring
        exact hw r hrP hrf₂
      · intro hEq
        have hv₂ : v ∈ tightSubspace f₂ := hEq ▸ hvW
        have hrf₂ : evalRow r₂ f₂ = 0 := by
          rw [evalRow_sub, evalRow_smul]
          simp only [t₂]
          have hne : evalRow r₂ v ≠ 0 := by linarith
          field_simp [hne]
          ring
        have := hv₂ r₂ hr₂P hrf₂
        linarith
    have hdim₁ : Module.finrank ℝ (tightSubspace f₁) ≤ k := by
      have := Submodule.finrank_lt_finrank_of_lt hW₁_lt
      omega
    have hdim₂ : Module.finrank ℝ (tightSubspace f₂) ≤ k := by
      have := Submodule.finrank_lt_finrank_of_lt hW₂_lt
      omega
    have hb₁ := ih f₁ hf₁_red (by simp [f₁, hfa, hva]) hdim₁
    have hb₂ := ih f₂ hf₂_red (by simp [f₂, hfa, hva]) hdim₂
    rw [hconv {b}]
    calc α * f₁ {b} + β * f₂ {b}
        ≤ α * (2 : ℝ) ^ (2 ^ n - 1) + β * (2 : ℝ) ^ (2 ^ n - 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hb₁ (le_of_lt hα_pos))
            (mul_le_mul_of_nonneg_left hb₂ (le_of_lt hβ_pos))
      _ = (α + β) * (2 : ℝ) ^ (2 ^ n - 1) := by ring
      _ = (2 : ℝ) ^ (2 ^ n - 1) := by rw [hαβ, one_mul]

/-- Every `a`-reduced polymatroid `f` with `f({a}) > 0` satisfies
`singletonRatio f a ≤ 2^(2^n - 1)`. -/
lemma singletonRatio_le_upper {n : ℕ} {a : Fin n} {f : Finset (Fin n) → ℝ}
    (hred : IsReduced a f) (hfa : 0 < f {a}) :
    singletonRatio f a ≤ (2 : ℝ) ^ (2 ^ n - 1) := by
  unfold singletonRatio
  refine Finset.sup'_le _ _ fun b _ => ?_
  let g : Finset (Fin n) → ℝ := fun A => (f {a})⁻¹ * f A
  have hg_red : IsReduced a g := reduced_smul (inv_pos.mpr hfa) hred
  have hga : g {a} = 1 := inv_mul_cancel₀ (ne_of_gt hfa)
  have hgb : g {b} = f {b} / f {a} := by simp [g, div_eq_inv_mul]
  rw [← hgb]
  exact reduced_singleton_le_aux a b (Module.finrank ℝ (tightSubspace g)) g hg_red hga le_rfl

/-- Upper bound of Theorem 1: `λ_n < 2^(2^n)` for every `n ≥ 2`. -/
theorem thm_upper (n : ℕ) (hn : 2 ≤ n) : lambdaVal n < (2 : ℝ) ^ (2 ^ n) := by
  have hne : { r : ℝ | ∃ (a : Fin n) (f : Finset (Fin n) → ℝ),
      IsReduced a f ∧ 0 < f {a} ∧ r = singletonRatio f a }.Nonempty := by
    let a0 : Fin n := ⟨0, by omega⟩
    let f0 : Finset (Fin n) → ℝ := fun A => if A = ∅ then 0 else 1
    have hf0_poly : IsPolymatroid f0 := by
      refine ⟨by simp [f0], fun A B hAB => ?_, fun A B => ?_⟩
      · by_cases hA : A = ∅ <;> by_cases hB : B = ∅
        · simp [f0, hA, hB]
        · simp [f0, hA, hB]
        · exact absurd (Finset.subset_empty.mp (hB ▸ hAB)) hA
        · simp [f0, hA, hB]
      · simp only [f0]
        by_cases hA : A = ∅
        · subst hA; simp
        · by_cases hB : B = ∅
          · subst hB; simp
          · have hAu : A ∪ B ≠ ∅ := fun h => hA (Finset.union_eq_empty.mp h).1
            rw [if_neg hAu, if_neg hA, if_neg hB]
            split_ifs <;> norm_num
    have hf0_red : IsReduced a0 f0 := by
      refine ⟨hf0_poly, fun g h hg hh hind hEq => ?_⟩
      have hha : h {a0} = 0 := (indepOf_iff_singleton_zero hh).mp hind
      have hga : g {a0} = 1 := by
        have h1 := hEq {a0}
        simp [f0, hha] at h1
        linarith
      have htop : g Finset.univ + h Finset.univ = 1 := by
        have h1 := hEq Finset.univ
        have huniv : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
          Finset.univ_nonempty_iff.mpr ⟨a0⟩ |>.ne_empty
        simpa [f0, huniv] using h1.symm
      have hg_ge : 1 ≤ g Finset.univ := by
        rw [← hga]
        exact hg.2.1 {a0} Finset.univ (Finset.subset_univ _)
      have hhtop : h Finset.univ ≤ 0 := by linarith
      intro A
      have h1 := poly_nonneg hh A
      have h2 := hh.2.1 A Finset.univ (Finset.subset_univ A)
      linarith
    exact ⟨singletonRatio f0 a0, a0, f0, hf0_red, by simp [f0], rfl⟩
  have hle : lambdaVal n ≤ (2 : ℝ) ^ (2 ^ n - 1) := by
    unfold lambdaVal
    refine csSup_le hne ?_
    rintro r ⟨a, f, hred, hfa, rfl⟩
    exact singletonRatio_le_upper hred hfa
  have hlt : (2 : ℝ) ^ (2 ^ n - 1) < (2 : ℝ) ^ (2 ^ n) := by
    refine pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) ?_
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  exact lt_of_le_of_lt hle hlt

end UpperBound

section LowerBound

lemma lambdaVal_bddAbove (n : ℕ) :
    BddAbove { r : ℝ | ∃ (a : Fin n) (f : Finset (Fin n) → ℝ),
      IsReduced a f ∧ 0 < f {a} ∧ r = singletonRatio f a } := by
  refine ⟨(2 : ℝ) ^ (2 ^ n - 1), ?_⟩
  rintro r ⟨a, f, hred, hfa, rfl⟩
  exact singletonRatio_le_upper hred hfa

lemma le_lambdaVal_of_reduced {n : ℕ} (a b : Fin n) (f : Finset (Fin n) → ℝ)
    (hred : IsReduced a f) (hfa : 0 < f {a}) :
    f {b} / f {a} ≤ lambdaVal n := by
  have h1 : f {b} / f {a} ≤ singletonRatio f a :=
    Finset.le_sup' (f := fun c : Fin n => f {c} / f {a}) (Finset.mem_univ b)
  have h2 : singletonRatio f a ≤ lambdaVal n :=
    le_csSup (lambdaVal_bddAbove n) ⟨a, f, hred, hfa, rfl⟩
  exact le_trans h1 h2

/-- Trivial `a`-reduced polymatroid gives `1 ≤ λ_n` for all `n ≥ 2`. -/
lemma one_le_lambdaVal (n : ℕ) (hn : 2 ≤ n) : (1 : ℝ) ≤ lambdaVal n := by
  let a0 : Fin n := ⟨0, by omega⟩
  let f0 : Finset (Fin n) → ℝ := fun A => if A = ∅ then 0 else 1
  have hf0_poly : IsPolymatroid f0 := by
    refine ⟨by simp [f0], fun A B hAB => ?_, fun A B => ?_⟩
    · by_cases hA : A = ∅ <;> by_cases hB : B = ∅
      · simp [f0, hA, hB]
      · simp [f0, hA, hB]
      · exact absurd (Finset.subset_empty.mp (hB ▸ hAB)) hA
      · simp [f0, hA, hB]
    · simp only [f0]
      by_cases hA : A = ∅
      · subst hA; simp
      · by_cases hB : B = ∅
        · subst hB; simp
        · have hAu : A ∪ B ≠ ∅ := fun h => hA (Finset.union_eq_empty.mp h).1
          rw [if_neg hAu, if_neg hA, if_neg hB]
          split_ifs <;> norm_num
  have hf0_red : IsReduced a0 f0 := by
    refine ⟨hf0_poly, fun g h hg hh hind hEq => ?_⟩
    have hha : h {a0} = 0 := (indepOf_iff_singleton_zero hh).mp hind
    have hga : g {a0} = 1 := by
      have h1 := hEq {a0}; simp [f0, hha] at h1; linarith
    have huniv : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
      (Finset.univ_nonempty_iff.mpr ⟨a0⟩).ne_empty
    have htop : g Finset.univ + h Finset.univ = 1 := by
      simpa [f0, huniv] using (hEq Finset.univ).symm
    have hg_ge : 1 ≤ g Finset.univ := by
      rw [← hga]; exact hg.2.1 {a0} Finset.univ (Finset.subset_univ _)
    have hhtop : h Finset.univ ≤ 0 := by linarith
    intro A
    have h1 := poly_nonneg hh A
    have h2 := hh.2.1 A Finset.univ (Finset.subset_univ A)
    linarith
  have h := le_lambdaVal_of_reduced a0 a0 f0 hf0_red (by simp [f0])
  simpa [f0] using h

/-- Explicit 4-element linear polymatroid over `𝔽₂³` proving `2 ≤ λ_n` for all `n ≥ 4`. -/
lemma two_le_lambdaVal (n : ℕ) (hn : 4 ≤ n) : (2 : ℝ) ≤ lambdaVal n := by
  let e0 : Fin 3 → ZMod 2 := Pi.single 0 1
  let e1 : Fin 3 → ZMod 2 := Pi.single 1 1
  let e2 : Fin 3 → ZMod 2 := Pi.single 2 1
  let U : Fin n → Submodule (ZMod 2) (Fin 3 → ZMod 2) := fun i =>
    if i.val = 0 then Submodule.span (ZMod 2) {e0}
    else if i.val = 1 then Submodule.span (ZMod 2) {e0 + e1, e0 + e2}
    else if i.val = 2 then Submodule.span (ZMod 2) {e1}
    else if i.val = 3 then Submodule.span (ZMod 2) {e2}
    else ⊥
  let f : Finset (Fin n) → ℝ := fun A =>
    (Module.finrank (ZMod 2) ↥(A.sup U) : ℝ)
  have hf_poly : IsPolymatroid f := poly_subspace_rank U
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have he0_ne : e0 ≠ 0 := by intro h; have := congrFun h 0; simp [e0] at this
  have he1_ne : e1 ≠ 0 := by intro h; have := congrFun h 1; simp [e1] at this
  have he2_ne : e2 ≠ 0 := by intro h; have := congrFun h 2; simp [e2] at this
  have hf0 : f {i0} = 1 := by
    have hU : ({i0} : Finset (Fin n)).sup U = Submodule.span (ZMod 2) {e0} := by
      rw [Finset.sup_singleton]; simp [U, i0]
    show (Module.finrank (ZMod 2) ↥(({i0} : Finset (Fin n)).sup U) : ℝ) = 1
    rw [finrank_sub_congr hU, finrank_span_singleton he0_ne]
    norm_num
  have hf1 : f {i1} = 2 := by
    have hli : LinearIndependent (ZMod 2) ![e0 + e1, e0 + e2] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h1 := congrFun hc 1
      have h2 := congrFun hc 2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply,
        e0, e1, e2] at h1 h2
      fin_cases j <;> simp_all
    have hset : ({e0 + e1, e0 + e2} : Set (Fin 3 → ZMod 2)) = Set.range ![e0 + e1, e0 + e2] := by
      ext x; simp; tauto
    have hU : ({i1} : Finset (Fin n)).sup U = Submodule.span (ZMod 2) (Set.range ![e0 + e1, e0 + e2]) := by
      rw [Finset.sup_singleton]
      dsimp only [U, i1]
      rw [if_neg (by decide), if_pos rfl, hset]
    show (Module.finrank (ZMod 2) ↥(({i1} : Finset (Fin n)).sup U) : ℝ) = 2
    rw [finrank_sub_congr hU, finrank_span_eq_card hli, Fintype.card_fin]
    norm_num
  have hf2 : f {i2} = 1 := by
    have hU : ({i2} : Finset (Fin n)).sup U = Submodule.span (ZMod 2) {e1} := by
      rw [Finset.sup_singleton]; simp [U, i2]
    show (Module.finrank (ZMod 2) ↥(({i2} : Finset (Fin n)).sup U) : ℝ) = 1
    rw [finrank_sub_congr hU, finrank_span_singleton he1_ne]
    norm_num
  have hf3 : f {i3} = 1 := by
    have hU : ({i3} : Finset (Fin n)).sup U = Submodule.span (ZMod 2) {e2} := by
      rw [Finset.sup_singleton]; simp [U, i3]
    show (Module.finrank (ZMod 2) ↥(({i3} : Finset (Fin n)).sup U) : ℝ) = 1
    rw [finrank_sub_congr hU, finrank_span_singleton he2_ne]
    norm_num
  have htop_eq : ∀ S : Finset (Fin n),
      (e0 ∈ S.sup U) → (e1 ∈ S.sup U) → (e2 ∈ S.sup U) →
      f S = 3 := by
    intro S h0 h1 h2
    have htop : S.sup U = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = v 0 • e0 + v 1 • e1 + v 2 • e2 := by
        funext k; fin_cases k <;> simp [e0, e1, e2]
      rw [hv]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h0)
        (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ h2)
    show (Module.finrank (ZMod 2) ↥(S.sup U) : ℝ) = 3
    rw [finrank_sub_congr htop, finrank_top, Module.finrank_fin_fun]
    norm_num
  have hmem_U : ∀ (S : Finset (Fin n)) (x : Fin n), x ∈ S → U x ≤ S.sup U :=
    fun S x hx => Finset.le_sup hx
  have hf01 : f {i0, i1} = 3 := by
    have hU0 := hmem_U {i0, i1} i0 (by simp)
    have hU1 := hmem_U {i0, i1} i1 (by simp)
    have he0m : e0 ∈ ({i0, i1} : Finset (Fin n)).sup U :=
      hU0 (by simp [U, i0])
    have he01m : e0 + e1 ∈ ({i0, i1} : Finset (Fin n)).sup U :=
      hU1 (by simp [U, i1]; exact Submodule.subset_span (Or.inl rfl))
    have he02m : e0 + e2 ∈ ({i0, i1} : Finset (Fin n)).sup U :=
      hU1 (by simp [U, i1]; exact Submodule.subset_span (Or.inr rfl))
    have he1m : e1 ∈ ({i0, i1} : Finset (Fin n)).sup U := by
      have : e1 = (e0 + e1) - e0 := by funext k; simp
      rw [this]; exact Submodule.sub_mem _ he01m he0m
    have he2m : e2 ∈ ({i0, i1} : Finset (Fin n)).sup U := by
      have : e2 = (e0 + e2) - e0 := by funext k; simp
      rw [this]; exact Submodule.sub_mem _ he02m he0m
    exact htop_eq _ he0m he1m he2m
  have hf12 : f {i1, i2} = 3 := by
    have hU1 := hmem_U {i1, i2} i1 (by simp)
    have hU2 := hmem_U {i1, i2} i2 (by simp)
    have he1m : e1 ∈ ({i1, i2} : Finset (Fin n)).sup U :=
      hU2 (by simp [U, i2])
    have he01m : e0 + e1 ∈ ({i1, i2} : Finset (Fin n)).sup U :=
      hU1 (by simp [U, i1]; exact Submodule.subset_span (Or.inl rfl))
    have he02m : e0 + e2 ∈ ({i1, i2} : Finset (Fin n)).sup U :=
      hU1 (by simp [U, i1]; exact Submodule.subset_span (Or.inr rfl))
    have he0m : e0 ∈ ({i1, i2} : Finset (Fin n)).sup U := by
      have : e0 = (e0 + e1) - e1 := by funext k; simp
      rw [this]; exact Submodule.sub_mem _ he01m he1m
    have he2m : e2 ∈ ({i1, i2} : Finset (Fin n)).sup U := by
      have : e2 = (e0 + e2) - e0 := by funext k; simp
      rw [this]; exact Submodule.sub_mem _ he02m he0m
    exact htop_eq _ he0m he1m he2m
  have hf13 : f {i1, i3} = 3 := by
    have hU1 := hmem_U {i1, i3} i1 (by simp)
    have hU3 := hmem_U {i1, i3} i3 (by simp)
    have he2m : e2 ∈ ({i1, i3} : Finset (Fin n)).sup U :=
      hU3 (by simp [U, i3])
    have he01m : e0 + e1 ∈ ({i1, i3} : Finset (Fin n)).sup U :=
      hU1 (by simp [U, i1]; exact Submodule.subset_span (Or.inl rfl))
    have he02m : e0 + e2 ∈ ({i1, i3} : Finset (Fin n)).sup U :=
      hU1 (by simp [U, i1]; exact Submodule.subset_span (Or.inr rfl))
    have he0m : e0 ∈ ({i1, i3} : Finset (Fin n)).sup U := by
      have : e0 = (e0 + e2) - e2 := by funext k; simp
      rw [this]; exact Submodule.sub_mem _ he02m he2m
    have he1m : e1 ∈ ({i1, i3} : Finset (Fin n)).sup U := by
      have : e1 = (e0 + e1) - e0 := by funext k; simp
      rw [this]; exact Submodule.sub_mem _ he01m he0m
    exact htop_eq _ he0m he1m he2m
  have hf023 : f {i0, i2, i3} = 3 := by
    have hU0 := hmem_U {i0, i2, i3} i0 (by simp)
    have hU2 := hmem_U {i0, i2, i3} i2 (by simp)
    have hU3 := hmem_U {i0, i2, i3} i3 (by simp)
    exact htop_eq _
      (hU0 (by simp [U, i0]))
      (hU2 (by simp [U, i2]))
      (hU3 (by simp [U, i3]))
  have hf_le3 : ∀ S : Finset (Fin n), f S ≤ 3 := by
    intro S
    show (Module.finrank (ZMod 2) ↥(S.sup U) : ℝ) ≤ 3
    have hle : Module.finrank (ZMod 2) ↥(S.sup U) ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2) :=
      Submodule.finrank_le _
    rw [Module.finrank_fin_fun] at hle
    exact_mod_cast hle
  have hf_red : IsReduced i0 f := by
    refine ⟨hf_poly, fun g h hg hh hind hEq => ?_⟩
    have hh0 : h {i0} = 0 := (indepOf_iff_singleton_zero hh).mp hind
    have hh_zero_gt : ∀ j : Fin n, 4 ≤ j.val → h {j} = 0 := by
      intro j hj
      have hfj : f {j} = 0 := by
        have h0 : j.val ≠ 0 := by omega
        have h1 : j.val ≠ 1 := by omega
        have h2 : j.val ≠ 2 := by omega
        have h3 : j.val ≠ 3 := by omega
        simp [f, U, h0, h1, h2, h3]
      have h1 := hEq {j}
      have hg_nn := poly_nonneg hg {j}
      have hh_nn := poly_nonneg hh {j}
      linarith
    have hh2 : h {i2} = 0 := by
      have hf012 : f {i0, i1, i2} = 3 :=
        le_antisymm (hf_le3 _) (hf01 ▸ hf_poly.2.1 {i0, i1} {i0, i1, i2} (by intro x; simp; tauto))
      have hsub1 : h {i0, i1, i2} = h {i0, i1} := by
        have hg_le := hg.2.1 {i0, i1} {i0, i1, i2} (by intro x; simp; tauto)
        have hh_le := hh.2.1 {i0, i1} {i0, i1, i2} (by intro x; simp; tauto)
        linarith [hEq {i0, i1}, hEq {i0, i1, i2}, hf01, hf012]
      have hhi12 : h {i1, i2} = h {i1} := by
        have h1 := hind {i1, i2}
        have h2 := hind {i1}
        have heq1 : insert i0 ({i1, i2} : Finset (Fin n)) = {i0, i1, i2} := rfl
        have heq2 : insert i0 ({i1} : Finset (Fin n)) = {i0, i1} := rfl
        rw [heq1] at h1; rw [heq2] at h2
        linarith
      have hadd12 : h {i1, i2} = h {i1} + h {i2} := by
        have hg_le : g {i1, i2} ≤ g {i1} + g {i2} := by
          have := poly_union_le_add hg {i1} {i2}; simpa using this
        have hh_le : h {i1, i2} ≤ h {i1} + h {i2} := by
          have := poly_union_le_add hh {i1} {i2}; simpa using this
        linarith [hEq {i1}, hEq {i2}, hEq {i1, i2}, hf1, hf2, hf12]
      linarith
    have hh3 : h {i3} = 0 := by
      have hf013 : f {i0, i1, i3} = 3 :=
        le_antisymm (hf_le3 _) (hf01 ▸ hf_poly.2.1 {i0, i1} {i0, i1, i3} (by intro x; simp; tauto))
      have hsub1 : h {i0, i1, i3} = h {i0, i1} := by
        have hg_le := hg.2.1 {i0, i1} {i0, i1, i3} (by intro x; simp; tauto)
        have hh_le := hh.2.1 {i0, i1} {i0, i1, i3} (by intro x; simp; tauto)
        linarith [hEq {i0, i1}, hEq {i0, i1, i3}, hf01, hf013]
      have hhi13 : h {i1, i3} = h {i1} := by
        have h1 := hind {i1, i3}
        have h2 := hind {i1}
        have heq1 : insert i0 ({i1, i3} : Finset (Fin n)) = {i0, i1, i3} := rfl
        have heq2 : insert i0 ({i1} : Finset (Fin n)) = {i0, i1} := rfl
        rw [heq1] at h1; rw [heq2] at h2
        linarith
      have hadd13 : h {i1, i3} = h {i1} + h {i3} := by
        have hg_le : g {i1, i3} ≤ g {i1} + g {i3} := by
          have := poly_union_le_add hg {i1} {i3}; simpa using this
        have hh_le : h {i1, i3} ≤ h {i1} + h {i3} := by
          have := poly_union_le_add hh {i1} {i3}; simpa using this
        linarith [hEq {i1}, hEq {i3}, hEq {i1, i3}, hf1, hf3, hf13]
      linarith
    have hh1 : h {i1} = 0 := by
      have hf0123 : f {i0, i1, i2, i3} = 3 :=
        le_antisymm (hf_le3 _)
          (hf023 ▸ hf_poly.2.1 {i0, i2, i3} {i0, i1, i2, i3} (by intro x; simp; tauto))
      have hsub : h {i0, i1, i2, i3} = h {i0, i2, i3} := by
        have hg_le := hg.2.1 {i0, i2, i3} {i0, i1, i2, i3} (by intro x; simp; tauto)
        have hh_le := hh.2.1 {i0, i2, i3} {i0, i1, i2, i3} (by intro x; simp; tauto)
        linarith [hEq {i0, i2, i3}, hEq {i0, i1, i2, i3}, hf023, hf0123]
      have hh023 : h {i0, i2, i3} ≤ 0 := by
        have hsa := poly_subadd hh {i0, i2, i3}
        have hle : ∑ j ∈ ({i0, i2, i3} : Finset (Fin n)), h {j} ≤ 0 := by
          refine Finset.sum_nonpos fun j hj => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> linarith
        linarith
      have h1 := poly_nonneg hh {i1}
      have h2 := hh.2.1 {i1} {i0, i1, i2, i3} (by intro x; simp; tauto)
      linarith
    have hh_all_sing : ∀ j : Fin n, h {j} = 0 := by
      intro j
      by_cases h0 : j.val = 0
      · exact (Fin.ext h0 : j = i0) ▸ hh0
      · by_cases h1 : j.val = 1
        · exact (Fin.ext h1 : j = i1) ▸ hh1
        · by_cases h2 : j.val = 2
          · exact (Fin.ext h2 : j = i2) ▸ hh2
          · by_cases h3 : j.val = 3
            · exact (Fin.ext h3 : j = i3) ▸ hh3
            · exact hh_zero_gt j (by omega)
    intro A
    have h1 := poly_nonneg hh A
    have h2 := poly_subadd hh A
    simp_rw [hh_all_sing, Finset.sum_const_zero] at h2
    linarith
  have h := le_lambdaVal_of_reduced i0 i1 f hf_red (by linarith)
  rw [hf0, hf1] at h
  linarith

/-- Generalized Csirmaz lower bound construction: for any `k ≥ 1`, `1 ≤ m ≤ 2^k`, and
`1 + k + m ≤ n`, we have `(m - 1) / k ≤ λ_n`. -/
lemma csirmaz_construction_bound {n k m : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hm2 : m ≤ 2 ^ k)
    (hsize : 1 + k + m ≤ n) :
    ((m : ℝ) - 1) / (k : ℝ) ≤ lambdaVal n := by
  classical
  -- Order all `2^k` subsets of `Fin k` in decreasing cardinality so `i < j → ¬(X_i ⊆ X_j)`,
  -- with `X_0 = Finset.univ`.
  let leCard : Finset (Fin k) → Finset (Fin k) → Bool := fun A B => decide (B.card ≤ A.card)
  let allSub : List (Finset (Fin k)) :=
    (Finset.univ : Finset (Finset (Fin k))).toList.mergeSort leCard
  have hallSub_perm : allSub.Perm (Finset.univ : Finset (Finset (Fin k))).toList :=
    List.mergeSort_perm _ _
  have hallSub_len : allSub.length = 2 ^ k := by
    rw [hallSub_perm.length_eq, Finset.length_toList, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hallSub_nd : allSub.Nodup := hallSub_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hallSub_sorted : allSub.Pairwise (fun A B => B.card ≤ A.card) := by
    have hpw : allSub.Pairwise (fun A B => leCard A B = true) :=
      List.pairwise_mergeSort
        (le := leCard)
        (fun A B C h1 h2 => by simp only [leCard, decide_eq_true_eq] at h1 h2 ⊢; omega)
        (fun A B => by dsimp only [leCard]; by_cases h : B.card ≤ A.card <;> simp [h]; omega)
        _
    exact hpw.imp fun h => by simpa [leCard] using h
  let Xsub : Fin m → Finset (Fin k) := fun i => allSub[i.val]'(by have := i.isLt; omega)
  have hXsub_inj : Function.Injective Xsub := by
    intro i j h
    have h1 := (List.Nodup.getElem_inj_iff hallSub_nd).mp h
    exact Fin.ext h1
  have hXsub_card_anti : ∀ {i j : Fin m}, i.val < j.val → (Xsub j).card ≤ (Xsub i).card := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hallSub_sorted i.val j.val (by omega) (by omega) hij
  have hXsub_not_sub : ∀ {i j : Fin m}, i.val < j.val → ¬ (Xsub i ⊆ Xsub j) := by
    intro i j hij hsub
    have hle := hXsub_card_anti hij
    have hEq := Finset.eq_of_subset_of_card_le hsub hle
    have hij_eq := hXsub_inj hEq
    omega
  have hX0 : Xsub ⟨0, by omega⟩ = Finset.univ := by
    have hmem : (Finset.univ : Finset (Fin k)) ∈ allSub :=
      hallSub_perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ _))
    rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hEq⟩
    by_cases h0 : idx = 0
    · subst h0; exact hEq
    · have hle : (Finset.univ : Finset (Fin k)).card ≤ (Xsub ⟨0, by omega⟩).card := by
        rw [← hEq]
        exact List.pairwise_iff_getElem.mp hallSub_sorted 0 idx (by omega) hidx (by omega)
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) hle
  -- Linear subspace construction over `𝔽₂` on `Option (Σ i : Fin k, Finset (Fin i)) → ZMod 2`.
  let Idx := Option (Σ i : Fin k, Finset (Fin i.val))
  let E := Idx → ZMod 2
  let er : E := Pi.single none 1
  let eb : (i : Fin k) → Finset (Fin i.val) → E := fun i L => Pi.single (some ⟨i, L⟩) 1
  let restr : Finset (Fin k) → (j : Fin k) → Finset (Fin j.val) := fun K j =>
    Finset.univ.filter (fun t : Fin j.val => (⟨t.val, by omega⟩ : Fin k) ∈ K)
  let wy : Finset (Fin k) → E := fun K => er + ∑ j ∈ K, eb j (restr K j)
  let a0 : Fin n := ⟨0, by omega⟩
  let xEl : Fin k → Fin n := fun i => ⟨1 + i.val, by omega⟩
  let yEl : Fin m → Fin n := fun i => ⟨1 + k + i.val, by omega⟩
  let U : Fin n → Submodule (ZMod 2) E := fun u =>
    if h0 : u.val = 0 then Submodule.span (ZMod 2) {er}
    else if h1 : u.val < 1 + k then
      let j : Fin k := ⟨u.val - 1, by omega⟩
      Submodule.span (ZMod 2) (Set.range (eb j))
    else if h2 : u.val < 1 + k + m then
      let i : Fin m := ⟨u.val - 1 - k, by omega⟩
      Submodule.span (ZMod 2) {wy (Xsub i)}
    else ⊥
  let f : Finset (Fin n) → ℝ := fun A =>
    (Module.finrank (ZMod 2) ↥(A.sup U) : ℝ)
  have hf_poly : IsPolymatroid f := poly_subspace_rank U
  have hUa : U a0 = Submodule.span (ZMod 2) {er} := by
    simp [U, a0]
  have hUx : ∀ j : Fin k, U (xEl j) = Submodule.span (ZMod 2) (Set.range (eb j)) := by
    intro j
    have h0 : ¬ (1 + j.val = 0) := by omega
    have h1 : 1 + j.val < 1 + k := by omega
    simp only [U, xEl, dif_neg h0, dif_pos h1]
    have hj : (⟨1 + j.val - 1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
    have hcongr : ∀ j₁ j₂ : Fin k, j₁ = j₂ →
        Submodule.span (ZMod 2) (Set.range (eb j₁)) =
        Submodule.span (ZMod 2) (Set.range (eb j₂)) := fun _ _ h => by subst h; rfl
    exact hcongr _ _ hj
  have hUy : ∀ i : Fin m, U (yEl i) = Submodule.span (ZMod 2) {wy (Xsub i)} := by
    intro i
    have h0 : ¬ (1 + k + i.val = 0) := by omega
    have h1 : ¬ (1 + k + i.val < 1 + k) := by omega
    have h2 : 1 + k + i.val < 1 + k + m := by omega
    simp only [U, yEl, dif_neg h0, dif_neg h1, dif_pos h2]
    have hi : (⟨1 + k + i.val - 1 - k, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
    rw [hi]
  have her_ne : er ≠ 0 := by
    intro h
    have h1 := congrFun h none
    simp only [er, Pi.single_eq_same] at h1
    exact one_ne_zero h1
  have hfa : f {a0} = 1 := by
    have hU : ({a0} : Finset (Fin n)).sup U = Submodule.span (ZMod 2) {er} := by
      rw [Finset.sup_singleton, hUa]
    show (Module.finrank (ZMod 2) ↥(({a0} : Finset (Fin n)).sup U) : ℝ) = 1
    rw [finrank_sub_congr hU, finrank_span_singleton her_ne]
    norm_num
  -- Sets `X_i` and `Y_{<i}` inside `Fin n`.
  let Xset : Fin m → Finset (Fin n) := fun i => (Xsub i).image xEl
  let Xall : Finset (Fin n) := (Finset.univ : Finset (Fin k)).image xEl
  let Ypre : Fin m → Finset (Fin n) := fun i =>
    (Finset.univ.filter (fun t : Fin m => t.val < i.val)).image yEl
  -- Condition (i): `er ∈ (insert (yEl i) (Xset i)).sup U`, so `f(a0, X_i, y_i) = f(X_i, y_i)`.
  have hcond_L : ∀ i : Fin m,
      f (insert a0 (insert (yEl i) (Xset i))) = f (insert (yEl i) (Xset i)) := by
    intro i
    have her_mem : er ∈ (insert (yEl i) (Xset i)).sup U := by
      have hwy_mem : wy (Xsub i) ∈ (insert (yEl i) (Xset i)).sup U := by
        refine (Finset.le_sup (f := U) (Finset.mem_insert_self (yEl i) (Xset i))) ?_
        rw [hUy i]
        exact Submodule.subset_span rfl
      have hsum_mem : (∑ j ∈ Xsub i, eb j (restr (Xsub i) j)) ∈
          (insert (yEl i) (Xset i)).sup U := by
        refine Submodule.sum_mem _ fun j hj => ?_
        refine (Finset.le_sup (f := U) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem xEl hj))) ?_
        rw [hUx j]
        exact Submodule.subset_span ⟨restr (Xsub i) j, rfl⟩
      have heq : er = wy (Xsub i) - ∑ j ∈ Xsub i, eb j (restr (Xsub i) j) := by
        simp [wy]
      rw [heq]
      exact Submodule.sub_mem _ hwy_mem hsum_mem
    have hsup_eq : (insert a0 (insert (yEl i) (Xset i))).sup U =
        (insert (yEl i) (Xset i)).sup U := by
      rw [Finset.sup_insert, sup_eq_right, hUa, Submodule.span_le, Set.singleton_subset_iff]
      exact her_mem
    show (Module.finrank (ZMod 2) ↥((insert a0 (insert (yEl i) (Xset i))).sup U) : ℝ) =
      (Module.finrank (ZMod 2) ↥((insert (yEl i) (Xset i)).sup U) : ℝ)
    rw [finrank_sub_congr hsup_eq]
  -- Condition (ii): `er ∉ ⨆ u ∈ Xset i ∪ Ypre i, U u`, so `f(a0, X_i, Y_{<i}) = f(X_i, Y_{<i}) + 1`.
  have hcond_U : ∀ i : Fin m,
      f (insert a0 (Xset i ∪ Ypre i)) = f (Xset i ∪ Ypre i) + 1 := by
    intro i
    let J := Xsub i
    -- Construct linear functional `φ : E →ₗ[ZMod 2] ZMod 2` with `φ(er) = 1` and `φ = 0` on `X_i ∪ Y_{<i}`.
    let wt : Idx → ZMod 2 := fun idx =>
      match idx with
      | none => 1
      | some ⟨j, L⟩ =>
        if j ∉ J ∧ (∀ t ∈ L, (⟨t.val, by omega⟩ : Fin k) ∈ J) then 1 else 0
    let φ : E →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => ∑ idx : Idx, wt idx * v idx
        map_add' := fun u v => by
          show ∑ idx : Idx, wt idx * (u idx + v idx) = _
          simp only [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          show ∑ idx : Idx, wt idx * (c * v idx) = c * ∑ idx : Idx, wt idx * v idx
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun idx _ => by ring }
    have hφ_er : φ er = 1 := by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, er]
      rw [Finset.sum_eq_single none]
      · simp [wt]
      · intro idx _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hφ_eb : ∀ (j : Fin k) (L : Finset (Fin j.val)),
        φ (eb j L) = wt (some ⟨j, L⟩) := by
      intro j L
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, eb]
      rw [Finset.sum_eq_single (some ⟨j, L⟩)]
      · simp
      · intro idx _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hφ_wy : ∀ K : Finset (Fin k), ¬ (K ⊆ J) → φ (wy K) = 0 := by
      intro K hKsub
      have hdiff_ne : (K \ J).Nonempty := Finset.sdiff_nonempty.mpr hKsub
      let j0 : Fin k := (K \ J).min' hdiff_ne
      have hj0_mem : j0 ∈ K \ J := Finset.min'_mem _ hdiff_ne
      have hj0_K : j0 ∈ K := (Finset.mem_sdiff.mp hj0_mem).1
      have hj0_nJ : j0 ∉ J := (Finset.mem_sdiff.mp hj0_mem).2
      have hφ_sum : φ (∑ j ∈ K, eb j (restr K j)) = 1 := by
        rw [map_sum, Finset.sum_eq_single j0]
        · rw [hφ_eb]
          have hall : ∀ t ∈ restr K j0, (⟨t.val, by omega⟩ : Fin k) ∈ J := by
            intro t ht
            simp only [restr, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            by_contra hnot
            have hle := Finset.min'_le (K \ J) ⟨t.val, by omega⟩
              (Finset.mem_sdiff.mpr ⟨ht, hnot⟩)
            have : j0.val ≤ t.val := hle
            omega
          simp only [wt]
          rw [if_pos ⟨hj0_nJ, hall⟩]
        · intro j hj hne
          rw [hφ_eb]
          by_cases hjJ : j ∈ J
          · simp [wt, hjJ]
          · have hj_sdiff : j ∈ K \ J := Finset.mem_sdiff.mpr ⟨hj, hjJ⟩
            have hlt : j0.val < j.val := by
              have hle : j0 ≤ j := Finset.min'_le _ j hj_sdiff
              have hval : j0.val ≤ j.val := hle
              have hne_val : j0.val ≠ j.val := fun h => hne (Fin.ext h).symm
              omega
            have hnot_all : ¬ (∀ t ∈ restr K j, (⟨t.val, by omega⟩ : Fin k) ∈ J) := by
              intro hall
              have ht_mem : (⟨j0.val, hlt⟩ : Fin j.val) ∈ restr K j := by
                simp only [restr, Finset.mem_filter, Finset.mem_univ, true_and]
                exact hj0_K
              exact hj0_nJ (hall _ ht_mem)
            simp [wt, hjJ, hnot_all]
        · intro h; exact absurd hj0_K h
      have : φ (wy K) = φ er + φ (∑ j ∈ K, eb j (restr K j)) := by
        simp [wy, map_add]
      rw [this, hφ_er, hφ_sum]
      decide
    have hφ_zero_sub : (Xset i ∪ Ypre i).sup U ≤ LinearMap.ker φ := by
      rw [Finset.sup_le_iff]
      intro u hu
      rcases Finset.mem_union.mp hu with huX | huY
      · rcases Finset.mem_image.mp huX with ⟨j, hjJ, rfl⟩
        rw [hUx j, Submodule.span_le]
        rintro _ ⟨L, rfl⟩
        have hjJ' : j ∈ J := hjJ
        simp only [SetLike.mem_coe, LinearMap.mem_ker, hφ_eb, wt]
        rw [if_neg (fun h => h.1 hjJ')]
      · rcases Finset.mem_image.mp huY with ⟨t, ht, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [hUy t, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
        exact hφ_wy (Xsub t) (hXsub_not_sub ht)
    have her_not : er ∉ (Xset i ∪ Ypre i).sup U := by
      intro hmem
      have h0 : φ er = 0 := hφ_zero_sub hmem
      rw [hφ_er] at h0
      exact one_ne_zero h0
    let W := (Xset i ∪ Ypre i).sup U
    have hinf : Submodule.span (ZMod 2) {er} ⊓ W = ⊥ := by
      rw [eq_bot_iff]
      intro z ⟨hz1, hz2⟩
      rw [Submodule.mem_bot]
      rcases Submodule.mem_span_singleton.mp hz1 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · subst hc; exact zero_smul (ZMod 2) er
      · exfalso
        have hz2' : c⁻¹ • (c • er) ∈ W := W.smul_mem c⁻¹ hz2
        rw [inv_smul_smul₀ hc] at hz2'
        exact her_not hz2'
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (ZMod 2) {er}) W
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton her_ne] at hmod
    have hsup_eq : (insert a0 (Xset i ∪ Ypre i)).sup U = Submodule.span (ZMod 2) {er} ⊔ W := by
      rw [Finset.sup_insert, hUa]
    show (Module.finrank (ZMod 2) ↥((insert a0 (Xset i ∪ Ypre i)).sup U) : ℝ) =
      (Module.finrank (ZMod 2) ↥W : ℝ) + 1
    rw [finrank_sub_congr hsup_eq]
    have hfr : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) {er} ⊔ W) =
        Module.finrank (ZMod 2) ↥W + 1 := by omega
    exact_mod_cast hfr
  -- Now take the `a0`-reduced component `g` of `f` via Lemma 2!
  rcases exists_reduced_decomp a0 f hf_poly (by linarith) with ⟨g, h, hg_red, hh_poly, hh_ind, hEq⟩
  have hha : h {a0} = 0 := (indepOf_iff_singleton_zero hh_poly).mp hh_ind
  have hga : g {a0} = 1 := by
    have h1 := hEq {a0}; linarith
  -- Property (a): `g` inherits both conditions (i) and (ii)!
  have hg_L : ∀ i : Fin m,
      g (insert a0 (insert (yEl i) (Xset i))) = g (insert (yEl i) (Xset i)) := by
    intro i
    have hfL := hcond_L i
    have h1 := hEq (insert a0 (insert (yEl i) (Xset i)))
    have h2 := hEq (insert (yEl i) (Xset i))
    have hh1 := hh_ind (insert (yEl i) (Xset i))
    linarith
  have hg_U : ∀ i : Fin m,
      g (insert a0 (Xset i ∪ Ypre i)) = g (Xset i ∪ Ypre i) + 1 := by
    intro i
    have hfU := hcond_U i
    have h1 := hEq (insert a0 (Xset i ∪ Ypre i))
    have h2 := hEq (Xset i ∪ Ypre i)
    have hh1 := hh_ind (Xset i ∪ Ypre i)
    linarith
  -- Monotonicity of `L`: if `g(a0, A) = g(A)` and `A ⊆ B`, then `g(a0, B) = g(B)`.
  have hg_L_mono : ∀ {A B : Finset (Fin n)}, A ⊆ B → g (insert a0 A) = g A →
      g (insert a0 B) = g B := by
    intro A B hAB hA
    have h1 := poly_marginal_antitone hg_red.1 a0 hAB
    have h2 := hg_red.1.2.1 B (insert a0 B) (Finset.subset_insert a0 B)
    linarith
  -- Lemma 3: for every `1 ≤ i < m`, `g(Xall ∪ Ypre i) + g(insert (yEl i) (Ypre i)) - g(Xall ∪ insert (yEl i) (Ypre i)) - g(Ypre i) ≥ 1`.
  have hlem3 : ∀ i : Fin m, 1 ≤ i.val →
      1 ≤ g (Xall ∪ Ypre i) + g (insert (yEl i) (Ypre i)) -
          g (Xall ∪ insert (yEl i) (Ypre i)) - g (Ypre i) := by
    intro i hi
    have hXsub_all : Xset i ⊆ Xall := Finset.image_subset_image (Finset.subset_univ _)
    have h0_mem : yEl ⟨0, by omega⟩ ∈ Ypre i :=
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    have hX0_eq : Xset ⟨0, by omega⟩ = Xall := by
      simp [Xset, Xall, hX0]
    have hX0y0_sub : insert (yEl ⟨0, by omega⟩) (Xset ⟨0, by omega⟩) ⊆ Xall ∪ Ypre i := by
      rw [hX0_eq]
      exact Finset.insert_subset (Finset.mem_union_right _ h0_mem) Finset.subset_union_left
    have hXY_L : g (insert a0 (Xall ∪ Ypre i)) = g (Xall ∪ Ypre i) :=
      hg_L_mono hX0y0_sub (hg_L ⟨0, by omega⟩)
    let C := Xset i ∪ Ypre i
    have hC_U : g (insert a0 C) = g C + 1 := hg_U i
    have hCy_L : g (insert a0 (insert (yEl i) C)) = g (insert (yEl i) C) :=
      hg_L_mono (Finset.insert_subset_insert _ Finset.subset_union_left) (hg_L i)
    have hXCy_L : g (insert a0 (Xall ∪ insert (yEl i) (Ypre i))) =
        g (Xall ∪ insert (yEl i) (Ypre i)) := by
      have hsub : insert (yEl i) (Xset i) ⊆ Xall ∪ insert (yEl i) (Ypre i) := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huX
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ (hXsub_all huX)
      exact hg_L_mono hsub (hg_L i)
    -- Submodularity of `g` on `(a0 ∪ Xall ∪ Ypre i)` and `(a0 ∪ insert (yEl i) C)`!
    have hsub1 : g (insert a0 (Xall ∪ insert (yEl i) (Ypre i))) + g (insert a0 C) ≤
        g (insert a0 (Xall ∪ Ypre i)) + g (insert a0 (insert (yEl i) C)) := by
      have hsm := hg_red.1.2.2 (insert a0 (Xall ∪ Ypre i)) (insert a0 (insert (yEl i) C))
      have hunion : insert a0 (Xall ∪ Ypre i) ∪ insert a0 (insert (yEl i) C) =
          insert a0 (Xall ∪ insert (yEl i) (Ypre i)) := by
        ext u; simp only [C, Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro ((rfl | h | h) | (rfl | rfl | h | h))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl (hXsub_all h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro (rfl | h | rfl | h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr h))
      have hinter : insert a0 C ⊆ insert a0 (Xall ∪ Ypre i) ∩ insert a0 (insert (yEl i) C) := by
        refine Finset.subset_inter ?_ ?_
        · exact Finset.insert_subset_insert _ (Finset.union_subset_union_left hXsub_all)
        · exact Finset.insert_subset_insert _ (Finset.subset_insert _ _)
      have hmono := hg_red.1.2.1 _ _ hinter
      rw [hunion] at hsm
      linarith
    -- Submodularity of `g` on `C` and `insert (yEl i) (Ypre i)`!
    have hsub2 : g (insert (yEl i) C) + g (Ypre i) ≤ g C + g (insert (yEl i) (Ypre i)) := by
      have hsm := hg_red.1.2.2 C (insert (yEl i) (Ypre i))
      have hunion : C ∪ insert (yEl i) (Ypre i) = insert (yEl i) C := by
        ext u; simp [C]
      have hinter : Ypre i ⊆ C ∩ insert (yEl i) (Ypre i) :=
        Finset.subset_inter Finset.subset_union_right (Finset.subset_insert _ _)
      have hmono := hg_red.1.2.1 _ _ hinter
      rw [hunion] at hsm
      linarith
    linarith
  -- Telescoping sum over `i = 1, ..., m - 1` (Property (b))!
  let Yk : ℕ → Finset (Fin n) := fun t =>
    (Finset.univ.filter (fun s : Fin m => s.val < t)).image yEl
  have hYstep : ∀ t : ℕ, (ht : t < m) → insert (yEl ⟨t, ht⟩) (Yk t) = Yk (t + 1) := by
    intro t ht
    ext u
    simp only [Yk, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨⟨t, ht⟩, by dsimp; omega, rfl⟩
      · exact ⟨s, by omega, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      by_cases hst : s.val = t
      · exact Or.inl (by congr 1; exact Fin.ext hst)
      · exact Or.inr ⟨s, by omega, rfl⟩
  have htele : ∀ t : ℕ, 1 ≤ t → t ≤ m →
      (t : ℝ) - 1 ≤ g (Xall ∪ Yk 1) + g (Yk t) - g (Xall ∪ Yk t) - g (Yk 1) := by
    intro t ht1
    induction t with
    | zero => omega
    | succ t ih =>
      intro htm
      by_cases ht0 : t = 0
      · subst ht0; norm_num
      · have ih' := ih (by omega) (by omega)
        have hstep := hlem3 ⟨t, by omega⟩ (by dsimp; omega)
        have hYeq : Ypre ⟨t, by omega⟩ = Yk t := rfl
        rw [hYeq, hYstep t (by omega)] at hstep
        push_cast
        linarith
  have hm_bound := htele m hm1 le_rfl
  have h1 : g (Xall ∪ Yk 1) ≤ g Xall + g (Yk 1) := poly_union_le_add hg_red.1 Xall (Yk 1)
  have h2 : g (Yk m) ≤ g (Xall ∪ Yk m) := hg_red.1.2.1 _ _ Finset.subset_union_right
  have hgXall : (m : ℝ) - 1 ≤ g Xall := by linarith
  have hsum_le : g Xall ≤ ∑ j : Fin k, g {xEl j} := by
    have hsa := poly_subadd hg_red.1 Xall
    have hinj : Function.Injective xEl := fun i j h => by
      have := congrArg Fin.val h; dsimp [xEl] at this; exact Fin.ext (by omega)
    rw [Finset.sum_image (fun i _ j _ h => hinj h)] at hsa
    exact hsa
  have hex_b : ∃ j : Fin k, ((m : ℝ) - 1) / (k : ℝ) ≤ g {xEl j} := by
    by_contra hall
    push Not at hall
    have hlt : ∑ j : Fin k, g {xEl j} < ∑ _j : Fin k, ((m : ℝ) - 1) / (k : ℝ) :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        fun j _ => hall j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    rw [mul_div_cancel₀ _ hk0] at hlt
    linarith
  rcases hex_b with ⟨j, hj⟩
  have hlam := le_lambdaVal_of_reduced a0 (xEl j) g hg_red (by linarith)
  rw [hga, div_one] at hlam
  exact le_trans hj hlam

private lemma logb_two_ge_of_pow_le {n m : ℕ} (hn : 0 < n) (h : 2 ^ m ≤ n) :
    (m : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow : (2 : ℝ) ^ (m : ℝ) ≤ (n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast h
  rw [Real.le_logb_iff_rpow_le h2 hn_pos]
  exact hpow

private lemma logb_two_ge_rat {n p q : ℕ} (hn : 0 < n) (hq : 0 < q) (h : 2 ^ p ≤ n ^ q) :
    (p : ℝ) / (q : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_le_iff₀ hq_pos]
  have h1 : (p : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ q) := by
    rw [Real.le_logb_iff_rpow_le h2 (pow_pos hn_pos q), Real.rpow_natCast]
    exact_mod_cast h
  rw [Real.logb_pow] at h1
  linarith

-- Note: `exists_k_for_ge39` and `pow_ge_quad` were removed and `exists_k_for_ge22` was added
-- (proved via `Nat.find`); `thm_lower` (same statement) has a rewritten proof whose general
-- branch now covers every `n ≥ 22`, replacing the former separate `k = 5` case for `22 ≤ n ≤ 38`.
private lemma exists_k_for_ge22 (n : ℕ) (hn : 22 ≤ n) :
    ∃ k : ℕ, 5 ≤ k ∧ 2 ^ (k - 1) + (k - 1) + 1 < n ∧ n ≤ 2 ^ k + k + 1 := by
  classical
  have hex : ∃ k, n ≤ 2 ^ k + k + 1 := ⟨n, by have := @Nat.lt_two_pow_self n; omega⟩
  have h5 : 5 ≤ Nat.find hex := by
    by_contra h
    have := Nat.find_spec hex
    interval_cases Nat.find hex <;> omega
  exact ⟨_, h5, not_le.1 (Nat.find_min hex (by omega)), Nat.find_spec hex⟩

/-- Lower bound of Theorem 1: `n / (2 * log₂ n) ≤ λ_n` for EVERY `n ≥ 2`. -/
theorem thm_lower (n : ℕ) (hn : 2 ≤ n) :
    (n : ℝ) / (2 * Real.logb 2 (n : ℝ)) ≤ lambdaVal n := by
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by
    have h1 := logb_two_ge_of_pow_le (n := n) (m := 1) (by omega) (by omega)
    norm_num at h1
    linarith
  by_cases hle4 : n ≤ 4
  · have hlam : (1 : ℝ) ≤ lambdaVal n := one_le_lambdaVal n hn
    refine le_trans ?_ hlam
    rw [div_le_iff₀ (by linarith)]
    interval_cases n
    · norm_num
    · have h := logb_two_ge_rat (n := 3) (p := 3) (q := 2) (by omega) (by omega) (by norm_num)
      norm_num at h ⊢; linarith
    · have h := logb_two_ge_of_pow_le (n := 4) (m := 2) (by omega) (by norm_num)
      norm_num at h ⊢; linarith
  · by_cases hle16 : n ≤ 16
    · have hlam : (2 : ℝ) ≤ lambdaVal n := two_le_lambdaVal n (by omega)
      refine le_trans ?_ hlam
      rw [div_le_iff₀ (by linarith)]
      by_cases hle7 : n ≤ 7
      · have h := logb_two_ge_of_pow_le (n := n) (m := 2) (by omega) (by omega)
        have hn_le : (n : ℝ) ≤ 7 := by exact_mod_cast hle7
        norm_num at h; linarith
      · by_cases hle12 : n ≤ 12
        · have h := logb_two_ge_of_pow_le (n := n) (m := 3) (by omega) (by omega)
          have hn_le : (n : ℝ) ≤ 12 := by exact_mod_cast hle12
          norm_num at h; linarith
        · interval_cases n
          · have h := logb_two_ge_rat (n := 13) (p := 13) (q := 4) (by omega) (by omega) (by norm_num)
            norm_num at h ⊢; linarith
          · have h := logb_two_ge_rat (n := 14) (p := 7) (q := 2) (by omega) (by omega) (by norm_num)
            norm_num at h ⊢; linarith
          · have h := logb_two_ge_rat (n := 15) (p := 15) (q := 4) (by omega) (by omega) (by norm_num)
            norm_num at h ⊢; linarith
          · have h := logb_two_ge_of_pow_le (n := 16) (m := 4) (by omega) (by norm_num)
            norm_num at h ⊢; linarith
    · by_cases hle21 : n ≤ 21
      · have hlam := csirmaz_construction_bound (n := n) (k := 4) (m := n - 5)
          (by omega) (by omega) (by omega) (by omega)
        refine le_trans ?_ hlam
        have hlog := logb_two_ge_of_pow_le (n := n) (m := 4) (by omega) (by omega)
        norm_num at hlog
        rw [Nat.cast_sub (by omega), div_le_div_iff₀ (by linarith) (by norm_num)]
        have hn17 : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 17 ≤ n)
        push_cast
        linarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ n - 5 - 1)]
      · rcases exists_k_for_ge22 n (by omega) with ⟨k, hk5, hlow, hhigh⟩
        have hp : 16 * (k - 4) ≤ 2 ^ (k - 1) := by
          have := @Nat.lt_two_pow_self (k - 5)
          have : 2 ^ (k - 1) = 2 ^ (k - 5) * 2 ^ 4 := by rw [← pow_add]; congr 1; omega
          omega
        have hlam := csirmaz_construction_bound (n := n) (k := k) (m := n - 1 - k)
          (by omega) (by omega) (by omega) (by omega)
        refine le_trans ?_ hlam
        have hlog := logb_two_ge_of_pow_le (n := n) (m := k - 1) (by omega) (by omega)
        have hn : (2 * k + 9 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * k + 9 ≤ n)
        have hk : (5 : ℝ) ≤ k := by exact_mod_cast hk5
        rw [Nat.cast_sub (by omega)] at hlog
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast at hlog ⊢
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith [mul_le_mul_of_nonneg_left hlog (by linarith : (0 : ℝ) ≤ n - 1 - k - 1),
          mul_nonneg (by linarith : (0 : ℝ) ≤ n - (2 * k + 9)) (by linarith : (0 : ℝ) ≤ k - 2)]

end LowerBound

end OMA.P_arxiv_2604_23634

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_23634.main := by
  exact ⟨fun n hn => ⟨OMA.P_arxiv_2604_23634.thm_lower n hn,
      OMA.P_arxiv_2604_23634.thm_upper n hn⟩,
    fun _ a f hf hfa => OMA.P_arxiv_2604_23634.exists_reduced_decomp a f hf hfa⟩
