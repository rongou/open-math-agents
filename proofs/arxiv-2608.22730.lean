import OMAStatements.S_arxiv_2608_22730
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22730.main := by
  intro d hd T A
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let S := Submodule.span ℝ (OMA.S_arxiv_2608_22730.edgeTensors T)
  let Φ : (Fin d → ℝ) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun x y => vecMulVec x y + vecMulVec y x
  constructor
  · intro hA
    induction hA using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, j, -, rfl⟩ := hx
      simp [Matrix.IsSymm, Matrix.transpose_vecMulVec]
    | zero => exact Matrix.isSymm_zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul c x _ hx => exact hx.smul c
  · intro hA
    have hedge : ∀ i j : Fin (d + 1),
        vecMulVec (T.points i - T.points j) (T.points i - T.points j) ∈ S := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp
      · exact Submodule.subset_span ⟨i, j, hij, rfl⟩
    let v : Fin d → (Fin d → ℝ) := fun k => T.points k.succ - T.points 0
    have hvv : ∀ k l, Φ (v k) (v l) ∈ S := by
      intro k l
      have e : Φ (v k) (v l) = vecMulVec (v k) (v k) + vecMulVec (v l) (v l) -
          vecMulVec (T.points k.succ - T.points l.succ) (T.points k.succ - T.points l.succ) := by
        ext a b
        simp only [Φ, v, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, Pi.sub_apply]
        ring
      rw [e]
      exact S.sub_mem (S.add_mem (hedge _ _) (hedge _ _)) (hedge _ _)
    have hli : LinearIndependent ℝ v := by
      have h := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).mp T.independent
      have := h.comp (fun k : Fin d => (⟨k.succ, Fin.succ_ne_zero k⟩ : {x // x ≠ (0 : Fin (d + 1))}))
        (fun a b hab => Fin.succ_injective _ (congrArg Subtype.val hab))
      exact this
    have hspan : Submodule.span ℝ (Set.range v) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank (by simp)
    have hΦ1 : ∀ x l, Φ x (v l) ∈ S := by
      intro x l
      have hx : x ∈ Submodule.span ℝ (Set.range v) := hspan ▸ Submodule.mem_top
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        exact hvv k l
      | zero => simp [Φ]
      | add y z _ _ hy hz =>
        have : Φ (y + z) (v l) = Φ y (v l) + Φ z (v l) := by
          simp only [Φ, add_vecMulVec, vecMulVec_add]
          abel
        rw [this]
        exact S.add_mem hy hz
      | smul c y _ hy =>
        have : Φ (c • y) (v l) = c • Φ y (v l) := by
          simp only [Φ, smul_vecMulVec, vecMulVec_smul, smul_add]
        rw [this]
        exact S.smul_mem c hy
    have hΦ : ∀ x y, Φ x y ∈ S := by
      intro x y
      have hy : y ∈ Submodule.span ℝ (Set.range v) := hspan ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨l, rfl⟩ := hz
        exact hΦ1 x l
      | zero => simp [Φ]
      | add y z _ _ hy hz =>
        have : Φ x (y + z) = Φ x y + Φ x z := by
          simp only [Φ, add_vecMulVec, vecMulVec_add]
          abel
        rw [this]
        exact S.add_mem hy hz
      | smul c y _ hy =>
        have : Φ x (c • y) = c • Φ x y := by
          simp only [Φ, smul_vecMulVec, vecMulVec_smul, smul_add]
        rw [this]
        exact S.smul_mem c hy
    have hA' : A = ∑ i, ∑ j, (A i j / 2) • Φ (Pi.single i 1) (Pi.single j 1) := by
      ext a b
      have hab : A b a = A a b := by
        have := congrFun (congrFun hA a) b
        simpa using this
      simp [Φ, Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, Finset.sum_add_distrib,
        Finset.sum_ite_irrel]
      rw [hab]
      ring
    rw [hA']
    exact S.sum_mem fun i _ => S.sum_mem fun j _ => S.smul_mem _ (hΦ _ _)
