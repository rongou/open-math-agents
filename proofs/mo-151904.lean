import OMAStatements.S_mo_151904
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NoncommRing

open OMA.S_mo_151904
open Matrix Module LinearMap

namespace OMA.P_mo_151904

lemma triple {K L : Type} [CommRing K] [LieRing L] [LieAlgebra K L]
    (G : CominusculeThreeGrading K L) (e : L) (he : e ∈ G.gPos) (z : L) :
    ⁅e, ⁅e, ⁅e, z⁆⁆⁆ = 0 := by
  have hp (v) (hv : v ∈ G.gPos) : ⁅e, v⁆ = 0 := G.bracket_pos_pos e he v hv
  have hz (v) (hv : v ∈ G.gZero) : ⁅e, v⁆ ∈ G.gPos := by
    rw [← lie_skew]
    exact neg_mem (G.bracket_zero_pos v hv e he)
  have h : z ∈ G.gNeg ⊔ G.gZero ⊔ G.gPos := by rw [G.span_eq_top]; trivial
  obtain ⟨u, hu, p, hp', rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
  simp [lie_add, hp p hp', hp _ (hz w hw), hp _ (hz _ (G.bracket_pos_neg e he v hv))]

lemma product {K : Type} [Field K] {n k : ℕ} {A B : Matrix (Fin n) (Fin n) K}
    (ha : IsTypeACominusculeNilradical n k A) (hb : IsTypeACominusculeNilradical n k B) :
    A * B = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : (l : ℕ) < k
  · rw [ha i l (by omega), zero_mul]
  · rw [hb l j (by omega), mul_zero]

lemma enlarge {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (p : Submodule K V) (k : ℕ) (hp : finrank K p ≤ k) (hk : k ≤ finrank K V) :
    ∃ q : Submodule K V, p ≤ q ∧ finrank K q = k := by
  induction k with
  | zero => exact ⟨p, le_rfl, by omega⟩
  | succ k ih =>
    by_cases h : finrank K p ≤ k
    · obtain ⟨q, hpq, hq⟩ := ih h (by omega)
      obtain ⟨v, hv⟩ := q.exists_of_finrank_lt (by omega)
      exact ⟨q ⊔ Submodule.span K {v}, hpq.trans le_sup_left,
        (Submodule.finrank_sup_span_singleton (by simpa using hv 1 one_ne_zero)).trans (by omega)⟩
    · exact ⟨p, le_rfl, by omega⟩

lemma conjugate {K : Type} [Field K] {n k : ℕ} (hk : k ≤ n) (X : Matrix (Fin n) (Fin n) K) :
    (∃ g : Matrix.GeneralLinearGroup (Fin n) K,
      IsTypeACominusculeNilradical n k ((g : Matrix (Fin n) (Fin n) K) * X *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K))) ↔
    X * X = 0 ∧ X.rank ≤ min k (n-k) := by
  classical
  let V := Fin n → K
  let f : V →ₗ[K] V := X.mulVecLin
  constructor
  · rintro ⟨g, hg⟩
    let A := (g : Matrix (Fin n) (Fin n) K) * X * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)
    have hA : A * A = 0 := product hg hg
    let G : Matrix (Fin n) (Fin n) K := ↑g
    let I : Matrix (Fin n) (Fin n) K := ↑g⁻¹
    have hig : I * G = 1 := g.inv_mul
    have hs : X * X = 0 := by
      calc
        X * X = I * (A * A) * G := by
          calc
            X * X = (I * G) * X * (I * G) * X * (I * G) := by simp [hig]
            _ = _ := by dsimp [A, I, G]; noncomm_ring
        _ = 0 := by simp [hA]
    have hr : A.rank = X.rank := by
      change (G * X * I).rank = X.rank
      rw [rank_mul_eq_left_of_isUnit_det I (G * X) (g⁻¹).det.isUnit,
        rank_mul_eq_right_of_isUnit_det G X g.det.isUnit]
    refine ⟨hs, hr ▸ le_min ?_ ?_⟩
    · apply (A.rank_le_card_of_support_subset (Finset.univ.filter fun i : Fin n => (i : ℕ) < k) ?_).trans
      · rw [Fin.card_filter_val_lt, min_eq_right hk]
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra h
      exact hi (funext fun j => hg i j (by omega))
    · rw [← A.rank_transpose]
      apply (A.transpose.rank_le_card_of_support_subset (Finset.univ.filter fun i : Fin n => k ≤ (i : ℕ)) ?_).trans
      · have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i : Fin n => (i : ℕ) < k)
        simp only [Fin.card_filter_val_lt, min_eq_right hk, Finset.card_univ, Fintype.card_fin, Nat.not_lt] at hc
        omega
      intro i hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra h
      exact hi (funext fun j => hg j i (by omega))
  · rintro ⟨hs, hr⟩
    have hle : range f ≤ ker f := by
      rintro _ ⟨v, rfl⟩
      change X.mulVecLin (X.mulVecLin v) = 0
      change (X.mulVecLin.comp X.mulVecLin) v = 0
      rw [← Matrix.mulVecLin_mul, hs, Matrix.mulVecLin_zero, LinearMap.zero_apply]
    have hd : finrank K V = n := by simp [V]
    have hn := f.finrank_range_add_finrank_ker
    change finrank K (range f) ≤ min k (n-k) at hr
    rw [hd] at hn
    let p := (range f).comap (ker f).subtype
    have hp : finrank K p = finrank K (range f) := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
    obtain ⟨q, hpq, hq⟩ := enlarge p k (by rw [hp]; exact (le_min_iff.mp hr).1)
      (by have := (le_min_iff.mp hr).2; omega)
    let W := q.map (ker f).subtype
    have hW : finrank K W = k := ((ker f).finrank_map_subtype_eq q).trans hq
    have hwk : W ≤ ker f := (ker f).map_subtype_le q
    have hrw : range f ≤ W := fun x hx => ⟨⟨x, hle hx⟩, hpq hx, rfl⟩
    have hQ : finrank K (V ⧸ W) = n-k := by
      have hh := W.finrank_quotient_add_finrank
      omega
    let bw := (Module.finBasis K W).reindex (finCongr hW)
    let bq := (Module.finBasis K (V ⧸ W)).reindex (finCongr hQ)
    let E : Fin k ⊕ Fin (n-k) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
    let b := (bw.sumQuot bq).reindex E
    have hb (i : Fin n) (hi : i.val < k) : b i ∈ W := by
      have he : E (Sum.inl ⟨i.val, hi⟩) = i := Fin.ext rfl
      rw [← he]
      simpa [b] using (bw ⟨i.val, hi⟩).property
    have hspan : W ≤ Submodule.span K (b '' {i : Fin n | i.val < k}) := by
      rw [← Submodule.map_subtype_top W, ← bw.span_eq, Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨E (Sum.inl i), i.isLt, ?_⟩
      simp [b]
    let s := Pi.basisFun K (Fin n)
    let g : Matrix.GeneralLinearGroup (Fin n) K :=
      ⟨toMatrix s b LinearMap.id, toMatrix b s LinearMap.id,
        by rw [← toMatrix_comp b s b]; simp,
        by rw [← toMatrix_comp s b s]; simp⟩
    refine ⟨g, ?_⟩
    have hmat : (g : Matrix (Fin n) (Fin n) K) * X * (↑g⁻¹ : Matrix (Fin n) (Fin n) K) =
        toMatrix b b f := by
      change toMatrix s b LinearMap.id * X * toMatrix b s LinearMap.id = _
      have hf : toMatrix s s f = X := by
        ext i j
        simp [s, f, toMatrix_apply, Matrix.mulVec_single_one]
      rw [← hf, ← toMatrix_comp s s b, ← toMatrix_comp b s b]
      simp
    rw [hmat]
    intro i j hij
    rw [toMatrix_apply]
    by_cases hj : j.val < k
    · rw [show f (b j) = 0 from hwk (hb j hj), map_zero, Finsupp.zero_apply]
    · have hm := hspan (hrw (mem_range_self f (b j)))
      have hsupp := (b.mem_span_image.mp hm)
      by_contra hnz
      exact hij ⟨hsupp (Finsupp.mem_support_iff.mpr hnz), by omega⟩

lemma square_jordan {K : Type} [Field K] {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    (jordan3Matrix K n * jordan3Matrix K n) i j =
      if i.val = 0 ∧ j.val = 2 then 1 else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : i.val = 0 ∧ j.val = 2
  · rw [if_pos h, Finset.sum_eq_single (⟨1, by omega⟩ : Fin n)]
    · simp [jordan3Matrix, h.1, h.2]
    · intro l _ hl
      have hh : l.val ≠ 1 := fun hh => hl (Fin.ext hh)
      simp [jordan3Matrix, h.1, h.2, hh]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro l _
    unfold jordan3Matrix
    split_ifs <;> first | omega | simp

lemma block_product {K : Type} [CommRing K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    blockUpperMatrix A * blockUpperMatrix B = 0 := by
  simp [blockUpperMatrix, Matrix.fromBlocks_multiply, Matrix.fromBlocks_zero]

lemma cube_bracket {R : Type} [Ring R] {X : R} (h : X * X = 0) (Z : R) :
    X * (X * (X * Z - Z * X) - (X * Z - Z * X) * X) -
      (X * (X * Z - Z * X) - (X * Z - Z * X) * X) * X = 0 := by
  calc
    _ = X * (X * X) * Z - X * X * Z * X - X * X * Z * X - X * X * Z * X +
        X * Z * (X * X) + X * Z * (X * X) + X * Z * (X * X) - Z * (X * X) * X := by
          noncomm_ring
    _ = 0 := by simp [h]

end OMA.P_mo_151904

open OMA.P_mo_151904

theorem OMA.solution : type_of% @OMA.S_mo_151904.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K L _ _ _ G
    constructor
    · intro α e he z
      obtain ⟨w, hw⟩ := α.surjective z
      have heq : α w = z := hw
      rw [← heq]
      simpa only [LieEquiv.map_lie, map_zero] using congrArg α (triple G e he w)
    · intro x hx z hz y _
      have h := leibniz_lie x z y
      rw [G.bracket_pos_pos x hx z hz, zero_lie, zero_add] at h
      simpa only [← lie_skew _ z, ← lie_skew _ x, neg_inj] using h.symm
  · intro K _ n k hk
    refine ⟨fun _ _ => product, conjugate hk, fun X => ?_⟩
    rw [conjugate hk, conjugate (Nat.sub_le _ _), Nat.sub_sub_self hk, min_comm]
  · intro K _ n hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two]
      ext i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro l _
      rw [square_jordan hn]
      unfold jordan3Matrix
      split_ifs <;> first | omega | simp
    · unfold Matrix.trace
      apply Finset.sum_eq_zero
      intro i _
      unfold Matrix.diag jordan3Matrix
      split_ifs <;> first | rfl | omega
    · intro h
      have hh := congrArg (fun M : Matrix (Fin n) (Fin n) K => M ⟨0, by omega⟩ ⟨2, by omega⟩) h
      simpa [square_jordan hn] using hh
    · intro k hk hg
      have hh := (conjugate hk _).mp hg
      have he := congrArg (fun M : Matrix (Fin n) (Fin n) K => M ⟨0, by omega⟩ ⟨2, by omega⟩) hh.1
      simpa [square_jordan hn] using he
  · intro K _ n S₁ S₂ A₁ A₂ hs _ ha _
    refine ⟨⟨?_, block_product S₁ S₂, cube_bracket (block_product S₁ S₁)⟩,
      ⟨?_, block_product A₁ A₂, cube_bracket (block_product A₁ A₁)⟩⟩
    · simp [blockUpperMatrix, symplecticFormMatrix, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, hs]
      rw [Matrix.fromBlocks_add]
      simp
    · simp [blockUpperMatrix, splitOrthogonalFormMatrix, Matrix.fromBlocks_transpose,
        Matrix.fromBlocks_multiply, ha]
      rw [Matrix.fromBlocks_add]
      simp
