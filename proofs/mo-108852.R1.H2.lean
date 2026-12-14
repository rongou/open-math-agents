import OMAReductions.R_mo_108852_R1

-- Step mo-108852.R1.H2: hypothesis H2 of reduction mo-108852.R1
-- Credit: @MatEE404
-- H2 := zero pattern of the additive compound of a lower-triangular matrix.
-- Proof: diagonal entries are the X-coefficient of det (1 + X * B_S), which is the trace.
-- Off the diagonal expand the determinant over permutations: a term with two mismatched
-- factors is divisible by X^2; with exactly one mismatch at j the weights force
-- u(sigma j) < v(j), so the B-entry lies above the diagonal and vanishes; no mismatch means S = T.

namespace OMA.G20_mo_108852_H2

open Polynomial OMA.S_mo_108852

lemma u_inj {n k : ℕ} (S : Subsets n k) {i j : Fin k}
    (h : (S.val.orderIsoOfFin S.property i).val = (S.val.orderIsoOfFin S.property j).val) :
    i = j :=
  (S.val.orderIsoOfFin S.property).injective (Subtype.ext h)

lemma u_surj {n k : ℕ} (S : Subsets n k) {a : Fin n} (ha : a ∈ S.val) :
    ∃ i, (S.val.orderIsoOfFin S.property i).val = a :=
  ⟨(S.val.orderIsoOfFin S.property).symm ⟨a, ha⟩, by simp⟩

lemma u_sum {n k : ℕ} {M : Type} [AddCommMonoid M] (S : Subsets n k) (g : Fin n → M) :
    ∑ i, g (S.val.orderIsoOfFin S.property i).val = ∑ a ∈ S.val, g a := by
  rw [← Finset.sum_coe_sort S.val g]
  exact Equiv.sum_comp (S.val.orderIsoOfFin S.property).toEquiv (fun a => g a.val)

lemma coeff_one_prod {R : Type} [CommRing R] {k : ℕ} (f : Fin k → Polynomial R) {i j : Fin k}
    (hij : i ≠ j) (hi : X ∣ f i) (hj : X ∣ f j) : (∏ l, f l).coeff 1 = 0 := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩), ha, hb]
  have e : ∀ c : Polynomial R, X * a * (X * b * c) = X ^ 2 * (a * b * c) := fun c => by ring
  rw [e, coeff_X_pow_mul']
  simp

end OMA.G20_mo_108852_H2

open Polynomial OMA.S_mo_108852 OMA.G20_mo_108852_H2

theorem OMA.solution : OMA.R_mo_108852_R1.H2 := by
  intro R _ n k B hB
  refine ⟨?_, ?_⟩
  · intro S
    let B' : Matrix (Fin k) (Fin k) R := Matrix.of fun i j =>
      B (S.val.orderIsoOfFin S.property i).val (S.val.orderIsoOfFin S.property j).val
    calc additiveCompound k B S S = (Matrix.det (1 + (X : Polynomial R) • B'.map C)).coeff 1 := by
          unfold additiveCompound
          congr 2
          refine Matrix.ext fun i j => ?_
          rw [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
          by_cases h : i = j
          · subst h
            simp [B']
          · have h' : (S.val.orderIsoOfFin S.property i).val ≠
                (S.val.orderIsoOfFin S.property j).val := fun e => h (u_inj S e)
            simp [B', h]
      _ = Matrix.trace B' := Matrix.coeff_det_one_add_X_smul_one B'
      _ = ∑ i ∈ S.val, B i i := by
          rw [Matrix.trace]
          exact u_sum S (fun a => B a a)
  · intro S T hST hw
    unfold additiveCompound
    dsimp only
    erw [Matrix.det_apply]
    beta_reduce
    rw [finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro σ _
    suffices hp : (∏ i, ((if (S.val.orderIsoOfFin S.property (σ i)).val =
          (T.val.orderIsoOfFin T.property i).val then (1 : Polynomial R) else 0) +
          X * C (B (S.val.orderIsoOfFin S.property (σ i)).val
            (T.val.orderIsoOfFin T.property i).val))).coeff 1 = 0 by
      rw [Units.smul_def, coeff_smul, hp, smul_zero]
    have hX : ∀ i, (S.val.orderIsoOfFin S.property (σ i)).val ≠
        (T.val.orderIsoOfFin T.property i).val →
        X ∣ ((if (S.val.orderIsoOfFin S.property (σ i)).val =
          (T.val.orderIsoOfFin T.property i).val then (1 : Polynomial R) else 0) +
          X * C (B (S.val.orderIsoOfFin S.property (σ i)).val
            (T.val.orderIsoOfFin T.property i).val)) := by
      intro i h
      rw [if_neg h, zero_add]
      exact dvd_mul_right _ _
    by_cases h2 : ∃ i j, i ≠ j ∧ (S.val.orderIsoOfFin S.property (σ i)).val ≠
        (T.val.orderIsoOfFin T.property i).val ∧ (S.val.orderIsoOfFin S.property (σ j)).val ≠
        (T.val.orderIsoOfFin T.property j).val
    · obtain ⟨i, j, hij, hi, hj⟩ := h2
      exact coeff_one_prod _ hij (hX i hi) (hX j hj)
    · push_neg at h2
      by_cases h1 : ∃ j, (S.val.orderIsoOfFin S.property (σ j)).val ≠
          (T.val.orderIsoOfFin T.property j).val
      · obtain ⟨j, hj⟩ := h1
        have hm : ∀ i, i ≠ j → (S.val.orderIsoOfFin S.property (σ i)).val =
            (T.val.orderIsoOfFin T.property i).val := fun i hi => h2 j i (Ne.symm hi) hj
        have sumS : ∑ i, (S.val.orderIsoOfFin S.property (σ i)).val.val =
            ∑ a ∈ S.val, a.val := by
          rw [Equiv.sum_comp σ (fun i => (S.val.orderIsoOfFin S.property i).val.val)]
          exact u_sum S (fun a => a.val)
        have sumT : ∑ i, (T.val.orderIsoOfFin T.property i).val.val = ∑ a ∈ T.val, a.val :=
          u_sum T (fun a => a.val)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at sumS sumT
        have he : ∑ i ∈ Finset.univ.erase j, (S.val.orderIsoOfFin S.property (σ i)).val.val =
            ∑ i ∈ Finset.univ.erase j, (T.val.orderIsoOfFin T.property i).val.val := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hm i (Finset.ne_of_mem_erase hi)]
        have hne : (S.val.orderIsoOfFin S.property (σ j)).val.val ≠
            (T.val.orderIsoOfFin T.property j).val.val := fun e => hj (Fin.ext e)
        have key : (S.val.orderIsoOfFin S.property (σ j)).val <
            (T.val.orderIsoOfFin T.property j).val := by
          rw [Fin.lt_iff_val_lt_val]
          omega
        have hz : B (S.val.orderIsoOfFin S.property (σ j)).val
            (T.val.orderIsoOfFin T.property j).val = 0 :=
          hB (OrderDual.toDual_lt_toDual.mpr key)
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj, hz]; simp), coeff_zero]
      · push_neg at h1
        exfalso
        apply hST
        apply Subtype.ext
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          obtain ⟨i, hi⟩ := u_surj T ha
          rw [← hi, ← h1 i]
          exact (S.val.orderIsoOfFin S.property (σ i)).property
        · rw [S.property, T.property]
