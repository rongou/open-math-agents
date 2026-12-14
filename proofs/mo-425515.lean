import OMAStatements.S_mo_425515

open OMA.S_mo_425515
open scoped ENNReal

namespace OMA.P_mo_425515

def emb (D : ℕ) (b : Bool) : Fin D ↪ ℕ :=
  ⟨fun i ↦ (if b then D else 0) + i.val, by
    intro i j h
    apply Fin.ext
    dsimp at h
    omega⟩

lemma emb_eq (D : ℕ) (b d : Bool) (i j : Fin D) :
    emb D b i = emb D d j ↔ b = d ∧ i = j := by
  constructor
  · intro h
    cases b <;> cases d <;> simp [emb] at h ⊢ <;>
      first | exact Fin.ext h | omega
  · rintro ⟨rfl, rfl⟩
    rfl

noncomputable def vec (p : ℝ) (D : ℕ) (c : ℝ) (i : Fin D) : SequenceSpace p :=
  lp.single (ENNReal.ofReal p) (emb D false i) c +
  lp.single (ENNReal.ofReal p) (emb D true i) c

lemma vec_eval (p : ℝ) (D : ℕ) (c : ℝ) (i : Fin D) (k : ℕ) :
    vec p D c i k = (if k = emb D false i then c else 0) +
      (if k = emb D true i then c else 0) := by
  rw [vec, lp.coeFn_add, Pi.add_apply]
  congr 1 <;> split <;>
    first | subst k; exact lp.single_apply_self _ _ _ | exact lp.single_apply_ne _ _ _ (by assumption)

lemma sum_eval (p : ℝ) (D : ℕ) (c : ℝ) (a : Fin D → ℝ)
    (s : Finset (Fin D)) (b : Bool) (i : Fin D) (hi : i ∈ s) :
    (∑ j ∈ s, a j • vec p D c j) (emb D b i) = a i * c := by
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [lp.coeFn_smul, Pi.smul_apply, vec_eval]
    cases b <;> simp [emb_eq]
  · intro j hj hji
    have hij : i ≠ j := Ne.symm hji
    rw [lp.coeFn_smul, Pi.smul_apply, vec_eval]
    simp [emb_eq, hij]
  · exact fun h ↦ (h hi).elim

lemma off_eval (p : ℝ) (D : ℕ) (c : ℝ) (a : Fin D → ℝ) (k : ℕ)
    (hk : ∀ (b : Bool) (i : Fin D), k ≠ emb D b i) :
    (∑ j : Fin D, a j • vec p D c j) k = 0 := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  rw [lp.coeFn_smul, Pi.smul_apply, vec_eval]
  simp [hk]

lemma abs_mul_pow (p c a : ℝ) (hc : 0 ≤ c) :
    ‖a * c‖ ^ p = |a| ^ p * c ^ p := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc, Real.mul_rpow (abs_nonneg _) hc]

lemma missing (p : ℝ) (hp : 1 < p) (D : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hcp : c ^ p = 1 / 2) (a : Fin D → ℝ) (s : Finset (Fin D))
    (hs : ∑ i ∈ s, |a i| ^ p = 1) (b : Bool) (z : SequenceSpace p)
    (hz : ∀ i ∈ s, z (emb D b i) = 0) :
    1 / 4 < ‖(∑ i ∈ s, a i • vec p D c i) - z‖ := by
  have hpr : 0 < p := by linarith
  have hp' : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hpr.le
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let x : SequenceSpace p := (∑ i ∈ s, a i • vec p D c i) - z
  have h := lp.sum_rpow_le_norm_rpow (by rw [hp']; exact hpr) x (s.map (emb D b))
  rw [hp', Finset.sum_map] at h
  have he : ∑ i ∈ s, ‖x (emb D b i)‖ ^ p = 1 / 2 := by
    calc
      _ = ∑ i ∈ s, |a i| ^ p * c ^ p := by
        apply Finset.sum_congr rfl
        intro i hi
        have hx : x (emb D b i) = a i * c := by
          change ((∑ j ∈ s, a j • vec p D c j) - z) (emb D b i) = _
          rw [lp.coeFn_sub, Pi.sub_apply, hz i hi, sub_zero, sum_eval p D c a s b i hi]
        rw [hx]
        exact abs_mul_pow p c (a i) hc
      _ = _ := by rw [← Finset.sum_mul, hs, hcp, one_mul]
  rw [he] at h
  change 1 / 4 < ‖x‖
  by_contra! hn
  have hle := Real.rpow_le_rpow (norm_nonneg x) hn hpr.le
  have hle' : (1 / 4 : ℝ) ^ p ≤ (1 / 4 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp.le
  rw [Real.rpow_one] at hle'
  linarith

end OMA.P_mo_425515

open OMA.P_mo_425515

theorem OMA.solution : type_of% @OMA.S_mo_425515.main := by
  intro p hp D
  have hpr : 0 < p := by linarith
  have hp' : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hpr.le
  haveI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let c : ℝ := (1 / 2 : ℝ) ^ (1 / p)
  have hc : 0 ≤ c := by positivity
  have hcp : c ^ p = 1 / 2 := by
    dsimp [c]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), div_mul_cancel₀ _ hpr.ne', Real.rpow_one]
  refine ⟨vec p D c, ?_, ?_⟩
  · intro a
    let s : Finset (Fin D) := Finset.univ
    let x : SequenceSpace p := ∑ i : Fin D, a i • vec p D c i
    have hd : Disjoint (s.map (emb D false)) (s.map (emb D true)) := by
      rw [Finset.disjoint_left]
      intro k hk hl
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
      obtain ⟨j, hj, h⟩ := Finset.mem_map.mp hl
      exact Bool.noConfusion ((emb_eq D true false j i).mp h).1
    have hsum (b : Bool) : ∑ k ∈ s.map (emb D b), ‖x k‖ ^ p =
        (∑ i : Fin D, |a i| ^ p) * (1 / 2) := by
      rw [Finset.sum_map, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show x (emb D b i) = a i * c from sum_eval p D c a Finset.univ b i (Finset.mem_univ _),
        abs_mul_pow p c (a i) hc, hcp]
    change ‖x‖ ^ p = _
    have hh := lp.norm_rpow_eq_tsum (by rw [hp']; exact hpr) x
    rw [hp'] at hh
    rw [hh]
    rw [tsum_eq_sum (s := s.map (emb D false) ∪ s.map (emb D true)) ?_, Finset.sum_union hd,
      hsum false, hsum true]
    · ring
    · intro k hk
      have hk' (b : Bool) (i : Fin D) : k ≠ emb D b i := by
        intro h
        subst k
        cases b
        · exact hk (Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ _)))
        · exact hk (Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_univ _)))
      rw [show x k = 0 from off_eval p D c a k hk', norm_zero, Real.zero_rpow hpr.ne']
  · rintro ⟨r, t, a, z₀, z₁, hr, hrt, ht, ha₀, ha₁, hf₀, hf₁, hz₀, hz₁, horder, herr⟩
    by_cases H : ∃ j : ℕ, D ≤ j ∧ z₀ j ≠ 0
    · obtain ⟨j, hj, hj'⟩ := H
      have hz (i : Fin D) (hi : i ∈ blockIndices D r t) : z₁ (emb D false i) = 0 := by
        by_contra hn
        have ho := horder j (emb D false i) hj' hn
        simp [emb] at ho
        omega
      have h := missing p hp D c hc hcp a _ ha₁ false z₁ hz
      linarith [norm_nonneg ((∑ i ∈ blockIndices D 0 r, a i • vec p D c i) - z₀)]
    · have hz (i : Fin D) (hi : i ∈ blockIndices D 0 r) : z₀ (emb D true i) = 0 := by
        by_contra hn
        exact H ⟨emb D true i, by simp [emb], hn⟩
      have h := missing p hp D c hc hcp a _ ha₀ true z₀ hz
      linarith [norm_nonneg ((∑ i ∈ blockIndices D r t, a i • vec p D c i) - z₁)]
