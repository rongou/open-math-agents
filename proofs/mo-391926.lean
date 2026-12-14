import OMAStatements.S_mo_391926

section MO391926Proof

open Classical

private def B {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (x y : Fin n → ℚ) : ℚ :=
  dotProduct x (A.mulVec y)

private lemma B_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} (hA : A.IsSymm)
    (x y : Fin n → ℚ) : B A x y = B A y x := by
  simp only [B, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA.apply i j]; ring

private lemma B_add_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (x y z : Fin n → ℚ) :
    B A (x + y) z = B A x z + B A y z := by
  unfold B; exact add_dotProduct x y (A.mulVec z)

private lemma B_sub_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (x y z : Fin n → ℚ) :
    B A (x - y) z = B A x z - B A y z := by
  unfold B; exact sub_dotProduct x y (A.mulVec z)

private lemma B_smul_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (r : ℚ) (x y : Fin n → ℚ) :
    B A (r • x) y = r * B A x y := by
  unfold B; exact smul_dotProduct r x (A.mulVec y)

private lemma B_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (A : Matrix (Fin n) (Fin n) ℚ)
    (f : ι → Fin n → ℚ) (y : Fin n → ℚ) :
    B A (∑ i ∈ s, f i) y = ∑ i ∈ s, B A (f i) y := by
  unfold B; exact sum_dotProduct s f (A.mulVec y)

private lemma B_add_right {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} (hA : A.IsSymm)
    (x y z : Fin n → ℚ) : B A x (y + z) = B A x y + B A x z := by
  rw [B_symm hA x (y + z), B_add_left, B_symm hA y x, B_symm hA z x]

private lemma B_smul_right {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} (hA : A.IsSymm)
    (r : ℚ) (x y : Fin n → ℚ) : B A x (r • y) = r * B A x y := by
  rw [B_symm hA, B_smul_left, B_symm hA]

private lemma B_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : A.IsSymm) (x : Fin n → ℚ) (f : ι → Fin n → ℚ) :
    B A x (∑ i ∈ s, f i) = ∑ i ∈ s, B A x (f i) := by
  rw [B_symm hA, B_sum_left]
  refine Finset.sum_congr rfl fun i _ => B_symm hA _ _

private def gs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Fin n → (Fin n → ℚ)
  | i =>
    Pi.single i 1 -
      ∑ j : Fin n,
        if _ : j.val < i.val then
          (B A (Pi.single i 1) (gs A j) / B A (gs A j) (gs A j)) • gs A j
        else 0
termination_by i => i.val

private lemma gs_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    gs A i =
      Pi.single i 1 -
        ∑ j : Fin n,
          if j.val < i.val then
            (B A (Pi.single i 1) (gs A j) / B A (gs A j) (gs A j)) • gs A j
          else 0 := by
  conv_lhs => unfold gs
  simp

private lemma gs_coord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    ∀ (m : ℕ) (i : Fin n), i.val = m →
      (∀ k : Fin n, i.val < k.val → gs A i k = 0) ∧ gs A i i = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hi
    rw [gs_eq]
    constructor
    · intro k hik
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.single_apply]
      have hne : k ≠ i := fun h => by omega
      rw [if_neg hne, zero_sub, neg_eq_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hji
      · simp only [Pi.smul_apply, smul_eq_mul]
        have hjk : j.val < k.val := Nat.lt_trans hji hik
        have h0 := (ih j.val (hi ▸ hji) j rfl).1 k hjk
        rw [h0, mul_zero]
      · rfl
    · simp only [Pi.sub_apply, Finset.sum_apply, Pi.single_apply, ite_true]
      have hsum : (∑ j : Fin n,
          (if j.val < i.val then
            (B A (Pi.single i 1) (gs A j) / B A (gs A j) (gs A j)) • gs A j
          else 0) i) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hji
        · simp only [Pi.smul_apply, smul_eq_mul]
          have h0 := (ih j.val (hi ▸ hji) j rfl).1 i hji
          rw [h0, mul_zero]
        · rfl
      rw [hsum, sub_zero]

private lemma gs_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    gs A i ≠ 0 := by
  intro h
  have h1 := (gs_coord A i.val i rfl).2
  rw [h] at h1
  norm_num at h1

private lemma gs_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hpos : ∀ x : Fin n → ℚ, x ≠ 0 → 0 < B A x x) (i : Fin n) :
    0 < B A (gs A i) (gs A i) :=
  hpos (gs A i) (gs_ne_zero A i)

private lemma gs_orth_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} (hA : A.IsSymm)
    (hpos : ∀ x : Fin n → ℚ, x ≠ 0 → 0 < B A x x) :
    ∀ (m : ℕ) (i : Fin n), i.val = m →
      ∀ j : Fin n, j.val < i.val → B A (gs A i) (gs A j) = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hi j hji
    rw [gs_eq, B_sub_left, B_sum_left]
    have hsum : (∑ k : Fin n,
        B A (if k.val < i.val then
          (B A (Pi.single i 1) (gs A k) / B A (gs A k) (gs A k)) • gs A k
        else 0) (gs A j)) = B A (Pi.single i 1) (gs A j) := by
      rw [Finset.sum_eq_single j]
      · rw [if_pos hji, B_smul_left]
        have hne : B A (gs A j) (gs A j) ≠ 0 := ne_of_gt (gs_pos hpos j)
        exact div_mul_cancel₀ _ hne
      · intro k _ hkj
        split_ifs with hki
        · rw [B_smul_left]
          have h0 : B A (gs A k) (gs A j) = 0 := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
            · rw [B_symm hA]
              exact ih j.val (hi ▸ hji) j rfl k hlt
            · exact ih k.val (hi ▸ hki) k rfl j hgt
          rw [h0, mul_zero]
        · unfold B; simp
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum, sub_self]

private lemma gs_orth {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} (hA : A.IsSymm)
    (hpos : ∀ x : Fin n → ℚ, x ≠ 0 → 0 < B A x x) (i j : Fin n) (hij : i ≠ j) :
    B A (gs A i) (gs A j) = 0 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · rw [B_symm hA]; exact gs_orth_lt hA hpos j.val j rfl i hlt
  · exact gs_orth_lt hA hpos i.val i rfl j hgt

private def gsDen {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) : ℕ :=
  ∏ k : Fin n, (gs A i k).den

private lemma gsDen_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    0 < gsDen A i :=
  Finset.prod_pos fun k _ => (gs A i k).pos

private def gsInt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) (k : Fin n) : ℤ :=
  (gs A i k).num * ((gsDen A i / (gs A i k).den : ℕ) : ℤ)

private lemma gsInt_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i k : Fin n) :
    (gsInt A i k : ℚ) = (gsDen A i : ℚ) * gs A i k := by
  unfold gsInt
  have hdvd : (gs A i k).den ∣ gsDen A i :=
    Finset.dvd_prod_of_mem (fun j => (gs A i j).den) (Finset.mem_univ k)
  have hden_ne : ((gs A i k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (gs A i k).den_nz
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden_ne]
  have hq : ((gs A i k).num : ℚ) / ((gs A i k).den : ℚ) = gs A i k := Rat.num_div_den (gs A i k)
  calc
    ((gs A i k).num : ℚ) * ((gsDen A i : ℚ) / ((gs A i k).den : ℚ))
        = (gsDen A i : ℚ) * (((gs A i k).num : ℚ) / ((gs A i k).den : ℚ)) := by ring
    _ = (gsDen A i : ℚ) * gs A i k := by rw [hq]

private lemma gsInt_coord_gt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i k : Fin n)
    (hik : i.val < k.val) : gsInt A i k = 0 := by
  have h := gsInt_cast A i k
  rw [(gs_coord A i.val i rfl).1 k hik, mul_zero] at h
  exact Int.cast_eq_zero.mp h

private lemma gsInt_coord_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    gsInt A i i = (gsDen A i : ℤ) := by
  have h := gsInt_cast A i i
  rw [(gs_coord A i.val i rfl).2, mul_one] at h
  exact Int.cast_injective h

-- Downward Euclidean reduction for triangular integer basis v with v j i = 0 for j < i, v i i = d i > 0
private def redK {n : ℕ} (v : Fin n → Fin n → ℤ) (d : Fin n → ℕ) (α : Fin n → ℤ) :
    Fin n → ℤ
  | i =>
    (α i - ∑ j : Fin n, if _ : i.val < j.val then redK v d α j * v j i else 0) / (d i : ℤ)
termination_by i => n - 1 - i.val
decreasing_by
  omega

private lemma redK_eq {n : ℕ} (v : Fin n → Fin n → ℤ) (d : Fin n → ℕ) (α : Fin n → ℤ)
    (i : Fin n) :
    redK v d α i =
      (α i - ∑ j : Fin n, if i.val < j.val then redK v d α j * v j i else 0) / (d i : ℤ) := by
  conv_lhs => unfold redK
  simp

private def redMu {n : ℕ} (v : Fin n → Fin n → ℤ) (d : Fin n → ℕ) (α : Fin n → ℤ)
    (i : Fin n) : ℤ :=
  (α i - ∑ j : Fin n, if i.val < j.val then redK v d α j * v j i else 0) % (d i : ℤ)

private lemma redMu_mem {n : ℕ} (v : Fin n → Fin n → ℤ) (d : Fin n → ℕ)
    (hd : ∀ i, 0 < d i) (α : Fin n → ℤ) (i : Fin n) :
    redMu v d α i ∈ Finset.Ico (0 : ℤ) (d i : ℤ) := by
  rw [Finset.mem_Ico]
  unfold redMu
  have hpos : (0 : ℤ) < (d i : ℤ) := Int.natCast_pos.mpr (hd i)
  exact ⟨Int.emod_nonneg _ (ne_of_gt hpos), Int.emod_lt_of_pos _ hpos⟩

private lemma red_recon {n : ℕ} (v : Fin n → Fin n → ℤ) (d : Fin n → ℕ)
    (hgt : ∀ j i : Fin n, j.val < i.val → v j i = 0)
    (hself : ∀ i : Fin n, v i i = (d i : ℤ))
    (α : Fin n → ℤ) (i : Fin n) :
    redMu v d α i + ∑ j : Fin n, redK v d α j * v j i = α i := by
  have hsum : (∑ j : Fin n, redK v d α j * v j i) =
      redK v d α i * (d i : ℤ) +
      ∑ j : Fin n, if i.val < j.val then redK v d α j * v j i else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [hself i]
    congr 1
    rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
      · rw [if_neg (not_lt.mpr (le_of_lt hlt)), hgt j i hlt, mul_zero]
      · rw [if_pos hgt']
    · intro j _ hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hj
      subst hj
      simp
  rw [hsum]
  unfold redMu
  rw [redK_eq]
  have hdiv := Int.emod_add_mul_ediv (α i - ∑ j : Fin n, if i.val < j.val then redK v d α j * v j i else 0) (d i : ℤ)
  linarith

private lemma red_unique {n : ℕ} (v : Fin n → Fin n → ℤ) (d : Fin n → ℕ)
    (hd : ∀ i, 0 < d i)
    (hgt : ∀ j i : Fin n, j.val < i.val → v j i = 0)
    (hself : ∀ i : Fin n, v i i = (d i : ℤ))
    (μ₁ μ₂ k₁ k₂ : Fin n → ℤ)
    (hμ₁ : ∀ i, 0 ≤ μ₁ i ∧ μ₁ i < (d i : ℤ))
    (hμ₂ : ∀ i, 0 ≤ μ₂ i ∧ μ₂ i < (d i : ℤ))
    (heq : ∀ i, μ₁ i + ∑ j, k₁ j * v j i = μ₂ i + ∑ j, k₂ j * v j i) :
    μ₁ = μ₂ ∧ k₁ = k₂ := by
  have hrec : ∀ (m : ℕ) (i : Fin n), n - 1 - i.val = m → μ₁ i = μ₂ i ∧ k₁ i = k₂ i := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i hi
      have hsplit : ∀ (k : Fin n → ℤ),
          (∑ j : Fin n, k j * v j i) =
            k i * (d i : ℤ) + ∑ j : Fin n, if i.val < j.val then k j * v j i else 0 := by
        intro k
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hself i]
        congr 1
        rw [← Finset.sum_subset (Finset.erase_subset i Finset.univ)]
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ i := Finset.ne_of_mem_erase hj
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
          · rw [if_neg (not_lt.mpr (le_of_lt hlt)), hgt j i hlt, mul_zero]
          · rw [if_pos hgt']
        · intro j _ hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hj
          subst hj; simp
      have htail : (∑ j : Fin n, if i.val < j.val then k₁ j * v j i else 0) =
          (∑ j : Fin n, if i.val < j.val then k₂ j * v j i else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · have hkj := (ih (n - 1 - j.val) (by omega) j rfl).2
          rw [hkj]
        · rfl
      have hcur := heq i
      rw [hsplit k₁, hsplit k₂, htail] at hcur
      have hlin : μ₁ i + k₁ i * (d i : ℤ) = μ₂ i + k₂ i * (d i : ℤ) := by linarith
      have hdpos : (0 : ℤ) < (d i : ℤ) := Int.natCast_pos.mpr (hd i)
      have hk : k₁ i = k₂ i := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · have : (k₁ i + 1) * (d i : ℤ) ≤ k₂ i * (d i : ℤ) := by nlinarith
          linarith [(hμ₁ i).2, (hμ₂ i).1]
        · have : (k₂ i + 1) * (d i : ℤ) ≤ k₁ i * (d i : ℤ) := by nlinarith
          linarith [(hμ₂ i).2, (hμ₁ i).1]
      exact ⟨by rw [hk] at hlin; linarith, hk⟩
  exact ⟨funext fun i => (hrec (n - 1 - i.val) i rfl).1,
         funext fun i => (hrec (n - 1 - i.val) i rfl).2⟩

-- Rational coordinates of any vector in the orthogonal basis
private def ratCoord {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → Fin n → ℤ)
    (x : Fin n → ℤ) (i : Fin n) : ℚ :=
  B A (fun j => (x j : ℚ)) (fun j => (v i j : ℚ)) /
    B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ))

private lemma ratCoord_recon {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} (hA : A.IsSymm)
    (hpos : ∀ x : Fin n → ℚ, x ≠ 0 → 0 < B A x x) (x : Fin n → ℤ) :
    ∀ j : Fin n, (x j : ℚ) = ∑ i : Fin n, ratCoord A (gsInt A) x i * (gsInt A i j : ℚ) := by
  let v := gsInt A
  let y : Fin n → ℚ := (fun j => (x j : ℚ)) - ∑ i : Fin n, ratCoord A v x i • (fun j => (v i j : ℚ))
  have hv_cast : ∀ i, (fun j => (v i j : ℚ)) = (gsDen A i : ℚ) • gs A i := by
    intro i; ext j; exact gsInt_cast A i j
  have hv_pos : ∀ i, 0 < B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ)) := by
    intro i
    rw [hv_cast i, B_smul_left, B_smul_right hA]
    have hd : (0 : ℚ) < (gsDen A i : ℚ) := Nat.cast_pos.mpr (gsDen_pos A i)
    exact mul_pos hd (mul_pos hd (gs_pos hpos i))
  have hv_orth : ∀ i k, i ≠ k → B A (fun j => (v i j : ℚ)) (fun j => (v k j : ℚ)) = 0 := by
    intro i k hik
    rw [hv_cast i, hv_cast k, B_smul_left, B_smul_right hA, gs_orth hA hpos i k hik]
    ring
  have hy_orth_v : ∀ k : Fin n, B A y (fun j => (v k j : ℚ)) = 0 := by
    intro k
    change B A ((fun j => (x j : ℚ)) - ∑ i : Fin n, ratCoord A v x i • (fun j => (v i j : ℚ)))
      (fun j => (v k j : ℚ)) = 0
    rw [B_sub_left, B_sum_left]
    rw [Finset.sum_eq_single k]
    · rw [B_smul_left]
      unfold ratCoord
      rw [div_mul_cancel₀ _ (ne_of_gt (hv_pos k)), sub_self]
    · intro i _ hik
      rw [B_smul_left, hv_orth i k hik, mul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hy_orth_gs : ∀ k : Fin n, B A y (gs A k) = 0 := by
    intro k
    have h := hy_orth_v k
    rw [hv_cast k, B_smul_right hA] at h
    have hd : (gsDen A k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (gsDen_pos A k))
    exact (mul_eq_zero.mp h).resolve_left hd
  have hy_orth_e : ∀ (m : ℕ) (k : Fin n), k.val = m → B A y (Pi.single k 1) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro k hk
      have hgs := hy_orth_gs k
      rw [gs_eq] at hgs
      have hsub : B A y (Pi.single k 1 -
          ∑ j : Fin n, if j.val < k.val then
            (B A (Pi.single k 1) (gs A j) / B A (gs A j) (gs A j)) • gs A j
          else 0) = 0 := hgs
      rw [B_symm hA, B_sub_left, B_sum_left] at hsub
      have hsum0 : (∑ j : Fin n,
          B A (if j.val < k.val then
            (B A (Pi.single k 1) (gs A j) / B A (gs A j) (gs A j)) • gs A j
          else 0) y) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hjk
        · rw [B_smul_left, B_symm hA (gs A j) y, hy_orth_gs j, mul_zero]
        · unfold B; simp
      rw [hsum0, sub_zero, B_symm hA] at hsub
      exact hsub
  have hy_zero : y = 0 := by
    by_contra hne
    have hpos_y := hpos y hne
    have hByy : B A y y = 0 := by
      have hy_expand : y = ∑ k : Fin n, y k • Pi.single k (1 : ℚ) := by
        ext j
        simp [Pi.single_apply]
      nth_rw 2 [hy_expand]
      rw [B_sum_right Finset.univ hA]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [B_smul_right hA, hy_orth_e k.val k rfl, mul_zero]
    linarith
  intro j
  have hj : y j = 0 := congrFun hy_zero j
  simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
  linarith

-- 1D theta series summability
private lemma summable_theta_1d {q a c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 < a) :
    Summable (fun k : ℤ => q ^ (a * ((k : ℝ) + c) ^ 2 / 2)) := by
  have hnonneg : ∀ k : ℤ, 0 ≤ q ^ (a * ((k : ℝ) + c) ^ 2 / 2) := fun k =>
    le_of_lt (Real.rpow_pos_of_pos hq0 _)
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : ∀ (c' : ℝ), Summable (fun k : ℕ => q ^ (a * ((k : ℝ) + c') ^ 2 / 2)) := by
    intro c'
    set r : ℝ := q ^ (a / 2)
    have hr0 : 0 ≤ r := le_of_lt (Real.rpow_pos_of_pos hq0 _)
    have hr1 : r < 1 := Real.rpow_lt_one (le_of_lt hq0) hq1 (by linarith)
    set M : ℕ := Nat.ceil |c'| + 1
    rw [← summable_nat_add_iff M]
    have hgeom : Summable (fun k : ℕ => q ^ (-a * |c'| / 2) * r ^ (k + M)) :=
      ((summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective M)).mul_left _
    refine Summable.of_nonneg_of_le (fun k => le_of_lt (Real.rpow_pos_of_pos hq0 _)) (fun k => ?_) hgeom
    have hkc : 1 ≤ ((k + M : ℕ) : ℝ) + c' := by
      have h1 : |c'| ≤ (Nat.ceil |c'| : ℝ) := Nat.le_ceil |c'|
      have h3 : -|c'| ≤ c' := neg_abs_le c'
      simp only [M, Nat.cast_add, Nat.cast_one]
      linarith
    have hsq : ((k + M : ℕ) : ℝ) - |c'| ≤ (((k + M : ℕ) : ℝ) + c') ^ 2 := by
      have h3 : -|c'| ≤ c' := neg_abs_le c'
      nlinarith
    have hexp : -a * |c'| / 2 + (a / 2) * ((k + M : ℕ) : ℝ) ≤ a * (((k + M : ℕ) : ℝ) + c') ^ 2 / 2 := by
      nlinarith
    calc
      q ^ (a * (((k + M : ℕ) : ℝ) + c') ^ 2 / 2)
          ≤ q ^ (-a * |c'| / 2 + (a / 2) * ((k + M : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hq0 (le_of_lt hq1) hexp
      _ = q ^ (-a * |c'| / 2) * q ^ ((a / 2) * ((k + M : ℕ) : ℝ)) := Real.rpow_add hq0 _ _
      _ = q ^ (-a * |c'| / 2) * r ^ (k + M) := by
            congr 1
            rw [Real.rpow_mul (le_of_lt hq0), Real.rpow_natCast]
  constructor
  · exact hnat c
  · have h := hnat (-c)
    refine h.congr fun k => ?_
    congr 1
    push_cast
    ring

-- Product of tsums over Fin n (for nonnegative summable functions)
private lemma tsum_pi_fin_prod :
    ∀ (n : ℕ) (f : Fin n → ℤ → ℝ),
      (∀ i k, 0 ≤ f i k) →
      (∀ i, Summable (f i)) →
      Summable (fun k : Fin n → ℤ => ∏ i, f i (k i)) ∧
      (∑' k : Fin n → ℤ, ∏ i, f i (k i)) = ∏ i, ∑' k : ℤ, f i k := by
  intro n
  induction n with
  | zero =>
    intro f _ _
    constructor
    · exact (hasSum_fintype _).summable
    · simp [tsum_fintype]
  | succ n ih =>
    intro f hnn hf
    let e : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun k => (k 0, fun i => k i.succ)
        left_inv := fun ⟨a, b⟩ => by ext <;> simp
        right_inv := fun k => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    let g : (Fin n → ℤ) → ℝ := fun k => ∏ i : Fin n, f i.succ (k i)
    have hg_nn : ∀ k, 0 ≤ g k := fun k => Finset.prod_nonneg fun i _ => hnn i.succ (k i)
    have htail := ih (fun i => f i.succ) (fun i k => hnn i.succ k) (fun i => hf i.succ)
    have hprod_sum : Summable (fun p : ℤ × (Fin n → ℤ) => f 0 p.1 * g p.2) := by
      rw [summable_prod_of_nonneg (fun p => mul_nonneg (hnn 0 p.1) (hg_nn p.2))]
      refine ⟨fun a => htail.1.mul_left (f 0 a), ?_⟩
      simp_rw [tsum_mul_left]
      exact (hf 0).mul_right (∑' k, g k)
    have hcomp : ∀ p : ℤ × (Fin n → ℤ),
        (∏ i : Fin (n + 1), f i (e p i)) = f 0 p.1 * g p.2 := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    have hsum : Summable (fun k : Fin (n + 1) → ℤ => ∏ i : Fin (n + 1), f i (k i)) := by
      rw [← e.summable_iff]
      exact hprod_sum.congr fun p => (hcomp p).symm
    refine ⟨hsum, ?_⟩
    rw [← e.tsum_eq]
    have heq : (∑' p : ℤ × (Fin n → ℤ), ∏ i : Fin (n + 1), f i (e p i)) =
        ∑' p : ℤ × (Fin n → ℤ), f 0 p.1 * g p.2 :=
      tsum_congr hcomp
    rw [heq, hprod_sum.tsum_prod]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right, htail.2, Fin.prod_univ_succ]

theorem OMA.solution : type_of% @OMA.S_mo_391926.main := by
  intro n A hA hpos
  let v : Fin n → Fin n → ℤ := gsInt A
  let d : Fin n → ℕ := gsDen A
  let R : Finset (Fin n → ℤ) := Fintype.piFinset fun i : Fin n => Finset.Ico (0 : ℤ) (d i : ℤ)
  let c : (Fin n → ℤ) → Fin n → ℚ := ratCoord A v
  have hv_cast : ∀ i, (fun j => (v i j : ℚ)) = (d i : ℚ) • gs A i := by
    intro i; ext j; exact gsInt_cast A i j
  have hv_pos : ∀ i, 0 < B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ)) := by
    intro i
    rw [hv_cast i, B_smul_left, B_smul_right hA]
    have hd : (0 : ℚ) < (d i : ℚ) := Nat.cast_pos.mpr (gsDen_pos A i)
    exact mul_pos hd (mul_pos hd (gs_pos hpos i))
  have hv_orth : ∀ i j, i ≠ j → B A (fun k => (v i k : ℚ)) (fun k => (v j k : ℚ)) = 0 := by
    intro i j hij
    rw [hv_cast i, hv_cast j, B_smul_left, B_smul_right hA, gs_orth hA hpos i j hij]
    ring
  refine ⟨v, R, c, hv_pos, hv_orth, ?_, ?_⟩
  · intro μ _ j
    exact ratCoord_recon hA hpos μ j
  · intro q hq0 hq1
    -- Bijection between {μ // μ ∈ R} × (Fin n → ℤ) and (Fin n → ℤ)
    let fwd : {μ // μ ∈ R} × (Fin n → ℤ) → (Fin n → ℤ) :=
      fun p j => p.1.1 j + ∑ i : Fin n, p.2 i * v i j
    let bwd : (Fin n → ℤ) → {μ // μ ∈ R} × (Fin n → ℤ) :=
      fun α => (⟨redMu v d α, Fintype.mem_piFinset.mpr (redMu_mem v d (gsDen_pos A) α)⟩,
                redK v d α)
    have hleft : Function.LeftInverse bwd fwd := by
      intro ⟨⟨μ, hμ⟩, k⟩
      have hμ_mem : ∀ i, 0 ≤ μ i ∧ μ i < (d i : ℤ) := fun i =>
        Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hμ i)
      have hred_mem : ∀ i, 0 ≤ redMu v d (fwd (⟨μ, hμ⟩, k)) i ∧
          redMu v d (fwd (⟨μ, hμ⟩, k)) i < (d i : ℤ) := fun i =>
        Finset.mem_Ico.mp (redMu_mem v d (gsDen_pos A) _ i)
      have heq : ∀ i, redMu v d (fwd (⟨μ, hμ⟩, k)) i +
          ∑ j, redK v d (fwd (⟨μ, hμ⟩, k)) j * v j i = μ i + ∑ j, k j * v j i :=
        red_recon v d (gsInt_coord_gt A) (gsInt_coord_self A) (fwd (⟨μ, hμ⟩, k))
      obtain ⟨hμeq, hkeq⟩ := red_unique v d (gsDen_pos A) (gsInt_coord_gt A) (gsInt_coord_self A)
        _ _ _ _ hred_mem hμ_mem heq
      ext i
      · exact congrFun hμeq i
      · exact congrFun hkeq i
    have hright : Function.RightInverse bwd fwd := by
      intro α
      ext i
      exact red_recon v d (gsInt_coord_gt A) (gsInt_coord_self A) α i
    let e : ({μ // μ ∈ R} × (Fin n → ℤ)) ≃ (Fin n → ℤ) :=
      ⟨fwd, bwd, hleft, hright⟩
    -- Quadratic form decoupling on fwd (μ, k)
    have hquad : ∀ (μ : {μ // μ ∈ R}) (k : Fin n → ℤ),
        B A (fun j => (fwd (μ, k) j : ℚ)) (fun j => (fwd (μ, k) j : ℚ)) =
          ∑ i : Fin n, B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ)) *
            ((k i : ℚ) + c μ.1 i) ^ 2 := by
      intro μ k
      have hvec : (fun j => (fwd (μ, k) j : ℚ)) =
          ∑ i : Fin n, ((k i : ℚ) + c μ.1 i) • (fun j => (v i j : ℚ)) := by
        ext j
        simp only [fwd, Int.cast_add, Int.cast_sum, Int.cast_mul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        rw [ratCoord_recon hA hpos μ.1 j, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hvec, B_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [B_sum_right Finset.univ hA]
      rw [Finset.sum_eq_single i]
      · rw [B_smul_left, B_smul_right hA]
        ring
      · intro j _ hji
        rw [B_smul_left, B_smul_right hA, hv_orth i j hji.symm]
        ring
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hterm : ∀ (p : {μ // μ ∈ R} × (Fin n → ℤ)),
        q ^ (((B A (fun j => (fwd p j : ℚ)) (fun j => (fwd p j : ℚ)) : ℚ) : ℝ) / 2) =
          ∏ i : Fin n,
            q ^ (((B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ)) : ℚ) : ℝ) *
              ((p.2 i : ℝ) + (c p.1.1 i : ℝ)) ^ 2 / 2) := by
      intro ⟨μ, k⟩
      rw [hquad μ k]
      push_cast
      rw [Finset.sum_div, Real.rpow_sum_of_pos hq0]
    have hinner : ∀ (μ : {μ // μ ∈ R}),
        Summable (fun k : Fin n → ℤ =>
          ∏ i : Fin n,
            q ^ (((B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ)) : ℚ) : ℝ) *
              ((k i : ℝ) + (c μ.1 i : ℝ)) ^ 2 / 2)) ∧
        (∑' k : Fin n → ℤ,
          ∏ i : Fin n,
            q ^ (((B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ)) : ℚ) : ℝ) *
              ((k i : ℝ) + (c μ.1 i : ℝ)) ^ 2 / 2)) =
        ∏ i : Fin n,
          ∑' k : ℤ,
            q ^ (((B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ)) : ℚ) : ℝ) *
              ((k : ℝ) + (c μ.1 i : ℝ)) ^ 2 / 2) := by
      intro μ
      refine tsum_pi_fin_prod n
        (fun i k => q ^ (((B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ)) : ℚ) : ℝ) *
          ((k : ℝ) + (c μ.1 i : ℝ)) ^ 2 / 2))
        (fun i k => le_of_lt (Real.rpow_pos_of_pos hq0 _))
        (fun i => summable_theta_1d hq0 hq1 (Rat.cast_pos.mpr (hv_pos i)))
    have hprod_all :
        Summable (fun p : {μ // μ ∈ R} × (Fin n → ℤ) =>
          ∏ i : Fin n,
            q ^ (((B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ)) : ℚ) : ℝ) *
              ((p.2 i : ℝ) + (c p.1.1 i : ℝ)) ^ 2 / 2)) := by
      rw [summable_prod_of_nonneg (fun p => Finset.prod_nonneg fun i _ =>
        le_of_lt (Real.rpow_pos_of_pos hq0 _))]
      exact ⟨fun μ => (hinner μ).1, (hasSum_fintype _).summable⟩
    rw [← e.tsum_eq]
    have hcongr : (∑' p : {μ // μ ∈ R} × (Fin n → ℤ),
        q ^ (((B A (fun j => (e p j : ℚ)) (fun j => (e p j : ℚ)) : ℚ) : ℝ) / 2)) =
        ∑' p : {μ // μ ∈ R} × (Fin n → ℤ),
          ∏ i : Fin n,
            q ^ (((B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ)) : ℚ) : ℝ) *
              ((p.2 i : ℝ) + (c p.1.1 i : ℝ)) ^ 2 / 2) :=
      tsum_congr hterm
    change (∑' p : {μ // μ ∈ R} × (Fin n → ℤ),
        q ^ (((B A (fun j => (e p j : ℚ)) (fun j => (e p j : ℚ)) : ℚ) : ℝ) / 2)) = _
    rw [hcongr, hprod_all.tsum_prod, tsum_fintype]
    simp_rw [(hinner _).2]
    exact Finset.sum_coe_sort R (fun μ => ∏ i : Fin n, ∑' k : ℤ,
      q ^ (((B A (fun j => (v i j : ℚ)) (fun j => (v i j : ℚ)) : ℚ) : ℝ) *
        ((k : ℝ) + (c μ i : ℝ)) ^ 2 / 2))

end MO391926Proof
