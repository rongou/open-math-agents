import OMAStatements.S_mo_422052

namespace OMA_mo_422052_proof

open OMA.S_mo_422052

private lemma barDiff_smul {G M : Type} [Group G] [AddCommGroup M]
    {R : Type} [CommRing R] [Module R M]
    (n : ℕ) (r : R) (b : (Fin n → G) → M) :
    barDiff n (fun g => r • b g) = fun g => r • barDiff n b g := by
  ext g
  simp only [barDiff, smul_add, Finset.smul_sum, smul_comm r]

private lemma barDiff_snoc_sum {G M : Type} [Group G] [AddCommGroup M] [Fintype G]
    (n : ℕ) (c : (Fin (n + 1) → G) → M) (g : Fin (n + 1) → G) :
    barDiff n (fun h => ∑ x : G, c (Fin.snoc h x)) g +
      ((-1 : ℤ) ^ (n + 2)) • ((Fintype.card G : ℤ) • c g) =
    ∑ x : G, barDiff (n + 1) c (Fin.snoc g x) := by
  let gx : G → Fin (n + 2) → G := fun x => Fin.snoc g x
  change barDiff n (fun h => ∑ x : G, c (Fin.snoc h x)) g +
      ((-1 : ℤ) ^ (n + 2)) • ((Fintype.card G : ℤ) • c g) =
    ∑ x : G, barDiff (n + 1) c (gx x)
  simp only [barDiff]
  have htail : ∀ x : G, Fin.tail (gx x) = Fin.snoc (α := fun _ => G) (Fin.tail g) x := by
    intro x
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [gx, Fin.tail, Fin.snoc_last]
    · intro k
      simp only [gx, Fin.tail, Fin.snoc_castSucc, ← Fin.castSucc_succ]
  have hinit : ∀ x : G, Fin.init (gx x) = g := by
    intro x
    ext j
    simp [gx, Fin.init, Fin.snoc_castSucc]
  have hmid : ∀ (i : Fin n) (x : G),
      (fun j : Fin (n + 1) =>
        if (j : ℕ) < (i.castSucc : ℕ) then gx x j.castSucc
        else if (j : ℕ) = (i.castSucc : ℕ) then gx x i.castSucc.castSucc * gx x i.castSucc.succ
        else gx x j.succ) =
      Fin.snoc (α := fun _ => G) (fun j : Fin n =>
        if (j : ℕ) < (i : ℕ) then g j.castSucc
        else if (j : ℕ) = (i : ℕ) then g i.castSucc * g i.succ
        else g j.succ) x := by
    intro i x
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [gx, Fin.snoc_last, Fin.val_last, Fin.val_castSucc]
      have h1 : ¬ n < (i : ℕ) := not_lt.mpr (le_of_lt i.isLt)
      have h2 : n ≠ (i : ℕ) := ne_of_gt i.isLt
      simp [h1, h2]
    · intro k
      simp only [gx, Fin.snoc_castSucc, Fin.val_castSucc]
      split_ifs with h1 h2
      · simp
      · simp [← Fin.castSucc_succ]
      · simp [← Fin.castSucc_succ]
  have hlast : ∀ x : G,
      (fun j : Fin (n + 1) =>
        if (j : ℕ) < (Fin.last n : ℕ) then gx x j.castSucc
        else if (j : ℕ) = (Fin.last n : ℕ) then gx x (Fin.last n).castSucc * gx x (Fin.last n).succ
        else gx x j.succ) =
      Fin.snoc (α := fun _ => G) (Fin.init g) (g (Fin.last n) * x) := by
    intro x
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [gx, Fin.snoc_last, Fin.snoc_castSucc]
    · intro k
      simp [gx, Fin.snoc_castSucc, Fin.init, k.isLt]
  have hsum_last :
      ∑ x : G, c (Fin.snoc (Fin.init g) (g (Fin.last n) * x)) =
      ∑ x : G, c (Fin.snoc (Fin.init g) x) := by
    exact Fintype.sum_equiv (Equiv.mulLeft (g (Fin.last n))) _ _ (fun x => rfl)
  calc
    (∑ x : G, c (Fin.snoc (Fin.tail g) x)) +
      (∑ i : Fin n, ((-1 : ℤ) ^ ((i : ℕ) + 1)) •
        ∑ x : G, c (Fin.snoc (fun j : Fin n =>
          if (j : ℕ) < (i : ℕ) then g j.castSucc
          else if (j : ℕ) = (i : ℕ) then g i.castSucc * g i.succ
          else g j.succ) x)) +
      ((-1 : ℤ) ^ (n + 1)) • (∑ x : G, c (Fin.snoc (Fin.init g) x)) +
      ((-1 : ℤ) ^ (n + 2)) • ((Fintype.card G : ℤ) • c g)
      =
    (∑ x : G, c (Fin.tail (gx x))) +
      (∑ x : G, ∑ i : Fin n, ((-1 : ℤ) ^ ((i.castSucc : ℕ) + 1)) •
        c (fun j : Fin (n + 1) =>
          if (j : ℕ) < (i.castSucc : ℕ) then gx x j.castSucc
          else if (j : ℕ) = (i.castSucc : ℕ) then gx x i.castSucc.castSucc * gx x i.castSucc.succ
          else gx x j.succ)) +
      (∑ x : G, ((-1 : ℤ) ^ ((Fin.last n : ℕ) + 1)) •
        c (fun j : Fin (n + 1) =>
          if (j : ℕ) < (Fin.last n : ℕ) then gx x j.castSucc
          else if (j : ℕ) = (Fin.last n : ℕ) then gx x (Fin.last n).castSucc * gx x (Fin.last n).succ
          else gx x j.succ)) +
      (∑ x : G, ((-1 : ℤ) ^ (n + 2)) • c (Fin.init (gx x))) := by
        congr 1
        · congr 1
          · congr 1
            · refine Finset.sum_congr rfl fun x _ => by rw [htail]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun x _ => by rw [hmid]; rfl
          · rw [← hsum_last, Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ => by rw [hlast]; rfl
        · simp only [hinit, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
          rw [smul_comm]
    _ = ∑ x : G,
          (c (Fin.tail (gx x)) +
            (∑ i : Fin (n + 1), ((-1 : ℤ) ^ ((i : ℕ) + 1)) •
              c (fun j : Fin (n + 1) =>
                if (j : ℕ) < (i : ℕ) then gx x j.castSucc
                else if (j : ℕ) = (i : ℕ) then gx x i.castSucc * gx x i.succ
                else gx x j.succ)) +
            ((-1 : ℤ) ^ (n + 2)) • c (Fin.init (gx x))) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fin.sum_univ_castSucc]
        abel

private lemma cohom_vanish
    (G : Type) [Group G] [Fintype G]
    (M : Type) [AddCommGroup M] [Module (Localization.Away (Fintype.card G : ℤ)) M]
    (n : ℕ) (c : (Fin (n + 1) → G) → M)
    (hc : barDiff (n + 1) c = 0) :
    ∃ b : (Fin n → G) → M, barDiff n b = c := by
  let R := Localization.Away (Fintype.card G : ℤ)
  have hu : IsUnit (algebraMap ℤ R (Fintype.card G : ℤ)) :=
    IsLocalization.Away.algebraMap_isUnit (Fintype.card G : ℤ)
  let invCard : R := (hu.unit⁻¹ : Rˣ)
  let r : R := ((-1 : ℤ) ^ (n + 1)) • invCard
  refine ⟨fun h => r • ∑ x : G, c (Fin.snoc h x), ?_⟩
  rw [barDiff_smul]
  ext g
  have h := barDiff_snoc_sum n c g
  rw [hc] at h
  simp only [Pi.zero_apply, Finset.sum_const_zero] at h
  have h1 : barDiff n (fun h => ∑ x : G, c (Fin.snoc h x)) g =
      ((-1 : ℤ) ^ (n + 1)) • ((Fintype.card G : ℤ) • c g) := by
    have hneg : ((-1 : ℤ) ^ (n + 2)) • ((Fintype.card G : ℤ) • c g) =
        - (((-1 : ℤ) ^ (n + 1)) • ((Fintype.card G : ℤ) • c g)) := by
      rw [pow_succ, mul_neg_one, neg_smul]
    rw [hneg] at h
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
  rw [h1]
  have hcard : (Fintype.card G : ℤ) • c g = (algebraMap ℤ R (Fintype.card G : ℤ)) • c g := by
    rw [map_natCast, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  rw [hcard]
  have hinv : invCard * algebraMap ℤ R (Fintype.card G : ℤ) = 1 := by
    simpa [invCard, hu.unit_spec] using hu.unit.inv_mul
  calc
    r • ((-1 : ℤ) ^ (n + 1)) • (algebraMap ℤ R (Fintype.card G : ℤ)) • c g
      = (((-1 : ℤ) ^ (n + 1)) * ((-1 : ℤ) ^ (n + 1))) •
          (invCard * algebraMap ℤ R (Fintype.card G : ℤ)) • c g := by
        simp only [r, smul_assoc, smul_comm invCard ((-1 : ℤ) ^ (n + 1)), mul_smul]
    _ = (1 : ℤ) • (1 : R) • c g := by
        have hsign : ((-1 : ℤ) ^ (n + 1)) * ((-1 : ℤ) ^ (n + 1)) = 1 := by
          rw [← mul_pow]
          simp
        rw [hsign, hinv]
    _ = c g := by simp

end OMA_mo_422052_proof

theorem OMA.solution : type_of% @OMA.S_mo_422052.main :=
  OMA_mo_422052_proof.cohom_vanish
