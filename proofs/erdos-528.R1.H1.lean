import OMAReductions.R_erdos_528_R1

-- Step erdos-528.R1.H1: hypothesis H1 of reduction erdos-528.R1
-- Credit: @Balllvin
-- H1 := ∀ k : ℕ, 1 ≤ k → ∃ L : ℝ, Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L)

open OMA.S_erdos_528 Filter
open scoped Topology

private lemma saw_coord_abs_le {n k : ℕ} {w : Fin (n + 1) → Fin k → ℤ}
    (hw : IsSelfAvoidingWalk n k w) (m : ℕ) (hm : m ≤ n) (j : Fin k) :
    |w ⟨m, Nat.lt_succ_of_le hm⟩ j| ≤ (m : ℤ) := by
  induction m with
  | zero =>
    change |w 0 j| ≤ 0
    rw [hw.1]
    simp
  | succ m ih =>
    have hm' : m < n := hm
    have hprev := ih (Nat.le_of_lt hm')
    have hstep := hw.2.1 ⟨m, hm'⟩
    have hterm : |w ⟨m + 1, Nat.lt_succ_of_le hm⟩ j - w ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ j| ≤ 1 := by
      have hle : |w (⟨m, hm'⟩ : Fin n).succ j - w (⟨m, hm'⟩ : Fin n).castSucc j| ≤
          ∑ j' : Fin k, |w (⟨m, hm'⟩ : Fin n).succ j' - w (⟨m, hm'⟩ : Fin n).castSucc j'| :=
        Finset.single_le_sum
          (f := fun j' : Fin k => |w (⟨m, hm'⟩ : Fin n).succ j' - w (⟨m, hm'⟩ : Fin n).castSucc j'|)
          (fun j' _ => abs_nonneg _) (Finset.mem_univ j)
      rw [hstep] at hle
      simpa [Fin.succ, Fin.castSucc] using hle
    have htri : |w ⟨m + 1, Nat.lt_succ_of_le hm⟩ j| ≤
        |w ⟨m + 1, Nat.lt_succ_of_le hm⟩ j - w ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ j| +
        |w ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ j| := by
      have h := abs_add_le (w ⟨m + 1, Nat.lt_succ_of_le hm⟩ j - w ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ j)
        (w ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hm')⟩ j)
      simpa [sub_add_cancel] using h
    push_cast
    linarith

private lemma finite_saw (n k : ℕ) :
    {w : Fin (n + 1) → Fin k → ℤ | IsSelfAvoidingWalk n k w}.Finite := by
  have hfin : (Set.pi Set.univ fun _ : Fin (n + 1) =>
      Set.pi Set.univ fun _ : Fin k => Set.Icc (-(n : ℤ)) (n : ℤ)).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hfin.subset fun w hw => ?_
  intro i _ j _
  have hle : |w i j| ≤ (n : ℤ) := by
    have h1 := saw_coord_abs_le hw i.val (Nat.le_of_lt_succ i.isLt) j
    have h2 : (i.val : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr (Nat.le_of_lt_succ i.isLt)
    exact le_trans h1 h2
  exact abs_le.mp hle

private lemma one_le_f (n k : ℕ) (hk : 1 ≤ k) : 1 ≤ f n k := by
  have hk0 : 0 < k := hk
  let j0 : Fin k := ⟨0, hk0⟩
  let w : Fin (n + 1) → Fin k → ℤ := fun i j => if j = j0 then (i.val : ℤ) else 0
  have hw : IsSelfAvoidingWalk n k w := by
    refine ⟨?_, ?_, ?_⟩
    · ext j
      simp [w]
    · intro i
      rw [Finset.sum_eq_single j0]
      · simp [w]
      · intro j _ hj
        simp [w, hj]
      · intro h
        exact absurd (Finset.mem_univ j0) h
    · intro i₁ i₂ h
      have h0 := congrFun h j0
      simp only [w, ite_true] at h0
      exact Fin.ext (Int.ofNat.inj h0)
  have hpos : 0 < f n k := (Set.ncard_pos (finite_saw n k)).mpr ⟨w, hw⟩
  exact hpos

private lemma f_add_le_mul (n m k : ℕ) : f (n + m) k ≤ f n k * f m k := by
  let S (r : ℕ) : Set (Fin (r + 1) → Fin k → ℤ) := {w | IsSelfAvoidingWalk r k w}
  let split : (Fin (n + m + 1) → Fin k → ℤ) →
      (Fin (n + 1) → Fin k → ℤ) × (Fin (m + 1) → Fin k → ℤ) :=
    fun w =>
      (fun i => w ⟨i.val, by omega⟩,
       fun j c => w ⟨n + j.val, by omega⟩ c - w ⟨n, by omega⟩ c)
  have hinj : Function.Injective split := by
    intro w w' h
    have h1 : ∀ i : Fin (n + 1), w ⟨i.val, by omega⟩ = w' ⟨i.val, by omega⟩ :=
      congrFun (congrArg Prod.fst h)
    have h2 : ∀ (j : Fin (m + 1)) (c : Fin k),
        w ⟨n + j.val, by omega⟩ c - w ⟨n, by omega⟩ c =
        w' ⟨n + j.val, by omega⟩ c - w' ⟨n, by omega⟩ c :=
      fun j c => congrFun (congrFun (congrArg Prod.snd h) j) c
    ext t c
    by_cases ht : t.val ≤ n
    · have := congrFun (h1 ⟨t.val, Nat.lt_succ_of_le ht⟩) c
      simpa using this
    · have hbase : w ⟨n, by omega⟩ c = w' ⟨n, by omega⟩ c :=
        congrFun (h1 ⟨n, Nat.lt_succ_self n⟩) c
      have hdiff := h2 ⟨t.val - n, by omega⟩ c
      have hidx : (⟨n + (t.val - n), by omega⟩ : Fin (n + m + 1)) = t := by
        apply Fin.ext
        dsimp
        omega
      rw [hidx] at hdiff
      linarith
  have hmaps : split '' S (n + m) ⊆ S n ×ˢ S m := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · simpa [split] using hw.1
      · intro i
        simpa [split, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE] using hw.2.1 ⟨i.val, by omega⟩
      · intro i₁ i₂ h
        have := hw.2.2 h
        exact Fin.ext (by simpa using congrArg Fin.val this)
    · refine ⟨?_, ?_, ?_⟩
      · ext c
        simp [split]
      · intro j
        have hstep := hw.2.1 ⟨n + j.val, by omega⟩
        have hEq : ∀ c : Fin k,
            (split w).2 j.succ c - (split w).2 j.castSucc c =
            w (⟨n + j.val, by omega⟩ : Fin (n + m)).succ c -
            w (⟨n + j.val, by omega⟩ : Fin (n + m)).castSucc c := by
          intro c
          dsimp only [split]
          have h1 : (⟨n + j.succ.val, by omega⟩ : Fin (n + m + 1)) =
              (⟨n + j.val, by omega⟩ : Fin (n + m)).succ := by
            apply Fin.ext; simp [Fin.succ]; omega
          have h2 : (⟨n + j.castSucc.val, by omega⟩ : Fin (n + m + 1)) =
              (⟨n + j.val, by omega⟩ : Fin (n + m)).castSucc := by
            apply Fin.ext; simp [Fin.castSucc]
          rw [h1, h2]
          ring
        simpa [hEq] using hstep
      · intro j₁ j₂ h
        have hEq : w ⟨n + j₁.val, by omega⟩ = w ⟨n + j₂.val, by omega⟩ := by
          ext c
          have hc := congrFun h c
          dsimp only [split] at hc
          linarith
        have hfin := hw.2.2 hEq
        have hval := congrArg Fin.val hfin
        dsimp at hval
        exact Fin.ext (by omega)
  change (S (n + m)).ncard ≤ (S n).ncard * (S m).ncard
  calc
    (S (n + m)).ncard = (split '' S (n + m)).ncard := (Set.ncard_image_of_injective _ hinj).symm
    _ ≤ (S n ×ˢ S m).ncard := Set.ncard_le_ncard hmaps ((finite_saw n k).prod (finite_saw m k))
    _ = (S n).ncard * (S m).ncard := Set.ncard_prod

theorem OMA.solution : OMA.R_erdos_528_R1.H1 := by
  intro k hk
  let u : ℕ → ℝ := fun n => Real.log (f n k : ℝ)
  have hf_pos : ∀ n : ℕ, (0 : ℝ) < (f n k : ℝ) := fun n =>
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_f n k hk))
  have hf_one : ∀ n : ℕ, (1 : ℝ) ≤ (f n k : ℝ) := fun n =>
    Nat.one_le_cast.mpr (one_le_f n k hk)
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n => Real.log_nonneg (hf_one n)
  have hu_sub : Subadditive u := by
    intro m n
    dsimp only [u]
    have hmul : (f (m + n) k : ℝ) ≤ (f m k : ℝ) * (f n k : ℝ) := by
      exact_mod_cast f_add_le_mul m n k
    calc
      Real.log (f (m + n) k : ℝ) ≤ Real.log ((f m k : ℝ) * (f n k : ℝ)) :=
        Real.log_le_log (hf_pos (m + n)) hmul
      _ = Real.log (f m k : ℝ) + Real.log (f n k : ℝ) :=
        Real.log_mul (hf_pos m).ne' (hf_pos n).ne'
  have hbdd : BddBelow (Set.range fun n : ℕ => u n / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (hu_nonneg n) (Nat.cast_nonneg n)
  have hlim : Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (𝓝 hu_sub.lim) :=
    hu_sub.tendsto_lim hbdd
  refine ⟨Real.exp hu_sub.lim, ?_⟩
  have hexp : Tendsto (fun n : ℕ => Real.exp (u n / (n : ℝ))) atTop (𝓝 (Real.exp hu_sub.lim)) :=
    (Real.continuous_exp.tendsto hu_sub.lim).comp hlim
  refine hexp.congr fun n => ?_
  rw [Real.rpow_def_of_pos (hf_pos n), mul_one_div]
