import OMAStatements.S_mo_327313

namespace OMA.P_mo_327313

open OMA.S_mo_327313

/-! ### Part 1: Explicit necklace pants decomposition for every genus `g ≥ 2` -/

private lemma mod_pred_succ (m r : ℕ) (hm : 1 ≤ m) (hr : r < m) :
    ((r + 1) % m + m - 1) % m = r := by
  by_cases h : r + 1 < m
  · rw [Nat.mod_eq_of_lt h]
    have h1 : r + 1 + m - 1 = r + m := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have heq : r + 1 = m := by omega
    rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma mod_succ_pred (m q : ℕ) (hm : 1 ≤ m) (hq : q < m) :
    ((q + m - 1) % m + 1) % m = q := by
  by_cases h0 : q = 0
  · subst h0
    have h1 : (0 + m - 1) % m = m - 1 := by
      have : 0 + m - 1 = m - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : m - 1 + 1 = m := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (q + m - 1) % m = q - 1 := by
      have : q + m - 1 = (q - 1) + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : q - 1 + 1 = q := by omega
    rw [h2, Nat.mod_eq_of_lt hq]

private def necklaceCuff (g : ℕ) (hg : 2 ≤ g) (p : Fin (2 * g - 2)) (i : Fin 3) :
    Fin (3 * g - 3) :=
  match i.1 with
  | 0 => ⟨p.1 / 2, by omega⟩
  | 1 => ⟨(g - 1) + p.1 / 2, by omega⟩
  | _ =>
      if p.1 % 2 = 1 then
        ⟨2 * (g - 1) + p.1 / 2, by omega⟩
      else
        ⟨2 * (g - 1) + (p.1 / 2 + (g - 1) - 1) % (g - 1), by
          have hlt : (p.1 / 2 + (g - 1) - 1) % (g - 1) < g - 1 := Nat.mod_lt _ (by omega)
          omega⟩

private def necklaceAdj (g : ℕ) (hg : 2 ≤ g) (k : Fin (3 * g - 3)) :
    (Fin (2 * g - 2) × Fin 3) × (Fin (2 * g - 2) × Fin 3) :=
  if h1 : k.1 < g - 1 then
    ((⟨2 * k.1, by omega⟩, ⟨0, by omega⟩),
     (⟨2 * k.1 + 1, by omega⟩, ⟨0, by omega⟩))
  else if h2 : k.1 < 2 * (g - 1) then
    let r := k.1 - (g - 1)
    ((⟨2 * r, by omega⟩, ⟨1, by omega⟩),
     (⟨2 * r + 1, by omega⟩, ⟨1, by omega⟩))
  else
    let r := k.1 - 2 * (g - 1)
    have hmod : (r + 1) % (g - 1) < g - 1 := Nat.mod_lt _ (by omega)
    ((⟨2 * r + 1, by omega⟩, ⟨2, by omega⟩),
     (⟨2 * ((r + 1) % (g - 1)), by omega⟩, ⟨2, by omega⟩))

private def standardPantsDecomp (g : ℕ) (hg : 2 ≤ g) : PantsDecomp g where
  cuff := necklaceCuff g hg
  adj := necklaceAdj g hg
  adj_ne := by
    intro k
    unfold necklaceAdj
    split_ifs with h1 h2
    · intro h
      have hv := congrArg (fun x => x.1.1) h
      dsimp at hv
      omega
    · intro h
      have hv := congrArg (fun x => x.1.1) h
      dsimp at hv
      omega
    · intro h
      have hv := congrArg (fun x => x.1.1) h
      dsimp at hv
      omega
  adj_cuff_fst := by
    intro k
    unfold necklaceAdj
    split_ifs with h1 h2
    · ext; simp [necklaceCuff]
    · ext; simp [necklaceCuff]; omega
    · ext; simp [necklaceCuff]; omega
  adj_cuff_snd := by
    intro k
    unfold necklaceAdj
    split_ifs with h1 h2
    · ext; simp [necklaceCuff]; omega
    · ext; simp [necklaceCuff]; omega
    · ext
      simp [necklaceCuff]
      rw [mod_pred_succ (g - 1) (k.1 - 2 * (g - 1)) (by omega) (by omega)]
      omega
  cuff_mem_adj := by
    intro p i
    rcases i with ⟨iv, hiv⟩
    have hiv_cases : iv = 0 ∨ iv = 1 ∨ iv = 2 := by omega
    rcases hiv_cases with rfl | rfl | rfl
    · have h0 : (⟨0, hiv⟩ : Fin 3) = 0 := rfl
      rw [h0]
      have hc : (necklaceCuff g hg p 0).1 = p.1 / 2 := rfl
      have hlt : (necklaceCuff g hg p 0).1 < g - 1 := by rw [hc]; omega
      unfold necklaceAdj
      rw [dif_pos hlt]
      by_cases hp : p.1 % 2 = 0
      · left
        refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
        dsimp
        rw [hc]
        omega
      · right
        refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
        dsimp
        rw [hc]
        omega
    · have h1 : (⟨1, hiv⟩ : Fin 3) = 1 := rfl
      rw [h1]
      have hc : (necklaceCuff g hg p 1).1 = (g - 1) + p.1 / 2 := rfl
      have hn1 : ¬ (necklaceCuff g hg p 1).1 < g - 1 := by rw [hc]; omega
      have hlt2 : (necklaceCuff g hg p 1).1 < 2 * (g - 1) := by rw [hc]; omega
      unfold necklaceAdj
      rw [dif_neg hn1, dif_pos hlt2]
      by_cases hp : p.1 % 2 = 0
      · left
        refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
        dsimp
        rw [hc]
        omega
      · right
        refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
        dsimp
        rw [hc]
        omega
    · have h2 : (⟨2, hiv⟩ : Fin 3) = 2 := rfl
      rw [h2]
      by_cases hp : p.1 % 2 = 1
      · have hc : (necklaceCuff g hg p 2).1 = 2 * (g - 1) + p.1 / 2 := by
          simp [necklaceCuff, hp]
        have hn1 : ¬ (necklaceCuff g hg p 2).1 < g - 1 := by rw [hc]; omega
        have hn2 : ¬ (necklaceCuff g hg p 2).1 < 2 * (g - 1) := by rw [hc]; omega
        unfold necklaceAdj
        rw [dif_neg hn1, dif_neg hn2]
        left
        refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
        dsimp
        rw [hc]
        omega
      · have hc : (necklaceCuff g hg p 2).1 =
            2 * (g - 1) + (p.1 / 2 + (g - 1) - 1) % (g - 1) := by
          simp [necklaceCuff, hp]
        have hn1 : ¬ (necklaceCuff g hg p 2).1 < g - 1 := by rw [hc]; omega
        have hn2 : ¬ (necklaceCuff g hg p 2).1 < 2 * (g - 1) := by rw [hc]; omega
        unfold necklaceAdj
        rw [dif_neg hn1, dif_neg hn2]
        right
        refine Prod.ext (Fin.ext ?_) (Fin.ext rfl)
        dsimp
        rw [hc]
        have hsub : 2 * (g - 1) + (p.1 / 2 + (g - 1) - 1) % (g - 1) - 2 * (g - 1) =
            (p.1 / 2 + (g - 1) - 1) % (g - 1) := by omega
        rw [hsub, mod_succ_pred (g - 1) (p.1 / 2) (by omega) (by omega)]
        omega

/-! ### Part 2: Injectivity of the `9g - 9` geometric intersection map -/

private lemma dualCoeff_pos {g : ℕ} (P : PantsDecomp g) (k : Fin (3 * g - 3)) :
    0 < dualCoeff P k := by
  unfold dualCoeff
  split_ifs <;> omega

private lemma dtIntersect_pants {g : ℕ} (P : PantsDecomp g) (x : DTCurve P)
    (k : Fin (3 * g - 3)) :
    dtIntersect P x ⟨3 * k.1, by omega⟩ = x.m k := by
  unfold dtIntersect
  have hmod : (3 * k.1) % 3 = 0 := by omega
  have hdiv : (3 * k.1) / 3 = k.1 := by omega
  dsimp only
  rw [hmod]
  have hk : (⟨(3 * k.1) / 3, by omega⟩ : Fin (3 * g - 3)) = k := Fin.ext hdiv
  rw [hk]
  rfl

private lemma dtIntersect_alpha {g : ℕ} (P : PantsDecomp g) (x : DTCurve P)
    (k : Fin (3 * g - 3)) :
    dtIntersect P x ⟨3 * k.1 + 1, by omega⟩ =
      dualCoeff P k * (x.t k).natAbs + returnOffset P x.m k := by
  unfold dtIntersect
  have hmod : (3 * k.1 + 1) % 3 = 1 := by omega
  have hdiv : (3 * k.1 + 1) / 3 = k.1 := by omega
  dsimp only
  rw [hmod]
  have hk : (⟨(3 * k.1 + 1) / 3, by omega⟩ : Fin (3 * g - 3)) = k := Fin.ext hdiv
  rw [hk]
  rfl

private lemma dtIntersect_beta {g : ℕ} (P : PantsDecomp g) (x : DTCurve P)
    (k : Fin (3 * g - 3)) :
    dtIntersect P x ⟨3 * k.1 + 2, by omega⟩ =
      dualCoeff P k * (x.t k - (x.m k : ℤ)).natAbs + returnOffset P x.m k := by
  unfold dtIntersect
  have hmod : (3 * k.1 + 2) % 3 = 2 := by omega
  have hdiv : (3 * k.1 + 2) / 3 = k.1 := by omega
  dsimp only
  rw [hmod]
  have hk : (⟨(3 * k.1 + 2) / 3, by omega⟩ : Fin (3 * g - 3)) = k := Fin.ext hdiv
  rw [hk]
  rfl

private lemma recover_twist (m : ℕ) (t₁ t₂ : ℤ)
    (hnn₁ : m = 0 → 0 ≤ t₁) (hnn₂ : m = 0 → 0 ≤ t₂)
    (h1 : t₁.natAbs = t₂.natAbs)
    (h2 : (t₁ - (m : ℤ)).natAbs = (t₂ - (m : ℤ)).natAbs) :
    t₁ = t₂ := by
  by_cases hm0 : m = 0
  · have h01 := hnn₁ hm0
    have h02 := hnn₂ hm0
    omega
  · have hsq1 : t₁ * t₁ = t₂ * t₂ := by
      have h := congrArg (fun n : ℕ => (n : ℤ) * (n : ℤ)) h1
      simpa [Int.natAbs_mul_self] using h
    have hsq2 : (t₁ - (m : ℤ)) * (t₁ - (m : ℤ)) = (t₂ - (m : ℤ)) * (t₂ - (m : ℤ)) := by
      have h := congrArg (fun n : ℕ => (n : ℤ) * (n : ℤ)) h2
      simpa [Int.natAbs_mul_self] using h
    have hlin : (2 * (m : ℤ)) * (t₁ - t₂) = 0 := by
      have hdiff :
          t₁ * t₁ - (t₁ - (m : ℤ)) * (t₁ - (m : ℤ)) =
            t₂ * t₂ - (t₂ - (m : ℤ)) * (t₂ - (m : ℤ)) := by
        rw [hsq1, hsq2]
      have hl :
          (2 * (m : ℤ)) * (t₁ - t₂) =
            (t₁ * t₁ - (t₁ - (m : ℤ)) * (t₁ - (m : ℤ))) -
              (t₂ * t₂ - (t₂ - (m : ℤ)) * (t₂ - (m : ℤ))) := by
        ring
      rw [hl, hdiff, sub_self]
    rcases mul_eq_zero.mp hlin with h2m | hsub
    · omega
    · exact sub_eq_zero.mp hsub

private theorem dtIntersect_injective (g : ℕ) (_hg : 2 ≤ g) (P : PantsDecomp g) :
    Function.Injective (fun x : DTCurve P => fun idx : Fin (9 * g - 9) =>
      dtIntersect P x idx) := by
  intro x y hxy
  have hm : x.m = y.m := by
    funext k
    have h := congrFun hxy ⟨3 * k.1, by omega⟩
    dsimp only at h
    simpa only [dtIntersect_pants] using h
  have ht : x.t = y.t := by
    funext k
    have hα := congrFun hxy ⟨3 * k.1 + 1, by omega⟩
    have hβ := congrFun hxy ⟨3 * k.1 + 2, by omega⟩
    dsimp only at hα hβ
    rw [dtIntersect_alpha, dtIntersect_alpha, hm] at hα
    rw [dtIntersect_beta, dtIntersect_beta, hm] at hβ
    have hc : 0 < dualCoeff P k := dualCoeff_pos P k
    have habs1 : (x.t k).natAbs = (y.t k).natAbs :=
      Nat.eq_of_mul_eq_mul_left hc (Nat.add_right_cancel hα)
    have habs2 : (x.t k - (y.m k : ℤ)).natAbs = (y.t k - (y.m k : ℤ)).natAbs :=
      Nat.eq_of_mul_eq_mul_left hc (Nat.add_right_cancel hβ)
    exact recover_twist (y.m k) (x.t k) (y.t k)
      (fun h0 => x.twist_nonneg k (by rw [hm]; exact h0))
      (y.twist_nonneg k) habs1 habs2
  cases x
  cases y
  simp only at hm ht
  subst hm
  subst ht
  rfl

/-! ### Part 3: Dehn-twist equivariance -/

private theorem dtIntersect_dehnTwist (g : ℕ) (_hg : 2 ≤ g) (P : PantsDecomp g)
    (x : DTCurve P) (k : Fin (3 * g - 3)) :
    dtIntersect P x ⟨3 * k.1 + 2, by omega⟩ =
      dtIntersect P (dehnTwistInv P k x) ⟨3 * k.1 + 1, by omega⟩ ∧
    ∀ j : Fin (3 * g - 3),
      dtIntersect P (dehnTwist P k x) ⟨3 * j.1, by omega⟩ =
        dtIntersect P x ⟨3 * j.1, by omega⟩ := by
  refine ⟨?_, ?_⟩
  · rw [dtIntersect_beta, dtIntersect_alpha]
    simp [dehnTwistInv]
  · intro j
    rw [dtIntersect_pants, dtIntersect_pants]
    rfl

/-! ### Part 4: Non-injectivity of `3g - 3` and `6g - 6` subfamilies -/

private def constCurve {g : ℕ} (P : PantsDecomp g) (t₀ : ℤ) : DTCurve P where
  m := fun _ => 2
  t := fun _ => t₀
  twist_nonneg := fun _ h => by omega
  pants_even := fun _ => ⟨3, rfl⟩

private theorem subfamilies_not_injective (g : ℕ) (hg : 2 ≤ g) (P : PantsDecomp g) :
    ¬ Function.Injective (fun x : DTCurve P => fun k : Fin (3 * g - 3) =>
        dtIntersect P x ⟨3 * k.1, by omega⟩) ∧
    ¬ Function.Injective (fun x : DTCurve P => fun idx : Fin (6 * g - 6) =>
        dtIntersect P x ⟨3 * (idx.1 / 2) + idx.1 % 2, by omega⟩) := by
  let x₁ : DTCurve P := constCurve P 1
  let x₂ : DTCurve P := constCurve P (-1)
  have hne : x₁ ≠ x₂ := by
    intro h
    have ht := congrArg (fun c : DTCurve P => c.t ⟨0, by omega⟩) h
    dsimp [x₁, x₂, constCurve] at ht
    omega
  refine ⟨?_, ?_⟩
  · intro hinj
    apply hne
    apply hinj
    funext k
    dsimp only
    rw [dtIntersect_pants, dtIntersect_pants]
    rfl
  · intro hinj
    apply hne
    apply hinj
    funext idx
    dsimp only
    by_cases hmod : idx.1 % 2 = 0
    · have hidx :
          (⟨3 * (idx.1 / 2) + idx.1 % 2, by omega⟩ : Fin (9 * g - 9)) =
            ⟨3 * (⟨idx.1 / 2, by omega⟩ : Fin (3 * g - 3)).1, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx, dtIntersect_pants, dtIntersect_pants]
      rfl
    · have hmod1 : idx.1 % 2 = 1 := by omega
      have hidx :
          (⟨3 * (idx.1 / 2) + idx.1 % 2, by omega⟩ : Fin (9 * g - 9)) =
            ⟨3 * (⟨idx.1 / 2, by omega⟩ : Fin (3 * g - 3)).1 + 1, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx, dtIntersect_alpha, dtIntersect_alpha]
      rfl

end OMA.P_mo_327313

theorem OMA.solution : type_of% @OMA.S_mo_327313.main :=
  ⟨fun g hg => ⟨OMA.P_mo_327313.standardPantsDecomp g hg⟩,
   OMA.P_mo_327313.dtIntersect_injective,
   OMA.P_mo_327313.dtIntersect_dehnTwist,
   OMA.P_mo_327313.subfamilies_not_injective⟩
