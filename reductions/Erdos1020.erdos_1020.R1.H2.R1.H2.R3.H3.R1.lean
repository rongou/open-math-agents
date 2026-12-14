import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3
import Mathlib

/-!
# All-Rank `(KS_{r, s})` Reduction (`Theorem 2_s` + Unconditional `Theorem 1` + `(KS_{5, 2})` Split)

Pure-kernel Lean 4 reduction on the Kleitman-point branch `H3` of the Ladder Theorem (`R3`),
combining:
- **`Theorem 2_s` (`∀ r ≥ 2, s ≥ 1`):** Kruskal–Katona eliminates every shifted family with
  `|M| ≥ C((s + 1)(r - 1), r)`,
- **Unconditional `Theorem 1` (`∀ r ≥ 2, s = 2`):** Erdős–Ko–Rado eliminates every shifted
  family with `ν(F - {0}) ≤ 1`.

Splits `H3` into three strictly sharper subgoals:
- `H1`: `(KS_{5, 2})` (`r = 5, s = 2`),
- `H2`: `(KS_{r, 2})` for `r ≥ 6` restricted to `ν(F - {0}) = 2` and `|M| < C(3(r - 1), r)`,
- `H3`: `(KS_{r, s})` for `r ≥ 5, s ≥ 3` restricted to `|M| < C((s + 1)(r - 1), r)`.
-/

namespace KSSupport

open Finset Nat
open scoped FinsetFamily

private def IsShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ E ∈ F, ∀ i j : Fin n, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F

private def starCard (N k s : ℕ) : ℕ :=
  N.choose k - (N - s).choose k

@[simp] private lemma starCard_zero (N k : ℕ) : starCard N k 0 = 0 := by
  simp [starCard]

private lemma starCard_succ_s {N k s : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) :
    starCard N k (s + 1) = (N - 1).choose (k - 1) + starCard (N - 1) k s := by
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold starCard
  have h1 : (N' + 1).choose (k' + 1) = N'.choose k' + N'.choose (k' + 1) :=
    Nat.choose_succ_succ N' k'
  have h2 : N' + 1 - (s + 1) = N' - s := by omega
  have h3 : (N' - s).choose (k' + 1) ≤ N'.choose (k' + 1) := Nat.choose_le_choose _ (by omega)
  simp only [Nat.add_sub_cancel]
  rw [h1, h2]
  omega

private def embFin {n m : Nat} (h : n ≤ m) : Fin n ↪ Fin m :=
  ⟨fun i => ⟨i.val, by omega⟩, fun _ _ heq => Fin.ext (by simpa using congrArg Fin.val heq)⟩

private lemma top_notMem_map_embFin {n m : Nat} (h : n < m) (A : Finset (Fin n)) :
    (⟨n, h⟩ : Fin m) ∉ A.map (embFin (by omega)) := by
  simp only [Finset.mem_map, not_exists, not_and]
  intro i _ hi
  have : i.val = n := congrArg Fin.val hi
  have := i.isLt; omega

private lemma shift_replace_local {n : ℕ} {F : Finset (Finset (Fin n))} (hsh : IsShifted F)
    {E : Finset (Fin n)} (hE : E ∈ F) {x y : Fin n} (hxy : x < y) (hx : x ∉ E) (hy : y ∈ E) :
    insert x (E.erase y) ∈ F := by
  have hmem := hsh E hE x y hxy hx hy
  convert hmem using 1
  ext z
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_singleton]
  have hne : x ≠ y := hxy.ne
  constructor
  · rintro (rfl | ⟨hzy, hzE⟩)
    · exact ⟨Or.inr rfl, hne⟩
    · exact ⟨Or.inl hzE, hzy⟩
  · rintro ⟨hzE | rfl, hzy⟩
    · exact Or.inr ⟨hzy, hzE⟩
    · exact Or.inl rfl

/- ### 2. `Theorem 2_s`: Large Missing Set (`|M| ≥ C((s + 1)(r - 1), r)`) for ALL `r ≥ 2, s ≥ 1` -/

/-- **`Theorem 2_s` (`ks_large_missing_all_rs`):** For EVERY `r ≥ 2, s ≥ 1` and every shifted
`r`-uniform family `F` on `Fin ((s + 1) * r)` with no `(s + 1)`-matching:
if `|M| ≥ C((s + 1)(r - 1), r)`, then `(KS_{r, s})` holds for `F`!
Proved via shadow disjointness `L ∩ ∂ M = ∅` and Kruskal–Katona (`kruskal_katona_lovasz_form`). -/
theorem ks_large_missing_all_rs {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s)
    (F : Finset (Finset (Fin ((s + 1) * r))))
    (hFr : (F : Set (Finset (Fin ((s + 1) * r)))).Sized r)
    (hFsh : IsShifted F)
    (hM_large :
      let last : Fin ((s + 1) * r) := ⟨(s + 1) * r - 1, by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩
      let F0 := F.filter (fun E => last ∉ E)
      let M := ((s + 1) * r - 1).choose r - #F0
      ((s + 1) * (r - 1)).choose r ≤ M) :
    let last : Fin ((s + 1) * r) := ⟨(s + 1) * r - 1, by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let M := ((s + 1) * r - 1).choose r - #F0
    ((s + 1) * (r - 1)).choose r * #F1 ≤ M * starCard ((s + 1) * r - 1) (r - 1) s := by
  have hn_pos : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega)
  set nB := (s + 1) * r - 1
  have hnB_lt : nB < (s + 1) * r := by omega
  set last : Fin ((s + 1) * r) := ⟨nB, hnB_lt⟩
  set F0 := F.filter (fun E => last ∉ E)
  set F1 := F.filter (fun E => last ∈ E)
  set M := nB.choose r - #F0
  -- Base link `L_B` and base missing set `M_B` inside `Finset (Fin nB)`.
  set L_B : Finset (Finset (Fin nB)) :=
    ((Finset.univ : Finset (Fin nB)).powersetCard (r - 1)).filter fun S =>
      insert last (S.map (embFin (by omega))) ∈ F
  set M_B : Finset (Finset (Fin nB)) :=
    ((Finset.univ : Finset (Fin nB)).powersetCard r).filter fun A =>
      A.map (embFin (by omega)) ∉ F
  have hL_card : #L_B = #F1 := by
    refine Finset.card_bij (fun S _ => insert last (S.map (embFin (by omega)))) ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_filter] at hS ⊢; exact ⟨hS.2, Finset.mem_insert_self _ _⟩
    · intro S1 _ S2 _ heq
      have h1 : S1.map (embFin (show nB ≤ (s + 1) * r by omega)) =
          S2.map (embFin (show nB ≤ (s + 1) * r by omega)) := by
        have h := congrArg (fun T => T.erase last) heq
        rwa [Finset.erase_insert (top_notMem_map_embFin hnB_lt S1),
             Finset.erase_insert (top_notMem_map_embFin hnB_lt S2)] at h
      exact Finset.map_injective (embFin (show nB ≤ (s + 1) * r by omega)) h1
    · intro E hE
      rw [Finset.mem_filter] at hE
      let S : Finset (Fin nB) := Finset.univ.filter fun i => embFin (by omega) i ∈ E
      have hmap : insert last (S.map (embFin (by omega))) = E := by
        ext z
        simp only [Finset.mem_insert, Finset.mem_map, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩); exact hE.2; exact hi
        · intro hz
          by_cases hzl : z = last
          · exact Or.inl hzl
          · right
            have hzlt : z.val < nB := by
              have := z.isLt; have : z.val ≠ nB := fun h => hzl (Fin.ext h); omega
            exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩
      have hSc : #S = r - 1 := by
        have hEc := hFr hE.1
        rw [← hmap, Finset.card_insert_of_notMem (top_notMem_map_embFin hnB_lt S), Finset.card_map] at hEc
        omega
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩,
        hmap.symm ▸ hE.1⟩, hmap⟩
  have hM_card : #M_B = M := by
    set U := (Finset.univ : Finset (Fin nB)).powersetCard r
    set U_in := U.filter fun A => A.map (embFin (by omega)) ∈ F
    have hpart : #U_in + #M_B = #U := Finset.card_filter_add_card_filter_not _
    have hU : #U = nB.choose r := by simp [U]
    have hUin : #U_in = #F0 := by
      refine Finset.card_bij (fun A _ => A.map (embFin (by omega))) ?_ ?_ ?_
      · intro A hA; rw [Finset.mem_filter] at hA ⊢; exact ⟨hA.2, top_notMem_map_embFin hnB_lt A⟩
      · intro A1 _ A2 _ h; exact Finset.map_injective (embFin (by omega)) h
      · intro E hE
        rw [Finset.mem_filter] at hE
        let A : Finset (Fin nB) := Finset.univ.filter fun i => embFin (by omega) i ∈ E
        have hmap : A.map (embFin (by omega)) = E := by
          ext z
          simp only [Finset.mem_map, A, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hz
            have hzl : z ≠ last := fun h => hE.2 (h ▸ hz)
            have hzlt : z.val < nB := by
              have := z.isLt; have : z.val ≠ nB := fun h => hzl (Fin.ext h); omega
            exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩
        have hAc : #A = r := by have hEc := hFr hE.1; rw [← hmap, Finset.card_map] at hEc; exact hEc
        exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAc⟩,
          hmap.symm ▸ hE.1⟩, hmap⟩
    omega
  -- Shadow disjointness: `L_B ∩ ∂ M_B = ∅`!
  have hdisj : Disjoint L_B (∂ M_B) := by
    rw [Finset.disjoint_left]
    intro e heL heSh
    rw [Finset.mem_shadow_iff] at heSh
    obtain ⟨A, hAM, u, huA, hAe⟩ := heSh
    have hu_not_e : u ∉ e := by rw [← hAe]; exact Finset.notMem_erase u A
    have hA_eq : insert u e = A := by rw [← hAe, Finset.insert_erase huA]
    have heF : insert last (e.map (embFin (by omega))) ∈ F := (Finset.mem_filter.mp heL).2
    have hA_notF : A.map (embFin (by omega)) ∉ F := (Finset.mem_filter.mp hAM).2
    set uTop : Fin ((s + 1) * r) := embFin (by omega) u
    have hu_lt : uTop < last := u.isLt
    have hu_not_ins : uTop ∉ insert last (e.map (embFin (by omega))) := by
      simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
      refine ⟨hu_lt.ne, fun i hi heq => hu_not_e ((embFin (by omega)).injective heq ▸ hi)⟩
    have hsh := shift_replace_local hFsh heF hu_lt hu_not_ins (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert (top_notMem_map_embFin hnB_lt e)] at hsh
    have hmap_ins : insert uTop (e.map (embFin (by omega))) = A.map (embFin (by omega)) := by
      rw [← hA_eq, Finset.map_insert]
    exact hA_notF (hmap_ins ▸ hsh)
  -- Kruskal–Katona (`kruskal_katona_lovasz_form` with `i = 1`, `k = (s + 1) * (r - 1)`):
  have hM_sized : (M_B : Set (Finset (Fin nB))).Sized r := fun A hA =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
  have hk_ge_r : r ≤ (s + 1) * (r - 1) := by
    have : 2 * (r - 1) ≤ (s + 1) * (r - 1) := Nat.mul_le_mul_right (r - 1) (by omega)
    omega
  have hk_le_nB : (s + 1) * (r - 1) ≤ nB := by
    have : (s + 1) * r = (s + 1) * (r - 1) + (s + 1) := by
      rw [← mul_add_one, show r - 1 + 1 = r by omega]
    omega
  have hKK : ((s + 1) * (r - 1)).choose (r - 1) ≤ #(∂ M_B) := by
    have h := Finset.kruskal_katona_lovasz_form (n := nB) (r := r) (i := 1)
      (k := (s + 1) * (r - 1)) (𝒜 := M_B) (by omega) hk_ge_r hk_le_nB hM_sized (by rw [hM_card]; exact hM_large)
    simpa using h
  -- Both `L_B` and `∂ M_B` lie in `powersetCard (r - 1) univ` (size `C(nB, r - 1)`).
  have hunion_sub : L_B ∪ ∂ M_B ⊆ (Finset.univ : Finset (Fin nB)).powersetCard (r - 1) := by
    refine Finset.union_subset (fun e he => (Finset.mem_filter.mp he).1) ?_
    intro e he
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.mem_shadow_iff] at he
    obtain ⟨A, hAM, u, huA, rfl⟩ := he
    rw [Finset.card_erase_of_mem huA, hM_sized hAM]
  have hsum_le : #L_B + #(∂ M_B) ≤ nB.choose (r - 1) := by
    calc #L_B + #(∂ M_B) = #(L_B ∪ ∂ M_B) := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ #((Finset.univ : Finset (Fin nB)).powersetCard (r - 1)) := Finset.card_le_card hunion_sub
      _ = nB.choose (r - 1) := by simp
  have hnB_sub_s : nB - s = (s + 1) * (r - 1) := by
    have : (s + 1) * r = (s + 1) * (r - 1) + (s + 1) := by
      rw [← mul_add_one, show r - 1 + 1 = r by omega]
    omega
  have hF1_le_star : #F1 ≤ starCard nB (r - 1) s := by
    unfold starCard
    rw [hnB_sub_s]
    omega
  exact Nat.mul_le_mul hM_large hF1_le_star

/- ### 3. `Theorem 1_s` (Conditional, `∀ r ≥ 2, s ≥ 2`) & Unconditional `Theorem 1` (`∀ r ≥ 2, s = 2`) -/

/-- Exact pure-`Nat` proof that `c(r, s) ≥ 1`, i.e., `Star_{r-1}((s+1)r - 1, s) ≤ C((s+1)(r-1), r)`
for EVERY `r ≥ 2` and EVERY `s ≥ 1`! -/
lemma starCard_le_choose_missing {r s : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) :
    starCard ((s + 1) * r - 1) (r - 1) s ≤ ((s + 1) * (r - 1)).choose r := by
  set k := r - 1
  have hk : 1 ≤ k := by omega
  have hr_eq : k + 1 = r := by omega
  set B := (s + 1) * k + 1
  set A := (s + 1) * k + s
  have hN_eq : (s + 1) * r - 1 = A := by
    have : (s + 1) * r = (s + 1) * k + (s + 1) := by rw [← hr_eq]; ring
    omega
  have hN_sub_s : A - s = (s + 1) * k := by omega
  -- Rewrite via Pascal: `Star_k(A, s) ≤ C(A - s, k + 1) ↔ C(A, k) ≤ C(B, k + 1)`.
  have hpascal : (B - 1).choose k + (B - 1).choose (k + 1) = B.choose (k + 1) := by
    have h := Nat.choose_succ_succ (B - 1) k
    have hBs : (B - 1).succ = B := by omega
    rw [hBs] at h
    exact h.symm
  have hB1 : B - 1 = (s + 1) * k := by omega
  rw [hB1] at hpascal
  -- Inductive bound: `∀ m ≤ s - 1, (s + 1 - m) * C(B + m, k) ≤ (s + 1) * C(B, k)`.
  have hstep : ∀ m : ℕ, m ≤ s - 1 → (s + 1 - m) * (B + m).choose k ≤ (s + 1) * B.choose k := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ihm := ih (by omega)
      -- Pascal absorption: `(B + m + 1).choose k * (B + m + 1 - k) = (B + m).choose k * (B + m + 1)`.
      have habs : (B + (m + 1)).choose k * (B + (m + 1) - k) = (B + m).choose k * (B + (m + 1)) := by
        have hle : k ≤ B + m := by
          have : 2 * k ≤ (s + 1) * k := Nat.mul_le_mul_right k (by omega)
          omega
        have hp : (B + (m + 1)).choose k = (B + m).choose (k - 1) + (B + m).choose k := by
          have h := Nat.choose_succ_succ (B + m) (k - 1)
          rw [show (B + m).succ = B + (m + 1) by omega, show (k - 1).succ = k by omega] at h
          exact h
        have hr1 : (B + m).choose k * k = (B + m).choose (k - 1) * (B + (m + 1) - k) := by
          have h := Nat.choose_succ_right_eq (B + m) (k - 1)
          rw [show k - 1 + 1 = k by omega, show B + m - (k - 1) = B + (m + 1) - k by omega] at h
          exact h
        calc (B + (m + 1)).choose k * (B + (m + 1) - k)
            = ((B + m).choose (k - 1) + (B + m).choose k) * (B + (m + 1) - k) := by rw [hp]
          _ = (B + m).choose (k - 1) * (B + (m + 1) - k) + (B + m).choose k * (B + (m + 1) - k) := by ring
          _ = (B + m).choose k * k + (B + m).choose k * (B + (m + 1) - k) := by rw [hr1]
          _ = (B + m).choose k * (k + (B + (m + 1) - k)) := by ring
          _ = (B + m).choose k * (B + (m + 1)) := by rw [show k + (B + (m + 1) - k) = B + (m + 1) by omega]
      have hpos : 0 < B + (m + 1) - k := by
        have : 2 * k ≤ (s + 1) * k := Nat.mul_le_mul_right k (by omega)
        omega
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      have hquad : (s + 1 - (m + 1)) * (B + (m + 1)) ≤ (s + 1 - m) * (B + (m + 1) - k) := by
        have h1 : B + (m + 1) - k = s * k + m + 2 := by
          have : (s + 1) * k = s * k + k := by ring
          dsimp only [B]; omega
        have h2 : B + (m + 1) = (s + 1) * k + m + 2 := by dsimp only [B]; omega
        rw [h1, h2]
        zify [(by omega : m ≤ s + 1), (by omega : m + 1 ≤ s + 1)]
        have hdiff : ((s : ℤ) + 1 - m) * (s * k + m + 2) - (s + 1 - (m + 1)) * ((s + 1) * k + m + 2) =
            (m : ℤ) * k + m + 2 := by ring
        nlinarith
      calc (s + 1 - (m + 1)) * (B + (m + 1)).choose k * (B + (m + 1) - k)
          = (s + 1 - (m + 1)) * ((B + (m + 1)).choose k * (B + (m + 1) - k)) := by ring
        _ = (s + 1 - (m + 1)) * ((B + m).choose k * (B + (m + 1))) := by rw [habs]
        _ = (B + m).choose k * ((s + 1 - (m + 1)) * (B + (m + 1))) := by ring
        _ ≤ (B + m).choose k * ((s + 1 - m) * (B + (m + 1) - k)) := Nat.mul_le_mul_left _ hquad
        _ = ((s + 1 - m) * (B + m).choose k) * (B + (m + 1) - k) := by ring
        _ ≤ ((s + 1) * B.choose k) * (B + (m + 1) - k) := Nat.mul_le_mul_right _ ihm
  have h2A : 2 * A.choose k ≤ (s + 1) * B.choose k := by
    have h := hstep (s - 1) (le_refl _)
    have h1 : s + 1 - (s - 1) = 2 := by omega
    have h2 : B + (s - 1) = A := by dsimp only [B, A]; omega
    rwa [h1, h2] at h
  have hBk1 : B.choose (k + 1) * (k + 1) = B.choose k * (s * k + 1) := by
    have h := Nat.choose_succ_right_eq B k
    have hsub : B - k = s * k + 1 := by
      have : (s + 1) * k = s * k + k := by ring
      dsimp only [B]; omega
    rw [hsub] at h
    exact h
  have hAB : A.choose k ≤ B.choose (k + 1) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2 * (k + 1) by omega)
    have hsk : (s + 1) * (k + 1) ≤ 2 * (s * k + 1) := by
      zify
      nlinarith
    calc 2 * (k + 1) * A.choose k
        = (k + 1) * (2 * A.choose k) := by ring
      _ ≤ (k + 1) * ((s + 1) * B.choose k) := Nat.mul_le_mul_left _ h2A
      _ = ((s + 1) * (k + 1)) * B.choose k := by ring
      _ ≤ (2 * (s * k + 1)) * B.choose k := Nat.mul_le_mul_right _ hsk
      _ = 2 * (B.choose k * (s * k + 1)) := by ring
      _ = 2 * (B.choose (k + 1) * (k + 1)) := by rw [← hBk1]
      _ = 2 * (k + 1) * B.choose (k + 1) := by ring
  unfold starCard
  rw [hN_eq, hN_sub_s, ← hr_eq]
  omega

/-- **`Theorem 1_s` (`ks_of_nu_del_zero_le`, conditional for ALL `r ≥ 2, s ≥ 2`):**
Assume `F` is shifted `r`-uniform on `Fin ((s + 1) * r)` with `¬ F.HasHypergraphMatching (s + 1)`,
and `ν(F - {0}) ≤ s - 1`. Assume the two level-`(s - 1)` star bounds `(H1)` and `(H2)`:
- `(H1)`: every shifted `r`-uniform `G` on `Fin ((s + 1) * r - 1)` with `¬ G.HasHypergraphMatching s`
  satisfies `#G ≤ starCard ((s + 1) * r - 1) r (s - 1)`.
- `(H2)`: every shifted `(r - 1)`-uniform `H` on `Fin ((s + 1) * r - 2)` with `¬ H.HasHypergraphMatching s`
  satisfies `#H ≤ starCard ((s + 1) * r - 2) (r - 1) (s - 1)`.
Then `(KS_{r, s})` holds for `F`! -/
theorem ks_of_nu_del_zero_le {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (F : Finset (Finset (Fin ((s + 1) * r))))
    (hFr : (F : Set (Finset (Fin ((s + 1) * r)))).Sized r)
    (hFsh : IsShifted F)
    (hnu0 : ¬ (F.filter (fun E => (⟨0, by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩ : Fin ((s + 1) * r)) ∉ E)).HasHypergraphMatching s)
    (hH1 : ∀ G : Finset (Finset (Fin ((s + 1) * r - 1))),
      (G : Set (Finset (Fin ((s + 1) * r - 1)))).Sized r → IsShifted G →
      ¬ G.HasHypergraphMatching s → #G ≤ starCard ((s + 1) * r - 1) r (s - 1))
    (hH2 : ∀ H : Finset (Finset (Fin ((s + 1) * r - 2))),
      (H : Set (Finset (Fin ((s + 1) * r - 2)))).Sized (r - 1) → IsShifted H →
      ¬ H.HasHypergraphMatching s → #H ≤ starCard ((s + 1) * r - 2) (r - 1) (s - 1)) :
    let last : Fin ((s + 1) * r) := ⟨(s + 1) * r - 1, by
      have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega); omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let M := ((s + 1) * r - 1).choose r - #F0
    ((s + 1) * (r - 1)).choose r * #F1 ≤ M * starCard ((s + 1) * r - 1) (r - 1) s := by
  have hn_ge : 4 ≤ (s + 1) * r := by
    have : 3 * 2 ≤ (s + 1) * r := Nat.mul_le_mul (by omega) hr
    omega
  let n := (s + 1) * r
  let N := n - 1
  have hN_ge : 3 ≤ N := by omega
  let v0 : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨N, by omega⟩
  have hv0_ne_last : v0 ≠ last := fun h => by have := congrArg Fin.val h; dsimp [v0, last] at this; omega
  let F0 := F.filter (fun E => last ∉ E)
  let F1 := F.filter (fun E => last ∈ E)
  let F_no0 := F.filter (fun E => v0 ∉ E)
  let F0_0 := F0.filter (fun E => v0 ∈ E)
  let F0_no0 := F0.filter (fun E => v0 ∉ E)
  let F1_0 := F1.filter (fun E => v0 ∈ E)
  let F1_no0 := F1.filter (fun E => v0 ∉ E)
  -- Partition counts:
  have hF0_part : #F0_0 + #F0_no0 = #F0 := Finset.card_filter_add_card_filter_not _
  have hF1_part : #F1_0 + #F1_no0 = #F1 := Finset.card_filter_add_card_filter_not _
  have hno0_part : #F0_no0 + #F1_no0 = #F_no0 := by
    have hdisj : Disjoint F0_no0 F1_no0 := by
      rw [Finset.disjoint_left]; intro E h1 h2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    have hunion : F0_no0 ∪ F1_no0 = F_no0 := by
      ext E
      simp only [F0_no0, F1_no0, F0, F1, F_no0, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Step 1: Embed `F_no0` onto `Fin N` via `i ↦ i + 1` and apply `(H1)`.
  let shiftUp : Fin N ↪ Fin n :=
    ⟨fun i => ⟨i.val + 1, by have := i.isLt; omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hshiftUp_val : ∀ i : Fin N, (shiftUp i).val = i.val + 1 := fun _ => rfl
  let preUp : Finset (Fin n) → Finset (Fin N) :=
    fun E => Finset.univ.filter fun i => shiftUp i ∈ E
  let G : Finset (Finset (Fin N)) := F_no0.image preUp
  have hG_map : ∀ E ∈ F_no0, (preUp E).map shiftUp = E := by
    intro E hE
    have h0not : v0 ∉ E := (Finset.mem_filter.mp hE).2
    ext z
    simp only [Finset.mem_map, preUp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hz
      have hz0 : z ≠ v0 := fun h => h0not (h ▸ hz)
      have hzpos : 1 ≤ z.val := by
        have : z.val ≠ 0 := fun h => hz0 (Fin.ext h); omega
      let i : Fin N := ⟨z.val - 1, by have := z.isLt; omega⟩
      have hi_eq : shiftUp i = z := Fin.ext (by rw [hshiftUp_val]; dsimp [i]; omega)
      exact ⟨i, hi_eq.symm ▸ hz, hi_eq⟩
  have hG_card : #G = #F_no0 := Finset.card_image_of_injOn fun A hA B hB h => by
    rw [← hG_map A hA, ← hG_map B hB, h]
  have hG_sized : (G : Set (Finset (Fin N))).Sized r := by
    intro A hA; obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hA
    have hEc := hFr (Finset.mem_filter.mp hE).1
    rw [← hG_map E hE, Finset.card_map] at hEc; exact hEc
  have hG_sh : IsShifted G := by
    intro A hA i j hij hi hj
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hA
    have hEF : E ∈ F := (Finset.mem_filter.mp hE).1
    have h0E : v0 ∉ E := (Finset.mem_filter.mp hE).2
    have hshE := shift_replace_local hFsh hEF (show shiftUp i < shiftUp j from Nat.add_lt_add_right hij 1)
      (by intro h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      (Finset.mem_filter.mp hj).2
    have h0_new : v0 ∉ insert (shiftUp i) (E.erase (shiftUp j)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨fun h => by have := congrArg Fin.val h; rw [hshiftUp_val] at this; dsimp [v0] at this; omega, fun _ => h0E⟩
    have hnew_in : insert (shiftUp i) (E.erase (shiftUp j)) ∈ F_no0 :=
      Finset.mem_filter.mpr ⟨hshE, h0_new⟩
    have hpre_eq : preUp (insert (shiftUp i) (E.erase (shiftUp j))) = (preUp E ∪ {i}) \ {j} := by
      ext k
      simp only [preUp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      have hne : i ≠ j := hij.ne
      constructor
      · rintro (hki | ⟨hkj, hkE⟩)
        · have h1 : k = i := shiftUp.injective hki; exact ⟨Or.inr h1, h1 ▸ hne⟩
        · exact ⟨Or.inl hkE, fun h => hkj (h ▸ rfl)⟩
      · rintro ⟨hkE | rfl, hkj⟩
        · exact Or.inr ⟨fun h => hkj (shiftUp.injective h), hkE⟩
        · exact Or.inl rfl
    exact hpre_eq ▸ Finset.mem_image_of_mem preUp hnew_in
  have hG_nu : ¬ G.HasHypergraphMatching s := by
    rintro ⟨M, hMG, hMc, hMdisj⟩
    apply hnu0
    let f : Finset (Fin N) → Finset (Fin n) := fun A => A.map shiftUp
    refine ⟨M.image f, ?_, ?_, ?_⟩
    · intro X hX; obtain ⟨A, hAM, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp (hMG hAM)
      simpa [f, hG_map E hE] using (Finset.mem_filter.mp hE)
    · rw [Finset.card_image_of_injective _ (Finset.map_injective shiftUp), hMc]
    · rw [Finset.coe_image]; rintro X ⟨A, hA, rfl⟩ Y ⟨B, hB, rfl⟩ hXY
      have hAB : A ≠ B := fun h => hXY (by rw [h])
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz1
      obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hz2
      exact Finset.disjoint_left.mp (hMdisj hA hB hAB) ha (shiftUp.injective hab ▸ hb)
  have hbound1 : #F0_no0 + #F1_no0 ≤ starCard N r (s - 1) := by
    rw [hno0_part, ← hG_card]
    exact hH1 G hG_sized hG_sh hG_nu
  -- Step 2: Embed `F1_no0` (dropping `last`) onto `Fin (N - 1)` via `i ↦ i + 1` and apply `(H2)`.
  let shiftMid : Fin (N - 1) ↪ Fin n :=
    ⟨fun i => ⟨i.val + 1, by have := i.isLt; omega⟩,
     fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have hshiftMid_val : ∀ i : Fin (N - 1), (shiftMid i).val = i.val + 1 := fun _ => rfl
  let preMid : Finset (Fin n) → Finset (Fin (N - 1)) :=
    fun E => Finset.univ.filter fun i => shiftMid i ∈ E
  let H : Finset (Finset (Fin (N - 1))) := F1_no0.image preMid
  have hH_last_not : ∀ A : Finset (Fin (N - 1)), last ∉ A.map shiftMid := by
    intro A h; obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    have := congrArg Fin.val hi; rw [hshiftMid_val] at this; dsimp [last] at this; have := i.isLt; omega
  have hH_map : ∀ E ∈ F1_no0, insert last ((preMid E).map shiftMid) = E := by
    intro E hE
    have hE1 : E ∈ F1 := (Finset.mem_filter.mp hE).1
    have h0not : v0 ∉ E := (Finset.mem_filter.mp hE).2
    have hlastE : last ∈ E := (Finset.mem_filter.mp hE1).2
    ext z
    simp only [Finset.mem_insert, Finset.mem_map, preMid, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩); exact hlastE; exact hi
    · intro hz
      by_cases hzl : z = last
      · exact Or.inl hzl
      · right
        have hz0 : z ≠ v0 := fun h => h0not (h ▸ hz)
        have hzpos : 1 ≤ z.val := by have : z.val ≠ 0 := fun h => hz0 (Fin.ext h); omega
        have hzlt : z.val < N := by
          have := z.isLt; have : z.val ≠ N := fun h => hzl (Fin.ext h); omega
        let i : Fin (N - 1) := ⟨z.val - 1, by omega⟩
        have hi_eq : shiftMid i = z := Fin.ext (by rw [hshiftMid_val]; dsimp [i]; omega)
        exact ⟨i, hi_eq.symm ▸ hz, hi_eq⟩
  have hH_card : #H = #F1_no0 := Finset.card_image_of_injOn fun A hA B hB h => by
    rw [← hH_map A hA, ← hH_map B hB, h]
  have hH_sized : (H : Set (Finset (Fin (N - 1)))).Sized (r - 1) := by
    intro A hA; obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hA
    have hEc := hFr (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).1
    rw [← hH_map E hE, Finset.card_insert_of_notMem (hH_last_not _), Finset.card_map] at hEc
    omega
  have hH_sh : IsShifted H := by
    intro A hA i j hij hi hj
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hA
    have hE1 : E ∈ F1 := (Finset.mem_filter.mp hE).1
    have hEF : E ∈ F := (Finset.mem_filter.mp hE1).1
    have hlastE : last ∈ E := (Finset.mem_filter.mp hE1).2
    have h0E : v0 ∉ E := (Finset.mem_filter.mp hE).2
    have hshE := shift_replace_local hFsh hEF (show shiftMid i < shiftMid j from Nat.add_lt_add_right hij 1)
      (by intro h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      (Finset.mem_filter.mp hj).2
    have hlast_new : last ∈ insert (shiftMid i) (E.erase (shiftMid j)) := by
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hlastE⟩)
      intro h; have := congrArg Fin.val h; rw [hshiftMid_val] at this; dsimp [last] at this; have := j.isLt; omega
    have h0_new : v0 ∉ insert (shiftMid i) (E.erase (shiftMid j)) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨fun h => by have := congrArg Fin.val h; rw [hshiftMid_val] at this; dsimp [v0] at this; omega, fun _ => h0E⟩
    have hnew_in : insert (shiftMid i) (E.erase (shiftMid j)) ∈ F1_no0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hshE, hlast_new⟩, h0_new⟩
    have hpre_eq : preMid (insert (shiftMid i) (E.erase (shiftMid j))) = (preMid E ∪ {i}) \ {j} := by
      ext k
      simp only [preMid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
      have hne : i ≠ j := hij.ne
      constructor
      · rintro (hki | ⟨hkj, hkE⟩)
        · have h1 : k = i := shiftMid.injective hki; exact ⟨Or.inr h1, h1 ▸ hne⟩
        · exact ⟨Or.inl hkE, fun h => hkj (h ▸ rfl)⟩
      · rintro ⟨hkE | rfl, hkj⟩
        · exact Or.inr ⟨fun h => hkj (shiftMid.injective h), hkE⟩
        · exact Or.inl rfl
    exact hpre_eq ▸ Finset.mem_image_of_mem preMid hnew_in
  have hH_nu : ¬ H.HasHypergraphMatching s := by
    rintro ⟨M, hMH, hMc, hMdisj⟩
    obtain ⟨B0, hB0⟩ := Finset.card_pos.mp (by omega : 0 < #M)
    set M' := M.erase B0
    have hM'c : #M' = s - 1 := by rw [Finset.card_erase_of_mem hB0, hMc]
    set used := M.biUnion id
    have hused_c : #used = s * (r - 1) := by
      change #(M.biUnion fun a => a) = s * (r - 1)
      rw [Finset.card_biUnion (fun a ha b hb hab => hMdisj ha hb hab)]
      rw [Finset.sum_const_nat (fun B hB => hH_sized (hMH hB)), hMc]
    have hfree_c : s - 1 ≤ #(Finset.univ \ used) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hused_c]
      have hmul : (s + 1) * r = s * (r - 1) + r + s := by
        have : s * (r - 1) + s = s * r := by
          calc s * (r - 1) + s = s * ((r - 1) + 1) := by ring
            _ = s * r := by rw [show r - 1 + 1 = r by omega]
        have : (s + 1) * r = s * r + r := by ring
        omega
      dsimp only [N, n]; omega
    obtain ⟨R', hR'sub, hR'c⟩ := Finset.exists_subset_card_eq hfree_c
    let eR : {B // B ∈ M'} ≃ {x // x ∈ R'} := Fintype.equivOfCardEq (by simp [hM'c, hR'c])
    classical
    let g : Finset (Fin (N - 1)) → Finset (Fin n) := fun B =>
      if hB : B ∈ M' then insert (shiftMid (eR ⟨B, hB⟩).val) (B.map shiftMid)
      else insert last (B.map shiftMid)
    have hg_mem : ∀ B ∈ M, g B ∈ F_no0 := by
      intro B hB
      obtain ⟨E, hE, hpreE⟩ := Finset.mem_image.mp (hMH hB)
      have hEF : E ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).1
      have hBF : insert last (B.map shiftMid) ∈ F := by rw [← hpreE, hH_map E hE]; exact hEF
      have h0B : v0 ∉ B.map shiftMid := by
        intro h; obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
        have := congrArg Fin.val hi; rw [hshiftMid_val] at this; dsimp [v0] at this; omega
      dsimp only [g]
      by_cases hB' : B ∈ M'
      · rw [dif_pos hB']
        set x := (eR ⟨B, hB'⟩).val
        have hxU : x ∉ used := (Finset.mem_sdiff.mp (hR'sub (eR ⟨B, hB'⟩).property)).2
        have hxB : x ∉ B := fun h => hxU (Finset.mem_biUnion.mpr ⟨B, hB, h⟩)
        have hlt : shiftMid x < last := show (shiftMid x).val < last.val by rw [hshiftMid_val]; dsimp [last]; have := x.isLt; omega
        have hxnot : shiftMid x ∉ insert last (B.map shiftMid) := by
          simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
          exact ⟨hlt.ne, fun i hi heq => hxB (shiftMid.injective heq ▸ hi)⟩
        have hsh := shift_replace_local hFsh hBF hlt hxnot (Finset.mem_insert_self _ _)
        rw [Finset.erase_insert (hH_last_not B)] at hsh
        refine Finset.mem_filter.mpr ⟨hsh, ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => by have := congrArg Fin.val h; rw [hshiftMid_val] at this; dsimp [v0] at this; omega, h0B⟩
      · rw [dif_neg hB']
        refine Finset.mem_filter.mpr ⟨hBF, ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨hv0_ne_last, h0B⟩
    have hg_disj : ∀ B1 ∈ M, ∀ B2 ∈ M, B1 ≠ B2 → Disjoint (g B1) (g B2) := by
      intro B1 hB1 B2 hB2 hne
      have hmap_disj : Disjoint (B1.map shiftMid) (B2.map shiftMid) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz1
        obtain ⟨b, hb, hab⟩ := Finset.mem_map.mp hz2
        exact Finset.disjoint_left.mp (hMdisj hB1 hB2 hne) ha (shiftMid.injective hab ▸ hb)
      have hx_not_B : ∀ (B : Finset (Fin (N - 1))) (hB : B ∈ M') (C : Finset (Fin (N - 1))),
          C ∈ M → shiftMid (eR ⟨B, hB⟩).val ∉ C.map shiftMid := by
        intro B hB C hC hmem
        obtain ⟨i, hi, hi_eq⟩ := Finset.mem_map.mp hmem
        have hxi : (eR ⟨B, hB⟩).val = i := (shiftMid.injective hi_eq).symm
        have hxU : (eR ⟨B, hB⟩).val ∉ used := (Finset.mem_sdiff.mp (hR'sub (eR ⟨B, hB⟩).property)).2
        exact hxU (Finset.mem_biUnion.mpr ⟨C, hC, hxi ▸ hi⟩)
      dsimp only [g]
      by_cases h1 : B1 ∈ M' <;> by_cases h2 : B2 ∈ M'
      · rw [dif_pos h1, dif_pos h2, Finset.disjoint_insert_left]
        refine ⟨?_, Finset.disjoint_insert_right.mpr ⟨hx_not_B B2 h2 B1 hB1, hmap_disj⟩⟩
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun heq => ?_, hx_not_B B1 h1 B2 hB2⟩
        have heq1 : (eR ⟨B1, h1⟩ : {x // x ∈ R'}) = eR ⟨B2, h2⟩ := Subtype.ext (shiftMid.injective heq)
        exact hne (congrArg Subtype.val (eR.injective heq1))
      · rw [dif_pos h1, dif_neg h2, Finset.disjoint_insert_left]
        refine ⟨?_, Finset.disjoint_insert_right.mpr ⟨hH_last_not B1, hmap_disj⟩⟩
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun heq => ?_, hx_not_B B1 h1 B2 hB2⟩
        have := congrArg Fin.val heq; rw [hshiftMid_val] at this; dsimp [last] at this
        have := (eR ⟨B1, h1⟩).val.isLt; omega
      · rw [dif_neg h1, dif_pos h2, Finset.disjoint_insert_left]
        refine ⟨?_, Finset.disjoint_insert_right.mpr ⟨hx_not_B B2 h2 B1 hB1, hmap_disj⟩⟩
        simp only [Finset.mem_insert, not_or]
        refine ⟨fun heq => ?_, hH_last_not B2⟩
        have := congrArg Fin.val heq; rw [hshiftMid_val] at this; dsimp [last] at this
        have := (eR ⟨B2, h2⟩).val.isLt; omega
      · exfalso
        have h1eq : B1 = B0 := by by_contra h; exact h1 (Finset.mem_erase.mpr ⟨h, hB1⟩)
        have h2eq : B2 = B0 := by by_contra h; exact h2 (Finset.mem_erase.mpr ⟨h, hB2⟩)
        exact hne (h1eq.trans h2eq.symm)
    have hg_inj : Set.InjOn g M := by
      intro B1 hB1 B2 hB2 heq
      by_contra hne
      have hd := hg_disj B1 hB1 B2 hB2 hne
      rw [heq, Finset.disjoint_self_iff_empty] at hd
      have hne_g : (g B2).Nonempty := by dsimp only [g]; split_ifs <;> exact Finset.insert_nonempty _ _
      exact hne_g.ne_empty hd
    apply hnu0
    refine ⟨M.image g, ?_, ?_, ?_⟩
    · intro X hX; obtain ⟨B, hBM, rfl⟩ := Finset.mem_image.mp hX; exact hg_mem B hBM
    · rw [Finset.card_image_of_injOn hg_inj, hMc]
    · rw [Finset.coe_image]; rintro X ⟨B1, hB1, rfl⟩ Y ⟨B2, hB2, rfl⟩ hXY
      exact hg_disj B1 hB1 B2 hB2 (fun h => hXY (by rw [h]))
  have hbound2 : #F1_no0 ≤ starCard (N - 1) (r - 1) (s - 1) := by
    rw [← hH_card]
    exact hH2 H hH_sized hH_sh hH_nu
  -- Step 3: Trivial upper bounds on sets through `0`: `#F0_0 ≤ C(N - 1, r - 1)` and `#F1_0 ≤ C(N - 1, r - 2)`.
  have hbound3 : #F0_0 ≤ (N - 1).choose (r - 1) := by
    have hinj : #F0_0 ≤ #((Finset.univ : Finset (Fin (N - 1))).powersetCard (r - 1)) := by
      refine Finset.card_le_card_of_injOn preMid ?_ ?_
      · intro E hE
        have hE0 : E ∈ F0 := (Finset.mem_filter.mp hE).1
        have h0E : v0 ∈ E := (Finset.mem_filter.mp hE).2
        have hlastNot : last ∉ E := (Finset.mem_filter.mp hE0).2
        have hmap : insert v0 ((preMid E).map shiftMid) = E := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_map, preMid, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨i, hi, rfl⟩); exact h0E; exact hi
          · intro hz
            by_cases hz0 : z = v0
            · exact Or.inl hz0
            · right
              have hzl : z ≠ last := fun h => hlastNot (h ▸ hz)
              have hzpos : 1 ≤ z.val := by have : z.val ≠ 0 := fun h => hz0 (Fin.ext h); omega
              have hzlt : z.val < N := by have := z.isLt; have : z.val ≠ N := fun h => hzl (Fin.ext h); omega
              let i : Fin (N - 1) := ⟨z.val - 1, by omega⟩
              have hi_eq : shiftMid i = z := Fin.ext (by rw [hshiftMid_val]; dsimp [i]; omega)
              exact ⟨i, hi_eq.symm ▸ hz, hi_eq⟩
        have hv0_not : v0 ∉ (preMid E).map shiftMid := by
          intro h; obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
          have := congrArg Fin.val hi; rw [hshiftMid_val] at this; dsimp [v0] at this; omega
        have hEc := hFr (Finset.mem_filter.mp hE0).1
        rw [← hmap, Finset.card_insert_of_notMem hv0_not, Finset.card_map] at hEc
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩
      · intro E1 hE1 E2 hE2 hpre
        have h0E1 : v0 ∈ E1 := (Finset.mem_filter.mp hE1).2
        have h0E2 : v0 ∈ E2 := (Finset.mem_filter.mp hE2).2
        have hl1 : last ∉ E1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hE1).1).2
        have hl2 : last ∉ E2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hE2).1).2
        ext z
        by_cases hz0 : z = v0
        · subst hz0; simp [h0E1, h0E2]
        · by_cases hzl : z = last
          · subst hzl; simp [hl1, hl2]
          · have hzpos : 1 ≤ z.val := by have : z.val ≠ 0 := fun h => hz0 (Fin.ext h); omega
            have hzlt : z.val < N := by have := z.isLt; have : z.val ≠ N := fun h => hzl (Fin.ext h); omega
            let k : Fin (N - 1) := ⟨z.val - 1, by omega⟩
            have hk : shiftMid k = z := Fin.ext (by rw [hshiftMid_val]; dsimp [k]; omega)
            have hmem := congrArg (fun S => k ∈ S) hpre
            simp only [preMid, Finset.mem_filter, Finset.mem_univ, true_and, hk] at hmem
            exact iff_of_eq hmem
    simpa using hinj
  have hbound4 : #F1_0 ≤ (N - 1).choose (r - 2) := by
    have hinj : #F1_0 ≤ #((Finset.univ : Finset (Fin (N - 1))).powersetCard (r - 2)) := by
      refine Finset.card_le_card_of_injOn preMid ?_ ?_
      · intro E hE
        have hE1 : E ∈ F1 := (Finset.mem_filter.mp hE).1
        have h0E : v0 ∈ E := (Finset.mem_filter.mp hE).2
        have hlastE : last ∈ E := (Finset.mem_filter.mp hE1).2
        have hmap : insert v0 (insert last ((preMid E).map shiftMid)) = E := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_map, preMid, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (rfl | rfl | ⟨i, hi, rfl⟩); exact h0E; exact hlastE; exact hi
          · intro hz
            by_cases hz0 : z = v0
            · exact Or.inl hz0
            · by_cases hzl : z = last
              · exact Or.inr (Or.inl hzl)
              · right; right
                have hzpos : 1 ≤ z.val := by have : z.val ≠ 0 := fun h => hz0 (Fin.ext h); omega
                have hzlt : z.val < N := by have := z.isLt; have : z.val ≠ N := fun h => hzl (Fin.ext h); omega
                let i : Fin (N - 1) := ⟨z.val - 1, by omega⟩
                have hi_eq : shiftMid i = z := Fin.ext (by rw [hshiftMid_val]; dsimp [i]; omega)
                exact ⟨i, hi_eq.symm ▸ hz, hi_eq⟩
        have hv0_not : v0 ∉ insert last ((preMid E).map shiftMid) := by
          simp only [Finset.mem_insert, Finset.mem_map, not_or, not_exists, not_and]
          exact ⟨hv0_ne_last, fun i _ hi => by have := congrArg Fin.val hi; rw [hshiftMid_val] at this; dsimp [v0] at this; omega⟩
        have hEc := hFr (Finset.mem_filter.mp hE1).1
        rw [← hmap, Finset.card_insert_of_notMem hv0_not,
            Finset.card_insert_of_notMem (hH_last_not _), Finset.card_map] at hEc
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩
      · intro E1 hE1 E2 hE2 hpre
        have h0E1 : v0 ∈ E1 := (Finset.mem_filter.mp hE1).2
        have h0E2 : v0 ∈ E2 := (Finset.mem_filter.mp hE2).2
        have hl1 : last ∈ E1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hE1).1).2
        have hl2 : last ∈ E2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hE2).1).2
        ext z
        by_cases hz0 : z = v0
        · subst hz0; simp [h0E1, h0E2]
        · by_cases hzl : z = last
          · subst hzl; simp [hl1, hl2]
          · have hzpos : 1 ≤ z.val := by have : z.val ≠ 0 := fun h => hz0 (Fin.ext h); omega
            have hzlt : z.val < N := by have := z.isLt; have : z.val ≠ N := fun h => hzl (Fin.ext h); omega
            let k : Fin (N - 1) := ⟨z.val - 1, by omega⟩
            have hk : shiftMid k = z := Fin.ext (by rw [hshiftMid_val]; dsimp [k]; omega)
            have hmem := congrArg (fun S => k ∈ S) hpre
            simp only [preMid, Finset.mem_filter, Finset.mem_univ, true_and, hk] at hmem
            exact iff_of_eq hmem
    simpa using hinj
  -- Step 4: Combine with `C_den ≤ C_num` (`c(r, s) ≥ 1`) and the exact star identity!
  set C_num := ((s + 1) * (r - 1)).choose r
  set C_den := starCard N (r - 1) s
  have hC_le : C_den ≤ C_num := starCard_le_choose_missing hr (by omega)
  have hF0_le_N : #F0 ≤ N.choose r := by
    have hinj : #F0 ≤ #((Finset.univ : Finset (Fin N)).powersetCard r) := by
      refine Finset.card_le_card_of_injOn (fun E => Finset.univ.filter fun i : Fin N => embFin (by omega) i ∈ E) ?_ ?_
      · intro E hE
        have hlastNot : last ∉ E := (Finset.mem_filter.mp hE).2
        set A : Finset (Fin N) := Finset.univ.filter fun i => embFin (by omega) i ∈ E
        have hmap : A.map (embFin (by omega)) = E := by
          ext z; simp only [Finset.mem_map, A, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hz
            have hzl : z ≠ last := fun h => hlastNot (h ▸ hz)
            have hzlt : z.val < N := by have := z.isLt; have : z.val ≠ N := fun h => hzl (Fin.ext h); omega
            exact ⟨⟨z.val, hzlt⟩, hz, Fin.ext rfl⟩
        have hEc := hFr (Finset.mem_filter.mp hE).1
        rw [← hmap, Finset.card_map] at hEc
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hEc⟩
      · intro E1 hE1 E2 hE2 hpre
        have hl1 : last ∉ E1 := (Finset.mem_filter.mp hE1).2
        have hl2 : last ∉ E2 := (Finset.mem_filter.mp hE2).2
        ext z
        by_cases hzl : z = last
        · subst hzl; simp [hl1, hl2]
        · have hzlt : z.val < N := by have := z.isLt; have : z.val ≠ N := fun h => hzl (Fin.ext h); omega
          let k : Fin N := ⟨z.val, hzlt⟩
          have hmem := congrArg (fun S => k ∈ S) hpre
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact iff_of_eq hmem
    simpa using hinj
  set S1 := starCard N r (s - 1)
  set S2 := starCard (N - 1) (r - 1) (s - 1)
  have hs_le_N : s ≤ N := by
    have : (s + 1) * 2 ≤ (s + 1) * r := Nat.mul_le_mul_left (s + 1) hr
    dsimp only [N, n]; omega
  have hN_sub_s : N - s = (s + 1) * (r - 1) := by
    have : (s + 1) * r = (s + 1) * (r - 1) + (s + 1) := by
      rw [← Nat.mul_add_one, show r - 1 + 1 = r by omega]
    dsimp only [N, n]; omega
  -- Exact star identities:
  -- (a) `(N - 1).choose (r - 2) + S2 = C_den`
  have hid_L : (N - 1).choose (r - 2) + S2 = C_den := by
    dsimp only [S2, C_den]
    have h1 := starCard_succ_s (N := N) (k := r - 1) (s := s - 1) (by omega) (by omega)
    rw [show s - 1 + 1 = s by omega, show r - 1 - 1 = r - 2 by omega] at h1
    exact h1.symm
  -- (b) `(N - 1).choose (r - 1) + S1 = (N.choose r - C_num) + S2`
  have hid_F0 : (N - 1).choose (r - 1) + S1 = (N.choose r - C_num) + S2 := by
    dsimp only [S1, S2, C_num, starCard]
    have hs1 : N - (s - 1) = (N - s) + 1 := by omega
    have hs2 : N - 1 - (s - 1) = N - s := by omega
    have hpascal : ((N - s) + 1).choose r = (N - s).choose (r - 1) + (N - s).choose r := by
      have h := Nat.choose_succ_succ (N - s) (r - 1)
      rw [show (r - 1).succ = r by omega] at h
      exact h
    have hle1 : (N - (s - 1)).choose r ≤ N.choose r := Nat.choose_le_choose r (by omega)
    have hle2 : (N - 1 - (s - 1)).choose (r - 1) ≤ (N - 1).choose (r - 1) :=
      Nat.choose_le_choose (r - 1) (by omega)
    have hle3 : (N - s).choose r ≤ N.choose r := Nat.choose_le_choose r (by omega)
    rw [← hN_sub_s, hs1, hs2, hpascal] at *
    omega
  -- Combine in `ℤ` for clean linear arithmetic!
  have hmain_int : (C_den : ℤ) * (#F0 : ℤ) + (C_num : ℤ) * (#F1 : ℤ) ≤ (C_den : ℤ) * (N.choose r : ℤ) := by
    have hC_num_le : C_num ≤ N.choose r := by
      dsimp only [C_num]; rw [← hN_sub_s]; exact Nat.choose_le_choose r (by omega)
    have hC_le_z : (C_den : ℤ) ≤ (C_num : ℤ) := by exact_mod_cast hC_le
    have hC_den_nn : (0 : ℤ) ≤ (C_den : ℤ) := Int.natCast_nonneg C_den
    have hC_num_nn : (0 : ℤ) ≤ (C_num : ℤ) := Int.natCast_nonneg C_num
    zify [hC_num_le] at hid_L hid_F0 hbound1 hbound2 hbound3 hbound4 hF0_part hF1_part
    have h1 : (C_den : ℤ) * (#F0_0 : ℤ) ≤ (C_den : ℤ) * ((N - 1).choose (r - 1) : ℤ) :=
      mul_le_mul_of_nonneg_left hbound3 hC_den_nn
    have h2 : (C_num : ℤ) * (#F1_0 : ℤ) ≤ (C_num : ℤ) * ((N - 1).choose (r - 2) : ℤ) :=
      mul_le_mul_of_nonneg_left hbound4 hC_num_nn
    have h3 : (C_den : ℤ) * ((#F0_no0 : ℤ) + (#F1_no0 : ℤ)) ≤ (C_den : ℤ) * (S1 : ℤ) :=
      mul_le_mul_of_nonneg_left hbound1 hC_den_nn
    have h4 : ((C_num : ℤ) - (C_den : ℤ)) * (#F1_no0 : ℤ) ≤ ((C_num : ℤ) - (C_den : ℤ)) * (S2 : ℤ) :=
      mul_le_mul_of_nonneg_left hbound2 (by linarith)
    have hsum_eq : (C_den : ℤ) * (#F0 : ℤ) + (C_num : ℤ) * (#F1 : ℤ) =
        (C_den : ℤ) * (#F0_0 : ℤ) + (C_num : ℤ) * (#F1_0 : ℤ) +
        (C_den : ℤ) * ((#F0_no0 : ℤ) + (#F1_no0 : ℤ)) + ((C_num : ℤ) - (C_den : ℤ)) * (#F1_no0 : ℤ) := by
      rw [← hF0_part, ← hF1_part]; ring
    have hstar_eq : (C_den : ℤ) * ((N - 1).choose (r - 1) : ℤ) + (C_num : ℤ) * ((N - 1).choose (r - 2) : ℤ) +
        (C_den : ℤ) * (S1 : ℤ) + ((C_num : ℤ) - (C_den : ℤ)) * (S2 : ℤ) =
        (C_den : ℤ) * (N.choose r : ℤ) := by
      have ha : ((N - 1).choose (r - 1) : ℤ) + (S1 : ℤ) - (S2 : ℤ) = (N.choose r : ℤ) - (C_num : ℤ) := by linarith
      have hb : ((N - 1).choose (r - 2) : ℤ) + (S2 : ℤ) = (C_den : ℤ) := by linarith
      calc (C_den : ℤ) * ((N - 1).choose (r - 1) : ℤ) + (C_num : ℤ) * ((N - 1).choose (r - 2) : ℤ) +
            (C_den : ℤ) * (S1 : ℤ) + ((C_num : ℤ) - (C_den : ℤ)) * (S2 : ℤ)
          = (C_den : ℤ) * (((N - 1).choose (r - 1) : ℤ) + (S1 : ℤ) - (S2 : ℤ)) +
            (C_num : ℤ) * (((N - 1).choose (r - 2) : ℤ) + (S2 : ℤ)) := by ring
        _ = (C_den : ℤ) * ((N.choose r : ℤ) - (C_num : ℤ)) + (C_num : ℤ) * (C_den : ℤ) := by rw [ha, hb]
        _ = (C_den : ℤ) * (N.choose r : ℤ) := by ring
    linarith
  have hfinal_int : (C_num : ℤ) * (#F1 : ℤ) ≤ ((N.choose r - #F0 : ℕ) : ℤ) * (C_den : ℤ) := by
    rw [Nat.cast_sub hF0_le_N]
    linarith
  exact_mod_cast hfinal_int

private lemma ekr_of_no_matching_two {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n)
    (G : Finset (Finset (Fin n))) (hGk : (G : Set (Finset (Fin n))).Sized k)
    (hGM : ¬ G.HasHypergraphMatching 2) :
    #G ≤ starCard n k 1 := by
  have hint : (G : Set (Finset (Fin n))).Intersecting := by
    intro A hA B hB hdisj
    by_cases hAB : A = B
    · subst hAB
      rw [Finset.disjoint_self_iff_empty] at hdisj
      have hAc : #A = k := hGk hA
      rw [hdisj, Finset.card_empty] at hAc
      omega
    · apply hGM
      refine ⟨{A, B}, ?_, Finset.card_pair hAB, ?_⟩
      · intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl <;> assumption
      · intro X hX Y hY hXY
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact (hXY rfl).elim
        · exact hdisj
        · exact hdisj.symm
        · exact (hXY rfl).elim
  have hekr : #G ≤ (n - 1).choose (k - 1) :=
    Finset.erdos_ko_rado hint hGk (by omega)
  have hstar1 : starCard n k 1 = (n - 1).choose (k - 1) := by
    have h := starCard_succ_s (N := n) (k := k) (s := 0) hk (by omega)
    simpa using h
  rwa [hstar1]

/-- **UNCONDITIONAL All-Rank `s = 2` `Theorem 1` (`ks_s2_of_nu_del_zero_le_one`, `∀ r ≥ 2`):**
For EVERY `r ≥ 2` and every shifted `r`-uniform family `F` on `Fin (3 * r)` with no `3`-matching,
if `ν(F - {0}) ≤ 1` (i.e., `¬ (F.filter (0 ∉ ·)).HasHypergraphMatching 2`), then `(KS_{r, 2})` holds!
Discharges `(H1)` and `(H2)` unconditionally via Mathlib's `Finset.erdos_ko_rado`. -/
theorem ks_s2_of_nu_del_zero_le_one {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r))))
    (hFr : (F : Set (Finset (Fin (3 * r)))).Sized r)
    (hFsh : IsShifted F)
    (hnu0 : ¬ (F.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r)) ∉ E)).HasHypergraphMatching 2) :
    let last : Fin (3 * r) := ⟨3 * r - 1, by omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let M := (3 * r - 1).choose r - #F0
    (3 * (r - 1)).choose r * #F1 ≤ M * starCard (3 * r - 1) (r - 1) 2 := by
  exact ks_of_nu_del_zero_le (r := r) (s := 2) hr (le_refl 2) F hFr hFsh hnu0
    (fun G hGr _ hGM => ekr_of_no_matching_two (by omega) (by omega) G hGr hGM)
    (fun H hHr _ hHM => ekr_of_no_matching_two (by omega) (by omega) H hHr hHM)

/-- **All-Rank `s = 2` Counterexample Constraints (`ks_s2_counterexample_constraints`, `∀ r ≥ 2`):**
Any shifted `r`-uniform family `F` on `Fin (3 * r)` violating `(KS_{r, 2})` MUST satisfy BOTH
`ν(F - {0}) ≥ 2` (hence `ν(F - {0}) = 2` when `¬ F.HasHypergraphMatching 3`) AND
`|M| < C(3 * (r - 1), r)`. -/
theorem ks_s2_counterexample_constraints {r : ℕ} (hr : 2 ≤ r)
    (F : Finset (Finset (Fin (3 * r))))
    (hFr : (F : Set (Finset (Fin (3 * r)))).Sized r)
    (hFsh : IsShifted F)
    (hviol :
      let last : Fin (3 * r) := ⟨3 * r - 1, by omega⟩
      let F0 := F.filter (fun E => last ∉ E)
      let F1 := F.filter (fun E => last ∈ E)
      let M := (3 * r - 1).choose r - #F0
      ¬ ((3 * (r - 1)).choose r * #F1 ≤ M * starCard (3 * r - 1) (r - 1) 2)) :
    (F.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r)) ∉ E)).HasHypergraphMatching 2 ∧
    let last : Fin (3 * r) := ⟨3 * r - 1, by omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    (3 * r - 1).choose r - #F0 < (3 * (r - 1)).choose r := by
  refine ⟨?_, ?_⟩
  · by_contra hno
    exact hviol (ks_s2_of_nu_del_zero_le_one hr F hFr hFsh hno)
  · by_contra hge
    dsimp only at hge
    push Not at hge
    exact hviol (ks_large_missing_all_rs (r := r) (s := 2) hr (by omega) F hFr hFsh hge)

end KSSupport

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1

open Finset

/-- The Kleitman-point inequality `(KS_{5, 2})` at `n = 15`. -/
def H1 : Prop :=
  ∀ (F : Finset (Finset (Fin 15))),
    (F : Set (Finset (Fin 15))).Sized 5 →
    (∀ E ∈ F, ∀ i j : Fin 15, i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) →
    ¬ F.HasHypergraphMatching 3 →
    let last : Fin 15 := ⟨14, by omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let M := (14 : ℕ).choose 5 - F0.card
    (12 : ℕ).choose 5 * F1.card ≤ M * ((14 : ℕ).choose 4 - (12 : ℕ).choose 4)

/-- `(KS_{r, 2})` for `r ≥ 6` restricted by `Theorem 1` (EKR) and `Theorem 2_2` (Kruskal–Katona)
to families with `ν(F - {0}) = 2` and `|M| < C(3(r - 1), r)`. -/
def H2 : Prop :=
  ∀ (r : ℕ) (_ : 6 ≤ r) (F : Finset (Finset (Fin (3 * r)))),
    (F : Set (Finset (Fin (3 * r)))).Sized r →
    (∀ E ∈ F, ∀ i j : Fin (3 * r), i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) →
    ¬ F.HasHypergraphMatching 3 →
    (F.filter (fun E => (⟨0, by omega⟩ : Fin (3 * r)) ∉ E)).HasHypergraphMatching 2 →
    (3 * r - 1).choose r - (F.filter (fun E => (⟨3 * r - 1, by omega⟩ : Fin (3 * r)) ∉ E)).card <
      (3 * (r - 1)).choose r →
    let last : Fin (3 * r) := ⟨3 * r - 1, by omega⟩
    let F0 := F.filter (fun E => last ∉ E)
    let F1 := F.filter (fun E => last ∈ E)
    let M := (3 * r - 1).choose r - F0.card
    (3 * (r - 1)).choose r * F1.card ≤
      M * ((3 * r - 1).choose (r - 1) - (3 * r - 1 - 2).choose (r - 1))

/-- `(KS_{r, s})` for `r ≥ 5, s ≥ 3` restricted by `Theorem 2_s` (Kruskal–Katona)
to families with `|M| < C((s + 1)(r - 1), r)`. -/
def H3 : Prop :=
  ∀ (r s : ℕ) (hr : 5 ≤ r) (hs : 3 ≤ s)
    (F : Finset (Finset (Fin ((s + 1) * r)))),
      (F : Set (Finset (Fin ((s + 1) * r)))).Sized r →
      (∀ E ∈ F, ∀ i j : Fin ((s + 1) * r), i < j → i ∉ E → j ∈ E → (E ∪ {i}) \ {j} ∈ F) →
      ¬ F.HasHypergraphMatching (s + 1) →
      let last : Fin ((s + 1) * r) := ⟨(s + 1) * r - 1, by
        have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega)
        omega⟩
      let F0 := F.filter (fun E => last ∉ E)
      let F1 := F.filter (fun E => last ∈ E)
      let M := ((s + 1) * r - 1).choose r - F0.card
      M < ((s + 1) * (r - 1)).choose r →
      ((s + 1) * (r - 1)).choose r * F1.card ≤
        M * (((s + 1) * r - 1).choose (r - 1) - ((s + 1) * r - 1 - s).choose (r - 1))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3.H3 := by
  intro h1 h2 h3 r s hr hs F hFr hFsh hFM
  by_cases hs2 : s = 2
  · subst s
    by_cases hr5 : r = 5
    · subst r
      exact h1 F hFr hFsh hFM
    · have hr6 : 6 ≤ r := by omega
      by_contra hviol
      obtain ⟨hnu2, hMlt⟩ := KSSupport.ks_s2_counterexample_constraints (r := r) (by omega) F hFr hFsh hviol
      exact hviol (h2 r hr6 F hFr hFsh hFM hnu2 hMlt)
  · have hs3 : 3 ≤ s := by omega
    by_cases hMlt :
        ((s + 1) * r - 1).choose r -
          (F.filter (fun E => (⟨(s + 1) * r - 1, by
            have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega)
            omega⟩ : Fin ((s + 1) * r)) ∉ E)).card < ((s + 1) * (r - 1)).choose r
    · exact h3 r s hr hs3 F hFr hFsh hFM hMlt
    · have hMge : ((s + 1) * (r - 1)).choose r ≤
          ((s + 1) * r - 1).choose r -
            (F.filter (fun E => (⟨(s + 1) * r - 1, by
              have : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) (by omega)
              omega⟩ : Fin ((s + 1) * r)) ∉ E)).card := by omega
      exact KSSupport.ks_large_missing_all_rs (r := r) (s := s) (by omega) (by omega) F hFr hFsh hMge

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R3_H3_R1
