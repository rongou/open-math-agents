import OMAStatements.S_mo_249940

-- Let Q : Perm 4 → Perm 4 → Poly be zero when bruhatLe y w is false.
-- Otherwise Q y w k is polyOne k plus the indicator of k = 1 and
-- (y,w) ∈ {(1234,3412), (1324,3412), (1234,4231), (1243,4231),
--          (2134,4231), (2143,4231)}, with permutations written in one line.
-- The crux is ∀ (y w : Perm 4) (k : Nat), bruhatLt y w = true →
--   polySub (polyRev (invLen w - invLen y) (Q y w)) (Q y w) k = klRhs 4 Q y w k.

import Mathlib

open OMA.S_mo_249940

private theorem perm_inj {n : Nat} (p : Perm n) : Function.Injective p.toFun :=
  Function.LeftInverse.injective p.left_inv

private theorem perm_ext {n : Nat} {p q : Perm n} (h : ∀ i, p.toFun i = q.toFun i) : p = q := by
  have hf : p.toFun = q.toFun := funext h
  have hi : p.invFun = q.invFun := by
    funext i
    have he := congrArg p.invFun ((h (q.invFun i)).trans (q.right_inv i))
    simpa only [p.left_inv] using he.symm
  cases p
  cases q
  congr

private theorem insert_at_pos {n : Nat} (p : Perm n) (i : Fin (n + 1)) :
    (Perm.insertAt i p).toFun i = Fin.last n := by
  simp [Perm.insertAt, Fin.last]

private theorem insert_at_above {n : Nat} (p : Perm n) (i : Fin (n + 1)) (j : Fin n) :
    (Perm.insertAt i p).toFun (i.succAbove j) = (p.toFun j).castSucc := by
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [Perm.insertAt]
    rw [dif_pos (show j.castSucc.val < i.val from h)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    have h' : i.val ≤ j.val := le_of_not_gt h
    simp only [Perm.insertAt, Fin.val_succ]
    rw [dif_neg (show ¬ j.val + 1 < i.val by omega), dif_neg (show ¬ j.val + 1 = i.val by omega)]
    apply Fin.ext
    congr 2

private theorem insert_at_inj {n : Nat} (i : Fin (n + 1)) :
    Function.Injective (@Perm.insertAt n i) := by
  intro p q h
  apply perm_ext
  intro j
  have he := congrArg (fun w : Perm (n + 1) => w.toFun (i.succAbove j)) h
  rw [insert_at_above, insert_at_above] at he
  exact Fin.castSucc_injective _ he

private theorem insert_pos_unique {n : Nat} {p q : Perm n} {i j : Fin (n + 1)}
    (h : Perm.insertAt i p = Perm.insertAt j q) : i = j := by
  have h1 := insert_at_pos p i
  have h2 := insert_at_pos q j
  rw [← h] at h2
  apply perm_inj (Perm.insertAt i p)
  exact h1.trans h2.symm

private theorem mem_allPerms {n : Nat} (w : Perm n) : w ∈ allPerms n := by
  induction n with
  | zero =>
    have he : w = Perm.one 0 := perm_ext fun i => Fin.elim0 i
    simp [allPerms, he]
  | succ n ih =>
    let i := w.invFun (Fin.last n)
    have hi : w.toFun i = Fin.last n := w.right_inv _
    have hne (j : Fin n) : w.toFun (i.succAbove j) ≠ Fin.last n := by
      rw [← hi]
      exact fun h => Fin.succAbove_ne i j (perm_inj w h)
    let f (j : Fin n) := (w.toFun (i.succAbove j)).castPred (hne j)
    have hf : Function.Injective f := by
      intro a b hab
      have he := congrArg Fin.castSucc hab
      rw [Fin.castSucc_castPred, Fin.castSucc_castPred] at he
      exact Fin.succAbove_right_injective (perm_inj w he)
    let e := Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
    let p : Perm n := ⟨e, e.symm, e.left_inv, e.right_inv⟩
    have he : Perm.insertAt i p = w := by
      apply perm_ext
      intro j
      refine i.succAboveCases ?_ ?_ j
      · exact (insert_at_pos p i).trans hi.symm
      · intro j
        rw [insert_at_above]
        exact Fin.castSucc_castPred _ (hne j)
    rw [← he, allPerms]
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨p, ih p, rfl⟩⟩

private theorem allPerms_nodup (n : Nat) : (allPerms n).Nodup := by
  induction n with
  | zero => simp [allPerms]
  | succ n ih =>
    rw [allPerms, List.nodup_flatMap]
    refine ⟨fun i _ => ih.map (insert_at_inj i), ?_⟩
    refine (List.nodup_finRange (n + 1)).imp ?_
    intro i j hij x hx hy
    obtain ⟨p, _, hp⟩ := List.mem_map.mp hx
    obtain ⟨q, _, hq⟩ := List.mem_map.mp hy
    exact hij (insert_pos_unique (hp.trans hq.symm))

private theorem r_zero_above {n : Nat} (fuel : Nat) (y w : Perm n) (k : Nat)
    (hk : fuel < k) : klRAux fuel y w k = 0 := by
  induction fuel generalizing y w k with
  | zero =>
    simp only [klRAux]
    split <;> simp [polyZero, polyOne, show k ≠ 0 by omega]
  | succ fuel ih =>
    rw [klRAux]
    split
    · rfl
    split
    · simp [polyOne, show k ≠ 0 by omega]
    cases hd : firstDescentAux w n (Nat.le_refl n) with
    | none => rfl
    | some idx =>
      obtain ⟨i, hi⟩ := idx
      dsimp only
      split
      · exact ih _ _ _ (by omega)
      · cases k with
        | zero => omega
        | succ k =>
          simp only [polyAdd, polyShift1, polyMulQSub1]
          have h1 (a b : Perm n) := ih a b k (by omega)
          have h2 (a b : Perm n) := ih a b (k + 1) (by omega)
          simp [h1, h2]

private theorem conv_zero_above (p q : Poly) (a b : Nat)
    (hp : ∀ k, a < k → p k = 0) (hq : ∀ k, b < k → q k = 0)
    (k : Nat) (hk : a + b < k) : polyMul p q k = 0 := by
  rw [polyMul, listIntSum, ← List.sum_eq_foldr]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
  by_cases h : a < j
  · rw [hp j h, zero_mul]
  · rw [hq (k - j) (by omega), mul_zero]

private def kl3 (y w : Perm 3) : Poly := if bruhatLe y w then polyOne else polyZero

private def kl4 (y w : Perm 4) (k : Nat) : Int :=
  if bruhatLe y w then polyOne k +
    (if k = 1 ∧ ((w = perm3412 ∧ (y = perm1234 ∨ y = perm1324)) ∨
      (w = perm4231 ∧ (y = perm1234 ∨ y = perm1243 ∨ y = perm2134 ∨ y = perm2143))) then 1 else 0)
  else 0

private def smallCheck (n : Nat) (P : Perm n → Perm n → Poly) : Bool :=
  (allPerms n).all fun w => decide (invLen w ≤ 6) &&
    (allPerms n).all fun y =>
      (!bruhatLe y w || decide (y = w) || bruhatLt y w) &&
      (!decide (y = w) || (List.range 2).all (fun k => decide (P y w k = polyOne k))) &&
      (!bruhatLt y w || (List.range 8).all fun k =>
        (!decide (invLen w - invLen y ≤ 2 * k) || decide (P y w k = 0)) &&
        decide (polySub (polyRev (invLen w - invLen y) (P y w)) (P y w) k = klRhs n P y w k))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem smallCheck3 : smallCheck 3 kl3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem smallCheck4 : smallCheck 4 kl4 = true := by decide +kernel

private theorem small_complete {n : Nat} {P : Perm n → Perm n → Poly}
    (hc : smallCheck n P = true) (y w : Perm n) (hle : bruhatLe y w = true) :
    y = w ∨ bruhatLt y w = true := by
  have hw := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc w (mem_allPerms w))
  have hy := List.all_eq_true.mp hw.2 y (mem_allPerms y)
  simp only [Bool.and_eq_true, Bool.or_eq_true, hle, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at hy
  exact hy.1.1

private theorem small_isKL {n : Nat} {P : Perm n → Perm n → Poly}
    (hc : smallCheck n P = true)
    (hz : ∀ y w, bruhatLe y w = false → ∀ k, P y w k = 0)
    (hp : ∀ y w k, 1 < k → P y w k = 0) : IsKLFamily n P := by
  have hw (w : Perm n) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc w (mem_allPerms w))
  have hlen (w : Perm n) : invLen w ≤ 6 := of_decide_eq_true (hw w).1
  have hy (y w : Perm n) := List.all_eq_true.mp (hw w).2 y (mem_allPerms y)
  have hsmall (y w : Perm n) (hlt : bruhatLt y w = true) (k : Nat) (hk : k < 8) :
      ((invLen w - invLen y ≤ 2 * k) → P y w k = 0) ∧
      polySub (polyRev (invLen w - invLen y) (P y w)) (P y w) k =
        klRhs n P y w k := by
    have he := (Bool.and_eq_true_iff.mp (hy y w)).2
    simp only [hlt, Bool.not_true, Bool.false_or] at he
    have h := List.all_eq_true.mp he k (List.mem_range.mpr hk)
    simpa [Bool.and_eq_true, Bool.or_eq_true, or_iff_not_imp_left] using h
  refine ⟨hz, ?_, ?_, ?_⟩
  · intro w k
    by_cases hk : k < 2
    · have he := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hy w w)).1).2
      simp only [decide_true, Bool.not_true, Bool.false_or] at he
      exact of_decide_eq_true (List.all_eq_true.mp he k (List.mem_range.mpr hk))
    · rw [hp w w k (by omega)]
      simp [polyOne, show k ≠ 0 by omega]
  · intro y w h k hk
    by_cases h8 : k < 8
    · exact (hsmall y w h k h8).1 hk
    · exact hp y w k (by omega)
  · intro y w h k
    by_cases h8 : k < 8
    · exact (hsmall y w h k h8).2
    · have hl : ¬ k ≤ invLen w - invLen y := by have := hlen w; omega
      simp only [polySub, polyRev, if_neg hl, hp y w k (by omega), sub_zero]
      symm
      rw [klRhs, listIntSum, ← List.sum_eq_foldr]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
      split
      · exact conv_zero_above _ _ 6 1
          (fun j hj => r_zero_above _ _ _ _ (lt_of_le_of_lt (hlen z) hj))
          (hp z w) k (by omega)
      · rfl

private theorem kl3_valid : IsKLFamily 3 kl3 := by
  apply small_isKL smallCheck3
  · intro y w h k
    simp [kl3, h, polyZero]
  · intro y w k hk
    unfold kl3
    split <;> simp [polyOne, polyZero, show k ≠ 0 by omega]

private theorem kl4_valid : IsKLFamily 4 kl4 := by
  apply small_isKL smallCheck4
  · intro y w h k
    simp [kl4, h]
  · intro y w k hk
    simp [kl4, polyOne, show k ≠ 0 by omega, show k ≠ 1 by omega]

private theorem small_unique {n : Nat} (P Q : Perm n → Perm n → Poly)
    (hP : IsKLFamily n P) (hQ : IsKLFamily n Q)
    (hcomp : ∀ y w : Perm n, bruhatLe y w = true → y = w ∨ bruhatLt y w = true) :
    P = Q := by
  funext y w
  suffices ∀ d (y : Perm n), invLen w - invLen y = d → P y w = Q y w from
    this _ y rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro y hd
    by_cases hle : bruhatLe y w = true
    · rcases hcomp y w hle with rfl | hlt
      · funext k
        rw [hP.diag, hQ.diag]
      · have hrhs : klRhs n P y w = klRhs n Q y w := by
          funext k
          unfold klRhs
          congr 1
          apply List.map_congr_left
          intro z _
          split
          · rename_i hz
            have hlo : invLen y < invLen z := by
              have h1 := (Bool.and_eq_true_iff.mp hz).1
              exact of_decide_eq_true (Bool.and_eq_true_iff.mp h1).2
            have hhi : invLen z ≤ invLen w := by
              rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp hz).2 with he | he
              · rw [of_decide_eq_true he]
              · exact Nat.le_of_lt (of_decide_eq_true (Bool.and_eq_true_iff.mp he).2)
            rw [ih _ (by omega) z rfl]
          · rfl
        funext k
        by_cases hk : d ≤ 2 * k
        · rw [hP.deg_bound y w hlt k (by omega), hQ.deg_bound y w hlt k (by omega)]
        · have hzP := hP.deg_bound y w hlt (d - k) (by omega)
          have hzQ := hQ.deg_bound y w hlt (d - k) (by omega)
          have hbP := hP.bar_inv y w hlt (d - k)
          have hbQ := hQ.bar_inv y w hlt (d - k)
          rw [hrhs] at hbP
          simpa [polySub, polyRev, hd, show d - k ≤ d by omega,
            show d - (d - k) = k by omega, hzP, hzQ] using hbP.trans hbQ.symm
    · have hfalse := Bool.eq_false_iff.mpr hle
      funext k
      rw [hP.zero_of_not_le y w hfalse, hQ.zero_of_not_le y w hfalse]

private theorem eval_one (d : Nat) : polyEvalOne d polyOne = 1 := by
  rw [polyEvalOne, listIntSum, ← List.sum_eq_foldr, ← List.sum_toFinset _ List.nodup_range]
  rw [Finset.sum_eq_single 0]
  · simp [polyOne]
  · intro b _ hb
    simp [polyOne, hb]
  · intro hn
    exact (hn (List.mem_toFinset.mpr (List.mem_range.mpr (Nat.zero_lt_succ d)))).elim

private theorem small_results :
    ((∃ P3 : Perm 3 → Perm 3 → Poly, IsKLFamily 3 P3) ∧
     (∀ (K : Type) [Field K] (P3 : Perm 3 → Perm 3 → Poly), IsKLFamily 3 P3 →
       ∀ y w : Perm 3, bruhatLe y w = true → klBasisC' 3 (K := K) P3 w y = 1) ∧
     (∃ P4 : Perm 4 → Perm 4 → Poly, IsKLFamily 4 P4) ∧
     (∀ (K : Type) [Field K] (P4 : Perm 4 → Perm 4 → Poly), IsKLFamily 4 P4 →
       klBasisC' 4 (K := K) P4 perm3412 perm1234 = (2 : K) ∧
       klBasisC' 4 (K := K) P4 perm3412 perm1324 = (2 : K) ∧
       klBasisC' 4 (K := K) P4 perm4231 perm1234 = (2 : K) ∧
       klBasisC' 4 (K := K) P4 perm4231 perm1243 = (2 : K) ∧
       klBasisC' 4 (K := K) P4 perm4231 perm2134 = (2 : K) ∧
       klBasisC' 4 (K := K) P4 perm4231 perm2143 = (2 : K))) := by
  refine ⟨⟨kl3, kl3_valid⟩, ?_, ⟨kl4, kl4_valid⟩, ?_⟩
  · intro K _ P hP y w hle
    rw [small_unique P kl3 hP kl3_valid (small_complete smallCheck3)]
    simp [klBasisC', kl3, hle, eval_one]
  · intro K _ P hP
    rw [small_unique P kl4 hP kl4_valid (small_complete smallCheck4)]
    have value (y w : Perm 4) (h : bruhatLe y w = true)
        (he : polyEvalOne (invLen w) (kl4 y w) = 2) :
        klBasisC' 4 (K := K) kl4 w y = 2 := by
      simp [klBasisC', h, he]
    exact ⟨value _ _ (by decide) (by decide),
      value _ _ (by decide) (by decide), value _ _ (by decide) (by decide),
      value _ _ (by decide) (by decide), value _ _ (by decide) (by decide),
      value _ _ (by decide) (by decide)⟩

private def rankPrefix {n : Nat} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun a => a ≤ i)

private def rankSet {n : Nat} (w : Perm n) (i j : Fin n) : Finset (Fin n) :=
  (rankPrefix i).filter (fun a => w.toFun a ≤ j)

private theorem mem_rankPrefix {n : Nat} (i a : Fin n) :
    a ∈ rankPrefix i ↔ a ≤ i := by simp [rankPrefix]

private theorem rank_card {n : Nat} (w : Perm n) (i j : Fin n) :
    rankEntry w i j = (rankSet w i j).card := by
  rw [rankEntry, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  apply Finset.ext
  intro a
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq, rankSet, Finset.mem_filter, mem_rankPrefix, Fin.le_def]

private theorem rank_sum {n : Nat} (w : Perm n) (i j : Fin n) :
    rankEntry w i j = ∑ a ∈ rankPrefix i, if w.toFun a ≤ j then 1 else 0 := by
  rw [rank_card, rankSet]
  simpa using (Finset.sum_filter (s := rankPrefix i) (fun a => w.toFun a ≤ j)
    (fun _ => (1 : Nat)))

private theorem rank_peel {n : Nat} (w : Perm n) (i j : Fin n) :
    rankEntry w i j = (∑ a ∈ Finset.univ.filter (· < i), if w.toFun a ≤ j then 1 else 0) +
      (if w.toFun i ≤ j then 1 else 0) := by
  rw [rank_sum]
  have he : (rankPrefix i).erase i = Finset.univ.filter (· < i) := by
    ext a
    simp [mem_rankPrefix, lt_iff_le_and_ne, and_comm]
  rw [← he, Finset.sum_erase_add _ _ ((mem_rankPrefix i i).mpr le_rfl)]

private theorem perm_of_same_ranks {n : Nat} {y w : Perm n}
    (h : ∀ i j, rankEntry y i j = rankEntry w i j) : y = w := by
  apply perm_ext
  intro i
  suffices ∀ m (i : Fin n), i.val = m → y.toFun i = w.toFun i from this _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i hi
    have hrow (j : Fin n) :
        (if y.toFun i ≤ j then (1 : Nat) else 0) = (if w.toFun i ≤ j then 1 else 0) := by
      have hsum : (∑ a ∈ Finset.univ.filter (· < i), if y.toFun a ≤ j then (1 : Nat) else 0) =
          ∑ a ∈ Finset.univ.filter (· < i), if w.toFun a ≤ j then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha' : a.val < m := hi ▸ (Finset.mem_filter.mp ha).2
        rw [ih a.val ha' a rfl]
      have he := h i j
      rw [rank_peel, rank_peel, hsum] at he
      exact Nat.add_left_cancel he
    apply le_antisymm
    · by_contra hn
      simpa [hn] using hrow (w.toFun i)
    · by_contra hn
      simpa [hn] using hrow (y.toFun i)

private theorem bruhat_iff {n : Nat} (y w : Perm n) :
    bruhatLe y w = true ↔ ∀ i j, rankEntry w i j ≤ rankEntry y i j := by
  simp [bruhatLe, List.all_eq_true, List.mem_finRange]

private theorem bruhat_refl {n : Nat} (w : Perm n) : bruhatLe w w = true :=
  (bruhat_iff w w).mpr fun _ _ => le_rfl

private def rankScore {n : Nat} (w : Perm n) : Nat :=
  ∑ a : Fin n × Fin n, rankEntry w a.1 a.2

private theorem rankScore_lt {n : Nat} {y w : Perm n} (hle : bruhatLe y w = true)
    (hne : y ≠ w) : rankScore w < rankScore y := by
  have h := (bruhat_iff y w).mp hle
  apply Finset.sum_lt_sum (fun a _ => h a.1 a.2)
  by_contra hn
  apply hne
  apply perm_of_same_ranks
  intro i j
  have h' : ¬ rankEntry w i j < rankEntry y i j := by
    intro hlt
    exact hn ⟨(i, j), Finset.mem_univ _, hlt⟩
  exact le_antisymm (le_of_not_gt h') (h i j)

private theorem algSum_finset {α : Type} [DecidableEq α] {K : Type} [Field K]
    (l : List α) (hl : l.Nodup) (f : α → K) :
    algSum (l.map f) = ∑ x ∈ l.toFinset, f x := by
  rw [algSum, ← List.sum_eq_foldr, List.sum_toFinset f hl]

private theorem algLinComb_sum {n : Nat} {K : Type} [Field K]
    (c : Perm n → K) (b : Perm n → GroupAlg n K) (w : Perm n) :
    algLinComb c b w = ∑ v ∈ (allPerms n).toFinset, c v * b v w :=
  algSum_finset _ (allPerms_nodup n) _

private theorem triangular_basis {n : Nat} {K : Type} [Field K]
    (b : Perm n → GroupAlg n K) (hd : ∀ w, b w w = 1)
    (hz : ∀ y w, bruhatLe y w = false → b w y = 0) (f : GroupAlg n K) :
    ∃ c : Perm n → K, algLinComb c b = f ∧
      ∀ c', algLinComb c' b = f → c' = c := by
  letI : Fintype (Perm n) := ⟨(allPerms n).toFinset, fun w => List.mem_toFinset.mpr (mem_allPerms w)⟩
  let L : (Perm n → K) →ₗ[K] (Perm n → K) :=
    { toFun := fun c => algLinComb c b
      map_add' := by
        intro c d
        funext w
        simp only [Pi.add_apply, algLinComb_sum, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a c
        funext w
        simp only [Pi.smul_apply, smul_eq_mul, algLinComb_sum, mul_assoc, Finset.mul_sum,
          RingHom.id_apply] }
  have hker (c : Perm n → K) (hc : L c = 0) : c = 0 := by
    classical
    by_contra hn
    have hex : ∃ w, c w ≠ 0 := by
      by_contra h
      apply hn
      funext w
      by_contra hw
      exact h ⟨w, hw⟩
    let s := (allPerms n).toFinset.filter (fun w => c w ≠ 0)
    have hmem (w : Perm n) : w ∈ s ↔ c w ≠ 0 := by
      exact Finset.mem_filter.trans (and_iff_right (List.mem_toFinset.mpr (mem_allPerms w)))
    obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image s rankScore
      (hex.imp fun w h => (hmem w).mpr h)
    have hz' (z : Perm n) (_ : z ∈ (allPerms n).toFinset) (hne : z ≠ w) : c z * b z w = 0 := by
      by_cases hcz : c z = 0
      · simp [hcz]
      · have hle : bruhatLe w z = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          exact (not_lt_of_ge (hmin z ((hmem z).mpr hcz))) (rankScore_lt h hne.symm)
        rw [hz w z hle, mul_zero]
    have he := congrFun hc w
    change algLinComb c b w = 0 at he
    rw [algLinComb_sum, Finset.sum_eq_single_of_mem w (List.mem_toFinset.mpr (mem_allPerms w)) hz',
      hd, mul_one] at he
    exact (hmem w).mp hw he
  have hinj : Function.Injective L := by
    intro c d h
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, h, sub_self]
  obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp hinj f
  exact ⟨c, hc, fun c' hc' => hinj (hc'.trans hc.symm)⟩

private theorem sign_add (a b : Nat) : signPow (a + b) = signPow a * signPow b := by
  have hm := Nat.add_mod a b 2
  unfold signPow
  split <;> split <;> split <;> first | rfl | omega

private theorem sign_sq (a : Nat) : signPow a * signPow a = 1 := by
  unfold signPow
  split <;> decide

private theorem basis_entries {n : Nat} {K : Type} [Field K] {P : Perm n → Perm n → Poly}
    (hP : IsKLFamily n P) (w : Perm n) :
    klBasisC' n (K := K) P w w = 1 ∧ klBasisC n (K := K) P w w = 1 ∧
      ∀ y : Perm n, bruhatLe y w = false →
        klBasisC' n (K := K) P w y = 0 ∧ klBasisC n (K := K) P w y = 0 := by
  have he : polyEvalOne (invLen w) (P w w) = 1 := by
    rw [show P w w = polyOne from funext (hP.diag w), eval_one]
  refine ⟨?_, ?_, ?_⟩
  · simp [klBasisC', bruhat_refl, he]
  · simp [klBasisC, bruhat_refl, he, sign_add, sign_sq]
  · intro y h
    simp [klBasisC', klBasisC, h]

private theorem sign_basis {n : Nat} {K : Type} [Field K] (P : Perm n → Perm n → Poly) (w : Perm n) :
    signAut (klBasisC' n (K := K) P w) =
      algSmul (signPow (invLen w) : K) (klBasisC n (K := K) P w) := by
  funext y
  by_cases h : bruhatLe y w = true
  · have hs : (signPow (invLen w) : K) * (signPow (invLen w) : K) = 1 := by
      rw [← Int.cast_mul, sign_sq, Int.cast_one]
    simp only [signAut, klBasisC', klBasisC, algSmul, h, if_true, sign_add, Int.cast_mul]
    rw [← mul_assoc, ← mul_assoc, hs, one_mul]
  · have h' := Bool.eq_false_iff.mpr h
    simp [signAut, klBasisC', klBasisC, algSmul, h']

private theorem rank_le_prefix {n : Nat} (w : Perm n) (a b : Fin n) :
    rankEntry w a b ≤ (rankPrefix a).card ∧ rankEntry w a b ≤ (rankPrefix b).card := by
  rw [rank_card]
  refine ⟨Finset.card_le_card (Finset.filter_subset _ _), ?_⟩
  have h : (rankSet w a b).image w.toFun ⊆ rankPrefix b := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact (mem_rankPrefix b _).mpr (Finset.mem_filter.mp hk).2
  simpa only [Finset.card_image_of_injective _ (perm_inj w)] using Finset.card_le_card h

private theorem one_bruhat {n : Nat} (w : Perm n) : bruhatLe (Perm.one n) w = true := by
  apply (bruhat_iff _ _).mpr
  intro a b
  have h (x : Fin n) : x ∈ rankSet (Perm.one n) a b ↔ x ≤ a ∧ x ≤ b := by
    change x ∈ (rankPrefix a).filter (fun z => z ≤ b) ↔ x ≤ a ∧ x ≤ b
    rw [Finset.mem_filter, mem_rankPrefix]
  rw [rank_card (Perm.one n)]
  rcases le_total a b with hab | hba
  · have hEq : rankSet (Perm.one n) a b = rankPrefix a := by
      ext x
      rw [h, mem_rankPrefix]
      exact ⟨And.left, fun hx => ⟨hx, hx.trans hab⟩⟩
    rw [hEq]
    exact (rank_le_prefix w a b).1
  · have hEq : rankSet (Perm.one n) a b = rankPrefix b := by
      ext x
      rw [h, mem_rankPrefix]
      exact ⟨And.right, fun hx => ⟨hx.trans hba, hx⟩⟩
    rw [hEq]
    exact (rank_le_prefix w a b).2

private theorem prefix_preserved {n : Nat} (y : Perm n) (j : Fin n)
    (h : ∀ a ≤ j, y.toFun a ≤ j) (a : Fin n) :
    y.toFun a ≤ j ↔ a ≤ j := by
  have hsub : (rankPrefix j).image y.toFun ⊆ rankPrefix j := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    exact (mem_rankPrefix j _).mpr (h c ((mem_rankPrefix j c).mp hc))
  have he : (rankPrefix j).image y.toFun = rankPrefix j :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injective _ (perm_inj y)).ge
  refine ⟨?_, h a⟩
  intro ha
  have hmem := (mem_rankPrefix j _).mpr ha
  rw [← he] at hmem
  obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hmem
  exact (perm_inj y hab) ▸ (mem_rankPrefix j b).mp hb

private theorem simple_val {n i : Nat} (hi : i + 1 < n) (a : Fin n) :
    ((Perm.simpleRefl n i hi).toFun a).val =
      if a.val = i then i + 1 else if a.val = i + 1 then i else a.val := by
  unfold Perm.simpleRefl
  dsimp only
  split <;> first | rfl | split <;> rfl

private theorem simple_preserves {n i : Nat} (hi : i + 1 < n) {j : Fin n}
    (hj : j.val ≠ i) {a : Fin n} (ha : a ≤ j) :
    (Perm.simpleRefl n i hi).toFun a ≤ j := by
  rw [Fin.le_def, simple_val]
  have ha' : a.val ≤ j.val := ha
  split <;> first | omega | split <;> omega

private theorem below_simple {n i : Nat} (hi : i + 1 < n) (y : Perm n)
    (hle : bruhatLe y (Perm.simpleRefl n i hi) = true) :
    y = Perm.one n ∨ y = Perm.simpleRefl n i hi := by
  let s := Perm.simpleRefl n i hi
  have hpres (j : Fin n) (hj : j.val ≠ i) (a : Fin n) : y.toFun a ≤ j ↔ a ≤ j := by
    have hs : rankSet s j j = rankPrefix j := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      exact simple_preserves hi hj ((mem_rankPrefix j x).mp hx)
    have hc := (bruhat_iff y s).mp hle j j
    rw [rank_card, rank_card, hs] at hc
    have hy : rankSet y j j = rankPrefix j :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hc
    apply prefix_preserved
    intro x hx
    have hm := (mem_rankPrefix j x).mpr hx
    rw [← hy] at hm
    exact (Finset.mem_filter.mp hm).2
  have lower (a : Fin n) (m : Nat) (hm : m ≤ a.val) (hmi : m - 1 ≠ i) :
      m ≤ (y.toFun a).val := by
    by_contra! h
    let j : Fin n := ⟨m - 1, by have := a.isLt; omega⟩
    have hj : y.toFun a ≤ j := Fin.le_def.mpr (by dsimp [j]; omega)
    have hle' : a.val ≤ j.val := (hpres j hmi a).mp hj
    dsimp [j] at hle'
    omega
  have hfixed (a : Fin n) (ha : a.val ≠ i) (ha' : a.val ≠ i + 1) :
      y.toFun a = a := by
    apply le_antisymm ((hpres a ha a).mpr le_rfl)
    by_cases h : a.val = 0
    · exact Fin.le_def.mpr (by omega)
    · exact Fin.le_def.mpr (lower a a.val le_rfl (by omega))
  let a₀ : Fin n := ⟨i, by omega⟩
  let a₁ : Fin n := ⟨i + 1, hi⟩
  have hb (a : Fin n) (ha : i ≤ a.val) (ha' : a.val ≤ i + 1) :
      i ≤ (y.toFun a).val ∧ (y.toFun a).val ≤ i + 1 := by
    refine ⟨?_, (hpres a₁ (by dsimp [a₁]; omega) a).mpr ha'⟩
    by_cases h : i = 0
    · omega
    · exact lower a i ha (by omega)
  have h0 := hb a₀ (Nat.le_refl i) (Nat.le_succ i)
  have h1 := hb a₁ (Nat.le_succ i) (Nat.le_refl (i + 1))
  have hne : (y.toFun a₀).val ≠ (y.toFun a₁).val := by
    intro he
    have ha := congrArg Fin.val (perm_inj y (Fin.ext he))
    change i = i + 1 at ha
    omega
  have hcases : ((y.toFun a₀).val = i ∧ (y.toFun a₁).val = i + 1) ∨
      ((y.toFun a₀).val = i + 1 ∧ (y.toFun a₁).val = i) := by omega
  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    apply perm_ext
    intro a
    by_cases h : a.val = i
    · have he : a = a₀ := Fin.ext h
      subst a
      exact Fin.ext ha
    · by_cases h' : a.val = i + 1
      · have he : a = a₁ := Fin.ext h'
        subst a
        exact Fin.ext hb
      · exact hfixed a h h'
  · right
    apply perm_ext
    intro a
    apply Fin.ext
    rw [simple_val]
    by_cases h : a.val = i
    · have he : a = a₀ := Fin.ext h
      rw [if_pos h, he]
      exact ha
    · rw [if_neg h]
      by_cases h' : a.val = i + 1
      · have he : a = a₁ := Fin.ext h'
        rw [if_pos h', he]
        exact hb
      · rw [if_neg h']
        exact congrArg Fin.val (hfixed a h h')

private theorem simple_inv_iff {n i : Nat} (hi : i + 1 < n) (a b : Fin n) :
    (a.val < b.val ∧ ((Perm.simpleRefl n i hi).toFun b).val <
      ((Perm.simpleRefl n i hi).toFun a).val) ↔ a.val = i ∧ b.val = i + 1 := by
  rw [simple_val, simple_val]
  repeat' (first | split | omega)

private theorem fold_add_sum {α : Type} (l : List α) (f : α → Nat) (a : Nat) :
    l.foldl (fun acc i => acc + f i) a = a + (l.map f).sum := by
  induction l generalizing a <;> simp [*, Nat.add_assoc]

private theorem invLen_sum {n : Nat} (w : Perm n) :
    invLen w = ∑ a : Fin n, ∑ b : Fin n,
      if a.val < b.val ∧ (w.toFun b).val < (w.toFun a).val then 1 else 0 := by
  rw [invLen, fold_add_sum, zero_add, ← List.sum_toFinset _ (List.nodup_finRange n),
    List.toFinset_finRange]
  apply Finset.sum_congr rfl
  intro a _
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Finset.sum_boole, Nat.cast_id]

private theorem invLen_one (n : Nat) : invLen (Perm.one n) = 0 := by
  rw [invLen_sum]
  have hc (a b : Nat) : ¬ (a < b ∧ b < a) := by omega
  simp only [Perm.one, id_eq, hc, if_false, Finset.sum_const_zero]

private theorem invLen_simple {n i : Nat} (hi : i + 1 < n) :
    invLen (Perm.simpleRefl n i hi) = 1 := by
  let a₀ : Fin n := ⟨i, by omega⟩
  let a₁ : Fin n := ⟨i + 1, hi⟩
  have hv (a b : Fin n) : (a.val < b.val ∧ ((Perm.simpleRefl n i hi).toFun b).val <
      ((Perm.simpleRefl n i hi).toFun a).val) ↔ a = a₀ ∧ b = a₁ := by
    rw [simple_inv_iff hi a b]
    simp [Fin.ext_iff, a₀, a₁]
  rw [invLen_sum, Finset.sum_eq_single_of_mem a₀ (Finset.mem_univ _)]
  · simp only [hv, true_and]
    rw [Finset.sum_eq_single_of_mem a₁ (Finset.mem_univ _)]
    · simp
    · intro b _ hb
      simp [hb]
  · intro a _ ha
    simp only [hv, ha, false_and, if_false, Finset.sum_const_zero]

private theorem simple_descent_aux {n i : Nat} (hi : i + 1 < n) (m : Nat) (hm : m ≤ n) :
    firstDescentAux (Perm.simpleRefl n i hi) m hm =
      if i + 1 < m then some ⟨i, hi⟩ else none := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [firstDescentAux]
    | succ m =>
      cases m with
      | zero => simp [firstDescentAux]
      | succ m =>
        rw [firstDescentAux, ih (m + 1) (by omega) (by omega)]
        have hv := simple_inv_iff hi (⟨m, by omega⟩ : Fin n) ⟨m + 1, by omega⟩
        have he : ((Perm.simpleRefl n i hi).toFun ⟨m + 1, by omega⟩).val <
            ((Perm.simpleRefl n i hi).toFun ⟨m, by omega⟩).val ↔ m = i := by
          constructor
          · intro h
            exact (hv.mp ⟨by simp, h⟩).1
          · intro hm'
            exact (hv.mpr ⟨hm', by simp [hm']⟩).2
        by_cases h : i + 1 < m + 1
        · simp [h, show i + 1 < m + 2 by omega]
        · have h' : i + 1 < m + 2 ↔ m = i := by omega
          simp only [h, if_false, he, h']
          split
          · rename_i hmi
            subst m
            rfl
          · rfl

private theorem one_mul_perm {n : Nat} (p : Perm n) : Perm.mul (Perm.one n) p = p :=
  perm_ext fun _ => rfl

private theorem simple_sq {n i : Nat} (hi : i + 1 < n) :
    Perm.mul (Perm.simpleRefl n i hi) (Perm.simpleRefl n i hi) = Perm.one n :=
  perm_ext (Perm.simpleRefl n i hi).left_inv

private theorem one_ne_simple {n i : Nat} (hi : i + 1 < n) :
    Perm.one n ≠ Perm.simpleRefl n i hi := by
  intro h
  have he := congrArg invLen h
  rw [invLen_one, invLen_simple] at he
  omega

private theorem r_simple {n i : Nat} (hi : i + 1 < n) :
    klR (Perm.one n) (Perm.simpleRefl n i hi) 1 = 1 := by
  have hd := simple_descent_aux hi n (Nat.le_refl n)
  rw [if_pos hi] at hd
  have hws : swapRight (Perm.simpleRefl n i hi) i hi = Perm.one n := simple_sq hi
  have hys : swapRight (Perm.one n) i hi = Perm.simpleRefl n i hi := one_mul_perm _
  have hn : ¬ ((Perm.one n).toFun ⟨i + 1, hi⟩).val <
      ((Perm.one n).toFun ⟨i, by omega⟩).val := by
    change ¬ i + 1 < i
    omega
  simp [klR, invLen_simple, klRAux, one_bruhat, one_ne_simple hi, (one_ne_simple hi).symm,
    hd, hn, hws, hys, polyAdd, polyShift1, polyMulQSub1, polyOne, polyZero]

private theorem kl_one_simple {n i : Nat} (hi : i + 1 < n) {P : Perm n → Perm n → Poly}
    (hP : IsKLFamily n P) : P (Perm.one n) (Perm.simpleRefl n i hi) = polyOne := by
  let e := Perm.one n
  let s := Perm.simpleRefl n i hi
  have helen : invLen e = 0 := invLen_one n
  have hslen : invLen s = 1 := invLen_simple hi
  have hlt : bruhatLt e s = true := by simp [bruhatLt, helen, hslen, show bruhatLe e s = true from one_bruhat s]
  have hdeg (k : Nat) (hk : 0 < k) : P e s k = 0 :=
    hP.deg_bound e s hlt k (by rw [helen, hslen]; omega)
  have hrhs : klRhs n P e s 1 = 1 := by
    rw [klRhs, listIntSum, ← List.sum_eq_foldr, ← List.sum_toFinset _ (allPerms_nodup n)]
    rw [Finset.sum_eq_single_of_mem s (List.mem_toFinset.mpr (mem_allPerms s))]
    · simp only [hlt, decide_true, Bool.true_or, Bool.and_self, if_true]
      rw [show P s s = polyOne from funext (hP.diag s)]
      change klR e s 0 * polyOne 1 + (klR e s 1 * polyOne 0 + 0) = 1
      simp [polyOne, show klR e s 1 = 1 from r_simple hi]
    · intro z _ hne
      split
      · rename_i h
        have hh := Bool.and_eq_true_iff.mp h
        have hz : bruhatLt z s = true := by simpa [hne] using hh.2
        rcases below_simple hi z (Bool.and_eq_true_iff.mp hz).1 with he | he
        · subst z
          have hfalse : bruhatLt e e = true := hh.1
          simp [bruhatLt] at hfalse
        · exact (hne he).elim
      · rfl
  have hb := hP.bar_inv e s hlt 1
  have hgap : invLen s - invLen e = 1 := by rw [helen, hslen]
  have h0 : P e s 0 = 1 := by
    simpa [polySub, polyRev, hgap, hdeg 1 Nat.zero_lt_one, hrhs] using hb
  change P e s = polyOne
  funext k
  cases k with
  | zero => simpa [polyOne] using h0
  | succ k => rw [hdeg _ (Nat.zero_lt_succ k)]; simp [polyOne]

private theorem basis_shift {n : Nat} {K : Type} [Field K] (a b w : Perm n) :
    algBasis (K := K) b (Perm.mul (Perm.inv a) w) = algBasis (Perm.mul a b) w := by
  have he : Perm.mul (Perm.inv a) w = b ↔ w = Perm.mul a b := by
    constructor
    · intro h
      apply perm_ext
      intro j
      have h' := congrArg (fun p : Perm n => a.toFun (p.toFun j)) h
      simpa [Perm.mul, Perm.inv, a.right_inv] using h'
    · rintro rfl
      apply perm_ext
      intro j
      exact a.left_inv (b.toFun j)
  simp [algBasis, he]

private theorem mul_one_perm {n : Nat} (p : Perm n) : Perm.mul p (Perm.one n) = p :=
  perm_ext fun _ => rfl

private theorem square_at_simple {n i : Nat} (hi : i + 1 < n) {K : Type} [Field K] (a : K) :
    let e := Perm.one n
    let s := Perm.simpleRefl n i hi
    let f : GroupAlg n K := fun w => a * algBasis e w + algBasis s w
    algMul f f = fun w => (a * a + 1) * algBasis e w + (a + a) * algBasis s w := by
  dsimp only
  let e := Perm.one n
  let s := Perm.simpleRefl n i hi
  let f : GroupAlg n K := fun w => a * algBasis e w + algBasis s w
  have hne : e ≠ s := one_ne_simple hi
  funext w
  change algMul f f w = (a * a + 1) * algBasis e w + (a + a) * algBasis s w
  unfold algMul
  rw [algSum_finset _ (allPerms_nodup n)]
  let A := (allPerms n).toFinset
  have hmem (p : Perm n) : p ∈ A := List.mem_toFinset.mpr (mem_allPerms p)
  change (∑ u ∈ A, f u * f (Perm.mul (Perm.inv u) w)) = _
  rw [← Finset.sum_erase_add A _ (hmem e),
    ← Finset.sum_erase_add (A.erase e) _ (Finset.mem_erase.mpr ⟨hne.symm, hmem s⟩)]
  have hzero : (∑ u ∈ (A.erase e).erase s, f u * f (Perm.mul (Perm.inv u) w)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have hs := (Finset.mem_erase.mp hu).1
    have he := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
    simp [f, algBasis, hs, he]
  rw [hzero, zero_add]
  have hfe : f e = a := by simp [f, algBasis, hne]
  have hfs : f s = 1 := by simp [f, algBasis, hne.symm]
  rw [hfe, hfs]
  simp only [f, basis_shift, show Perm.mul e e = e from one_mul_perm e,
    show Perm.mul e s = s from one_mul_perm s, show Perm.mul s e = s from mul_one_perm s,
    show Perm.mul s s = e from simple_sq hi]
  ring

private theorem simple_results {n : Nat} {K : Type} [Field K] {P : Perm n → Perm n → Poly}
    (hP : IsKLFamily n P) (i : Nat) (hi : i + 1 < n) :
      let e : Perm n := Perm.one n
      let s : Perm n := Perm.simpleRefl n i hi
      klBasisC' n (K := K) P s = algAdd (algBasis e) (algBasis s) ∧
      klBasisC n (K := K) P s = algSub (algBasis s) (algBasis e) ∧
      algMul (klBasisC' n (K := K) P s) (klBasisC' n (K := K) P s) =
        algSmul (2 : K) (klBasisC' n (K := K) P s) ∧
      algMul (klBasisC n (K := K) P s) (klBasisC n (K := K) P s) =
        algSmul (-2 : K) (klBasisC n (K := K) P s) := by
  dsimp only
  let e := Perm.one n
  let s := Perm.simpleRefl n i hi
  have hne : e ≠ s := one_ne_simple hi
  have heval : polyEvalOne (invLen s) (P e s) = 1 := by
    rw [show P e s = polyOne from kl_one_simple hi hP, eval_one]
  have hrefl : bruhatLe s s = true := bruhat_refl s
  have hle : bruhatLe e s = true := one_bruhat s
  have hslen : invLen s = 1 := invLen_simple hi
  have helen : invLen e = 0 := invLen_one n
  have hsign : signPow (invLen s + invLen e) = -1 := by
    norm_num [hslen, helen, signPow]
  have hb (y : Perm n) :
      klBasisC' n (K := K) P s y = algAdd (algBasis e) (algBasis s) y ∧
      klBasisC n (K := K) P s y = algSub (algBasis s) (algBasis e) y := by
    by_cases h : bruhatLe y s = true
    · rcases below_simple hi y h with hy | hy
      · rw [show y = e from hy]
        norm_num [klBasisC', klBasisC, hle, heval, hsign, algAdd, algSub, algBasis, hne]
      · rw [show y = s from hy]
        rw [(basis_entries (K := K) hP s).1, (basis_entries (K := K) hP s).2.1]
        simp [algAdd, algSub, algBasis, hne.symm]
    · have h' := Bool.eq_false_iff.mpr h
      have he : y ≠ e := fun hy => h (hy ▸ hle)
      have hs : y ≠ s := fun hy => h (hy ▸ hrefl)
      simp [klBasisC', klBasisC, h', algAdd, algSub, algBasis, he, hs]
  have hplus := funext fun y => (hb y).1
  have hminus := funext fun y => (hb y).2
  change klBasisC' n (K := K) P s = algAdd (algBasis e) (algBasis s) ∧
    klBasisC n (K := K) P s = algSub (algBasis s) (algBasis e) ∧ _ ∧ _
  refine ⟨hplus, hminus, ?_, ?_⟩
  · have hf : algAdd (algBasis (K := K) e) (algBasis s) =
        fun w => (1 : K) * algBasis e w + algBasis s w := by
      funext w
      simp [algAdd]
    rw [hplus, hf, square_at_simple hi]
    funext w
    dsimp [algSmul]
    ring
  · have hf : algSub (algBasis (K := K) s) (algBasis e) =
        fun w => (-1 : K) * algBasis e w + algBasis s w := by
      funext w
      simp [algSub, sub_eq_add_neg, add_comm]
    rw [hminus, hf, square_at_simple hi]
    funext w
    dsimp [algSmul]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_249940.main := by
  refine ⟨?_, ?_, ?_, ?_, small_results⟩
  · intro n K _ P hP w
    exact basis_entries hP w
  · intro n K _ P hP f
    exact ⟨triangular_basis _ (fun w => (basis_entries hP w).1)
        (fun y w h => ((basis_entries hP w).2.2 y h).1) f,
      triangular_basis _ (fun w => (basis_entries hP w).2.1)
        (fun y w h => ((basis_entries hP w).2.2 y h).2) f⟩
  · intro n K _ P _ w
    exact sign_basis P w
  · intro n K _ P hP i hi
    exact simple_results (K := K) hP i hi
