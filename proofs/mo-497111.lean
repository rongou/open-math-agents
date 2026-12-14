import OMAStatements.S_mo_497111

namespace MO497111Proof

open OMA.S_mo_497111

lemma guess_eq {n : ℕ} (S : Strategy n) (w : Equiv.Perm (Fin n)) (k : ℕ) :
    guess S w k = S k (fun j => Finset.univ.filter (fun i => guess S w j.1 i = w i)) := by
  rw [guess]

/-! ### Part 1: Upper bound via CircularShift -/

def shiftFin (m : ℕ) : Equiv.Perm (Fin m) where
  toFun i :=
    if h : i.1 + 1 < m then ⟨i.1 + 1, h⟩
    else ⟨0, Nat.pos_of_ne_zero (by intro hm; subst hm; exact Fin.elim0 i)⟩
  invFun i :=
    if h : 0 < i.1 then ⟨i.1 - 1, by omega⟩
    else ⟨m - 1, by
      have hm : 0 < m := Nat.pos_of_ne_zero (by intro hm; subst hm; exact Fin.elim0 i)
      omega⟩
  left_inv i := by
    cases i with | mk iv hi =>
    ext
    dsimp only
    by_cases h1 : iv + 1 < m
    · have h2 : 0 < iv + 1 := by omega
      simp only [dif_pos h1, dif_pos h2]; omega
    · simp only [dif_neg h1, dif_neg (by omega : ¬ 0 < 0)]; omega
  right_inv i := by
    cases i with | mk iv hi =>
    ext
    dsimp only
    by_cases h1 : 0 < iv
    · have h2 : iv - 1 + 1 < m := by omega
      simp only [dif_pos h1, dif_pos h2]; omega
    · have h2 : ¬ (m - 1 + 1 < m) := by omega
      simp only [dif_neg h1, dif_neg h2]; omega

def circShiftPerm {n : ℕ} (F : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  let U : Finset (Fin n) := Finset.univ \ F
  let e : Fin U.card ≃o {x // x ∈ U} := U.orderIsoOfFin rfl
  Equiv.Perm.ofSubtype (e.toEquiv.permCongr (shiftFin U.card))

def circShiftStep {n : ℕ} (g : Equiv.Perm (Fin n)) (F : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  g * (circShiftPerm F)⁻¹

def circShiftStrat {n : ℕ} : Strategy n
  | 0, _ => 1
  | k + 1, hist => circShiftStep (circShiftStrat k (fun j => hist j.castSucc)) (hist (Fin.last k))

lemma guess_circShift_zero {n : ℕ} (w : Equiv.Perm (Fin n)) :
    guess circShiftStrat w 0 = 1 := by
  rw [guess_eq]; rfl

lemma guess_circShift_succ {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    guess circShiftStrat w (k + 1) =
      circShiftStep (guess circShiftStrat w k)
        (Finset.univ.filter (fun i => guess circShiftStrat w k i = w i)) := by
  rw [guess_eq]
  simp only [circShiftStrat]
  congr 1
  rw [guess_eq]
  rfl

def rightSet {n : ℕ} (g w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => w⁻¹ v < g⁻¹ v)

lemma rightSet_eq_empty_iff {n : ℕ} (g w : Equiv.Perm (Fin n)) :
    rightSet g w = ∅ ↔ g = w := by
  constructor
  · intro h
    have hle : ∀ v : Fin n, (g⁻¹ v).1 ≤ (w⁻¹ v).1 := by
      intro v
      have hv : v ∉ rightSet g w := by rw [h]; simp
      simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      exact hv
    have hsum : ∑ v : Fin n, (g⁻¹ v).1 = ∑ v : Fin n, (w⁻¹ v).1 := by
      rw [Equiv.sum_comp g⁻¹ (fun x : Fin n => x.1), Equiv.sum_comp w⁻¹ (fun x : Fin n => x.1)]
    have heq : ∀ v ∈ (Finset.univ : Finset (Fin n)), (g⁻¹ v).1 = (w⁻¹ v).1 :=
      (Finset.sum_eq_sum_iff_of_le (fun v _ => hle v)).mp hsum
    have hinv : g⁻¹ = w⁻¹ := by
      ext v
      exact heq v (Finset.mem_univ v)
    exact inv_injective hinv
  · rintro rfl
    ext v
    simp [rightSet]

lemma rightSet_circShiftStep {n : ℕ} (g w : Equiv.Perm (Fin n)) (hne : g ≠ w) :
    let F := Finset.univ.filter (fun i => g i = w i)
    (rightSet (circShiftStep g F) w).card = (rightSet g w).card - 1 := by
  intro F
  set U : Finset (Fin n) := Finset.univ \ F with hU_def
  set e : Fin U.card ≃o {x // x ∈ U} := U.orderIsoOfFin rfl
  have hU_mem : ∀ i : Fin n, i ∈ U ↔ g i ≠ w i := by
    intro i; simp [hU_def, F]
  have hU_nonempty : U.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext i
    have hi : i ∉ U := by rw [h]; simp
    have hgi : g i = w i := not_not.mp ((hU_mem i).not.mp hi)
    exact congrArg Fin.val hgi
  have hU_pos : 0 < U.card := Finset.card_pos.mpr hU_nonempty
  set lastIdx : Fin U.card := ⟨U.card - 1, Nat.sub_lt hU_pos Nat.one_pos⟩
  set aLast : Fin n := (e lastIdx).1
  set v0 : Fin n := g aLast
  have haLast_mem : aLast ∈ U := (e lastIdx).2
  have hv0_winv_mem : w⁻¹ v0 ∈ U := by
    rw [hU_mem]
    intro heq
    have h1 : w (w⁻¹ v0) = v0 := Equiv.apply_symm_apply w v0
    rw [← heq] at h1
    have h2 : w⁻¹ v0 = aLast := g.injective h1
    have h3 : g aLast = w aLast := by rw [← h2]; exact heq
    exact (hU_mem aLast).mp haLast_mem h3
  have hv0_winv_ne : w⁻¹ v0 ≠ aLast := by
    intro h
    have h1 : w aLast = v0 := by rw [← h]; exact Equiv.apply_symm_apply w v0
    exact (hU_mem aLast).mp haLast_mem h1.symm
  have hstep_inv : ∀ v : Fin n, (circShiftStep g F)⁻¹ v = circShiftPerm F (g⁻¹ v) := by
    intro v
    simp [circShiftStep, Equiv.Perm.mul_apply]
  have hperm_mem : ∀ (x : Fin n) (hx : x ∈ U),
      circShiftPerm F x = (e (shiftFin U.card (e.symm ⟨x, hx⟩))).1 := by
    intro x hx
    simp only [circShiftPerm]
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    rfl
  have hperm_not_mem : ∀ (x : Fin n) (hx : x ∉ U), circShiftPerm F x = x := by
    intro x hx
    simp only [circShiftPerm]
    exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx
  have hv0_in : v0 ∈ rightSet g w := by
    simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hgv0 : g⁻¹ v0 = aLast := Equiv.symm_apply_apply g aLast
    rw [hgv0]
    have hle : w⁻¹ v0 ≤ aLast := by
      have hidx : e.symm ⟨w⁻¹ v0, hv0_winv_mem⟩ ≤ lastIdx := by
        change (e.symm ⟨w⁻¹ v0, hv0_winv_mem⟩).1 ≤ U.card - 1
        omega
      have hmono : e (e.symm ⟨w⁻¹ v0, hv0_winv_mem⟩) ≤ e lastIdx := e.monotone hidx
      simpa [aLast] using Subtype.mk_le_mk.mp (by simpa using hmono)
    exact lt_of_le_of_ne hle hv0_winv_ne
  have hEq : rightSet (circShiftStep g F) w = (rightSet g w).erase v0 := by
    ext v
    simp only [Finset.mem_erase, rightSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hstep_inv]
    by_cases hv : v = v0
    · subst hv
      simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_lt]
      have hgv0 : g⁻¹ v0 = aLast := Equiv.symm_apply_apply g aLast
      rw [hgv0, hperm_mem aLast haLast_mem]
      have hsym : e.symm ⟨aLast, haLast_mem⟩ = lastIdx := e.symm_apply_apply lastIdx
      rw [hsym]
      have hsh : shiftFin U.card lastIdx = ⟨0, hU_pos⟩ := by
        ext
        have hnot : ¬ (U.card - 1 + 1 < U.card) := by omega
        simp [shiftFin, lastIdx, hnot]
      rw [hsh]
      have hidx : (⟨0, hU_pos⟩ : Fin U.card) ≤ e.symm ⟨w⁻¹ v0, hv0_winv_mem⟩ := Nat.zero_le _
      have hmono : e ⟨0, hU_pos⟩ ≤ e (e.symm ⟨w⁻¹ v0, hv0_winv_mem⟩) := e.monotone hidx
      have hmono' : (e ⟨0, hU_pos⟩).1 ≤ (e (e.symm ⟨w⁻¹ v0, hv0_winv_mem⟩)).1 := hmono
      simpa using hmono'
    · simp only [hv, ne_eq, not_false_eq_true, true_and]
      by_cases hmem : g⁻¹ v ∈ U
      · rw [hperm_mem (g⁻¹ v) hmem]
        set idx := e.symm ⟨g⁻¹ v, hmem⟩
        have hidx_ne : idx ≠ lastIdx := by
          intro h
          apply hv
          have : (⟨g⁻¹ v, hmem⟩ : {x // x ∈ U}) = e lastIdx := by
            rw [← h]; exact (e.apply_symm_apply _).symm
          have h1 : g⁻¹ v = aLast := congrArg Subtype.val this
          have h2 : g (g⁻¹ v) = g aLast := congrArg g h1
          simpa [v0] using h2
        have hlt : idx.1 + 1 < U.card := by
          have := idx.2
          have : idx.1 ≠ U.card - 1 := fun h => hidx_ne (Fin.ext h)
          omega
        have hsh : shiftFin U.card idx = ⟨idx.1 + 1, hlt⟩ := by
          ext; simp [shiftFin, hlt]
        rw [hsh]
        have hwinv_mem : w⁻¹ v ∈ U := by
          rw [hU_mem]
          intro heq
          have h1 : w (w⁻¹ v) = v := Equiv.apply_symm_apply w v
          rw [← heq] at h1
          have h2 : w⁻¹ v = g⁻¹ v := g.injective (by rw [h1]; exact (Equiv.apply_symm_apply g v).symm)
          rw [h2] at heq
          exact (hU_mem (g⁻¹ v)).mp hmem heq
        have hwinv_ne : w⁻¹ v ≠ g⁻¹ v := by
          intro h
          have h1 : w (g⁻¹ v) = v := by rw [← h]; exact Equiv.apply_symm_apply w v
          have h2 : g (g⁻¹ v) = w (g⁻¹ v) := by rw [h1]; exact Equiv.apply_symm_apply g v
          exact (hU_mem (g⁻¹ v)).mp hmem h2
        set widx := e.symm ⟨w⁻¹ v, hwinv_mem⟩
        have h1 : w⁻¹ v < g⁻¹ v ↔ widx < idx := by
          rw [← e.lt_iff_lt]
          change w⁻¹ v < g⁻¹ v ↔ (e widx).1 < (e idx).1
          simp [widx, idx]
        have h2 : w⁻¹ v < (e ⟨idx.1 + 1, hlt⟩).1 ↔ widx < ⟨idx.1 + 1, hlt⟩ := by
          rw [← e.lt_iff_lt]
          change w⁻¹ v < (e ⟨idx.1 + 1, hlt⟩).1 ↔ (e widx).1 < (e ⟨idx.1 + 1, hlt⟩).1
          simp [widx]
        rw [h1, h2]
        have hne_idx : widx ≠ idx := by
          intro h
          apply hwinv_ne
          have := congrArg (fun z => (e z).1) h
          simpa [widx, idx] using this
        have hne_val : widx.1 ≠ idx.1 := fun h => hne_idx (Fin.ext h)
        constructor
        · intro h
          change widx.1 < idx.1
          change widx.1 < idx.1 + 1 at h
          omega
        · intro h
          change widx.1 < idx.1 + 1
          change widx.1 < idx.1 at h
          omega
      · rw [hperm_not_mem (g⁻¹ v) hmem]
  rw [hEq, Finset.card_erase_of_mem hv0_in]

lemma rightSet_circShift_card {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ)
    (hk : k ≤ (rightSet 1 w).card) :
    (rightSet (guess circShiftStrat w k) w).card = (rightSet 1 w).card - k := by
  induction k with
  | zero => simp [guess_circShift_zero]
  | succ k ih =>
    have hk' : k ≤ (rightSet 1 w).card := by omega
    have hcard := ih hk'
    have hne : guess circShiftStrat w k ≠ w := by
      intro heq
      have hempty := (rightSet_eq_empty_iff _ w).mpr heq
      rw [hempty, Finset.card_empty] at hcard
      omega
    rw [guess_circShift_succ, rightSet_circShiftStep _ w hne, hcard]
    omega

lemma solvesAll_circShift {n : ℕ} : SolvesAll (circShiftStrat (n := n)) := by
  intro w
  refine ⟨(rightSet 1 w).card, ?_⟩
  rw [← rightSet_eq_empty_iff, ← Finset.card_eq_zero]
  have := rightSet_circShift_card w (rightSet 1 w).card le_rfl
  omega

lemma numGuesses_circShift {n : ℕ} (w : Equiv.Perm (Fin n)) :
    numGuesses circShiftStrat solvesAll_circShift w = (rightSet 1 w).card + 1 := by
  unfold numGuesses
  congr 1
  rw [Nat.find_eq_iff]
  constructor
  · rw [← rightSet_eq_empty_iff, ← Finset.card_eq_zero]
    have := rightSet_circShift_card w (rightSet 1 w).card le_rfl
    omega
  · intro m hm heq
    have hempty := (rightSet_eq_empty_iff _ w).mpr heq
    have hcard := rightSet_circShift_card w m (le_of_lt hm)
    rw [hempty, Finset.card_empty] at hcard
    omega

lemma sum_rightSet_one {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ w : Equiv.Perm (Fin n), (rightSet 1 w).card = (n - 1) * Nat.factorial n := by
  have h1 : ∑ w : Equiv.Perm (Fin n), (rightSet 1 w).card =
      ∑ w : Equiv.Perm (Fin n), (Finset.univ.filter (fun v : Fin n => w v < v)).card := by
    refine Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      (fun w : Equiv.Perm (Fin n) => (Finset.univ.filter (fun v : Fin n => w v < v)).card)
  rw [h1]
  have hswap : ∑ w : Equiv.Perm (Fin n), (Finset.univ.filter (fun v : Fin n => w v < v)).card =
      ∑ v : Fin n, ∑ u : Fin n, if u < v then
        (Finset.univ.filter (fun w : Equiv.Perm (Fin n) => w v = u)).card else 0 := by
    trans ∑ w : Equiv.Perm (Fin n), ∑ v : Fin n, ∑ u : Fin n, if u < v ∧ w v = u then 1 else 0
    · congr 1; ext w
      rw [Finset.card_filter]
      congr 1; ext v
      split_ifs with h
      · rw [Finset.sum_eq_single (w v)]
        · simp [h]
        · intro u _ hu; simp [Ne.symm hu]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · symm; apply Finset.sum_eq_zero
        intro u _
        split_ifs with hu
        · exact absurd (hu.2 ▸ hu.1) h
        · rfl
    · rw [Finset.sum_comm]
      congr 1; ext v
      rw [Finset.sum_comm]
      congr 1; ext u
      split_ifs with h
      · rw [Finset.card_filter]
        congr 1; ext w; simp [h]
      · simp [h]
  rw [hswap]
  have hfiber : ∀ v u : Fin n,
      (Finset.univ.filter (fun w : Equiv.Perm (Fin n) => w v = u)).card =
        (Finset.univ.filter (fun w : Equiv.Perm (Fin n) => w ⟨0, hn⟩ = ⟨0, hn⟩)).card := by
    intro v u
    refine Finset.card_bij (fun w _ => Equiv.swap u ⟨0, hn⟩ * w * Equiv.swap v ⟨0, hn⟩) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      simp [Equiv.Perm.mul_apply, hw]
    · intro w1 _ w2 _ heq
      have := congrArg (fun x => Equiv.swap u ⟨0, hn⟩ * x * Equiv.swap v ⟨0, hn⟩) heq
      simpa [mul_assoc] using this
    · intro w hw
      refine ⟨Equiv.swap u ⟨0, hn⟩ * w * Equiv.swap v ⟨0, hn⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simp [Equiv.Perm.mul_apply, hw]
      · simp [mul_assoc]
  set c := (Finset.univ.filter (fun w : Equiv.Perm (Fin n) => w ⟨0, hn⟩ = ⟨0, hn⟩)).card
  have hnc : n * c = Nat.factorial n := by
    have hsum_u : ∑ u : Fin n, (Finset.univ.filter (fun w : Equiv.Perm (Fin n) => w ⟨0, hn⟩ = u)).card =
        Fintype.card (Equiv.Perm (Fin n)) := by
      rw [← Finset.card_biUnion]
      · have : (Finset.univ.biUnion fun u : Fin n =>
            Finset.univ.filter (fun w : Equiv.Perm (Fin n) => w ⟨0, hn⟩ = u)) = Finset.univ := by
          ext w; simp
        rw [this, Finset.card_univ]
      · intro u1 _ u2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
        exact hne (hw1.symm.trans hw2)
    have hconst : ∑ u : Fin n, (Finset.univ.filter (fun w : Equiv.Perm (Fin n) => w ⟨0, hn⟩ = u)).card =
        n * c := by
      simp_rw [hfiber]
      simp [c]
    rw [← hconst, hsum_u, Fintype.card_perm, Fintype.card_fin]
  have hsum_v : ∑ v : Fin n, ∑ u : Fin n, (if u < v then c else 0) =
      (∑ v : Fin n, v.1) * c := by
    rw [Finset.sum_mul]
    congr 1; ext v
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1
    have hIio : Finset.univ.filter (fun u : Fin n => u < v) = Finset.Iio v := by
      ext u; simp
    rw [hIio, Fin.card_Iio]
  simp_rw [hfiber]
  rw [hsum_v]
  have htri : 2 * ∑ v : Fin n, v.1 = n * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun x => x) n]
    have := Finset.sum_range_id_mul_two n
    omega
  calc 2 * ((∑ v : Fin n, v.1) * c)
      = (2 * ∑ v : Fin n, v.1) * c := by ring
    _ = (n * (n - 1)) * c := by rw [htri]
    _ = (n - 1) * (n * c) := by ring
    _ = (n - 1) * Nat.factorial n := by rw [hnc]

lemma upper_bound {n : ℕ} (hn : 1 ≤ n) :
    ∃ (S : Strategy n) (hS : SolvesAll S),
      2 * ∑ w : Equiv.Perm (Fin n), numGuesses S hS w = (n + 1) * Nat.factorial n := by
  refine ⟨circShiftStrat, solvesAll_circShift, ?_⟩
  simp_rw [numGuesses_circShift]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, smul_eq_mul, mul_one, mul_add, sum_rightSet_one hn]
  have : n - 1 + 2 = n + 1 := by omega
  calc (n - 1) * n.factorial + 2 * n.factorial
      = (n - 1 + 2) * n.factorial := by ring
    _ = (n + 1) * n.factorial := by rw [this]

/-! ### Part 2: Lower bound via history polynomials and descent monomials -/

def histOf {n : ℕ} (S : Strategy n) (w : Equiv.Perm (Fin n)) (d : ℕ) : Fin d → Finset (Fin n) :=
  fun j => Finset.univ.filter (fun i => guess S w j.1 i = w i)

def Feasible {n : ℕ} (S : Strategy n) (d : ℕ) : Finset (Fin d → Finset (Fin n)) :=
  Finset.univ.image (fun w => histOf S w d)

lemma guess_eq_of_histOf_eq {n : ℕ} (S : Strategy n) (w1 w2 : Equiv.Perm (Fin n)) (d : ℕ)
    (h : histOf S w1 d = histOf S w2 d) :
    ∀ k ≤ d, guess S w1 k = guess S w2 k := by
  intro k hk
  rw [guess_eq, guess_eq]
  congr 1
  ext j i
  have hj : j.1 < d := lt_of_lt_of_le j.2 hk
  have hmem := congrFun h ⟨j.1, hj⟩
  simpa [histOf] using congrArg (fun s => i ∈ s) hmem

lemma solves_within_le_feasible {n : ℕ} (S : Strategy n) (hS : SolvesAll S) (d : ℕ) :
    (Finset.univ.filter (fun w => numGuesses S hS w ≤ d + 1)).card ≤ (Feasible S d).card := by
  refine Finset.card_le_card_of_injOn (fun w => histOf S w d) ?_ ?_
  · intro w _
    exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
  · intro w1 hw1 w2 hw2 heq
    rw [Finset.mem_coe, Finset.mem_filter] at hw1 hw2
    have hw1' : numGuesses S hS w1 ≤ d + 1 := hw1.2
    have hw2' : numGuesses S hS w2 ≤ d + 1 := hw2.2
    unfold numGuesses at hw1' hw2'
    dsimp only at heq
    set k1 := Nat.find (hS w1)
    set k2 := Nat.find (hS w2)
    have hk1 : k1 ≤ d := by omega
    have hk2 : k2 ≤ d := by omega
    have hg1 : guess S w1 k1 = w1 := Nat.find_spec (hS w1)
    have hg2 : guess S w2 k2 = w2 := Nat.find_spec (hS w2)
    have hk_eq : k1 = k2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hk1d : k1 < d := lt_of_lt_of_le hlt hk2
        have hhist : histOf S w1 d ⟨k1, hk1d⟩ = histOf S w2 d ⟨k1, hk1d⟩ := congrFun heq ⟨k1, hk1d⟩
        have hall1 : histOf S w1 d ⟨k1, hk1d⟩ = Finset.univ := by
          ext i; simp [histOf, hg1]
        rw [hall1] at hhist
        have hg2k1 : guess S w2 k1 = w2 := by
          ext i
          have : i ∈ histOf S w2 d ⟨k1, hk1d⟩ := by rw [← hhist]; exact Finset.mem_univ i
          simp only [histOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact congrArg Fin.val this
        exact Nat.find_min (hS w2) hlt hg2k1
      · have hk2d : k2 < d := lt_of_lt_of_le hgt hk1
        have hhist : histOf S w1 d ⟨k2, hk2d⟩ = histOf S w2 d ⟨k2, hk2d⟩ := congrFun heq ⟨k2, hk2d⟩
        have hall2 : histOf S w2 d ⟨k2, hk2d⟩ = Finset.univ := by
          ext i; simp [histOf, hg2]
        rw [hall2] at hhist
        have hg1k2 : guess S w1 k2 = w1 := by
          ext i
          have : i ∈ histOf S w1 d ⟨k2, hk2d⟩ := by rw [hhist]; exact Finset.mem_univ i
          simp only [histOf, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact congrArg Fin.val this
        exact Nat.find_min (hS w1) hgt hg1k2
    have hguess := guess_eq_of_histOf_eq S w1 w2 d heq k1 hk1
    rw [← hg1, hguess, hk_eq, hg2]

noncomputable def witnessOf {n : ℕ} (S : Strategy n) (d : ℕ)
    (U : {U // U ∈ Feasible S d}) : Equiv.Perm (Fin n) :=
  Classical.choose (Finset.mem_image.mp U.2)

lemma histOf_witnessOf {n : ℕ} (S : Strategy n) (d : ℕ) (U : {U // U ∈ Feasible S d}) :
    histOf S (witnessOf S d U) d = U.1 :=
  (Classical.choose_spec (Finset.mem_image.mp U.2)).2

noncomputable def histPoly {n : ℕ} (S : Strategy n) (d : ℕ)
    (U : {U // U ∈ Feasible S d}) (τ : Equiv.Perm (Fin n)) : ℚ :=
  ∏ j : Fin d, ∏ i ∈ Finset.univ \ U.1 j,
    (((τ i : ℕ) : ℚ) - ((guess S (witnessOf S d U) j.1 i : ℕ) : ℚ))

lemma histPoly_self_ne_zero {n : ℕ} (S : Strategy n) (d : ℕ) (U : {U // U ∈ Feasible S d}) :
    histPoly S d U (witnessOf S d U) ≠ 0 := by
  unfold histPoly
  rw [Finset.prod_ne_zero_iff]
  intro j _
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
  rw [← histOf_witnessOf S d U] at hi
  simp only [histOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  intro hzero
  have hsub : ((witnessOf S d U i : ℕ) : ℚ) = ((guess S (witnessOf S d U) j.1 i : ℕ) : ℚ) :=
    sub_eq_zero.mp hzero
  have hnat : (witnessOf S d U i : ℕ) = (guess S (witnessOf S d U) j.1 i : ℕ) :=
    Nat.cast_injective hsub
  exact hi (Fin.ext hnat.symm)

lemma linearIndependent_histPoly {n : ℕ} (S : Strategy n) (d : ℕ) :
    LinearIndependent ℚ (histPoly S d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hne
  push_neg at hne
  set T : Finset {U // U ∈ Feasible S d} := Finset.univ.filter (fun U => c U ≠ 0)
  have hT : T.Nonempty := by
    rcases hne with ⟨U, hU⟩
    exact ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩⟩
  let key : {U // U ∈ Feasible S d} → Lex (Fin d → ℕ) := fun U => toLex (fun j => (U.1 j).card)
  obtain ⟨U0, hU0_mem, hU0_max⟩ := Finset.exists_max_image T key hT
  have hc0 : c U0 ≠ 0 := (Finset.mem_filter.mp hU0_mem).2
  have heval : ∑ U : {U // U ∈ Feasible S d}, c U * histPoly S d U (witnessOf S d U0) = 0 := by
    have := congrFun hc (witnessOf S d U0)
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hother : ∀ U : {U // U ∈ Feasible S d}, U ≠ U0 → c U * histPoly S d U (witnessOf S d U0) = 0 := by
    intro U hneU
    by_cases hcU : c U = 0
    · simp [hcU]
    · have hUT : U ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ U, hcU⟩
      have hle : key U ≤ key U0 := hU0_max U hUT
      suffices hzero : histPoly S d U (witnessOf S d U0) = 0 by simp [hzero]
      by_contra hnz
      have hdiff_ne : (Finset.univ.filter (fun j : Fin d => U.1 j ≠ U0.1 j)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hneU
        apply Subtype.ext
        ext j
        have hj : j ∉ Finset.univ.filter (fun j : Fin d => U.1 j ≠ U0.1 j) := by rw [hemp]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        rw [hj]
      set s : Fin d := (Finset.univ.filter (fun j : Fin d => U.1 j ≠ U0.1 j)).min' hdiff_ne
      have hs_ne : U.1 s ≠ U0.1 s := (Finset.mem_filter.mp (Finset.min'_mem _ hdiff_ne)).2
      have hprev : ∀ j : Fin d, j < s → U.1 j = U0.1 j := by
        intro j hjs
        by_contra hne_j
        have hj_mem : j ∈ Finset.univ.filter (fun j : Fin d => U.1 j ≠ U0.1 j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
        exact not_le_of_gt hjs (Finset.min'_le _ j hj_mem)
      have hhist_s : histOf S (witnessOf S d U) s.1 = histOf S (witnessOf S d U0) s.1 := by
        ext j i
        have hj : j.1 < d := lt_trans j.2 s.2
        have hlt : (⟨j.1, hj⟩ : Fin d) < s := j.2
        have heqj := hprev ⟨j.1, hj⟩ hlt
        have h1 : histOf S (witnessOf S d U) d ⟨j.1, hj⟩ = U.1 ⟨j.1, hj⟩ :=
          congrFun (histOf_witnessOf S d U) ⟨j.1, hj⟩
        have h2 : histOf S (witnessOf S d U0) d ⟨j.1, hj⟩ = U0.1 ⟨j.1, hj⟩ :=
          congrFun (histOf_witnessOf S d U0) ⟨j.1, hj⟩
        change i ∈ histOf S (witnessOf S d U) d ⟨j.1, hj⟩ ↔
          i ∈ histOf S (witnessOf S d U0) d ⟨j.1, hj⟩
        rw [h1, h2, heqj]
      have hguess_s : guess S (witnessOf S d U) s.1 = guess S (witnessOf S d U0) s.1 :=
        guess_eq_of_histOf_eq S (witnessOf S d U) (witnessOf S d U0) s.1 hhist_s s.1 le_rfl
      have hsub : U0.1 s ⊆ U.1 s := by
        intro i hi0
        by_contra hi
        have hprod_nz : ∏ i ∈ Finset.univ \ U.1 s,
            (((witnessOf S d U0 i : ℕ) : ℚ) - ((guess S (witnessOf S d U) s.1 i : ℕ) : ℚ)) ≠ 0 := by
          unfold histPoly at hnz
          exact (Finset.prod_ne_zero_iff.mp hnz) s (Finset.mem_univ s)
        have hfac_nz := (Finset.prod_ne_zero_iff.mp hprod_nz) i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
        rw [← histOf_witnessOf S d U0] at hi0
        simp only [histOf, Finset.mem_filter, Finset.mem_univ, true_and] at hi0
        rw [hguess_s, hi0, sub_self] at hfac_nz
        exact hfac_nz rfl
      have hssub : U0.1 s ⊂ U.1 s := ssubset_iff_subset_ne.mpr ⟨hsub, hs_ne.symm⟩
      have hcard_lt : (U0.1 s).card < (U.1 s).card := Finset.card_lt_card hssub
      have hkey_lt : key U0 < key U := by
        refine ⟨s, ?_, hcard_lt⟩
        intro j hjs
        exact congrArg Finset.card (hprev j hjs).symm
      exact not_lt_of_ge hle hkey_lt
  rw [Finset.sum_eq_single U0 (fun U _ hneU => hother U hneU) (fun h => absurd (Finset.mem_univ U0) h)] at heval
  exact (mul_ne_zero hc0 (histPoly_self_ne_zero S d U0)) heval

/-! ### Descent monomials and straightening -/

def desSet {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n => ∃ h : j.1 + 1 < n, π ⟨j.1 + 1, h⟩ < π j)

def des {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (desSet π).card

def dExp {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  ((desSet π).filter (fun j => i ≤ j)).card

def monomFn {n : ℕ} (a : Fin n → ℕ) (τ : Equiv.Perm (Fin n)) : ℚ :=
  ∏ i : Fin n, ((τ i : ℕ) : ℚ) ^ a i

def BExp {n : ℕ} (π : Equiv.Perm (Fin n)) : Fin n → ℕ :=
  fun x => dExp π (π⁻¹ x)

noncomputable def WSub {n : ℕ} (d : ℕ) : Submodule ℚ (Equiv.Perm (Fin n) → ℚ) :=
  Submodule.span ℚ (Set.range (fun π : {π : Equiv.Perm (Fin n) // des π ≤ d} => monomFn (BExp π.1)))

def sortedExp {n : ℕ} (a : Fin n → ℕ) : List ℕ :=
  (List.ofFn a).mergeSort (fun x y => decide (y ≤ x))

def monomLt {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  List.Lex (· < ·) (sortedExp a) (sortedExp b) ∨
    (sortedExp a = sortedExp b ∧ List.Lex (· < ·) (List.ofFn a) (List.ofFn b))

lemma list_lex_irrefl (l : List ℕ) : ¬ List.Lex (· < ·) l l := by
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    cases h with
    | rel hlt => exact lt_irrefl x hlt
    | cons htail => exact ih htail

lemma list_lex_trans {l1 l2 l3 : List ℕ} (h12 : List.Lex (· < ·) l1 l2)
    (h23 : List.Lex (· < ·) l2 l3) : List.Lex (· < ·) l1 l3 := by
  induction h12 generalizing l3 with
  | nil => cases h23 with | rel _ => exact List.Lex.nil | cons _ => exact List.Lex.nil
  | rel hlt =>
    cases h23 with
    | rel hlt' => exact List.Lex.rel (lt_trans hlt hlt')
    | cons _ => exact List.Lex.rel hlt
  | cons htail ih =>
    cases h23 with
    | rel hlt' => exact List.Lex.rel hlt'
    | cons htail' => exact List.Lex.cons (ih htail')

lemma monomLt_irrefl {n : ℕ} (a : Fin n → ℕ) : ¬ monomLt a a := by
  rintro (h | ⟨_, h⟩)
  · exact list_lex_irrefl _ h
  · exact list_lex_irrefl _ h

lemma monomLt_trans {n : ℕ} {a b c : Fin n → ℕ} (hab : monomLt a b) (hbc : monomLt b c) :
    monomLt a c := by
  rcases hab with h1 | ⟨heq1, h1⟩
  · rcases hbc with h2 | ⟨heq2, _⟩
    · exact Or.inl (list_lex_trans h1 h2)
    · exact Or.inl (heq2 ▸ h1)
  · rcases hbc with h2 | ⟨heq2, h2⟩
    · exact Or.inl (heq1.symm ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, list_lex_trans h1 h2⟩

lemma dExp_antitone {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≤ j) :
    dExp π j ≤ dExp π i := by
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, le_trans hij hk.2⟩

lemma dExp_succ {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) (hj : j.1 + 1 < n) :
    dExp π j = dExp π ⟨j.1 + 1, hj⟩ + if π ⟨j.1 + 1, hj⟩ < π j then 1 else 0 := by
  unfold dExp
  have hsplit : (desSet π).filter (fun k => j ≤ k) =
      ((desSet π).filter (fun k => ⟨j.1 + 1, hj⟩ ≤ k)) ∪
      (if j ∈ desSet π then {j} else ∅) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter]
    split_ifs with hmem
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨hk, hjk⟩
        by_cases heq : k = j
        · exact Or.inr heq
        · left; refine ⟨hk, ?_⟩
          change j.1 + 1 ≤ k.1
          have : j.1 < k.1 := lt_of_le_of_ne hjk (fun h => heq (Fin.ext h.symm))
          omega
      · rintro (⟨hk, hjk⟩ | rfl)
        · exact ⟨hk, le_trans (by change j.1 ≤ j.1 + 1; omega) hjk⟩
        · exact ⟨hmem, le_rfl⟩
    · simp only [Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨hk, hjk⟩
        refine ⟨hk, ?_⟩
        change j.1 + 1 ≤ k.1
        have hne : k ≠ j := fun h => hmem (h ▸ hk)
        have : j.1 < k.1 := lt_of_le_of_ne hjk (fun h => hne (Fin.ext h.symm))
        omega
      · rintro ⟨hk, hjk⟩
        exact ⟨hk, le_trans (by change j.1 ≤ j.1 + 1; omega) hjk⟩
  rw [hsplit, Finset.card_union_of_disjoint]
  · have hiff : j ∈ desSet π ↔ π ⟨j.1 + 1, hj⟩ < π j := by
      simp [desSet, hj]
    by_cases hdes : π ⟨j.1 + 1, hj⟩ < π j
    · simp [hdes, hiff.mpr hdes]
    · simp [hdes, mt hiff.mp hdes]
  · split_ifs with hmem
    · rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_filter, not_and]
      intro _; change ¬ (j.1 + 1 ≤ j.1); omega
    · simp

lemma dExp_last {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 1 ≤ n) :
    dExp π ⟨n - 1, by omega⟩ = 0 := by
  unfold dExp
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk hle
  simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  rcases hk with ⟨hlt, _⟩
  change n - 1 ≤ k.1 at hle
  omega

lemma dExp_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 1 ≤ n) :
    dExp π ⟨0, hn⟩ = des π := by
  unfold dExp des
  congr 1
  ext k
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro _
  exact Nat.zero_le k.1

lemma sortedExp_perm {n : ℕ} (a : Fin n → ℕ) :
    (sortedExp a).Perm (List.ofFn a) :=
  List.mergeSort_perm _ _

lemma sortedExp_pairwise {n : ℕ} (a : Fin n → ℕ) :
    (sortedExp a).Pairwise (fun x y => y ≤ x) := by
  have h := List.pairwise_mergeSort (l := List.ofFn a) (le := fun x y : ℕ => decide (y ≤ x))
    (fun x y z hxy hyz => by simp only [decide_eq_true_eq] at hxy hyz ⊢; omega)
    (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  exact h.imp (fun {x y} hxy => of_decide_eq_true hxy)

lemma sortedExp_eq_ofFn_of_antitone {n : ℕ} (a : Fin n → ℕ) (ha : Antitone a) :
    sortedExp a = List.ofFn a := by
  have hperm := sortedExp_perm a
  have hp1 := sortedExp_pairwise a
  have hp2 : (List.ofFn a).Pairwise (fun x y => y ≤ x) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact ha (le_of_lt hij)
  exact List.Perm.eq_of_pairwise (fun {x y} _ _ hxy hyx => le_antisymm hyx hxy) hp1 hp2 hperm

lemma list_lex_of_sorted_count {l1 l2 : List ℕ}
    (hlen : l1.length = l2.length)
    (h1 : l1.Pairwise (fun x y => y ≤ x))
    (h2 : l2.Pairwise (fun x y => y ≤ x))
    (v : ℕ)
    (hgt : ∀ w > v, l1.countP (fun x => decide (w ≤ x)) = l2.countP (fun x => decide (w ≤ x)))
    (hlt : l1.countP (fun x => decide (v ≤ x)) < l2.countP (fun x => decide (v ≤ x))) :
    List.Lex (· < ·) l1 l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp at hlt
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l2 with
    | nil => simp at hlen
    | cons b bs =>
      have hab_len : as.length = bs.length := by simpa using hlen
      have h1_tail : as.Pairwise (fun x y => y ≤ x) := (List.pairwise_cons.mp h1).2
      have h2_tail : bs.Pairwise (fun x y => y ≤ x) := (List.pairwise_cons.mp h2).2
      have ha_max : ∀ x ∈ as, x ≤ a := (List.pairwise_cons.mp h1).1
      have hb_max : ∀ x ∈ bs, x ≤ b := (List.pairwise_cons.mp h2).1
      by_cases hab : a < b
      · exact List.Lex.rel hab
      · by_cases hba : b < a
        · exfalso
          by_cases hav : v < a
          · have hcnt := hgt a hav
            have hc1 : (a :: as).countP (fun x => decide (a ≤ x)) ≥ 1 := by
              simp [List.countP_cons]
            have hc2 : (b :: bs).countP (fun x => decide (a ≤ x)) = 0 := by
              rw [List.countP_eq_zero]
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · simp [not_le.mpr hba]
              · simp [not_le.mpr (lt_of_le_of_lt (hb_max x hx) hba)]
            omega
          · have hbv : b < v := by omega
            have hc2 : (b :: bs).countP (fun x => decide (v ≤ x)) = 0 := by
              rw [List.countP_eq_zero]
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · simp [not_le.mpr hbv]
              · simp [not_le.mpr (lt_of_le_of_lt (hb_max x hx) hbv)]
            omega
        · have heq : a = b := by omega
          subst heq
          apply List.Lex.cons
          apply ih hab_len h1_tail h2_tail
          · intro w hw
            have := hgt w hw
            simp only [List.countP_cons] at this
            omega
          · simp only [List.countP_cons] at hlt
            omega

lemma countP_ofFn {n : ℕ} (h : Fin n → ℕ) (p : ℕ → Bool) :
    (List.ofFn h).countP p = (Finset.univ.filter (fun k : Fin n => p (h k) = true)).card := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih]
    cases p (h 0) <;> simp [add_comm]

lemma swap_increases_sorted {n : ℕ} (f : Fin n → ℕ) (i j : Fin n)
    (x x' y y' : ℕ) (hi : f i = x + y) (hj : f j = x' + y') (hne : i ≠ j)
    (hx : x' < x) (hy : y < y') :
    let g := Function.update (Function.update f i (x + y')) j (x' + y)
    List.Lex (· < ·) (sortedExp f) (sortedExp g) := by
  intro g
  have hgi : g i = x + y' := by simp [g, hne]
  have hgj : g j = x' + y := by simp [g]
  have hgk : ∀ k, k ≠ i → k ≠ j → g k = f k := by
    intro k hki hkj; simp [g, hki, hkj]
  apply list_lex_of_sorted_count (v := x + y')
  · simp [sortedExp]
  · exact sortedExp_pairwise f
  · exact sortedExp_pairwise g
  · intro w hw
    rw [(sortedExp_perm f).countP_eq, (sortedExp_perm g).countP_eq, countP_ofFn, countP_ofFn]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    by_cases hki : k = i
    · subst hki; rw [hi, hgi]; constructor <;> intro h <;> omega
    · by_cases hkj : k = j
      · subst hkj; rw [hj, hgj]; constructor <;> intro h <;> omega
      · rw [hgk k hki hkj]
  · rw [(sortedExp_perm f).countP_eq, (sortedExp_perm g).countP_eq, countP_ofFn, countP_ofFn]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hk ⊢
      by_cases hki : k = i
      · subst hki; rw [hi] at hk; omega
      · by_cases hkj : k = j
        · subst hkj; rw [hj] at hk; omega
        · rw [hgk k hki hkj]; exact hk
    · intro heq
      have hi_g : i ∈ Finset.univ.filter (fun k : Fin n => decide (x + y' ≤ g k) = true) := by
        simp [hgi]
      rw [← heq] at hi_g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, hi] at hi_g
      omega

def invCount {n : ℕ} (c : Fin n → ℕ) (ρ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ c (ρ p.1) < c (ρ p.2))).card

lemma invCount_swap_lt {n : ℕ} (c : Fin n → ℕ) (ρ : Equiv.Perm (Fin n))
    (i j : Fin n) (hij : i < j) (hinv : c (ρ i) < c (ρ j)) :
    invCount c (ρ * Equiv.swap i j) < invCount c ρ := by
  set ρ' := ρ * Equiv.swap i j
  have hρ'i : ρ' i = ρ j := by simp [ρ', Equiv.Perm.mul_apply]
  have hρ'j : ρ' j = ρ i := by simp [ρ', Equiv.Perm.mul_apply]
  have hρ'k : ∀ k, k ≠ i → k ≠ j → ρ' k = ρ k := by
    intro k hki hkj; simp [ρ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
  unfold invCount
  set S := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ c (ρ p.1) < c (ρ p.2))
  set S' := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ c (ρ' p.1) < c (ρ' p.2))
  have hij_in : (i, j) ∈ S := by simp [S, hij, hinv]
  let φ : Fin n × Fin n → Fin n × Fin n := fun p =>
    if p.1 = i ∧ p.2 < j then (p.1, p.2)
    else if p.1 = i ∧ j < p.2 then (j, p.2)
    else if p.2 = i then (p.1, j)
    else if p.1 = j then (i, p.2)
    else if i < p.1 ∧ p.2 = j then (p.1, p.2)
    else if p.1 < i ∧ p.2 = j then (p.1, i)
    else p
  have hle : S'.card ≤ (S.erase (i, j)).card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro p hp
      simp only [S', Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_coe, Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases p with ⟨a, b⟩
      dsimp only [φ] at *
      have hab : a < b := hp.1
      have hcab : c (ρ' a) < c (ρ' b) := hp.2
      split_ifs with h1 h2 h3 h4 h5 h6
      · rcases h1 with ⟨ha, hbj⟩
        have hbi : b ≠ i := ne_of_gt (ha ▸ hab)
        have hbj' : b ≠ j := ne_of_lt hbj
        rw [ha, hρ'i, hρ'k b hbi hbj'] at hcab
        exact ⟨by intro h; cases h; exact lt_irrefl _ hbj, hab, lt_trans (ha ▸ hinv) hcab⟩
      · rcases h2 with ⟨ha, hjb⟩
        have hbi : b ≠ i := ne_of_gt (ha ▸ hab)
        have hbj' : b ≠ j := ne_of_gt hjb
        rw [ha, hρ'i, hρ'k b hbi hbj'] at hcab
        exact ⟨by intro h; cases h; exact ne_of_lt hij rfl, hjb, hcab⟩
      · have hai : a ≠ i := ne_of_lt (h3 ▸ hab)
        have haj : a ≠ j := ne_of_lt (lt_trans (h3 ▸ hab) hij)
        rw [h3, hρ'k a hai haj, hρ'i] at hcab
        exact ⟨by intro h; cases h; exact lt_irrefl _ (h3 ▸ hab), lt_trans (h3 ▸ hab) hij, hcab⟩
      · have hbi : b ≠ i := ne_of_gt (lt_trans hij (h4 ▸ hab))
        have hbj : b ≠ j := ne_of_gt (h4 ▸ hab)
        rw [h4, hρ'j, hρ'k b hbi hbj] at hcab
        exact ⟨by intro h; cases h; exact lt_irrefl _ (h4 ▸ hab), lt_trans hij (h4 ▸ hab), hcab⟩
      · rcases h5 with ⟨hia, hb⟩
        have hai : a ≠ i := ne_of_gt hia
        have haj : a ≠ j := ne_of_lt (hb ▸ hab)
        rw [hb, hρ'k a hai haj, hρ'j] at hcab
        exact ⟨by intro h; cases h; exact lt_irrefl _ hia, hab, lt_trans hcab (hb ▸ hinv)⟩
      · rcases h6 with ⟨hai, hb⟩
        have hai' : a ≠ i := ne_of_lt hai
        have haj : a ≠ j := ne_of_lt (hb ▸ hab)
        rw [hb, hρ'k a hai' haj, hρ'j] at hcab
        exact ⟨by intro h; cases h; exact ne_of_lt hij rfl, hai, hcab⟩
      · have hai : a ≠ i := by
          intro h; rw [h] at hcab
          rcases lt_trichotomy b j with hlt | rfl | hgt
          · exact h1 ⟨h, hlt⟩
          · rw [hρ'i, hρ'j] at hcab; omega
          · exact h2 ⟨h, hgt⟩
        have haj : a ≠ j := h4
        have hbi : b ≠ i := h3
        have hbj : b ≠ j := by
          intro h
          rcases lt_trichotomy a i with hlt | rfl | hgt
          · exact h6 ⟨hlt, h⟩
          · exact hai rfl
          · exact h5 ⟨hgt, h⟩
        rw [hρ'k a hai haj, hρ'k b hbi hbj] at hcab
        exact ⟨by intro h; cases h; exact hai rfl, hab, hcab⟩
    · have hinv_φ : ∀ p ∈ S', φ (φ p) = p := by
        intro p hp
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases p with ⟨a, b⟩
        have hab : a < b := hp.1
        have hcab : c (ρ' a) < c (ρ' b) := hp.2
        have hne_ij : ¬ (a = i ∧ b = j) := by
          rintro ⟨rfl, rfl⟩; rw [hρ'i, hρ'j] at hcab; omega
        by_cases h1 : a = i ∧ b < j
        · have hstep : φ (a, b) = (a, b) := if_pos h1
          rw [hstep, hstep]
        · by_cases h2 : a = i ∧ j < b
          · have hstep : φ (a, b) = (j, b) := by
              show (if a = i ∧ b < j then _ else if a = i ∧ j < b then _ else _) = _
              rw [if_neg h1, if_pos h2]
            rw [hstep]
            show (if j = i ∧ b < j then _ else if j = i ∧ j < b then _ else if b = i then _ else if j = j then _ else _) = _
            have hji : j ≠ i := ne_of_gt hij
            have hbi : b ≠ i := ne_of_gt (lt_trans hij h2.2)
            rw [if_neg (by tauto), if_neg (by tauto), if_neg hbi, if_pos rfl, h2.1]
          · by_cases h3 : b = i
            · have hstep : φ (a, b) = (a, j) := by
                show (if a = i ∧ b < j then _ else if a = i ∧ j < b then _ else if b = i then _ else _) = _
                rw [if_neg h1, if_neg h2, if_pos h3]
              rw [hstep]
              have hai : a < i := h3 ▸ hab
              have hne_ai : a ≠ i := ne_of_lt hai
              have hne_aj : a ≠ j := ne_of_lt (lt_trans hai hij)
              have hji : j ≠ i := ne_of_gt hij
              show (if a = i ∧ j < j then _ else if a = i ∧ j < j then _ else if j = i then _ else if a = j then _ else if i < a ∧ j = j then _ else if a < i ∧ j = j then _ else _) = _
              rw [if_neg (by tauto), if_neg (by tauto), if_neg hji, if_neg hne_aj,
                  if_neg (by intro h; exact lt_asymm hai h.1), if_pos ⟨hai, rfl⟩, h3]
            · by_cases h4 : a = j
              · have hstep : φ (a, b) = (i, b) := by
                  show (if a = i ∧ b < j then _ else if a = i ∧ j < b then _ else if b = i then _ else if a = j then _ else _) = _
                  rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
                rw [hstep]
                have hjb : j < b := h4 ▸ hab
                show (if i = i ∧ b < j then _ else if i = i ∧ j < b then _ else _) = _
                rw [if_neg (by intro h; exact lt_asymm hjb h.2), if_pos ⟨rfl, hjb⟩, h4]
              · by_cases h5 : i < a ∧ b = j
                · have hstep : φ (a, b) = (a, b) := by
                    show (if a = i ∧ b < j then _ else if a = i ∧ j < b then _ else if b = i then _ else if a = j then _ else if i < a ∧ b = j then _ else _) = _
                    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
                  rw [hstep, hstep]
                · by_cases h6 : a < i ∧ b = j
                  · have hstep : φ (a, b) = (a, i) := by
                      show (if a = i ∧ b < j then _ else if a = i ∧ j < b then _ else if b = i then _ else if a = j then _ else if i < a ∧ b = j then _ else if a < i ∧ b = j then _ else _) = _
                      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6]
                    rw [hstep]
                    have hne_ai : a ≠ i := ne_of_lt h6.1
                    show (if a = i ∧ i < j then _ else if a = i ∧ j < i then _ else if i = i then _ else _) = _
                    rw [if_neg (by tauto), if_neg (by tauto), if_pos rfl, h6.2]
                  · have hstep : φ (a, b) = (a, b) := by
                      show (if a = i ∧ b < j then _ else if a = i ∧ j < b then _ else if b = i then _ else if a = j then _ else if i < a ∧ b = j then _ else if a < i ∧ b = j then _ else _) = _
                      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
                    rw [hstep, hstep]
      intro p1 hp1 p2 hp2 heq
      rw [← hinv_φ p1 hp1, ← hinv_φ p2 hp2, heq]
  have hcard : (S.erase (i, j)).card < S.card := by
    rw [Finset.card_erase_of_mem hij_in]
    exact Nat.sub_lt (Finset.card_pos.mpr ⟨(i, j), hij_in⟩) Nat.one_pos
  exact lt_of_le_of_lt hle hcard

lemma rearrangement_sortedExp_le {n : ℕ} (d c : Fin n → ℕ)
    (hd : Antitone d) (hc : Antitone c) (ρ : Equiv.Perm (Fin n)) :
    (sortedExp (fun i => d i + c (ρ i)) = sortedExp (fun i => d i + c i) ∨
      List.Lex (· < ·) (sortedExp (fun i => d i + c (ρ i))) (sortedExp (fun i => d i + c i))) ∧
    ((∃ i j : Fin n, d j < d i ∧ c (ρ i) < c (ρ j)) →
      List.Lex (· < ·) (sortedExp (fun i => d i + c (ρ i))) (sortedExp (fun i => d i + c i))) := by
  suffices hmain : ∀ m : ℕ, ∀ ρ : Equiv.Perm (Fin n), invCount c ρ = m →
      (sortedExp (fun i => d i + c (ρ i)) = sortedExp (fun i => d i + c i) ∨
        List.Lex (· < ·) (sortedExp (fun i => d i + c (ρ i))) (sortedExp (fun i => d i + c i))) ∧
      ((∃ i j : Fin n, d j < d i ∧ c (ρ i) < c (ρ j)) →
        List.Lex (· < ·) (sortedExp (fun i => d i + c (ρ i))) (sortedExp (fun i => d i + c i))) by
    exact hmain (invCount c ρ) ρ rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro ρ hm
    have hstep : ∀ (i j : Fin n), i < j → c (ρ i) < c (ρ j) →
        (sortedExp (fun k => d k + c ((ρ * Equiv.swap i j) k)) = sortedExp (fun k => d k + c k) ∨
          List.Lex (· < ·) (sortedExp (fun k => d k + c ((ρ * Equiv.swap i j) k)))
            (sortedExp (fun k => d k + c k))) := by
      intro i j hij hinv
      have hlt : invCount c (ρ * Equiv.swap i j) < m := hm ▸ invCount_swap_lt c ρ i j hij hinv
      exact (ih _ hlt (ρ * Equiv.swap i j) rfl).1
    have hstrict : (∃ i j : Fin n, d j < d i ∧ c (ρ i) < c (ρ j)) →
        List.Lex (· < ·) (sortedExp (fun k => d k + c (ρ k))) (sortedExp (fun k => d k + c k)) := by
      rintro ⟨i, j, hdij, hcij⟩
      have hij : i < j := by
        by_contra h
        have hji : j ≤ i := not_lt.mp h
        exact not_le_of_gt hdij (hd hji)
      have hswap := swap_increases_sorted (fun k => d k + c (ρ k)) i j (d i) (d j) (c (ρ i)) (c (ρ j))
        rfl rfl (ne_of_lt hij) hdij hcij
      have hfun : Function.update (Function.update (fun k => d k + c (ρ k)) i (d i + c (ρ j))) j (d j + c (ρ i)) =
          (fun k => d k + c ((ρ * Equiv.swap i j) k)) := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp [Equiv.Perm.mul_apply]
        · by_cases hki : k = i
          · subst hki; simp [hkj, Equiv.Perm.mul_apply]
          · simp [hkj, hki, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
      dsimp only at hswap
      rw [hfun] at hswap
      rcases hstep i j hij hcij with heq | hlt
      · rw [heq] at hswap; exact hswap
      · exact list_lex_trans hswap hlt
    refine ⟨?_, hstrict⟩
    by_cases hzero : m = 0
    · left
      have hanti : Antitone (fun i => c (ρ i)) := by
        intro i j hij
        by_contra hlt
        have hlt' : c (ρ i) < c (ρ j) := not_le.mp hlt
        have hij' : i < j := lt_of_le_of_ne hij (by rintro rfl; exact lt_irrefl _ hlt')
        have hpos : 0 < invCount c ρ := Finset.card_pos.mpr ⟨(i, j), by simp [hij', hlt']⟩
        omega
      have hceq : c ∘ ρ = c := by
        have h1 : sortedExp (c ∘ ρ) = List.ofFn (c ∘ ρ) := sortedExp_eq_ofFn_of_antitone _ hanti
        have h2 : sortedExp c = List.ofFn c := sortedExp_eq_ofFn_of_antitone _ hc
        have hperm : (List.ofFn (c ∘ ρ)).Perm (List.ofFn c) := by
          rw [List.perm_iff_count]
          intro v
          rw [List.count_eq_countP, List.count_eq_countP, countP_ofFn, countP_ofFn]
          refine Finset.card_bij (fun k _ => ρ k) ?_ ?_ ?_
          · intro k hk; simpa using hk
          · intro k1 _ k2 _ heq; exact ρ.injective heq
          · intro k hk; exact ⟨ρ⁻¹ k, by simpa using hk, by simp⟩
        have heq_list : List.ofFn (c ∘ ρ) = List.ofFn c := by
          rw [← h1, ← h2]
          exact List.Perm.eq_of_pairwise (fun {x y} _ _ hxy hyx => le_antisymm hyx hxy)
            (sortedExp_pairwise _) (sortedExp_pairwise _) ((sortedExp_perm _).trans (hperm.trans (sortedExp_perm _).symm))
        ext i
        have := congrArg (fun l => l[i.1]?) heq_list
        simpa using this
      have : (fun i => d i + c (ρ i)) = (fun i => d i + c i) := by
        ext i; exact congrArg (d i + ·) (congrFun hceq i)
      rw [this]
    · have hpos : 0 < invCount c ρ := by omega
      obtain ⟨⟨i, j⟩, hp⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hij, hcij⟩
      have hdle : d j ≤ d i := hd (le_of_lt hij)
      by_cases hdeq : d j = d i
      · have hperm : (List.ofFn (fun k => d k + c (ρ k))).Perm
            (List.ofFn (fun k => d k + c ((ρ * Equiv.swap i j) k))) := by
          rw [List.perm_iff_count]
          intro v
          rw [List.count_eq_countP, List.count_eq_countP, countP_ofFn, countP_ofFn]
          refine Finset.card_bij (fun k _ => Equiv.swap i j k) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hk ⊢
            by_cases hki : k = i
            · subst hki; simp [Equiv.Perm.mul_apply, hdeq, hk]
            · by_cases hkj : k = j
              · subst hkj; simp [Equiv.Perm.mul_apply, ← hdeq, hk]
              · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj, hk]
          · intro k1 _ k2 _ heq; exact (Equiv.swap i j).injective heq
          · intro k hk
            refine ⟨Equiv.swap i j k, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at hk ⊢
            by_cases hki : k = i
            · subst hki; simp [Equiv.Perm.mul_apply, ← hdeq] at hk ⊢; exact hk
            · by_cases hkj : k = j
              · subst hkj; simp [Equiv.Perm.mul_apply, hdeq] at hk ⊢; exact hk
              · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj] at hk ⊢; exact hk
        have hseq : sortedExp (fun k => d k + c (ρ k)) =
            sortedExp (fun k => d k + c ((ρ * Equiv.swap i j) k)) :=
          List.Perm.eq_of_pairwise (fun {x y} _ _ hxy hyx => le_antisymm hyx hxy)
            (sortedExp_pairwise _) (sortedExp_pairwise _)
            ((sortedExp_perm _).trans (hperm.trans (sortedExp_perm _).symm))
        rw [hseq]
        exact hstep i j hij hcij
      · exact Or.inr (hstrict ⟨i, j, lt_of_le_of_ne hdle hdeq, hcij⟩)

lemma monomFn_mem_WSub {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    ∀ a : Fin n → ℕ, (∀ i, a i ≤ d) → monomFn a ∈ WSub d := by
  let R : (Fin n → Fin (d + 1)) → (Fin n → Fin (d + 1)) → Prop :=
    fun a b => monomLt (fun i => (a i).1) (fun i => (b i).1)
  haveI : IsTrans (Fin n → Fin (d + 1)) R := ⟨fun _ _ _ hab hbc => monomLt_trans hab hbc⟩
  haveI : IsIrrefl (Fin n → Fin (d + 1)) R := ⟨fun _ => monomLt_irrefl _⟩
  have hwf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  suffices h : ∀ a : Fin n → Fin (d + 1), monomFn (fun i => (a i).1) ∈ WSub d by
    intro a ha
    exact h (fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩)
  intro a
  induction a using hwf.induction with
  | h a ih =>
    let aval : Fin n → ℕ := fun i => (a i).1
    have haval_le : ∀ i, aval i ≤ d := fun i => Nat.le_of_lt_succ (a i).2
    let keyFn : Fin n → Lex ((OrderDual ℕ) × Fin n) := fun x => toLex (OrderDual.toDual (aval x), x)
    let π : Equiv.Perm (Fin n) := Tuple.sort keyFn
    have hπ_mono : Monotone (keyFn ∘ π) := Tuple.monotone_sort keyFn
    have hπ_anti : Antitone (aval ∘ π) := by
      intro i j hij
      have h := hπ_mono hij
      rw [Prod.Lex.le_iff] at h
      rcases h with hlt | ⟨heq, _⟩
      · change aval (π j) < aval (π i) at hlt
        exact le_of_lt hlt
      · exact le_of_eq heq.symm
    have hπ_tie : ∀ i j : Fin n, i < j → aval (π i) = aval (π j) → π i < π j := by
      intro i j hij heq
      have h := hπ_mono (le_of_lt hij)
      rw [Prod.Lex.le_iff] at h
      have hle : π i ≤ π j := by
        rcases h with hlt | ⟨_, h2⟩
        · change aval (π j) < aval (π i) at hlt
          exact absurd heq (ne_of_gt hlt)
        · exact h2
      exact lt_of_le_of_ne hle (fun hEq => ne_of_lt hij (π.injective hEq))
    have hd_le_and_c : ∀ k : ℕ, (hk : k < n) →
        dExp π ⟨n - 1 - k, by omega⟩ ≤ aval (π ⟨n - 1 - k, by omega⟩) ∧
        ∀ m : ℕ, (hm : m ≤ k) →
          aval (π ⟨n - 1 - m, by omega⟩) - dExp π ⟨n - 1 - m, by omega⟩ ≤
          aval (π ⟨n - 1 - k, by omega⟩) - dExp π ⟨n - 1 - k, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hlast : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; simp
        rw [hlast, dExp_last π hn]
        refine ⟨Nat.zero_le _, fun m hm => ?_⟩
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst hm0; simp
      | succ k ihk =>
        intro hk
        have hk' : k < n := by omega
        obtain ⟨hle_k, hanti_k⟩ := ihk hk'
        set j : Fin n := ⟨n - 1 - (k + 1), by omega⟩
        set j1 : Fin n := ⟨n - 1 - k, by omega⟩
        have hj_succ : j.1 + 1 < n := by simp [j]; omega
        have hj1_eq : (⟨j.1 + 1, hj_succ⟩ : Fin n) = j1 := by ext; simp [j, j1]; omega
        have hd_step : dExp π j = dExp π j1 + if π j1 < π j then 1 else 0 := by
          rw [dExp_succ π j hj_succ, hj1_eq]
        have hj_lt : j < j1 := by change j.1 < j1.1; simp [j, j1]; omega
        have ha_le : aval (π j1) ≤ aval (π j) := hπ_anti (le_of_lt hj_lt)
        have hstep_c : aval (π j1) - dExp π j1 ≤ aval (π j) - dExp π j ∧ dExp π j ≤ aval (π j) := by
          rw [hd_step]
          split_ifs with hdes
          · have ha_lt : aval (π j1) < aval (π j) := by
              by_contra hnot
              have heq : aval (π j) = aval (π j1) := le_antisymm (not_lt.mp hnot) ha_le
              exact not_lt_of_gt hdes (hπ_tie j j1 hj_lt heq)
            omega
          · omega
        refine ⟨hstep_c.2, fun m hm => ?_⟩
        by_cases hmk : m = k + 1
        · subst hmk; exact le_rfl
        · exact le_trans (hanti_k m (by omega)) hstep_c.1
    let dvec : Fin n → ℕ := dExp π
    let cvec : Fin n → ℕ := fun j => aval (π j) - dvec j
    have hd_le : ∀ j : Fin n, dvec j ≤ aval (π j) := by
      intro j
      have hj2 := j.2
      have h := (hd_le_and_c (n - 1 - j.1) (by omega)).1
      have hj_eq : (⟨n - 1 - (n - 1 - j.1), by omega⟩ : Fin n) = j := by ext; simp; omega
      simpa [hj_eq, dvec] using h
    have hc_anti : Antitone cvec := by
      intro i j hij
      have hi2 := i.2; have hj2 := j.2
      have h := (hd_le_and_c (n - 1 - i.1) (by omega)).2 (n - 1 - j.1) (by change i.1 ≤ j.1 at hij; omega)
      have hi_eq : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i := by ext; simp; omega
      have hj_eq : (⟨n - 1 - (n - 1 - j.1), by omega⟩ : Fin n) = j := by ext; simp; omega
      simpa [hi_eq, hj_eq, cvec, dvec] using h
    have hdes_le : des π ≤ d := by
      rw [← dExp_zero π hn]
      exact le_trans (hd_le ⟨0, hn⟩) (haval_le (π ⟨0, hn⟩))
    have hB_mem : monomFn (BExp π) ∈ WSub d :=
      Submodule.subset_span ⟨⟨π, hdes_le⟩, rfl⟩
    let aRho : Equiv.Perm (Fin n) → (Fin n → ℕ) := fun ρ x => dvec (π⁻¹ x) + cvec (ρ (π⁻¹ x))
    have haRho_one : aRho 1 = aval := by
      ext x
      have h := hd_le (π⁻¹ x)
      have hπx : π (π⁻¹ x) = x := Equiv.apply_symm_apply π x
      simp only [aRho, Equiv.Perm.coe_one, id_eq, cvec, hπx] at h ⊢
      omega
    have haRho_le : ∀ ρ x, aRho ρ x ≤ d := by
      intro ρ x
      have h1 : dvec (π⁻¹ x) ≤ dvec ⟨0, hn⟩ := dExp_antitone π (Nat.zero_le _)
      have h2 : cvec (ρ (π⁻¹ x)) ≤ cvec ⟨0, hn⟩ := hc_anti (Nat.zero_le _)
      have h3 : dvec ⟨0, hn⟩ + cvec ⟨0, hn⟩ = aval (π ⟨0, hn⟩) := by
        simp only [cvec]; have := hd_le ⟨0, hn⟩; omega
      have h4 : aval (π ⟨0, hn⟩) ≤ d := haval_le (π ⟨0, hn⟩)
      dsimp only [aRho]; omega
    have haRho_lt : ∀ ρ : Equiv.Perm (Fin n), aRho ρ ≠ aval → monomLt (aRho ρ) aval := by
      intro ρ hne
      have hperm_a : ∀ f : Fin n → ℕ, sortedExp (fun x => f (π⁻¹ x)) = sortedExp f := by
        intro f
        have hp : (List.ofFn (fun x => f (π⁻¹ x))).Perm (List.ofFn f) := by
          rw [List.perm_iff_count]
          intro v
          rw [List.count_eq_countP, List.count_eq_countP, countP_ofFn, countP_ofFn]
          refine Finset.card_bij (fun k _ => π⁻¹ k) ?_ ?_ ?_
          · intro k hk; simpa using hk
          · intro k1 _ k2 _ heq; exact π⁻¹.injective heq
          · intro k hk; exact ⟨π k, by simpa using hk, by simp⟩
        exact List.Perm.eq_of_pairwise (fun {x y} _ _ hxy hyx => le_antisymm hyx hxy)
          (sortedExp_pairwise _) (sortedExp_pairwise _)
          ((sortedExp_perm _).trans (hp.trans (sortedExp_perm _).symm))
      have hsort_aRho : sortedExp (aRho ρ) = sortedExp (fun i => dvec i + cvec (ρ i)) :=
        hperm_a (fun i => dvec i + cvec (ρ i))
      have hsort_aval : sortedExp aval = sortedExp (fun i => dvec i + cvec i) := by
        rw [← haRho_one]; exact hperm_a (fun i => dvec i + cvec i)
      have hrearr := rearrangement_sortedExp_le dvec cvec (fun _ _ hij => dExp_antitone π hij) hc_anti ρ
      rw [← hsort_aRho, ← hsort_aval] at hrearr
      rcases hrearr.1 with heq_sort | hlt_sort
      · right
        refine ⟨heq_sort, ?_⟩
        have hdiff_ne : (Finset.univ.filter (fun x : Fin n => aRho ρ x ≠ aval x)).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hne; ext x
          have hx : x ∉ Finset.univ.filter (fun x : Fin n => aRho ρ x ≠ aval x) := by rw [hemp]; simp
          simpa using hx
        set x0 : Fin n := (Finset.univ.filter (fun x : Fin n => aRho ρ x ≠ aval x)).min' hdiff_ne
        have hx0_ne : aRho ρ x0 ≠ aval x0 := (Finset.mem_filter.mp (Finset.min'_mem _ hdiff_ne)).2
        have hx0_min : ∀ x : Fin n, x < x0 → aRho ρ x = aval x := by
          intro x hx
          by_contra hnex
          exact not_le_of_gt hx (Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnex⟩))
        have hx0_lt : aRho ρ x0 < aval x0 := by
          by_contra hnot
          have hgt : aval x0 < aRho ρ x0 := lt_of_le_of_ne (not_lt.mp hnot) hx0_ne.symm
          set i0 : Fin n := π⁻¹ x0
          have hc_lt : cvec i0 < cvec (ρ i0) := by
            have h1 : aval x0 = dvec i0 + cvec i0 := by
              have := congrFun haRho_one x0; simpa [aRho, i0] using this.symm
            have h2 : aRho ρ x0 = dvec i0 + cvec (ρ i0) := rfl
            omega
          have hno_inv : ∀ i j : Fin n, dvec j < dvec i → cvec (ρ j) ≤ cvec (ρ i) := by
            intro i j hdij
            by_contra hlt_c
            have := hrearr.2 ⟨i, j, hdij, not_le.mp hlt_c⟩
            rw [heq_sort] at this
            exact list_lex_irrefl _ this
          set v := cvec (ρ i0)
          have hcard_eq : (Finset.univ.filter (fun i : Fin n => v ≤ cvec (ρ i))).card =
              (Finset.univ.filter (fun i : Fin n => v ≤ cvec i)).card := by
            refine Finset.card_bij (fun i _ => ρ i) ?_ ?_ ?_
            · intro i hi; simpa using hi
            · intro i1 _ i2 _ heq; exact ρ.injective heq
            · intro i hi; exact ⟨ρ⁻¹ i, by simpa using hi, by simp⟩
          have hsub : Finset.univ.filter (fun i : Fin n => v ≤ cvec i) ⊂
              Finset.univ.filter (fun i : Fin n => v ≤ cvec (ρ i)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have hi_lt : i < i0 := by
                by_contra hge
                have := hc_anti (not_lt.mp hge)
                omega
              have hd_ge : dvec i0 ≤ dvec i := dExp_antitone π (le_of_lt hi_lt)
              by_cases hd_eq : dvec i = dvec i0
              · have hπ_lt : π i < x0 := by
                  have hstep_inc : ∀ k : ℕ, (hk : i.1 + k ≤ i0.1) → π i ≤ π ⟨i.1 + k, by have := i0.2; omega⟩ := by
                    intro k
                    induction k with
                    | zero => intro _; exact le_rfl
                    | succ k ihk =>
                      intro hle
                      have hprev := ihk (by omega)
                      set u : Fin n := ⟨i.1 + k, by have := i0.2; omega⟩
                      have hu_lt : u.1 + 1 < n := by have := i0.2; simp [u]; omega
                      have hdu_ge : dvec i0 ≤ dvec ⟨u.1 + 1, hu_lt⟩ :=
                        dExp_antitone π (by change i.1 + k + 1 ≤ i0.1; omega)
                      have hdu_le : dvec u ≤ dvec i :=
                        dExp_antitone π (by change i.1 ≤ i.1 + k; omega)
                      have hdu_step : dvec ⟨u.1 + 1, hu_lt⟩ ≤ dvec u :=
                        dExp_antitone π (by change u.1 ≤ u.1 + 1; omega)
                      have hdu_eq : dvec u = dvec ⟨u.1 + 1, hu_lt⟩ := by omega
                      have hsucc := dExp_succ π u hu_lt
                      have hnot_des : ¬ (π ⟨u.1 + 1, hu_lt⟩ < π u) := by
                        intro hdes; rw [if_pos hdes] at hsucc; dsimp only [dvec] at hdu_eq; omega
                      exact le_trans hprev (not_lt.mp hnot_des)
                  have hle := hstep_inc (i0.1 - i.1) (by have := hi_lt; change i.1 < i0.1 at this; omega)
                  have hi0_eq : (⟨i.1 + (i0.1 - i.1), by have := i0.2; omega⟩ : Fin n) = i0 := by
                    have := hi_lt; change i.1 < i0.1 at this; ext; simp; omega
                  rw [hi0_eq] at hle
                  have hx0_eq : π i0 = x0 := Equiv.apply_symm_apply π x0
                  rw [hx0_eq] at hle
                  exact lt_of_le_of_ne hle (fun heq => ne_of_lt hi_lt (π.injective (heq.trans hx0_eq.symm)))
                have heq_a := hx0_min (π i) hπ_lt
                have heq_c : cvec (ρ i) = cvec i := by
                  have h1 : aRho ρ (π i) = dvec i + cvec (ρ i) := by simp [aRho]
                  have h2 : aval (π i) = dvec i + cvec i := by
                    have := congrFun haRho_one (π i); simpa [aRho] using this.symm
                  omega
                rw [heq_c]; exact hi
              · exact hno_inv i i0 (lt_of_le_of_ne hd_ge (Ne.symm hd_eq))
            · intro heq
              have hi0_in : i0 ∈ Finset.univ.filter (fun i : Fin n => v ≤ cvec (ρ i)) := by simp [v]
              rw [← heq] at hi0_in
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0_in
              omega
          exact ne_of_lt (Finset.card_lt_card hsub) hcard_eq.symm
        have hlex_ofFn : ∀ {m : ℕ} (f g : Fin m → ℕ) (x0 : Fin m),
            (∀ x < x0, f x = g x) → f x0 < g x0 → List.Lex (· < ·) (List.ofFn f) (List.ofFn g) := by
          intro m
          induction m with
          | zero => intro _ _ x0; exact Fin.elim0 x0
          | succ m ihm =>
            intro f g x0 hmin hlt
            rw [List.ofFn_succ, List.ofFn_succ]
            revert hmin hlt
            refine Fin.cases ?_ ?_ x0
            · intro _ hlt; exact List.Lex.rel hlt
            · intro x0' hmin hlt
              have h0 : f 0 = g 0 := hmin 0 (Fin.succ_pos x0')
              rw [h0]
              apply List.Lex.cons
              exact ihm (fun x => f x.succ) (fun x => g x.succ) x0'
                (fun x hx => hmin x.succ (Fin.succ_lt_succ_iff.mpr hx)) hlt
        exact hlex_ofFn (aRho ρ) aval x0 hx0_min hx0_lt
      · exact Or.inl hlt_sort
    let C : ℚ := ∑ ρ : Equiv.Perm (Fin n), ∏ i : Fin n, ((π i : ℕ) : ℚ) ^ cvec (ρ i)
    have hsum_eq : (C • monomFn (BExp π)) = ∑ ρ : Equiv.Perm (Fin n), monomFn (aRho ρ) := by
      ext τ
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, monomFn, BExp, aRho]
      have hC_tau : C = ∑ ρ : Equiv.Perm (Fin n), ∏ i : Fin n, ((τ (π i) : ℕ) : ℚ) ^ cvec (ρ i) := by
        dsimp only [C]
        refine (Equiv.sum_comp (Equiv.mulRight (π⁻¹ * τ⁻¹ * π))
          (fun ρ : Equiv.Perm (Fin n) => ∏ i : Fin n, ((π i : ℕ) : ℚ) ^ cvec (ρ i))).symm.trans ?_
        congr 1; ext ρ
        refine (Equiv.prod_comp (π⁻¹ * τ * π)
          (fun i : Fin n => ((π i : ℕ) : ℚ) ^ cvec ((ρ * (π⁻¹ * τ⁻¹ * π)) i))).symm.trans ?_
        congr 1; ext i
        simp [Equiv.Perm.mul_apply]
      rw [hC_tau, Finset.sum_mul]
      congr 1; ext ρ
      rw [mul_comm]
      have hprod_B : (∏ x : Fin n, ((τ x : ℕ) : ℚ) ^ dvec (π⁻¹ x)) =
          ∏ i : Fin n, ((τ (π i) : ℕ) : ℚ) ^ dvec i :=
        (Equiv.prod_comp π (fun x : Fin n => ((τ x : ℕ) : ℚ) ^ dvec (π⁻¹ x))).symm.trans
          (by congr 1; ext i; simp)
      have hprod_a : (∏ x : Fin n, ((τ x : ℕ) : ℚ) ^ (dvec (π⁻¹ x) + cvec (ρ (π⁻¹ x)))) =
          ∏ i : Fin n, ((τ (π i) : ℕ) : ℚ) ^ (dvec i + cvec (ρ i)) :=
        (Equiv.prod_comp π (fun x : Fin n => ((τ x : ℕ) : ℚ) ^ (dvec (π⁻¹ x) + cvec (ρ (π⁻¹ x))))).symm.trans
          (by congr 1; ext i; simp)
      rw [hprod_B, hprod_a, ← Finset.prod_mul_distrib]
      congr 1; ext i
      rw [← pow_add]
    let eqSet : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun ρ => aRho ρ = aval)
    let neSet : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun ρ => aRho ρ ≠ aval)
    have hsplit : ∑ ρ : Equiv.Perm (Fin n), monomFn (aRho ρ) =
        (eqSet.card : ℚ) • monomFn aval + ∑ ρ ∈ neSet, monomFn (aRho ρ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ρ => aRho ρ = aval)]
      congr 1
      have hconst : ∑ ρ ∈ eqSet, monomFn (aRho ρ) = ∑ _ρ ∈ eqSet, monomFn aval :=
        Finset.sum_congr rfl (fun ρ hρ => by rw [(Finset.mem_filter.mp hρ).2])
      rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
    have heq_pos : 0 < eqSet.card :=
      Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, haRho_one⟩⟩
    have hne_mem : (∑ ρ ∈ neSet, monomFn (aRho ρ)) ∈ WSub d := by
      apply Submodule.sum_mem
      intro ρ hρ
      have hne_ρ : aRho ρ ≠ aval := (Finset.mem_filter.mp hρ).2
      exact ih (fun i => ⟨aRho ρ i, Nat.lt_succ_of_le (haRho_le ρ i)⟩) (haRho_lt ρ hne_ρ)
    have hsmul_mem : (eqSet.card : ℚ) • monomFn aval ∈ WSub d := by
      have h1 : (eqSet.card : ℚ) • monomFn aval = C • monomFn (BExp π) - ∑ ρ ∈ neSet, monomFn (aRho ρ) := by
        rw [hsum_eq, hsplit, add_sub_cancel_right]
      rw [h1]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ C hB_mem) hne_mem
    have hcard_ne : (eqSet.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt heq_pos)
    have hinv_smul : (eqSet.card : ℚ)⁻¹ • ((eqSet.card : ℚ) • monomFn aval) ∈ WSub d :=
      Submodule.smul_mem _ _ hsmul_mem
    simpa [smul_smul, inv_mul_cancel₀ hcard_ne] using hinv_smul

lemma prod_linear_mem_span_monom {n : ℕ} (s : Finset (Fin n)) (g : Fin n → ℚ) :
    (fun τ : Equiv.Perm (Fin n) => ∏ i ∈ s, (((τ i : ℕ) : ℚ) - g i)) ∈
      Submodule.span ℚ {f | ∃ a : Fin n → ℕ, (∀ k, a k ≤ if k ∈ s then 1 else 0) ∧ f = monomFn a} := by
  induction s using Finset.induction with
  | empty =>
    apply Submodule.subset_span
    refine ⟨fun _ => 0, fun _ => by simp, ?_⟩
    ext τ; simp [monomFn]
  | insert i s hi ih =>
    have hprod : (fun τ : Equiv.Perm (Fin n) => ∏ k ∈ insert i s, (((τ k : ℕ) : ℚ) - g k)) =
        (fun τ => ((τ i : ℕ) : ℚ) * ∏ k ∈ s, (((τ k : ℕ) : ℚ) - g k)) -
        g i • (fun τ => ∏ k ∈ s, (((τ k : ℕ) : ℚ) - g k)) := by
      ext τ
      simp only [Finset.prod_insert hi, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hprod]
    apply Submodule.sub_mem
    · refine Submodule.span_induction
        (p := fun h _ => (fun τ => ((τ i : ℕ) : ℚ) * h τ) ∈
          Submodule.span ℚ {f | ∃ a : Fin n → ℕ, (∀ k, a k ≤ if k ∈ insert i s then 1 else 0) ∧ f = monomFn a})
        ?_ ?_ ?_ ?_ ih
      · rintro h ⟨a, ha, rfl⟩
        apply Submodule.subset_span
        refine ⟨Function.update a i (a i + 1), ?_, ?_⟩
        · intro k
          by_cases hki : k = i
          · subst hki
            have hai : a k = 0 := Nat.eq_zero_of_le_zero (by simpa [hi] using ha k)
            simp [hai]
          · simp only [Function.update_of_ne hki, Finset.mem_insert, hki, false_or]
            exact ha k
        · ext τ
          simp only [monomFn]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hrest : ∏ x ∈ Finset.univ.erase i, ((τ x : ℕ) : ℚ) ^ Function.update a i (a i + 1) x =
              ∏ x ∈ Finset.univ.erase i, ((τ x : ℕ) : ℚ) ^ a x :=
            Finset.prod_congr rfl (fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)])
          rw [hrest, Function.update_self, pow_succ', mul_assoc]
      · have : (fun τ : Equiv.Perm (Fin n) => ((τ i : ℕ) : ℚ) * (0 : Equiv.Perm (Fin n) → ℚ) τ) = 0 := by
          ext τ; simp
        rw [this]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        have : (fun τ => ((τ i : ℕ) : ℚ) * (x + y) τ) =
            (fun τ => ((τ i : ℕ) : ℚ) * x τ) + (fun τ => ((τ i : ℕ) : ℚ) * y τ) := by
          ext τ; simp [mul_add]
        rw [this]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx
        have : (fun τ => ((τ i : ℕ) : ℚ) * (r • x) τ) = r • (fun τ => ((τ i : ℕ) : ℚ) * x τ) := by
          ext τ; simp [mul_left_comm]
        rw [this]; exact Submodule.smul_mem _ r hx
    · apply Submodule.smul_mem
      refine Submodule.span_mono ?_ ih
      rintro f ⟨a, ha, rfl⟩
      refine ⟨a, fun k => le_trans (ha k) ?_, rfl⟩
      split_ifs with h1 h2 <;> simp_all

lemma mul_span_monom {n : ℕ} {d1 d2 : ℕ} {f1 f2 : Equiv.Perm (Fin n) → ℚ}
    (hf1 : f1 ∈ Submodule.span ℚ {f | ∃ a : Fin n → ℕ, (∀ k, a k ≤ d1) ∧ f = monomFn a})
    (hf2 : f2 ∈ Submodule.span ℚ {f | ∃ a : Fin n → ℕ, (∀ k, a k ≤ d2) ∧ f = monomFn a}) :
    (fun τ => f1 τ * f2 τ) ∈
      Submodule.span ℚ {f | ∃ a : Fin n → ℕ, (∀ k, a k ≤ d1 + d2) ∧ f = monomFn a} := by
  refine Submodule.span_induction
    (p := fun x _ => (fun τ => x τ * f2 τ) ∈
      Submodule.span ℚ {f | ∃ a : Fin n → ℕ, (∀ k, a k ≤ d1 + d2) ∧ f = monomFn a})
    ?_ ?_ ?_ ?_ hf1
  · rintro x ⟨a1, ha1, rfl⟩
    refine Submodule.span_induction
      (p := fun y _ => (fun τ => monomFn a1 τ * y τ) ∈
        Submodule.span ℚ {f | ∃ a : Fin n → ℕ, (∀ k, a k ≤ d1 + d2) ∧ f = monomFn a})
      ?_ ?_ ?_ ?_ hf2
    · rintro y ⟨a2, ha2, rfl⟩
      apply Submodule.subset_span
      refine ⟨fun k => a1 k + a2 k, fun k => add_le_add (ha1 k) (ha2 k), ?_⟩
      ext τ; simp only [monomFn, ← Finset.prod_mul_distrib, pow_add]
    · have : (fun τ : Equiv.Perm (Fin n) => monomFn a1 τ * (0 : Equiv.Perm (Fin n) → ℚ) τ) = 0 := by
        ext τ; simp
      rw [this]; exact Submodule.zero_mem _
    · intro y1 y2 _ _ hy1 hy2
      have : (fun τ => monomFn a1 τ * (y1 + y2) τ) =
          (fun τ => monomFn a1 τ * y1 τ) + (fun τ => monomFn a1 τ * y2 τ) := by
        ext τ; simp [mul_add]
      rw [this]; exact Submodule.add_mem _ hy1 hy2
    · intro r y _ hy
      have : (fun τ => monomFn a1 τ * (r • y) τ) = r • (fun τ => monomFn a1 τ * y τ) := by
        ext τ; simp [mul_left_comm]
      rw [this]; exact Submodule.smul_mem _ r hy
  · have : (fun τ : Equiv.Perm (Fin n) => (0 : Equiv.Perm (Fin n) → ℚ) τ * f2 τ) = 0 := by
      ext τ; simp
    rw [this]; exact Submodule.zero_mem _
  · intro x1 x2 _ _ hx1 hx2
    have : (fun τ => (x1 + x2) τ * f2 τ) =
        (fun τ => x1 τ * f2 τ) + (fun τ => x2 τ * f2 τ) := by
      ext τ; simp [add_mul]
    rw [this]; exact Submodule.add_mem _ hx1 hx2
  · intro r x _ hx
    have : (fun τ => (r • x) τ * f2 τ) = r • (fun τ => x τ * f2 τ) := by
      ext τ; simp [mul_assoc]
    rw [this]; exact Submodule.smul_mem _ r hx

lemma histPoly_mem_WSub {n : ℕ} (hn : 1 ≤ n) (S : Strategy n) (d : ℕ)
    (U : {U // U ∈ Feasible S d}) :
    histPoly S d U ∈ WSub d := by
  have hspan : histPoly S d U ∈
      Submodule.span ℚ {f | ∃ a : Fin n → ℕ, (∀ k, a k ≤ d) ∧ f = monomFn a} := by
    unfold histPoly
    suffices h : ∀ (m : ℕ) (s : Fin m → Finset (Fin n)) (g : Fin m → Fin n → ℚ),
        (fun τ : Equiv.Perm (Fin n) => ∏ j : Fin m, ∏ i ∈ s j, (((τ i : ℕ) : ℚ) - g j i)) ∈
          Submodule.span ℚ {f | ∃ a : Fin n → ℕ, (∀ k, a k ≤ m) ∧ f = monomFn a} by
      exact h d (fun j => Finset.univ \ U.1 j) (fun j i => ((guess S (witnessOf S d U) j.1 i : ℕ) : ℚ))
    intro m
    induction m with
    | zero =>
      intro _ _
      apply Submodule.subset_span
      refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
      ext τ; simp [monomFn]
    | succ m ihm =>
      intro s g
      have hprod : (fun τ : Equiv.Perm (Fin n) => ∏ j : Fin (m + 1), ∏ i ∈ s j, (((τ i : ℕ) : ℚ) - g j i)) =
          (fun τ => (∏ i ∈ s 0, (((τ i : ℕ) : ℚ) - g 0 i)) *
            (∏ j : Fin m, ∏ i ∈ s j.succ, (((τ i : ℕ) : ℚ) - g j.succ i))) := by
        ext τ; exact Fin.prod_univ_succ _
      rw [hprod]
      have h0 : (fun τ : Equiv.Perm (Fin n) => ∏ i ∈ s 0, (((τ i : ℕ) : ℚ) - g 0 i)) ∈
          Submodule.span ℚ {f | ∃ a : Fin n → ℕ, (∀ k, a k ≤ 1) ∧ f = monomFn a} := by
        refine Submodule.span_mono ?_ (prod_linear_mem_span_monom (s 0) (g 0))
        rintro f ⟨a, ha, rfl⟩
        refine ⟨a, fun k => le_trans (ha k) (by split_ifs <;> omega), rfl⟩
      have hrest := ihm (fun j => s j.succ) (fun j => g j.succ)
      have hmul := mul_span_monom h0 hrest
      have h1m : 1 + m = m + 1 := by omega
      rw [h1m] at hmul
      exact hmul
  refine Submodule.span_le.mpr ?_ hspan
  rintro f ⟨a, ha, rfl⟩
  exact monomFn_mem_WSub hn d a ha

lemma feasible_le_des {n : ℕ} (hn : 1 ≤ n) (S : Strategy n) (d : ℕ) :
    (Feasible S d).card ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => des π ≤ d)).card := by
  have hli : LinearIndependent ℚ (fun U : {U // U ∈ Feasible S d} =>
      (⟨histPoly S d U, histPoly_mem_WSub hn S d U⟩ : WSub d)) := by
    have h := linearIndependent_histPoly S d
    exact h.of_comp (WSub d).subtype
  have h1 : Fintype.card {U // U ∈ Feasible S d} ≤ Module.finrank ℚ (WSub d) :=
    hli.fintype_card_le_finrank
  have h2 : Module.finrank ℚ (WSub (n := n) d) ≤
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => des π ≤ d)).card := by
    unfold WSub
    have hfin := finrank_span_le_card (R := ℚ)
      (Set.range (fun π : {π : Equiv.Perm (Fin n) // des π ≤ d} => monomFn (BExp π.1)))
    have hcard : (Set.range (fun π : {π : Equiv.Perm (Fin n) // des π ≤ d} => monomFn (BExp π.1))).toFinset.card ≤
        (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => des π ≤ d)).card := by
      have h1 : (Set.range (fun π : {π : Equiv.Perm (Fin n) // des π ≤ d} => monomFn (BExp π.1))).toFinset =
          (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => des π ≤ d)).image (fun π => monomFn (BExp π)) := by
        ext f; simp
      rw [h1]
      exact Finset.card_image_le
    exact le_trans hfin hcard
  have hle := le_trans h1 h2
  simpa [Fintype.card_coe] using hle

lemma sum_des_mul_two {n : ℕ} (hn : 1 ≤ n) :
    2 * ∑ π : Equiv.Perm (Fin n), des π = (n - 1) * Nat.factorial n := by
  have hrev : ∀ π : Equiv.Perm (Fin n), des π + des (Fin.revPerm * π) = n - 1 := by
    intro π
    unfold des
    have hdisj : Disjoint (desSet π) (desSet (Fin.revPerm * π)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      rcases hj1 with ⟨h, hlt1⟩
      rcases hj2 with ⟨_, hlt2⟩
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] at hlt2
      exact lt_asymm hlt1 hlt2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : desSet π ∪ desSet (Fin.revPerm * π) =
        Finset.univ.filter (fun j : Fin n => j.1 + 1 < n) := by
      ext j
      simp only [Finset.mem_union, desSet, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : π ⟨j.1 + 1, h⟩ ≠ π j := by
          intro heq
          have := π.injective heq
          have := congrArg Fin.val this
          simp at this
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    rw [hunion]
    have hcard : (Finset.univ.filter (fun j : Fin n => j.1 + 1 < n)).card = n - 1 := by
      have : Finset.univ.filter (fun j : Fin n => j.1 + 1 < n) = Finset.Iio ⟨n - 1, by omega⟩ := by
        ext j; simp [Fin.lt_iff_val_lt_val]; omega
      rw [this, Fin.card_Iio]
    exact hcard
  have hsum_rev : ∑ π : Equiv.Perm (Fin n), des (Fin.revPerm * π) =
      ∑ π : Equiv.Perm (Fin n), des π :=
    Equiv.sum_comp (Equiv.mulLeft Fin.revPerm) des
  calc 2 * ∑ π : Equiv.Perm (Fin n), des π
      = ∑ π : Equiv.Perm (Fin n), des π + ∑ π : Equiv.Perm (Fin n), des (Fin.revPerm * π) := by
        rw [hsum_rev, two_mul]
    _ = ∑ π : Equiv.Perm (Fin n), (des π + des (Fin.revPerm * π)) := (Finset.sum_add_distrib).symm
    _ = ∑ _π : Equiv.Perm (Fin n), (n - 1) := Finset.sum_congr rfl (fun π _ => hrev π)
    _ = (n - 1) * Nat.factorial n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, mul_comm]

lemma lower_bound {n : ℕ} (hn : 1 ≤ n) (S : Strategy n) (hS : SolvesAll S) :
    (n + 1) * Nat.factorial n ≤ 2 * ∑ w : Equiv.Perm (Fin n), numGuesses S hS w := by
  have hdes_lt : ∀ π : Equiv.Perm (Fin n), des π ≤ n - 1 := by
    intro π
    unfold des
    have hsub : desSet π ⊆ Finset.Iio ⟨n - 1, by omega⟩ := by
      intro j hj
      simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨h, _⟩
      simp [Fin.lt_iff_val_lt_val]; omega
    exact le_trans (Finset.card_le_card hsub) (by rw [Fin.card_Iio])
  have h1 : ∀ w : Equiv.Perm (Fin n),
      1 + ∑ d ∈ Finset.range (n - 1), (if d + 1 < numGuesses S hS w then 1 else 0) ≤
        numGuesses S hS w := by
    intro w
    have hpos : 1 ≤ numGuesses S hS w := Nat.succ_le_succ (Nat.zero_le _)
    have hsum : ∑ d ∈ Finset.range (n - 1), (if d + 1 < numGuesses S hS w then 1 else 0) =
        min (n - 1) (numGuesses S hS w - 1) := by
      rw [← Finset.card_filter]
      have : (Finset.range (n - 1)).filter (fun d => d + 1 < numGuesses S hS w) =
          Finset.range (min (n - 1) (numGuesses S hS w - 1)) := by
        ext d; simp; omega
      rw [this, Finset.card_range]
    rw [hsum]; omega
  have hsum_ge : Nat.factorial n + ∑ π : Equiv.Perm (Fin n), des π ≤
      ∑ w : Equiv.Perm (Fin n), numGuesses S hS w := by
    calc Nat.factorial n + ∑ π : Equiv.Perm (Fin n), des π
        = Nat.factorial n + ∑ π : Equiv.Perm (Fin n),
            ∑ d ∈ Finset.range (n - 1), (if d < des π then 1 else 0) := by
          congr 1; apply Finset.sum_congr rfl; intro π _
          rw [← Finset.card_filter]
          have : (Finset.range (n - 1)).filter (fun d => d < des π) = Finset.range (des π) := by
            ext d; simp; have := hdes_lt π; omega
          rw [this, Finset.card_range]
      _ = Nat.factorial n + ∑ d ∈ Finset.range (n - 1),
            (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => d < des π)).card := by
          congr 1; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro d _; rw [Finset.card_filter]
      _ ≤ Nat.factorial n + ∑ d ∈ Finset.range (n - 1),
            (Finset.univ.filter (fun w : Equiv.Perm (Fin n) => d + 1 < numGuesses S hS w)).card := by
          apply Nat.add_le_add_left
          apply Finset.sum_le_sum
          intro d _
          have hcomp1 : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => d < des π)).card +
              (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => des π ≤ d)).card = Nat.factorial n := by
            have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
              (p := fun π => d < des π)
            simp only [not_lt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
            exact this
          have hcomp2 : (Finset.univ.filter (fun w : Equiv.Perm (Fin n) => d + 1 < numGuesses S hS w)).card +
              (Finset.univ.filter (fun w : Equiv.Perm (Fin n) => numGuesses S hS w ≤ d + 1)).card = Nat.factorial n := by
            have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
              (p := fun w => d + 1 < numGuesses S hS w)
            simp only [not_lt, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at this
            exact this
          have hle := le_trans (solves_within_le_feasible S hS d) (feasible_le_des hn S d)
          omega
      _ = ∑ w : Equiv.Perm (Fin n),
            (1 + ∑ d ∈ Finset.range (n - 1), (if d + 1 < numGuesses S hS w then 1 else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin, smul_eq_mul, mul_one, Finset.sum_comm]
          congr 1; apply Finset.sum_congr rfl; intro d _; rw [Finset.card_filter]
      _ ≤ ∑ w : Equiv.Perm (Fin n), numGuesses S hS w :=
          Finset.sum_le_sum (fun w _ => h1 w)
  have h2 := Nat.mul_le_mul_left 2 hsum_ge
  rw [mul_add, sum_des_mul_two hn] at h2
  have : 2 + (n - 1) = n + 1 := by omega
  calc (n + 1) * n.factorial
      = (2 + (n - 1)) * n.factorial := by rw [this]
    _ = 2 * n.factorial + (n - 1) * n.factorial := by ring
    _ ≤ 2 * ∑ w : Equiv.Perm (Fin n), numGuesses S hS w := h2

end MO497111Proof

theorem OMA.solution : type_of% @OMA.S_mo_497111.main :=
  fun _ hn => ⟨fun S hS => MO497111Proof.lower_bound hn S hS, MO497111Proof.upper_bound hn⟩
