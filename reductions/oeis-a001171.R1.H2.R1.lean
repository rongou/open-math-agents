import OMAReductions.R_oeis_a001171_R1

namespace OMA.R_oeis_a001171_R1_H2_R1

open scoped BigOperators
open OMA.S_oeis_a001171 (IsMatching rowOf colOf rowGraph colGraph a)

def H1 : Prop :=
  let W (n : ℕ) : Polynomial ℚ := ∑ M : Equiv.Perm (Fin (2 * n)),
    if (∀ t : Fin (2 * n), M (M t) = t ∧ M t ≠ t) then
      Polynomial.X ^
        (Nat.card (rowGraph n M).ConnectedComponent +
         Nat.card (colGraph n M).ConnectedComponent)
    else 0
  let U (n : ℕ) : Polynomial ℚ := ∑ p : Equiv.Perm (Fin n),
    (Polynomial.X - 1) ^
      (Nat.card (SimpleGraph.fromRel (fun i j : Fin n => p i = j)).ConnectedComponent +
       Nat.card (SimpleGraph.fromRel (fun i j : Fin n =>
         j.val = ((p i).val + 1) % n)).ConnectedComponent)
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    Polynomial.C ((k : ℚ) - 1) *
      (W (k + 1) + (2 - 4 * Polynomial.X) * W k -
        Polynomial.C ((2 * (k : ℚ) - 1) ^ 2) * W (k - 1)) =
    3 * ((2 * Polynomial.X - Polynomial.C ((k : ℚ) + 1)) * U k - U (k + 1))

def H2 : Prop :=
  let W (n : ℕ) : Polynomial ℚ := ∑ M : Equiv.Perm (Fin (2 * n)),
    if (∀ t : Fin (2 * n), M (M t) = t ∧ M t ≠ t) then
      Polynomial.X ^
        (Nat.card (rowGraph n M).ConnectedComponent +
         Nat.card (colGraph n M).ConnectedComponent)
    else 0
  let U (n : ℕ) : Polynomial ℚ := ∑ p : Equiv.Perm (Fin n),
    (Polynomial.X - 1) ^
      (Nat.card (SimpleGraph.fromRel (fun i j : Fin n => p i = j)).ConnectedComponent +
       Nat.card (SimpleGraph.fromRel (fun i j : Fin n =>
         j.val = ((p i).val + 1) % n)).ConnectedComponent)
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 →
    Polynomial.C ((k : ℚ) - 1) *
      (W (k + 1) + (2 - 4 * Polynomial.X) * W k -
        Polynomial.C ((2 * (k : ℚ) - 1) ^ 2) * W (k - 1)) =
    3 * ((2 * Polynomial.X - Polynomial.C ((k : ℚ) + 1)) * U k - U (k + 1))

section

private lemma bfs_mono {n : ℕ} (adj : Fin n → Fin n → Bool) (s : Fin n → Bool) (v : Fin n)
    (hs : s v = true) :
    (fun x => s x || (List.finRange n).any (fun w => s w && adj w x)) v = true := by
  simp [hs]

private lemma bfs_iter_mono {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ d1 d2 : ℕ, d1 ≤ d2 → ∀ s : Fin n → Bool, ∀ v : Fin n,
      (Nat.iterate (fun s x => s x || (List.finRange n).any (fun w => s w && adj w x)) d1 s) v = true →
      (Nat.iterate (fun s x => s x || (List.finRange n).any (fun w => s w && adj w x)) d2 s) v = true := by
  intro d1 d2 hle s v h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k generalizing s with
  | zero => simpa using h1
  | succ k ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact bfs_mono adj _ v (ih s h1)

private lemma bfs_walk {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, G.Adj u v ↔ adj u v = true)
    {x y : Fin n} (w : G.Walk x y) :
    ∀ s : Fin n → Bool, s x = true →
      (Nat.iterate (fun s z => s z || (List.finRange n).any (fun u => s u && adj u z)) w.length s) y = true := by
  induction w with
  | nil =>
      intro s hs
      simpa using hs
  | @cons a b c h w' ih =>
      intro s hs
      rw [SimpleGraph.Walk.length_cons, Function.iterate_succ_apply]
      apply ih
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, Bool.and_eq_true, true_and]
      exact Or.inr ⟨a, hs, (hadj a b).mp h⟩

private lemma bfs_sound {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) (u : Fin n) :
    ∀ d : ℕ, ∀ v : Fin n,
      (Nat.iterate (fun s z => s z || (List.finRange n).any (fun w => s w && adj w z)) d
        (fun z => decide (u = z))) v = true →
      G.Reachable u v := by
  intro d
  induction d with
  | zero =>
      intro v hv
      simp only [Function.iterate_zero_apply, decide_eq_true_eq] at hv
      subst hv
      exact SimpleGraph.Reachable.refl _
  | succ d ih =>
      intro v hv
      rw [Function.iterate_succ_apply'] at hv
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, Bool.and_eq_true, true_and] at hv
      rcases hv with hv | ⟨w, hw, hwa⟩
      · exact ih v hv
      · exact (ih w hw).trans ((hadj w v).mpr hwa).reachable

private lemma bfs_iff_reachable {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) (u v : Fin n) :
    (Nat.iterate (fun s z => s z || (List.finRange n).any (fun w => s w && adj w z)) n
      (fun z => decide (u = z))) v = true ↔ G.Reachable u v := by
  constructor
  · exact bfs_sound G adj hadj u n v
  · intro hreach
    apply hreach.elim_path
    rintro ⟨p, hp⟩
    have hnodup : p.support.Nodup := hp.support_nodup
    have hlen : p.support.length ≤ Fintype.card (Fin n) := hnodup.length_le_card
    have hlen_lt : p.length < n := by
      have hs : p.support.length = p.length + 1 := p.length_support.symm ▸ rfl
      have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
      omega
    have hw := bfs_walk G adj hadj p (fun z => decide (u = z)) (by simp)
    exact bfs_iter_mono _ p.length n (by omega) _ v hw

private lemma card_cc_eq_of_reach {n : ℕ} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) :
    Nat.card G.ConnectedComponent =
      (Finset.univ.filter (fun i : Fin n =>
        (List.finRange n).all (fun j =>
          !(decide (j.val < i.val)) ||
          !((Nat.iterate (fun s z => s z || (List.finRange n).any (fun w => s w && adj w z)) n
            (fun z => decide (i = z))) j)))).card := by
  let Smin : Finset (Fin n) := Finset.univ.filter (fun i : Fin n =>
    (List.finRange n).all (fun j =>
      !(decide (j.val < i.val)) ||
      !((Nat.iterate (fun s z => s z || (List.finRange n).any (fun w => s w && adj w z)) n
        (fun z => decide (i = z))) j)))
  have hisMin_iff : ∀ i : Fin n, i ∈ Smin ↔ ∀ j : Fin n, j.val < i.val → ¬ G.Reachable i j := by
    intro i
    dsimp [Smin]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true, List.mem_finRange,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, true_implies]
    constructor
    · intro h j hj hreach
      rcases h j with hle | hn
      · omega
      · have htrue := (bfs_iff_reachable G adj hadj i j).mpr hreach
        rw [htrue] at hn
        cases hn
    · intro h j
      by_cases hj : j.val < i.val
      · right
        by_contra hh
        have htrue := Bool.eq_true_of_not_eq_false hh
        exact h j hj ((bfs_iff_reachable G adj hadj i j).mp htrue)
      · left; omega
  classical
  have hne : ∀ c : G.ConnectedComponent,
      (Finset.univ.filter (fun x : Fin n => G.connectedComponentMk x = c)).Nonempty :=
    fun c => Quot.inductionOn c (fun x => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩)
  trans Nat.card Smin
  · refine Nat.card_congr
      { toFun := fun c =>
          let S := Finset.univ.filter (fun x : Fin n => G.connectedComponentMk x = c)
          ⟨S.min' (hne c), Finset.mem_coe.mpr ((hisMin_iff _).mpr ?_)⟩
        invFun := fun x => G.connectedComponentMk x.1
        left_inv := ?_
        right_inv := ?_ }
    · intro j hj hreach
      have hj_mem : j ∈ Finset.univ.filter (fun x : Fin n => G.connectedComponentMk x = c) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ j, ?_⟩
        have hmin_mem := Finset.min'_mem _ (hne c)
        rw [Finset.mem_filter] at hmin_mem
        rw [← hmin_mem.2]
        exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
      have hle := Finset.min'_le _ j hj_mem
      exact absurd hj (not_lt_of_ge hle)
    · intro c
      have hmin_mem := Finset.min'_mem _ (hne c)
      rw [Finset.mem_filter] at hmin_mem
      exact hmin_mem.2
    · rintro ⟨i, hi⟩
      dsimp only
      apply Subtype.ext
      dsimp only
      rw [hisMin_iff] at hi
      have hmin_mem := Finset.min'_mem
        (Finset.univ.filter (fun x : Fin n => G.connectedComponentMk x = G.connectedComponentMk i))
        (hne _)
      rw [Finset.mem_filter] at hmin_mem
      have hreach : G.Reachable i _ := SimpleGraph.ConnectedComponent.eq.mp hmin_mem.2.symm
      have hi_mem : i ∈ Finset.univ.filter (fun x : Fin n => G.connectedComponentMk x = G.connectedComponentMk i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hle1 := Finset.min'_le _ i hi_mem
      by_contra hne_val
      have hlt : (Finset.univ.filter (fun x : Fin n => G.connectedComponentMk x = G.connectedComponentMk i)).min' (hne _) < i :=
        lt_of_le_of_ne hle1 hne_val
      exact hi _ hlt hreach
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma connected_iff_of_reach {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) :
    G.Connected ↔
      (List.finRange n).all (fun j =>
        (Nat.iterate (fun s z => s z || (List.finRange n).any (fun w => s w && adj w z)) n
          (fun z => decide (⟨0, hn⟩ = z))) j) = true := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, bfs_iff_reachable G adj hadj]
  constructor
  · rintro ⟨u, hu⟩ j
    exact (hu ⟨0, hn⟩).symm.trans (hu j)
  · intro h
    exact ⟨⟨0, hn⟩, h⟩

private lemma fromRel_hadj {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (u v : Fin n) :
    (SimpleGraph.fromRel r).Adj u v ↔
      (!(u == v) && (decide (r u v) || decide (r v u))) = true := by
  rw [SimpleGraph.fromRel_adj]
  simp [Bool.and_eq_true, Bool.or_eq_true]

private lemma rowGraph_hadj {n : ℕ} (M : Equiv.Perm (Fin (2 * n))) (u v : Fin n) :
    (rowGraph n M).Adj u v ↔
      (!(u == v) && ((List.finRange (2 * n)).any (fun t => rowOf n t == u && rowOf n (M t) == v) ||
        (List.finRange (2 * n)).any (fun t => rowOf n t == v && rowOf n (M t) == u))) = true := by
  dsimp [rowGraph]
  rw [SimpleGraph.fromRel_adj]
  simp [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, beq_iff_eq]

private lemma colGraph_hadj {n : ℕ} (M : Equiv.Perm (Fin (2 * n))) (u v : Fin n) :
    (colGraph n M).Adj u v ↔
      (!(u == v) && ((List.finRange (2 * n)).any (fun t => colOf n t == u && colOf n (M t) == v) ||
        (List.finRange (2 * n)).any (fun t => colOf n t == v && colOf n (M t) == u))) = true := by
  dsimp [colGraph]
  rw [SimpleGraph.fromRel_adj]
  simp [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, beq_iff_eq]

private lemma a_one_eq : a 1 = 1 := by
  dsimp [a]
  have h1 : ∀ M : Equiv.Perm (Fin 2), IsMatching M ↔ M = Equiv.swap 0 1 := by
    intro M
    constructor
    · intro hM
      apply Equiv.Perm.ext; intro x
      have h0 : M 0 = 1 := by have := (hM 0).2; omega
      have h1' : M 1 = 0 := by have := (hM 1).2; omega
      fin_cases x
      · exact h0.trans (by decide : (1 : Fin 2) = (Equiv.swap 0 1) 0)
      · exact h1'.trans (by decide : (0 : Fin 2) = (Equiv.swap 0 1) 1)
    · rintro rfl t
      fin_cases t <;> decide
  have hconn : (rowGraph 1 (Equiv.swap (0 : Fin 2) 1)).Connected ∧
      (colGraph 1 (Equiv.swap (0 : Fin 2) 1)).Connected := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _),
        connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hcard : Nat.card {M : Equiv.Perm (Fin 2) //
      IsMatching M ∧ (rowGraph 1 M).Connected ∧ (colGraph 1 M).Connected} = Nat.card (Fin 1) := by
    refine Nat.card_congr
      { toFun := fun _ => 0
        invFun := fun _ => ⟨Equiv.swap 0 1, (h1 _).mpr rfl, hconn⟩
        left_inv := fun ⟨M, hM, _⟩ => Subtype.ext ((h1 M).mp hM).symm
        right_inv := fun i => Fin.ext (by omega) }
  simpa using hcard

private lemma a_two_eq : a 2 = 1 := by
  dsimp [a]
  let m0 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let m1 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  let m2 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
  have hm_eq : ∀ M : Equiv.Perm (Fin 4), IsMatching M → M = m0 ∨ M = m1 ∨ M = m2 := by
    intro M hM
    have hM0 := hM 0
    have hM1 := hM 1
    have hM2 := hM 2
    have hcases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases hcases (M 0) with h0 | h0 | h0 | h0
    · exact absurd h0 hM0.2
    · left
      have h1' : M 1 = 0 := by rw [← h0]; exact hM0.1
      have h2' : M 2 = 3 := by
        have h2a : M 2 ≠ 0 := fun e => by have := M.injective (e.trans h1'.symm); contradiction
        have h2b : M 2 ≠ 1 := fun e => by have := M.injective (e.trans h0.symm); contradiction
        have h2c : M 2 ≠ 2 := hM2.2
        omega
      have h3' : M 3 = 2 := by rw [← h2']; exact hM2.1
      apply Equiv.Perm.ext; intro x
      fin_cases x
      · exact h0.trans (by decide : (1 : Fin 4) = m0 0)
      · exact h1'.trans (by decide : (0 : Fin 4) = m0 1)
      · exact h2'.trans (by decide : (3 : Fin 4) = m0 2)
      · exact h3'.trans (by decide : (2 : Fin 4) = m0 3)
    · right; left
      have h2' : M 2 = 0 := by rw [← h0]; exact hM0.1
      have h1' : M 1 = 3 := by
        have h1a : M 1 ≠ 0 := fun e => by have := M.injective (e.trans h2'.symm); contradiction
        have h1b : M 1 ≠ 2 := fun e => by have := M.injective (e.trans h0.symm); contradiction
        have h1c : M 1 ≠ 1 := hM1.2
        omega
      have h3' : M 3 = 1 := by rw [← h1']; exact hM1.1
      apply Equiv.Perm.ext; intro x
      fin_cases x
      · exact h0.trans (by decide : (2 : Fin 4) = m1 0)
      · exact h1'.trans (by decide : (3 : Fin 4) = m1 1)
      · exact h2'.trans (by decide : (0 : Fin 4) = m1 2)
      · exact h3'.trans (by decide : (1 : Fin 4) = m1 3)
    · right; right
      have h3' : M 3 = 0 := by rw [← h0]; exact hM0.1
      have h1' : M 1 = 2 := by
        have h1a : M 1 ≠ 0 := fun e => by have := M.injective (e.trans h3'.symm); contradiction
        have h1b : M 1 ≠ 3 := fun e => by have := M.injective (e.trans h0.symm); contradiction
        have h1c : M 1 ≠ 1 := hM1.2
        omega
      have h2' : M 2 = 1 := by rw [← h1']; exact hM1.1
      apply Equiv.Perm.ext; intro x
      fin_cases x
      · exact h0.trans (by decide : (3 : Fin 4) = m2 0)
      · exact h1'.trans (by decide : (2 : Fin 4) = m2 1)
      · exact h2'.trans (by decide : (1 : Fin 4) = m2 2)
      · exact h3'.trans (by decide : (0 : Fin 4) = m2 3)
  have hm1_match : IsMatching m1 := fun t => by fin_cases t <;> decide
  have hm0_nconn : ¬ ((rowGraph 2 m0).Connected ∧ (colGraph 2 m0).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _),
        connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hm2_nconn : ¬ ((rowGraph 2 m2).Connected ∧ (colGraph 2 m2).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _),
        connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hm1_conn : (rowGraph 2 m1).Connected ∧ (colGraph 2 m1).Connected := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _),
        connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have huniq : ∀ M : Equiv.Perm (Fin 4),
      (IsMatching M ∧ (rowGraph 2 M).Connected ∧ (colGraph 2 M).Connected) → M = m1 := by
    rintro M ⟨hM, hc⟩
    rcases hm_eq M hM with rfl | rfl | rfl
    · exact absurd hc hm0_nconn
    · rfl
    · exact absurd hc hm2_nconn
  have hcard : Nat.card {M : Equiv.Perm (Fin 4) //
      IsMatching M ∧ (rowGraph 2 M).Connected ∧ (colGraph 2 M).Connected} = Nat.card (Fin 1) := by
    refine Nat.card_congr
      { toFun := fun _ => 0
        invFun := fun _ => ⟨m1, hm1_match, hm1_conn⟩
        left_inv := fun ⟨M, h⟩ => Subtype.ext (huniq M h).symm
        right_inv := fun i => Fin.ext (by omega) }
  simpa using hcard

private lemma a_three_eq : a 3 = 4 := by
  dsimp [a]
  let m0 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1 * Equiv.swap (2 : Fin 6) 3 * Equiv.swap (4 : Fin 6) 5
  let m1 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1 * Equiv.swap (2 : Fin 6) 4 * Equiv.swap (3 : Fin 6) 5
  let m2 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1 * Equiv.swap (2 : Fin 6) 5 * Equiv.swap (3 : Fin 6) 4
  let m3 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 2 * Equiv.swap (1 : Fin 6) 3 * Equiv.swap (4 : Fin 6) 5
  let m4 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 2 * Equiv.swap (1 : Fin 6) 4 * Equiv.swap (3 : Fin 6) 5
  let m5 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 2 * Equiv.swap (1 : Fin 6) 5 * Equiv.swap (3 : Fin 6) 4
  let m6 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 3 * Equiv.swap (1 : Fin 6) 2 * Equiv.swap (4 : Fin 6) 5
  let m7 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 3 * Equiv.swap (1 : Fin 6) 4 * Equiv.swap (2 : Fin 6) 5
  let m8 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 3 * Equiv.swap (1 : Fin 6) 5 * Equiv.swap (2 : Fin 6) 4
  let m9 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 4 * Equiv.swap (1 : Fin 6) 2 * Equiv.swap (3 : Fin 6) 5
  let m10 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 4 * Equiv.swap (1 : Fin 6) 3 * Equiv.swap (2 : Fin 6) 5
  let m11 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 4 * Equiv.swap (1 : Fin 6) 5 * Equiv.swap (2 : Fin 6) 3
  let m12 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 5 * Equiv.swap (1 : Fin 6) 2 * Equiv.swap (3 : Fin 6) 4
  let m13 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 5 * Equiv.swap (1 : Fin 6) 3 * Equiv.swap (2 : Fin 6) 4
  let m14 : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 5 * Equiv.swap (1 : Fin 6) 4 * Equiv.swap (2 : Fin 6) 3
  have hm_eq : ∀ M : Equiv.Perm (Fin 6), IsMatching M → M = m0 ∨ M = m1 ∨ M = m2 ∨ M = m3 ∨ M = m4 ∨ M = m5 ∨ M = m6 ∨ M = m7 ∨ M = m8 ∨ M = m9 ∨ M = m10 ∨ M = m11 ∨ M = m12 ∨ M = m13 ∨ M = m14 := by
    intro M hM
    have hcases : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by decide
    rcases hcases (M 0) with h0 | h0 | h0 | h0 | h0 | h0
    · exact absurd h0 (hM 0).2
    · have hk : M 1 = 0 := by rw [← h0]; exact (hM 0).1
      rcases hcases (M 2) with hx | hx | hx | hx | hx | hx
      · exact absurd (M.injective (hx.trans hk.symm)) (by decide)
      · exact absurd (M.injective (hx.trans h0.symm)) (by decide)
      · exact absurd hx (hM 2).2
      · left
        have hy : M 3 = 2 := by rw [← hx]; exact (hM 2).1
        have hu : M 4 = 5 := by
          have hne_0 : M 4 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_1 : M 4 ≠ 1 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_2 : M 4 ≠ 2 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_3 : M 4 ≠ 3 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_4 : M 4 ≠ 4 := (hM 4).2
          omega
        have hv : M 5 = 4 := by rw [← hu]; exact (hM 4).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (1 : Fin 6) = m0 0)
        · exact hk.trans (by decide : (0 : Fin 6) = m0 1)
        · exact hx.trans (by decide : (3 : Fin 6) = m0 2)
        · exact hy.trans (by decide : (2 : Fin 6) = m0 3)
        · exact hu.trans (by decide : (5 : Fin 6) = m0 4)
        · exact hv.trans (by decide : (4 : Fin 6) = m0 5)
      · right; left
        have hy : M 4 = 2 := by rw [← hx]; exact (hM 2).1
        have hu : M 3 = 5 := by
          have hne_0 : M 3 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_1 : M 3 ≠ 1 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_2 : M 3 ≠ 2 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_4 : M 3 ≠ 4 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_3 : M 3 ≠ 3 := (hM 3).2
          omega
        have hv : M 5 = 3 := by rw [← hu]; exact (hM 3).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (1 : Fin 6) = m1 0)
        · exact hk.trans (by decide : (0 : Fin 6) = m1 1)
        · exact hx.trans (by decide : (4 : Fin 6) = m1 2)
        · exact hu.trans (by decide : (5 : Fin 6) = m1 3)
        · exact hy.trans (by decide : (2 : Fin 6) = m1 4)
        · exact hv.trans (by decide : (3 : Fin 6) = m1 5)
      · right; right; left
        have hy : M 5 = 2 := by rw [← hx]; exact (hM 2).1
        have hu : M 3 = 4 := by
          have hne_0 : M 3 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_1 : M 3 ≠ 1 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_2 : M 3 ≠ 2 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_5 : M 3 ≠ 5 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_3 : M 3 ≠ 3 := (hM 3).2
          omega
        have hv : M 4 = 3 := by rw [← hu]; exact (hM 3).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (1 : Fin 6) = m2 0)
        · exact hk.trans (by decide : (0 : Fin 6) = m2 1)
        · exact hx.trans (by decide : (5 : Fin 6) = m2 2)
        · exact hu.trans (by decide : (4 : Fin 6) = m2 3)
        · exact hv.trans (by decide : (3 : Fin 6) = m2 4)
        · exact hy.trans (by decide : (2 : Fin 6) = m2 5)
    · have hk : M 2 = 0 := by rw [← h0]; exact (hM 0).1
      rcases hcases (M 1) with hx | hx | hx | hx | hx | hx
      · exact absurd (M.injective (hx.trans hk.symm)) (by decide)
      · exact absurd hx (hM 1).2
      · exact absurd (M.injective (hx.trans h0.symm)) (by decide)
      · right; right; right; left
        have hy : M 3 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 4 = 5 := by
          have hne_0 : M 4 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_2 : M 4 ≠ 2 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 4 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_3 : M 4 ≠ 3 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_4 : M 4 ≠ 4 := (hM 4).2
          omega
        have hv : M 5 = 4 := by rw [← hu]; exact (hM 4).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (2 : Fin 6) = m3 0)
        · exact hx.trans (by decide : (3 : Fin 6) = m3 1)
        · exact hk.trans (by decide : (0 : Fin 6) = m3 2)
        · exact hy.trans (by decide : (1 : Fin 6) = m3 3)
        · exact hu.trans (by decide : (5 : Fin 6) = m3 4)
        · exact hv.trans (by decide : (4 : Fin 6) = m3 5)
      · right; right; right; right; left
        have hy : M 4 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 3 = 5 := by
          have hne_0 : M 3 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_2 : M 3 ≠ 2 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 3 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_4 : M 3 ≠ 4 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_3 : M 3 ≠ 3 := (hM 3).2
          omega
        have hv : M 5 = 3 := by rw [← hu]; exact (hM 3).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (2 : Fin 6) = m4 0)
        · exact hx.trans (by decide : (4 : Fin 6) = m4 1)
        · exact hk.trans (by decide : (0 : Fin 6) = m4 2)
        · exact hu.trans (by decide : (5 : Fin 6) = m4 3)
        · exact hy.trans (by decide : (1 : Fin 6) = m4 4)
        · exact hv.trans (by decide : (3 : Fin 6) = m4 5)
      · right; right; right; right; right; left
        have hy : M 5 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 3 = 4 := by
          have hne_0 : M 3 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_2 : M 3 ≠ 2 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 3 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_5 : M 3 ≠ 5 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_3 : M 3 ≠ 3 := (hM 3).2
          omega
        have hv : M 4 = 3 := by rw [← hu]; exact (hM 3).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (2 : Fin 6) = m5 0)
        · exact hx.trans (by decide : (5 : Fin 6) = m5 1)
        · exact hk.trans (by decide : (0 : Fin 6) = m5 2)
        · exact hu.trans (by decide : (4 : Fin 6) = m5 3)
        · exact hv.trans (by decide : (3 : Fin 6) = m5 4)
        · exact hy.trans (by decide : (1 : Fin 6) = m5 5)
    · have hk : M 3 = 0 := by rw [← h0]; exact (hM 0).1
      rcases hcases (M 1) with hx | hx | hx | hx | hx | hx
      · exact absurd (M.injective (hx.trans hk.symm)) (by decide)
      · exact absurd hx (hM 1).2
      · right; right; right; right; right; right; left
        have hy : M 2 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 4 = 5 := by
          have hne_0 : M 4 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_3 : M 4 ≠ 3 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 4 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_2 : M 4 ≠ 2 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_4 : M 4 ≠ 4 := (hM 4).2
          omega
        have hv : M 5 = 4 := by rw [← hu]; exact (hM 4).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (3 : Fin 6) = m6 0)
        · exact hx.trans (by decide : (2 : Fin 6) = m6 1)
        · exact hy.trans (by decide : (1 : Fin 6) = m6 2)
        · exact hk.trans (by decide : (0 : Fin 6) = m6 3)
        · exact hu.trans (by decide : (5 : Fin 6) = m6 4)
        · exact hv.trans (by decide : (4 : Fin 6) = m6 5)
      · exact absurd (M.injective (hx.trans h0.symm)) (by decide)
      · right; right; right; right; right; right; right; left
        have hy : M 4 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 2 = 5 := by
          have hne_0 : M 2 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_3 : M 2 ≠ 3 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 2 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_4 : M 2 ≠ 4 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_2 : M 2 ≠ 2 := (hM 2).2
          omega
        have hv : M 5 = 2 := by rw [← hu]; exact (hM 2).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (3 : Fin 6) = m7 0)
        · exact hx.trans (by decide : (4 : Fin 6) = m7 1)
        · exact hu.trans (by decide : (5 : Fin 6) = m7 2)
        · exact hk.trans (by decide : (0 : Fin 6) = m7 3)
        · exact hy.trans (by decide : (1 : Fin 6) = m7 4)
        · exact hv.trans (by decide : (2 : Fin 6) = m7 5)
      · right; right; right; right; right; right; right; right; left
        have hy : M 5 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 2 = 4 := by
          have hne_0 : M 2 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_3 : M 2 ≠ 3 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 2 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_5 : M 2 ≠ 5 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_2 : M 2 ≠ 2 := (hM 2).2
          omega
        have hv : M 4 = 2 := by rw [← hu]; exact (hM 2).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (3 : Fin 6) = m8 0)
        · exact hx.trans (by decide : (5 : Fin 6) = m8 1)
        · exact hu.trans (by decide : (4 : Fin 6) = m8 2)
        · exact hk.trans (by decide : (0 : Fin 6) = m8 3)
        · exact hv.trans (by decide : (2 : Fin 6) = m8 4)
        · exact hy.trans (by decide : (1 : Fin 6) = m8 5)
    · have hk : M 4 = 0 := by rw [← h0]; exact (hM 0).1
      rcases hcases (M 1) with hx | hx | hx | hx | hx | hx
      · exact absurd (M.injective (hx.trans hk.symm)) (by decide)
      · exact absurd hx (hM 1).2
      · right; right; right; right; right; right; right; right; right; left
        have hy : M 2 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 3 = 5 := by
          have hne_0 : M 3 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_4 : M 3 ≠ 4 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 3 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_2 : M 3 ≠ 2 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_3 : M 3 ≠ 3 := (hM 3).2
          omega
        have hv : M 5 = 3 := by rw [← hu]; exact (hM 3).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (4 : Fin 6) = m9 0)
        · exact hx.trans (by decide : (2 : Fin 6) = m9 1)
        · exact hy.trans (by decide : (1 : Fin 6) = m9 2)
        · exact hu.trans (by decide : (5 : Fin 6) = m9 3)
        · exact hk.trans (by decide : (0 : Fin 6) = m9 4)
        · exact hv.trans (by decide : (3 : Fin 6) = m9 5)
      · right; right; right; right; right; right; right; right; right; right; left
        have hy : M 3 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 2 = 5 := by
          have hne_0 : M 2 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_4 : M 2 ≠ 4 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 2 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_3 : M 2 ≠ 3 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_2 : M 2 ≠ 2 := (hM 2).2
          omega
        have hv : M 5 = 2 := by rw [← hu]; exact (hM 2).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (4 : Fin 6) = m10 0)
        · exact hx.trans (by decide : (3 : Fin 6) = m10 1)
        · exact hu.trans (by decide : (5 : Fin 6) = m10 2)
        · exact hy.trans (by decide : (1 : Fin 6) = m10 3)
        · exact hk.trans (by decide : (0 : Fin 6) = m10 4)
        · exact hv.trans (by decide : (2 : Fin 6) = m10 5)
      · exact absurd (M.injective (hx.trans h0.symm)) (by decide)
      · right; right; right; right; right; right; right; right; right; right; right; left
        have hy : M 5 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 2 = 3 := by
          have hne_0 : M 2 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_4 : M 2 ≠ 4 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 2 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_5 : M 2 ≠ 5 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_2 : M 2 ≠ 2 := (hM 2).2
          omega
        have hv : M 3 = 2 := by rw [← hu]; exact (hM 2).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (4 : Fin 6) = m11 0)
        · exact hx.trans (by decide : (5 : Fin 6) = m11 1)
        · exact hu.trans (by decide : (3 : Fin 6) = m11 2)
        · exact hv.trans (by decide : (2 : Fin 6) = m11 3)
        · exact hk.trans (by decide : (0 : Fin 6) = m11 4)
        · exact hy.trans (by decide : (1 : Fin 6) = m11 5)
    · have hk : M 5 = 0 := by rw [← h0]; exact (hM 0).1
      rcases hcases (M 1) with hx | hx | hx | hx | hx | hx
      · exact absurd (M.injective (hx.trans hk.symm)) (by decide)
      · exact absurd hx (hM 1).2
      · right; right; right; right; right; right; right; right; right; right; right; right; left
        have hy : M 2 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 3 = 4 := by
          have hne_0 : M 3 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_5 : M 3 ≠ 5 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 3 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_2 : M 3 ≠ 2 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_3 : M 3 ≠ 3 := (hM 3).2
          omega
        have hv : M 4 = 3 := by rw [← hu]; exact (hM 3).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (5 : Fin 6) = m12 0)
        · exact hx.trans (by decide : (2 : Fin 6) = m12 1)
        · exact hy.trans (by decide : (1 : Fin 6) = m12 2)
        · exact hu.trans (by decide : (4 : Fin 6) = m12 3)
        · exact hv.trans (by decide : (3 : Fin 6) = m12 4)
        · exact hk.trans (by decide : (0 : Fin 6) = m12 5)
      · right; right; right; right; right; right; right; right; right; right; right; right; right; left
        have hy : M 3 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 2 = 4 := by
          have hne_0 : M 2 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_5 : M 2 ≠ 5 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 2 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_3 : M 2 ≠ 3 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_2 : M 2 ≠ 2 := (hM 2).2
          omega
        have hv : M 4 = 2 := by rw [← hu]; exact (hM 2).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (5 : Fin 6) = m13 0)
        · exact hx.trans (by decide : (3 : Fin 6) = m13 1)
        · exact hu.trans (by decide : (4 : Fin 6) = m13 2)
        · exact hy.trans (by decide : (1 : Fin 6) = m13 3)
        · exact hv.trans (by decide : (2 : Fin 6) = m13 4)
        · exact hk.trans (by decide : (0 : Fin 6) = m13 5)
      · right; right; right; right; right; right; right; right; right; right; right; right; right; right
        have hy : M 4 = 1 := by rw [← hx]; exact (hM 1).1
        have hu : M 2 = 3 := by
          have hne_0 : M 2 ≠ 0 := fun e => absurd (M.injective (e.trans hk.symm)) (by decide)
          have hne_5 : M 2 ≠ 5 := fun e => absurd (M.injective (e.trans h0.symm)) (by decide)
          have hne_1 : M 2 ≠ 1 := fun e => absurd (M.injective (e.trans hy.symm)) (by decide)
          have hne_4 : M 2 ≠ 4 := fun e => absurd (M.injective (e.trans hx.symm)) (by decide)
          have hne_2 : M 2 ≠ 2 := (hM 2).2
          omega
        have hv : M 3 = 2 := by rw [← hu]; exact (hM 2).1
        apply Equiv.Perm.ext; intro z
        fin_cases z
        · exact h0.trans (by decide : (5 : Fin 6) = m14 0)
        · exact hx.trans (by decide : (4 : Fin 6) = m14 1)
        · exact hu.trans (by decide : (3 : Fin 6) = m14 2)
        · exact hv.trans (by decide : (2 : Fin 6) = m14 3)
        · exact hy.trans (by decide : (1 : Fin 6) = m14 4)
        · exact hk.trans (by decide : (0 : Fin 6) = m14 5)
      · exact absurd (M.injective (hx.trans h0.symm)) (by decide)
  have hconn_4 : (rowGraph 3 m4).Connected ∧ (colGraph 3 m4).Connected := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hconn_7 : (rowGraph 3 m7).Connected ∧ (colGraph 3 m7).Connected := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hconn_8 : (rowGraph 3 m8).Connected ∧ (colGraph 3 m8).Connected := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hconn_10 : (rowGraph 3 m10).Connected ∧ (colGraph 3 m10).Connected := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hnconn_0 : ¬ ((rowGraph 3 m0).Connected ∧ (colGraph 3 m0).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hnconn_1 : ¬ ((rowGraph 3 m1).Connected ∧ (colGraph 3 m1).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hnconn_2 : ¬ ((rowGraph 3 m2).Connected ∧ (colGraph 3 m2).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hnconn_3 : ¬ ((rowGraph 3 m3).Connected ∧ (colGraph 3 m3).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hnconn_5 : ¬ ((rowGraph 3 m5).Connected ∧ (colGraph 3 m5).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hnconn_6 : ¬ ((rowGraph 3 m6).Connected ∧ (colGraph 3 m6).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hnconn_9 : ¬ ((rowGraph 3 m9).Connected ∧ (colGraph 3 m9).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hnconn_11 : ¬ ((rowGraph 3 m11).Connected ∧ (colGraph 3 m11).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hnconn_12 : ¬ ((rowGraph 3 m12).Connected ∧ (colGraph 3 m12).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hnconn_13 : ¬ ((rowGraph 3 m13).Connected ∧ (colGraph 3 m13).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hnconn_14 : ¬ ((rowGraph 3 m14).Connected ∧ (colGraph 3 m14).Connected) := by
    rw [connected_iff_of_reach (by omega) _ _ (rowGraph_hadj _), connected_iff_of_reach (by omega) _ _ (colGraph_hadj _)]
    decide
  have hmatch_4 : IsMatching m4 := fun t => by fin_cases t <;> decide
  have hmatch_7 : IsMatching m7 := fun t => by fin_cases t <;> decide
  have hmatch_8 : IsMatching m8 := fun t => by fin_cases t <;> decide
  have hmatch_10 : IsMatching m10 := fun t => by fin_cases t <;> decide
  have h4 : ∀ M : Equiv.Perm (Fin 6), (IsMatching M ∧ (rowGraph 3 M).Connected ∧ (colGraph 3 M).Connected) → M = m4 ∨ M = m7 ∨ M = m8 ∨ M = m10 := by
    rintro M ⟨hM, hc⟩
    rcases hm_eq M hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hc hnconn_0
    · exact absurd hc hnconn_1
    · exact absurd hc hnconn_2
    · exact absurd hc hnconn_3
    · left; rfl
    · exact absurd hc hnconn_5
    · exact absurd hc hnconn_6
    · right; left; rfl
    · right; right; left; rfl
    · exact absurd hc hnconn_9
    · right; right; right; rfl
    · exact absurd hc hnconn_11
    · exact absurd hc hnconn_12
    · exact absurd hc hnconn_13
    · exact absurd hc hnconn_14
  have hd01 : m4 ≠ m7 := by intro e; exact absurd (congrArg (fun f => f 0) e) (by decide)
  have hd02 : m4 ≠ m8 := by intro e; exact absurd (congrArg (fun f => f 0) e) (by decide)
  have hd03 : m4 ≠ m10 := by intro e; exact absurd (congrArg (fun f => f 0) e) (by decide)
  have hd12 : m7 ≠ m8 := by intro e; exact absurd (congrArg (fun f => f 1) e) (by decide)
  have hd13 : m7 ≠ m10 := by intro e; exact absurd (congrArg (fun f => f 0) e) (by decide)
  have hd23 : m8 ≠ m10 := by intro e; exact absurd (congrArg (fun f => f 0) e) (by decide)
  have hcard : Nat.card {M : Equiv.Perm (Fin 6) //
      IsMatching M ∧ (rowGraph 3 M).Connected ∧ (colGraph 3 M).Connected} = Nat.card (Fin 4) := by
    refine Nat.card_congr
      { toFun := fun M => if M.1 = m4 then 0 else if M.1 = m7 then 1 else if M.1 = m8 then 2 else 3
        invFun := fun i => match i with | ⟨0, _⟩ => ⟨m4, hmatch_4, hconn_4⟩ | ⟨1, _⟩ => ⟨m7, hmatch_7, hconn_7⟩ | ⟨2, _⟩ => ⟨m8, hmatch_8, hconn_8⟩ | ⟨3, _⟩ => ⟨m10, hmatch_10, hconn_10⟩
        left_inv := fun ⟨M, h⟩ => by
          rcases h4 M h with rfl | rfl | rfl | rfl
          · dsimp only; rw [if_pos rfl]
          · dsimp only; rw [if_neg hd01.symm, if_pos rfl]
          · dsimp only; rw [if_neg hd02.symm, if_neg hd12.symm, if_pos rfl]
          · dsimp only; rw [if_neg hd03.symm, if_neg hd13.symm, if_neg hd23.symm]
        right_inv := fun i => by
          fin_cases i
          · dsimp only; rw [if_pos rfl]; rfl
          · dsimp only; rw [if_neg hd01.symm, if_pos rfl]; rfl
          · dsimp only; rw [if_neg hd02.symm, if_neg hd12.symm, if_pos rfl]; rfl
          · dsimp only; rw [if_neg hd03.symm, if_neg hd13.symm, if_neg hd23.symm]; rfl }
  simpa using hcard

private lemma U_two_eq :
    (∑ p : Equiv.Perm (Fin 2),
      (Polynomial.X - 1 : Polynomial ℚ) ^
        (Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 => p i = j)).ConnectedComponent +
         Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 =>
           j.val = ((p i).val + 1) % 2)).ConnectedComponent)) =
      2 * (Polynomial.X - 1) ^ 3 := by
  let p0 : Equiv.Perm (Fin 2) := 1
  let p1 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let e : Equiv.Perm (Fin 2) ≃ Fin 2 :=
    { toFun := fun p => if p 0 = 0 then 0 else 1
      invFun := fun i => if i = 0 then p0 else p1
      left_inv := fun p => by
        apply Equiv.Perm.ext; intro x
        have hcases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
        rcases hcases (p 0) with h0 | h0
        · have h1 : p 1 = 1 := by
            have hne : p 1 ≠ 0 := fun e => by have := p.injective (e.trans h0.symm); contradiction
            omega
          dsimp
          rw [if_pos h0]
          fin_cases x
          · exact (by decide : p0 0 = 0).trans h0.symm
          · exact (by decide : p0 1 = 1).trans h1.symm
        · have h1 : p 1 = 0 := by
            have hne : p 1 ≠ 1 := fun e => by have := p.injective (e.trans h0.symm); contradiction
            omega
          dsimp
          have hne0 : p 0 ≠ 0 := by rw [h0]; decide
          rw [if_neg hne0]
          fin_cases x
          · exact (by decide : p1 0 = 1).trans h0.symm
          · exact (by decide : p1 1 = 0).trans h1.symm
      right_inv := fun i => by fin_cases i <;> decide }
  rw [Fintype.sum_equiv e _ (fun i =>
    (Polynomial.X - 1 : Polynomial ℚ) ^
      (Nat.card (SimpleGraph.fromRel (fun u v : Fin 2 => (e.symm i) u = v)).ConnectedComponent +
       Nat.card (SimpleGraph.fromRel (fun u v : Fin 2 =>
         v.val = (((e.symm i) u).val + 1) % 2)).ConnectedComponent)) (fun p => by simp)]
  rw [Fin.sum_univ_two]
  have hp0a : Nat.card (SimpleGraph.fromRel (fun u v : Fin 2 => p0 u = v)).ConnectedComponent = 2 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]
    decide
  have hp0b : Nat.card (SimpleGraph.fromRel (fun u v : Fin 2 => v.val = ((p0 u).val + 1) % 2)).ConnectedComponent = 1 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]
    decide
  have hp1a : Nat.card (SimpleGraph.fromRel (fun u v : Fin 2 => p1 u = v)).ConnectedComponent = 1 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]
    decide
  have hp1b : Nat.card (SimpleGraph.fromRel (fun u v : Fin 2 => v.val = ((p1 u).val + 1) % 2)).ConnectedComponent = 2 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]
    decide
  have he0 : e.symm 0 = p0 := rfl
  have he1 : e.symm 1 = p1 := by decide
  rw [he0, he1, hp0a, hp0b, hp1a, hp1b]
  ring

private lemma U_three_eq :
    (∑ p : Equiv.Perm (Fin 3),
      (Polynomial.X - 1 : Polynomial ℚ) ^
        (Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => p i = j)).ConnectedComponent +
         Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 =>
           j.val = ((p i).val + 1) % 3)).ConnectedComponent)) =
      5 * (Polynomial.X - 1) ^ 4 + (Polynomial.X - 1) ^ 2 := by
  let q0 : Equiv.Perm (Fin 3) := 1
  let q1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let q2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let q3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let q4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let q5 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let e : Equiv.Perm (Fin 3) ≃ Fin 6 :=
    { toFun := fun p =>
        if p 0 = 0 then (if p 1 = 1 then 0 else 3)
        else if p 0 = 1 then (if p 1 = 0 then 1 else 4)
        else (if p 1 = 1 then 2 else 5)
      invFun := fun i =>
        if i = 0 then q0 else if i = 1 then q1 else if i = 2 then q2 else
        if i = 3 then q3 else if i = 4 then q4 else q5
      left_inv := fun p => by
        apply Equiv.Perm.ext; intro x
        have hcases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
        rcases hcases (p 0) with h0 | h0 | h0 <;> rcases hcases (p 1) with h1 | h1 | h1
        · exact absurd (p.injective (h0.trans h1.symm)) (by decide)
        · have h2 : p 2 = 2 := by
            have ha : p 2 ≠ 0 := fun e => absurd (p.injective (e.trans h0.symm)) (by decide)
            have hb : p 2 ≠ 1 := fun e => absurd (p.injective (e.trans h1.symm)) (by decide)
            omega
          dsimp; rw [if_pos h0, if_pos h1]
          fin_cases x
          · exact (by decide : q0 0 = 0).trans h0.symm
          · exact (by decide : q0 1 = 1).trans h1.symm
          · exact (by decide : q0 2 = 2).trans h2.symm
        · have h2 : p 2 = 1 := by
            have ha : p 2 ≠ 0 := fun e => absurd (p.injective (e.trans h0.symm)) (by decide)
            have hb : p 2 ≠ 2 := fun e => absurd (p.injective (e.trans h1.symm)) (by decide)
            omega
          have hne1 : p 1 ≠ 1 := by rw [h1]; decide
          dsimp; rw [if_pos h0, if_neg hne1]
          fin_cases x
          · exact (by decide : q3 0 = 0).trans h0.symm
          · exact (by decide : q3 1 = 2).trans h1.symm
          · exact (by decide : q3 2 = 1).trans h2.symm
        · have h2 : p 2 = 2 := by
            have ha : p 2 ≠ 1 := fun e => absurd (p.injective (e.trans h0.symm)) (by decide)
            have hb : p 2 ≠ 0 := fun e => absurd (p.injective (e.trans h1.symm)) (by decide)
            omega
          have hne0 : p 0 ≠ 0 := by rw [h0]; decide
          dsimp; rw [if_neg hne0, if_pos h0, if_pos h1]
          fin_cases x
          · exact (by decide : q1 0 = 1).trans h0.symm
          · exact (by decide : q1 1 = 0).trans h1.symm
          · exact (by decide : q1 2 = 2).trans h2.symm
        · exact absurd (p.injective (h0.trans h1.symm)) (by decide)
        · have h2 : p 2 = 0 := by
            have ha : p 2 ≠ 1 := fun e => absurd (p.injective (e.trans h0.symm)) (by decide)
            have hb : p 2 ≠ 2 := fun e => absurd (p.injective (e.trans h1.symm)) (by decide)
            omega
          have hne0 : p 0 ≠ 0 := by rw [h0]; decide
          have hne1 : p 1 ≠ 0 := by rw [h1]; decide
          dsimp; rw [if_neg hne0, if_pos h0, if_neg hne1]
          fin_cases x
          · exact (by decide : q4 0 = 1).trans h0.symm
          · exact (by decide : q4 1 = 2).trans h1.symm
          · exact (by decide : q4 2 = 0).trans h2.symm
        · have h2 : p 2 = 1 := by
            have ha : p 2 ≠ 2 := fun e => absurd (p.injective (e.trans h0.symm)) (by decide)
            have hb : p 2 ≠ 0 := fun e => absurd (p.injective (e.trans h1.symm)) (by decide)
            omega
          have hne0 : p 0 ≠ 0 := by rw [h0]; decide
          have hne1 : p 0 ≠ 1 := by rw [h0]; decide
          have hne2 : p 1 ≠ 1 := by rw [h1]; decide
          dsimp; rw [if_neg hne0, if_neg hne1, if_neg hne2]
          fin_cases x
          · exact (by decide : q5 0 = 2).trans h0.symm
          · exact (by decide : q5 1 = 0).trans h1.symm
          · exact (by decide : q5 2 = 1).trans h2.symm
        · have h2 : p 2 = 0 := by
            have ha : p 2 ≠ 2 := fun e => absurd (p.injective (e.trans h0.symm)) (by decide)
            have hb : p 2 ≠ 1 := fun e => absurd (p.injective (e.trans h1.symm)) (by decide)
            omega
          have hne0 : p 0 ≠ 0 := by rw [h0]; decide
          have hne1 : p 0 ≠ 1 := by rw [h0]; decide
          dsimp; rw [if_neg hne0, if_neg hne1, if_pos h1]
          fin_cases x
          · exact (by decide : q2 0 = 2).trans h0.symm
          · exact (by decide : q2 1 = 1).trans h1.symm
          · exact (by decide : q2 2 = 0).trans h2.symm
        · exact absurd (p.injective (h0.trans h1.symm)) (by decide)
      right_inv := fun i => by fin_cases i <;> decide }
  rw [Fintype.sum_equiv e _ (fun i =>
    (Polynomial.X - 1 : Polynomial ℚ) ^
      (Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => (e.symm i) u = v)).ConnectedComponent +
       Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 =>
         v.val = (((e.symm i) u).val + 1) % 3)).ConnectedComponent)) (fun p => by simp)]
  simp only [Fin.sum_univ_six]
  have he0 : e.symm 0 = q0 := rfl
  have he1 : e.symm 1 = q1 := by decide
  have he2 : e.symm 2 = q2 := by decide
  have he3 : e.symm 3 = q3 := by decide
  have he4 : e.symm 4 = q4 := by decide
  have he5 : e.symm 5 = q5 := by decide
  rw [he0, he1, he2, he3, he4, he5]
  have ha0 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => q0 u = v)).ConnectedComponent = 3 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  have hb0 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => v.val = ((q0 u).val + 1) % 3)).ConnectedComponent = 1 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  have ha1 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => q1 u = v)).ConnectedComponent = 2 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  have hb1 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => v.val = ((q1 u).val + 1) % 3)).ConnectedComponent = 2 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  have ha2 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => q2 u = v)).ConnectedComponent = 2 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  have hb2 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => v.val = ((q2 u).val + 1) % 3)).ConnectedComponent = 2 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  have ha3 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => q3 u = v)).ConnectedComponent = 2 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  have hb3 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => v.val = ((q3 u).val + 1) % 3)).ConnectedComponent = 2 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  have ha4 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => q4 u = v)).ConnectedComponent = 1 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  have hb4 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => v.val = ((q4 u).val + 1) % 3)).ConnectedComponent = 1 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  have ha5 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => q5 u = v)).ConnectedComponent = 1 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  have hb5 : Nat.card (SimpleGraph.fromRel (fun u v : Fin 3 => v.val = ((q5 u).val + 1) % 3)).ConnectedComponent = 3 := by
    rw [card_cc_eq_of_reach _ _ (fromRel_hadj _)]; decide
  rw [ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3, ha4, hb4, ha5, hb5]
  ring

private lemma b_two_eq :
    ((2 * Polynomial.X - Polynomial.C ((2 : ℚ) + 1)) *
      (∑ p : Equiv.Perm (Fin 2),
        (Polynomial.X - 1 : Polynomial ℚ) ^
          (Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 => p i = j)).ConnectedComponent +
           Nat.card (SimpleGraph.fromRel (fun i j : Fin 2 =>
             j.val = ((p i).val + 1) % 2)).ConnectedComponent)) -
      (∑ p : Equiv.Perm (Fin 3),
        (Polynomial.X - 1 : Polynomial ℚ) ^
          (Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 => p i = j)).ConnectedComponent +
           Nat.card (SimpleGraph.fromRel (fun i j : Fin 3 =>
             j.val = ((p i).val + 1) % 3)).ConnectedComponent))).coeff 2 = -1 := by
  rw [U_two_eq, U_three_eq]
  have hpoly : (2 * Polynomial.X - Polynomial.C ((2 : ℚ) + 1)) * (2 * (Polynomial.X - 1) ^ 3) -
      (5 * (Polynomial.X - 1) ^ 4 + (Polynomial.X - 1) ^ 2) =
      - Polynomial.X ^ 4 + 2 * Polynomial.X ^ 3 - Polynomial.X ^ 2 := by
    simp only [map_add, map_ofNat, Polynomial.C_1]
    ring
  rw [hpoly]
  simp [Polynomial.coeff_X_pow]

private lemma card_cc_ge_one {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    1 ≤ Nat.card G.ConnectedComponent := by
  have : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0, hn⟩⟩
  exact Nat.card_pos

private lemma card_cc_eq_one_iff_connected {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    Nat.card G.ConnectedComponent = 1 ↔ G.Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0, hn⟩⟩
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨hsub, _⟩
    refine ⟨fun u v => ?_⟩
    rw [← SimpleGraph.ConnectedComponent.eq]
    exact hsub.allEq (G.connectedComponentMk u) (G.connectedComponentMk v)
  · intro hconn
    refine ⟨⟨fun a b => ?_⟩, hne⟩
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_))
    exact SimpleGraph.ConnectedComponent.eq.mpr (hconn.preconnected x y)

private lemma W_coeff_one (n : ℕ) (hn : 0 < n) :
    (∑ M : Equiv.Perm (Fin (2 * n)),
      if (∀ t : Fin (2 * n), M (M t) = t ∧ M t ≠ t) then
        (Polynomial.X : Polynomial ℚ) ^
          (Nat.card (rowGraph n M).ConnectedComponent +
           Nat.card (colGraph n M).ConnectedComponent)
      else 0).coeff 1 = 0 := by
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero (fun M _ => ?_)
  split_ifs
  · rw [Polynomial.coeff_X_pow]
    have h1 := card_cc_ge_one hn (rowGraph n M)
    have h2 := card_cc_ge_one hn (colGraph n M)
    rw [if_neg (by omega)]
  · rfl

private lemma W_coeff_two (n : ℕ) (hn : 0 < n) :
    (∑ M : Equiv.Perm (Fin (2 * n)),
      if (∀ t : Fin (2 * n), M (M t) = t ∧ M t ≠ t) then
        (Polynomial.X : Polynomial ℚ) ^
          (Nat.card (rowGraph n M).ConnectedComponent +
           Nat.card (colGraph n M).ConnectedComponent)
      else 0).coeff 2 = (a n : ℚ) := by
  classical
  rw [Polynomial.finsetSum_coeff]
  have hsum : (∑ M : Equiv.Perm (Fin (2 * n)),
      (if (∀ t : Fin (2 * n), M (M t) = t ∧ M t ≠ t) then
        (Polynomial.X : Polynomial ℚ) ^
          (Nat.card (rowGraph n M).ConnectedComponent +
           Nat.card (colGraph n M).ConnectedComponent)
      else 0).coeff 2) =
      ∑ M : Equiv.Perm (Fin (2 * n)),
        if IsMatching M ∧ (rowGraph n M).Connected ∧ (colGraph n M).Connected then (1 : ℚ) else 0 := by
    refine Finset.sum_congr rfl (fun M _ => ?_)
    by_cases hM : ∀ t : Fin (2 * n), M (M t) = t ∧ M t ≠ t
    · rw [if_pos hM, Polynomial.coeff_X_pow]
      have h1 := card_cc_ge_one hn (rowGraph n M)
      have h2 := card_cc_ge_one hn (colGraph n M)
      have hiff : Nat.card (rowGraph n M).ConnectedComponent +
          Nat.card (colGraph n M).ConnectedComponent = 2 ↔
          (rowGraph n M).Connected ∧ (colGraph n M).Connected := by
        rw [← card_cc_eq_one_iff_connected hn (rowGraph n M),
            ← card_cc_eq_one_iff_connected hn (colGraph n M)]
        omega
      by_cases hc : (rowGraph n M).Connected ∧ (colGraph n M).Connected
      · rw [if_pos (hiff.mpr hc).symm, if_pos ⟨hM, hc⟩]
      · rw [if_neg (fun he => hc (hiff.mp he.symm)), if_neg (fun h => hc h.2)]
    · rw [if_neg hM, Polynomial.coeff_zero, if_neg (fun h => hM h.1)]
  rw [hsum, Finset.sum_boole]
  dsimp [a]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end

theorem main : H1 → H2 → OMA.R_oeis_a001171_R1.H2 := by
  intro h1 h2 k hk
  by_cases hk2 : k = 2
  · subst hk2
    have h1' : (a 1 : ℚ) = 1 := by exact_mod_cast a_one_eq
    have h2' : (a 2 : ℚ) = 1 := by exact_mod_cast a_two_eq
    have h3' : (a 3 : ℚ) = 4 := by exact_mod_cast a_three_eq
    dsimp only
    simp only [Nat.cast_ofNat, Nat.reduceAdd, Nat.add_one_sub_one]
    rw [h1', h2', h3', b_two_eq]
    norm_num
  · have hk3 : 3 ≤ k := by omega
    have heq := if hpar : k % 2 = 1 then h1 k hk3 hpar else h2 k (by omega) (by omega)
    have hcoeff := congrArg (fun P : Polynomial ℚ => P.coeff 2) heq
    dsimp only at hcoeff
    have hlhs : (Polynomial.C ((k : ℚ) - 1) *
        ((∑ M : Equiv.Perm (Fin (2 * (k + 1))),
          if (∀ t : Fin (2 * (k + 1)), M (M t) = t ∧ M t ≠ t) then
            (Polynomial.X : Polynomial ℚ) ^
              (Nat.card (rowGraph (k + 1) M).ConnectedComponent +
               Nat.card (colGraph (k + 1) M).ConnectedComponent)
          else 0) +
         (2 - 4 * Polynomial.X) *
           (∑ M : Equiv.Perm (Fin (2 * k)),
             if (∀ t : Fin (2 * k), M (M t) = t ∧ M t ≠ t) then
               (Polynomial.X : Polynomial ℚ) ^
                 (Nat.card (rowGraph k M).ConnectedComponent +
                  Nat.card (colGraph k M).ConnectedComponent)
             else 0) -
         Polynomial.C ((2 * (k : ℚ) - 1) ^ 2) *
           (∑ M : Equiv.Perm (Fin (2 * (k - 1))),
             if (∀ t : Fin (2 * (k - 1)), M (M t) = t ∧ M t ≠ t) then
               (Polynomial.X : Polynomial ℚ) ^
                 (Nat.card (rowGraph (k - 1) M).ConnectedComponent +
                  Nat.card (colGraph (k - 1) M).ConnectedComponent)
             else 0))).coeff 2 =
        ((k : ℚ) - 1) * ((a (k + 1) : ℚ) + 2 * (a k : ℚ) -
          (2 * (k : ℚ) - 1) ^ 2 * (a (k - 1) : ℚ)) := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
          Polynomial.coeff_C_mul]
      rw [W_coeff_two (k + 1) (by omega), W_coeff_two (k - 1) (by omega)]
      have hmid : ((2 - 4 * Polynomial.X) *
          (∑ M : Equiv.Perm (Fin (2 * k)),
            if (∀ t : Fin (2 * k), M (M t) = t ∧ M t ≠ t) then
              (Polynomial.X : Polynomial ℚ) ^
                (Nat.card (rowGraph k M).ConnectedComponent +
                 Nat.card (colGraph k M).ConnectedComponent)
            else 0)).coeff 2 = 2 * (a k : ℚ) := by
        rw [sub_mul, Polynomial.coeff_sub]
        have h2w : ((2 : Polynomial ℚ) *
            (∑ M : Equiv.Perm (Fin (2 * k)),
              if (∀ t : Fin (2 * k), M (M t) = t ∧ M t ≠ t) then
                (Polynomial.X : Polynomial ℚ) ^
                  (Nat.card (rowGraph k M).ConnectedComponent +
                   Nat.card (colGraph k M).ConnectedComponent)
              else 0)).coeff 2 = 2 * (a k : ℚ) := by
          rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul,
              W_coeff_two k (by omega)]
        have h4w : ((4 * Polynomial.X) *
            (∑ M : Equiv.Perm (Fin (2 * k)),
              if (∀ t : Fin (2 * k), M (M t) = t ∧ M t ≠ t) then
                (Polynomial.X : Polynomial ℚ) ^
                  (Nat.card (rowGraph k M).ConnectedComponent +
                   Nat.card (colGraph k M).ConnectedComponent)
              else 0)).coeff 2 = 0 := by
          rw [mul_assoc, show (4 : Polynomial ℚ) = Polynomial.C 4 from rfl,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, W_coeff_one k (by omega), mul_zero]
        rw [h2w, h4w, sub_zero]
      rw [hmid]
    have hrhs : ((3 : Polynomial ℚ) *
        ((2 * Polynomial.X - Polynomial.C ((k : ℚ) + 1)) *
          (∑ p : Equiv.Perm (Fin k),
            (Polynomial.X - 1 : Polynomial ℚ) ^
              (Nat.card (SimpleGraph.fromRel (fun i j : Fin k => p i = j)).ConnectedComponent +
               Nat.card (SimpleGraph.fromRel (fun i j : Fin k =>
                 j.val = ((p i).val + 1) % k)).ConnectedComponent)) -
          (∑ p : Equiv.Perm (Fin (k + 1)),
            (Polynomial.X - 1 : Polynomial ℚ) ^
              (Nat.card (SimpleGraph.fromRel (fun i j : Fin (k + 1) => p i = j)).ConnectedComponent +
               Nat.card (SimpleGraph.fromRel (fun i j : Fin (k + 1) =>
                 j.val = ((p i).val + 1) % (k + 1))).ConnectedComponent)))).coeff 2 =
        3 * ((2 * Polynomial.X - Polynomial.C ((k : ℚ) + 1)) *
          (∑ p : Equiv.Perm (Fin k),
            (Polynomial.X - 1 : Polynomial ℚ) ^
              (Nat.card (SimpleGraph.fromRel (fun i j : Fin k => p i = j)).ConnectedComponent +
               Nat.card (SimpleGraph.fromRel (fun i j : Fin k =>
                 j.val = ((p i).val + 1) % k)).ConnectedComponent)) -
          (∑ p : Equiv.Perm (Fin (k + 1)),
            (Polynomial.X - 1 : Polynomial ℚ) ^
              (Nat.card (SimpleGraph.fromRel (fun i j : Fin (k + 1) => p i = j)).ConnectedComponent +
               Nat.card (SimpleGraph.fromRel (fun i j : Fin (k + 1) =>
                 j.val = ((p i).val + 1) % (k + 1))).ConnectedComponent))).coeff 2 := by
      rw [show (3 : Polynomial ℚ) = Polynomial.C 3 from rfl, Polynomial.coeff_C_mul]
    rw [hlhs, hrhs] at hcoeff
    exact hcoeff

end OMA.R_oeis_a001171_R1_H2_R1
