import OMAStatements.S_mo_450427

/-!
Credit: @bigdegenenergy

Check the full classification through order 12, including the two exceptions. Above
that threshold use strong induction on the order. Reversing paths lets us assume
`a < b`; at odd orders the case `b = n` follows from the preceding even order by
appending `n` at a suitable prime-sum edge (Bertrand's postulate).
-/

namespace OMA.R_mo_450427_R2

open OMA.S_mo_450427 (HasPrimeSumPath Admissible)

/-- The finite base, including the orders at which the exceptional pairs occur. -/
def H1 : Prop :=
  ∀ n a b : ℕ, 2 ≤ n → n ≤ 12 → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a ≠ b →
    (HasPrimeSumPath n a b ↔ Admissible n a b)

/-- The remaining induction step for sufficiency, with endpoints in increasing order. -/
def H2 : Prop :=
  ∀ n a b : ℕ, 13 ≤ n → a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a < b →
    (Even n ∨ b < n) → Admissible n a b →
    (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m → c ≠ d →
      Admissible m c d → HasPrimeSumPath m c d) →
    HasPrimeSumPath n a b

theorem path_reverse {n a b : ℕ} (h : HasPrimeSumPath n a b) : HasPrimeSumPath n b a := by
  obtain ⟨l, hp, ha, hb, hc⟩ := h
  refine ⟨l.reverse, l.reverse_perm.trans hp, ?_, ?_, ?_⟩
  · simpa using hb
  · simpa using ha
  · exact List.isChain_reverse.mpr ((List.IsChain.iff (fun x y => by
      show (x+y).Prime ↔ (y+x).Prime
      rw [add_comm])).mp hc)

private theorem adm_reverse {n a b : ℕ} (h : Admissible n a b) : Admissible n b a := by
  unfold Admissible at h ⊢
  have he (x y : ℕ) : (Odd x ↔ Even y) → (Odd y ↔ Even x) := by
    simp only [Nat.odd_iff, Nat.even_iff]
    omega
  rw [Finset.pair_comm b a]
  rcases h with ⟨hp, h5, h6⟩
  refine ⟨?_, h5, h6⟩
  rcases hp with ⟨hn, ha, hb⟩ | ⟨hn, hab⟩
  · exact Or.inl ⟨hn, hb, ha⟩
  · exact Or.inr ⟨hn, he a b hab⟩

private theorem parity_chain (l : List ℕ) {a b : ℕ}
    (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hn : l.Nodup) (hpos : ∀ x ∈ l, 1 ≤ x)
    (hc : l.IsChain (fun x y => (x+y).Prime)) :
    2 * (l.map (· % 2)).sum + 1 = l.length + a % 2 + b % 2 := by
  induction l generalizing a b with
  | nil => simp at ha
  | cons x t ih =>
    have ha' : x = a := by simpa using ha
    subst a
    cases t with
    | nil =>
      have hb' : x = b := by simpa using hb
      subst b
      simp
      omega
    | cons y ys =>
      have hd := List.nodup_cons.mp hn
      have hxy : x ≠ y := fun h => hd.1 (by simp [h])
      have hx := hpos x (by simp)
      have hy := hpos y (by simp)
      have hchain := List.isChain_cons_cons.mp hc
      have hpar : (x+y) % 2 = 1 := hchain.1.eq_two_or_odd.resolve_left (by omega)
      have ht : (y :: ys).getLast? = some b := by simpa using hb
      have h := ih (a := y) (b := b) rfl ht hd.2
        (fun z hz => hpos z (List.mem_cons_of_mem _ hz)) hchain.2
      simp only [List.map_cons, List.sum_cons, List.length_cons] at h ⊢
      omega

private theorem range_parity (n : ℕ) :
    2 * ((List.range' 1 n).map (· % 2)).sum = n + n % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.range'_concat]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    omega

private theorem path_parity {n a b : ℕ} (h : HasPrimeSumPath n a b) :
    (Odd n ∧ Odd a ∧ Odd b) ∨ (Even n ∧ (Odd a ↔ Even b)) := by
  obtain ⟨l, hp, ha, hb, hc⟩ := h
  have hd : l.Nodup := hp.nodup_iff.mpr (List.nodup_range' (h := by decide))
  have hpos : ∀ x ∈ l, 1 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp (hp.mem_iff.mp hx)
    omega
  have hs := (hp.map (· % 2)).sum_eq
  have hl := hp.length_eq
  rw [List.length_range'] at hl
  have h := parity_chain l ha hb hd hpos hc
  rw [hs, hl, range_parity] at h
  simp only [Nat.odd_iff, Nat.even_iff]
  omega

private theorem prime_zip (l : List ℕ) :
    (List.zipWith (fun x y => decide (x+y).Prime) l l.tail).all id = true ↔
      l.IsChain (fun x y => (x+y).Prime) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      simpa [List.isChain_cons_cons, List.zipWith_cons_cons, Bool.and_eq_true] using
        and_congr (decide_eq_true_iff (p := (x+y).Prime)) ih

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem no_exceptional_path {n a b : ℕ}
    (hpair : (n = 5 ∧ b = 3) ∨ (n = 6 ∧ b = 2)) (ha : a = 1) : ¬ HasPrimeSumPath n a b := by
  subst a
  let test (b : ℕ) (l : List ℕ) : Bool :=
    decide (l.head? = some 1 ∧ l.getLast? = some b) &&
      (List.zipWith (fun x y => decide (x+y).Prime) l l.tail).all id
  have hnone : ((List.range' 1 n).permutations'.any (test b)) = false := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  rintro ⟨l, hp, ha, hb, hc⟩
  have hsome : ((List.range' 1 n).permutations'.any (test b)) = true := by
    refine List.any_eq_true.mpr ⟨l, List.mem_permutations'.mpr hp, ?_⟩
    simp [test, ha, hb, (prime_zip l).mpr hc]
  rw [hnone] at hsome
  contradiction

private theorem endpoints_of_pair {a b c : ℕ} (hab : a ≠ b)
    (h : ({a, b} : Finset ℕ) = {1, c}) : (a = 1 ∧ b = c) ∨ (b = 1 ∧ a = c) := by
  have ha : a ∈ ({1, c} : Finset ℕ) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({1, c} : Finset ℕ) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  aesop

private theorem path_admissible {n a b : ℕ} (hab : a ≠ b) (h : HasPrimeSumPath n a b) :
    Admissible n a b := by
  refine ⟨path_parity h, ?_, ?_⟩
  · rintro ⟨hn, he⟩
    rcases endpoints_of_pair hab he with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact no_exceptional_path (Or.inl ⟨hn, hb⟩) ha h
    · exact no_exceptional_path (Or.inl ⟨hn, ha⟩) hb (path_reverse h)
  · rintro ⟨hn, he⟩
    rcases endpoints_of_pair hab he with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact no_exceptional_path (Or.inr ⟨hn, hb⟩) ha h
    · exact no_exceptional_path (Or.inr ⟨hn, ha⟩) hb (path_reverse h)

private theorem append_vertex {n a c : ℕ} (h : HasPrimeSumPath (n-1) a c)
    (hn : 1 ≤ n) (hc : (c+n).Prime) : HasPrimeSumPath n a n := by
  obtain ⟨l, hp, ha, hl, hs⟩ := h
  refine ⟨l ++ [n], ?_, ?_, by simp, ?_⟩
  · have h' := hp.append_right [n]
    have he : List.range' 1 n = List.range' 1 (n-1) ++ [n] := by
      conv_lhs => rw [show n = n - 1 + 1 by omega]
      rw [List.range'_concat]
      congr 2
      omega
    rwa [he]
  · cases l with
    | nil => simp at ha
    | cons x xs => exact ha
  · rw [List.isChain_append]
    refine ⟨hs, by simp, ?_⟩
    intro x hx y hy
    have ex : x = c := Option.some.inj (hx.symm.trans hl)
    have ey : y = n := by simpa using hy.symm
    simpa [ex, ey] using hc

private theorem odd_last {n a : ℕ} (hn : 13 ≤ n) (ho : Odd n) (ha : a ∈ Finset.Icc 1 n)
    (han : a < n) (hao : Odd a)
    (ih : ∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m → c ≠ d →
      Admissible m c d → HasPrimeSumPath m c d) : HasPrimeSumPath n a n := by
  obtain ⟨p, hp, hnp, hpn⟩ := Nat.bertrand n (by omega)
  have hpo : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hno := Nat.odd_iff.mp ho
  have hpa := Nat.odd_iff.mp hao
  rw [Finset.mem_Icc] at ha
  have hc : Even (p-n) := Nat.even_iff.mpr (by omega)
  have hce := Nat.even_iff.mp hc
  apply append_vertex (c := p-n) _ (by omega) (by rwa [Nat.sub_add_cancel hnp.le])
  apply ih (n-1) a (p-n) (by omega) (by omega) <;> try (rw [Finset.mem_Icc]; omega)
  · omega
  · exact ⟨Or.inr ⟨Nat.even_iff.mpr (by omega), iff_of_true hao hc⟩,
      fun h => by omega, fun h => by omega⟩

-- One certificate per admissible increasing pair. The kernel checks coverage,
-- permutations, and every edge; no trust in the search that found the lists.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem bounded_ordered {n a b : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 12)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) (had : Admissible n a b) :
    HasPrimeSumPath n a b := by
  let paths : ℕ → List (List ℕ) := fun k => match k with
    | 2 => [[1,2]]
    | 3 => [[1,2,3]]
    | 4 => [[1,2,3,4], [1,4,3,2], [2,1,4,3], [3,2,1,4]]
    | 5 => [[1,4,3,2,5], [3,4,1,2,5]]
    | 6 => [
      [1,4,3,2,5,6], [1,6,5,2,3,4], [2,3,4,1,6,5],
      [2,5,6,1,4,3], [3,2,5,6,1,4], [3,4,1,2,5,6],
      [4,3,2,1,6,5], [5,2,3,4,1,6]]
    | 7 => [
      [1,2,3,4,7,6,5], [1,2,5,6,7,4,3], [1,4,3,2,5,6,7],
      [3,2,1,4,7,6,5], [3,2,5,6,1,4,7], [5,2,3,4,1,6,7]]
    | 8 => [
      [1,2,3,4,7,6,5,8], [1,2,3,8,5,6,7,4], [1,2,5,8,3,4,7,6],
      [1,4,7,6,5,8,3,2], [2,1,4,3,8,5,6,7], [2,1,4,7,6,5,8,3],
      [2,1,6,7,4,3,8,5], [3,2,1,4,7,6,5,8], [3,8,5,2,1,4,7,6],
      [3,8,5,2,1,6,7,4], [4,1,2,3,8,5,6,7], [4,7,6,1,2,3,8,5],
      [5,2,1,6,7,4,3,8], [5,8,3,2,1,4,7,6], [6,1,2,5,8,3,4,7],
      [7,4,1,6,5,2,3,8]]
    | 9 => [
      [1,2,3,4,7,6,5,8,9], [1,2,3,4,9,8,5,6,7], [1,2,3,8,9,4,7,6,5],
      [1,2,5,6,7,4,9,8,3], [3,2,1,4,7,6,5,8,9], [3,2,1,4,9,8,5,6,7],
      [3,2,1,6,7,4,9,8,5], [5,2,1,6,7,4,3,8,9], [5,2,3,8,9,4,1,6,7],
      [7,4,1,6,5,2,3,8,9]]
    | 10 => [
      [1,2,3,4,7,6,5,8,9,10], [1,2,3,4,7,10,9,8,5,6], [1,2,3,4,9,10,7,6,5,8],
      [1,2,3,8,5,6,7,10,9,4], [1,4,3,8,5,6,7,10,9,2], [2,1,4,3,8,5,6,7,10,9],
      [2,1,4,3,8,9,10,7,6,5], [2,1,4,3,10,9,8,5,6,7], [2,1,4,7,6,5,8,9,10,3],
      [3,2,1,4,7,6,5,8,9,10], [3,2,1,4,7,10,9,8,5,6], [3,2,1,4,9,10,7,6,5,8],
      [3,2,1,6,5,8,9,10,7,4], [4,1,2,3,8,5,6,7,10,9], [4,1,2,3,8,9,10,7,6,5],
      [4,1,2,3,10,9,8,5,6,7], [5,2,1,4,3,8,9,10,7,6], [5,2,1,6,7,4,3,8,9,10],
      [5,2,1,6,7,4,3,10,9,8], [6,1,2,5,8,3,4,7,10,9], [6,1,2,5,8,3,4,9,10,7],
      [7,4,1,6,5,2,3,8,9,10], [7,4,1,6,5,2,3,10,9,8], [8,3,2,5,6,1,4,7,10,9],
      [9,2,1,4,3,8,5,6,7,10]]
    | 11 => [
      [1,2,3,4,7,10,9,8,5,6,11], [1,2,3,4,7,10,9,8,11,6,5], [1,2,5,6,11,8,3,4,7,10,9],
      [1,2,5,6,11,8,3,4,9,10,7], [1,2,5,6,11,8,9,4,7,10,3], [3,2,1,4,7,10,9,8,5,6,11],
      [3,2,1,4,7,10,9,8,11,6,5], [3,2,5,6,11,8,9,4,1,10,7], [3,2,5,8,11,6,1,4,7,10,9],
      [5,2,1,4,3,8,9,10,7,6,11], [5,2,1,4,3,8,11,6,7,10,9], [5,2,1,4,3,10,9,8,11,6,7],
      [7,4,1,2,3,10,9,8,5,6,11], [7,4,1,2,5,6,11,8,3,10,9], [9,2,1,4,3,10,7,6,5,8,11]]
    | 12 => [
      [1,2,3,4,7,6,5,12,11,8,9,10], [1,2,3,4,7,10,9,8,5,6,11,12], [1,2,3,4,7,10,9,8,5,12,11,6],
      [1,2,3,4,9,10,7,6,5,12,11,8], [1,2,3,8,5,6,11,12,7,10,9,4], [1,4,3,8,5,6,11,12,7,10,9,2],
      [2,1,4,3,8,5,6,11,12,7,10,9], [2,1,4,3,8,9,10,7,6,5,12,11], [2,1,4,3,8,9,10,7,6,11,12,5],
      [2,1,4,3,10,9,8,5,6,11,12,7], [2,1,4,7,6,5,12,11,8,9,10,3], [3,2,1,4,7,6,5,12,11,8,9,10],
      [3,2,1,4,7,10,9,8,5,6,11,12], [3,2,1,4,7,10,9,8,5,12,11,6], [3,2,1,4,9,10,7,6,5,12,11,8],
      [3,2,1,6,5,8,11,12,7,10,9,4], [4,1,2,3,8,5,6,11,12,7,10,9], [4,1,2,3,8,9,10,7,6,5,12,11],
      [4,1,2,3,8,9,10,7,6,11,12,5], [4,1,2,3,10,9,8,5,6,11,12,7], [5,2,1,4,3,8,9,10,7,6,11,12],
      [5,2,1,4,3,8,9,10,7,12,11,6], [5,2,1,6,7,12,11,8,3,4,9,10], [5,2,1,6,11,12,7,4,3,10,9,8],
      [6,1,2,3,4,7,10,9,8,5,12,11], [6,1,2,5,8,11,12,7,4,3,10,9], [6,1,2,5,12,11,8,3,4,9,10,7],
      [7,4,1,2,3,10,9,8,5,6,11,12], [7,4,1,6,5,12,11,2,3,8,9,10], [7,4,1,6,5,12,11,2,3,10,9,8],
      [8,3,2,1,4,9,10,7,6,5,12,11], [8,3,2,5,6,11,12,1,4,7,10,9], [9,2,1,4,3,8,5,6,11,12,7,10],
      [9,2,1,4,3,10,7,6,5,8,11,12], [10,1,2,3,4,9,8,5,6,7,12,11], [11,2,1,4,3,8,9,10,7,6,5,12]]
    | _ => []
  let check (n a b : ℕ) (l : List ℕ) : Bool :=
    decide (l.head? = some a ∧ l.getLast? = some b ∧ l.Perm (List.range' 1 n)) &&
      (List.zipWith (fun x y => decide (x+y).Prime) l l.tail).all id
  have cover : ∀ i j : Fin (n+1),
      1 ≤ i.val → i.val < j.val →
      ((n % 2 = 1 ∧ i.val % 2 = 1 ∧ j.val % 2 = 1) ∨
        (n % 2 = 0 ∧ (i.val % 2 = 1 ↔ j.val % 2 = 0))) →
      ¬ (n = 5 ∧ i.val = 1 ∧ j.val = 3) → ¬ (n = 6 ∧ i.val = 1 ∧ j.val = 2) →
      (paths n).any (check n i.val j.val) = true := by
    interval_cases n <;> decide
  have e5 : ¬ (n = 5 ∧ a = 1 ∧ b = 3) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact had.2.1 ⟨rfl, rfl⟩
  have e6 : ¬ (n = 6 ∧ a = 1 ∧ b = 2) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact had.2.2 ⟨rfl, rfl⟩
  have hc := cover ⟨a, by omega⟩ ⟨b, by omega⟩ ha hab
    (by simpa only [Nat.odd_iff, Nat.even_iff] using had.1) e5 e6
  obtain ⟨l, _, hl⟩ := List.any_eq_true.mp hc
  change (_ && _) = true at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  exact ⟨l, hl.1.2.2, hl.1.1, hl.1.2.1, (prime_zip l).mp hl.2⟩

/-- The finite special case is proved without assuming the induction step. -/
theorem finite_base : H1 := by
  intro n a b hn hn' ha hb hab
  refine ⟨path_admissible hab, ?_⟩
  intro hd
  rw [Finset.mem_Icc] at ha hb
  rcases lt_or_gt_of_ne hab with h | h
  · exact bounded_ordered hn hn' ha.1 h hb.2 hd
  · exact path_reverse (bounded_ordered hn hn' hb.1 h ha.2 (adm_reverse hd))

theorem main : H1 → H2 → type_of% @OMA.S_mo_450427.main := by
  intro hbase hstep n a b hn ha hb hab
  constructor
  · exact path_admissible hab
  · revert a b hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b hn ha hb hab had
      by_cases hsmall : n ≤ 12
      · exact (hbase n a b hn hsmall ha hb hab).mpr had
      have rest (m c d : ℕ) (hm : 2 ≤ m) (hmn : m < n) (hc : c ∈ Finset.Icc 1 m)
          (hd : d ∈ Finset.Icc 1 m) (hcd : c ≠ d) (had' : Admissible m c d) :
          HasPrimeSumPath m c d := ih m hmn c d hm hc hd hcd had'
      have ordered (c d : ℕ) (hc : c ∈ Finset.Icc 1 n) (hd : d ∈ Finset.Icc 1 n)
          (hcd : c < d) (had' : Admissible n c d) : HasPrimeSumPath n c d := by
        by_cases he : Even n ∨ d < n
        · exact hstep n c d (by omega) hc hd hcd he had' rest
        · have hdn : d = n := by
            have := (Finset.mem_Icc.mp hd).2
            omega
          subst d
          rcases had'.1 with ⟨ho, hco, _⟩ | ⟨hne, _⟩
          · exact odd_last (by omega) ho hc hcd hco rest
          · exact False.elim (he (Or.inl hne))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ordered a b ha hb hlt had
      · exact path_reverse (ordered b a hb ha hgt (adm_reverse had))

end OMA.R_mo_450427_R2
