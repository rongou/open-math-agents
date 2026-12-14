import FormalConjectures.OEIS.«229232»
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Rotate

/-!
A two-edge splice for A229232. In a directed prime cycle cut two edges
whose tails both accept n+1 and whose heads both accept n+2.
Reverse the intervening arc. Joining the tails through n+1 and the heads
through n+2 yields a single cycle and needs no primality test on the
product of the two new labels. The initial cycles through 15 are explicit.

The two sufficient hypotheses concern the existence of a suitable pair
of cuts in *some* old cycle whenever a cycle exists. They allow changing
the old cycle, since a particular witness need not have usable cuts.
The odd and even cases form independent induction chains.
-/

namespace OMA.R_OeisA229232_conjecture_1_R3

/-- Two compatible cuts at even sizes. -/
def H1 : Prop :=
  ∀ n : ℕ, 14 ≤ n → n % 2 = 0 →
    (∃ l : List ℕ, l.Perm ((List.range n).map (·+1)) ∧
      l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime) →
    ∃ a b : List ℕ, ((a ++ b).Perm ((List.range n).map (·+1)) ∧
      (a ++ b).IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ (a ++ b).getLast?, ∀ y ∈ (a ++ b).head?, (x*y-1).Prime) ∧
      a ≠ [] ∧ b ≠ [] ∧
      ((n+1)*a.getLast?.getD 0-1).Prime ∧ ((n+1)*b.getLast?.getD 0-1).Prime ∧
      ((n+2)*a.head?.getD 0-1).Prime ∧ ((n+2)*b.head?.getD 0-1).Prime

/-- Two compatible cuts at odd sizes. -/
def H2 : Prop :=
  ∀ n : ℕ, 14 ≤ n → n % 2 = 1 →
    (∃ l : List ℕ, l.Perm ((List.range n).map (·+1)) ∧
      l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime) →
    ∃ a b : List ℕ, ((a ++ b).Perm ((List.range n).map (·+1)) ∧
      (a ++ b).IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ (a ++ b).getLast?, ∀ y ∈ (a ++ b).head?, (x*y-1).Prime) ∧
      a ≠ [] ∧ b ≠ [] ∧
      ((n+1)*a.getLast?.getD 0-1).Prime ∧ ((n+1)*b.getLast?.getD 0-1).Prime ∧
      ((n+2)*a.head?.getD 0-1).Prime ∧ ((n+2)*b.head?.getD 0-1).Prime


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/OeisA229232.conjecture_1.R2.lean#L44-L49 (via LTS Wiki)
theorem same_rot {a : List ℕ} (ha : a.Nodup) {n i j : ℕ} (len : a.length=n)
    (hi : i<n) (hj : j<n) (he : a.rotate i = a.rotate j) : i=j := by
  have h0 : 0 < (a.rotate i).length := by simp [len]; omega
  have eq := List.getElem_of_eq he (i := 0) h0
  simp only [List.getElem_rotate, zero_add, len, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at eq
  exact ha.getElem_inj_iff.mp eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/OeisA229232.conjecture_1.R2.lean#L51-L54 (via LTS Wiki)
theorem incr {i n : ℕ} (h : i<n) : (1+i)%n = if 1+i=n then 0 else 1+i := by
  split
  next h' => rw [h',Nat.mod_self]
  next h' => apply Nat.mod_eq_of_lt; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/OeisA229232.conjecture_1.R2.lean#L56-L68 (via LTS Wiki)
theorem opposite {a : List ℕ} (ha : a.Nodup) {n i j : ℕ} (hn : 3≤n) (len : a.length=n)
    (hi : i<n) (hj : j<n) : a.rotate i ≠ a.reverse.rotate j := by
  intro he
  have h0 : 0 < (a.rotate i).length := by simp [len]; omega
  have h1 : 1 < (a.rotate i).length := by simp [len]; omega
  have e0 := List.getElem_of_eq he (i := 0) h0
  have e1 := List.getElem_of_eq he (i := 1) h1
  simp only [List.getElem_rotate, List.getElem_reverse, List.length_reverse, zero_add, len,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e0 e1
  have a0 := ha.getElem_inj_iff.mp e0
  have a1 := ha.getElem_inj_iff.mp e1
  simp only [incr hi, incr hj] at a0 a1
  split at a1 <;> split at a1 <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/OeisA229232.conjecture_1.R2.lean#L70-L79 (via LTS Wiki)
theorem good_rotate (n : ℕ) (l : List ℕ) (j : ℕ)
    (h : (l.zip (l.rotate (n - 1))).all (fun e => decide (e.1 * e.2 - 1).Prime) = true) :
    ((l.rotate j).zip ((l.rotate j).rotate (n - 1))).all
      (fun e => decide (e.1 * e.2 - 1).Prime) = true := by
  have he : ((l.rotate j).zip ((l.rotate j).rotate (n-1))) = (l.zip (l.rotate (n-1))).rotate j := by
    change List.zipWith Prod.mk _ _ = (List.zipWith Prod.mk l (l.rotate (n-1))).rotate j
    rw [List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate, List.rotate_rotate, Nat.add_comm j]
  rw [he, List.all_eq_true]
  intro x hx
  exact List.all_eq_true.mp h x ((List.rotate_perm _ j).mem_iff.mp hx)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/OeisA229232.conjecture_1.R2.lean#L81-L121 (via LTS Wiki)
theorem positive {n : ℕ} (hn : 3≤n) (a : List ℕ)
    (ha : a.Perm ((List.range n).map (·+1)))
    (ga : (a.zip (a.rotate (n - 1))).all (fun e => decide (e.1 * e.2 - 1).Prime) = true)
    (gb : (a.reverse.zip (a.reverse.rotate (n - 1))).all
      (fun e => decide (e.1 * e.2 - 1).Prime) = true) : 0 < OeisA229232.a n := by
  let row (j : ℕ) := if j < n then a.rotate j else a.reverse.rotate (j - n)
  have hb := a.reverse_perm.trans ha
  have len : a.length = n := by simpa using ha.length_eq
  have hnd : a.Nodup := ha.nodup_iff.mpr (List.nodup_range.map (fun _ _ h => Nat.succ.inj h))
  classical
  let L := (((List.range n).map (·+1)).permutations').filter (fun p : List ℕ => (p.zip (p.rotate (n - 1))).all fun e => decide (e.1 * e.2 - 1).Prime)
  have hmem (j : Fin (2*n)) : row j ∈ L := by
    apply List.mem_filter.mpr
    simp only [row]
    split
    · exact ⟨List.mem_permutations'.mpr ((List.rotate_perm ..).trans ha),good_rotate n a _ ga⟩
    · exact ⟨List.mem_permutations'.mpr ((List.rotate_perm ..).trans hb),good_rotate n a.reverse _ gb⟩
  let f (j : Fin (2*n)) : { l // l ∈ L.toFinset } :=
    ⟨row j, List.mem_toFinset.mpr (hmem j)⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have he : row i = row j := congrArg Subtype.val hij
    simp only [row] at he
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp [hi,hj] at he
      exact same_rot hnd len hi hj he
    · rw [if_pos hi, if_neg hj] at he
      exact (opposite hnd hn len hi (by omega) he).elim
    · rw [if_neg hi, if_pos hj] at he
      exact (opposite hnd hn len hj (by omega) he.symm).elim
    · rw [if_neg hi,if_neg hj] at he
      have eq := same_rot (show a.reverse.Nodup by simpa using hnd) (by simpa using len) (by omega : i.val-n < n) (by omega : j.val-n < n) he
      omega
  have hsize := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_coe] at hsize
  have hl : 2*n ≤ L.length := hsize.trans (List.toFinset_card_le L)
  unfold OeisA229232.a
  rw [if_neg (by omega)]
  change 0 < L.length / (2*n)
  exact Nat.div_pos hl (by omega)


lemma flipEdge {x y : ℕ} (h : (x*y-1).Prime) : (y*x-1).Prime := by
  rwa [Nat.mul_comm]

lemma rev {l : List ℕ} (h : l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime) : l.reverse.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.reverse.getLast?, ∀ y ∈ l.reverse.head?, (x*y-1).Prime := by
  refine ⟨List.isChain_reverse.mpr (h.1.imp fun {_ _} e => flipEdge e), ?_⟩
  rw [List.getLast?_reverse, List.head?_reverse]
  exact fun x hx y hy => flipEdge (h.2 y hy x hx)

lemma zip_ok (l : List ℕ) (y : ℕ) (h : (y :: l).IsChain (fun x y : ℕ => (x*y-1).Prime)) :
    (l.zip (y :: l).dropLast).all (fun e => decide (e.1 * e.2 - 1).Prime) = true := by
  induction l generalizing y with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨yx, hx⟩ := List.isChain_cons_cons.mp h
    change (decide (x*y-1).Prime && (l.zip (x :: l).dropLast).all
      (fun e => decide (e.1 * e.2 - 1).Prime)) = true
    rw [ih x hx, decide_eq_true (flipEdge yx)]
    rfl

lemma check_cycle {n : ℕ} {l : List ℕ} (h : l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime) (len : l.length = n) :
    (l.zip (l.rotate (n-1))).all (fun e => decide (e.1 * e.2 - 1).Prime) = true := by
  cases eq : l.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp eq]; rfl
  | some y =>
    have chain := List.isChain_cons.mpr (And.intro (h.2 y eq) h.1)
    have rot : l.rotate (n-1) = (y :: l).dropLast := by
      obtain ⟨t, rfl⟩ := List.getLast?_eq_some_iff.mp eq
      rw [← len, List.length_append, List.length_singleton, Nat.add_sub_cancel,
        List.rotate_append_length_eq]
      change [y] ++ t = ((y :: t) ++ [y]).dropLast
      rw [List.dropLast_concat]
      rfl
    rw [rot]
    exact zip_ok l y chain

lemma count {n : ℕ} {l : List ℕ} (hn : 3 ≤ n) (h : l.Perm ((List.range n).map (·+1)) ∧
      l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime) : 0 < OeisA229232.a n := by
  have len : l.length = n := by simpa using h.1.length_eq
  exact positive hn l h.1 (check_cycle h.2 len) (check_cycle (rev h.2) (by simpa using len))

/-- Join two arcs after reversing the first. Only the four endpoint products change. -/
lemma join {n : ℕ} {a b : List ℕ} (h : (a ++ b).Perm ((List.range n).map (·+1)) ∧
      (a ++ b).IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ (a ++ b).getLast?, ∀ y ∈ (a ++ b).head?, (x*y-1).Prime) (fit : a ≠ [] ∧ b ≠ [] ∧
      ((n+1)*a.getLast?.getD 0-1).Prime ∧ ((n+1)*b.getLast?.getD 0-1).Prime ∧
      ((n+2)*a.head?.getD 0-1).Prime ∧ ((n+2)*b.head?.getD 0-1).Prime) :
    ((n+1) :: (a.reverse ++ (n+2) :: b)).Perm ((List.range (n+2)).map (·+1)) ∧
      ((n+1) :: (a.reverse ++ (n+2) :: b)).IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ ((n+1) :: (a.reverse ++ (n+2) :: b)).getLast?, ∀ y ∈ ((n+1) :: (a.reverse ++ (n+2) :: b)).head?, (x*y-1).Prime := by
  obtain ⟨ha,hb,pa,pb,qa,qb⟩ := fit
  obtain ⟨ca,cb,_⟩ := List.isChain_append.mp h.2.1
  constructor
  · have step (k : ℕ) : ((k+1) :: (List.range k).map (·+1)).Perm
        ((List.range (k+1)).map (·+1)) := by
      rw [List.range_succ, List.map_append]
      exact List.perm_append_comm (l₁ := [k+1])
    apply List.Perm.trans (List.Perm.cons _ List.perm_middle)
    apply List.Perm.trans (List.Perm.swap _ _ _)
    refine List.Perm.trans ?_ (step (n+1))
    apply List.Perm.cons
    refine List.Perm.trans ?_ (step n)
    exact List.Perm.cons _ (((List.reverse_perm a).append_right b).trans h.1)
  · constructor
    · apply List.isChain_cons.mpr
      constructor
      · rw [List.head?_append_of_ne_nil _ (by simpa using ha : a.reverse ≠ []),
          List.head?_reverse]
        intro y hy
        change a.getLast? = some y at hy
        simpa [hy] using pa
      · refine List.isChain_append.mpr ⟨List.isChain_reverse.mpr
          (ca.imp fun {_ _} e => flipEdge e), List.isChain_cons.mpr ⟨?_,cb⟩, ?_⟩
        · intro y hy
          change b.head? = some y at hy
          simpa [hy] using qb
        · rw [List.getLast?_reverse]
          intro x hx y hy
          change a.head? = some x at hx
          change some (n+2) = some y at hy
          obtain rfl := Option.some.inj hy
          exact flipEdge (by simpa [hx] using qa)
    · rw [List.getLast?_cons_of_ne_nil (by simp)]
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons_of_ne_nil hb]
      intro x hx y hy
      change b.getLast? = some x at hx
      change some (n+1) = some y at hy
      obtain rfl := Option.some.inj hy
      exact flipEdge (by simpa [hx] using pb)


lemma seeds (n : ℕ) (lo : 5 < n) (hi : n ≤ 15) (hne : n ≠ 13) :
    ∃ l : List ℕ, l.Perm ((List.range n).map (·+1)) ∧
      l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime := by
  have certify (k : ℕ) (l : List ℕ)
      (h : l.Perm ((List.range k).map (·+1)) ∧ l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
        (l.getLast?.getD 0 * l.head?.getD 0 - 1).Prime) :
      ∃ t : List ℕ, t.Perm ((List.range k).map (·+1)) ∧
      t.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ t.getLast?, ∀ y ∈ t.head?, (x*y-1).Prime := by
    refine ⟨l,h.1,h.2.1,?_⟩
    intro x hx y hy
    change l.getLast? = some x at hx
    change l.head? = some y at hy
    simpa only [hx,hy,Option.getD_some] using h.2.2
  have cases_n : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨
      n = 14 ∨ n = 15 := by omega
  rcases cases_n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact certify 6 [1, 3, 2, 4, 5, 6] (by decide +kernel)
  · exact certify 7 [1, 3, 2, 7, 6, 5, 4] (by decide +kernel)
  · exact certify 8 [1, 3, 2, 7, 6, 5, 4, 8] (by decide +kernel)
  · exact certify 9 [1, 3, 8, 9, 2, 7, 6, 5, 4] (by decide +kernel)
  · exact certify 10 [1, 3, 8, 9, 10, 2, 7, 6, 5, 4] (by decide +kernel)
  · exact certify 11 [1, 3, 2, 7, 6, 5, 4, 11, 10, 9, 8] (by decide +kernel)
  · exact certify 12 [1, 3, 8, 9, 10, 11, 4, 5, 12, 7, 2, 6] (by decide +kernel)
  · exact certify 14 [1, 3, 14, 13, 8, 9, 10, 11, 4, 5, 6, 2, 7, 12] (by decide +kernel)
  · exact certify 15 [1, 3, 8, 13, 14, 7, 2, 9, 10, 11, 12, 5, 4, 15, 6] (by decide +kernel)

lemma build (even : H1) (odd : H2) (n : ℕ) (lo : 5 < n) (hne : n ≠ 13) :
    ∃ l : List ℕ, l.Perm ((List.range n).map (·+1)) ∧
      l.IsChain (fun x y : ℕ => (x*y-1).Prime) ∧
      ∀ x ∈ l.getLast?, ∀ y ∈ l.head?, (x*y-1).Prime := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 15
    · exact seeds n lo small hne
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    have old := ih k (by omega) (by omega) (by omega)
    by_cases e : k % 2 = 0
    · obtain ⟨a,b,c,f⟩ := even k (by omega) e old
      exact ⟨_,join c f⟩
    · obtain ⟨a,b,c,f⟩ := odd k (by omega) (by omega) old
      exact ⟨_,join c f⟩

theorem main : H1 → H2 → type_of% @OeisA229232.conjecture_1 := by
  intro even odd n lo hne
  obtain ⟨l,h⟩ := build even odd n lo hne
  exact count (by omega) h

end OMA.R_OeisA229232_conjecture_1_R3
