import OMAReductions.R_erdos_475_R1
import Mathlib

-- Reduction erdos-475.R1.H2.R1
-- Credit: @lastguru-net

/-!
# Large sets in Graham's rearrangement problem

The three hypotheses below concern only zero-sum sets. The first is a
finite problem on thirteen steps. The other two isolate different ways
to extend a smaller ordering, according to whether we can delete an
opposite pair.

Here is the argument for the restrictions shared by all three cases.

* At each size up to p−3, subtract the total from a suitable step to
  obtain a zero-sum set of the same size. Two power sums certify that
  this change is possible. A rotation restores the original step.
* Scale to minimize the sum of least representatives, say k p. The
  opposite scaling gives 2k ≤ n. For k ≤ 3 we build simple walks in an
  integer interval of width less than p, treating the largest k steps
  as negative. The three-run construction includes a repair for coincident
  endpoints and a separate argument for a singleton middle block.
* An integer lift and a binary determinant bound give 4^(n−1) p² ≤ n^n
  for any failure. The integer induction follows Kravitz, Theorem 1.3,
  arXiv:2407.01835. Counting an exchange at the boundary of a cyclic
  window forces two distinct sizes of small zero-sum subsets.
* A greedy interlacing argument handles every shortest zero-sum block
  whose complement is minimal zero-sum. A failure must therefore split
  into at least three disjoint nonempty zero-sum blocks.
* Two alternating walks handle up to four steps missing their negatives.
  This also settles all sizes from p−5 on.

The concluding induction uses those results before invoking the hypotheses.
For n ≥ 14 it merges any two steps with a new nonzero sum. The path left
after removing that sum must visit both possible intermediate points.
With an opposite pair, insertion along an edge and reversal of an arc
give additional necessary conditions on every cycle left by its deletion.

Parent reduction by @kaitsbox37-pixel. Statement by @Ciphore.
-/

namespace OMA.R_erdos_475_R1_H2_R1
open OMA.S_erdos_475 Finset

/-- The finite initial case. The determinant inequality bounds the prime. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (k : ℕ),
    A.card = 13 → A.card + 6 ≤ p → 0 ∉ A → (∑ a ∈ A, a) = 0 →
    4 ^ (A.card - 1) * p ^ 2 ≤ A.card ^ A.card →
    4 ≤ k → 2*k ≤ A.card → (∑ a ∈ A, a.val) = k*p →
    (∀ d : ZMod p, d ≠ 0 → k*p ≤ ∑ a ∈ A, (d*a).val) →
    (∃ B ⊆ A, ∃ C ⊆ A, (∑ b ∈ B,b) = 0 ∧ (∑ c ∈ C,c) = 0 ∧
        2 ≤ B.card ∧ B.card < C.card ∧ 2*C.card ≤ A.card) →
    (∃ B ⊆ A, ∃ D ⊆ A \ B, (∑ x ∈ B, x) = 0 ∧ (∑ x ∈ D, x) = 0 ∧
        2 ≤ B.card ∧ B.card ≤ D.card ∧ 2*D.card ≤ A.card - B.card ∧
        ∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card) →
    5 ≤ (A.filter (fun x => -x ∉ A)).card →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

/-- Sets without opposite pairs. Every permitted compression has a path,
and each such path passes through both possible intermediate vertices. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (k : ℕ),
    14 ≤ A.card → A.card + 6 ≤ p → 0 ∉ A → (∑ a ∈ A, a) = 0 →
    4 ^ (A.card - 1) * p ^ 2 ≤ A.card ^ A.card →
    4 ≤ k → 2*k ≤ A.card → (∑ a ∈ A, a.val) = k*p →
    (∀ d : ZMod p, d ≠ 0 → k*p ≤ ∑ a ∈ A, (d*a).val) →
    (∃ B ⊆ A, ∃ C ⊆ A, (∑ b ∈ B,b) = 0 ∧ (∑ c ∈ C,c) = 0 ∧
        2 ≤ B.card ∧ B.card < C.card ∧ 2*C.card ≤ A.card) →
    (∃ B ⊆ A, ∃ D ⊆ A \ B, (∑ x ∈ B, x) = 0 ∧ (∑ x ∈ D, x) = 0 ∧
        2 ≤ B.card ∧ B.card ≤ D.card ∧ 2*D.card ≤ A.card - B.card ∧
        ∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card) →
    (∀ a ∈ A, -a ∉ A) →
    (∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧ a+b ≠ 0 ∧ a+b ∉ A) →
    (∀ a ∈ A, ∀ b ∈ A, b ≠ a → a+b ≠ 0 → a+b ∉ A →
      let path := fun l : List (ZMod p) =>
        l.Nodup ∧ l.toFinset = (A.erase a).erase b ∧
        ∀ i j : ℕ, i ≤ l.length → j ≤ l.length →
          (l.take i).sum = (l.take j).sum → i = j
      (∃ l, path l) ∧ ∀ l, path l →
        (∃ i ≤ l.length, (l.take i).sum = -a) ∧
        (∃ i ≤ l.length, (l.take i).sum = -b)) →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

/-- Sets with opposite pairs. Removing any pair from size at least 15 gives
a cycle. Every cycle on the remainder must meet both insertion obstructions. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (k : ℕ),
    14 ≤ A.card → A.card + 6 ≤ p → 0 ∉ A → (∑ a ∈ A, a) = 0 →
    4 ^ (A.card - 1) * p ^ 2 ≤ A.card ^ A.card →
    4 ≤ k → 2*k ≤ A.card → (∑ a ∈ A, a.val) = k*p →
    (∀ d : ZMod p, d ≠ 0 → k*p ≤ ∑ a ∈ A, (d*a).val) →
    (∃ B ⊆ A, ∃ C ⊆ A, (∑ b ∈ B,b) = 0 ∧ (∑ c ∈ C,c) = 0 ∧
        2 ≤ B.card ∧ B.card < C.card ∧ 2*C.card ≤ A.card) →
    (∃ B ⊆ A, ∃ D ⊆ A \ B, (∑ x ∈ B, x) = 0 ∧ (∑ x ∈ D, x) = 0 ∧
        2 ≤ B.card ∧ B.card ≤ D.card ∧ 2*D.card ≤ A.card - B.card ∧
        ∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card) →
    5 ≤ (A.filter (fun x => -x ∉ A)).card →
    (∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧ a+b ≠ 0 ∧ a+b ∉ A) →
    (∀ a ∈ A, ∀ b ∈ A, b ≠ a → a+b ≠ 0 → a+b ∉ A →
      let path := fun l : List (ZMod p) =>
        l.Nodup ∧ l.toFinset = (A.erase a).erase b ∧
        ∀ i j : ℕ, i ≤ l.length → j ≤ l.length →
          (l.take i).sum = (l.take j).sum → i = j
      (∃ l, path l) ∧ ∀ l, path l →
        (∃ i ≤ l.length, (l.take i).sum = -a) ∧
        (∃ i ≤ l.length, (l.take i).sum = -b)) →
    (∃ b ∈ A, -b ∈ A) →
    (∀ b ∈ A, -b ∈ A →
      let cycle := fun l : List (ZMod p) =>
        l.Nodup ∧ l.toFinset = (A.erase b).erase (-b) ∧ IsValidOrdering l
      (15 ≤ A.card → ∃ l, cycle l) ∧
      ∀ l, cycle l →
        let V := (Icc 1 l.length).image (fun i => (l.take i).sum)
        (l.length+1)/2 ≤ (V ∩ V.image (fun x => x+b)).card ∧
        ∀ x ∈ V, ∀ z ∈ V, x ≠ z → x ≠ z+b → z ≠ x+b →
          ∃ y ∈ V, ∃ t ∈ V, y ≠ t ∧ x+z+b = y+t) →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

namespace Graham
open OMA.S_erdos_475 Finset
variable {p : ℕ}

theorem prepend {l : List (ZMod p)} (hl : (∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j)) (x : ZMod p) :
    IsValidOrdering (x :: l) := by
  rintro (_|i) (_|j) hi hi' hj hj' e <;> try omega
  simp only [List.take_succ_cons, List.sum_cons, add_right_inj] at e
  exact congrArg Nat.succ (hl i j (by simpa using hi') (by simpa using hj') e)

theorem tail_path {l : List (ZMod p)} {x : ZMod p} (h : IsValidOrdering (x :: l)) :
    (∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j) := by
  intro i j hi hj e
  exact Nat.succ.inj (h (i+1) (j+1) (by omega) (by simpa using hi)
    (by omega) (by simpa using hj) (by simp [e]))

theorem turn_mem {u v : List (ZMod p)} {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ (v ++ u).length) :
    (if i ≤ v.length then u.length + i else i - v.length) ∈ Icc 1 (u ++ v).length := by
  rw [mem_Icc,List.length_append]
  rw [List.length_append] at hi'
  split <;> omega

theorem turn_sum {u v : List (ZMod p)} (hs : (u ++ v).sum = 0)
    (i : ℕ) (hi : i ≤ (v ++ u).length) :
    ((u ++ v).take ((if i ≤ v.length then u.length + i else i - v.length))).sum = u.sum + ((v ++ u).take i).sum := by
  rw [List.sum_append] at hs
  rw [List.length_append] at hi
  split
  · rename_i hle
    rw [List.take_append_of_le_length hle, List.take_append,
      List.take_of_length_le (by omega), Nat.add_sub_cancel_left, List.sum_append]
  · rename_i hgt
    rw [List.take_append_of_le_length (show i - v.length ≤ u.length by omega),
      List.take_append (l₁ := v), List.take_of_length_le (l := v) (by omega), List.sum_append,
      ← add_assoc, hs, zero_add]

theorem rotate {u v : List (ZMod p)} (hs : (u ++ v).sum = 0)
    (h : IsValidOrdering (u ++ v)) : IsValidOrdering (v ++ u) := by
  intro i j hi hi' hj hj' e
  obtain ⟨fi,fi'⟩ := mem_Icc.mp (turn_mem hi hi')
  obtain ⟨fj,fj'⟩ := mem_Icc.mp (turn_mem hj hj')
  have heq := h _ _ fi fi' fj fj'
    ((turn_sum hs i hi').trans ((congrArg (u.sum + ·) e).trans (turn_sum hs j hj').symm))
  rw [List.length_append] at hi' hj'
  split_ifs at heq <;> omega

theorem sums {l : List (ZMod p)} (hl : l.Nodup) :
    ∑ a ∈ l.toFinset, a = l.sum := by
  simpa using List.sum_toFinset (fun a => a) hl

theorem delete {A : Finset (ZMod p)} {x : ZMod p} (hx : x ∈ A)
    (hz : ∑ a ∈ A, a = 0) (hA : (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L)) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A.erase x ∧
      (∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j) := by
  obtain ⟨l,hl,rfl,h⟩ := hA
  rw [sums hl] at hz
  obtain ⟨u,v,rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hx)
  have hc : (x :: (v ++ u)).Nodup := List.perm_append_comm.nodup_iff.mp hl
  obtain ⟨hn,hd⟩ := List.nodup_cons.mp hc
  refine ⟨v ++ u, hd, ?_, tail_path (x := x) (rotate hz h)⟩
  have he : (u ++ x :: v).toFinset = insert x (v ++ u).toFinset := by
    ext a; simp [or_comm]
  rw [he, erase_insert (by simpa using hn)]

end Graham

namespace Graham
open OMA.S_erdos_475 Finset
variable {p : ℕ} [Fact p.Prime]

/-- Geometric ordering of the whole nonzero field. -/
theorem full_field (A : Finset (ZMod p)) (h0 : (0 : ZMod p) ∉ A) (hn : A.card + 1 = p) :
    (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  let t : ZMod p := g
  have ht : orderOf t = A.card := by
    unfold t
    rw [orderOf_units,hg,Nat.card_eq_fintype_card,ZMod.card_units]
    omega
  have hp := IsPrimitiveRoot.orderOf t
  rw [ht] at hp
  let l := (List.range A.card).map (fun i => t ^ i)
  have hl : l.Nodup := by
    exact List.nodup_range.map_on fun i hi j hj => hp.pow_inj
      (List.mem_range.mp hi) (List.mem_range.mp hj)
  have hlen : l.length = A.card := by simp [l]
  refine ⟨l,hl,?_,?_⟩
  · have hb : ∀ B : Finset (ZMod p), 0 ∉ B → B.card = A.card → B = univ.erase 0 := by
      intro B hB hc
      apply eq_of_subset_of_card_le
      · intro x hx
        exact mem_erase.mpr ⟨fun h => hB (h ▸ hx),mem_univ _⟩
      · rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card,hc]
        omega
    refine (hb _ ?_ ((List.toFinset_card_of_nodup hl).trans hlen)).trans (hb A h0 rfl).symm
    intro hz
    obtain ⟨i,_,hi⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact pow_ne_zero i g.ne_zero hi
  · intro i j hi hi' hj hj' e
    have H (k : ℕ) (hk : k ≤ l.length) : (l.take k).sum * (t - 1) = t ^ k - 1 := by
      rw [hlen] at hk
      unfold l
      rw [← List.map_take,List.take_range,min_eq_left hk,
          ← List.sum_toFinset _ List.nodup_range,List.toFinset_range,geom_sum_mul]
    rw [hlen] at hi' hj'
    have hpow : t ^ i = t ^ j := sub_left_inj.mp
      ((H i (by omega)).symm.trans (by rw [e,H j (by omega)]))
    apply Nat.succ.inj
    have hr : i-1 = j-1 := hp.pow_inj (by omega) (by omega)
      (mul_right_cancel₀ (show t ≠ 0 from g.ne_zero) (by
        rw [← pow_succ,← pow_succ,Nat.sub_add_cancel hi,Nat.sub_add_cancel hj,hpow]))
    omega

/-- In a proper zero-sum subset of size at least three, *each* element can
be combined with a different element to give a new nonzero residue.
Compare the first and second power sums after translating by that element. -/
theorem merge_partner {A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∉ A)
    (hs : ∑ b ∈ A, b = 0) (hn : 3 ≤ A.card) (hlt : A.card + 1 < p)
    {a : ZMod p} (ha : a ∈ A) :
    ∃ b ∈ A, b ≠ a ∧ a + b ≠ 0 ∧ a + b ∉ A := by
  by_contra! h
  have ha0 : a ≠ 0 := fun e => h0 (e ▸ ha)
  let S := insert (0 : ZMod p) A
  let D := S.erase a
  let U := D.image (fun b => a + b)
  have hinj : Function.Injective (fun b : ZMod p => a+b) := by
    intro b c e; exact add_left_cancel e
  have haS : a ∈ S := mem_insert_of_mem ha
  have hsub : U ⊆ S := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨hne,hbS⟩ := mem_erase.mp hb
    rcases mem_insert.mp hbS with rfl|hbA
    · rwa [add_zero]
    · by_cases hb0 : a + b = 0
      · exact mem_insert.mpr (.inl hb0)
      · exact mem_insert_of_mem (h b hbA hne hb0)
  have hD : D.card = A.card := by
    have h1 := card_erase_add_one haS
    have h2 : S.card = A.card + 1 := card_insert_of_notMem h0
    unfold D
    omega
  have hU : U.card = A.card := (card_image_of_injective D hinj).trans hD
  have hS : S.card = A.card + 1 := card_insert_of_notMem h0
  obtain ⟨t,ht⟩ := card_eq_one.mp (show (S \ U).card = 1 by rw [card_sdiff_of_subset hsub,hS,hU]; omega)
  have H (f : ZMod p → ZMod p) :
      f t + (∑ b ∈ D, f (a + b)) = (∑ b ∈ D, f b) + f a := by
    have hu := sum_sdiff hsub (f := f)
    rw [ht,sum_singleton] at hu
    rw [← sum_image (f := f) (g := fun b => a+b) hinj.injOn,hu,sum_erase_add S f haS]
  have h1 := H id
  simp only [id_eq] at h1
  rw [sum_add_distrib (s := D) (f := fun _ => a) (g := fun x => x),sum_const,hD,nsmul_eq_mul] at h1
  have ht' : t = (1 - (A.card : ZMod p)) * a := by linear_combination h1
  have h2 := H (fun x => x ^ 2)
  have hds : (∑ b ∈ D, b) + a = 0 := by
    unfold D
    rw [sum_erase_add S (fun x => x) haS]
    simp [S,sum_insert h0,hs]
  simp only [add_sq,sum_add_distrib,sum_const,hD,nsmul_eq_mul,ht'] at h2
  rw [← Finset.mul_sum D (fun x => x) (2 * a)] at h2
  have hprod : ((A.card : ZMod p) - 2) * (A.card + 1) * a^2 = 0 := by
    linear_combination h2 - 2*a*hds
  have hne (m : ℕ) (hm : 0 < m) (hm' : m < p) : (m : ZMod p) ≠ 0 :=
    fun e => Nat.not_dvd_of_pos_of_lt hm hm' ((ZMod.natCast_eq_zero_iff m p).mp e)
  have hleft := hne (A.card - 2) (by omega) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_ofNat] at hleft
  have hright := hne (A.card + 1) (by omega) hlt
  rw [Nat.cast_add,Nat.cast_one] at hright
  exact mul_ne_zero (mul_ne_zero hleft hright) (pow_ne_zero 2 ha0) hprod
end Graham

namespace Graham
open OMA.S_erdos_475 Finset
variable {p : ℕ}

theorem split_step {S : Finset (ZMod p)} {a b : ZMod p}
    (hab : a ≠ b) (ha : a ∉ S) (hb : b ∉ S)
    {l : List (ZMod p)} (hl : (l.Nodup ∧ l.toFinset = S ∧
      (∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j))) (hv : ¬ (∃ i ≤ l.length, (l.take i).sum = (-b))) :
    (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = (insert a (insert b S)) ∧ IsValidOrdering L) := by
  obtain ⟨hl,he,hp⟩ := hl
  have ha' : a ∉ l := fun h => ha (he ▸ List.mem_toFinset.mpr h)
  have hb' : b ∉ l := fun h => hb (he ▸ List.mem_toFinset.mpr h)
  refine ⟨a :: b :: l, by simp [hl,ha',hb',hab], by simp [he], prepend ?_ a⟩
  have hne (i : ℕ) (hi : i ≤ l.length) : b + (l.take i).sum ≠ 0 := by
    intro e
    exact hv ⟨i,hi,eq_neg_of_add_eq_zero_right e⟩
  rintro (_|i) (_|j) hi hj e
  · rfl
  · simp only [List.take_zero,List.sum_nil,List.take_succ_cons,List.sum_cons] at e
    exact (hne j (by simpa using hj) e.symm).elim
  · simp only [List.take_zero,List.sum_nil,List.take_succ_cons,List.sum_cons] at e
    exact (hne i (by simpa using hi) e).elim
  · simp only [List.take_succ_cons,List.sum_cons,add_right_inj] at e
    exact congrArg Nat.succ (hp _ _ (by simpa using hi) (by simpa using hj) e)

theorem forced_pair {A : Finset (ZMod p)} (hsize : 14 ≤ A.card) (h0 : (0 : ZMod p) ∉ A)
    (hs : ∑ b ∈ A, b = 0)
    (hbad : ¬ (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L))
    (hmin : ∀ B : Finset (ZMod p), B.card < A.card → 13 ≤ B.card → (0 : ZMod p) ∉ B →
      (∑ b ∈ B, b) = 0 → (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = B ∧ IsValidOrdering L))
    {a b : ZMod p} (hab : a ∈ A ∧ b ∈ A ∧ b ≠ a ∧ a + b ≠ 0 ∧ a + b ∉ A) :
    (∃ l : List (ZMod p), (l.Nodup ∧ l.toFinset = ((A.erase a).erase b) ∧
      (∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j))) ∧
    ∀ l : List (ZMod p), (l.Nodup ∧ l.toFinset = ((A.erase a).erase b) ∧
      (∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j)) →
      (∃ i ≤ l.length, (l.take i).sum = (-a)) ∧ (∃ i ≤ l.length, (l.take i).sum = (-b)) := by
  obtain ⟨ha,hb,hne,hnz,hout⟩ := hab
  have hbe : b ∈ A.erase a := mem_erase.mpr ⟨hne,hb⟩
  let S := ((A.erase a).erase b)
  have hsub : S ⊆ A := (erase_subset ..).trans (erase_subset ..)
  have ha' : a ∉ S := fun h => notMem_erase a A (mem_of_mem_erase h)
  have hb' : b ∉ S := notMem_erase b (A.erase a)
  have hrestore : insert a (insert b S) = A := by
    unfold S
    rw [insert_erase hbe,insert_erase ha]
  have hw : a+b ∉ S := fun h => hout (hsub h)
  constructor
  · let B := insert (a+b) S
    have hc : B.card < A.card ∧ 13 ≤ B.card := by
      unfold B
      rw [card_insert_of_notMem hw]
      have h1 := card_erase_add_one ha
      have h2 := card_erase_add_one hbe
      unfold S
      omega
    have hB : 0 ∉ B := by
      intro h
      rcases mem_insert.mp h with e|e
      · exact hnz e.symm
      · exact h0 (hsub e)
    have hsum : (∑ x ∈ B, x) = 0 := by
      rw [← hrestore,sum_insert (by simp [Ne.symm hne,ha']),sum_insert hb'] at hs
      unfold B
      rw [sum_insert hw,add_assoc,hs]
    obtain ⟨l,hl,he,hp⟩ := delete (mem_insert_self _ _) hsum (hmin B hc.1 hc.2 hB hsum)
    rw [erase_insert hw] at he
    exact ⟨l,hl,he,hp⟩
  · intro l hl
    constructor
    · by_contra hv
      have h := split_step hne hb' ha' hl hv
      rw [insert_comm,hrestore] at h
      exact hbad h
    · by_contra hv
      have h := split_step (Ne.symm hne) ha' hb' hl hv
      rw [hrestore] at h
      exact hbad h

end Graham

namespace Graham
open OMA.S_erdos_475 Finset
variable {p : ℕ}

variable [Fact p.Prime]

/-- Every set missing just one nonzero residue has a valid ordering. -/
theorem one_missing {A : Finset (ZMod p)} (h0 : (0 : ZMod p) ∉ A)
    (hc : A.card + 2 = p) : (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L) := by
  have ha : A ⊆ univ.erase (0 : ZMod p) := by
    intro b hb
    exact mem_erase.mpr ⟨fun h => h0 (h ▸ hb),mem_univ _⟩
  have hu : (univ.erase (0 : ZMod p)).card = p-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < (univ.erase (0 : ZMod p)).card by omega)
  have hn := (mem_erase.mp hx).1
  have hb : (0 : ZMod p) ∉ insert x A := by simp [Ne.symm hn,h0]
  have hb' : (insert x A).card + 1 = p := by rw [card_insert_of_notMem hx']; omega
  obtain ⟨l,hl,he,h⟩ := full_field _ hb hb'
  by_cases hsum : (∑ a ∈ insert x A, a) = 0
  · obtain ⟨r,hr,her,hpr⟩ := delete (mem_insert_self _ _) hsum ⟨l,hl,he,h⟩
    rw [erase_insert hx'] at her
    exact ⟨r,hr,her,fun i j _ hi _ hj => hpr i j hi hj⟩
  have hsum' : (∑ a ∈ insert x A, a) = ∑ a : ZMod p, a := by
    have hu' : insert x A = univ.erase 0 := by
      exact eq_of_subset_of_card_le (insert_subset hx ha) (by omega)
    rw [hu',sum_erase_eq_sub (f := fun x => x) (mem_univ _),sub_zero]
  have hzero : (∑ a : ZMod p, a) = 0 ∨ p = 2 := by
    by_cases h2 : p = 2
    · exact .inr h2
    have hp := (Fact.out : p.Prime).two_le
    have ht : (2 : ZMod p) ≠ 0 := by
      have hh := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (show 2 < p by omega)
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hh
    have hg : (∑ a : ZMod p, a) = -(∑ a : ZMod p, a) := by
      rw [← sum_neg_distrib]
      exact Fintype.sum_equiv (Equiv.neg _) _ _ (by simp)
    exact .inl ((mul_eq_zero.mp (show 2 * (∑ a : ZMod p, a) = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hg)).resolve_left ht)
  rcases hzero with hzero|hzero
  · exact (hsum (hsum'.trans hzero)).elim
  · have heA : A = ∅ := card_eq_zero.mp (by omega)
    subst A
    exact ⟨[],by simp,by simp,fun i j _ hi _ hj _ => by simp at hi hj; omega⟩

end Graham

namespace Graham
open Finset

/-- Subtracting the nonzero total from a suitable element creates a new
nonzero residue. Otherwise the translated set misses precisely one point
of the set enlarged by zero. Its first two moments give a contradiction. -/
theorem shift_exists {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (h0 : 0 ∉ A) (hn : 2 ≤ A.card) (hu : A.card+3 ≤ p) (ht : (∑ a ∈ A, a) ≠ 0) :
    ∃ x ∈ A, x - (∑ a ∈ A, a) ≠ 0 ∧ x - (∑ a ∈ A, a) ∉ A := by
  let T := ∑ a ∈ A, a
  let S := insert (0 : ZMod p) A
  let U := A.image (fun a => a - T)
  have hinj : Function.Injective (fun a : ZMod p => a - T) := by
    intro a b e
    exact sub_left_inj.mp e
  by_contra! h
  have hsub : U ⊆ S := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    by_cases hz : a - T = 0
    · exact mem_insert.mpr (.inl hz)
    · exact mem_insert_of_mem (h a ha hz)
  have hU : U.card = A.card := card_image_of_injective A hinj
  have hS : S.card = A.card + 1 := card_insert_of_notMem h0
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (S \ U).card = 1 by
    rw [card_sdiff_of_subset hsub,hS,hU]
    omega)
  have H (f : ZMod p → ZMod p) :
      f y + (∑ a ∈ A, f (a - T)) = f 0 + ∑ a ∈ A, f a := by
    have hs := sum_sdiff hsub (f := f)
    rw [hy,sum_singleton] at hs
    rw [← sum_image (f := f) (g := fun a => a-T) hinj.injOn,hs]
    exact sum_insert h0
  have h1 := H id
  simp only [id_eq,zero_add,sum_sub_distrib,sum_const,nsmul_eq_mul] at h1
  have hy' : y = A.card * T := by linear_combination h1
  have h2 := H (fun x => x ^ 2)
  have hsq (a : ZMod p) : (a - T)^2 = a^2 - 2*T*a + T^2 := by ring
  simp only [hy',hsq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,
    zero_pow (by decide : (2 : ℕ) ≠ 0),zero_add] at h2
  rw [← Finset.mul_sum A (fun x => x) (2 * T)] at h2
  have hprod : ((A.card : ZMod p) - 1) * (A.card + 2) * T^2 = 0 := by
    unfold T at *
    linear_combination h2
  have hne (m : ℕ) (hm : 0 < m) (hm' : m < p) : (m : ZMod p) ≠ 0 :=
    fun e => Nat.not_dvd_of_pos_of_lt hm hm' ((ZMod.natCast_eq_zero_iff m p).mp e)
  have hleft := hne (A.card - 1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hleft
  have hright := hne (A.card + 2) (by omega) (by omega)
  rw [Nat.cast_add,Nat.cast_ofNat] at hright
  exact mul_ne_zero (mul_ne_zero hleft hright) (pow_ne_zero 2 ht) hprod

end Graham

namespace Graham
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- At each size between 2 and p−3, it suffices to handle zero-sum sets
of that exact size. -/
theorem same_size {A : Finset (ZMod p)} (h0 : 0 ∉ A) (hn : 2 ≤ A.card) (hu : A.card+3 ≤ p)
    (hz : ∀ B : Finset (ZMod p), B.card = A.card → 0 ∉ B → (∑ b ∈ B,b) = 0 → (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = B ∧ IsValidOrdering L)) :
    (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L) := by
  let t := ∑ a ∈ A, a
  by_cases ht : t = 0
  · exact hz A rfl h0 ht
  obtain ⟨x,hx,hx0,hxt⟩ := shift_exists h0 hn hu ht
  let y := x - t
  have hy : y ∉ A := hxt
  have hy0 : y ≠ 0 := hx0
  let B := insert y (A.erase x)
  have he : y ∉ A.erase x := fun h => hy (mem_of_mem_erase h)
  have hcard : B.card = A.card := by
    unfold B
    rw [card_insert_of_notMem he, card_erase_add_one hx]
  have hb : (0 : ZMod p) ∉ B := by simp [B,Ne.symm hy0,h0]
  have hsum : ∑ b ∈ B, b = 0 := by
    have hh : (∑ b ∈ A.erase x, b) + x = t := sum_erase_add A (fun x => x) hx
    unfold B
    rw [sum_insert he]
    change x - t + _ = 0
    rw [← hh]
    abel
  obtain ⟨l,hl,hl',hlp⟩ := delete (mem_insert_self y (A.erase x)) hsum (hz B hcard hb hsum)
  refine ⟨x :: l, List.nodup_cons.mpr ⟨?_,hl⟩, ?_, prepend hlp x⟩
  · rw [← List.mem_toFinset, hl', erase_insert he]
    exact notMem_erase _ _
  · rw [List.toFinset_cons, hl', erase_insert he, insert_erase hx]

end Graham

namespace Graham
open Finset

theorem bad_scaled {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (d : ZMod p) (hd : d ≠ 0) (hbad : ¬ (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L)) :
    ¬ (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = (A.image (fun x => d*x)) ∧ IsValidOrdering L) := by
  let e : ZMod p ≃+ ZMod p :=
    { Equiv.mulLeft₀ d hd with map_add' := fun a b => mul_add d a b }
  intro h
  change (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = (A.image e) ∧ IsValidOrdering L) at h
  obtain ⟨l, hl, he, hp⟩ := h
  apply hbad
  refine ⟨l.map e.symm, hl.map e.symm.injective, ?_, ?_⟩
  · have hmap : (l.map e.symm).toFinset = l.toFinset.image e.symm := by ext; simp
    rw [hmap, he, image_image]
    simp
  intro i j hi hi' hj hj' hij
  rw [List.length_map] at hi' hj'
  rw [← List.map_take, ← List.map_take, ← map_list_sum, ← map_list_sum] at hij
  exact hp i j hi hi' hj hj' (e.symm.injective hij)

/-- Dilate a bad zero-sum set to minimize the sum of its least representatives.
The opposite dilation bounds the resulting multiple of p by half the size. -/
theorem normalize_bad {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (h0 : 0 ∉ A) (hn : 3 ≤ A.card) (hs : ∑ x ∈ A, x = 0) (hbad : ¬ (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L)) :
    ∃ (B : Finset (ZMod p)) (k : ℕ), 0 ∉ B ∧ B.card = A.card ∧
      (∑ x ∈ B, x) = 0 ∧ ¬ (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = B ∧ IsValidOrdering L) ∧ 0 < k ∧ 2*k ≤ B.card ∧
      (∑ x ∈ B, x.val) = k*p ∧ (∀ d : ZMod p, d ≠ 0 → k*p ≤ ∑ x ∈ B, (d*x).val) := by
  obtain ⟨d, hd, hmin⟩ := exists_min_image (univ.erase (0 : ZMod p))
    (fun d => ∑ x ∈ A, (d*x).val) ⟨1, by simp⟩
  have hd0 := (mem_erase.mp hd).1
  let B := A.image (fun x => d*x)
  have hinj : Function.Injective (fun x => d*x) := fun _ _ he => mul_left_cancel₀ hd0 he
  have hb : 0 ∉ B := by
    intro hm
    obtain ⟨x, hx, he⟩ := mem_image.mp hm
    exact h0 ((mul_eq_zero.mp he).resolve_left hd0 ▸ hx)
  have hc : B.card = A.card := card_image_of_injective A hinj
  have hz : (∑ x ∈ B, x) = 0 := by
    unfold B
    rw [sum_image hinj.injOn, ← mul_sum, hs, mul_zero]
  have hpos : 0 < ∑ x ∈ B, x.val :=
    sum_pos (fun x hx => ZMod.val_pos.mpr (fun he => hb (he ▸ hx))) (card_pos.mp (by omega))
  have hdvd : p ∣ ∑ x ∈ B, x.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_sum, ZMod.natCast_zmod_val] using hz
  obtain ⟨k, hk⟩ := hdvd
  rw [mul_comm] at hk
  have hlow (a : ZMod p) (ha : a ≠ 0) : k*p ≤ ∑ x ∈ B, (a*x).val := by
    rw [← hk]
    unfold B
    rw [sum_image hinj.injOn, sum_image hinj.injOn]
    simpa only [mul_assoc] using hmin (a*d) (mem_erase.mpr ⟨mul_ne_zero ha hd0, mem_univ _⟩)
  have hkp : 0 < k := by
    rw [hk] at hpos
    exact Nat.pos_of_mul_pos_right hpos
  refine ⟨B, k, hb, hc, hz, bad_scaled d hd0 hbad, hkp, ?_, hk, hlow⟩
  have hsum : (∑ x ∈ B, x.val) + (∑ x ∈ B, ((-1 : ZMod p)*x).val) = B.card*p := by
    rw [← sum_add_distrib]
    apply sum_const_nat
    intro x hx
    let _ : NeZero x := ⟨fun he => hb (he ▸ hx)⟩
    rw [neg_one_mul, ZMod.val_neg_of_ne_zero, Nat.add_sub_of_le x.val_lt.le]
  apply Nat.le_of_mul_le_mul_right _ (Fact.out : p.Prime).pos
  rw [mul_assoc, two_mul, ← hsum, hk]
  exact Nat.add_le_add_left (hlow (-1) (neg_ne_zero.mpr one_ne_zero)) _

end Graham

/-!
### A bounded integer cycle with two negative steps

Write the negative steps as −M and −N with M > N. Take the smallest
positive steps until their sum first exceeds M, say by r. Use these
steps, then −M, then the remaining positive steps, then −N.

In the second ascending run, successive vertices differ by more than
any step of the first run. Consequently, in choosing the next step
of the first run at most one label would hit the second run. The last
step is safe because the endpoint M+r exceeds N.
-/

namespace Graham
namespace TwoNegative
open Finset

/-- Cut the positive steps at the first magnitude where their sum exceeds M. -/
theorem partition (X : Finset ℤ) (M P : ℤ)
    (hx : ∀ x ∈ X, 0 < x ∧ x ≤ P) (hM : 0 < M) (ht : M < ∑ x ∈ X, x) :
    ∃ (B C : Finset ℤ) (d : ℤ), X = B ∪ C ∧ Disjoint B C ∧
      0 < d ∧ (∀ b ∈ B, 0 < b ∧ b ≤ d) ∧ (∀ c ∈ C, d < c) ∧
      M < (∑ b ∈ B, b) ∧ (∑ b ∈ B, b) ≤ M+P := by
  let S := X.filter (fun t => M < ∑ x ∈ X.filter (· ≤ t), x)
  have nx : X.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at ht
    omega
  have ns : S.Nonempty := by
    refine ⟨X.max' nx,mem_filter.mpr ⟨max'_mem X nx,?_⟩⟩
    rwa [filter_true_of_mem (fun x hx => le_max' X x hx)]
  let d := S.min' ns
  obtain ⟨hxd,hhi⟩ := mem_filter.mp (show d ∈ S from min'_mem S ns)
  let B := X.filter (· ≤ d)
  let C := X \ B
  have hd : d ∈ B := mem_filter.mpr ⟨hxd,le_rfl⟩
  have hprev : (∑ x ∈ B.erase d, x) ≤ M := by
    by_contra! h
    have ne : (B.erase d).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at h
      omega
    let e := (B.erase d).max' ne
    obtain ⟨hen,heB⟩ := mem_erase.mp (show e ∈ B.erase d from max'_mem _ ne)
    obtain ⟨heX,hed⟩ := mem_filter.mp heB
    have eq : X.filter (· ≤ e) = B.erase d := by
      ext x
      constructor
      · intro hh
        obtain ⟨hxx,hxe⟩ := mem_filter.mp hh
        exact mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨hxx,hxe.trans hed⟩⟩
      · intro hh
        exact mem_filter.mpr ⟨(mem_filter.mp (mem_of_mem_erase hh)).1,le_max' _ _ hh⟩
    have heS : e ∈ S := mem_filter.mpr ⟨heX,by rwa [eq]⟩
    exact hen (le_antisymm hed (min'_le _ _ heS))
  have sub : B ⊆ X := filter_subset _ _
  refine ⟨B,C,d,(union_sdiff_of_subset sub).symm,(disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h),
    (hx d hxd).1,fun b hb => ⟨(hx b (sub hb)).1,(mem_filter.mp hb).2⟩,?_,hhi,?_⟩
  · intro c hc
    obtain ⟨hcX,hcB⟩ := mem_sdiff.mp hc
    exact lt_of_not_ge (fun e => hcB (mem_filter.mpr ⟨hcX,e⟩))
  · rw [← sum_erase_add _ _ hd]
    exact add_le_add hprev (hx d hxd).2

/-- Prefix sums of positive steps increase by at least the stated spacing. -/
theorem prefix_gap (u : List ℤ) (d : ℤ) (hd : 0 ≤ d)
    (hu : ∀ a ∈ u, d < a) (i j : ℕ) (hij : i < j) (hj : j ≤ u.length) :
    (u.take i).sum + d < (u.take j).sum := by
  induction u generalizing i j with
  | nil => simp at hj; omega
  | cons a u ih =>
    have ha := hu a (by simp)
    have hu' : ∀ x ∈ u, d < x := fun x hx => hu x (by simp [hx])
    simp only [List.length_cons] at hj
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have hn : 0 ≤ (u.take j).sum := List.sum_nonneg fun x hx =>
          (hd.trans (hu' x (List.mem_of_mem_take hx)).le)
        simp only [List.take_zero,List.sum_nil,List.take_succ_cons,List.sum_cons]
        omega
      | succ i =>
        have := ih hu' i j (by omega) (by omega)
        simp only [List.take_succ_cons,List.sum_cons]
        omega

/-- If forbidden levels are farther apart than the largest step, at most
one next step can be forbidden. A forced last move ends at the safe endpoint. -/
theorem spaced_walk (B : Finset ℤ) (d z : ℤ) (F : ℤ → Prop)
    (hB : ∀ b ∈ B, 0 < b ∧ b ≤ d)
    (hgap : ∀ i j, F i → F j → i < j → i+d < j)
    (h0 : ¬ F z) (ht : ¬ F (z+∑ b ∈ B, b)) :
    ∃ u : List ℤ, u.Nodup ∧ u.toFinset = B ∧ ∀ i : ℕ, ¬ F (z+(u.take i).sum) := by
  induction B using Finset.strongInductionOn generalizing z with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with h|h
    · subst B
      exact ⟨[],by simp,by simp,by simpa using h0⟩
    have pick : ∃ t ∈ B, ¬ F (z+t) := by
      by_contra! bad
      obtain ⟨a,ha⟩ := h
      by_cases hc : 1 < B.card
      · obtain ⟨b,hb,hne⟩ := exists_mem_ne hc a
        obtain ⟨ha0,had⟩ := hB a ha
        obtain ⟨hb0,hbd⟩ := hB b hb
        rcases lt_or_gt_of_ne hne with e|e
        · have := hgap _ _ (bad b hb) (bad a ha) (by omega)
          omega
        · have := hgap _ _ (bad a ha) (bad b hb) (by omega)
          omega
      · have he : B = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha)
          (by simp; omega)).symm
        rw [he,sum_singleton] at ht
        exact ht (bad a ha)
    obtain ⟨t,htB,hgood⟩ := pick
    obtain ⟨u,hn,he,hu⟩ := ih (B.erase t) (erase_ssubset htB) (z+t)
      (fun a ha => hB a (mem_of_mem_erase ha)) hgood (by
        rw [add_assoc,add_comm t,sum_erase_add _ _ htB]
        exact ht)
    refine ⟨t :: u,List.nodup_cons.mpr ⟨?_,hn⟩,by simp [he,htB],?_⟩
    · rw [← List.mem_toFinset,he]
      exact notMem_erase _ _
    · rintro (_|i)
      · simpa using h0
      · simpa only [List.take_succ_cons,List.sum_cons,← add_assoc] using hu i

theorem partial_bounds (u : List ℤ) (hu : ∀ a ∈ u, 0 < a) (i : ℕ) :
    0 ≤ (u.take i).sum ∧ (u.take i).sum ≤ u.sum := by
  constructor
  · exact List.sum_nonneg fun x hx => (hu x (List.mem_of_mem_take hx)).le
  · have hd : 0 ≤ (u.drop i).sum :=
      List.sum_nonneg fun x hx => (hu x (List.mem_of_mem_drop hx)).le
    have e : (u.take i).sum + (u.drop i).sum = u.sum := by
      rw [← List.sum_append,List.take_append_drop]
    omega

theorem partial_inj (u : List ℤ) (hu : ∀ a ∈ u, 0 < a)
    (i j : ℕ) (hi : i ≤ u.length) (hj : j ≤ u.length)
    (he : (u.take i).sum = (u.take j).sum) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := prefix_gap u 0 le_rfl hu i j h hj
    omega
  · exact h
  · have := prefix_gap u 0 le_rfl hu j i h hi
    omega

/-- Two increasing runs of unequal heights, separated by the downward step M. -/
theorem runs (u v : List ℤ) (M N P r : ℤ)
    (hu : ∀ x ∈ u, 0 < x) (hv : ∀ x ∈ v, 0 < x)
    (hur : u.sum = M+r) (hvr : r+v.sum = N) (hr : 0 < r)
    (hup : u.sum ≤ M+P) (hm : N < M)
    (sep : ∀ i j : ℕ, j ≤ v.length → r + (v.take j).sum ≠ (u.take i).sum) :
    (∀ i : ℕ, 0 ≤ ((u ++ -M :: v).take i).sum ∧ ((u ++ -M :: v).take i).sum ≤ M+P) ∧
    ∀ i j : ℕ, i ≤ (u ++ -M :: v).length → j ≤ (u ++ -M :: v).length →
      ((u ++ -M :: v).take i).sum = ((u ++ -M :: v).take j).sum → i=j := by
  have E (i : ℕ) (hi : u.length < i) :
      ((u ++ -M :: v).take i).sum = r + (v.take (i-u.length-1)).sum := by
    obtain ⟨k,hk⟩ : ∃ k, i-u.length = k+1 := ⟨i-u.length-1,by omega⟩
    rw [List.take_append,List.take_of_length_le hi.le,hk,List.take_succ_cons,
      Nat.add_sub_cancel,List.sum_append,List.sum_cons]
    omega
  constructor
  · intro i
    rcases le_or_gt i u.length with hi|hi
    · rw [List.take_append_of_le_length hi]
      have := partial_bounds u hu i
      omega
    · rw [E i hi]
      have := partial_bounds v hv (i-u.length-1)
      omega
  · intro i j hi hj he
    simp only [List.length_append,List.length_cons] at hi hj
    rcases le_or_gt i u.length with a|a <;> rcases le_or_gt j u.length with b|b
    · rw [List.take_append_of_le_length a,List.take_append_of_le_length b] at he
      exact partial_inj u hu i j a b he
    · rw [List.take_append_of_le_length a,E j b] at he
      exact (sep i (j-u.length-1) (by omega) he.symm).elim
    · rw [E i a,List.take_append_of_le_length b] at he
      exact (sep j (i-u.length-1) (by omega) he).elim
    · rw [E i a,E j b] at he
      have := partial_inj v hv (i-u.length-1) (j-u.length-1)
        (by omega) (by omega) (add_left_cancel he)
      omega

theorem close_path (w : List ℤ) (N H : ℤ)
    (hN : 0 < N) (hs : w.sum = N)
    (hb : ∀ i : ℕ, 0 ≤ (w.take i).sum ∧ (w.take i).sum ≤ H)
    (hi : ∀ i j : ℕ, i ≤ w.length → j ≤ w.length →
      (w.take i).sum = (w.take j).sum → i=j) :
    (∀ i : ℕ, 0 ≤ ((w ++ [-N]).take i).sum ∧ ((w ++ [-N]).take i).sum ≤ H) ∧
    ∀ i j : ℕ, 1 ≤ i → i ≤ (w ++ [-N]).length → 1 ≤ j → j ≤ (w ++ [-N]).length →
      ((w ++ [-N]).take i).sum = ((w ++ [-N]).take j).sum → i=j := by
  have E (i : ℕ) (h : w.length < i) : ((w ++ [-N]).take i).sum = 0 := by
    rw [List.take_of_length_le (by simp; omega),List.sum_append,hs]
    simp
  have nh (i : ℕ) (h : 1 ≤ i) (h' : i ≤ w.length) : (w.take i).sum ≠ 0 := by
    intro he
    have := hi i 0 h' (Nat.zero_le _) (by simpa using he)
    omega
  constructor
  · intro i
    rcases le_or_gt i w.length with h|h
    · rw [List.take_append_of_le_length h]
      exact hb i
    · rw [E i h]
      have := hb w.length
      rw [List.take_length] at this
      omega
  · intro i j h1 hi' h2 hj' he
    rcases le_or_gt i w.length with a|a <;> rcases le_or_gt j w.length with b|b
    · rw [List.take_append_of_le_length a,List.take_append_of_le_length b] at he
      exact hi i j a b he
    · rw [List.take_append_of_le_length a,E j b] at he
      exact (nh i h1 a he).elim
    · rw [E i a,List.take_append_of_le_length b] at he
      exact (nh j h2 b he.symm).elim
    · simp only [List.length_append,List.length_cons,List.length_nil] at hi' hj'
      omega

end TwoNegative
open TwoNegative Finset

/-- With two negative steps the integer walk can be kept between zero and
the sum of the largest magnitudes of opposite signs. -/
theorem two_negative (X : Finset ℤ) (M N P : ℤ)
    (hx : ∀ x ∈ X, 0 < x ∧ x ≤ P) (hn : 0 < N) (hm : N < M)
    (ht : ∑ x ∈ X, x = M+N) :
    ∃ l : List ℤ, l.Nodup ∧ l.toFinset = insert (-M) (insert (-N) X) ∧
      (∀ i : ℕ, 0 ≤ (l.take i).sum ∧ (l.take i).sum ≤ M+P) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ l.length → 1 ≤ j → j ≤ l.length →
        (l.take i).sum = (l.take j).sum → i=j) := by
  obtain ⟨B,C,d,hX,hdis,hd,hB,hC,hlo,hhi⟩ :=
    TwoNegative.partition X M P hx (by omega) (by omega)
  let v := C.toList
  have hvnd : v.Nodup := C.nodup_toList
  have hvset : v.toFinset = C := C.toList_toFinset
  have hvd : ∀ c ∈ v, d < c := fun c h => hC c (hvset ▸ List.mem_toFinset.mpr h)
  have hv : ∀ c ∈ v, 0 < c := fun c h => hd.trans (hvd c h)
  have hvs : (∑ c ∈ C, c) = v.sum := by
    rw [← hvset]
    simpa using List.sum_toFinset (fun c => c) hvnd
  rw [hX,sum_union hdis,hvs] at ht
  let r := (∑ b ∈ B, b) - M
  have hr : 0 < r := by unfold r; omega
  have hvr : r+v.sum = N := by unfold r; omega
  let F (z : ℤ) := ∃ j ≤ v.length, r+(v.take j).sum = z
  have hgap : ∀ i j, F i → F j → i < j → i+d < j := by
    rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ hij
    rcases lt_trichotomy i j with h|rfl|h
    · have := prefix_gap v d hd.le hvd i j h hj
      omega
    · omega
    · have := prefix_gap v d hd.le hvd j i h hi
      omega
  have hstart : ¬ F 0 := by
    rintro ⟨j,hj,e⟩
    have := partial_bounds v hv j
    omega
  have hend : ¬ F (0+∑ b ∈ B, b) := by
    rintro ⟨j,hj,e⟩
    have := partial_bounds v hv j
    omega
  obtain ⟨u,hund,huset,huF⟩ := spaced_walk B d 0 F hB hgap hstart hend
  have hu : ∀ b ∈ u, 0 < b := fun b h => (hB b (huset ▸ List.mem_toFinset.mpr h)).1
  have hus : (∑ b ∈ B, b) = u.sum := by
    rw [← huset]
    simpa using List.sum_toFinset (fun b => b) hund
  have hur : u.sum = M+r := by unfold r; omega
  have sep : ∀ i j : ℕ, j ≤ v.length → r + (v.take j).sum ≠ (u.take i).sum := by
    intro i j hj e
    exact huF i ⟨j,hj,by simpa using e⟩
  obtain ⟨hb,hi⟩ := runs u v M N P r hu hv hur hvr hr (by omega) hm sep
  have hw : (u ++ -M :: v).sum = N := by
    rw [List.sum_append,List.sum_cons]
    omega
  refine ⟨(u ++ -M :: v) ++ [-N],?_,?_,close_path _ N (M+P) hn hw hb hi⟩
  · have hm' : -M ∉ v := by
      intro h
      have := hv _ h
      omega
    have hd' : Disjoint u.toFinset v.toFinset := by rw [huset,hvset]; exact hdis
    have hnd : (u ++ -M :: v).Nodup := by
      refine List.nodup_append.mpr ⟨hund,List.nodup_cons.mpr ⟨hm',hvnd⟩,?_⟩
      intro b hb' c hc e
      subst c
      rcases List.mem_cons.mp hc with he|he
      · have := hu b hb'
        omega
      · exact disjoint_left.mp hd' (List.mem_toFinset.mpr hb') (List.mem_toFinset.mpr he)
    apply List.nodup_append_comm.mpr
    apply List.nodup_cons.mpr
    refine ⟨?_,hnd⟩
    change -N ∉ u ++ -M :: v
    intro h
    rcases List.mem_append.mp h with h|h
    · have := hu _ h
      omega
    · rcases List.mem_cons.mp h with h|h
      · omega
      · have := hv _ h
        omega
  · rw [List.toFinset_append,List.toFinset_append,List.toFinset_cons,huset,hvset,hX]
    ext x
    simp only [mem_union,mem_insert,List.mem_toFinset,List.mem_singleton]
    tauto

end Graham

/-!
### Lifting bounded integer walks

Shifting an interval of p consecutive integers to [0,p) shows that the
reduction map is injective there. The labels and the vertices of a walk
may use two different such intervals.
-/

namespace Graham
open Finset OMA.S_erdos_475

theorem cast_eq_of_bounds {p : ℕ} [NeZero p] {x y a : ℤ}
    (hx : a ≤ x ∧ x < a+p) (hy : a ≤ y ∧ y < a+p)
    (he : (x : ZMod p) = (y : ZMod p)) : x = y := by
  have ht : ((x-a : ℤ) : ZMod p) = ((y-a : ℤ) : ZMod p) := by
    rw [Int.cast_sub,Int.cast_sub,he]
  have h := congrArg (fun z : ZMod p => (z.val : ℤ)) ht
  change (((x-a : ℤ) : ZMod p).val : ℤ) = (((y-a : ℤ) : ZMod p).val : ℤ) at h
  rw [ZMod.val_intCast,ZMod.val_intCast,
    Int.emod_eq_of_lt (by omega : 0 ≤ x-a) (by omega : x-a < (p : ℤ)),
    Int.emod_eq_of_lt (by omega : 0 ≤ y-a) (by omega : y-a < (p : ℤ))] at h
  omega

theorem lift_bounded {p : ℕ} [NeZero p] {A : Finset (ZMod p)}
    (l : List ℤ) (a b : ℤ) (hn : l.Nodup)
    (hA : l.toFinset.image (Int.cast : ℤ → ZMod p) = A)
    (hl : ∀ x ∈ l, a ≤ x ∧ x < a+p)
    (hb : ∀ i : ℕ, 1 ≤ i → i ≤ l.length → b ≤ (l.take i).sum ∧ (l.take i).sum < b+p)
    (hi : ∀ i j : ℕ, 1 ≤ i → i ≤ l.length → 1 ≤ j → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i=j) :
    ∃ t : List (ZMod p), t.Nodup ∧ t.toFinset = A ∧ IsValidOrdering t := by
  refine ⟨l.map Int.cast, hn.map_on (fun x hx y hy => cast_eq_of_bounds (hl x hx) (hl y hy)),?_,?_⟩
  · rw [← hA]
    ext x
    simp only [List.mem_toFinset,List.mem_map,mem_image]
  · intro i j h1 h2 h3 h4 e
    rw [List.length_map] at h2 h4
    rw [← List.map_take,← List.map_take,← Int.cast_list_sum,← Int.cast_list_sum] at e
    exact hi i j h1 h2 h3 h4 (cast_eq_of_bounds (hb i h1 h2) (hb j h3 h4) e)

/-- A single winding around the residue circle needs no rearrangement. -/
theorem lift_one {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (h0 : 0 ∉ A) (hs : ∑ x ∈ A, x.val = p) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  let f (z : ZMod p) : ℤ := z.val
  have hf : Function.Injective f := by
    intro x y he
    exact ZMod.val_injective p (Nat.cast_inj.mp he)
  let l := A.toList.map f
  have hn : l.Nodup := A.nodup_toList.map hf
  have hm : l.toFinset = A.image f := by
    ext x
    simp [l]
  have hu : ∀ x ∈ l, 0 < x ∧ x < (p : ℤ) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hm ▸ List.mem_toFinset.mpr hx : x ∈ A.image f)
    have hne := (ZMod.val_ne_zero z).mpr (show z ≠ 0 from fun e => h0 (e ▸ hz))
    have hlt := z.val_lt
    unfold f
    omega
  have hv : ∀ x ∈ l, 0 < x := fun x h => (hu x h).1
  have ht : l.sum = p := by
    have H := List.sum_toFinset f A.nodup_toList
    rw [A.toList_toFinset] at H
    change (A.toList.map f).sum = (p : ℤ)
    rw [← H]
    unfold f
    rw [← Nat.cast_sum, hs]
  refine lift_bounded l 0 1 hn ?_ (fun x h => by have := hu x h; omega) ?_ ?_
  · rw [hm,image_image]
    simp [Function.comp_def,f]
  · intro i h1 h2
    have hp := TwoNegative.prefix_gap l 0 le_rfl hv 0 i h1 h2
    rw [List.take_zero,List.sum_nil] at hp
    have := TwoNegative.partial_bounds l hv i
    omega
  · intro i j h1 h2 h3 h4 he
    rcases lt_trichotomy i j with h|h|h
    · have := TwoNegative.prefix_gap l 0 le_rfl hv i j h h4
      omega
    · exact h
    · have := TwoNegative.prefix_gap l 0 le_rfl hv j i h h2
      omega

/-- Turn the two largest residues into negative steps. The remaining positive
steps then fit strictly below the smaller of those two residues. -/
theorem lift_two {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (h0 : 0 ∉ A) (hn : 3 ≤ A.card) (hs : ∑ x ∈ A, x.val = 2*p) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  obtain ⟨b,hb,hbmax⟩ := A.exists_max_image ZMod.val (card_pos.mp (by omega))
  obtain ⟨a,ha,hamax⟩ := (A.erase b).exists_max_image ZMod.val
    (card_pos.mp (by rw [card_erase_of_mem hb]; omega))
  have hab : a.val < b.val := lt_of_le_of_ne (hbmax a (mem_of_mem_erase ha))
    (fun e => (mem_erase.mp ha).1 (ZMod.val_injective p e))
  let M : ℤ := p - (a.val : ℤ)
  let N : ℤ := p - (b.val : ℤ)
  let P : ℤ := (a.val : ℤ) - 1
  have hN : 0 < N := by unfold N; have := b.val_lt; omega
  have hM : N < M := by unfold M N; omega
  have hP : M+P < p := by unfold M P; omega
  let f (z : ZMod p) : ℤ := z.val
  have hf : Function.Injective f := by
    intro x y he
    exact ZMod.val_injective p (Nat.cast_inj.mp he)
  let B := (A.erase b).erase a
  let X := B.image f
  have hx : ∀ x ∈ X, 0 < x ∧ x ≤ P := by
    intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hne,hez⟩ := mem_erase.mp hz
    have hlt : z.val < a.val := lt_of_le_of_ne (hamax z hez)
      (fun e => hne (ZMod.val_injective p e))
    have hpos := (ZMod.val_ne_zero z).mpr
      (show z ≠ 0 from fun e => h0 (e ▸ mem_of_mem_erase hez))
    unfold f P
    omega
  have ht : ∑ x ∈ X, x = M+N := by
    unfold X
    rw [sum_image hf.injOn]
    unfold f
    rw [← Nat.cast_sum]
    have ht' : (∑ z ∈ B, z.val) + a.val + b.val = 2*p := by
      unfold B
      rw [sum_erase_add _ _ ha,sum_erase_add _ _ hb,hs]
    unfold M N
    omega
  obtain ⟨l,hl,hset,hbnd,hvalid⟩ := two_negative X M N P hx hN hM ht
  refine lift_bounded l (-M) 0 hl ?_ ?_ (fun i _ _ => by have := hbnd i; omega) hvalid
  · have hma : ((-M : ℤ) : ZMod p) = a := by
      simp [M]
    have hnb : ((-N : ℤ) : ZMod p) = b := by
      simp [N]
    have hX : X.image (Int.cast : ℤ → ZMod p) = B := by
      unfold X
      rw [image_image]
      simp [Function.comp_def,f]
    rw [hset,image_insert,image_insert,hma,hnb,hX,insert_comm]
    unfold B
    rw [insert_erase ha,insert_erase hb]
  · intro x h
    have h' := List.mem_toFinset.mpr h
    rw [hset,mem_insert,mem_insert] at h'
    have hp := b.val_lt
    rcases h' with rfl|rfl|h'
    · omega
    · unfold N M
      omega
    · have := hx x h'
      omega

end Graham

/-!
Insert a pair of opposite steps around one edge of a valid ordering.
All previous vertices remain, and the two new vertices are a common
translate of the endpoints of that edge.
-/
namespace Graham
open Finset OMA.S_erdos_475
variable {p : ℕ}

private theorem ordering_prefix_card (l : List (ZMod p)) :
    IsValidOrdering l ↔ ((Icc 1 l.length).image (fun i => (l.take i).sum)).card = l.length := by
  have hc : (Icc 1 l.length).card = l.length := by simp
  constructor
  · intro h
    refine Eq.trans (card_image_iff.mpr ?_) hc
    intro i hi j hj
    exact h i j (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  · intro h i j hi hi' hj hj'
    exact (card_image_iff.mp (h.trans hc.symm)) (mem_Icc.mpr ⟨hi,hi'⟩) (mem_Icc.mpr ⟨hj,hj'⟩)

private theorem insert_opposites_keep (u v : List (ZMod p)) (a b : ZMod p) :
    (Icc 1 (u ++ a :: v).length).image (fun i => ((u ++ a :: v).take i).sum) ⊆
      (Icc 1 (u ++ b :: a :: -b :: v).length).image
        (fun i => ((u ++ b :: a :: -b :: v).take i).sum) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  simp only [mem_Icc, List.length_append, List.length_cons] at hi
  by_cases hu : i ≤ u.length
  · refine mem_image.mpr ⟨i, mem_Icc.mpr ⟨hi.1, by simp; omega⟩, ?_⟩
    rw [List.take_append_of_le_length hu, List.take_append_of_le_length hu]
  · refine mem_image.mpr ⟨i+2, mem_Icc.mpr ⟨by omega, by simp; omega⟩, ?_⟩
    obtain ⟨j,hj⟩ : ∃ j, i-u.length = j+1 := ⟨i-u.length-1, by omega⟩
    rw [List.take_append, List.take_append, List.take_of_length_le (l := u) (by omega),
      List.take_of_length_le (l := u) (by omega), show i+2-u.length = j+3 by omega, hj]
    simp only [List.take_succ_cons, List.sum_append, List.sum_cons]
    abel

/-- Replace a step a with the three steps b, a, −b if the two translated
endpoints are not among the nonempty prefix sums. -/
theorem insert_opposites {l : List (ZMod p)} (hl : l.Nodup) (hc : IsValidOrdering l)
    (h0 : 0 ∉ l) {b : ZMod p} (hne : b ≠ -b) (hb : b ∉ l) (hn : -b ∉ l)
    {i : ℕ} (hi : i < l.length)
    (hu : (l.take i).sum + b ∉ (Icc 1 l.length).image (fun j => (l.take j).sum))
    (hv : (l.take (i+1)).sum + b ∉ (Icc 1 l.length).image (fun j => (l.take j).sum)) :
    (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = (insert b (insert (-b) l.toFinset)) ∧ IsValidOrdering L) := by
  obtain ⟨u,a,v,rfl,rfl⟩ :
      ∃ (u : List (ZMod p)) (a : ZMod p) (v : List (ZMod p)), l = u ++ a :: v ∧ i = u.length :=
    ⟨l.take i, l[i], l.drop (i+1), by rw [List.getElem_cons_drop hi, List.take_append_drop],
      (List.length_take_of_le hi.le).symm⟩
  let w := u ++ b :: a :: -b :: v
  have hperm : w.Perm (b :: -b :: (u ++ a :: v)) := by
    refine List.perm_middle.trans (List.Perm.cons b ?_)
    simpa using (List.perm_middle (a := -b) (l₁ := u ++ [a]) (l₂ := v))
  refine ⟨w, hperm.symm.nodup ?_, ?_, (ordering_prefix_card w).mpr ?_⟩
  · simp only [List.nodup_cons, List.mem_cons]
    exact ⟨not_or.mpr ⟨hne,hb⟩,hn,hl⟩
  · ext x
    simp only [List.mem_toFinset, hperm.mem_iff, mem_insert, List.mem_cons]
  let V := (Icc 1 (u ++ a :: v).length).image (fun j => ((u ++ a :: v).take j).sum)
  let W := (Icc 1 w.length).image (fun j => (w.take j).sum)
  have hsub : V ⊆ W := insert_opposites_keep u v a b
  have hu' : u.sum + b ∉ V := by
    rw [List.take_append_of_le_length le_rfl, List.take_length] at hu
    exact hu
  have hv' : u.sum + a + b ∉ V := by
    have he : ((u ++ a :: v).take (u.length+1)).sum = u.sum + a := by
      rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      simp
    rw [he] at hv
    exact hv
  have huv : u.sum + b ≠ u.sum + a + b := by
    have ha : a ≠ 0 := by
      intro he
      apply h0
      simp [he]
    simpa using ha
  have huW : u.sum + b ∈ W := by
    refine mem_image.mpr ⟨u.length+1, mem_Icc.mpr ⟨by omega, by simp [w]⟩, ?_⟩
    unfold w
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    simp
  have hvW : u.sum + a + b ∈ W := by
    refine mem_image.mpr ⟨u.length+2, mem_Icc.mpr ⟨by omega, by simp [w]⟩, ?_⟩
    unfold w
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    simp
    abel
  have hcard : (insert (u.sum+b) (insert (u.sum+a+b) V)).card ≤ W.card :=
    card_le_card (insert_subset huW (insert_subset hvW hsub))
  rw [card_insert_of_notMem (by simp [huv,hu']), card_insert_of_notMem hv',
    show V.card = (u ++ a :: v).length from (ordering_prefix_card _).mp hc] at hcard
  exact le_antisymm (card_image_le.trans (by simp)) (by simpa [W, w, add_assoc] using hcard)

/-- If insertion fails everywhere on a cycle, at least half the vertices
also occur in its translate by b. Each overlapping vertex can account
for at most two edges, one arriving and one departing. -/
theorem opposite_overlap {l : List (ZMod p)} (hl : l.Nodup) (hc : IsValidOrdering l)
    (h0 : 0 ∉ l) {b : ZMod p} (hne : b ≠ -b) (hb : b ∉ l) (hn : -b ∉ l)
    (hs : l.sum = 0) (hbad : ¬ (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = (insert b (insert (-b) l.toFinset)) ∧ IsValidOrdering L)) :
    let V := (Icc 1 l.length).image (fun j => (l.take j).sum)
    (l.length+1)/2 ≤ (V ∩ V.image (fun x => x+b)).card := by
  let V := (Icc 1 l.length).image (fun j => (l.take j).sum)
  let W := V ∩ V.image (fun x => x+b)
  change (l.length+1)/2 ≤ W.card
  let S := (Icc 1 l.length).filter (fun j => (l.take j).sum + b ∈ V)
  have hS : S.card ≤ W.card := by
    refine card_le_card_of_injOn (fun j => (l.take j).sum + b) ?_ ?_
    · intro j hj
      obtain ⟨hj,hv⟩ := mem_filter.mp hj
      exact mem_inter.mpr ⟨hv, mem_image.mpr
        ⟨(l.take j).sum, mem_image.mpr ⟨j,hj,rfl⟩, rfl⟩⟩
    · intro i hi j hj he
      obtain ⟨hi,hi'⟩ := mem_Icc.mp (mem_filter.mp hi).1
      obtain ⟨hj,hj'⟩ := mem_Icc.mp (mem_filter.mp hj).1
      exact hc i j hi hi' hj hj' (add_right_cancel he)
  have hcover : range l.length ⊆
      S.image (fun j => j-1) ∪ S.image (fun j => if j = l.length then 0 else j) := by
    intro i hi
    have hi' := mem_range.mp hi
    by_cases h : (l.take (i+1)).sum + b ∈ V
    · exact mem_union_left _ (mem_image.mpr ⟨i+1,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hi'⟩,h⟩,by omega⟩)
    have hu : (l.take i).sum + b ∈ V := by
      by_contra hu
      exact hbad (insert_opposites hl hc h0 hne hb hn hi' hu h)
    apply mem_union_right
    by_cases hi0 : i = 0
    · subst i
      exact mem_image.mpr ⟨l.length, mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hi',le_rfl⟩,by simpa [hs] using hu⟩, by simp⟩
    exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hi'.le⟩,hu⟩,if_neg hi'.ne⟩
  have hh : (range l.length).card ≤ S.card + S.card :=
    (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_range] at hh
  omega

end Graham

namespace Graham
open Finset Matrix OMA.S_erdos_475

/- The integer induction follows Theorem 1.3 of Noah Kravitz,
   “Rearranging small sets for distinct partial sums”, arXiv:2407.01835. -/
private theorem matching_step {S : Finset ℤ} (h0 : 0 ∉ S)
    (ht : (∑ z ∈ S, z) ≠ 0) (hn : 1 < S.card) :
    ∃ x ∈ S, 0 < x * (∑ z ∈ S, z) ∧ x ≠ ∑ z ∈ S, z := by
  let T := ∑ z ∈ S, z
  have he : (S.erase T).Nonempty := by
    obtain ⟨x,hx,hne⟩ := exists_mem_ne hn T
    exact ⟨x,mem_erase.mpr ⟨hne,hx⟩⟩
  have hsum : 0 ≤ ∑ z ∈ S.erase T, z * T := by
    rw [← sum_mul]
    by_cases h : T ∈ S
    · rw [sum_erase_eq_sub (f := fun z => z) h]
      change 0 ≤ (T - T) * T
      simp
    · rw [erase_eq_of_notMem h]
      exact mul_self_nonneg T
  by_contra! h
  apply not_lt_of_ge hsum
  apply sum_neg _ he
  intro z hz
  obtain ⟨hne,hzS⟩ := mem_erase.mp hz
  have hz0 : z ≠ 0 := fun e => h0 (e ▸ hzS)
  exact lt_of_le_of_ne (le_of_not_gt (fun hpos => hne (h z hzS hpos)))
    (mul_ne_zero hz0 ht)

/-- For nonzero total, all partial sums are distinct and no partial sum
falls below both endpoints. -/
theorem integer_bounded {S : Finset ℤ} (h0 : 0 ∉ S) (ht : (∑ z ∈ S, z) ≠ 0) :
    ∃ l : List ℤ, l.Nodup ∧ l.toFinset = S ∧
      (∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j) ∧
      (∀ i : ℕ, i ≤ l.length → min 0 l.sum ≤ (l.take i).sum) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : 1 < S.card
    · obtain ⟨x,hx,hsgn,hne⟩ := matching_step h0 ht hn
      have hsum : (∑ z ∈ S.erase x, z) ≠ 0 := by
        rw [sum_erase_eq_sub (f := fun z => z) hx]
        exact sub_ne_zero.mpr hne.symm
      obtain ⟨l,hl,he,hp,hb⟩ := ih (S.erase x) (erase_ssubset hx)
        (fun h => h0 (mem_of_mem_erase h)) hsum
      have hx' : x ∉ l := by
        rw [← List.mem_toFinset,he]
        exact notMem_erase x S
      have H : l.sum + x = ∑ z ∈ S, z := by
        have h : (∑ z ∈ l.toFinset, z) = l.sum := by
          simpa using List.sum_toFinset (fun z => z) hl
        rw [← h,he,sum_erase_add S (fun z => z) hx]
      rcases mul_pos_iff.mp hsgn with ⟨hpos,hT⟩|⟨hneg,hT⟩
      · have hb' (i : ℕ) (hi : i ≤ l.length) : 0 < x + (l.take i).sum := by
          have := hb i hi
          omega
        refine ⟨x :: l,List.nodup_cons.mpr ⟨hx',hl⟩,?_,?_,?_⟩
        · rw [List.toFinset_cons,he,insert_erase hx]
        · rintro (_|i) (_|j) hi hj e
          · rfl
          · exact ((hb' j (by simpa using hj)).ne (by simpa using e)).elim
          · exact ((hb' i (by simpa using hi)).ne (by simpa using e.symm)).elim
          · simp only [List.take_succ_cons,List.sum_cons,add_right_inj] at e
            exact congrArg Nat.succ (hp _ _ (by simpa using hi) (by simpa using hj) e)
        · rintro (_|i) hi
          · simp
          · rw [List.take_succ_cons,List.sum_cons]
            exact (min_le_left _ _).trans (hb' i (by simpa using hi)).le
      · have hb' (i : ℕ) (hi : i ≤ l.length) : l.sum + x < (l.take i).sum := by
          have := hb i hi
          omega
        have hlen : (l ++ [x]).length = l.length + 1 := by simp
        have hlast (i : ℕ) (hi : l.length < i) :
            ((l ++ [x]).take i).sum = l.sum + x := by
          rw [List.take_of_length_le (by omega),List.sum_append,List.sum_singleton]
        refine ⟨l ++ [x],List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨hx',hl⟩),?_,?_,?_⟩
        · rw [List.toFinset_append,he]
          simp [hx]
        · intro i j hi hj e
          rcases le_or_gt i l.length with a|a <;> rcases le_or_gt j l.length with b|b
          · rw [List.take_append_of_le_length a,List.take_append_of_le_length b] at e
            exact hp i j a b e
          · rw [List.take_append_of_le_length a,hlast j b] at e
            exact ((hb' i a).ne e.symm).elim
          · rw [hlast i a,List.take_append_of_le_length b] at e
            exact ((hb' j b).ne e).elim
          · omega
        · intro i _
          apply (min_le_right _ _).trans
          rw [List.sum_append,List.sum_singleton]
          rcases le_or_gt i l.length with a|a
          · rw [List.take_append_of_le_length a]
            exact (hb' i a).le
          · rw [hlast i a]
    · have hpos : 0 < S.card := by
        obtain ⟨x,hx,_⟩ := exists_ne_zero_of_sum_ne_zero ht
        exact card_pos.mpr ⟨x,hx⟩
      obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
      have hx : x ≠ 0 := by simpa using ht
      refine ⟨[x],by simp,by simp,?_,?_⟩
      · intro i j hi hj e
        simp only [List.length_cons,List.length_nil] at hi hj
        interval_cases i <;> interval_cases j <;> simp_all
      · intro i hi
        simp only [List.length_cons,List.length_nil] at hi
        interval_cases i <;> simp

theorem path_down {p : ℕ} [Fact p.Prime] {U : Finset ℤ} (hb : ∀ V ⊆ U, ((∑ v ∈ V, v : ℤ) : ZMod p) = 0 → ∑ v ∈ V, v = 0)
    {l : List ℤ} (hl : l.Nodup) (he : l.toFinset ⊆ U)
    (hpath : ∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j)
    {d : ZMod p} (hd : d ≠ 0) :
    let L := l.map (fun x : ℤ => (x : ZMod p) / d)
    ∀ i j : ℕ, i ≤ L.length → j ≤ L.length → (L.take i).sum = (L.take j).sum → i = j := by
  dsimp only
  let g (x : ℤ) := (x : ZMod p) / d
  have cast (L : List ℤ) : (L.map g).sum = (L.sum : ZMod p) / d := by
    induction L with
    | nil => simp
    | cons a t ih => simp [ih,g,add_div]
  have H (i j : ℕ) (hij : i ≤ j) (hj : j ≤ l.length)
      (heq : ((l.take i).sum : ZMod p) = ((l.take j).sum : ZMod p)) : i = j := by
    let L := (l.take j).drop i
    have hu : L.Sublist l := (List.drop_sublist ..).trans (List.take_sublist ..)
    have hsum : (l.take i).sum + L.sum = (l.take j).sum := by
      have hh := List.sum_take_add_sum_drop (l.take j) i
      rw [List.take_take,min_eq_left hij] at hh
      exact hh
    have hv : L.toFinset ⊆ U := by
      intro a ha
      exact he (List.mem_toFinset.mpr (hu.subset (List.mem_toFinset.mp ha)))
    have hlt := hb L.toFinset hv
    rw [List.sum_toFinset (fun z => z) (hl.sublist hu)] at hlt
    change (((List.map id L).sum : ℤ) : ZMod p) = 0 → (List.map id L).sum = 0 at hlt
    rw [List.map_id] at hlt
    have hzero : (L.sum : ZMod p) = 0 := by
      rw [← hsum,Int.cast_add] at heq
      exact add_left_cancel ((heq.symm).trans (add_zero _).symm)
    have hL := hlt hzero
    rw [hL,add_zero] at hsum
    exact hpath i j (hij.trans hj) hj hsum
  intro i j hi hj e
  rw [List.length_map] at hi hj
  change ((l.map g).take i).sum = ((l.map g).take j).sum at e
  rw [← List.map_take,← List.map_take,cast,cast,div_left_inj' hd] at e
  rcases le_total i j with hij|hji
  · exact H i j hij hj e
  · exact (H j i hji hi e.symm).symm

/-- Pull an ordering down along any scaled lift preserving zero subsets. -/
theorem path_of_lift {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (h0 : 0 ∉ A) (hz : (∑ a ∈ A, a) ≠ 0)
    {d : ZMod p} (hd : d ≠ 0) (f : ZMod p → ℤ)
    (hf : ∀ a ∈ A, (f a : ZMod p) = d*a)
    (hzero : ∀ B ⊆ A, ((∑ b ∈ B, f b : ℤ) : ZMod p) = 0 → ∑ b ∈ B, f b = 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧
      ∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j := by
  let g (x : ℤ) : ZMod p := x / d
  have inv (a : ZMod p) (ha : a ∈ A) : g (f a) = a := by
    unfold g
    rw [hf a ha,mul_comm,mul_div_cancel_right₀ _ hd]
  have hinj : Set.InjOn f A := by
    intro a ha b hb' he
    exact (inv a ha).symm.trans ((congrArg g he).trans (inv b hb'))
  let U := A.image f
  have hu0 : 0 ∉ U := by
    intro hz'
    obtain ⟨a,ha,he⟩ := mem_image.mp hz'
    have hh := inv a ha
    rw [he] at hh
    exact h0 (by simpa [← hh,g] using ha)
  have ht : (∑ z ∈ U, z) ≠ 0 := by
    unfold U
    rw [sum_image hinj]
    intro h
    have e : ((∑ a ∈ A, f a : ℤ) : ZMod p) = 0 := by rw [h,Int.cast_zero]
    rw [Int.cast_sum,Finset.sum_congr rfl hf,← Finset.mul_sum A (fun x => x)] at e
    exact mul_ne_zero hd hz e
  have hdown : ∀ W ⊆ U, ((∑ w ∈ W, w : ℤ) : ZMod p) = 0 → ∑ w ∈ W, w = 0 := by
    intro W hW
    obtain ⟨B,hB,rfl⟩ := subset_image_iff.mp hW
    rw [sum_image (hinj.mono hB)]
    exact hzero B hB
  obtain ⟨l,hl,he,hpath,_⟩ := integer_bounded hu0 ht
  have he' : (l.map g).toFinset = A := by
    have hmap : (l.map g).toFinset = l.toFinset.image g := by
      ext; simp
    rw [hmap,he]
    unfold U
    rw [image_image]
    exact (image_congr (g := id) inv).trans image_id
  have hn' : (l.map g).Nodup := by
    refine List.Nodup.map_on ?_ hl
    intro i hi j hj hh'
    have hi' : i ∈ U := he ▸ List.mem_toFinset.mpr hi
    have hj' : j ∈ U := he ▸ List.mem_toFinset.mpr hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi'
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hj'
    rw [inv a ha,inv b hb'] at hh'
    exact congrArg f hh'
  exact ⟨l.map g,hn',he',path_down hdown hl he.subset hpath hd⟩

private theorem incidence {p : ℕ} {A B : Finset (ZMod p)} (hB : B ⊆ A)
    (f : ZMod p → ℤ) (v : ↥A → ℤ) (hv : ∀ i : ↥A, f i = v i) :
    (fun i : ↥A => if i.val ∈ B then (1 : ℤ) else 0) ⬝ᵥ v = ∑ b ∈ B, f b := by
  calc
    _ = ∑ i : ↥A, (if i.val ∈ B then f i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [ite_mul,hv]
    _ = ∑ a ∈ A, if a ∈ B then f a else 0 := sum_finset_coe (fun a => if a ∈ B then f a else 0) A
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hB]

/-- Starting with the identity, replace a row whenever this preserves
nonsingularity and adds another row satisfying the predicate. -/
theorem max_rows {ι : Type} [Fintype ι] [DecidableEq ι] (P : (ι → ℤ) → Prop) :
    ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧
      (∀ i, P (M i) ∨ ∀ j, M i j = if i = j then 1 else 0) ∧
      ∀ i, ¬ P (M i) → ∀ w, P w → (M.updateRow i w).det = 0 := by
  classical
  let bad (M : Matrix ι ι ℤ) := Finset.univ.filter (fun i => ¬ P (M i))
  have mem_bad (M : Matrix ι ι ℤ) (i : ι) : i ∈ bad M ↔ ¬ P (M i) := by
    simp [bad]
  let valid (M : Matrix ι ι ℤ) :=
    M.det ≠ 0 ∧ ∀ i, P (M i) ∨ ∀ j, M i j = if i = j then 1 else 0
  have H (M : Matrix ι ι ℤ) (hM : valid M) :
      ∃ N : Matrix ι ι ℤ, valid N ∧
        ∀ i, ¬ P (N i) → ∀ w, P w → (N.updateRow i w).det = 0 := by
    induction hn : (bad M).card using Nat.strong_induction_on generalizing M with
    | h n ih =>
      by_cases done : ∀ i, ¬ P (M i) → ∀ w, P w → (M.updateRow i w).det = 0
      · exact ⟨M,hM,done⟩
      push Not at done
      obtain ⟨i,hi,w,hw,hdet⟩ := done
      let U := M.updateRow i w
      have hui : P (U i) := by simpa only [U,Matrix.updateRow_self] using hw
      have hu (j : ι) (hji : j ≠ i) : U j = M j := Matrix.updateRow_ne hji
      have hv : valid U := by
        refine ⟨hdet,fun j => ?_⟩
        by_cases hji : j = i
        · exact .inl (hji.symm ▸ hui)
        · rw [hu j hji]
          exact hM.2 j
      have hsub : bad U ⊆ bad M := by
        intro j hj
        rw [mem_bad] at hj ⊢
        have hji : j ≠ i := fun e => hj (e.symm ▸ hui)
        rwa [hu j hji] at hj
      have hlt : (bad U).card < n := by
        rw [← hn]
        exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
          ⟨i,(mem_bad M i).mpr hi,fun h => (mem_bad U i).mp h hui⟩)
      exact ih _ hlt U hv rfl
  have hone : valid 1 :=
    ⟨by rw [Matrix.det_one]; exact one_ne_zero,fun _ => .inr (fun _ => Matrix.one_apply)⟩
  obtain ⟨M,hM,hmax⟩ := H 1 hone
  exact ⟨M,hM.1,hM.2,hmax⟩

/-- Simultaneously lift every binary equation using the adjugate. -/
theorem matrix_lift {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℤ) :
    ∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧ (∀ i, ∀ j, M i j = 0 ∨ M i j = 1) ∧
      ∃ v : ι → ℤ, (∀ j, (v j : ZMod p) = (M.det : ZMod p) * z j) ∧
      ∀ w, (∀ j, w j = 0 ∨ w j = 1) → ((w ⬝ᵥ z : ℤ) : ZMod p) = 0 → w ⬝ᵥ v = 0 := by
  classical
  let P (w : ι → ℤ) := (∀ j, w j = 0 ∨ w j = 1) ∧ ((w ⬝ᵥ z : ℤ) : ZMod p) = 0
  obtain ⟨M,hd,hr,hm⟩ := max_rows P
  let b (i : ι) := if P (M i) then (0 : ℤ) else (M *ᵥ z) i
  refine ⟨M,hd,?_,M.adjugate *ᵥ b,?_,?_⟩
  · intro i
    rcases hr i with hi|hi
    · exact hi.1
    intro j
    rw [hi]
    split <;> simp
  · have hb (i : ι) : (b i : ZMod p) = ((M *ᵥ z) i : ZMod p) := by
      unfold b
      split
      · next h => rw [Int.cast_zero]; exact h.2.symm
      · rfl
    intro j
    have e : M.adjugate *ᵥ (M *ᵥ z) = M.det • z := by
      rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
    calc
      _ = ((M.adjugate *ᵥ (M *ᵥ z)) j : ZMod p) := by
        change ((∑ i, M.adjugate j i * b i : ℤ) : ZMod p) =
          ((∑ i, M.adjugate j i * (M *ᵥ z) i : ℤ) : ZMod p)
        simp only [Int.cast_sum, Int.cast_mul, hb]
      _ = _ := by rw [e]; simp
  · intro w hw he
    rw [dotProduct_mulVec]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : P (M i)
    · simp [b,h]
    have hdet := hm i h w ⟨hw,he⟩
    rw [← cramer_transpose_apply,cramer_eq_adjugate_mulVec,
        ← adjugate_transpose,mulVec_transpose] at hdet
    rw [hdet,zero_mul]

private theorem unit_entry_det_real {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (hx : ∀ i j, X i j ^ 2 ≤ 1) : X.det ^ 2 ≤ (n : ℝ) ^ n := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) :=
    ⟨by rw [finrank_euclideanSpace,Fintype.card_fin]⟩
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j => WithLp.toLp 2 (fun i => X i j)
  have he : b.toBasis.toMatrix v = X := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp [b, v]
  have hv := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [b.toBasis.orientation.volumeForm_robust' b,Module.Basis.det_apply,he] at hv
  have hn (j : Fin n) : ‖v j‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        rw [Real.norm_eq_abs,sq_abs]
        exact hx i j
      _ = _ := by simp
  calc
    X.det ^ 2 = |X.det| ^ 2 := (sq_abs _).symm
    _ ≤ (∏ j, ‖v j‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    _ = ∏ j, ‖v j‖ ^ 2 := (prod_pow ..).symm
    _ ≤ ∏ _j : Fin n, (n : ℝ) := prod_le_prod
      (fun _ _ => sq_nonneg _) (fun j _ => hn j)
    _ = _ := by simp

theorem unit_entry_det_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ) (hb : ∀ i j, M i j ^ 2 ≤ 1) :
    M.det.natAbs ^ 2 ≤ Fintype.card ι ^ Fintype.card ι := by
  let e := (Fintype.equivFin ι).symm
  let X : Matrix ι ι ℝ := M.map (fun x : ℤ => (x : ℝ))
  have h := unit_entry_det_real (X.submatrix e e) (by
    intro i j
    change (M (e i) (e j) : ℝ) ^ 2 ≤ 1
    exact_mod_cast hb (e i) (e j))
  rw [det_submatrix_equiv_self] at h
  unfold X at h
  rw [← Int.cast_det] at h
  have h' : M.det ^ 2 ≤ (Fintype.card ι : ℤ) ^ Fintype.card ι := by
    exact_mod_cast h
  rw [← sq_abs,← Int.natCast_natAbs] at h'
  exact_mod_cast h'

theorem binary_det_bound_strong {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (2 ^ Fintype.card ι * M.det.natAbs) ^ 2 ≤
      (Fintype.card ι + 1) ^ (Fintype.card ι + 1) := by
  let B : Matrix Unit ι ℤ := Matrix.of fun _ _ => 1
  let C : Matrix ι Unit ℤ := Matrix.of fun _ _ => 1
  let D := C * B - (2 : ℤ) • M
  let X : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℤ := Matrix.fromBlocks 1 B C D
  have hd : X.det = (-2 : ℤ) ^ Fintype.card ι * M.det := by
    unfold X D
    rw [det_fromBlocks_one₁₁,sub_right_comm, sub_self, zero_sub,← neg_smul,det_smul]
  have hx : ∀ i j, X i j ^ 2 ≤ 1 := by
    rintro (⟨⟩|i) (⟨⟩|j)
    · simp [X]
    · simp [X,B]
    · simp [X,C]
    · change ((C * B) i j - 2 * M i j) ^ 2 ≤ 1
      rcases hb i j with h|h <;> norm_num [B,C,Matrix.mul_apply,h]
  have h := unit_entry_det_bound X hx
  rw [hd,Int.natAbs_mul,Int.natAbs_pow,Fintype.card_sum,Fintype.card_unit,
    Nat.add_comm 1] at h
  exact h

theorem binary_det_sharp {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ)
    (hb : ∀ i j, M i j = 0 ∨ M i j = 1) :
    4 ^ Fintype.card ι * M.det.natAbs ^ 2 ≤
      (Fintype.card ι + 1) ^ (Fintype.card ι + 1) := by
  have h := binary_det_bound_strong M hb
  rw [mul_pow,pow_right_comm] at h
  exact h

theorem bad_tail {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (h0 : 0 ∉ A) (hz : (∑ a ∈ A, a) ≠ 0)
    (hb : ¬ ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧
      ∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j) :
    4 ^ A.card * p ^ 2 ≤ (A.card+1) ^ (A.card+1) := by
  let z (i : ↥A) := (i.val.val : ℤ)
  obtain ⟨M,hd,hbin,v,hv,he⟩ := matrix_lift (p := p) z
  have hp : p ∣ M.det.natAbs := by
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    by_contra hn
    let f (a : ZMod p) := if ha : a ∈ A then v ⟨a,ha⟩ else 0
    have hf (i : ↥A) : f i = v i := by simp [f,i.property]
    apply hb
    apply path_of_lift h0 hz hn f
    · intro a ha
      rw [show f a = v ⟨a,ha⟩ from hf ⟨a,ha⟩,hv]
      simp [z]
    · intro B hB hsum
      let w (i : ↥A) : ℤ := if i.val ∈ B then 1 else 0
      have hw : ∀ j, w j = 0 ∨ w j = 1 := by intro j; unfold w; split <;> simp
      have hvB : w ⬝ᵥ v = ∑ b ∈ B, f b := incidence hB f v hf
      rw [← hvB] at hsum ⊢
      apply he w hw
      have e : ((w ⬝ᵥ v : ℤ) : ZMod p) = (M.det : ZMod p) * ((w ⬝ᵥ z : ℤ) : ZMod p) := by
        simp only [dotProduct, Int.cast_sum,Int.cast_mul,hv,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      exact (mul_eq_zero.mp (e.symm.trans hsum)).resolve_left hn
  have hdet := binary_det_sharp M hbin
  rw [Fintype.card_coe] at hdet
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hp) 2)) hdet

/-- A bad set forces a nonsingular binary matrix of size one less than
    the set and with determinant divisible by the characteristic.
    The bordered Hadamard bound therefore constrains the prime. -/
theorem rank_bound {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)} (h0 : 0 ∉ A)
    (hb : ¬ ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l) :
    4 ^ (A.card - 1) * p ^ 2 ≤ A.card ^ A.card := by
  have h : 1 < A.card := by
    by_contra! h
    apply hb
    refine ⟨A.toList, A.nodup_toList, A.toList_toFinset, ?_⟩
    intro i j hi hi' hj hj' _
    rw [length_toList] at hi' hj'
    omega
  obtain ⟨x,hx,hne⟩ := exists_mem_ne h (∑ a ∈ A, a)
  have he : (A.erase x).card + 1 = A.card := by rw [card_erase_of_mem hx]; omega
  have hd := bad_tail (A := A.erase x) (fun h => h0 (mem_of_mem_erase h))
    (by rw [sum_erase_eq_sub (f := fun x => x) hx]; exact sub_ne_zero.mpr hne.symm)
  rw [he,card_erase_of_mem hx] at hd
  apply hd
  rintro ⟨l,hl,he',hp⟩
  apply hb
  refine ⟨x :: l,List.nodup_cons.mpr ⟨?_,hl⟩,?_,?_⟩
  · rw [← List.mem_toFinset,he']
    exact notMem_erase x A
  · rw [List.toFinset_cons,he',insert_erase hx]
  · rintro (_|i) (_|j) hi hi' hj hj' e <;> try omega
    simp only [List.take_succ_cons, List.sum_cons, add_right_inj] at e
    exact congrArg Nat.succ (hp i j (by simpa using hi') (by simpa using hj') e)

end Graham

namespace Graham
open Finset OMA.S_erdos_475

/-! Boundary exchanges on cyclic windows. -/

private theorem exchange_mass {α β : Type} [Fintype α] [Fintype β]
    (X : Finset α) (Y : Finset β) (E : α → Prop) [DecidablePred E]
    (g : β → Equiv.Perm α)
    (hg : ∀ b ∈ Y, ∀ x ∈ X, g b x ∈ X)
    (hu : ∀ x ∈ X, ∀ b ∈ Y, ∀ c ∈ Y, E (g b x) → E (g c x) → b = c) :
    (X.filter E).card * Y.card ≤ X.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun z : α × β => (g z.2).symm z.1)
  · rintro ⟨x,b⟩ h
    obtain ⟨hx,hb⟩ := mem_product.mp h
    exact Equiv.Perm.perm_symm_on_of_perm_on_finset (hg b hb) (mem_filter.mp hx).1
  · rintro ⟨x,b⟩ h ⟨y,c⟩ h' he
    obtain ⟨hx,hb⟩ := mem_product.mp h
    obtain ⟨hy,hc⟩ := mem_product.mp h'
    obtain ⟨hx,hEx⟩ := mem_filter.mp hx
    have hEy : E y := (mem_filter.mp hy).2
    change (g b).symm x = (g c).symm y at he
    have hz := Equiv.Perm.perm_symm_on_of_perm_on_finset (hg b hb) hx
    have heq : b = c := hu _ hz b hb c hc (by simpa using hEx)
      (by rw [he,Equiv.apply_symm_apply]; exact hEy)
    subst c
    exact Prod.ext ((g b).symm.injective he) rfl

private theorem exchange_count {α β : Type} [Fintype α] [Fintype β]
    (E : α → β → Prop) [∀ f i, Decidable (E f i)] :
    (∑ f : α, (univ.filter (E f)).card) =
      ∑ i : β, (univ.filter (fun f => E f i)).card := by
  calc
    _ = ∑ f : α, ∑ i : β, if E f i then 1 else 0 := by simp [sum_boole]
    _ = _ := by rw [sum_comm]; simp [sum_boole]

private theorem exchange_impossible {α β : Type} [Fintype α] [Nonempty α] [Fintype β]
    (E F : α → β → Prop) [∀ f i, Decidable (E f i)] [∀ f i, Decidable (F f i)]
    (v w : ℕ) (hvw : Fintype.card β * (w + 1) < 2 * w * v)
    (he : ∀ i, (univ.filter (fun f => E f i)).card * v ≤ Fintype.card α)
    (hf : ∀ i, (univ.filter (fun f => F f i)).card * w ≤
      (univ.filter (fun f => E f i)).card)
    (h : ∀ f, 2 ≤ (univ.filter (E f)).card + (univ.filter (F f)).card) : False := by
  have hlo : Fintype.card α * 2 ≤ (∑ i, (univ.filter (fun f => E f i)).card) +
      (∑ i, (univ.filter (fun f => F f i)).card) := by
    rw [← exchange_count E, ← exchange_count F, ← sum_add_distrib]
    simpa using sum_le_sum (s := univ) (fun f _ => h f)
  have hhi (i : β) : ((univ.filter (fun f => E f i)).card +
      (univ.filter (fun f => F f i)).card) * w * v ≤ Fintype.card α * (w+1) := by
    calc
      _ ≤ ((univ.filter (fun f => E f i)).card * w +
           (univ.filter (fun f => E f i)).card) * v :=
        Nat.mul_le_mul_right v (by rw [add_mul]; exact Nat.add_le_add_left (hf i) _)
      _ = ((univ.filter (fun f => E f i)).card * v) * (w+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (he i)
  apply (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hvw (show 0 < Fintype.card α from Fintype.card_pos)))
  rw [← sum_add_distrib] at hlo
  calc
    _ = Fintype.card α * 2 * w * v := by ring
    _ ≤ _ := Nat.mul_le_mul_right v (Nat.mul_le_mul_right w hlo)
    _ = _ := by rw [sum_mul, sum_mul]
    _ ≤ ∑ _ : β, Fintype.card α * (w+1) := sum_le_sum fun i _ => hhi i
    _ = _ := by simp; ring

variable {p n k : ℕ} [NeZero n] {A : Finset (ZMod p)}

omit [NeZero n] in
private theorem exchange_indices (hkn : k ≤ n) (i : ZMod n) :
    Set.InjOn (fun a : ℕ => i + (a : ZMod n)) (range k) := by
  intro a ha b hb he
  have hev := congrArg ZMod.val (add_left_cancel he)
  rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp ha) hkn),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hb) hkn)] at hev

private theorem exchange_arc_mem (hkn : k ≤ n) (i z : ZMod n) :
    z ∈ (range k).image (fun a : ℕ => i + (a : ZMod n)) ↔ (z-i).val < k := by
  constructor
  · intro hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp ha) hkn)]
    exact mem_range.mp ha
  · intro h
    exact mem_image.mpr ⟨_,mem_range.mpr h,by rw [ZMod.natCast_zmod_val,add_sub_cancel]⟩

omit [NeZero n] in
private theorem exchange_arc_card (hkn : k ≤ n) (i : ZMod n) :
    ((range k).image (fun a : ℕ => i + (a : ZMod n))).card = k := by
  rw [card_image_of_injOn (exchange_indices hkn i),card_range]

private theorem exchange_disjoint {m : ℕ} (hkm : k + m ≤ n) (hm : 0 < m) (i : ZMod n) :
    Disjoint ((range k).image (fun a : ℕ => i + (a : ZMod n)))
      ((range m).image (fun a : ℕ => (i + k) + (a : ZMod n))) := by
  rw [disjoint_left]
  intro z hz hz'
  rw [exchange_arc_mem (by omega)] at hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz'
  rw [mem_range] at ha
  rw [add_assoc, ← Nat.cast_add, add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)] at hz
  omega

private theorem exchange_boundary (W : ZMod n → Finset (ZMod n))
    (hW : ∀ i z, z ∈ W i ↔ (z-i).val < k) (hk : 2 ≤ k) (hkn : k < n)
    (i : ZMod n) :
    i + k - 1 ∈ W i ∧ i + k ∉ W i ∧ i + k ∈ W (i + k) ∧
    ∀ j, j ≠ i → j ≠ i + k → (i + k - 1 ∈ W j ↔ i + k ∈ W j) := by
  have : Fact (1 < n) := ⟨by omega⟩
  have h1 := ZMod.val_one n
  have hkv := ZMod.val_natCast_of_lt hkn
  refine ⟨?_,?_,?_,?_⟩
  · rw [hW, sub_right_comm, add_sub_cancel_left, ZMod.val_sub (by omega), hkv, h1]
    omega
  · rw [hW, add_sub_cancel_left, hkv]
    omega
  · rw [hW, sub_self, ZMod.val_zero]
    omega
  · intro j hji hjr
    have hz : (i + k - j).val ≠ 0 := by
      intro h
      exact hjr (sub_eq_zero.mp (ZMod.val_injective n (h.trans ZMod.val_zero.symm))).symm
    have hne : (i + k - j).val ≠ k := by
      intro h
      have hh := ZMod.val_injective n (h.trans hkv.symm)
      exact hji (by rwa [sub_eq_iff_eq_add', add_left_inj, eq_comm] at hh)
    rw [hW,hW,sub_right_comm,ZMod.val_sub (by omega),h1]
    omega

private theorem exchange_sum {α : Type} [DecidableEq α] (f : α → ZMod p)
    {W : Finset α} {l b : α} (hl : l ∈ W) (hb : b ∉ W.erase l) :
    ∑ z ∈ W, f (Equiv.swap l b z) = (∑ z ∈ W.erase l, f z) + f b := by
  rw [← sum_erase_add _ _ hl, Equiv.swap_apply_left]
  congr 1
  apply sum_congr rfl
  intro z hz
  rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hz).1 (by rintro rfl; exact hb hz)]

private theorem exchange_invariant {α : Type} [DecidableEq α] (f : α → ZMod p)
    {W : Finset α} {l b : α} (h : l ∈ W ↔ b ∈ W) :
    ∑ z ∈ W, f (Equiv.swap l b z) = ∑ z ∈ W, f z := by
  by_cases hl : l ∈ W
  · apply Equiv.Perm.sum_comp
    intro z hz
    by_cases hzl : z = l
    · exact hzl.symm ▸ hl
    by_cases hzb : z = b
    · exact hzb.symm ▸ h.mp hl
    exact (hz (Equiv.swap_apply_of_ne_of_ne hzl hzb)).elim
  · apply sum_congr rfl
    intro z hz
    rw [Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hl hz)
      (by rintro rfl; exact hl (h.mpr hz))]

private theorem exchange_swap {α β : Type} [DecidableEq α] (l b : α) :
    Function.Involutive (fun f : α ≃ β => (Equiv.swap l b).trans f) := by
  intro f
  ext z
  simp

private theorem exchange_exterior {α : Type} [Fintype α] [DecidableEq α]
    {W : Finset α} {l : α} (hl : l ∈ W) :
    (univ.filter (fun f : α ≃ ↥A => ∑ z ∈ W, (f z).val = 0)).card *
      (Fintype.card α - W.card + 1) ≤ Fintype.card (α ≃ ↥A) := by
  let g (b : α) := (exchange_swap (β := ↥A) l b).toPerm _
  have hg (b : α) (_ : b ∈ (W.erase l)ᶜ) (f : α ≃ ↥A) (_ : f ∈ univ) :
      g b f ∈ univ := mem_univ _
  have he (f : α ≃ ↥A) (_ : f ∈ univ) (b : α) (hb : b ∈ (W.erase l)ᶜ)
      (c : α) (hc : c ∈ (W.erase l)ᶜ) (h₁ : ∑ z ∈ W, (g b f z).val = 0)
      (h₂ : ∑ z ∈ W, (g c f z).val = 0) : b = c := by
    change ∑ z ∈ W, (f (Equiv.swap l b z)).val = 0 at h₁
    change ∑ z ∈ W, (f (Equiv.swap l c z)).val = 0 at h₂
    rw [exchange_sum (fun z => (f z).val) hl (mem_compl.mp hb)] at h₁
    rw [exchange_sum (fun z => (f z).val) hl (mem_compl.mp hc)] at h₂
    exact f.injective (Subtype.ext (add_left_cancel (h₁.trans h₂.symm)))
  have ht := exchange_mass _ _ (fun f : α ≃ ↥A => ∑ z ∈ W, (f z).val = 0) g hg he
  rw [card_univ, card_compl, card_erase_of_mem hl] at ht
  have hw := card_pos.mpr ⟨l,hl⟩
  have hu := card_le_univ W
  rwa [show Fintype.card α - W.card + 1 = Fintype.card α - (W.card - 1) by omega]

private theorem exchange_interior {α : Type} [Fintype α] [DecidableEq α]
    {W V : Finset α} {l r : α} (hl : l ∈ W) (hd : Disjoint W V) :
    (univ.filter (fun f : α ≃ ↥A =>
      (∑ z ∈ W, (f z).val) = 0 ∧ (∑ z ∈ V.erase r, (f z).val) + (f l).val = 0)).card *
      W.card ≤ (univ.filter (fun f : α ≃ ↥A => ∑ z ∈ W, (f z).val = 0)).card := by
  let X := univ.filter (fun f : α ≃ ↥A => ∑ z ∈ W, (f z).val = 0)
  let g (b : α) := (exchange_swap (β := ↥A) l b).toPerm _
  have hg (b : α) (hb : b ∈ W) (f : α ≃ ↥A) (hf : f ∈ X) : g b f ∈ X := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change ∑ z ∈ W, (f (Equiv.swap l b z)).val = 0
    rw [exchange_invariant (fun z => (f z).val) (iff_of_true hl hb)]
    exact (mem_filter.mp hf).2
  have he (f : α ≃ ↥A) (b : α) (hb : b ∈ W) :
      (∑ z ∈ V.erase r, (g b f z).val) + (g b f l).val =
        (∑ z ∈ V.erase r, (f z).val) + (f b).val := by
    change (∑ z ∈ V.erase r, (f (Equiv.swap l b z)).val) +
      (f (Equiv.swap l b l)).val = _
    have hex (a : α) (ha : a ∈ W) : a ∉ V.erase r := by
      exact fun ha' => disjoint_left.mp hd ha (mem_erase.mp ha').2
    rw [exchange_invariant (fun z => (f z).val) (iff_of_false (hex l hl) (hex b hb)),
      Equiv.swap_apply_left]
  rw [← filter_filter]
  apply exchange_mass _ _ _ g hg
  intro f _ b hb c hc h₁ h₂
  rw [he f b hb] at h₁
  rw [he f c hc] at h₂
  exact f.injective (Subtype.ext (add_left_cancel (h₁.trans h₂.symm)))

private theorem exchange_sole {α : Type} [Fintype α] [DecidableEq α]
    (W : α → Finset α) (f : α ≃ ↥A)
    (hbad : ∀ g : α ≃ ↥A, ∃ i, (∑ z ∈ W i, (g z).val) = 0)
    {i l r : α} (hl : l ∈ W i) (hr : r ∉ W i) (hr' : r ∈ W r)
    (hd : Disjoint (W i) (W r))
    (hskip : ∀ j, j ≠ i → j ≠ r → (l ∈ W j ↔ r ∈ W j))
    (hi : ∑ z ∈ W i, (f z).val = 0)
    (hu : ∀ j, (∑ z ∈ W j, (f z).val) = 0 → j = i) :
    (∑ z ∈ (W r).erase r, (f z).val) + (f l).val = 0 := by
  obtain ⟨j,hj⟩ := hbad ((Equiv.swap l r).trans f)
  change ∑ z ∈ W j, (f (Equiv.swap l r z)).val = 0 at hj
  by_cases hji : j = i
  · subst j
    rw [exchange_sum (fun z => (f z).val) hl (fun h => hr (mem_erase.mp h).2)] at hj
    rw [← sum_erase_add _ _ hl] at hi
    have hrl : r = l := f.injective (Subtype.ext (add_left_cancel (hj.trans hi.symm)))
    exact (hr (hrl.symm ▸ hl)).elim
  by_cases hjr : j = r
  · subst j
    rw [Equiv.swap_comm, exchange_sum (fun z => (f z).val) hr'
      (fun h => disjoint_left.mp hd hl (mem_erase.mp h).2)] at hj
    exact hj
  rw [exchange_invariant (fun z => (f z).val) (hskip j hji hjr)] at hj
  exact (hji (hu j hj)).elim

private theorem exchange_partition {α : Type} [Fintype α] [DecidableEq α]
    {W V : Finset α} (hd : Disjoint W V)
    (hc : W.card + V.card = Fintype.card α)
    (f : α → ZMod p) (hz : ∑ a, f a = 0) (hw : ∑ a ∈ W, f a = 0) :
    ∑ a ∈ V, f a = 0 := by
  rw [← eq_univ_of_card (W ∪ V) ((card_union_of_disjoint hd).trans hc), sum_union hd,hw,
    zero_add] at hz
  exact hz

private theorem exchange_total (f : ZMod n ≃ ↥A) (hz : ∑ a ∈ A, a = 0) :
    ∑ a, (f a).val = 0 := by
  rw [Fintype.sum_equiv f _ (fun x => x.val) (by intro; rfl)]
  rwa [sum_subtype A (fun x => Iff.rfl) (fun x => x)] at hz

private theorem exchange_window_avoid (hA : A.card = n) (hz : ∑ a ∈ A, a = 0)
    (hk : 2 ≤ k) (hkn : 2*k ≤ n)
    (W : ZMod n → Finset (ZMod n))
    (hW : ∀ i z, z ∈ W i ↔ (z-i).val < k)
    (hc : ∀ i, (W i).card = k)
    (hd : ∀ i, Disjoint (W i) (W (i+k)))
    (hbad : ∀ f : ZMod n ≃ ↥A, ∃ i, (∑ z ∈ W i, (f z).val) = 0) : False := by
  have : Nonempty (ZMod n ≃ ↥A) := ⟨Fintype.equivOfCardEq (by
    rw [ZMod.card, Fintype.card_coe,hA])⟩
  let E (f : ZMod n ≃ ↥A) (i : ZMod n) := (∑ z ∈ W i, (f z).val) = 0
  let F (f : ZMod n ≃ ↥A) (i : ZMod n) := E f i ∧ 2*k < n ∧
    (∑ z ∈ (W (i+k)).erase (i+k), (f z).val) + (f (i+k-1)).val = 0
  let w := if 2*k < n then k else k+1
  have hvw : Fintype.card (ZMod n) * (w+1) < 2*w*(n-k+1) := by
    rw [ZMod.card]
    have h' : (n-k) + k = n := by omega
    dsimp [w]
    split
    · nlinarith [mul_pos (show (0:ℤ) < k-1 by omega) (show (0:ℤ) < n-k-k by omega)]
    · nlinarith [congrArg (fun x => x * k) h', show n = 2*k by omega]
  have hb (i : ZMod n) := exchange_boundary W hW hk (by omega) i
  apply exchange_impossible E F _ _ hvw
  · intro i
    have hh := exchange_exterior (A := A) (hb i).1
    rw [hc,ZMod.card] at hh
    exact hh
  · intro i
    by_cases h : 2*k < n
    · have hh := exchange_interior (A := A) (r := i+k) (hb i).1 (hd i)
      rw [hc] at hh
      simpa only [F,E,h,true_and,w,if_true] using hh
    · simp [F, h]
  · intro f
    obtain ⟨i,hi⟩ := hbad f
    have hi' : i ∈ univ.filter (E f) := mem_filter.mpr ⟨mem_univ _,hi⟩
    by_cases h : 2 ≤ (univ.filter (E f)).card
    · exact le_trans h (Nat.le_add_right _ _)
    have hu (j : ZMod n) (hj : (∑ z ∈ W j, (f z).val) = 0) : j = i :=
      card_le_one.mp (by omega : (univ.filter (E f)).card ≤ 1) j
        (mem_filter.mpr ⟨mem_univ _,hj⟩) i hi'
    obtain ⟨hl,hr,hr',hskip⟩ := hb i
    have hk' : 2*k < n := by
      by_contra! hge
      have hzero := exchange_partition (hd i) (by rw [hc,hc,ZMod.card]; omega)
        (fun z => (f z).val) (exchange_total f hz) hi
      have he := hu (i+k) hzero
      exact hr (by rw [he] at hr' ⊢; exact hr')
    have hfi : i ∈ univ.filter (F f) :=
      mem_filter.mpr ⟨mem_univ _,hi,hk',exchange_sole W f hbad hl hr hr' (hd i) hskip hi hu⟩
    have he := card_pos.mpr ⟨i,hi'⟩
    have hf := card_pos.mpr ⟨i,hfi⟩
    omega

omit [NeZero n] in
private theorem exchange_bad_arc (hA : A.card = n) (hbad : ¬(∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L))
    (f : ZMod n ≃ ↥A) :
    ∃ (i : ZMod n) (m : ℕ), 0 < m ∧ m < n ∧
      ∑ z ∈ (range m).image (fun a : ℕ => i + (a : ZMod n)), (f z).val = 0 := by
  by_contra hno
  let g (j : ℕ) := (f j).val
  let l := (List.range n).map g
  have hn : l.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro x hx y hy he
    have hev := congrArg ZMod.val (f.injective (Subtype.ext he))
    rwa [ZMod.val_natCast_of_lt (List.mem_range.mp hx),
      ZMod.val_natCast_of_lt (List.mem_range.mp hy)] at hev
  have hl : l.length = n := by simp [l]
  have hset : l.toFinset = A := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact (f j).property
    · rw [List.toFinset_card_of_nodup hn,hl,hA]
  have hp (i : ℕ) (hi : i ≤ n) : (l.take i).sum = ∑ z ∈ range i, g z := by
    dsimp only [l]
    rw [← List.map_take,List.take_range,min_eq_left hi,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have hne (i j : ℕ) (hi : 1 ≤ i) (hj : j ≤ n) (hij : i < j)
      (he : (l.take i).sum = (l.take j).sum) : False := by
    apply hno
    refine ⟨(i : ZMod n),j-i,by omega,by omega,?_⟩
    rw [sum_image (exchange_indices (by omega) _)]
    rw [hp i (by omega),hp j hj, show j = i + (j-i) by omega, sum_range_add] at he
    have hz : ∑ z ∈ range (j-i), g (i+z) = 0 := by
      exact add_left_cancel (he.symm.trans (add_zero _).symm)
    simpa only [g,Nat.cast_add] using hz
  apply hbad
  refine ⟨l,hn,hset,?_⟩
  intro i j hi hi' hj hj' he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hne _ _ hi (by omega) hij he).elim
  · exact hij
  · exact (hne _ _ hj (by omega) hij he.symm).elim

private theorem exchange_zero_arc_size (hz : ∑ a ∈ A, a = 0)
    (f : ZMod n ≃ ↥A) (i : ZMod n)
    (hmn : k < n)
    (he : ∑ z ∈ (range k).image (fun a : ℕ => i + (a : ZMod n)), (f z).val = 0) :
    ∃ B ⊆ A, ∑ b ∈ B,b = 0 ∧ B.card = min k (n-k) := by
  let W := (range k).image (fun a : ℕ => i + (a : ZMod n))
  let V := (range (n-k)).image (fun a : ℕ => (i+k) + (a : ZMod n))
  have hw : W.card = k := exchange_arc_card hmn.le i
  have hv : V.card = n-k := exchange_arc_card (n:=n) (k:=n-k) (by omega) (i+k)
  have ex (X : Finset (ZMod n)) (hx : X.card = min k (n-k))
      (hs : ∑ z ∈ X, (f z).val = 0) : ∃ B ⊆ A, ∑ b ∈ B,b = 0 ∧ B.card = min k (n-k) := by
    have hinj : Function.Injective (fun z => (f z).val) :=
      fun x y h => f.injective (Subtype.ext h)
    refine ⟨X.image (fun z => (f z).val),?_,?_,?_⟩
    · intro b hb
      obtain ⟨z,_,rfl⟩ := mem_image.mp hb
      exact (f z).property
    · rw [sum_image hinj.injOn]; exact hs
    · rw [card_image_of_injective _ hinj,hx]
  by_cases h : k ≤ n-k
  · exact ex W (by omega) he
  have hd : Disjoint W V := exchange_disjoint (k:=k) (m:=n-k) (by omega) (by omega) i
  exact ex V (by omega) (exchange_partition hd (by rw [hw,hv,ZMod.card]; omega)
    _ (exchange_total f hz) he)

private theorem exchange_witness (hA : A.card = n) (h0 : 0 ∉ A)
    (hz : ∑ a ∈ A, a = 0) (hbad : ¬(∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L)) (f : ZMod n ≃ ↥A) :
    ∃ B ⊆ A, (∑ b ∈ B,b) = 0 ∧ 2 ≤ B.card ∧ 2*B.card ≤ n ∧
      ∃ i : ZMod n, ∑ z ∈ (range B.card).image (fun a : ℕ => i + (a : ZMod n)),
        (f z).val = 0 := by
  obtain ⟨i,m,hm,hmn,he⟩ := exchange_bad_arc hA hbad f
  obtain ⟨B,hB,hzB,heB⟩ := exchange_zero_arc_size hz f i hmn he
  refine ⟨B,hB,hzB,?_,by omega,?_⟩
  · by_contra! h
    obtain ⟨b,hb⟩ := card_eq_one.mp (show B.card = 1 by omega)
    rw [hb,sum_singleton] at hzB
    exact h0 (hB (by rw [hb,hzB]; exact mem_singleton_self _))
  · rw [heB]
    by_cases h : m ≤ n-m
    · rw [min_eq_left h]; exact ⟨i,he⟩
    rw [min_eq_right (by omega)]
    refine ⟨i+m,exchange_partition (exchange_disjoint (k:=m) (m:=n-m)
      (by omega) (by omega) i) ?_ (fun z => (f z).val) (exchange_total f hz) he⟩
    rw [exchange_arc_card hmn.le, exchange_arc_card (Nat.sub_le n m), ZMod.card]
    omega

/-- A zero-sum counterexample has two nonempty zero-sum subsets of distinct sizes,
both at most half the size of the whole set. -/
theorem two_zero_sizes (h0 : 0 ∉ A) (hz : ∑ a ∈ A, a = 0) (hbad : ¬(∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L)) :
    ∃ B ⊆ A, ∃ C ⊆ A, (∑ b ∈ B,b) = 0 ∧ (∑ c ∈ C,c) = 0 ∧ 2 ≤ B.card ∧
      B.card < C.card ∧ 2*C.card ≤ A.card := by
  have : NeZero A.card := by
    constructor
    intro he
    apply hbad
    exact ⟨[],by simp,by simp [card_eq_zero.mp he],by
      intro i j hi hi' hj hj' h
      simp at hi'
      omega⟩
  let f : ZMod A.card ≃ ↥A := Fintype.equivOfCardEq (by rw [ZMod.card,Fintype.card_coe])
  obtain ⟨B,hB,hzB,h2B,hBn,_⟩ := exchange_witness rfl h0 hz hbad f
  by_contra hn
  let W (i : ZMod A.card) := (range B.card).image (fun a : ℕ => i + (a : ZMod A.card))
  apply exchange_window_avoid rfl hz h2B hBn W
  · exact exchange_arc_mem (by omega)
  · exact exchange_arc_card (by omega)
  · exact exchange_disjoint (by omega) (by omega)
  · intro g
    obtain ⟨C,hC,hzC,h2C,hCn,i,hi⟩ := exchange_witness rfl h0 hz hbad g
    rcases lt_trichotomy B.card C.card with h | h | h
    · exact (hn ⟨B,hB,C,hC,hzB,hzC,h2B,h,hCn⟩).elim
    · rw [← h] at hi
      exact ⟨i,hi⟩
    · exact (hn ⟨C,hC,B,hB,hzC,hzB,h2C,h,hBn⟩).elim

end Graham

/-!
Between two vertices x and z, reverse the steps on the arc and put the
new steps b and −b at its ends. The old arc vertices y, including both
endpoints, give the new interior vertices x + z + b − y. Outside the
arc, including its endpoints, the old vertices do not move.
-/
namespace Graham
open Finset OMA.S_erdos_475
variable {p : ℕ}

private theorem arc_prefix (u v : List (ZMod p)) (i : ℕ) :
    ((u ++ v).take (u.length+i)).sum = u.sum + (v.take i).sum := by
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
    List.sum_append]

private theorem arc_take_reverse (r : List (ZMod p)) (k : ℕ) :
    (r.reverse.take (r.length-k)).sum = r.sum - (r.take k).sum := by
  rw [← List.reverse_drop, List.sum_reverse, eq_sub_iff_add_eq, add_comm,
    ← List.sum_append, List.take_append_drop]

private theorem arc_perm (u r v : List (ZMod p)) (b : ZMod p) :
    ((u ++ b :: (r.reverse ++ [-b])) ++ v).Perm (b :: -b :: ((u ++ r) ++ v)) := by
  have hr : (r.reverse ++ [-b]).Perm (-b :: r) := by
    simpa only [List.reverse_cons] using List.reverse_perm (-b :: r)
  have h : (u ++ b :: (r.reverse ++ [-b])).Perm (b :: -b :: (u ++ r)) :=
    List.perm_middle.trans (List.Perm.cons b ((hr.append_left u).trans List.perm_middle))
  exact h.append_right v

private theorem arc_outside (u r v : List (ZMod p)) (b : ZMod p) :
    let l := (u ++ r) ++ v
    let w := (u ++ b :: (r.reverse ++ [-b])) ++ v
    let X := Icc 1 u.length ∪ Icc (u.length+r.length) l.length
    X.image (fun i => (l.take i).sum) ⊆
      (Icc 1 w.length).image (fun i => (w.take i).sum) := by
  dsimp only
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    refine mem_image.mpr ⟨i, mem_Icc.mpr ⟨hl,by simp; omega⟩, ?_⟩
    rw [List.append_assoc, List.append_assoc u r v,
      List.take_append_of_le_length hu, List.take_append_of_le_length hu]
  · obtain ⟨hl,hm⟩ := mem_Icc.mp hi
    rw [List.length_append, List.length_append] at hm
    refine mem_image.mpr ⟨i+2, mem_Icc.mpr ⟨by omega,by simp; omega⟩, ?_⟩
    obtain ⟨k,hk⟩ : ∃ k, i = (u ++ r).length + k :=
      ⟨i-(u.length+r.length), by rw [List.length_append]; omega⟩
    rw [show i+2 = (u ++ b :: (r.reverse ++ [-b])).length + k by
          simp only [List.length_append, List.length_cons, List.length_reverse, List.length_nil] at *
          omega,
        hk, arc_prefix, arc_prefix]
    simp only [List.sum_append, List.sum_cons, List.sum_reverse, List.sum_nil]
    abel

private theorem arc_inside (u r v : List (ZMod p)) (b : ZMod p) :
    let l := (u ++ r) ++ v
    let w := (u ++ b :: (r.reverse ++ [-b])) ++ v
    let Y := Icc u.length (u.length+r.length)
    Y.image (fun i => u.sum + (u ++ r).sum + b - (l.take i).sum) ⊆
      (Icc 1 w.length).image (fun i => (w.take i).sum) := by
  dsimp only
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  obtain ⟨k,rfl⟩ : ∃ k, i = u.length + k := ⟨i-u.length, by omega⟩
  refine mem_image.mpr ⟨u.length+(r.length-k+1),
    mem_Icc.mpr ⟨by omega, by simp; omega⟩, ?_⟩
  rw [List.take_append_of_le_length (l₁ := u ++ b :: (r.reverse ++ [-b])) (by simp; omega),
    List.take_append_of_le_length (l₁ := u ++ r) (by simp; omega), arc_prefix,
    arc_prefix, List.take_succ_cons, List.take_append_of_le_length (by simp),
    List.sum_cons, arc_take_reverse, List.sum_append]
  abel

private theorem arc_collision (u r v : List (ZMod p)) (hu : 1 ≤ u.length)
    (hr : 1 ≤ r.length) (hl : ((u ++ r) ++ v).Nodup)
    (hc : IsValidOrdering ((u ++ r) ++ v)) {b : ZMod p}
    (hne : b ≠ -b) (hb : b ∉ (u ++ r) ++ v) (hn : -b ∉ (u ++ r) ++ v)
    (hbad : ¬ (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = (insert b (insert (-b) ((u ++ r) ++ v).toFinset)) ∧ IsValidOrdering L)) :
    let l := (u ++ r) ++ v
    ∃ i ∈ Icc 1 u.length ∪ Icc (u.length+r.length) l.length,
      ∃ j ∈ Icc u.length (u.length+r.length),
        u.sum + (u ++ r).sum + b = (l.take i).sum + (l.take j).sum := by
  let l := (u ++ r) ++ v
  let w := (u ++ b :: (r.reverse ++ [-b])) ++ v
  let X := Icc 1 u.length ∪ Icc (u.length+r.length) l.length
  let Y := Icc u.length (u.length+r.length)
  let P := fun i : ℕ => (l.take i).sum
  let Q := fun j : ℕ => u.sum + (u ++ r).sum + b - P j
  have hi : X ⊆ Icc 1 l.length := by
    intro i hi
    simp only [X, l, mem_union, mem_Icc, List.length_append] at *
    omega
  have hj : Y ⊆ Icc 1 l.length := by
    intro j hj
    simp only [Y, l, mem_Icc, List.length_append] at *
    omega
  have hp : (X.image P).card = X.card := by
    apply card_image_iff.mpr
    intro i ha j hb'
    obtain ⟨ha,ha'⟩ := mem_Icc.mp (hi ha)
    obtain ⟨hb',hb''⟩ := mem_Icc.mp (hi hb')
    exact hc i j ha ha' hb' hb''
  have hq : (Y.image Q).card = Y.card := by
    apply card_image_iff.mpr
    intro i ha j hb' he
    obtain ⟨ha,ha'⟩ := mem_Icc.mp (hj ha)
    obtain ⟨hb',hb''⟩ := mem_Icc.mp (hj hb')
    exact hc i j ha ha' hb' hb'' (sub_right_inj.mp he)
  by_contra h
  have hd : Disjoint (X.image P) (Y.image Q) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,he⟩ := mem_image.mp hx'
    exact h ⟨i,hi,j,hj,sub_eq_iff_eq_add.mp he⟩
  have hcard : (Icc 1 w.length).card ≤ ((Icc 1 w.length).image (fun i => (w.take i).sum)).card := by
    have hlen : X.card + Y.card = w.length := by
      have hd' : Disjoint (Icc 1 u.length) (Icc (u.length+r.length) l.length) := by
        rw [disjoint_left]
        intro i hi hj
        have := (mem_Icc.mp hi).2
        have := (mem_Icc.mp hj).1
        omega
      unfold X Y
      rw [card_union_of_disjoint hd']
      simp only [Nat.card_Icc, w, l, List.length_append, List.length_cons, List.length_reverse,
        List.length_nil]
      omega
    have hsub : X.image P ∪ Y.image Q ⊆ (Icc 1 w.length).image (fun i => (w.take i).sum) :=
      union_subset (arc_outside u r v b) (arc_inside u r v b)
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hd, hp, hq, hlen] at hle
    simpa using hle
  have perm := arc_perm u r v b
  apply hbad
  refine ⟨w, perm.symm.nodup ?_, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons]
    exact ⟨not_or.mpr ⟨hne,hb⟩,hn,hl⟩
  · ext x
    unfold w
    simp only [List.mem_toFinset, perm.mem_iff, mem_insert, List.mem_cons]
  intro i j hi hi' hj hj'
  exact (card_image_iff.mp (le_antisymm card_image_le hcard))
    (mem_Icc.mpr ⟨hi,hi'⟩) (mem_Icc.mpr ⟨hj,hj'⟩)

/-- The failed reversal supplies a representation with one summand on
the chosen arc and the other on its complement, allowing endpoints. -/
theorem opposite_arc {l : List (ZMod p)} (hl : l.Nodup) (hc : IsValidOrdering l)
    {b : ZMod p} (hne : b ≠ -b) (hb : b ∉ l) (hn : -b ∉ l)
    (hbad : ¬ (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = (insert b (insert (-b) l.toFinset)) ∧ IsValidOrdering L)) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ l.length) :
    ∃ s ∈ Icc 1 i ∪ Icc j l.length, ∃ t ∈ Icc i j,
      (l.take i).sum + (l.take j).sum + b = (l.take s).sum + (l.take t).sum := by
  obtain ⟨u,r,v,rfl,rfl,rfl⟩ :
      ∃ (u r v : List (ZMod p)), l = (u ++ r) ++ v ∧ i = u.length ∧ j = u.length+r.length := by
    refine ⟨l.take i, (l.drop i).take (j-i), (l.drop i).drop (j-i), ?_, ?_, ?_⟩
    · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    · exact (List.length_take_of_le (by omega)).symm
    · rw [List.length_take_of_le (by omega),
        List.length_take_of_le (by rw [List.length_drop]; omega)]
      omega
  have h₁ : (((u ++ r) ++ v).take u.length).sum = u.sum := by
    rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length]
  have h₂ : (((u ++ r) ++ v).take (u.length+r.length)).sum = (u ++ r).sum := by
    rw [← List.length_append, List.take_append_of_le_length le_rfl, List.take_length]
  simp only [h₁,h₂]
  exact arc_collision u r v hi (by omega) hl hc hne hb hn hbad

/-- For distinct vertices whose difference is neither b nor −b, the
translated sum of the vertices is again a sum of two distinct vertices.
The only possible common indices of the two arcs are their endpoints. -/
theorem opposite_sum {l : List (ZMod p)} (hl : l.Nodup) (hc : IsValidOrdering l)
    {b : ZMod p} (hne : b ≠ -b) (hb : b ∉ l) (hn : -b ∉ l)
    (hbad : ¬ (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = (insert b (insert (-b) l.toFinset)) ∧ IsValidOrdering L)) :
    let V := (Icc 1 l.length).image (fun j => (l.take j).sum)
    ∀ x ∈ V, ∀ z ∈ V, x ≠ z → x ≠ z+b → z ≠ x+b →
      ∃ y ∈ V, ∃ t ∈ V, y ≠ t ∧ x+z+b = y+t := by
  intro V
  have ordered (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ l.length)
      (hx : (l.take i).sum ≠ (l.take j).sum + b)
      (hz : (l.take j).sum ≠ (l.take i).sum + b) :
      ∃ y ∈ V, ∃ t ∈ V, y ≠ t ∧ (l.take i).sum + (l.take j).sum + b = y+t := by
    obtain ⟨s,hs,r,hr,he⟩ := opposite_arc hl hc hne hb hn hbad hi hij hj
    simp only [mem_union,mem_Icc] at hs hr
    have hs' : s ∈ Icc 1 l.length := mem_Icc.mpr ⟨by omega,by omega⟩
    have hr' : r ∈ Icc 1 l.length := mem_Icc.mpr ⟨by omega,by omega⟩
    refine ⟨(l.take s).sum, mem_image.mpr ⟨s,hs',rfl⟩,
      (l.take r).sum, mem_image.mpr ⟨r,hr',rfl⟩, ?_, he⟩
    intro heq
    have hsr := hc s r (by omega) (by omega) (by omega) (by omega) heq
    subst r
    rcases (show s = i ∨ s = j by omega) with rfl|rfl
    · apply hx
      linear_combination -he
    · apply hz
      linear_combination -he
  intro x hx z hz hxz hxb hzb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  rcases lt_trichotomy i j with hij|hij|hji
  · exact ordered i j (mem_Icc.mp hi).1 hij (mem_Icc.mp hj).2 hxb hzb
  · exact (hxz (by rw [hij])).elim
  · rw [add_comm (l.take i).sum (l.take j).sum]
    exact ordered j i (mem_Icc.mp hj).1 hji (mem_Icc.mp hi).2 hzb hxb

end Graham

namespace Graham.Walecki
open Finset

/-- Order the increments of a walk when they cover the target set and
the vertices after the first step are pairwise distinct. -/
theorem from_vertices {p n : ℕ} {A : Finset (ZMod p)} (hc : A.card = n)
    (v : ℕ → ZMod p) (hinj : ∀ i < n, ∀ j < n, v (i+1) = v (j+1) → i = j)
    (cover : ∀ a ∈ A, ∃ i < n, v (i+1) - v i = a) : (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L) := by
  let d := fun i => v (i+1) - v i
  let l := (List.range n).map d
  have hlen : l.length = n := by simp [l]
  have hsub : A ⊆ l.toFinset := by
    intro a ha
    obtain ⟨i, hi, he⟩ := cover a ha
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he⟩)
  have heq : l.toFinset = A := by
    symm
    apply eq_of_subset_of_card_le hsub
    rw [hc, ← hlen]
    exact List.toFinset_card_le l
  have hnd : l.Nodup := by
    apply List.dedup_eq_self.mp
    apply (List.dedup_sublist l).eq_of_length
    rw [← List.card_toFinset, heq, hc, hlen]
  have hsum (i : ℕ) (hi : i ≤ l.length) : (l.take i).sum = v i - v 0 := by
    rw [hlen] at hi
    unfold l
    rw [← List.map_take, List.take_range, min_eq_left hi,
      ← List.sum_toFinset d List.nodup_range, List.toFinset_range]
    exact sum_range_sub v i
  refine ⟨l, hnd, heq, ?_⟩
  rintro (_|i) (_|j) hi hi' hj hj' e <;> try omega
  rw [hsum _ hi', hsum _ hj'] at e
  exact congrArg Nat.succ (hinj i (by omega) j (by omega) (sub_left_inj.mp e))

end Graham.Walecki
namespace Graham.Walecki
open Finset

/-- Traverse the first arm backwards, cross to an interval disjoint from
that arm by a step of scaled length b, then traverse the second arm forwards.
The initial extra step is unrestricted. -/
theorem bridge {p b m n : ℕ} [Fact p.Prime] (hp : 2*b < p) {d a : ZMod p} (hd : d ≠ 0)
    {A : Finset (ZMod p)} (hc : A.card=m+n+2) (f g : ℕ → ℕ) (hf : f 0=0) (hg : g 0=0)
    (hf' : ∀ i ≤ m, f i < b) (hg' : ∀ i ≤ n, g i < b)
    (hfi : ∀ i ≤ m, ∀ j ≤ m, f i=f j → i=j)
    (hgi : ∀ i ≤ n, ∀ j ≤ n, g i=g j → i=j)
    (h : ∀ x ∈ A, x=a ∨ x=d*(b:ZMod p) ∨ (∃ i < m, x= -(d*((f (i+1):ZMod p)-f i))) ∨
      (∃ j < n, x=d*((g (j+1):ZMod p)-g j))) : (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L) := by
  let w := fun i : ℕ => if i ≤ m then f (m-i) else b + g (i-m-1)
  have hw (i : ℕ) (hi : i < m+n+2) : w i < p := by
    unfold w
    split
    · have := hf' (m-i) (by omega)
      omega
    · have := hg' (i-m-1) (by omega)
      omega
  have hw' (i : ℕ) (hi : i < m+n+2) (j : ℕ) (hj : j < m+n+2) (he : w i = w j) : i=j := by
    unfold w at he
    split_ifs at he
    · have := hfi (m-i) (by omega) (m-j) (by omega) he
      omega
    · have := hf' (m-i) (by omega)
      omega
    · have := hf' (m-j) (by omega)
      omega
    · have := hgi (i-m-1) (by omega) (j-m-1) (by omega) (Nat.add_left_cancel he)
      omega
  let v : ℕ → ZMod p := fun i => Nat.casesOn i (d*(f m : ZMod p) - a) (fun j => d*(w j : ZMod p))
  have hs (i : ℕ) : v (i+1) = d*(w i : ZMod p) := rfl
  refine from_vertices hc v ?_ ?_
  · intro i hi j hj he
    rw [hs, hs] at he
    have e := congrArg ZMod.val (mul_left_cancel₀ hd he)
    rw [ZMod.val_natCast_of_lt (hw i hi), ZMod.val_natCast_of_lt (hw j hj)] at e
    exact hw' i hi j hj e
  intro x hx
  rcases h x hx with hx₀ | rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · refine ⟨0, by omega, ?_⟩
    rw [hx₀, hs, show v 0 = d*(f m : ZMod p) - a from rfl, show w 0 = f m by simp [w]]
    abel
  · refine ⟨m+1, by omega, ?_⟩
    rw [hs, hs, show w (m+1) = b by simp [w, hg], show w m = 0 by simp [w, hf]]
    simp
  · let t := m-i-1
    have ht : w t = f (i+1) := by
      unfold w
      rw [if_pos (by omega), show m-t = i+1 by omega]
    have ht' : w (t+1) = f i := by
      unfold w
      rw [if_pos (by omega), show m-(t+1) = i by omega]
    refine ⟨t+1, by omega, ?_⟩
    rw [hs, hs, ht, ht', mul_sub, neg_sub]
  · let t := m+1+j
    have ht : w t = b+g j := by
      unfold w
      rw [if_neg (by omega), show t-m-1 = j by omega]
    have ht' : w (t+1) = b+g (j+1) := by
      unfold w
      rw [if_neg (by omega), show t+1-m-1 = j+1 by omega]
    refine ⟨t+1, by omega, ?_⟩
    rw [hs, hs, ht, ht', Nat.cast_add, Nat.cast_add, ← mul_sub, add_sub_add_left_eq_sub]

end Graham.Walecki

namespace Graham.Walecki
open Finset

/-- Reflect an arm in an interval and insert the initial vertex. -/
private theorem reflect_walk {p t m : ℕ} {f : ℕ → ℕ}
    (hf : f 0 = 0) (hb : ∀ i ≤ m, f i < t)
    (hi : ∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) :
    ∃ g : ℕ → ℕ, g 0 = 0 ∧ g 1 = t ∧ (∀ i ≤ m+1, g i ≤ t) ∧
      (∀ i ≤ m+1, ∀ j ≤ m+1, g i = g j → i = j) ∧
      (∀ i < m, (g (i+1+1) : ZMod p) - g (i+1) = -((f (i+1) : ZMod p)-f i)) := by
  let g : ℕ → ℕ := fun i => Nat.casesOn i 0 (fun j => t - f j)
  have hg (i : ℕ) : g (i+1) = t - f i := rfl
  have hg0 : g 0 = 0 := rfl
  refine ⟨g, hg0, by simpa [hf] using hg 0, ?_, ?_, ?_⟩
  · rintro (_|i) _
    · exact Nat.zero_le _
    · rw [hg]; exact Nat.sub_le _ _
  · rintro (_|i) h (_|j) h' he
    · rfl
    · have := hb j (by omega)
      rw [hg0,hg] at he
      omega
    · have := hb i (by omega)
      rw [hg,hg0] at he
      omega
    · have h1 := hb i (by omega)
      have h2 := hb j (by omega)
      rw [hg,hg] at he
      exact congrArg Nat.succ (hi i (by omega) j (by omega) (by omega))
  · intro i hi'
    rw [hg (i+1), hg i, Nat.cast_sub (hb (i+1) hi').le, Nat.cast_sub (hb i hi'.le).le]
    abel

/-- Grow the two arms from smaller magnitudes to larger ones. The optional
single step of length one starts one of the arms. -/
private theorem grow_arms {p : ℕ} (d : ZMod p) (S : Finset ℕ) (u v : ℕ → ℕ)
    (c : ℕ) (b : ℕ) (hb : c < b)
    (hmag : ∀ t ∈ S, c < u t ∧ c < v t ∧ u t < b ∧ v t < b)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s < t → max (u s) (v s) < min (u t) (v t)) :
    ∃ (m n : ℕ) (f g : ℕ → ℕ), 2*S.card+c=m+n ∧ f 0=0 ∧ g 0=0 ∧
      (∀ i ≤ m, f i < b) ∧ (∀ i ≤ n, g i < b) ∧
      (∀ i ≤ m, ∀ j ≤ m, f i=f j → i=j) ∧
      (∀ i ≤ n, ∀ j ≤ n, g i=g j → i=j) ∧
      (∀ x : ZMod p, ((c = 1 ∧ x = d) ∨ ∃ t ∈ S, x = d*(u t : ZMod p) ∨ x = -(d*(v t : ZMod p))) →
        (∃ i < m, x= -(d*((f (i+1):ZMod p)-f i))) ∨ (∃ j < n, x=d*((g (j+1):ZMod p)-g j))) := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨0,c,fun _ => 0,id,by simp,rfl,rfl,?_,?_,?_,?_,?_⟩
      · intro i _; exact Nat.zero_lt_of_lt hb
      · intro i hi; exact hi.trans_lt hb
      · intros; omega
      · intro i _ j _ he; exact he
      · intro x hx
        simp only [notMem_empty, false_and, exists_false, or_false] at hx
        exact .inr ⟨0, by omega, by simp [hx.2]⟩
    let t := S.max' hne
    have ht : t ∈ S := S.max'_mem hne
    obtain ⟨hu,hv,hub,hvb⟩ := hmag t ht
    have inner (s : ℕ) (hs : s ∈ S.erase t) :
        c < u s ∧ c < v s ∧ u s < min (u t) (v t) ∧ v s < min (u t) (v t) := by
      obtain ⟨hne',hS⟩ := mem_erase.mp hs
      have hh := hsep s hS t ht (lt_of_le_of_ne (S.le_max' _ hS) hne')
      obtain ⟨hu',hv',_⟩ := hmag s hS
      exact ⟨hu', hv', (max_lt_iff.mp hh).1, (max_lt_iff.mp hh).2⟩
    obtain ⟨m,n,f,g,hcard,hf,hg,hfm,hgn,hfi,hgi,hA⟩ :=
      ih (S.erase t) (erase_ssubset ht) (min (u t) (v t)) (lt_min hu hv) inner
        (fun s hs r hr => hsep s (mem_of_mem_erase hs) r (mem_of_mem_erase hr))
    obtain ⟨F,hF,hF1,hFb,hFi,hFe⟩ := reflect_walk (p := p) (t := v t) hg
      (fun i hi => (hgn i hi).trans_le (min_le_right _ _)) hgi
    obtain ⟨G,hG,hG1,hGb,hGi,hGe⟩ := reflect_walk (p := p) (t := u t) hf
      (fun i hi => (hfm i hi).trans_le (min_le_left _ _)) hfi
    refine ⟨n+1,m+1,F,G,?_,hF,hG,fun i hi => (hFb i hi).trans_lt hvb,
      fun i hi => (hGb i hi).trans_lt hub,hFi,hGi,?_⟩
    · have := card_erase_add_one ht
      omega
    · intro x hx
      by_cases h : x = d*(u t : ZMod p) ∨ x = -(d*(v t : ZMod p))
      · rcases h with rfl|rfl
        · exact .inr ⟨0,by omega,by simp [hG1,hG]⟩
        · exact .inl ⟨0,by omega,by simp [hF1,hF]⟩
      have hh := hA x (hx.imp_right (by
        rintro ⟨s,hs,he⟩
        exact ⟨s,mem_erase.mpr ⟨fun e => h (e ▸ he),hs⟩,he⟩))
      rcases hh with ⟨i,hi,he⟩|⟨j,hj,he⟩
      · exact .inr ⟨i+1,by omega,by rw [hGe i hi,mul_neg,he]⟩
      · exact .inl ⟨j+1,by omega,by rw [hFe j hj,mul_neg,neg_neg,he]⟩

private theorem layered_good {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {A : Finset (ZMod p)} (hn : 13 ≤ A.card)
    (S : Finset ℕ) (u v : ℕ → ℕ) (c : ℕ) (hc : c ≤ 1) (hcard : A.card = 2*S.card+c)
    (hmag : ∀ t ∈ S, c < u t ∧ c < v t ∧ 2*u t < p ∧ 2*v t < p)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s < t → max (u s) (v s) < min (u t) (v t))
    (hcov : ∀ x ∈ A, (c = 1 ∧ x = d) ∨ ∃ t ∈ S, x = d*(u t : ZMod p) ∨ x = -(d*(v t : ZMod p))) :
    (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L) := by
  have hne : S.Nonempty := card_pos.mp (by omega)
  let t := S.max' hne
  have ht : t ∈ S := S.max'_mem hne
  obtain ⟨hu,hv,hub,_⟩ := hmag t ht
  have inner (s : ℕ) (hs : s ∈ S.erase t) :
      c < u s ∧ c < v s ∧ u s < min (u t) (v t) ∧ v s < min (u t) (v t) := by
    obtain ⟨hne',hS⟩ := mem_erase.mp hs
    have hh := hsep s hS t ht (lt_of_le_of_ne (S.le_max' _ hS) hne')
    obtain ⟨hu',hv',_⟩ := hmag s hS
    exact ⟨hu', hv', (max_lt_iff.mp hh).1, (max_lt_iff.mp hh).2⟩
  obtain ⟨m,n,f,g,hm,hf,hg,hfm,hgn,hfi,hgi,hA⟩ :=
    grow_arms d (S.erase t) u v c (min (u t) (v t)) (lt_min hu hv) inner
      (fun s hs r hr => hsep s (mem_of_mem_erase hs) r (mem_of_mem_erase hr))
  have he : A.card = m+n+2 := by have := card_erase_add_one ht; omega
  refine bridge (a := -(d*(v t:ZMod p))) hub hd he f g hf hg
    (fun i hi => (hfm i hi).trans_le (min_le_left _ _))
    (fun i hi => (hgn i hi).trans_le (min_le_left _ _)) hfi hgi ?_
  intro x hx
  by_cases h : x = d*(u t : ZMod p) ∨ x = -(d*(v t : ZMod p))
  · exact h.elim (.inr ∘ .inl) Or.inl
  exact .inr (.inr (hA x ((hcov x hx).imp_right (by
    rintro ⟨s,hs,he⟩
    exact ⟨s,mem_erase.mpr ⟨fun e => h (e ▸ he),hs⟩,he⟩))))
end Graham.Walecki

namespace Graham.Walecki
open Finset

/-- After scaling by d, the smaller positive representatives index a symmetric
set without repetitions. -/
private theorem magnitudes {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {A : Finset (ZMod p)} (hp : 3 ≤ p) (h0 : 0 ∉ A) (hs : ∀ a ∈ A, -a ∈ A) :
    ∃ U : Finset ℕ, A.card = 2*U.card ∧
      (∀ t ∈ U, 1 ≤ t ∧ 2*t < p ∧ d*(t : ZMod p) ∈ A) ∧
      (∀ a ∈ A, ∃ t ∈ U, a = d*(t : ZMod p) ∨ a = -(d*(t : ZMod p))) := by
  let f := fun a : ZMod p => (a/d).val
  let B := A.filter (fun a => 2*f a < p)
  let C := B.image (fun a => -a)
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have fback (a : ZMod p) : d*(f a : ZMod p) = a := by
    unfold f
    rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hd]
  have hinj : Function.Injective f :=
    fun a b he => by rw [← fback a, ← fback b, he]
  have nonzero (a : ZMod p) (ha : a ∈ A) : a ≠ 0 := fun h => h0 (h ▸ ha)
  have vneg (a : ZMod p) (ha : a ∈ A) : f (-a) = p - f a := by
    let _ : NeZero (a/d) := ⟨div_ne_zero (nonzero a ha) hd⟩
    unfold f
    rw [neg_div,ZMod.val_neg_of_ne_zero]
  have pair (a : ZMod p) (ha : a ∈ A) : a ∈ B ∨ -a ∈ B := by
    by_cases h : 2*f a < p
    · exact .inl (mem_filter.mpr ⟨ha,h⟩)
    · exact .inr (mem_filter.mpr ⟨hs a ha,by rw [vneg a ha]; omega⟩)
  have union : A = B ∪ C := by
    ext a
    rw [mem_union]
    constructor
    · intro ha
      rcases pair a ha with h|h
      · exact .inl h
      · exact .inr (mem_image.mpr ⟨-a,h,neg_neg a⟩)
    · rintro (ha|ha)
      · exact (mem_filter.mp ha).1
      · obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        exact hs b (mem_filter.mp hb).1
  have hdis : Disjoint B C := by
    apply disjoint_left.mpr
    intro a ha hc
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
    obtain ⟨hb',hbl⟩ := mem_filter.mp hb
    have hh := (mem_filter.mp ha).2
    rw [vneg b hb'] at hh
    omega
  have hC : C.card = B.card :=
    card_image_of_injective B (fun _ _ h => neg_injective h)
  refine ⟨B.image f,?_,?_,?_⟩
  · rw [card_image_of_injective B hinj,union,card_union_of_disjoint hdis,hC,two_mul]
  · intro t ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
    obtain ⟨hb',hbl⟩ := mem_filter.mp hb
    exact ⟨ZMod.val_pos.mpr (div_ne_zero (nonzero b hb') hd), hbl, by rw [fback]; exact hb'⟩
  · intro a ha
    rcases pair a ha with h|h
    · exact ⟨_,mem_image_of_mem f h,.inl (fback a).symm⟩
    · exact ⟨_,mem_image_of_mem f h,.inr (by rw [fback,neg_neg])⟩

/-- A nonzero pair summing to -d has opposite signs and consecutive
magnitudes in units of d. -/
private theorem adjacent_magnitudes {p : ℕ} [Fact p.Prime] {d x y : ZMod p}
    (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (hs : x+y = -d) :
    ∃ t : ℕ, 1 ≤ t ∧ 2*(t+1) < p ∧
      ({x,y} : Finset (ZMod p)) = {d*(t : ZMod p),-(d*((t+1:ℕ) : ZMod p))} := by
  let a := (x/d).val
  have ha : a < p := ZMod.val_lt _
  have hx' : x = d * (a : ZMod p) := by
    unfold a
    rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hd]
  have hy' : y = -(d * ((a+1 : ℕ) : ZMod p)) := by
    rw [Nat.cast_add,Nat.cast_one]
    linear_combination hs - hx'
  have ha0 : a ≠ 0 := by
    intro he
    exact hx (by simpa [he] using hx')
  have ha1 : a+1 ≠ p := by
    intro he
    exact hy (by simpa [he] using hy')
  have hmid : 2*a+1 ≠ p := by
    intro he
    have hz : (2 : ZMod p)*(a : ZMod p)+1 = 0 := by
      simpa using (show (((2*a+1 : ℕ) : ZMod p)) = 0 by rw [he,ZMod.natCast_self])
    apply hxy
    rw [hx',hy',Nat.cast_add,Nat.cast_one]
    linear_combination d * hz
  have hp := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  by_cases h : 2*(a+1) < p
  · exact ⟨a,by omega,h,by rw [hx',hy']⟩
  let t := p-(a+1)
  have ht : (t : ZMod p) = -((a+1 : ℕ) : ZMod p) := by
    unfold t
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have he : y = d*(t : ZMod p) := by rw [ht, mul_neg,hy']
  have he' : x = -(d*((t+1:ℕ) : ZMod p)) := by
    rw [Nat.cast_add,ht,Nat.cast_add,Nat.cast_one]
    linear_combination hx'
  have hb : 2*(t+1) < p := by
    obtain ⟨k,hk⟩ := hp; omega
  exact ⟨t,by omega,hb,by rw [he',he,pair_comm]⟩

end Graham.Walecki

namespace Graham.Walecki
open Finset

/-- Ordinary layers have two equal magnitudes. At the exceptional indices
one of them can increase by one, provided the next index is unused. -/
private theorem short_layers {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {A : Finset (ZMod p)} (hn : 13 ≤ A.card)
    (S : Finset ℕ) (u v : ℕ → ℕ) (c : ℕ) (hc : c ≤ 1) (hcard : A.card = 2*S.card+c)
    (hdims : ∀ i ∈ S, c < i ∧ ((u i = i ∧ v i = i ∧ 2*i < p) ∨
      (i+1 ∉ S ∧ 2*(i+1) < p ∧ i ≤ u i ∧ u i ≤ i+1 ∧ i ≤ v i ∧ v i ≤ i+1)))
    (hcov : ∀ x ∈ A, (c = 1 ∧ x = d) ∨ ∃ t ∈ S, x = d*(u t : ZMod p) ∨ x = -(d*(v t : ZMod p))) :
    (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L) := by
  refine layered_good hd hn S u v c hc hcard ?_ ?_ hcov
  · intro i hi
    rcases hdims i hi with ⟨h,h|h⟩ <;> omega
  · intro i hi j hj hij
    have hu : j ≤ min (u j) (v j) := by
      rcases hdims j hj with ⟨_,h|h⟩ <;> omega
    apply lt_of_lt_of_le _ hu
    rcases hdims i hi with ⟨_,h|h⟩
    · omega
    · have hne : i+1 ≠ j := fun e => h.1 (e.symm ▸ hj)
      omega

private theorem three_exceptional {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {A B : Finset (ZMod p)} (hp : 3 ≤ p) (h0 : 0 ∉ B) (hb : ∀ x ∈ B, -x ∈ B)
    (hn : 13 ≤ A.card) (hc : A.card = B.card+3)
    {t : ℕ} (ht : 1 < t) (htp : 2*(t+1) < p)
    (hdB : d ∉ B) (htB : d*(t:ZMod p) ∉ B) (ht'B : -(d*((t+1:ℕ):ZMod p)) ∉ B)
    (hcov : ∀ x ∈ A, x ∈ B ∨ x=d ∨ x=d*(t:ZMod p) ∨ x= -(d*((t+1:ℕ):ZMod p))) : (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L) := by
  obtain ⟨U,hu,hU,hB⟩ := magnitudes hd hp h0 hb
  have htU : t ∉ U := fun h => htB (hU t h).2.2
  have ht'U : t+1 ∉ U := fun h => ht'B (hb _ (hU _ h).2.2)
  have hoU : 1 ∉ U := fun h => hdB (by simpa using (hU 1 h).2.2)
  let v := fun i : ℕ => if i=t then i+1 else i
  refine short_layers hd hn (insert t U) id v 1 le_rfl ?_ ?_ ?_
  · rw [card_insert_of_notMem htU]
    omega
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · refine ⟨ht,.inr ⟨by simp [ht'U],htp,?_⟩⟩
      simp [v]
    · have hne : i ≠ t := fun e => htU (e ▸ hi)
      have hne' : i ≠ 1 := fun e => hoU (e ▸ hi)
      obtain ⟨h₁,h₂,_⟩ := hU _ hi
      exact ⟨by omega,.inl ⟨rfl, if_neg hne, h₂⟩⟩
  · intro x hx
    rcases hcov x hx with hx|hx|hx
    · obtain ⟨i,hi,he⟩ := hB _ hx
      have hne : i ≠ t := fun e => htU (e ▸ hi)
      exact .inr ⟨i, mem_insert_of_mem hi, by simpa [v,hne] using he⟩
    · exact .inl ⟨rfl,hx⟩
    · exact .inr ⟨t,mem_insert_self _ _,by simpa [v] using hx⟩

private theorem four_exceptional {p : ℕ} [Fact p.Prime] {d : ZMod p} (hd : d ≠ 0)
    {A B : Finset (ZMod p)} (hp : 3 ≤ p) (h0 : 0 ∉ B) (hb : ∀ x ∈ B, -x ∈ B)
    (hn : 13 ≤ A.card) (hc : A.card = B.card+4)
    {s t : ℕ} (hs : 1 ≤ s) (hsp : 2*(s+1) < p) (ht : 1 ≤ t) (htp : 2*(t+1) < p)
    (hst : s ≠ t) (hst' : s ≠ t+1) (hts' : t ≠ s+1)
    (hsB : -(d*(s:ZMod p)) ∉ B) (hs'B : d*((s+1:ℕ):ZMod p) ∉ B)
    (htB : d*(t:ZMod p) ∉ B) (ht'B : -(d*((t+1:ℕ):ZMod p)) ∉ B)
    (hcov : ∀ x ∈ A, x ∈ B ∨ (x= -(d*(s:ZMod p)) ∨ x=d*((s+1:ℕ):ZMod p)) ∨
      x=d*(t:ZMod p) ∨ x= -(d*((t+1:ℕ):ZMod p))) : (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L) := by
  obtain ⟨U,hu,hU,hB⟩ := magnitudes hd hp h0 hb
  have hsU : s ∉ U := fun h => hsB (hb _ (hU s h).2.2)
  have hs'U : s+1 ∉ U := fun h => hs'B (hU _ h).2.2
  have htU : t ∉ U := fun h => htB (hU t h).2.2
  have ht'U : t+1 ∉ U := fun h => ht'B (hb _ (hU _ h).2.2)
  let u := fun i : ℕ => if i=s then i+1 else i
  let v := fun i : ℕ => if i=t then i+1 else i
  refine short_layers hd hn (insert s (insert t U)) u v 0 (by decide) ?_ ?_ ?_
  · rw [card_insert_of_notMem (by simp [hst,hsU]),card_insert_of_notMem htU]
    omega
  · intro i hi
    simp only [mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · refine ⟨hs,.inr ⟨by simp [Ne.symm hts',hs'U],hsp,?_⟩⟩
      simp [u,v,hst]
    · refine ⟨ht,.inr ⟨by simp [Ne.symm hst',ht'U],htp,?_⟩⟩
      simp [u,v,Ne.symm hst]
    · have hne : i ≠ t := fun e => htU (e ▸ hi)
      have hne' : i ≠ s := fun e => hsU (e ▸ hi)
      obtain ⟨h₁,h₂,_⟩ := hU _ hi
      exact ⟨h₁,.inl ⟨if_neg hne',if_neg hne,h₂⟩⟩
  · intro x hx
    rcases hcov x hx with hx|hx|hx
    · obtain ⟨i,hi,he⟩ := hB _ hx
      have hne : i ≠ t := fun e => htU (e ▸ hi)
      have hne' : i ≠ s := fun e => hsU (e ▸ hi)
      exact .inr ⟨i, mem_insert_of_mem (mem_insert_of_mem hi), by simpa [u,v,hne,hne'] using he⟩
    · exact .inr ⟨s,mem_insert_self _ _,by simpa [u,v,hst] using hx.symm⟩
    · exact .inr ⟨t,mem_insert_of_mem (mem_insert_self _ _),by simpa [u,v,Ne.symm hst] using hx⟩

end Graham.Walecki

namespace Graham
open Finset Walecki

/-- A zero-sum set with at most four elements missing their opposites.
Three exceptional elements give a singleton and one adjacent pair of
magnitudes. Four give two disjoint adjacent pairs. -/
theorem four_unpaired {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (h0 : 0 ∉ A) (hn : 13 ≤ A.card) (hs : ∑ a ∈ A, a = 0)
    (h : (A.filter (fun x => -x ∉ A)).card ≤ 4) : (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L) := by
  have hc : A.card < p := by simpa [ZMod.card] using card_lt_univ_of_notMem h0
  have hp : 3 ≤ p := by omega
  let L := A.filter (fun x => -x ∉ A)
  let B := A \ L
  have sub : L ⊆ A := filter_subset _ _
  have subB : B ⊆ A := sdiff_subset
  have hB0 : 0 ∉ B := fun h => h0 (subB h)
  have miss (x : ZMod p) (hx : x ∈ L) : x ∉ B := fun h => (mem_sdiff.mp h).2 hx
  have nonzero (x : ZMod p) (hx : x ∈ L) : x ≠ 0 := fun e => h0 (e ▸ sub hx)
  have hB (x : ZMod p) (h : x ∈ B) : -x ∈ B := by
    obtain ⟨hx,hxl⟩ := mem_sdiff.mp h
    have hnx : -x ∈ A := by
      by_contra hn
      exact hxl (mem_filter.mpr ⟨hx,hn⟩)
    refine mem_sdiff.mpr ⟨hnx,?_⟩
    intro hl
    have he : - -x ∉ A := (mem_filter.mp hl).2
    exact he (by simpa using hx)
  have ht : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp)
  have hbs : (∑ x ∈ B, x) = 0 := by
    apply sum_involution (fun a _ => -a)
    · intro a _; exact add_neg_cancel a
    · intro a ha _ e
      apply mul_ne_zero ht (show a ≠ 0 from fun e => hB0 (e ▸ ha))
      linear_combination -e
    · intro a _; exact neg_neg a
    · exact hB
  have hsum : (∑ x ∈ B, x) + (∑ x ∈ L, x) = ∑ x ∈ A, x :=
    sum_sdiff (f := fun x => x) sub
  rw [hbs,zero_add,hs] at hsum
  have hcard : B.card + L.card = A.card := card_sdiff_add_card_eq_card sub
  have hsplit (x : ZMod p) (hx : x ∈ A) : x ∈ B ∨ x ∈ L :=
    or_iff_not_imp_right.mpr (fun hm => mem_sdiff.mpr ⟨hx,hm⟩)
  change L.card ≤ 4 at h
  rcases (by omega : L.card=0 ∨ L.card=1 ∨ L.card=2 ∨ L.card=3 ∨ L.card=4) with
    hl|hl|hl|hl|hl
  · obtain ⟨U,hu,hU,hcov⟩ := magnitudes (one_ne_zero : (1:ZMod p) ≠ 0) hp hB0 hB
    refine short_layers (one_ne_zero : (1:ZMod p) ≠ 0) hn U id id 0 (by decide)
      (by omega) ?_ ?_
    · intro i hi
      exact ⟨(hU _ hi).1,.inl ⟨rfl,rfl,(hU _ hi).2.1⟩⟩
    · intro x hx
      rcases hsplit x hx with hx|hx
      · exact .inr (hcov x hx)
      · rw [card_eq_zero.mp hl] at hx
        exact (notMem_empty _ hx).elim
  · obtain ⟨a,he⟩ := card_eq_one.mp hl
    have ha := nonzero a (by simp [he])
    rw [he,sum_singleton] at hsum
    exact (ha hsum).elim
  · obtain ⟨a,b,hab,he⟩ := card_eq_two.mp hl
    have ha := (mem_filter.mp (show a ∈ L by simp [he])).2
    have hb := sub (show b ∈ L by simp [he])
    rw [he,sum_insert (by simpa using hab),sum_singleton] at hsum
    exact (ha ((eq_neg_of_add_eq_zero_right hsum) ▸ hb)).elim
  · obtain ⟨a,b,c,hab,hac,hbc,he⟩ := card_eq_three.mp hl
    have ha := nonzero a (by simp [he])
    have hb := nonzero b (by simp [he])
    have hc' := nonzero c (by simp [he])
    simp [he,hab,hac,hbc] at hsum
    obtain ⟨t,ht₀,htp,ht'⟩ := adjacent_magnitudes ha hb hc' hbc
      (show b+c = -a by linear_combination hsum)
    have ht1 : t ≠ 1 := by
      intro e
      have hh : a ∈ ({b,c} : Finset (ZMod p)) := by rw [ht']; simp [e]
      simp [hab,hac] at hh
    rw [ht'] at he
    refine three_exceptional ha hp hB0 hB hn (by omega) (by omega) htp
      (miss _ (by simp [he])) (miss _ (by simp [he])) (miss _ (by simp [he])) ?_
    intro x hx
    simpa only [he,mem_insert,mem_singleton] using hsplit x hx
  · obtain ⟨a,b,c,w,hab,hac,haw,hbc,hbw,hcw,he⟩ := card_eq_four.mp hl
    have ha := nonzero a (by simp [he])
    have hb := nonzero b (by simp [he])
    have hc' := nonzero c (by simp [he])
    have hw := nonzero w (by simp [he])
    let d := a+b
    have hd : d ≠ 0 := by
      intro e
      have hh := (mem_filter.mp (show a ∈ L by simp [he])).2
      exact hh ((eq_neg_of_add_eq_zero_right e) ▸ sub (show b ∈ L by simp [he]))
    simp [he,hab,hac,haw,hbc,hbw,hcw] at hsum
    obtain ⟨s,hs₀,hsp,hs'⟩ := adjacent_magnitudes (neg_ne_zero.mpr hd) ha hb hab
      (show a+b = - -d by rw [neg_neg])
    simp only [neg_mul,neg_neg] at hs'
    obtain ⟨t,ht₀,htp,ht'⟩ := adjacent_magnitudes hd hc' hw hcw
      (show c+w = -d by unfold d; linear_combination hsum)
    have he' : L = ({a,b} : Finset (ZMod p)) ∪ {c,w} := by
      ext q
      simp only [he,mem_union,mem_insert,mem_singleton,or_assoc]
    have hne (x : ZMod p) : x ∈ ({a,b} : Finset (ZMod p)) → x ∉ ({c,w} : Finset (ZMod p)) := by
      simp only [mem_insert,mem_singleton]
      rintro (rfl|rfl)
      · exact not_or.mpr ⟨hac,haw⟩
      · exact not_or.mpr ⟨hbc,hbw⟩
    rw [hs',ht'] at he'
    simp only [hs',ht',mem_insert,mem_singleton] at hne
    have hst : s ≠ t := by
      intro e
      have hh : d*(s : ZMod p) ∈ L := by simp [he',e]
      exact (mem_filter.mp hh).2 (sub (by simp [he']))
    have hst' : s ≠ t+1 := by
      intro e
      exact hne _ (Or.inl rfl) (Or.inr (by rw [e]))
    have hts' : t ≠ s+1 := by
      intro e
      exact hne _ (Or.inr rfl) (Or.inl (by rw [e]))
    refine four_exceptional hd hp hB0 hB hn (by omega) hs₀ hsp ht₀ htp hst hst' hts'
      (miss _ (by simp [he'])) (miss _ (by simp [he']))
      (miss _ (by simp [he'])) (miss _ (by simp [he'])) ?_
    intro x hx
    simpa only [he',mem_union,mem_insert,mem_singleton] using hsplit x hx

end Graham

namespace Graham
open Finset

/-- With at most four missing nonzero elements, at most four members can
lack their negatives. Apply the fixed-size reduction to use total zero. -/
theorem nearly_full {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (h0 : 0 ∉ A) (hn : 13 ≤ A.card) (hc : p ≤ A.card+5) : (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L) := by
  have h : A.card < p := by simpa [ZMod.card] using card_lt_univ_of_notMem h0
  by_cases h₁ : A.card+1=p
  · exact full_field A h0 h₁
  by_cases h₂ : A.card+2=p
  · exact one_missing h0 h₂
  apply same_size h0 (by omega) (by omega)
  intro B hB hb hz
  apply four_unpaired hb (by omega) hz
  let L := B.filter (fun x => -x ∉ B)
  have hsub : L.image Neg.neg ⊆ (insert 0 B)ᶜ := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hym,hyn⟩ := mem_filter.mp hy
    exact mem_compl.mpr (fun hm => (mem_insert.mp hm).elim
      (fun he => hb (neg_eq_zero.mp he ▸ hym)) hyn)
  have hle := card_le_card hsub
  rw [card_image_of_injective _ neg_injective,card_compl,ZMod.card,
    card_insert_of_notMem hb] at hle
  change L.card ≤ 4
  omega

end Graham

namespace Graham.ThreeNegative
open Finset

private theorem enough_choices (B : Finset ℤ) (d z : ℤ) (F G : ℤ → Prop)
    (hB : ∀ b ∈ B, 0 < b ∧ b ≤ d)
    (hF : ∀ i j, F i → F j → i < j → i+d < j)
    (hG : ∀ i j, G i → G j → i < j → i+d < j) :
    ∃ V : Finset ℤ, B.card ≤ V.card+2 ∧ ∀ x ∈ V, x ∈ B ∧ ¬ (F (z+x) ∨ G (z+x)) := by
  classical
  have small (Q : ℤ → Prop) (hQ : ∀ i j, Q i → Q j → i < j → i+d < j) :
      (B.filter fun x => Q (z+x)).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    obtain ⟨hy,h'⟩ := mem_filter.mp hy
    obtain ⟨hx0,hxd⟩ := hB x hx
    obtain ⟨hy0,hyd⟩ := hB y hy
    rcases lt_trichotomy x y with hlt | he | hlt
    · have := hQ _ _ h h' (by omega)
      omega
    · exact he
    · have := hQ _ _ h' h (by omega)
      omega
  let U := (B.filter fun x => F (z+x)) ∪ (B.filter fun x => G (z+x))
  have hc : U.card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (small F hF) (small G hG))
  refine ⟨B \ U,?_,?_⟩
  · have h1 := card_le_card (show B ⊆ (B \ U) ∪ U by
      intro x hx
      by_cases h : x ∈ U <;> simp [h,hx])
    have h2 := card_union_le (B \ U) U
    omega
  · intro x hx
    simp only [U,mem_sdiff,mem_union,mem_filter] at hx
    tauto

private theorem close_three (d : ℤ) (F G : ℤ → Prop)
    (hF : ∀ i j, F i → F j → i < j → i+d < j)
    (hG : ∀ i j, G i → G j → i < j → i+d < j)
    {x y z : ℤ} (hx : F x ∨ G x) (hy : F y ∨ G y) (hz : F z ∨ G z)
    (hxy : x ≠ y)
    (h1 : x ≤ y+d ∧ y ≤ x+d) (h2 : x ≤ z+d ∧ z ≤ x+d) (h3 : y ≤ z+d ∧ z ≤ y+d) :
    z = x ∨ z = y := by
  have uniq {Q : ℤ → Prop} (hq : ∀ i j, Q i → Q j → i < j → i+d < j)
      {a b : ℤ} (ha : Q a) (hb : Q b) (hab : a ≤ b+d ∧ b ≤ a+d) : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((not_lt.mpr hab.2) (hq _ _ ha hb h))
    · exact h
    · exact False.elim ((not_lt.mpr hab.1) (hq _ _ hb ha h))
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> rcases hz with hz|hz <;>
    first
    | exact (hxy (uniq hF hx hy h1)).elim
    | exact (hxy (uniq hG hx hy h1)).elim
    | exact .inl (uniq hF hx hz h2).symm
    | exact .inl (uniq hG hx hz h2).symm
    | exact .inr (uniq hF hy hz h3).symm
    | exact .inr (uniq hG hy hz h3).symm

private theorem three_path (B : Finset ℤ) (z : ℤ) (F G : ℤ → Prop)
    (hs : ¬ (F z ∨ G z)) (he : ¬ (F (z+∑ b ∈ B, b) ∨ G (z+∑ b ∈ B, b)))
    (hn : B.card = 3) {x y : ℤ} (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y)
    (hf : ¬ (F (z+x) ∨ G (z+x)))
    (hl : ¬ (F (z+(∑ b ∈ B, b)-y) ∨ G (z+(∑ b ∈ B, b)-y))) :
    ∃ u : List ℤ, u.Nodup ∧ u.toFinset = B ∧
      ∀ i : ℕ, ¬ (F (z+(u.take i).sum) ∨ G (z+(u.take i).sum)) := by
  have hc : ({x,y} : Finset ℤ).card < B.card := by simp [hn,hxy]
  obtain ⟨c,hcB,hcxy⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [mem_insert,mem_singleton,not_or] at hcxy
  obtain ⟨hcx,hcy⟩ := hcxy
  have hb : B = {x,c,y} :=
    (eq_of_subset_of_card_le (show ({x,c,y} : Finset ℤ) ⊆ B by simp [insert_subset_iff,hx,hy,hcB])
      (by simp [hn,hxy,Ne.symm hcx,hcy])).symm
  have hsum : ∑ b ∈ B, b = x+(c+y) := by simp [hb,Ne.symm hcx,hxy,hcy]
  rw [show z+(∑ b ∈ B, b)-y = z+(x+c) by omega] at hl
  refine ⟨[x,c,y],by simp [Ne.symm hcx,hxy,hcy],by simp [hb],?_⟩
  rintro (_|(_|(_|i)))
  · simpa using hs
  · simpa using hf
  · simpa using hl
  · simpa [hsum] using he

/-- If a three-step walk is impossible, its two extreme labels are barred
as both first and last steps. The largest is the sum of the others. -/
private theorem bad_three (B : Finset ℤ) (d z : ℤ) (F G : ℤ → Prop)
    (hB : ∀ b ∈ B, 0 < b ∧ b ≤ d)
    (hF : ∀ i j, F i → F j → i < j → i+d < j)
    (hG : ∀ i j, G i → G j → i < j → i+d < j)
    (hs : ¬ (F z ∨ G z)) (he : ¬ (F (z+∑ b ∈ B, b) ∨ G (z+∑ b ∈ B, b)))
    (hn : B.card = 3)
    (hbad : ¬ ∃ u : List ℤ, u.Nodup ∧ u.toFinset = B ∧
      ∀ i : ℕ, ¬ (F (z+(u.take i).sum) ∨ G (z+(u.take i).sum))) :
    ∃ x y w : ℤ, B = {x,y,w} ∧ 0 < x ∧ x < y ∧ y < w ∧ w ≤ d ∧ w = x+y ∧
       (F (z+x) ∨ G (z+x)) ∧ (F (z+w) ∨ G (z+w)) ∧ (F (z+w+y) ∨ G (z+w+y)) := by
  let t := z+∑ b ∈ B, b
  obtain ⟨U,hu,hU⟩ := enough_choices B d z F G hB hF hG
  obtain ⟨V,hv,hV⟩ := enough_choices B d 0 (fun x => F (t-x)) (fun x => G (t-x)) hB
    (by intro i j hi hj hij; have := hF _ _ hj hi (by omega); omega)
    (by intro i j hi hj hij; have := hG _ _ hj hi (by omega); omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨hyB,hfirst⟩ := hU _ hy
  obtain ⟨haB,hlast⟩ := hV _ ha
  simp only [zero_add] at hlast
  have e : y = a := by
    by_contra h
    exact hbad (three_path B z F G hs he hn hyB haB h hfirst hlast)
  subst a
  obtain ⟨x,w,hxw,hpair⟩ : ∃ x w, x < w ∧ B.erase y = {x,w} := by
    obtain ⟨x,w,hne,hw⟩ := card_eq_two.mp (show (B.erase y).card = 2 by
      rw [card_erase_of_mem hyB,hn])
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨x,w,h,hw⟩
    · exact ⟨w,x,h,by rw [hw]; ext; simp [or_comm]⟩
  have hb : B = {x,y,w} := by rw [insert_comm x y,← hpair,insert_erase hyB]
  obtain ⟨hxy,hxB⟩ := mem_erase.mp (show x ∈ B.erase y by simp [hpair])
  obtain ⟨hwy,hwB⟩ := mem_erase.mp (show w ∈ B.erase y by simp [hpair])
  have ht : t = z+(x+(y+w)) := by simp [t,hb,hxy,hxw.ne,hwy.symm]
  obtain ⟨hx0,hxd⟩ := hB _ hxB
  obtain ⟨hy0,hyd⟩ := hB _ hyB
  obtain ⟨hw0,hwd⟩ := hB _ hwB
  have blocked (b : ℤ) (h : b ∈ B) (hby : b ≠ y) :
      (F (z+b) ∨ G (z+b)) ∧ (F (t-b) ∨ G (t-b)) := by
    constructor
    · by_contra h'
      exact hbad (three_path B z F G hs he hn h hyB hby h' hlast)
    · by_contra h'
      exact hbad (three_path B z F G hs he hn hyB h hby.symm hfirst h')
  obtain ⟨badx,badwy⟩ := blocked x hxB hxy
  obtain ⟨badw,badxy⟩ := blocked w hwB hwy
  rw [show t-x = z+w+y by omega] at badwy
  have hsum : w = x+y := by
    have := close_three d F G hF hG badx badw badxy (by omega)
      (by omega) (by omega) (by omega)
    omega
  have hy : x < y := by
    by_contra! h
    have := close_three d F G hF hG badx badw badwy (by omega)
      (by omega) (by omega) (by omega)
    omega
  exact ⟨x,y,w,hb,hx0,hy,by omega,hwd,hsum,badx,badw,badwy⟩

/-- For at least four distinct steps, obstacles from two widely spaced
sets can only prevent a walk by excluding one of its endpoints. -/
theorem two_chains (B : Finset ℤ) (d z : ℤ) (F G : ℤ → Prop)
    (hB : ∀ b ∈ B, 0 < b ∧ b ≤ d)
    (hF : ∀ i j, F i → F j → i < j → i+d < j)
    (hG : ∀ i j, G i → G j → i < j → i+d < j)
    (hs : ¬ (F z ∨ G z)) (he : ¬ (F (z+∑ b ∈ B, b) ∨ G (z+∑ b ∈ B, b)))
    (hn : 4 ≤ B.card) :
    ∃ u : List ℤ, u.Nodup ∧ u.toFinset = B ∧
      ∀ i : ℕ, ¬ (F (z+(u.take i).sum) ∨ G (z+(u.take i).sum)) := by
  induction B using Finset.strongInductionOn generalizing z with
  | _ B ih =>
    by_contra hbad
    obtain ⟨U,hu,hU⟩ := enough_choices B d z F G hB hF hG
    let t := z+∑ b ∈ B, b
    -- Every legal first step would have to leave a blocked triple.
    have pair (a : ℤ) (ha : a ∈ U) :
        ∃ x w : ℤ, 0 < x ∧ x < w ∧ w ≤ d ∧ t = z+a+2*w ∧
          (F (t-x) ∨ G (t-x)) ∧ (F (t-w) ∨ G (t-w)) := by
      obtain ⟨haB,hfirst⟩ := hU _ ha
      have hB' (b : ℤ) (hb : b ∈ B.erase a) := hB b (mem_of_mem_erase hb)
      have ht : z+a+(∑ b ∈ B.erase a, b) = t := by
        rw [add_assoc,add_comm a,sum_erase_add _ _ haB]
      have he' : ¬ (F (z+a+∑ b ∈ B.erase a, b) ∨ G (z+a+∑ b ∈ B.erase a, b)) := by
        rw [ht]
        exact he
      have hbad' : ¬ ∃ u : List ℤ, u.Nodup ∧ u.toFinset = B.erase a ∧
          ∀ i : ℕ, ¬ (F (z+a+(u.take i).sum) ∨ G (z+a+(u.take i).sum)) := by
        rintro ⟨u,hn,hu,hsafe⟩
        apply hbad
        refine ⟨a :: u,List.nodup_cons.mpr ⟨?_,hn⟩,by simp [hu,haB],?_⟩
        · rw [← List.mem_toFinset,hu]
          exact notMem_erase _ _
        · rintro (_|i)
          · simpa using hs
          · simpa only [List.take_succ_cons,List.sum_cons,←add_assoc] using hsafe i
      have hn' : (B.erase a).card = 3 := by
        by_contra h
        have := card_erase_of_mem haB
        exact hbad' (ih _ (erase_ssubset haB) (z+a) hB' hfirst he' (by omega))
      obtain ⟨x,y,w,hset,hx,hxy,hyw,hw,hadd,_,hb,hc⟩ :=
        bad_three _ d _ F G hB' hF hG hfirst he' hn' hbad'
      have hxw := hxy.trans hyw
      simp [hset,hxy.ne,hyw.ne,hxw.ne] at ht
      rw [show z+a+w+y = t-x by omega] at hc
      rw [show z+a+w = t-w by omega] at hb
      exact ⟨x,w,hx,hxw,hw,by omega,hc,hb⟩
    -- Two different first steps force distinct largest remaining labels,
    -- but only two labels are banned in the last position in total.
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨b,hb,hne⟩ := exists_mem_ne (show 1 < U.card by omega) a
    obtain ⟨x,w,hx,hxw,hw,ha',hbx,hbw⟩ := pair _ ha
    obtain ⟨y,v,hy,hyv,hv,hb',hby,hbv⟩ := pair _ hb
    have h1 := close_three d F G hF hG hbx hbw hby (by omega)
      (by omega) (by omega) (by omega)
    have h2 := close_three d F G hF hG hbx hbw hbv (by omega)
      (by omega) (by omega) (by omega)
    omega

theorem middle_chain (C : Finset ℤ) (d r M N v : ℤ) (F : ℤ → Prop)
    (hC : ∀ c ∈ C, 0 < c ∧ c ≤ d)
    (hF : ∀ i j, F i → F j → i < j → i+d < j)
    (hRange : ∀ i, F i → v ≤ i ∧ i < N)
    (hr : 0 < r) (hv : 0 < v) (hm : N < M) (hn : 0 < N)
    (ht : r + (∑ c ∈ C, c) = N+v)
    (hstart : ¬ F r) (hend : (∑ c ∈ C, c) ≠ M) :
    ∃ u : List ℤ, u.Nodup ∧ u.toFinset = C ∧
      ∀ i : ℕ, ¬ (F (r+(u.take i).sum) ∨ r+(u.take i).sum = M+r) := by
  let G (x : ℤ) := x = M+r
  have hG (i j : ℤ) (hi : G i) (hj : G j) (hlt : i < j) : i+d < j := by
    unfold G at hi hj
    omega
  have hs : ¬ (F r ∨ G r) := by unfold G; simp [hstart]; omega
  have he : ¬ (F (r+∑ c ∈ C, c) ∨ G (r+∑ c ∈ C, c)) := by
    rintro (h|h)
    · have := hRange _ h
      omega
    · unfold G at h
      omega
  by_cases h4 : 4 ≤ C.card
  · exact two_chains C d r F G hC hF hG hs he h4
  by_cases h3 : C.card = 3
  · by_contra hb
    obtain ⟨x,y,w,_,hx,hxy,hyw,hw,_,h1,h2,h3⟩ :=
      bad_three C d r F G hC hF hG hs he h3 hb
    have hu : r+w+y ≤ M+r := by
      rcases h3 with h|h
      · have := hRange _ h
        omega
      · exact le_of_eq h
    have ha := h1.resolve_right (by unfold G; omega)
    have hb := h2.resolve_right (by unfold G; omega)
    have := hF _ _ ha hb (by omega)
    omega
  by_cases h2 : C.card = 2
  · obtain ⟨x,y,hne,hset⟩ := card_eq_two.mp h2
    have hsum : ∑ c ∈ C, c = x+y := by simp [hset,hne]
    obtain ⟨hx,hxd⟩ := hC x (by simp [hset])
    obtain ⟨hy,hyd⟩ := hC y (by simp [hset])
    have hsafe : ¬ (F (r+x) ∨ G (r+x)) ∨ ¬ (F (r+y) ∨ G (r+y)) := by
      by_contra! h
      obtain ⟨h1,h2⟩ := h
      unfold G at h1 h2
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2
      · rcases lt_or_gt_of_ne hne with h|h
        · have := hF _ _ h1 h2 (by omega)
          omega
        · have := hF _ _ h2 h1 (by omega)
          omega
      · have := hRange _ h1
        omega
      · have := hRange _ h2
        omega
      · omega
    unfold G at hs he hsafe
    rcases hsafe with h|h
    · refine ⟨[x,y],by simp [hne],by simp [hset],?_⟩
      rintro (_|(_|i))
      · simpa using hs
      · simpa using h
      · simpa [hsum] using he
    · refine ⟨[y,x],by simp [hne.symm],by simp [hset]; ext; simp [or_comm],?_⟩
      rintro (_|(_|i))
      · simpa using hs
      · simpa using h
      · simpa [hsum,add_comm y x] using he
  refine ⟨C.toList,nodup_toList _,toList_toFinset _,?_⟩
  rintro (_|i)
  · simpa [G] using hs
  · rw [List.take_of_length_le (by rw [length_toList]; omega)]
    simpa [G] using he

end Graham.ThreeNegative

namespace Graham.ThreeNegative
open Finset

/-- If a large label cannot go first, at most four small labels are
    unavailable as the first step before it, one for each chain and
    each of the two new prefix sums. -/
theorem front (S : Finset ℤ) (c z : ℤ) (F G : ℤ → Prop)
    (hS : ∀ b ∈ S, 0 < b ∧ b < c)
    (hF : ∀ i j, F i → F j → i < j → i+(c-1) < j)
    (hG : ∀ i j, G i → G j → i < j → i+(c-1) < j)
    (hs : ¬ (F 0 ∨ G 0)) (he : ¬ (F (z+∑ b ∈ S, b) ∨ G (z+∑ b ∈ S, b)))
    (hz : c < z) (hn : 4 ≤ S.card)
    (h5 : S.card = 4 → ¬ (F z ∨ G z) ∨ (3*c < ∑ b ∈ S, b) ∧
        (∀ b ∈ S, ¬ (F b ∨ G b)) ∧ (∀ b ∈ S, ¬ G (z+b))) :
    ∃ u : List ℤ, u.Nodup ∧ u.toFinset = insert z S ∧
      ∀ i : ℕ, ¬ (F (u.take i).sum ∨ G (u.take i).sum) := by
  have small (b : ℤ) (hb : b ∈ S) : 0 < b ∧ b ≤ c-1 := by
    have := hS b hb
    omega
  have hzS : z ∉ S := fun h => (hS z h).2.not_ge hz.le
  by_cases start : ¬ (F z ∨ G z)
  · obtain ⟨u,hu,heq,hsafe⟩ := two_chains S (c-1) z F G small hF hG start he hn
    refine ⟨z :: u, List.nodup_cons.mpr ⟨?_, hu⟩, by rw [List.toFinset_cons,heq], ?_⟩
    · rwa [← List.mem_toFinset, heq]
    · rintro (_|i)
      · simpa using hs
      · simpa only [List.take_succ_cons, List.sum_cons] using hsafe i
  have one (H : ℤ → Prop) (hH : ∀ i j, H i → H j → i < j → i+(c-1) < j)
      (t : ℤ) : ∃ a : ℤ, ∀ b ∈ S, H (b+t) → b = a := by
    by_cases h : ∃ a ∈ S, H (a+t)
    · obtain ⟨a,ha,ha'⟩ := h
      refine ⟨a, fun b hb hb' => ?_⟩
      have := hS a ha
      have := hS b hb
      rcases lt_trichotomy b a with h|h|h
      · have := hH _ _ hb' ha' (by omega)
        omega
      · exact h
      · have := hH _ _ ha' hb' (by omega)
        omega
    · exact ⟨0,fun b hb hb' => (h ⟨b,hb,hb'⟩).elim⟩
  obtain ⟨e,he'⟩ := one F hF z
  have pick : ∃ b ∈ S, ¬ (F b ∨ G b) ∧ ¬ (F (b+z) ∨ G (b+z)) := by
    by_cases h4 : S.card = 4
    · obtain ⟨_,hsmall,hzG⟩ := (h5 h4).resolve_left start
      obtain ⟨b,hb,hne⟩ := exists_mem_ne (show 1 < S.card by omega) e
      refine ⟨b,hb,hsmall b hb,not_or.mpr ⟨fun h => hne (he' _ hb h),?_⟩⟩
      rw [add_comm]
      exact hzG b hb
    obtain ⟨a,ha⟩ := one F hF 0
    obtain ⟨d,hd⟩ := one G hG 0
    obtain ⟨f,hf⟩ := one G hG z
    have hlt : ({a,d,e,f} : Finset ℤ).card < S.card := by
      have h1 := card_insert_le a ({d,e,f} : Finset ℤ)
      have h2 := card_insert_le d ({e,f} : Finset ℤ)
      have h3 := card_insert_le e ({f} : Finset ℤ)
      rw [card_singleton] at h3
      omega
    obtain ⟨b,hb,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton] at hout
    refine ⟨b,hb,?_,?_⟩
    · rintro (h|h)
      · exact hout (.inl (ha b hb (by simpa using h)))
      · exact hout (.inr (.inl (hd b hb (by simpa using h))))
    · rintro (h|h)
      · exact hout (.inr (.inr (.inl (he' b hb h))))
      · exact hout (.inr (.inr (.inr (hf b hb h))))
  obtain ⟨b,hb,sb,sbz⟩ := pick
  have finish : ∃ u : List ℤ, u.Nodup ∧ u.toFinset = S.erase b ∧
      ∀ i : ℕ, ¬ (F (b+z+(u.take i).sum) ∨ G (b+z+(u.take i).sum)) := by
    have sm (x : ℤ) (hx : x ∈ S.erase b) := small x (mem_of_mem_erase hx)
    have send : ¬ (F (b+z+∑ x ∈ S.erase b, x) ∨ G (b+z+∑ x ∈ S.erase b, x)) := by
      rw [add_comm b,add_assoc,add_comm b,sum_erase_add _ _ hb]
      exact he
    have hcard := card_erase_of_mem hb
    by_cases h4 : S.card = 4
    · -- A blocked triple would have sum twice its largest label.
      by_contra hbad
      obtain ⟨x,y,w,hset,_,hxy,hyw,hw,hadd,_⟩ :=
        bad_three _ (c-1) _ F G sm hF hG sbz send (by omega) hbad
      have hsum := sum_erase_add S (fun x => x) hb
      simp [hset,hxy.ne,hyw.ne,(hxy.trans hyw).ne] at hsum
      have hbig := ((h5 h4).resolve_left start).1
      have hbc := (hS b hb).2
      omega
    exact two_chains _ (c-1) _ F G sm hF hG sbz send (by omega)
  obtain ⟨u,hu,heq,hsafe⟩ := finish
  refine ⟨b :: z :: u, List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_, hu⟩⟩, ?_, ?_⟩
  · rw [List.mem_cons,← List.mem_toFinset,heq]
    exact not_or.mpr ⟨((hS b hb).2.trans hz).ne,notMem_erase _ _⟩
  · rw [← List.mem_toFinset,heq]
    exact fun h => hzS (mem_of_mem_erase h)
  · rw [List.toFinset_cons,List.toFinset_cons,heq,insert_comm,insert_erase hb]
  · rintro (_|(_|i))
    · simpa using hs
    · simpa using sb
    · simpa only [List.take_succ_cons,List.sum_cons,← add_assoc] using hsafe i

end Graham.ThreeNegative

namespace Graham.ThreeNegative
open Finset

/-- A sharper form of the first cut in TwoNegative.partition. The level
may be zero and the excess is bounded by the last step actually used. -/
private theorem sharp_cut (X : Finset ℤ) (M : ℤ)
    (hM : 0 ≤ M) (ht : M < ∑ x ∈ X, x) :
    ∃ (B C : Finset ℤ) (c : ℤ), X = B ∪ C ∧ Disjoint B C ∧ c ∈ B ∧
      (∀ b ∈ B, b ≤ c) ∧ (∀ b ∈ C, c < b) ∧
      M < (∑ b ∈ B, b) ∧ (∑ b ∈ B, b) ≤ M+c := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have nx : X.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at ht
      omega
    let x := X.max' nx
    have hx : x ∈ X := max'_mem X nx
    by_cases h : M < ∑ b ∈ X.erase x, b
    · obtain ⟨B,C,c,he,hd,hc,hB,hC,hl,hu⟩ := ih (X.erase x) (erase_ssubset hx) h
      have hbx (b : ℤ) (hb : b ∈ B) : b < x := by
        have hmem : b ∈ X.erase x := by rw [he]; exact mem_union_left _ hb
        obtain ⟨hne,hX⟩ := mem_erase.mp hmem
        exact lt_of_le_of_ne (le_max' X b hX) hne
      refine ⟨B,insert x C,c,?_,?_,hc,hB,?_,hl,hu⟩
      · rw [union_insert,← he,insert_erase hx]
      · apply disjoint_left.mpr
        intro a ha ha'
        rcases mem_insert.mp ha' with rfl|hh
        · exact lt_irrefl _ (hbx _ ha)
        · exact disjoint_left.mp hd ha hh
      · intro a ha
        rcases mem_insert.mp ha with rfl|hh
        · exact hbx _ hc
        · exact hC _ hh
    · refine ⟨X,∅,x,by simp,by simp,hx,fun a ha => le_max' X a ha,by simp,ht,?_⟩
      rw [← sum_erase_add _ _ hx]
      omega

private theorem cut_upper (B : Finset ℤ) (c : ℤ) (h : ∀ b ∈ B, b ≤ c) :
    (∑ b ∈ B, b) ≤ B.card * c := by
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum h : (∑ b ∈ B, b) ≤ ∑ _ ∈ B, c)

private theorem cut_lower (B : Finset ℤ) (c : ℤ) (h : ∀ b ∈ B, c < b) :
    (B.card : ℤ) * c ≤ ∑ b ∈ B, b := by
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (fun b hb => (h b hb).le) : (∑ _ ∈ B, c) ≤ ∑ b ∈ B, b)

private theorem cut_cardinal (B C D : Finset ℤ) (M N K c d r v : ℤ)
    (hc : 0 < c) (hcd : c ≤ d) (hn : K < N) (hm : N < M)
    (hB : ∀ b ∈ B, b ≤ c) (hC : ∀ b ∈ C, c < b ∧ b ≤ d) (hD : ∀ b ∈ D, d < b)
    (hb : (∑ b ∈ B, b) = M+r) (he : r+(∑ b ∈ C, b) = N+v)
    (hf : v+(∑ b ∈ D,b) = K) (hr : 0 < r)
    (ht : 10 ≤ B.card + C.card + D.card) :
    4 ≤ B.card ∧ ((r = v ∨ M+r = N+v) → 5 ≤ B.card ∧
      (B.card = 5 → 3 ≤ C.card ∧ (r = c → 3*c < M))) := by
  have hb' := cut_upper B c hB
  have hcl := cut_lower C c (fun b h => (hC b h).1)
  have hcu := cut_upper C d (fun b h => (hC b h).2)
  have hdl := cut_lower D d hD
  have hdl' := cut_lower D c (fun b h => hcd.trans_lt (hD b h))
  have hd := hc.trans_le hcd
  constructor
  · have hh : (C.card : ℤ) + D.card < B.card + (B.card : ℤ) := by
      apply lt_of_mul_lt_mul_right _ hc.le
      rw [add_mul,add_mul]
      omega
    omega
  · intro h
    have hcb : (C.card : ℤ) < B.card :=
      lt_of_mul_lt_mul_right (by omega) hc.le
    have hdc : (D.card : ℤ) < C.card :=
      lt_of_mul_lt_mul_right (by omega) hd.le
    refine ⟨by omega,?_⟩
    intro h5
    have h3 : 3 ≤ C.card := by omega
    refine ⟨h3,?_⟩
    have hplus (b : ℤ) (h : b ∈ C) : c+1 ≤ b := by have := (hC b h).1; omega
    have h3c := mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ C.card by omega)
      (show 0 ≤ c+1 by omega)
    have hh := (sum_le_sum hplus : (∑ _ ∈ C, (c+1)) ≤ ∑ b ∈ C, b)
    rw [sum_const,nsmul_eq_mul] at hh
    have h3c' := h3c.trans hh
    omega

private theorem second_cut (Y : Finset ℤ) (K N P r c : ℤ)
    (hy : ∀ b ∈ Y, c < b ∧ b ≤ P)
    (hk : 0 < K) (hn : K < N) (hrc : r ≤ c) (hcp : c ≤ P)
    (ht : r + (∑ b ∈ Y,b) = N + K) :
    ∃ (C D : Finset ℤ) (d v : ℤ), Y = C ∪ D ∧ c ≤ d ∧ d ≤ P ∧
      (∀ b ∈ C, c < b ∧ b ≤ d) ∧ (∀ b ∈ D, d < b) ∧
      r+(∑ b ∈ C, b) = N+v ∧ v+(∑ b ∈ D,b) = K ∧ 0 < v ∧ v ≤ d := by
  by_cases h : r ≤ N
  · obtain ⟨C,D,d,he,hd,hdC,hC,hD,hl,hu⟩ :=
      sharp_cut Y (N-r) (by omega) (by omega)
    have hCy (b : ℤ) (hb : b ∈ C) : c < b ∧ b ≤ P :=
      hy b (by rw [he]; exact mem_union_left _ hb)
    obtain ⟨hcd,hdp⟩ := hCy d hdC
    rw [he,sum_union hd] at ht
    exact ⟨C,D,d,r+(∑ b ∈ C, b)-N,he,hcd.le,hdp,
      fun b hb => ⟨(hCy b hb).1,hC b hb⟩,hD,by omega,by omega,by omega,by omega⟩
  · exact ⟨∅,Y,c,r-N,by simp,le_rfl,hcp,by simp,fun b hb => (hy b hb).1,
      by rw [sum_empty]; omega,by omega,by omega,by omega⟩

/-- Cut at the first positive partial sums exceeding M and M+N respectively. -/
theorem cuts (X : Finset ℤ) (M N K P : ℤ) (hx : ∀ x ∈ X, 0 < x ∧ x ≤ P)
    (hk : 0 < K) (hn : K < N) (hm : N < M) (hc : 10 ≤ X.card)
    (ht : ∑ x ∈ X, x = M+N+K) :
    ∃ (B C D : Finset ℤ) (c d r v : ℤ), X = B ∪ C ∪ D ∧ c ∈ B ∧ c ≤ d ∧ d ≤ P ∧
      (∀ b ∈ B, 0 < b ∧ b ≤ c) ∧ (∀ b ∈ C, c < b ∧ b ≤ d) ∧
      (∀ b ∈ D, d < b) ∧ (∑ b ∈ B, b) = M+r ∧ r+(∑ b ∈ C, b) = N+v ∧
      v+(∑ b ∈ D,b) = K ∧ 0 < r ∧ r ≤ c ∧ 0 < v ∧ v ≤ d ∧ 4 ≤ B.card ∧
      ((r = v ∨ M+r = N+v) → 5 ≤ B.card ∧ (B.card = 5 → 3 ≤ C.card ∧ (r = c → 3*c < M))) := by
  obtain ⟨B,Y,c,he,hd,hcB,hB,hY,hl,hu⟩ := sharp_cut X M (by omega) (by omega)
  have hBX (b : ℤ) (hb : b ∈ B) : 0 < b ∧ b ≤ P :=
    hx b (by rw [he]; exact mem_union_left _ hb)
  have hy (b : ℤ) (hb : b ∈ Y) : c < b ∧ b ≤ P :=
    ⟨hY b hb,(hx b (by rw [he]; exact mem_union_right _ hb)).2⟩
  obtain ⟨hc0,hcp⟩ := hBX c hcB
  let r := (∑ b ∈ B, b)-M
  have hb : (∑ b ∈ B, b) = M+r := by dsimp [r]; omega
  have hr : 0 < r := by omega
  have hrc : r ≤ c := by omega
  rw [he,sum_union hd] at ht
  obtain ⟨C,D,d,v,hy',hcd,hdp,hC,hD,hrv,hvk,hv,hvd⟩ :=
    second_cut Y K N P r c hy hk hn hrc hcp (by omega)
  have he' : X = B ∪ C ∪ D := by rw [he,hy',union_assoc]
  have hc' : 10 ≤ B.card + C.card + D.card := by
    rw [he'] at hc
    exact (hc.trans (card_union_le _ _)).trans (Nat.add_le_add_right (card_union_le _ _) _)
  exact ⟨B,C,D,c,d,r,v,he',hcB,hcd,hdp,fun b hb => ⟨(hBX b hb).1,hB b hb⟩,
    hC,hD,hb,hrv,hvk,hr,hrc,hv,hvd,
    cut_cardinal B C D M N K c d r v hc0 hcd hn hm hB hC hD hb hrv hvk hr hc'⟩

end Graham.ThreeNegative

namespace Graham.ThreeNegative
open Finset

/-- Choose the new label at the first cut. If none changes the
coinciding endpoints, the middle block is exactly {M}, the last block
is empty, and the first cut has magnitude N. -/
theorem choice (B C D : Finset ℤ) (M N K c d r v : ℤ)
    (hk : 0 < K) (hn : K < N) (hm : N < M) (hcd : c ≤ d)
    (hC : ∀ b ∈ C, c < b ∧ b ≤ d) (hD : ∀ b ∈ D, d < b)
    (hs : r+(∑ b ∈ C, b) = N+v) (ht : v+(∑ b ∈ D,b) = K)
    (hr : 0 < r) (hrc : r ≤ c) (hv : 0 < v) (he : r = v ∨ M+r = N+v)
    (h5 : B.card = 5 → 3 ≤ C.card ∧ (r = c → 3*c < M)) :
    (∃ z ∈ C, r+z-c ≠ v ∧ (B.card = 5 → z ≠ v ∧ (r = c → 3*c < M))) ∨
      (C = {M} ∧ D = ∅ ∧ c = N ∧ M < N+K) := by
  by_cases hb : B.card = 5
  · obtain ⟨hsize,hlt⟩ := h5 hb
    have hsub : ¬ C ⊆ ({v, v+c-r} : Finset ℤ) := by
      intro h
      have hle := (card_le_card h).trans (card_insert_le _ _)
      rw [card_singleton] at hle
      omega
    obtain ⟨z,hz,hex⟩ := not_subset.mp hsub
    simp only [mem_insert, mem_singleton, not_or] at hex
    exact .inl ⟨z,hz,by omega,fun _ => ⟨hex.1,hlt⟩⟩
  by_cases hpick : ∃ z ∈ C, r+z-c ≠ v
  · obtain ⟨z,hz,hne⟩ := hpick
    exact .inl ⟨z,hz,hne,fun h => (hb h).elim⟩
  have hall (z : ℤ) (hz : z ∈ C) : r+z-c = v :=
    by_contra fun h => hpick ⟨z,hz,h⟩
  have hne : C.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hs
    rcases he with h|h <;> omega
  obtain ⟨z,hz⟩ := hne
  have hzv := hall z hz
  obtain ⟨hzc,hzd⟩ := hC z hz
  have hc : C = {z} := by
    ext x
    rw [mem_singleton]
    exact ⟨fun hx => by have := hall x hx; omega, fun h => h.symm ▸ hz⟩
  rw [hc,sum_singleton] at hs
  have hcN : c = N := by omega
  have hzM : z = M := by rcases he with h|h <;> omega
  have hd : D = ∅ := by
    by_contra h
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
    have hdx := hD x hx
    have hle : x ≤ ∑ y ∈ D, y := single_le_sum (f := fun y => y)
      (fun y hy => ((hr.le.trans hrc).trans hcd).trans (hD y hy).le) hx
    omega
  rw [hd,sum_empty] at ht
  exact .inr ⟨by rw [hc,hzM],hd,hcN,by omega⟩

end Graham.ThreeNegative

namespace Graham.ThreeNegative
open Finset TwoNegative

/-- In the exceptional case the small positive steps sum to K. After their
ascent, the successive vertices are K+N, N, M+N, M, and finally zero. -/
theorem singleton (B : Finset ℤ) (M N K P : ℤ)
    (hB : ∀ b ∈ B, 0 < b ∧ b < N) (hk : 0 < K) (hn : K < N) (hm : N < M)
    (hmp : M ≤ P) (hs : (∑ b ∈ B,b) = K) (hlt : M < N+K) :
    ∃ l : List ℤ, l.Nodup ∧
      l.toFinset = insert (-M) (insert (-N) (insert (-K) (insert M (insert N B)))) ∧
      (∀ i : ℕ, 0 ≤ (l.take i).sum ∧ (l.take i).sum ≤ M+P) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ l.length → 1 ≤ j → j ≤ l.length →
        (l.take i).sum = (l.take j).sum → i=j) := by
  let u := B.toList
  have hud : u.Nodup := B.nodup_toList
  have hus : u.toFinset = B := B.toList_toFinset
  have hu : ∀ x ∈ u, 0 < x ∧ x < N :=
    fun x hx => hB x (hus ▸ List.mem_toFinset.mpr hx)
  have hp : ∀ x ∈ u, 0 < x := fun x hx => (hu x hx).1
  have ht : u.sum = K := by
    have e : (∑ x ∈ u.toFinset, x) = u.sum := by
      simpa using List.sum_toFinset (fun x => x) hud
    rwa [hus,hs,eq_comm] at e
  let w := u ++ [N,-K,M,-N]
  have hw : w.sum = M := by
    simp only [w,List.sum_append,ht,List.sum_cons,List.sum_nil]
    omega
  have low (i : ℕ) (hi : i ≤ u.length) : (w.take i).sum = (u.take i).sum := by
    exact congrArg List.sum (List.take_append_of_le_length hi)
  have high (i : ℕ) (hi : u.length < i) :
      (i = u.length+1 ∧ (w.take i).sum = K+N) ∨
      (i = u.length+2 ∧ (w.take i).sum = N) ∨
      (i = u.length+3 ∧ (w.take i).sum = M+N) ∨
      (u.length+4 ≤ i ∧ (w.take i).sum = M) := by
    by_cases h : u.length+4 ≤ i
    · exact .inr (.inr (.inr ⟨h,by rw [List.take_of_length_le (by simpa [w] using h),hw]⟩))
    unfold w
    rw [List.take_append,List.take_of_length_le hi.le,List.sum_append,ht]
    have h' : i-u.length = 1 ∨ i-u.length = 2 ∨ i-u.length = 3 := by omega
    rcases h' with e|e|e <;> rw [e] <;> simp only [List.take_succ_cons,List.take_zero,
      List.sum_cons,List.sum_nil] <;> omega
  have hb : ∀ i : ℕ, 0 ≤ (w.take i).sum ∧ (w.take i).sum ≤ M+P := by
    intro i
    rcases le_or_gt i u.length with h|h
    · rw [low i h]
      have := partial_bounds u hp i
      omega
    · have := high i h
      omega
  have hi : ∀ i j : ℕ, i ≤ w.length → j ≤ w.length →
      (w.take i).sum = (w.take j).sum → i=j := by
    intro i j hi hj he
    have hwlen : w.length = u.length+4 := by simp [w]
    rcases le_or_gt i u.length with a|a <;> rcases le_or_gt j u.length with b|b
    · rw [low i a,low j b] at he
      exact partial_inj u hp i j a b he
    · rw [low i a] at he
      have := partial_bounds u hp i
      have := high j b
      omega
    · rw [low j b] at he
      have := partial_bounds u hp j
      have := high i a
      omega
    · have := high i a
      have := high j b
      omega
  refine ⟨w ++ [-M],?_,?_,close_path w M (M+P) (by omega) hw hb hi⟩
  · unfold w
    rw [List.append_assoc]
    refine List.nodup_append.mpr ⟨hud,?_,?_⟩
    · simp [List.nodup_cons]
      omega
    · intro x hx y hy e
      have := hu x hx
      simp at hy
      omega
  · unfold w
    rw [List.toFinset_append,List.toFinset_append,hus]
    ext x
    simp only [mem_union,mem_insert,List.mem_toFinset,List.mem_cons,List.not_mem_nil]
    tauto

end Graham.ThreeNegative

/-!
Concatenate three increasing runs separated by negative steps. The
runs may end in any order, provided each stays below the common height
bound and their vertex sets are pairwise disjoint.
-/
namespace Graham.ThreeNegative
open TwoNegative

private theorem after_drop (u w : List ℤ) (M r : ℤ)
    (hus : u.sum = M+r) (i : ℕ) (hi : u.length < i) :
    ((u ++ -M :: w).take i).sum = r + (w.take (i-u.length-1)).sum := by
  obtain ⟨k,hk⟩ : ∃ k, i-u.length = k+1 := ⟨i-u.length-1,by omega⟩
  rw [List.take_append, List.take_of_length_le hi.le, hk, List.take_succ_cons,
    Nat.add_sub_cancel, List.sum_append, List.sum_cons]
  omega

private theorem extend_run (u w : List ℤ) (M r H : ℤ)
    (hw : ∀ a ∈ w, 0 < a) (hus : u.sum = M+r) (hr : 0 < r)
    (hend : r+w.sum ≤ H)
    (hbound : ∀ i : ℕ, 0 ≤ (u.take i).sum ∧ (u.take i).sum ≤ H)
    (hinj : ∀ i j : ℕ, i ≤ u.length → j ≤ u.length →
      (u.take i).sum = (u.take j).sum → i=j)
    (sep : ∀ i j : ℕ, (u.take i).sum ≠ r + (w.take j).sum) :
    (∀ i : ℕ, 0 ≤ ((u ++ -M :: w).take i).sum ∧ ((u ++ -M :: w).take i).sum ≤ H) ∧
    ∀ i j : ℕ, i ≤ (u ++ -M :: w).length → j ≤ (u ++ -M :: w).length →
      ((u ++ -M :: w).take i).sum = ((u ++ -M :: w).take j).sum → i=j := by
  have E := after_drop u w M r hus
  constructor
  · intro i
    rcases le_or_gt i u.length with hi|hi
    · rw [List.take_append_of_le_length hi]
      exact hbound i
    · rw [E i hi]
      have := partial_bounds w hw (i-u.length-1)
      omega
  · intro i j hi hj he
    simp only [List.length_append, List.length_cons] at hi hj
    rcases le_or_gt i u.length with a|a <;> rcases le_or_gt j u.length with b|b
    · rw [List.take_append_of_le_length a, List.take_append_of_le_length b] at he
      exact hinj i j a b he
    · rw [List.take_append_of_le_length a, E j b] at he
      exact (sep i (j-u.length-1) he).elim
    · rw [E i a, List.take_append_of_le_length b] at he
      exact (sep j (i-u.length-1) he.symm).elim
    · rw [E i a, E j b] at he
      have := partial_inj w hw (i-u.length-1) (j-u.length-1)
        (by omega) (by omega) (add_left_cancel he)
      omega

/-- The order u, −M, w, −N, z, −K has distinct nonempty prefix sums.
Its last step returns to zero. -/
theorem join (X : Finset ℤ) (M N K P r v : ℤ) (u w z : List ℤ)
    (hu : ∀ x ∈ u, 0 < x) (hw : ∀ x ∈ w, 0 < x) (hz : ∀ x ∈ z, 0 < x)
    (hnd : (u ++ w ++ z).Nodup) (hset : (u ++ w ++ z).toFinset = X)
    (hM : 0 < M) (hN : 0 < N) (hK : 0 < K)
    (hMN : M ≠ N) (hMK : M ≠ K) (hNK : N ≠ K)
    (hr : 0 < r) (hv : 0 < v)
    (hus : u.sum = M+r) (hws : r+w.sum = N+v) (hzs : v+z.sum = K)
    (hrP : r ≤ P) (hNv : N+v ≤ M+P) (hKP : K ≤ M+P)
    (sepUW : ∀ i j : ℕ, (u.take i).sum ≠ r + (w.take j).sum)
    (sepUZ : ∀ i j : ℕ, (u.take i).sum ≠ v + (z.take j).sum)
    (sepWZ : ∀ i j : ℕ, r + (w.take i).sum ≠ v + (z.take j).sum) :
    ∃ l : List ℤ, l.Nodup ∧ l.toFinset = insert (-M) (insert (-N) (insert (-K) X)) ∧
      (∀ i : ℕ, 0 ≤ (l.take i).sum ∧ (l.take i).sum ≤ M+P) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ l.length → 1 ≤ j → j ≤ l.length →
        (l.take i).sum = (l.take j).sum → i=j) := by
  let a := u ++ -M :: w
  let c := a ++ -N :: z
  have ha : a.sum = N+v := by
    unfold a
    rw [List.sum_append, List.sum_cons]
    omega
  have hc : c.sum = K := by
    unfold c
    rw [List.sum_append, List.sum_cons]
    omega
  have sep : ∀ i j : ℕ, (a.take i).sum ≠ v + (z.take j).sum := by
    intro i j
    unfold a
    rcases le_or_gt i u.length with hi|hi
    · rw [List.take_append_of_le_length hi]
      exact sepUZ i j
    · rw [after_drop u w M r hus i hi]
      exact sepWZ (i-u.length-1) j
  have huB : ∀ i : ℕ, 0 ≤ (u.take i).sum ∧ (u.take i).sum ≤ M+P := by
    intro i
    have := partial_bounds u hu i
    omega
  obtain ⟨haB,haI⟩ := extend_run u w M r (M+P) hw hus hr (by omega) huB
    (partial_inj u hu) sepUW
  obtain ⟨hcB,hcI⟩ := extend_run a z N v (M+P) hz ha hv (by omega) haB haI sep
  have perm : (c ++ [-K]).Perm (-K :: -N :: -M :: (u ++ w ++ z)) := by
    refine (List.perm_append_singleton (-K) c).trans (List.Perm.cons _ ?_)
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    exact (List.perm_middle (a := -M) (l₁ := u) (l₂ := w)).append_right z
  refine ⟨c ++ [-K], perm.symm.nodup ?_, ?_, close_path c K (M+P) hK hc hcB hcI⟩
  · have hnot (t : ℤ) (ht : 0 < t) : -t ∉ u ++ w ++ z := by
      intro h
      simp only [List.mem_append] at h
      rcases h with (h|h)|h
      · have := hu _ h
        omega
      · have := hw _ h
        omega
      · have := hz _ h
        omega
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨hnot M hM,hnd⟩⟩⟩
    · rw [List.mem_cons, List.mem_cons]
      exact not_or.mpr ⟨by omega, not_or.mpr ⟨by omega,hnot K hK⟩⟩
    · rw [List.mem_cons]
      exact not_or.mpr ⟨by omega,hnot N hN⟩
  · rw [← hset]
    ext x
    simp only [List.mem_toFinset, perm.mem_iff, Finset.mem_insert, List.mem_cons]
    tauto

end Graham.ThreeNegative

namespace Graham.ThreeNegative
open Finset TwoNegative

private theorem run_data (u : List ℤ) (d x : ℤ) (hd : 0 ≤ d)
    (hu : ∀ a ∈ u, d < a) :
    let F (z : ℤ) := ∃ i : ℕ, x + (u.take i).sum = z
    (∀ i j, F i → F j → i < j → i+d < j) ∧
    (∀ i, F i → x ≤ i ∧ i ≤ x + u.sum) ∧
    (∀ i, F i → i ≠ x → x+d < i) := by
  intro F
  have trunc {z} (h : F z) : ∃ i ≤ u.length, x + (u.take i).sum = z := by
    obtain ⟨i,rfl⟩ := h
    rcases le_total i u.length with hi|hi
    · exact ⟨i,hi,rfl⟩
    · exact ⟨u.length,le_rfl,by rw [List.take_length,List.take_of_length_le hi]⟩
  have gap : ∀ i j, F i → F j → i < j → i+d < j := by
    intro i j hi hj hij
    obtain ⟨a,ha,rfl⟩ := trunc hi
    obtain ⟨b,hb,rfl⟩ := trunc hj
    rcases lt_trichotomy a b with h|rfl|h
    · have := prefix_gap u d hd hu a b h hb
      omega
    · omega
    · have := prefix_gap u d hd hu b a h ha
      omega
  have bounds : ∀ i, F i → x ≤ i ∧ i ≤ x + u.sum := by
    rintro i ⟨j,rfl⟩
    have := partial_bounds u (fun a h => hd.trans_lt (hu a h)) j
    omega
  refine ⟨gap,bounds,?_⟩
  intro i hi hne
  exact gap x i ⟨0,by simp⟩ hi (lt_of_le_of_ne (bounds i hi).1 hne.symm)

private theorem list_total {u : List ℤ} {B : Finset ℤ} (h : u.Nodup) (hs : u.toFinset = B) :
    (∑ b ∈ B,b) = u.sum := by
  rw [← hs]
  simpa using List.sum_toFinset (fun b => b) h

/-- Order the final run first, then the middle one, then the first.
After exchanging a label, the first block may have one extra large step. -/
theorem plan (X B C D : Finset ℤ) (M N K P t d r v : ℤ)
    (hX : X = B ∪ C ∪ D) (hBC : Disjoint B C)
    (hk : 0 < K) (hn : K < N) (hm : N < M)
    (ht : 0 ≤ t) (htd : t ≤ d) (hdP : d ≤ P)
    (hB : ∀ b ∈ B, 0 < b ∧ b ≤ d)
    (hC : ∀ b ∈ C, t < b ∧ b ≤ d) (hD : ∀ b ∈ D, d < b)
    (sb : (∑ b ∈ B, b) = M+r) (sc : r+(∑ b ∈ C,b) = N+v) (sd : v+(∑ b ∈ D,b) = K)
    (hr : 0 < r) (hrd : r ≤ d) (hv : 0 < v) (hvd : v ≤ d)
    (hne : r ≠ v) (hne' : M+r ≠ N+v)
    (hform : (4 ≤ B.card ∧ (∀ b ∈ B, b ≤ t)) ∨
      (∃ (S : Finset ℤ) (z : ℤ), B = insert z S ∧ (∀ b ∈ S, b ≤ t) ∧ t+1 < z ∧
        4 ≤ S.card ∧ (S.card = 4 → z ≠ v ∧
          ((r < z ∧ z ≤ r+t) ∨ (r = z ∧ t+1 ≤ v ∧ 3*(t+1) < ∑ b ∈ S,b))))) :
    ∃ l : List ℤ, l.Nodup ∧ l.toFinset = insert (-M) (insert (-N) (insert (-K) X)) ∧
      (∀ i : ℕ, 0 ≤ (l.take i).sum ∧ (l.take i).sum ≤ M+P) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ l.length → 1 ≤ j → j ≤ l.length →
        (l.take i).sum = (l.take j).sum → i=j) := by
  let a := D.toList
  have ha : a.Nodup := D.nodup_toList
  have ea : a.toFinset = D := D.toList_toFinset
  have ha' : ∀ x ∈ a, d < x := fun x h => hD x (ea ▸ List.mem_toFinset.mpr h)
  let F (y : ℤ) := ∃ i : ℕ, v + (a.take i).sum = y
  obtain ⟨fGap,fb,fAway⟩ := run_data a d v (by omega) ha'
  rw [list_total ha ea] at sd
  have fa : ∀ i, F i → v ≤ i ∧ i < N := by
    intro i h
    have := fb i h
    omega
  have fr : ¬ F r := by
    intro h
    have := fAway r h hne
    omega
  obtain ⟨w, hw, ew, clearW⟩ := middle_chain C d r M N v F
    (fun x h => ⟨ht.trans_lt (hC x h).1, (hC x h).2⟩) fGap fa hr hv hm (by omega) sc fr (by omega)
  rw [list_total hw ew] at sc
  let G (y : ℤ) := ∃ i : ℕ, r + (w.take i).sum = y
  have hw' : ∀ x ∈ w, t < x := fun x h => (hC x (ew ▸ List.mem_toFinset.mpr h)).1
  obtain ⟨gGap,gb,gAway⟩ := run_data w t r ht hw'
  have gap : ∀ i j, F i → F j → i < j → i+t < j := by
    intro i j hi hj hij
    exact lt_of_le_of_lt (by omega) (fGap i j hi hj hij)
  have st : ¬ (F 0 ∨ G 0) := by
    rintro (h|h)
    · exact hv.not_ge (fb 0 h).1
    · exact hr.not_ge (gb 0 h).1
  have en : ¬ (F (∑ b ∈ B,b) ∨ G (∑ b ∈ B,b)) := by
    rw [sb]
    rintro (h|⟨j,e⟩)
    · have := fa _ h
      omega
    · exact clearW j (.inr e)
  obtain ⟨u, hu, eu, clearU⟩ :
      ∃ u : List ℤ, u.Nodup ∧ u.toFinset = B ∧
        ∀ i : ℕ, ¬ (F (u.take i).sum ∨ G (u.take i).sum) := by
    rcases hform with ⟨hc,hs⟩|⟨S,z,e,hs,hz,hc,h4⟩
    · simpa only [zero_add] using two_chains B t 0 F G
        (fun x h => ⟨(hB x h).1, hs x h⟩) gap gGap st (by simpa only [zero_add] using en) hc
    · subst B
      have hzs : z ∉ S := fun h => by have := hs z h; omega
      rw [sum_insert hzs] at en
      apply front S (t+1) z F G
        (fun x h => ⟨(hB x (mem_insert_of_mem h)).1, by have := hs x h; omega⟩)
        (by simpa only [add_sub_cancel_right] using gap)
        (by simpa only [add_sub_cancel_right] using gGap) st en hz hc
      intro h
      obtain ⟨h1,h2⟩ := h4 h
      have hd := (hB z (mem_insert_self ..)).2
      rcases h2 with ⟨h2,h3⟩|⟨h2,h3,h4'⟩
      · left
        rintro (h|h)
        · have := fAway z h h1
          omega
        · exact h3.not_gt (gAway z h h2.ne')
      · refine .inr ⟨h4',?_,?_⟩
        · intro b hb e
          have := hs b hb
          rcases e with e|e
          · have := fb b e
            omega
          · have := gb b e
            omega
        · intro b hb e
          have hbt := hs b hb
          have hp := (hB b (mem_insert_of_mem hb)).1
          have := gAway (z+b) e (by omega)
          omega
  rw [list_total hu eu] at sb
  have hu' (x : ℤ) (h : x ∈ u) := hB x (eu ▸ List.mem_toFinset.mpr h)
  have hw'' (x : ℤ) (h : x ∈ w) := hC x (ew ▸ List.mem_toFinset.mpr h)
  refine join X M N K P r v u w a (fun x h => (hu' x h).1)
    (fun x h => ht.trans_lt (hw' x h)) (fun x h => (ht.trans htd).trans_lt (ha' x h))
    ?_ ?_ (by omega) (by omega) hk hm.ne' (by omega) hn.ne' hr hv sb sc sd
    (by omega) (by omega) (by omega) ?_ ?_ ?_
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hu,hw,?_⟩,ha,?_⟩
    · intro x hx y hy e
      subst y
      exact disjoint_left.mp hBC (eu ▸ List.mem_toFinset.mpr hx) (ew ▸ List.mem_toFinset.mpr hy)
    · intro x hx y hy e
      subst y
      apply (ha' x hy).not_ge
      rcases List.mem_append.mp hx with h|h
      · exact (hu' x h).2
      · exact (hw'' x h).2
  · rw [List.toFinset_append,List.toFinset_append,eu,ew,ea,hX]
  · exact fun i j he => clearU i (.inr ⟨j,he.symm⟩)
  · exact fun i j he => clearU i (.inl ⟨j,he.symm⟩)
  · exact fun i j he => clearW i (.inl ⟨j,he.symm⟩)

end Graham.ThreeNegative
namespace Graham.ThreeNegative
open Finset

/-- Cut the positive steps into three increasing runs. If two starting or
ending vertices coincide, exchange the largest step of the first run with a
suitable step of the middle run, or use the exceptional singleton order. -/
theorem three_negative (X : Finset ℤ) (M N K P : ℤ)
    (hx : ∀ x ∈ X, 0 < x ∧ x ≤ P) (hk : 0 < K) (hn : K < N) (hm : N < M)
    (hc : 10 ≤ X.card) (ht : ∑ x ∈ X, x = M+N+K) :
    ∃ l : List ℤ, l.Nodup ∧ l.toFinset = insert (-M) (insert (-N) (insert (-K) X)) ∧
      (∀ i : ℕ, 0 ≤ (l.take i).sum ∧ (l.take i).sum ≤ M+P) ∧
      (∀ i j : ℕ, 1 ≤ i → i ≤ l.length → 1 ≤ j → j ≤ l.length →
        (l.take i).sum = (l.take j).sum → i=j) := by
  obtain ⟨B,C,D,c,d,r,v,hX,hcB,hcd,hdP,hB,hC,hD,sb,sc,sd,hr,hrc,hv,hvd,h4,hex⟩ :=
    cuts X M N K P hx hk hn hm hc ht
  have hc0 := (hB c hcB).1
  have hBC : Disjoint B C := disjoint_left.mpr fun b hb hb' =>
    (not_lt_of_ge (hB b hb).2) (hC b hb').1
  by_cases he : r = v ∨ M+r = N+v
  case neg =>
    exact plan X B C D M N K P c d r v hX hBC hk hn hm hc0.le hcd hdP
      (fun b hb => ⟨(hB b hb).1,(hB b hb).2.trans hcd⟩) hC hD
      sb sc sd hr (hrc.trans hcd) hv hvd (not_or.mp he).1 (not_or.mp he).2
      (Or.inl ⟨h4,fun b hb => (hB b hb).2⟩)
  obtain ⟨h5,h5'⟩ := hex he
  have hsmall (b : ℤ) (hb : b ∈ B.erase c) : 0 < b ∧ b < c := by
    obtain ⟨hbc,hb'⟩ := mem_erase.mp hb
    exact ⟨(hB b hb').1,lt_of_le_of_ne (hB b hb').2 hbc⟩
  rcases choice B C D M N K c d r v hk hn hm hcd hC hD sc sd hr hrc hv he h5' with
    ⟨z,hz,hne,hz5⟩ | ⟨hCM,hD0,hcN,hlt⟩
  · obtain ⟨hcz,hzd⟩ := hC z hz
    let u := r+z-c
    have hu : 0 < u := by omega
    have hud : u ≤ d := by omega
    have hX' : X = insert z (B.erase c) ∪ insert c (C.erase z) ∪ D := by
      calc
        X = B ∪ C ∪ D := hX
        _ = insert c (B.erase c) ∪ insert z (C.erase z) ∪ D := by
          rw [insert_erase hcB, insert_erase hz]
        _ = _ := by
          ext x
          simp only [mem_union,mem_insert]
          simp only [or_assoc, or_left_comm, or_comm]
    have hBC' : Disjoint (insert z (B.erase c)) (insert c (C.erase z)) := by
      apply disjoint_left.mpr
      intro b hb hb'
      simp only [mem_insert,mem_erase] at hb hb'
      rcases hb with rfl|⟨hbc,hb⟩
      · exact hb'.elim (fun e => by omega) (fun hh => hh.1 rfl)
      · exact hb'.elim hbc (fun hh => disjoint_left.mp hBC hb hh.2)
    have hB' (b : ℤ) (hb : b ∈ insert z (B.erase c)) : 0 < b ∧ b ≤ d := by
      rcases mem_insert.mp hb with rfl|hb
      · omega
      obtain ⟨h₁,h₂⟩ := hsmall b hb
      omega
    have hC' (b : ℤ) (hb : b ∈ insert c (C.erase z)) : c-1 < b ∧ b ≤ d := by
      rcases mem_insert.mp hb with rfl|hb
      · omega
      obtain ⟨h₁,h₂⟩ := hC b (mem_of_mem_erase hb)
      omega
    have sb' : (∑ b ∈ insert z (B.erase c), b) = M+u := by
      have hzb : z ∉ B.erase c := fun h => disjoint_left.mp hBC (mem_of_mem_erase h) hz
      rw [sum_insert hzb, sum_erase_eq_sub (f := fun b => b) hcB,sb]
      omega
    have sc' : u + (∑ b ∈ insert c (C.erase z), b) = N+v := by
      have hcc : c ∉ C.erase z := fun h => disjoint_left.mp hBC hcB (mem_of_mem_erase h)
      rw [sum_insert hcc, sum_erase_eq_sub (f := fun b => b) hz]
      omega
    refine plan X _ _ D M N K P (c-1) d u v hX' hBC' hk hn hm (by omega) (by omega)
      hdP hB' hC' hD sb' sc' sd hu hud hv hvd hne (by omega) (Or.inr ?_)
    have hsize := card_erase_of_mem hcB
    refine ⟨B.erase c,z,rfl,?_,by omega,by omega,?_⟩
    · intro b hb
      have := (hsmall b hb).2
      omega
    · intro heq
      obtain ⟨hzv,hr'⟩ := hz5 (by omega)
      refine ⟨hzv,?_⟩
      rcases lt_or_eq_of_le hrc with h|h
      · exact .inl ⟨by omega,by omega⟩
      · have := hr' h
        right
        rw [sum_erase_eq_sub (f := fun b => b) hcB,sb]
        omega
  · have hmp := (hC M (by simp [hCM])).2.trans hdP
    have hK : (∑ b ∈ B.erase c,b) = K := by
      rw [sum_erase_eq_sub (f := fun b => b) hcB,sb]
      rw [hCM,sum_singleton] at sc
      rw [hD0,sum_empty] at sd
      omega
    have hX' : X = insert M (insert N (B.erase c)) := by
      rw [hX,hCM,hD0,union_empty,← hcN,insert_erase hcB]
      ext b
      simp
    rw [hX']
    exact Graham.ThreeNegative.singleton (B.erase c) M N K P
      (fun b hb => by rw [← hcN]; exact hsmall b hb) hk hn hm hmp hK hlt

end Graham.ThreeNegative

namespace Graham
open Finset OMA.S_erdos_475

/-- Turn the three largest residues into negative steps. The remaining
positive steps are strictly below the smallest of those three residues. -/
theorem lift_three
    {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (h0 : 0 ∉ A) (hn : 13 ≤ A.card) (hs : ∑ x ∈ A, x.val = 3*p) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  obtain ⟨c,hc,hcmax⟩ := A.exists_max_image ZMod.val (card_pos.mp (by omega))
  obtain ⟨b,hb,hbmax⟩ := (A.erase c).exists_max_image ZMod.val
    (card_pos.mp (by rw [card_erase_of_mem hc]; omega))
  obtain ⟨a,ha,hamax⟩ := ((A.erase c).erase b).exists_max_image ZMod.val
    (card_pos.mp (by rw [card_erase_of_mem hb,card_erase_of_mem hc]; omega))
  have hbc : b.val < c.val := lt_of_le_of_ne (hcmax b (mem_of_mem_erase hb))
    (fun e => (mem_erase.mp hb).1 (ZMod.val_injective p e))
  have hab : a.val < b.val := lt_of_le_of_ne (hbmax a (mem_of_mem_erase ha))
    (fun e => (mem_erase.mp ha).1 (ZMod.val_injective p e))
  let M : ℤ := p - (a.val : ℤ)
  let N : ℤ := p - (b.val : ℤ)
  let K : ℤ := p - (c.val : ℤ)
  let P : ℤ := (a.val : ℤ) - 1
  have hK : 0 < K := by unfold K; have := c.val_lt; omega
  have hN : K < N := by unfold K N; omega
  have hM : N < M := by unfold M N; omega
  have hP : M+P < p := by unfold M P; omega
  let f (z : ZMod p) : ℤ := z.val
  have hf : Function.Injective f := by
    intro x y he
    exact ZMod.val_injective p (Nat.cast_inj.mp he)
  let B := ((A.erase c).erase b).erase a
  let X := B.image f
  have hcard : 10 ≤ X.card := by
    unfold X B
    rw [card_image_of_injective _ hf,card_erase_of_mem ha,card_erase_of_mem hb,card_erase_of_mem hc]
    omega
  have hx : ∀ x ∈ X, 0 < x ∧ x ≤ P := by
    intro x h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hne,hez⟩ := mem_erase.mp hz
    have hlt : z.val < a.val := lt_of_le_of_ne (hamax z hez)
      (fun e => hne (ZMod.val_injective p e))
    have hpos := (ZMod.val_ne_zero z).mpr
      (show z ≠ 0 from fun e => h0 (e ▸ mem_of_mem_erase (mem_of_mem_erase hez)))
    unfold f P
    omega
  have ht : ∑ x ∈ X, x = M+N+K := by
    unfold X
    rw [sum_image hf.injOn]
    unfold f
    rw [← Nat.cast_sum]
    have ht' : (∑ z ∈ B, z.val) + a.val + b.val + c.val = 3*p := by
      unfold B
      rw [sum_erase_add _ _ ha,sum_erase_add _ _ hb,sum_erase_add _ _ hc,hs]
    unfold M N K
    omega
  obtain ⟨l,hl,hset,hbnd,hvalid⟩ := ThreeNegative.three_negative X M N K P hx hK hN hM hcard ht
  refine lift_bounded l (-M) 0 hl ?_ ?_ (fun i _ _ => by have := hbnd i; omega) hvalid
  · have hma : ((-M : ℤ) : ZMod p) = a := by simp [M]
    have hnb : ((-N : ℤ) : ZMod p) = b := by simp [N]
    have hkc : ((-K : ℤ) : ZMod p) = c := by simp [K]
    have hX : X.image (Int.cast : ℤ → ZMod p) = B := by
      unfold X
      rw [image_image]
      simp [Function.comp_def,f]
    rw [hset,image_insert,image_insert,image_insert,hma,hnb,hkc,hX,
      insert_comm b c,insert_comm a c,insert_comm a b]
    unfold B
    rw [insert_erase ha,insert_erase hb,insert_erase hc]
  · intro x h
    have h' := List.mem_toFinset.mpr h
    rw [hset,mem_insert,mem_insert,mem_insert] at h'
    rcases h' with rfl|rfl|rfl|h'
    · omega
    · omega
    · omega
    · have := hx x h'
      omega

end Graham

open Graham


/-!
## Interlacing a shortest block with a minimal complement

Fix an ordering L of a shortest zero-sum subset B and call its first
step a. Write b(i) for its prefix sums and h for its length. Suppose
C is the complement and is minimal zero-sum. Reserve any c from C.
We will order the other elements of C as v, then use a, c and the tail
of L. After v the new vertices are a-c and the positive-index prefix
sums of L. Minimality of C keeps v simple. We must avoid these later
vertices while building v from right to left.

With r unused labels, deleting t leaves a set with sum equal to the
next prefix sum we are fixing. Only b(i) with i < r can occur, since a
shorter representation would join with the complementary suffix of L
to violate minimality of h. Thus there are at most r forbidden values.
A position is dead if all r moves hit them. Two different deletions
cannot both lead to dead positions, by summing the sets of moves.
If one safe deletion t would lead to a dead position, we find a second
safe choice by translating the new forbidden set by t.
-/
namespace Graham.Block
open OMA.S_erdos_475 Finset
variable {p : ℕ} [Fact p.Prime]

theorem ban_card (b : ℕ → ZMod p) (c : ZMod p) (h r : ℕ) (hr : 1 ≤ r) :
    ((insert (b 1 - c) ((Icc 1 (min (r-1) (h-1))).image b))).card ≤ r := by
  apply (card_insert_le _ _).trans
  apply (Nat.add_le_add_right card_image_le 1).trans
  rw [Nat.card_Icc]
  omega

theorem moves_card (R : Finset (ZMod p)) : ((R.image (fun w => (∑ x ∈ R, x) - w))).card = R.card := by
  exact card_image_of_injective R (fun _ _ h => sub_right_inj.mp h)

private theorem pick_moves_sum (R : Finset (ZMod p)) :
    (∑ x ∈ (R.image (fun w => (∑ x ∈ R, x) - w)), x) = ((R.card : ZMod p)-1) * ∑ x ∈ R, x := by
  rw [sum_image (by intro a _ b _ he; exact sub_right_inj.mp he), sum_sub_distrib,
    sum_const, nsmul_eq_mul, sub_mul, one_mul]

/-- At sizes strictly between one and p, the set of moves determines the
sum of the original set. In particular two distinct deletions cannot both
leave the same forbidden set of moves. -/
private theorem pick_moves_unique {R S : Finset (ZMod p)}
    (hr : 2 ≤ R.card) (hp : R.card < p) (hc : R.card = S.card)
    (he : (R.image (fun w => (∑ x ∈ R, x) - w)) = (S.image (fun w => (∑ x ∈ S, x) - w))) : (∑ x ∈ R, x) = ∑ x ∈ S, x := by
  have hn : (R.card : ZMod p)-1 ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_sub (show 1 ≤ R.card by omega)]
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  apply mul_left_cancel₀ hn
  rw [← pick_moves_sum, hc, ← pick_moves_sum, he]

/-- A safe move that leaves a dead position can be exchanged for a
different safe move. The two resulting positions have different sums. -/
theorem pick {b : ℕ → ZMod p} {c : ZMod p} {h : ℕ}
    {R : Finset (ZMod p)} (hr : 2 ≤ R.card) (hp : R.card < p)
    (hgood : ¬ (2 ≤ R.card ∧ (R.image (fun w => (∑ x ∈ R, x) - w)) =
        (insert (b 1 - c) ((Icc 1 (min (R.card-1) (h-1))).image b))))
    (hne : ∀ t ∈ R, 3 ≤ R.card →
      ∃ z ∈ (insert (b 1 - c) ((Icc 1 (min ((R.card-1)-1) (h-1))).image b)), z + t ∉ (insert (b 1 - c) ((Icc 1 (min (R.card-1) (h-1))).image b))) :
    ∃ t ∈ R, ((∑ x ∈ R, x) - t) ∉ (insert (b 1 - c) ((Icc 1 (min (R.card-1) (h-1))).image b)) ∧ ¬ (2 ≤ (R.erase t).card ∧ ((R.erase t).image (fun w => (∑ x ∈ (R.erase t), x) - w)) =
        (insert (b 1 - c) ((Icc 1 (min ((R.erase t).card-1) (h-1))).image b))) := by
  have hsub : ¬ (R.image (fun w => (∑ x ∈ R, x) - w)) ⊆ (insert (b 1 - c) ((Icc 1 (min (R.card-1) (h-1))).image b)) := by
    intro hm
    apply hgood
    exact ⟨hr, eq_of_subset_of_card_le hm
      ((ban_card b c h R.card (by omega)).trans_eq (moves_card R).symm)⟩
  obtain ⟨w, hw, hw'⟩ := not_subset.mp hsub
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
  by_cases hd : (2 ≤ (R.erase t).card ∧ ((R.erase t).image (fun w => (∑ x ∈ (R.erase t), x) - w)) =
        (insert (b 1 - c) ((Icc 1 (min ((R.erase t).card-1) (h-1))).image b)))
  case neg => exact ⟨t, ht, hw', hd⟩
  have hct := card_erase_of_mem ht
  have hr' := hd.1
  obtain ⟨z, hz, hz'⟩ := hne t ht (by omega)
  rw [← hct, ← hd.2] at hz
  obtain ⟨u, hu, he⟩ := mem_image.mp hz
  obtain ⟨hut, hu'⟩ := mem_erase.mp hu
  refine ⟨u, hu', ?_, ?_⟩
  · have hsum : (∑ x ∈ R, x) - u = z+t := by
      rw [← he, sum_erase_eq_sub (f := fun x => x) ht]
      abel
    rwa [hsum]
  · intro hd'
    have hcu := card_erase_of_mem hu'
    have heq : ((R.erase t).image (fun w => (∑ x ∈ (R.erase t), x) - w)) = ((R.erase u).image (fun w => (∑ x ∈ (R.erase u), x) - w)) := by
      rw [hd.2, hd'.2, hct, hcu]
    have hs := pick_moves_unique hr' (by omega) (hct.trans hcu.symm) heq
    rw [sum_erase_eq_sub (f := fun x => x) ht, sum_erase_eq_sub (f := fun x => x) hu'] at hs
    exact hut (sub_right_inj.mp hs.symm)

/-- A subset of the other block representing a prefix must have at least
as many labels as the prefix. Append the complementary suffix and apply
minimality to this new zero-sum subset. -/
theorem early {A C S : Finset (ZMod p)} {L : List (ZMod p)}
    (hL : L.Nodup) (hB : L.toFinset ⊆ A) (hC : C ⊆ A) (hd : Disjoint L.toFinset C)
    (hshort : (∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → L.length ≤ E.card)) (hzero : L.sum = 0) (hs : S ⊆ C) (hn : S.Nonempty)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i < L.length)
    (he : (∑ x ∈ S, x) = (L.take i).sum) : i ≤ S.card := by
  rcases hi.eq_or_lt with rfl|hi
  · exact card_pos.mpr hn
  have hnd : (L.drop i).Nodup := by
    have hh : (L.take i ++ L.drop i).Nodup := by rwa [List.take_append_drop]
    exact (List.nodup_append.mp hh).2.1
  have hsub : (L.drop i).toFinset ⊆ L.toFinset :=
    fun _ hx => List.mem_toFinset.mpr (List.mem_of_mem_drop (List.mem_toFinset.mp hx))
  have hd' : Disjoint S (L.drop i).toFinset :=
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd (hsub hy) (hs hx)
  have hz : ∑ x ∈ S ∪ (L.drop i).toFinset, x = 0 := by
    rw [sum_union hd', he, sums hnd, ← List.sum_append, List.take_append_drop, hzero]
  have h := hshort _ (union_subset (hs.trans hC) (hsub.trans hB))
    (hn.mono subset_union_left) hz
  rw [card_union_of_disjoint hd', List.toFinset_card_of_nodup hnd, List.length_drop] at h
  omega

/-- The extra forbidden point would force the first label to vanish.
A forbidden prefix equal to −c would have to end just before the last
label, forcing that label to equal c. -/
theorem first_avoid {A C : Finset (ZMod p)} {L : List (ZMod p)} {c : ZMod p}
    (hL : L.Nodup) (hB : L.toFinset ⊆ A) (hC : C ⊆ A) (hd : Disjoint L.toFinset C)
    (hshort : (∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → L.length ≤ E.card)) (hzero : L.sum = 0) (h2 : 2 ≤ L.length) (hc : c ∈ C)
    (h0 : 0 ∉ A) : -c ∉ (insert ((L.take 1).sum - c) ((Icc 1 (min ((L.length+1)-1) (L.length-1))).image (fun j => (L.take j).sum))) := by
  intro hm
  rcases mem_insert.mp hm with he|hm
  · have hz : (L.take 1).sum = 0 := by
      simpa using (eq_sub_iff_add_eq.mp he).symm
    obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp
      (List.length_take_of_le (l := L) (show 1 ≤ L.length by omega))
    apply h0
    apply hB
    apply List.mem_toFinset.mpr
    apply List.mem_of_mem_take (i := 1)
    rw [ha] at hz ⊢
    simpa using hz.symm
  obtain ⟨i,hi,he⟩ := mem_image.mp hm
  obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
  have hil : i < L.length := by omega
  have hnd : (L.take i).Nodup := by
    have hh : (L.take i ++ L.drop i).Nodup := by rwa [List.take_append_drop]
    exact (List.nodup_append.mp hh).1
  have hsub : (L.take i).toFinset ⊆ L.toFinset :=
    fun _ hx => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hn : c ∉ (L.take i).toFinset :=
    fun hx => disjoint_left.mp hd (hsub hx) hc
  have hz : ∑ x ∈ insert c (L.take i).toFinset, x = 0 := by
    rw [sum_insert hn, sums hnd, he, add_neg_cancel]
  have bound := hshort _ (insert_subset (hC hc) (hsub.trans hB))
    (insert_nonempty _ _) hz
  rw [card_insert_of_notMem hn, List.toFinset_card_of_nodup hnd,
    List.length_take_of_le hil.le] at bound
  obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp
    (show (L.drop i).length = 1 by rw [List.length_drop]; omega)
  have hsum : (L.take i).sum + (L.drop i).sum = 0 := by
    rw [← List.sum_append, List.take_append_drop, hzero]
  rw [he, ha, List.sum_singleton] at hsum
  have hac : a = c := by simpa using eq_neg_of_add_eq_zero_right hsum
  apply disjoint_left.mp hd _ hc
  exact List.mem_toFinset.mpr (List.mem_of_mem_drop (i := i) (by simp [ha,hac]))

/-- A nonzero translation cannot map a nonempty proper subset of the
prime field into itself. Sum over the set to see this directly. -/
theorem escape_translate (D : Finset (ZMod p)) {t : ZMod p}
    (ht : t ≠ 0) (hne : D.Nonempty) (hsize : D.card < p) :
    ∃ z ∈ D, z+t ∉ D := by
  by_contra! h
  have hinj : Function.Injective (fun z : ZMod p => z+t) :=
    fun _ _ e => add_right_cancel e
  have himg : D.image (fun z => z+t) = D := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective D hinj).ge
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact h z hz
  have e : (∑ z ∈ D, (z+t)) = ∑ z ∈ D, z := by
    simpa only [himg] using
      (sum_image (s := D) (f := fun z : ZMod p => z) hinj.injOn).symm
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at e
  have ez : (D.card : ZMod p) * t = 0 := add_left_cancel (e.trans (add_zero _).symm)
  exact Nat.not_dvd_of_pos_of_lt (card_pos.mpr hne) hsize
    ((ZMod.natCast_eq_zero_iff D.card p).mp ((mul_eq_zero.mp ez).resolve_right ht))

/-- The last available prefix escapes by a short zero-sum obstruction.
Once the prefix set stops growing, a translation argument suffices. -/
theorem escape {A C : Finset (ZMod p)} {L : List (ZMod p)} {c t : ZMod p} {r : ℕ}
    (hA : A.card < p) (hL : L.Nodup) (hB : L.toFinset ⊆ A) (hC : C ⊆ A)
    (hd : Disjoint L.toFinset C) (hshort : (∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → L.length ≤ E.card)) (h2 : 2 ≤ L.length)
    (hc : c ∈ C) (ht : t ∈ C) (hne : t ≠ c) (hr : 3 ≤ r) :
    let b := fun i => (L.take i).sum
    ∃ z ∈ (insert (b 1 - c) ((Icc 1 (min ((r-1)-1) (L.length-1))).image b)), z+t ∉ (insert (b 1 - c) ((Icc 1 (min (r-1) (L.length-1))).image b)) := by
  intro b
  have hout : ∀ x ∈ C, x ∉ L :=
    fun x hx h => disjoint_left.mp hd (List.mem_toFinset.mpr h) hx
  have nz (u : List (ZMod p)) (hu : u.Nodup) (hsub : ∀ x ∈ u, x ∈ A)
      (hlen : u.length+1 < L.length) (htu : t ∉ u) : t+u.sum ≠ 0 := by
    intro e
    have nd : (t :: u).Nodup := List.nodup_cons.mpr ⟨htu,hu⟩
    have hs : (t :: u).toFinset ⊆ A := by
      intro x hx
      rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl|hx
      · exact hC ht
      · exact hsub x hx
    have h := hshort _ hs ⟨t,List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
      (by rw [Graham.sums nd,List.sum_cons,e])
    rw [List.toFinset_card_of_nodup nd,List.length_cons] at h
    omega
  by_cases hsmall : r ≤ L.length
  · let j := r-2
    have hj : 1 ≤ j := by unfold j; omega
    have hjl : j < L.length := by unfold j; omega
    have hnd (i : ℕ) : ((L.take j).drop i).Nodup :=
      hL.sublist ((List.drop_sublist i _).trans (List.take_sublist j L))
    have hmem {x : ZMod p} {i : ℕ} (h : x ∈ (L.take j).drop i) : x ∈ L :=
      List.mem_of_mem_take (List.mem_of_mem_drop h)
    have hsum (i : ℕ) (hi : i ≤ j) :
        b i + ((L.take j).drop i).sum = b j := by
      have e := (L.take j).sum_take_add_sum_drop i
      rw [List.take_take,min_eq_left hi] at e
      exact e
    refine ⟨b j,mem_insert_of_mem (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj,?_⟩,rfl⟩),?_⟩
    · unfold j
      omega
    intro he
    rcases mem_insert.mp he with he|he
    · apply nz (c :: (L.take j).drop 1)
      · exact List.nodup_cons.mpr ⟨fun h => hout c hc (hmem h),hnd 1⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact hC hc
        · exact hB (List.mem_toFinset.mpr (hmem hx))
      · rw [List.length_cons,List.length_drop,List.length_take]
        unfold j
        omega
      · intro h
        exact (List.mem_cons.mp h).elim hne (fun h => hout t ht (hmem h))
      · rw [List.sum_cons]
        linear_combination he + hsum 1 hj
    · obtain ⟨i,hi,he⟩ := mem_image.mp he
      obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
      by_cases hij : i ≤ j
      · apply nz ((L.take j).drop i) (hnd i)
        · exact fun _ hx => hB (List.mem_toFinset.mpr (hmem hx))
        · rw [List.length_drop,List.length_take]
          unfold j
          omega
        · exact fun h => hout t ht (hmem h)
        · linear_combination hsum i hij - he
      · have heq : i = j+1 := by unfold j at *; omega
        rw [heq] at he
        change (L.take (j+1)).sum = (L.take j).sum+t at he
        rw [List.take_succ_eq_append_getElem hjl,List.sum_append,List.sum_singleton] at he
        exact hout t ht (add_left_cancel he ▸ List.getElem_mem hjl)
  · have eq : (insert (b 1 - c) ((Icc 1 (min ((r-1)-1) (L.length-1))).image b)) = (insert (b 1 - c) ((Icc 1 (min (r-1) (L.length-1))).image b)) := by
      rw [min_eq_right (by omega : L.length-1 ≤ r-1-1),
          min_eq_right (by omega : L.length-1 ≤ r-1)]
    rw [eq]
    have ht0 : t ≠ 0 := by
      simpa using nz [] (by simp) (by simp) (by simp; omega) (by simp)
    refine escape_translate _ ht0 ⟨_,mem_insert_self ..⟩ ?_
    have hl := card_le_card hB
    rw [List.toFinset_card_of_nodup hL] at hl
    refine lt_of_le_of_lt (card_insert_le _ _) ?_
    refine lt_of_le_of_lt (Nat.add_le_add_right card_image_le 1) ?_
    rw [Nat.card_Icc]
    omega

/-- A short list drawn from the set has distinct prefix sums including
the empty prefix, provided a full-length list has nonzero sum. -/
private theorem asm_path {A : Finset (ZMod p)} {n : ℕ} {l : List (ZMod p)}
    (hs : (∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → n ≤ E.card)) (hl : l.Nodup) (ha : l.toFinset ⊆ A) (hn : l.length ≤ n)
    (ht : l.length = n → l.sum ≠ 0) :
    ∀ i j : ℕ, i ≤ l.length → j ≤ l.length → (l.take i).sum = (l.take j).sum → i = j := by
  have aux (i j : ℕ) (hij : i < j) (hj : j ≤ l.length) (he : (l.take i).sum = (l.take j).sum) :
      False := by
    let u := (l.take j).drop i
    have hu : u.Sublist l := (List.drop_sublist ..).trans (List.take_sublist ..)
    have hd := hl.sublist hu
    have hlen : u.length = j-i := by simp [u,min_eq_left hj]
    have hsu : u.sum = 0 := by
      have hh := List.sum_take_add_sum_drop (l.take j) i
      rw [List.take_take,min_eq_left hij.le,he] at hh
      exact add_left_cancel (hh.trans (add_zero _).symm)
    have hsub : u.toFinset ⊆ A := by
      intro x hx
      exact ha (List.mem_toFinset.mpr (hu.subset (List.mem_toFinset.mp hx)))
    have hcard := List.toFinset_card_of_nodup hd
    have hpos : u.toFinset.Nonempty := card_pos.mp (by omega)
    have hn' := hs _ hsub hpos ((sums hd).trans hsu)
    rw [show i = 0 by omega,show j = l.length by omega] at he
    exact ht (by omega) (by simpa using he.symm)
  intro i j hi hj he
  rcases lt_trichotomy i j with h|h|h
  · exact (aux _ _ h hj he).elim
  · exact h
  · exact (aux _ _ h hi he.symm).elim

private theorem asm_append {u v : List (ZMod p)} (hu : IsValidOrdering u)
    (hv : IsValidOrdering v) (hd : ∀ i j : ℕ, 1 ≤ i → i ≤ u.length → 1 ≤ j → j ≤ v.length →
      (u.take i).sum ≠ u.sum + (v.take j).sum) : IsValidOrdering (u ++ v) := by
  have tail (i : ℕ) (hi : u.length < i) :
      ((u ++ v).take i).sum = u.sum + (v.take (i-u.length)).sum := by
    rw [List.take_append,List.take_of_length_le hi.le,List.sum_append]
  intro i j hi hi' hj hj' e
  rw [List.length_append] at hi' hj'
  rcases le_or_gt i u.length with h|h <;> rcases le_or_gt j u.length with k|k
  · rw [List.take_append_of_le_length h,List.take_append_of_le_length k] at e
    exact hu _ _ hi h hj k e
  · rw [List.take_append_of_le_length h,tail _ k] at e
    exact (hd _ _ hi h (by omega) (by omega) e).elim
  · rw [tail _ h,List.take_append_of_le_length k] at e
    exact (hd _ _ hj k (by omega) (by omega) e.symm).elim
  · rw [tail _ h,tail _ k] at e
    have := hv (i-u.length) (j-u.length) (by omega) (by omega) (by omega) (by omega)
      (add_left_cancel e)
    omega

/-- Prefixes after the splice are either the new intermediate
vertex, a proper prefix of the original block, or its final zero. -/
private theorem asm_hit {a c : ZMod p} {l : List (ZMod p)} (hz : (a :: l).sum = 0)
    (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ (a :: c :: l).length) :
    -c + ((a :: c :: l).take j).sum = 0 ∨
    -c + ((a :: c :: l).take j).sum ∈
      (insert (((a :: l).take 1).sum - c) ((Icc 1 (min (((a :: l).length + 1)-1) ((a :: l).length-1))).image (fun i => ((a :: l).take i).sum))) := by
  simp only [List.length_cons] at hj' ⊢
  rcases j with _|(_|j)
  · omega
  · exact .inr (mem_insert.mpr (.inl (by simp [sub_eq_add_neg,add_comm])))
  · have eq : -c + ((a :: c :: l).take (j+2)).sum = ((a :: l).take (j+1)).sum := by
      simp only [List.take_succ_cons,List.sum_cons]
      abel
    rw [eq]
    by_cases h : j = l.length
    · left
      rw [h,List.take_of_length_le (by simp)]
      exact hz
    · right
      exact mem_insert.mpr (.inr (mem_image.mpr ⟨j+1,mem_Icc.mpr (by omega),rfl⟩))

/-- Splice the terminal entry c of a primitive block after the first
entry of a shortest zero-sum block. -/
theorem assemble {A C : Finset (ZMod p)} {L v : List (ZMod p)} {c : ZMod p}
    (hL : L.Nodup) (h2 : 2 ≤ L.length) (hC : C ⊆ A) (hA : L.toFinset ∪ C = A)
    (hd : Disjoint L.toFinset C) (hshort : (∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → L.length ≤ E.card))
    (hprimitive : (∀ E ⊆ C, E.Nonempty → (∑ x ∈ E, x) = 0 → C.card ≤ E.card)) (hc : c ∈ C)
    (hv : v.Nodup) (he : v.toFinset = C.erase c) (hs : v.sum = -c)
    (havoid : ∀ i, 1 ≤ i → i ≤ v.length →
      (v.take i).sum ∉ (insert ((L.take 1).sum - c) ((Icc 1 (min ((L.length+1)-1) (L.length-1))).image (fun j => (L.take j).sum))))
    (hzero : L.sum = 0) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  cases L with
  | nil => simp at h2
  | cons a l =>
    have hn : v.length < C.card := by
      rw [← List.toFinset_card_of_nodup hv,he,card_erase_of_mem hc]
      have := card_pos.mpr (show C.Nonempty from ⟨c,hc⟩)
      omega
    have vp := asm_path hprimitive hv (by rw [he]; exact erase_subset _ _)
      hn.le (fun e => (hn.ne e).elim)
    have hdis (x : ZMod p) (h : x ∈ a :: l) : x ∉ C :=
      disjoint_left.mp hd (List.mem_toFinset.mpr h)
    have hcl : c ∉ l := fun h => hdis c (List.mem_cons_of_mem _ h) hc
    have hac : a ≠ c := fun h => hdis a (by simp) (h.symm ▸ hc)
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hL
    have hcl' := List.nodup_cons.mpr ⟨hcl,hl⟩
    have hsub : (c :: l).toFinset ⊆ A := by
      intro x hx
      rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with h|h
      · exact h.symm ▸ hC hc
      · rw [← hA]
        exact mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ h))
    have ht : (c :: l).sum ≠ 0 := by
      intro h
      rw [List.sum_cons] at hzero h
      exact hac (add_right_cancel (hzero.trans h.symm))
    have tp := asm_path hshort hcl' hsub (by simp) (fun _ => ht)
    refine ⟨v ++ a :: c :: l,?_,?_,?_⟩
    · refine List.nodup_append.mpr ⟨hv,List.nodup_cons.mpr ⟨by simp [hac,ha],hcl'⟩,?_⟩
      intro x hx y hy e
      subst y
      have hx' := List.mem_toFinset.mpr hx
      rw [he] at hx'
      obtain ⟨hxc,hxC⟩ := mem_erase.mp hx'
      simp only [List.mem_cons] at hy
      exact hdis x (List.mem_cons.mpr (by tauto)) hxC
    · rw [← hA,List.toFinset_append,he]
      ext x
      by_cases h : x = c
      · simp [h,hc]
      · simp [h]; tauto
    · refine asm_append (fun i j _ hi _ hj e => vp i j hi hj e) (prepend tp a) ?_
      intro i j hi hi' hj hj' h
      rw [hs] at h
      rcases asm_hit (c := c) hzero j hj hj' with hz|hh
      · have hi0 := vp i 0 hi' (Nat.zero_le _) (by simpa using h.trans hz)
        omega
      · exact havoid i hi hi' (h.symm ▸ hh)

/-- Build the list from its last step backwards. The size bound on sets
realizing b i lets us use the smaller forbidden set at each deletion. -/
theorem build_list {b : ℕ → ZMod p} {c : ZMod p} {h : ℕ} {S : Finset (ZMod p)}
    (hp : S.card < p)
    (hesc : ∀ t ∈ S, ∀ r : ℕ, 3 ≤ r → ∃ z ∈ (insert (b 1 - c) ((Icc 1 (min ((r-1)-1) (h-1))).image b)), z+t ∉ (insert (b 1 - c) ((Icc 1 (min (r-1) (h-1))).image b)))
    (hlim : ∀ D ⊆ S, D.Nonempty → ∀ i, 1 ≤ i → i < h → (∑ x ∈ D, x) = b i → i ≤ D.card)
    (R : Finset (ZMod p)) (hr : R ⊆ S) (hd : ¬ (2 ≤ R.card ∧ (R.image (fun w => (∑ x ∈ R, x) - w)) =
        (insert (b 1 - c) ((Icc 1 (min (R.card-1) (h-1))).image b))))
    (hs : (∑ x ∈ R, x) ∉ (insert (b 1 - c) ((Icc 1 (min ((h+1)-1) (h-1))).image b))) :
    ∃ v : List (ZMod p), v.Nodup ∧ v.toFinset = R ∧
      ∀ i, 1 ≤ i → i ≤ v.length → (v.take i).sum ∉ (insert (b 1 - c) ((Icc 1 (min ((h+1)-1) (h-1))).image b)) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases hsmall : R.card ≤ 1
    · refine ⟨R.toList,R.nodup_toList,R.toList_toFinset,?_⟩
      intro i hi _
      rw [List.take_of_length_le (by rw [length_toList]; omega),
        ← sums R.nodup_toList,R.toList_toFinset]
      exact hs
    obtain ⟨t,ht,hts,htd⟩ := pick (by omega : 2 ≤ R.card)
      ((card_le_card hr).trans_lt hp) hd (fun t ht => hesc t (hr ht) R.card)
    have hsub : R.erase t ⊆ S := (erase_subset t R).trans hr
    have hcard := card_erase_of_mem ht
    have hne : (R.erase t).Nonempty := card_pos.mp (by omega)
    have hs' : (∑ x ∈ R.erase t, x) ∉ (insert (b 1 - c) ((Icc 1 (min ((h+1)-1) (h-1))).image b)) := by
      intro hm
      apply hts
      rw [← sum_erase_eq_sub (f := fun x => x) ht]
      rcases mem_insert.mp hm with he | hb
      · exact mem_insert.mpr (.inl he)
      obtain ⟨i,hi,he⟩ := mem_image.mp hb
      obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
      have ihigh := hlim (R.erase t) hsub hne i hi₀ (by omega) he.symm
      exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi₀,by omega⟩,he⟩)
    obtain ⟨v,hv,he,havoid⟩ := ih (R.erase t) (erase_ssubset ht) hsub htd hs'
    have hnodup : (v ++ [t]).Nodup := by
      apply List.nodup_append_comm.mpr
      refine List.nodup_cons.mpr ⟨?_,hv⟩
      change t ∉ v
      rw [← List.mem_toFinset,he]
      exact notMem_erase _ _
    have hset : (v ++ [t]).toFinset = R := by
      simp [he,ht]
    refine ⟨v ++ [t],hnodup,hset,?_⟩
    intro i hi _
    by_cases hiv : i ≤ v.length
    · rw [List.take_append_of_le_length hiv]
      exact havoid i hi hiv
    · rw [List.take_of_length_le (by simp; omega),← sums hnodup,hset]
      exact hs

private theorem split_shortest {A : Finset (ZMod p)}
    (ha : A.Nonempty) (hz : (∑ x ∈ A, x) = 0) :
    ∃ B ⊆ A, B.Nonempty ∧ (∑ x ∈ B, x) = 0 ∧ (∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card) := by
  classical
  let S := A.powerset.filter fun B => B.Nonempty ∧ (∑ x ∈ B, x) = 0
  have hs : S.Nonempty :=
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl A),ha,hz⟩⟩
  obtain ⟨B,hB,hmin⟩ := exists_min_image S Finset.card hs
  obtain ⟨hsub,hne,hzero⟩ := mem_filter.mp hB
  refine ⟨B,mem_powerset.mp hsub,hne,hzero,?_⟩
  intro D hD hn hd
  exact hmin D (mem_filter.mpr ⟨mem_powerset.mpr hD,hn,hd⟩)

/-- If removing a shortest zero-sum block always leaves a decomposable set,
a second shortest block is no larger than the remainder after both removals. -/
theorem split_three {A : Finset (ZMod p)}
    (h0 : 0 ∉ A) (hz : (∑ x ∈ A, x) = 0)
    (hproper : ∃ B ⊆ A, (∑ x ∈ B, x) = 0 ∧ 2 ≤ B.card ∧ B.card < A.card)
    (hfail : ∀ B ⊆ A, (∑ x ∈ B, x) = 0 → 2 ≤ B.card → B.card < A.card →
      (∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card) → ¬ (∀ E ⊆ (A \ B), E.Nonempty → (∑ x ∈ E, x) = 0 → (A \ B).card ≤ E.card)) :
    ∃ B ⊆ A, ∃ D ⊆ A \ B, (∑ x ∈ B, x) = 0 ∧ (∑ x ∈ D, x) = 0 ∧
      2 ≤ B.card ∧ B.card ≤ D.card ∧ 2*D.card ≤ A.card - B.card ∧ (∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card) := by
  obtain ⟨C,hC,hzC,h2C,hltC⟩ := hproper
  obtain ⟨B,hB,hnB,hzB,hsB⟩ := split_shortest (card_pos.mp (by omega)) hz
  have h2B : 2 ≤ B.card := by
    by_contra! h
    obtain ⟨b,hb⟩ := card_eq_one.mp (show B.card = 1 by have := hnB.card_pos; omega)
    rw [hb,sum_singleton] at hzB
    exact h0 (hB (by rw [hb,hzB]; exact mem_singleton_self _))
  have hltB := (hsB C hC (card_pos.mp (by omega)) hzC).trans_lt hltC
  have hn : (A \ B).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hB]; omega)
  have hz' : (∑ x ∈ A \ B, x) = 0 := by
    simpa only [hzB,add_zero,hz] using sum_sdiff (f := fun x => x) hB
  obtain ⟨D,hD,hnD,hzD,hsD⟩ := split_shortest hn hz'
  have hltD : D.card < (A \ B).card := by
    apply lt_of_le_of_ne (card_le_card hD)
    intro he
    exact hfail B hB hzB h2B hltB hsB (by rwa [← he])
  have hn' : ((A \ B) \ D).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hD]; omega)
  have hz'' : (∑ x ∈ (A \ B) \ D, x) = 0 := by
    simpa only [hzD,add_zero,hz'] using sum_sdiff (f := fun x => x) hD
  have hrem := hsD _ sdiff_subset hn' hz''
  rw [card_sdiff_of_subset hD,card_sdiff_of_subset hB] at hrem
  exact ⟨B,hB,D,hD,hzB,hzD,h2B,hsB D (hD.trans sdiff_subset) hnD hzD,by omega,hsB⟩

/-- At the initial position a move hitting b(1)-c would require a step
whose negative is b(1). The shortest-block condition rules this out. -/
theorem initial {b : ℕ → ZMod p} {C : Finset (ZMod p)} {c : ZMod p} {h : ℕ}
    (hc : c ∈ C) (hz : (∑ x ∈ C, x) = 0)
    (hne : ∀ t ∈ C, -t ≠ b 1) : ¬ (2 ≤ (C.erase c).card ∧ ((C.erase c).image (fun w => (∑ x ∈ (C.erase c), x) - w)) =
        (insert (b 1 - c) ((Icc 1 (min ((C.erase c).card-1) (h-1))).image b))) := by
  intro hd
  have ha : b 1 - c ∈ ((C.erase c).image (fun w => (∑ x ∈ (C.erase c), x) - w)) := by rw [hd.2]; exact mem_insert_self _ _
  obtain ⟨t, ht, he⟩ := mem_image.mp ha
  apply hne t (mem_of_mem_erase ht)
  rw [sum_erase_eq_sub (f := fun x => x) hc, hz, sub_right_comm] at he
  simpa using sub_left_inj.mp he

/-- If a shortest zero-sum block leaves a minimal zero-sum complement,
we can interlace their steps without repeating a vertex. -/
theorem two_blocks {A B : Finset (ZMod p)} (hp : A.card < p) (h0 : 0 ∉ A)
    (hz : (∑ x ∈ A, x) = 0) (hB : B ⊆ A) (hzB : (∑ x ∈ B, x) = 0)
    (h2B : 2 ≤ B.card) (hlt : B.card < A.card) (hsB : (∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card))
    (hprim : (∀ E ⊆ (A \ B), E.Nonempty → (∑ x ∈ E, x) = 0 → (A \ B).card ≤ E.card)) :
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l := by
  let L := B.toList
  let C := A \ B
  have hL : L.Nodup := B.nodup_toList
  have hLc : L.length = B.card := length_toList _
  have hLs : L.toFinset = B := toList_toFinset _
  have hC : C ⊆ A := sdiff_subset
  have hsub : L.toFinset ⊆ A := hLs ▸ hB
  have hd : Disjoint L.toFinset C := by rw [hLs]; exact disjoint_sdiff
  have hshort : (∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → L.length ≤ E.card) := by rwa [hLc]
  have hzero : L.sum = 0 := by rw [← sums hL,hLs,hzB]
  have h2 : 2 ≤ L.length := by omega
  have hzC : (∑ x ∈ C, x) = 0 := by
    unfold C
    rw [sum_sdiff_eq_sub hB, hz, hzB, sub_zero]
  have hnc : C.Nonempty := card_pos.mp (by unfold C; rw [card_sdiff_of_subset hB]; omega)
  obtain ⟨c,hc⟩ := hnc
  let b := fun i => (L.take i).sum
  have hsafe : ∀ t ∈ C, -t ∉ (insert (b 1 - t) ((Icc 1 (min ((L.length+1)-1) (L.length-1))).image b)) :=
    fun t ht => first_avoid hL hsub hC hd hshort hzero h2 ht h0
  have hne : ∀ t ∈ C, -t ≠ b 1 := by
    intro t ht he
    apply hsafe t ht
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨1,mem_Icc.mpr (by omega),he.symm⟩))
  have hsum : (∑ x ∈ C.erase c, x) = -c := by
    rw [sum_erase_eq_sub (f := fun x => x) hc,hzC,zero_sub]
  have hm := (card_le_card ((erase_subset c C).trans hC)).trans_lt hp
  obtain ⟨v,hv,he,havoid⟩ := build_list (b := b) (c := c) (h := L.length) hm
    (fun t ht _ hr => escape hp hL hsub hC hd hshort h2 hc
      (mem_of_mem_erase ht) (mem_erase.mp ht).1 hr)
    (fun _ hs hn => early hL hsub hC hd hshort hzero (hs.trans (erase_subset _ _)) hn)
    _ (Subset.refl _) (initial hc hzC hne) (by rw [hsum]; exact hsafe c hc)
  exact assemble hL h2 hC (by rw [hLs,union_comm]; exact sdiff_union_of_subset hB)
    hd hshort hprim hc hv he (by rw [← sums hv,he,hsum]) havoid hzero

end Graham.Block

/-- Deleting an opposite pair from a smallest remaining counterexample. -/
theorem remove_pair {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (h0 : 0 ∉ A) (hs : (∑ a ∈ A, a) = 0) (hsize : 14 ≤ A.card)
    (hu : A.card + 6 ≤ p) (hbad : ¬ (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L))
    (hmin : ∀ B : Finset (ZMod p), B.card < A.card → 13 ≤ B.card → 0 ∉ B → (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = B ∧ IsValidOrdering L))
    (b : ZMod p) (hb : b ∈ A) (hn : -b ∈ A) :
    let cycle := fun l : List (ZMod p) =>
      l.Nodup ∧ l.toFinset = (A.erase b).erase (-b) ∧ IsValidOrdering l
    (15 ≤ A.card → ∃ l, cycle l) ∧
    ∀ l, cycle l →
      let V := (Icc 1 l.length).image (fun i => (l.take i).sum)
      (l.length+1)/2 ≤ (V ∩ V.image (fun x => x+b)).card ∧
      ∀ x ∈ V, ∀ z ∈ V, x ≠ z → x ≠ z+b → z ≠ x+b →
        ∃ y ∈ V, ∃ t ∈ V, y ≠ t ∧ x+z+b = y+t := by
  have hb0 : b ≠ 0 := fun e => h0 (e ▸ hb)
  have he : b ≠ -b := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      have hh := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (show 2 < p by omega)
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp hh
    intro e
    exact mul_ne_zero h2 hb0 (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)
  have hc : -b ∈ A.erase b := mem_erase.mpr ⟨he.symm,hn⟩
  let C := (A.erase b).erase (-b)
  have hc0 : (0 : ZMod p) ∉ C := fun h => h0 (mem_of_mem_erase (mem_of_mem_erase h))
  have hsC : ∑ c ∈ C,c = 0 := by
    unfold C
    rw [sum_erase_eq_sub (f := fun x => x) hc, sum_erase_eq_sub (f := fun x => x) hb,hs]
    abel
  constructor
  · intro hn'
    have hcard : C.card + 2 = A.card := by
      unfold C
      rw [card_erase_of_mem hc, card_erase_of_mem hb]
      omega
    exact hmin C (by omega) (by omega) hc0
  rintro l ⟨hl,el,hv⟩
  have hl0 : 0 ∉ l := by rw [← List.mem_toFinset,el]; exact hc0
  have hbl : b ∉ l := by
    rw [← List.mem_toFinset,el]
    exact fun h => notMem_erase b A (mem_of_mem_erase h)
  have hnl : -b ∉ l := by rw [← List.mem_toFinset,el]; exact notMem_erase _ _
  have hsz : l.sum = 0 := by rw [← sums hl, el]; exact hsC
  have hbad' : ¬ (∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = (insert b (insert (-b) l.toFinset)) ∧ IsValidOrdering L) := by
    rw [el,insert_erase hc,insert_erase hb]
    exact hbad
  exact ⟨opposite_overlap hl hv hl0 he hbl hnl hsz hbad', opposite_sum hl hv he hbl hnl hbad'⟩

theorem main : H1 → H2 → H3 → OMA.R_erdos_475_R1.H2 := by
  intro h₁ h₂ h₃ p _ A hn hne
  have h0 : 0 ∉ A := fun h => hne 0 h rfl
  clear hne
  induction A using (measure (fun C : Finset (ZMod p) => C.card)).wf.induction with
  | _ A ih =>
    by_cases hfull : p ≤ A.card + 5
    · exact nearly_full h0 hn hfull
    apply same_size h0 (by omega) (by omega)
    intro S hS hs0 hs
    by_contra hb
    obtain ⟨B,k,hB0,hcard,hz,hbad,hk,hkn,hrep,hmin⟩ := normalize_bad hs0 (by omega) hs hb
    have hnB : 13 ≤ B.card := by omega
    have hu : B.card + 6 ≤ p := by omega
    have hlow : 4 ≤ k := by
      by_contra! h
      apply hbad
      interval_cases k
      · exact lift_one hB0 (by simpa using hrep)
      · exact lift_two hB0 (by omega) hrep
      · exact lift_three hB0 hnB hrep
    have hrank := rank_bound hB0 hbad
    have htwo := two_zero_sizes hB0 hz hbad
    have hthree := Block.split_three hB0 hz (by
      obtain ⟨X,hX,Y,_,hx,_,hl,hxy,hy⟩ := htwo
      exact ⟨X,hX,hx,hl,by omega⟩)
      (fun X hX hx hl ht hs hc => hbad (Block.two_blocks (by omega) hB0 hz hX hx hl ht hs hc))
    have hloose : 5 ≤ (B.filter (fun x => -x ∉ B)).card := by
      by_contra! h
      exact hbad (four_unpaired hB0 hnB hz (by omega))
    by_cases h13 : B.card = 13
    · exact hbad (h₁ p B k h13 hu hB0 hz hrank hlow hkn hrep hmin htwo hthree hloose)
    have h14 : 14 ≤ B.card := by omega
    have part : ∀ a ∈ B, ∃ b ∈ B, b ≠ a ∧ a+b ≠ 0 ∧ a+b ∉ B :=
      fun _ ha => merge_partner hB0 hz (by omega) (by omega) ha
    have forced := fun a (ha : a ∈ B) b (hb : b ∈ B) (hne : b ≠ a) (hnz : a+b ≠ 0)
      (hout : a+b ∉ B) => forced_pair h14 hB0 hz hbad
        (fun C hc h13 hc0 _ => ih C (show C.card < A.card by omega) h13 hc0) (a := a) (b := b) ⟨ha,hb,hne,hnz,hout⟩
    by_cases pair : ∃ b ∈ B, -b ∈ B
    · exact hbad (h₃ p B k h14 hu hB0 hz hrank hlow hkn hrep hmin htwo hthree hloose part forced pair
        (remove_pair hB0 hz h14 hu hbad (fun C hc => ih C (show C.card < A.card by omega))))
    · exact hbad (h₂ p B k h14 hu hB0 hz hrank hlow hkn hrep hmin htwo hthree
        (fun b hb hn => pair ⟨b,hb,hn⟩) part forced)

end OMA.R_erdos_475_R1_H2_R1
