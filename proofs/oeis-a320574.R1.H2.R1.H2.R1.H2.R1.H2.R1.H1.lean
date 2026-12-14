import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @mathceo
noncomputable section
namespace OMAHalfTurnPrice

open Finset OMA.S_oeis_a320574

abbrev Edge (n : ℕ) := Fin n × Fin n

def edges (n : ℕ) : Finset (Edge n) := univ.filter fun e => e.1 < e.2

def gap {n : ℕ} (i j : Fin n) : ℕ := (i.val-j.val) + (j.val-i.val)

def label {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) : ℤ :=
  ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2

def colors {n : ℕ} (p : Equiv.Perm (Fin n)) := (edges n).image (label p)

/-- The extra copy of an antipodal edge pays for its singleton half-turn orbit. -/
def rowFee {n : ℕ} (w : ℕ → ℕ) (e : Edge n) : ℕ :=
  if e.1.val + e.2.val + 1 = n then 2 * w (gap e.1 e.2) else w (gap e.1 e.2)

def rowBudget (n : ℕ) (w : ℕ → ℕ) := ∑ e : Edge n, rowFee w e

private def cost {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ → ℕ) (e : Edge n) :=
  rowFee w e + rowFee w (p e.1, p e.2)

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have a := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at a
  simpa only [Fin.rev_rev] using a.symm

private theorem opposite {n : ℕ} (i j : Fin n) :
    i.val + j.val + 1 = n ↔ j = i.rev := by
  rw [Fin.ext_iff, Fin.val_rev]
  have := i.isLt
  omega

private theorem gap_rev {n : ℕ} (i j : Fin n) : gap j.rev i.rev = gap i j := by
  unfold gap
  rw [Fin.val_rev, Fin.val_rev]
  have := i.isLt
  have := j.isLt
  omega

private theorem fee_swap {n : ℕ} (w : ℕ → ℕ) (i j : Fin n) :
    rowFee w (j,i) = rowFee w (i,j) := by simp [rowFee, gap, Nat.add_comm]

private theorem fee_rev {n : ℕ} (w : ℕ → ℕ) (i j : Fin n) :
    rowFee w (j.rev,i.rev) = rowFee w (i,j) := by
  simp only [rowFee, gap_rev, opposite, Fin.rev_rev]
  by_cases h : j = i.rev <;> simp [h, eq_comm]

private theorem label_rev {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i j : Fin n) :
    label p (j.rev,i.rev) = label p (i,j) := by
  have rev (a : Fin n) : ((a.rev : ℕ) : ℤ) = (n : ℤ) - 1 - a := by
    have := a.isLt
    rw [Fin.val_rev]
    omega
  simp only [label, commutes h, rev]
  ring

private theorem oriented_budget {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ → ℕ) :
    (∑ e ∈ edges n, cost p w e) ≤ rowBudget n w := by
  let E := edges n
  let R := E.image Prod.swap
  have dis : Disjoint E R := by
    rw [Finset.disjoint_left]
    intro e he hr
    obtain ⟨⟨i,j⟩, h, rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp he).2.not_gt (mem_filter.mp h).2
  have same : (∑ e ∈ R, cost p w e) = ∑ e ∈ E, cost p w e := by
    rw [show R = E.image Prod.swap from rfl, sum_image (fun _ _ _ _ eq => Prod.swap_injective eq)]
    apply sum_congr rfl
    rintro ⟨i,j⟩ _
    simp only [cost, Prod.swap, fee_swap w j i, fee_swap w (p j) (p i)]
  have le : (∑ e ∈ E ∪ R, cost p w e) ≤ ∑ e : Edge n, cost p w e :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_union dis, same] at le
  have perm := (p.prodCongr p).sum_comp (rowFee w)
  change (∑ e : Edge n, rowFee w (p e.1,p e.2)) = rowBudget n w at perm
  simp only [cost, sum_add_distrib, perm] at le
  change (∑ e ∈ E, (rowFee w e + rowFee w (p e.1,p e.2))) ≤ rowBudget n w
  rw [sum_add_distrib]
  change _ ≤ (∑ e : Edge n, rowFee w e) + rowBudget n w at le
  unfold rowBudget at *
  omega

/-- Sum of the prices of distinct distances in the actual OMA board.
The kernel checks the budget uniformly in the board size and all weights. -/
theorem price_bound {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : Fin.revPerm * p * Fin.revPerm = p) (w : ℕ → ℕ) (price : ℤ → ℕ)
    (valid : ∀ i j : Fin n, i < j →
      price (label p (i,j)) ≤ w (gap i j) + w (gap (p i) (p j))) :
    2 * (∑ d ∈ colors p, price d) ≤ rowBudget n w := by
  have paid (d : ℤ) (hd : d ∈ colors p) :
      2 * price d ≤ ∑ e ∈ (edges n).filter (fun e => label p e = d), cost p w e := by
    obtain ⟨⟨i,j⟩, he, rfl⟩ := mem_image.mp hd
    have ij : i < j := (mem_filter.mp he).2
    let S := (edges n).filter (fun e => label p e = label p (i,j))
    have mem : (i,j) ∈ S := mem_filter.mpr ⟨he,rfl⟩
    have lower := valid i j ij
    by_cases anti : j = i.rev
    · change 2 * price (label p (i,j)) ≤ ∑ e ∈ S, cost p w e
      have c : cost p w (i,j) = 2*w (gap i j) + 2*w (gap (p i) (p j)) := by
        simp only [cost,rowFee,opposite,anti,commutes h,if_true]
      exact (by omega : 2 * price (label p (i,j)) ≤ cost p w (i,j)) |>.trans
        (single_le_sum (f := cost p w) (fun a _ => Nat.zero_le _) mem)
    · have mirror : (j.rev,i.rev) ∈ S := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,Fin.rev_lt_rev.mpr ij⟩,label_rev h i j⟩
      have ne : (i,j) ≠ (j.rev,i.rev) := fun eq => anti (congrArg Prod.snd eq)
      have sub : {(i,j),(j.rev,i.rev)} ⊆ S := by
        intro e he'
        rcases mem_insert.mp he' with rfl | tail
        · exact mem
        · simp only [mem_singleton] at tail
          exact tail ▸ mirror
      have two := sum_le_sum_of_subset (f := cost p w) sub
      rw [sum_insert (by simpa using ne), sum_singleton] at two
      have mc : cost p w (j.rev,i.rev) = cost p w (i,j) := by
        simp only [cost,commutes h,fee_rev]
      rw [mc] at two
      have pn : p j ≠ (p i).rev := fun eq => anti (p.injective (eq.trans (commutes h i).symm))
      have c : cost p w (i,j) = w (gap i j) + w (gap (p i) (p j)) := by
        simp only [cost,rowFee,opposite,anti,pn,if_false]
      rw [c] at two
      change 2 * price (label p (i,j)) ≤ ∑ e ∈ S, cost p w e
      omega
  have bound := sum_le_sum paid
  rw [sum_fiberwise_of_maps_to (s := edges n) (t := colors p)
    (fun e he => mem_image_of_mem (label p) he) (cost p w)] at bound
  simpa only [two_mul, sum_add_distrib] using bound.trans (oriented_budget p w)

theorem label_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    label p (i,j) = ((gap i j ^ 2 + gap (p i) (p j) ^ 2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ) - b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ) - a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ) - b := by unfold gap; omega
      rw [e]
  simp only [label, Nat.cast_add, Nat.cast_pow, sq]

/-- A finite certificate consists of a penalty on length labels. Every pair of
gaps must pay the threshold from its two weights and its label penalty. Only
the sum of the penalties enters the board-independent upper bound. -/
theorem certificate_bound {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : Fin.revPerm * p * Fin.revPerm = p) (w : ℕ → ℕ)
    (T : ℕ) (penalty : ℤ → ℕ) (bins : Finset ℤ)
    (supported : ∀ d, d ∉ bins → penalty d = 0)
    (valid : ∀ a b : Fin n, 0 < a.val → 0 < b.val →
      T ≤ w a.val + w b.val + penalty ((a.val^2+b.val^2 : ℕ) : ℤ)) :
    2 * (numD n p * T) ≤ rowBudget n w + 2 * ∑ d ∈ bins, penalty d := by
  let price (d : ℤ) := T - penalty d
  have positive (a b : Fin n) (ne : a ≠ b) : 0 < gap a b ∧ gap a b < n := by
    have va := a.isLt
    have vb := b.isLt
    have ve : a.val ≠ b.val := fun eq => ne (Fin.ext eq)
    unfold gap
    omega
  have bound := price_bound p h w price (by
    intro i j ij
    have x := positive i j ij.ne
    have y := positive (p i) (p j) (p.injective.ne ij.ne)
    have cap := valid ⟨_,x.2⟩ ⟨_,y.2⟩ x.1 y.1
    dsimp only at cap
    simp only [price,label_eq]
    omega)
  let ds := colors p
  have cap : ds.card * T ≤ (∑ d ∈ ds, price d) + ∑ d ∈ ds, penalty d := by
    rw [← sum_add_distrib]
    have each (d : ℤ) (_ : d ∈ ds) : T ≤ price d + penalty d := by dsimp [price]; omega
    simpa only [sum_const,smul_eq_mul] using sum_le_sum each
  have ext : (∑ d ∈ ds, penalty d) ≤ ∑ d ∈ bins, penalty d := by
    calc
      _ = ∑ d ∈ ds ∩ bins, penalty d := by
        symm
        exact sum_subset inter_subset_left (by
          intro d hd hn
          exact supported d (fun hb => hn (mem_inter.mpr ⟨hd,hb⟩)))
      _ ≤ _ := sum_le_sum_of_subset inter_subset_right
  change 2 * (ds.card * T) ≤ _
  change 2 * (∑ d ∈ ds, price d) ≤ _ at bound
  omega


end OMAHalfTurnPrice
end

noncomputable section
namespace H1Exceptional

def gap {n : Nat} (u v : Fin n) : Nat :=
  (u.val - v.val) + (v.val - u.val)

def Fits (N a j c L S : Nat) : Prop :=
  L + a + c = N ∧ S + j + c = N

theorem recover {N a j c L S : Nat} (h : Fits N a j c L S) :
    j = a + L - S ∧ c = N - L - a := by
  obtain ⟨hl, hs⟩ := h
  constructor <;> omega

theorem orient {N a j c : Nat} (p : Fin (N+1) → Fin (N+1))
    (hp : ∀ i, p (p i) = i) (aj : a < j)
    (r s : Fin (N+1)) (mr : p r ≠ r) (ms : p s ≠ s)
    (old : Fits N a j c (gap r s) (gap (p r) (p s)) ∨
           Fits N a j c (gap (p r) (p s)) (gap r s)) :
    ∃ u v : Fin (N+1), p u ≠ u ∧ p v ≠ v ∧ u.val < v.val ∧
      u.val + (N - v.val) = a + c ∧
      Fits N a j c (gap u v) (gap (p u) (p v)) := by
  obtain ⟨u, v, mu, mv, h⟩ : ∃ u v, p u ≠ u ∧ p v ≠ v ∧
      Fits N a j c (gap u v) (gap (p u) (p v)) := by
    rcases old with h | h
    · exact ⟨r, s, mr, ms, h⟩
    · exact ⟨p r, p s, by simpa only [hp] using Ne.symm mr,
        by simpa only [hp] using Ne.symm ms, by simpa only [hp] using h⟩
  have hl := h.1
  have hs := h.2
  have pos : 0 < gap u v := by omega
  unfold gap at pos hl
  have bu := u.isLt
  have bv := v.isLt
  by_cases z : u.val < v.val
  · exact ⟨u, v, mu, mv, z, by omega, h⟩
  · exact ⟨v, u, mv, mu, by omega, by omega,
      by simpa only [gap, Nat.add_comm] using h⟩

end H1Exceptional
end

noncomputable section
namespace H1LongRows
open H1Exceptional Finset

def colLeg {n : ℕ} (p : Fin n → Fin n) (g : ℕ) (i : Fin (n-g)) : ℕ :=
  gap (p ⟨i.val, by have := i.isLt; omega⟩)
      (p ⟨i.val+g, by have := i.isLt; omega⟩)

theorem in_row_image {n g : ℕ} (p : Fin n → Fin n) (r s : Fin n)
    (hg : gap r s = g) :
    gap (p r) (p s) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
  have sorted (u v : Fin n) (hu : u.val ≤ v.val) (h : gap u v = g) :
      gap (p u) (p v) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
    have eq : u.val + g = v.val := by unfold gap at h; omega
    let i : Fin (n-g) := ⟨u.val, by have := v.isLt; omega⟩
    refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
    unfold colLeg
    congr 2
    exact Fin.ext eq
  by_cases order : r.val ≤ s.val
  · exact sorted r s order hg
  · simpa only [gap, Nat.add_comm] using
      sorted s r (by omega) (by simpa only [gap, Nat.add_comm] using hg)

/-- Each old protected length can be charged to one of the n-g actual
row pairs of gap g, even when its original witness had column gap g. -/
theorem old_capacity {n g : ℕ} (p : Fin n → Fin n) (inv : ∀ i, p (p i) = i)
    (B : Finset ℕ)
    (protectedLeg : ∀ b ∈ B, ∀ u v : Fin n,
      gap u v ^ 2 + gap (p u) (p v) ^ 2 = g^2 + b^2 →
      (gap u v = g ∧ gap (p u) (p v) = b) ∨
      (gap u v = b ∧ gap (p u) (p v) = g))
    (old : ∀ b ∈ B, ∃ u v : Fin n,
      gap u v ^ 2 + gap (p u) (p v) ^ 2 = g^2 + b^2) :
    B.card ≤ n-g := by
  classical
  have sub : B ⊆ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
    intro b hb
    obtain ⟨u,v,eq⟩ := old b hb
    rcases protectedLeg b hb u v eq with ⟨h,k⟩ | ⟨h,k⟩
    · simpa only [k] using in_row_image p u v h
    · simpa only [inv, h] using in_row_image p (p u) (p v) k
  simpa using (card_le_card sub).trans card_image_le


/-- A half-turn identifies the row pair starting at i with the one
starting at n-g-1-i. This also applies to columns of the inverse board. -/
theorem halfturn_row_capacity {n g : ℕ} (p : Fin n → Fin n)
    (turn : ∀ u v : Fin n, u.val + v.val + 1 = n →
      (p u).val + (p v).val + 1 = n) :
    ((univ : Finset (Fin (n-g))).image (colLeg p g)).card ≤ (n-g+1)/2 := by
  classical
  let m := (n-g+1)/2
  let first (i : Fin m) : Fin (n-g) := ⟨i.val, by have := i.isLt; dsimp [m] at *; omega⟩
  have sub : (univ : Finset (Fin (n-g))).image (colLeg p g) ⊆
      (univ : Finset (Fin m)).image (fun i => colLeg p g (first i)) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    by_cases h : i.val < m
    · exact mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩
    · have hi := i.isLt
      let j : Fin m := ⟨n-g-1-i.val, by dsimp [m] at *; omega⟩
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      have hj : (first j).val + i.val + g + 1 = n := by dsimp [first,j]; omega
      let u : Fin n := ⟨i.val, by omega⟩
      let v : Fin n := ⟨i.val+g, by omega⟩
      let x : Fin n := ⟨(first j).val, by omega⟩
      let y : Fin n := ⟨(first j).val+g, by omega⟩
      have ux := turn u y (by dsimp [u,y]; omega)
      have vx := turn v x (by dsimp [v,x]; omega)
      change gap (p x) (p y) = gap (p u) (p v)
      unfold gap
      omega
  simpa [m] using (card_le_card sub).trans card_image_le

end H1LongRows
end

noncomputable section
namespace H2LongRows

open Finset OMAHalfTurnPrice

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have eq := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at eq
  simpa only [Fin.rev_rev] using eq.symm

private theorem turns {n : ℕ} (p : Fin n → Fin n) (h : ∀ i, p i.rev = (p i).rev)
    (i j : Fin n) (eq : i.val + j.val + 1 = n) : (p i).val + (p j).val + 1 = n := by
  have hi := i.isLt
  have same : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
  rw [same,h,Fin.val_rev]
  have := (p i).isLt
  omega

/-- Each orientation uses at most ceil((n-g)/2) old protected lengths. -/
theorem old_lengths {n g : ℕ} (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm * p * Fin.revPerm = p) (B : Finset ℕ)
    (unique : ∀ b ∈ B, ∀ i j : Fin n, i < j →
      gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 →
      (gap i j = g ∧ gap (p i) (p j) = b) ∨
      (gap i j = b ∧ gap (p i) (p j) = g)) :
    (B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p)).card ≤ 2*((n-g+1)/2) := by
  let rows (f : Fin n → Fin n) := (univ : Finset (Fin (n-g))).image (H1LongRows.colLeg f g)
  have reverse (i : Fin n) : p.symm i.rev = (p.symm i).rev := by
    apply p.injective
    rw [p.apply_symm_apply, commutes turn, p.apply_symm_apply]
  have rowbound := H1LongRows.halfturn_row_capacity (g := g) p (turns p (commutes turn))
  have colbound := H1LongRows.halfturn_row_capacity (g := g) p.symm (turns p.symm reverse)
  have sub : B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p) ⊆ rows p ∪ rows p.symm := by
    intro b hb
    obtain ⟨inB,old⟩ := mem_filter.mp hb
    obtain ⟨⟨i,j⟩,he,eq⟩ := mem_image.mp old
    rw [label_eq] at eq
    have e : gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 := by exact_mod_cast eq
    rcases unique b inB i j (mem_filter.mp he).2 e with ⟨x,y⟩ | ⟨x,y⟩
    · apply mem_union_left
      rw [← y]
      exact H1LongRows.in_row_image p i j x
    · apply mem_union_right
      rw [← x]
      have found := H1LongRows.in_row_image p.symm (p i) (p j) y
      change H1Exceptional.gap i j ∈ (univ : Finset (Fin (n-g))).image
        (H1LongRows.colLeg p.symm g)
      simpa only [Equiv.symm_apply_apply] using found
  have le := (card_le_card sub).trans (card_union_le _ _)
  change (rows p).card ≤ _ at rowbound
  change (rows p.symm).card ≤ _ at colbound
  omega

/-- Distinct large legs in one trial give distinct certified fresh colors.
The bound across anchors therefore sums into the exact OMA sum over swaps. -/
theorem sum_gains {G J C : Type*} [DecidableEq G] [DecidableEq J] [DecidableEq C]
    (gaps : Finset G) (trials : Finset J) (good : G → Finset J)
    (fresh : J → Finset C) (color : J → G → C)
    (allowed : ∀ g ∈ gaps, good g ⊆ trials)
    (seen : ∀ g ∈ gaps, ∀ j ∈ good g, color j g ∈ fresh j)
    (distinct : ∀ j ∈ trials, ∀ g ∈ gaps, ∀ k ∈ gaps,
      j ∈ good g → j ∈ good k → color j g = color j k → g = k) :
    (∑ g ∈ gaps, (good g).card) ≤ ∑ j ∈ trials, (fresh j).card := by
  classical
  have each (g : G) (hg : g ∈ gaps) :
      (good g).card = ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := by
    rw [← Finset.sum_filter]
    have eq : trials.filter (fun j => j ∈ good g) = good g := by
      ext j
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hj => allowed g hg hj
    simp [eq]
  calc
    _ = ∑ g ∈ gaps, ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := sum_congr rfl each
    _ = ∑ j ∈ trials, ∑ g ∈ gaps, (if j ∈ good g then 1 else 0 : ℕ) := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      apply card_le_card_of_injOn (color j)
      · intro g hg
        exact seen g (mem_filter.mp hg).1 j (mem_filter.mp hg).2
      · intro g hg k hk eq
        exact distinct j hj g (mem_filter.mp hg).1 k (mem_filter.mp hk).1
          (mem_filter.mp hg).2 (mem_filter.mp hk).2 eq


def legal {n : ℕ} (x y : Fin n) : Prop :=
  x ≠ y ∧ ∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)

theorem legal_of_exclusions {n : ℕ} {x y : Fin n}
    (hx : x.rev ≠ x) (hy : y.rev ≠ y) (xy : x ≠ y) (apart : y ≠ x.rev) :
    legal x y := by
  refine ⟨xy,?_⟩
  rintro i (rfl | rfl)
  · exact fun h => h.elim hx (Ne.symm apart)
  · rintro (eq | eq)
    · apply apart
      simpa only [Fin.rev_rev] using congrArg Fin.rev eq
    · exact hy eq

def view {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n) : ℤ :=
  ((x : ℤ)-i)^2 + ((p y : ℤ)-p i)^2

/-- The visible value from the rook moved into row x to an unchanged anchor i
really belongs to the OMA color set of the exchanged board. -/
theorem visible {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n)
    (ix : i ≠ x) (iy : i ≠ y) : view p x y i ∈ colors (p * Equiv.swap x y) := by
  let q := p * Equiv.swap x y
  have hit : label q (x,i) = view p x y i := by
    simp [label,view,q,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne ix iy]
  rcases lt_or_gt_of_ne ix with lt | gt
  · refine mem_image.mpr ⟨(i,x), mem_filter.mpr ⟨mem_univ _,lt⟩, ?_⟩
    have swap : label q (i,x) = label q (x,i) := by simp only [label]; ring
    exact swap.trans hit
  · exact mem_image.mpr ⟨(x,i), mem_filter.mpr ⟨mem_univ _,gt⟩, hit⟩

/-- Interface for long-row interval certificates. Each incidence consists of
one surviving anchor and an absent squared length. Distinctness is needed
only among the anchors counted for the same trial. The conclusion is the
average-gain hypothesis in the submitted second half-turn reduction. -/
theorem interval_trials {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n)
    (anchors trials : Finset (Fin n)) (good : Fin n → Finset (Fin n))
    (allowed : ∀ i ∈ anchors, good i ⊆ trials)
    (ok : ∀ y ∈ trials, legal x y)
    (survive : ∀ i ∈ anchors, ∀ y ∈ good i, i ≠ x ∧ i ≠ y ∧ view p x y i ∉ colors p)
    (separate : ∀ y ∈ trials, ∀ i ∈ anchors, ∀ j ∈ anchors,
      y ∈ good i → y ∈ good j → view p x y i = view p x y j → i = j)
    (surplus : 3*trials.card < ∑ i ∈ anchors, (good i).card) :
    ∃ z : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal z y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap z y) \ colors p).card := by
  refine ⟨x,trials,ok,surplus.trans_le ?_⟩
  apply sum_gains anchors trials good _ (fun y i => view p x y i) allowed _ separate
  intro i hi y hy
  obtain ⟨ix,iy,absent⟩ := survive i hi y hy
  exact mem_sdiff.mpr ⟨visible p x y i ix iy, absent⟩

end H2LongRows
end

noncomputable section
namespace H2PrimeLegs

private theorem split_prime {p : ℕ} (hp : Nat.Prime p) {u v : ℤ}
    (h : (p : ℤ) ∣ u*v) : (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v := by
  simpa only [Int.natCast_dvd, Int.natAbs_mul, hp.dvd_mul] using h

private theorem squares_zero {x y : ℤ} (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  have hx : x^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  have hy : y^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  simpa using And.intro hx hy

private theorem positive_reps {a b c d m : ℤ}
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=m) (C : c^2+d^2=m)
    (divisor : m ∣ a*d-b*c ∨ m ∣ a*d+b*c) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ad := mul_pos ha hd
  have bc := mul_pos hb hc
  have dot_le : a*d+b*c ≤ m := by nlinarith only [A,C,sq_nonneg (a-d),sq_nonneg (b-c)]
  have hm : 0< m := by omega
  rcases divisor with hu | hv
  · have zero := Int.eq_zero_of_abs_lt_dvd hu (abs_lt.mpr (by constructor <;> omega))
    have det : (a*c+b*d)^2 + (a*d-b*c)^2 = m*m := by
      calc _ = (a^2+b^2)*(c^2+d^2) := by ring
           _ = _ := by rw [A,C]
    rw [zero] at det
    have prod : (a*c+b*d-m)*(a*c+b*d+m)=0 := by nlinarith only [det]
    have dot : a*c+b*d=m := by
      rcases mul_eq_zero.mp prod with h | h
      · omega
      · have := mul_pos ha hc
        have := mul_pos hb hd
        omega
    have z := squares_zero (x := a-c) (y := b-d) (by nlinarith only [A,C,dot])
    exact Or.inl (by omega)
  · have dot : a*d+b*c=m := by
      by_contra ne
      have zero := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (lt_of_le_of_ne dot_le ne) hv
      omega
    have z := squares_zero (x := a-d) (y := b-c) (by nlinarith only [A,C,dot])
    exact Or.inr (by omega)

private theorem product_identity {a b c d m : ℤ} (A : a^2+b^2=m) (C : c^2+d^2=m) :
    (a*d-b*c)*(a*d+b*c)=m*(d^2-b^2) := by
  calc _ = (a^2+b^2)*d^2 - b^2*(c^2+d^2) := by ring
       _ = _ := by rw [A,C]; ring

/-- A prime norm has at most one unordered pair of positive legs. -/
theorem prime {a b c d p : ℕ} (hp : Nat.Prime p)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=p) (C : c^2+d^2=p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast C
  have split := split_prime hp ⟨_,product_identity A' C'⟩
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C' split
  exact_mod_cast eq

private theorem even_factors {a b c d m : ℤ} (A : a^2+b^2=2*m) (C : c^2+d^2=2*m) :
    (a*d-b*c)%2=0 ∧ (a*d+b*c)%2=0 := by
  have square (x : ℤ) : x^2%2 = x%2 := by
    rw [pow_two,Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [h]
  have eqA : (a%2+b%2)%2=0 := by
    rw [← square a,← square b,← Int.add_emod,A]; omega
  have eqC : (c%2+d%2)%2=0 := by
    rw [← square c,← square d,← Int.add_emod,C]; omega
  rw [Int.sub_emod, Int.add_emod (a*d), Int.mul_emod a, Int.mul_emod b]
  have bb : b%2 = a%2 := by omega
  have dd : d%2 = c%2 := by omega
  rw [bb, dd]
  rcases Int.emod_two_eq_zero_or_one a with aa | aa <;>
    rcases Int.emod_two_eq_zero_or_one c with cc | cc <;> simp [aa,cc]

private theorem double_divides {p : ℕ} (odd : p%2=1) {x : ℤ}
    (hx : x%2=0) (div : (p:ℤ) ∣ x) : 2*(p:ℤ) ∣ x := by
  obtain ⟨k,rfl⟩ := div
  have odd' : (p:ℤ)%2=1 := by exact_mod_cast odd
  rw [Int.mul_emod,odd',one_mul,Int.emod_emod] at hx
  obtain ⟨l,hl⟩ := Int.dvd_of_emod_eq_zero hx
  exact ⟨l,by rw [hl]; ring⟩

/-- The odd prime factor in a twice-prime norm also forces uniqueness.
The determinant and the companion sum are even, so divisibility by p
lifts to divisibility by the complete norm. -/
theorem twice_prime {a b c d p : ℕ} (hp : Nat.Prime p) (odd : p%2=1)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=2*p) (C : c^2+d^2=2*p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=2*p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=2*p := by exact_mod_cast C
  have prod := product_identity A' C'
  have split := split_prime hp (u := (a:ℤ)*d-b*c) (v := (a:ℤ)*d+b*c)
    ⟨2*((d:ℤ)^2-b^2),by rw [prod]; ring⟩
  have even := even_factors A' C'
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C'
    (split.imp (double_divides odd even.1) (double_divides odd even.2))
  exact_mod_cast eq


private theorem mod_four_cases (z : ℕ) : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega

/-- Certificate obligation for a surviving entry of the odd-divisor sieve.
Excluding odd prime factors up to sqrt(2*g^2) suffices; no primality test
on the norm itself is assumed. -/
theorem sieve {g b a c : ℕ} (godd : g%2=1) (bp : 0< b) (bg : b< g)
    (survives : ∀ q : ℕ, Nat.Prime q → q≠2 → q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2)
    (ap : 0< a) (cp : 0< c) (eq : a^2+c^2=g^2+b^2) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  let m := g^2+b^2
  have gp : 0< g := by omega
  have gm : 2 ≤ g := by omega
  have big : 4< m := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self gm, Nat.mul_self_le_mul_self bp]
  have lim : m ≤ 2*g^2 := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self bg.le]
  have primeCore (u : ℕ) (hu : 1< u) (odd : u%2=1) (dv : u∣m) (ub : u≤ m) :
      Nat.Prime u := by
    by_contra composite
    have qp := Nat.minFac_prime (by omega : u≠1)
    have qd := Nat.minFac_dvd u
    have ne : u.minFac ≠ 2 := by
      intro two
      rw [two] at qd
      have := Nat.mod_eq_zero_of_dvd qd
      omega
    exact survives u.minFac qp ne ((Nat.minFac_sq_le_self (by omega) composite).trans
      (ub.trans lim)) (dvd_trans qd dv)
  by_cases even : m%2=0
  · have g4 : g^2%4=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases mod_four_cases g with h | h | h | h <;> simp [h] <;> omega
    have b4 : b^2%4=0 ∨ b^2%4=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases mod_four_cases b with h | h | h | h <;> simp [h]
    have m4 : m%4=2 := by
      have e : m%4=(g^2%4+b^2%4)%4 := Nat.add_mod _ _ _
      omega
    have half : m=2*(m/2) := by omega
    have odd : (m/2)%2=1 := by omega
    have hp := primeCore (m/2) (by omega) odd ⟨2,by omega⟩ (by omega)
    exact twice_prime hp odd ap cp gp bp (eq.trans half) half
  · have hp := primeCore m (by omega) (by omega) (dvd_refl _) (le_refl _)
    exact prime hp ap cp gp bp eq rfl

end H2PrimeLegs
end

noncomputable section
namespace H2IntervalCertificate

open Finset OMAHalfTurnPrice H2LongRows

def cols {n : ℕ} (c : Fin n) (B : Finset ℕ) :=
  univ.filter (fun j : Fin n => gap j c ∈ B)

def leftCount {n : ℕ} (c : Fin n) (B : Finset ℕ) := (B.filter (fun b => b ≤ c.val)).card
def rightCount {n : ℕ} (c : Fin n) (B : Finset ℕ) := (B.filter (fun b => c.val+b < n)).card

private theorem after_removing (B O : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (B.filter P).card-O.card ≤ ((B\O).filter P).card := by
  have eq : (B\O).filter P = B.filter P \ O := by ext b; simp [and_assoc,and_comm]
  rw [eq]
  have a := card_sdiff_add_card_inter (B.filter P) O
  have b : ((B.filter P) ∩ O).card ≤ O.card := card_le_card inter_subset_right
  omega

theorem count_columns {n : ℕ} (c : Fin n) (B : Finset ℕ) (pos : ∀ b ∈ B, 0 < b) :
    leftCount c B + rightCount c B ≤ (cols c B).card := by
  let L := (cols c B).filter (fun j => j < c)
  let R := (cols c B).filter (fun j => c < j)
  have left : leftCount c B ≤ L.card := by
    let f (b : ℕ) : Fin n := ⟨c.val-b, by have := c.isLt; omega⟩
    apply card_le_card_of_injOn f
    · intro b hb
      obtain ⟨inB,bc⟩ := mem_filter.mp hb
      have hp := pos b inB
      have e : gap (f b) c = b := by unfold gap f; simp only; omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [e]; exact inB⟩,
        (show (f b).val < c.val by dsimp [f]; omega)⟩
    · intro a ha b hb e
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      have eq := congrArg Fin.val e
      dsimp [f] at eq
      omega
  have right : rightCount c B ≤ R.card := by
    let f (b : ℕ) : Fin n := if h : c.val+b< n then ⟨c.val+b,h⟩ else c
    apply card_le_card_of_injOn f
    · intro b hb
      obtain ⟨inB,bc⟩ := mem_filter.mp hb
      have hp := pos b inB
      have e : gap (f b) c = b := by simp only [f,dif_pos bc,gap]; omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [e]; exact inB⟩,
        (show c.val < (f b).val by simp only [f,dif_pos bc]; omega)⟩
    · intro a ha b hb e
      have eq := congrArg Fin.val e
      simp only [f,dif_pos (mem_filter.mp ha).2,dif_pos (mem_filter.mp hb).2] at eq
      omega
  have dis : Disjoint L R := by
    rw [disjoint_left]
    intro j l r
    exact (mem_filter.mp l).2.not_gt (mem_filter.mp r).2
  have sub : L ∪ R ⊆ cols c B := union_subset (filter_subset _ _) (filter_subset _ _)
  have u := card_le_card sub
  rw [card_union_of_disjoint dis] at u
  omega

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

abbrev Protected {n : ℕ} (g : Fin n) (B : Finset ℕ) :=
  ∀ b ∈ B, ∀ a c : ℕ, 0 < a → a < n → 0 < c → c < n →
    a^2+c^2 = g.val^2+b^2 → (a=g.val ∧ c=b) ∨ (a=b ∧ c=g.val)

/-- Every input apart from the quantified board is finite arithmetic independent
of the permutation. Hence one certificate at a size applies to all half-turn
placements of that size. -/
theorem certified {n : ℕ} [NeZero n] (hn : 3 < n)
    (G : Finset (Fin n)) (B : Fin n → Finset ℕ) (floor : Fin n → ℕ)
    (short : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g.val)
    (unique : ∀ g ∈ G, Protected g (B g))
    (lower : ∀ g ∈ G, ∀ c : Fin n, floor g ≤
      ((leftCount c (B g) - 2*((n-g.val+1)/2)) + (rightCount c (B g) - 2*((n-g.val+1)/2))) - 3)
    (surplus : 3*n < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let middle : Fin n := ⟨(n-1)/2,by omega⟩
  let bad : Finset (Fin n) := {0,(0 : Fin n).rev,middle}
  let trials := (univ : Finset (Fin n)) \ bad
  let old (g : Fin n) := (B g).filter (fun b => ((g.val^2+b^2 : ℕ) : ℤ) ∈ colors p)
  let F (g : Fin n) := B g \ old g
  let good (g : Fin n) := ((cols (p g) (F g)).image p.symm) \ bad
  have boundGap (a b : Fin n) (ne : a ≠ b) : 0 < gap a b ∧ gap a b < n := by
    have va := a.isLt
    have vb := b.isLt
    have ev : a.val ≠ b.val := fun e => ne (Fin.ext e)
    unfold gap; omega
  have cap (g : Fin n) (hg : g ∈ G) : (old g).card ≤ 2*((n-g.val+1)/2) := by
    apply old_lengths p turn
    intro b hb i j ij e
    have u := boundGap i j ij.ne
    have v := boundGap (p i) (p j) (p.injective.ne ij.ne)
    exact unique g hg b hb _ _ u.1 u.2 v.1 v.2 e
  have legalTrials (y : Fin n) (hy : y ∈ trials) : legal 0 y := by
    have h := (mem_sdiff.mp hy).2
    simp only [bad,mem_insert,mem_singleton,not_or] at h
    apply legal_of_exclusions _ _ (Ne.symm h.1) h.2.1
    · intro eq
      have e := congrArg Fin.val eq
      simp only [Fin.val_rev,Fin.val_zero] at e; omega
    · intro eq
      apply h.2.2
      apply Fin.ext
      have e := congrArg Fin.val eq
      simp only [Fin.val_rev] at e
      have := y.isLt
      dsimp [middle]; omega
  have facts (g y : Fin n) (hy : y ∈ good g) :
      gap (p y) (p g) ∈ F g := by
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_sdiff.mp hy).1
    subst y
    simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hj).2
  have counts (g : Fin n) (hg : g ∈ G) : floor g ≤ (good g).card := by
    have L := after_removing (B g) (old g) (fun b => b ≤ (p g).val)
    have R := after_removing (B g) (old g) (fun b => (p g).val+b < n)
    change leftCount (p g) (B g) - (old g).card ≤ leftCount (p g) (F g) at L
    change rightCount (p g) (B g) - (old g).card ≤ rightCount (p g) (F g) at R
    have C := count_columns (p g) (F g) (fun b hb => (short g hg b (mem_sdiff.mp hb).1).1)
    have imageSize := card_image_of_injective (cols (p g) (F g)) p.symm.injective
    have d := card_sdiff_add_card_inter ((cols (p g) (F g)).image p.symm) bad
    have inter : (((cols (p g) (F g)).image p.symm) ∩ bad).card ≤ bad.card :=
      card_le_card inter_subset_right
    have bsize : bad.card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    have f := lower g hg (p g)
    have o := cap g hg
    change floor g ≤ (((cols (p g) (F g)).image p.symm) \ bad).card
    omega
  apply interval_trials p 0 G trials good
  · intro g _ y hy
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
  · exact legalTrials
  · intro g hg y hy
    obtain ⟨hb,absent⟩ := mem_sdiff.mp (facts g y hy)
    have small := short g hg _ hb
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at small
    · intro eq; subst y; simp [gap] at small
    · rw [view_zero]
      exact fun present => absent (mem_filter.mpr ⟨hb,present⟩)
  · intro y _ g hg t ht gy ty e
    have gb := (mem_sdiff.mp (facts g y gy)).1
    have tb := (mem_sdiff.mp (facts t y ty)).1
    have gs := short g hg _ gb
    have ts := short t ht _ tb
    rw [view_zero,view_zero] at e
    have eq : t.val^2 + gap (p y) (p t)^2 = g.val^2 + gap (p y) (p g)^2 := by
      exact_mod_cast e.symm
    rcases unique g hg _ gb t.val _ (by omega) t.isLt ts.1 (by have := t.isLt; omega) eq with h | h
    · exact Fin.ext h.1.symm
    · omega
  · have tc : trials.card ≤ n := (card_le_card (subset_univ trials)).trans (by simp)
    exact (Nat.mul_le_mul_left 3 tc).trans_lt (surplus.trans_le (sum_le_sum counts))


/-- A single table works across an interval. Unique representations are
checked only in the box below Y. The two prefix counts use an X-column
subinterval containing the anchor, and the budget uses the upper endpoint. -/
theorem interval {X Y n : ℕ} [NeZero n] (start : 3 < X) (lo : X ≤ n) (hi : n ≤ Y)
    (G : Finset ℕ) (B : ℕ → Finset ℕ) (floor : ℕ → ℕ)
    (gsmall : ∀ g ∈ G, g < X)
    (legs : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g)
    (unique : ∀ g ∈ G, ∀ b ∈ B g, ∀ a c : ℕ, 0 < a → a < Y → 0 < c → c < Y →
      a^2+c^2=g^2+b^2 → (a=g ∧ c=b) ∨ (a=b ∧ c=g))
    (lower : ∀ g ∈ G, ∀ k < X, floor g ≤
      (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
       + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3)
    (surplus : 3*Y < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  let S := univ.filter (fun g : Fin n => g.val ∈ G)
  have total : (∑ g ∈ S, floor g.val) = ∑ g ∈ G, floor g := by
    apply sum_bij (fun g _ => g.val)
    · exact fun _ hg => (mem_filter.mp hg).2
    · exact fun _ _ _ _ eq => Fin.ext eq
    · intro b hb
      let g : Fin n := ⟨b,lt_of_lt_of_le (gsmall b hb) lo⟩
      exact ⟨g,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
    · intro _ _; rfl
  apply certified (lt_of_lt_of_le start lo) S (fun g => B g.val) (fun g => floor g.val)
      (fun g hg => legs g.val (mem_filter.mp hg).2) _ _ _ p turn
  · intro g hg b hb a c ap an cp cn eq
    exact unique g.val (mem_filter.mp hg).2 b hb a c ap (an.trans_le hi) cp (cn.trans_le hi) eq
  · intro g hg c
    let k := min c.val (X-1)
    have hx : k < X := by dsimp [k]; omega
    have L : ((B g.val).filter (fun b => b ≤ k)).card ≤ leftCount c (B g.val) := by
      apply card_le_card
      intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.trans (min_le_left _ _)⟩
    have R : ((B g.val).filter (fun b => b ≤ X-1-k)).card ≤ rightCount c (B g.val) := by
      apply card_le_card
      intro b hb
      obtain ⟨inB,bt⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨inB,?_⟩
      have := c.isLt
      dsimp [k] at bt; omega
    have floorBound := lower g.val (mem_filter.mp hg).2 k hx
    omega
  · rw [total]
    exact (Nat.mul_le_mul_left 3 hi).trans_lt surplus


/-- Odd-divisor sieving certifies the uniqueness premise independently of the
upper coordinate bound. The remaining interval inputs are integer counts. -/
theorem sieved_interval {X Y n : ℕ} [NeZero n] (start : 3 < X) (lo : X ≤ n) (hi : n ≤ Y)
    (G : Finset ℕ) (B : ℕ → Finset ℕ) (floor : ℕ → ℕ)
    (gsmall : ∀ g ∈ G, g < X) (odd : ∀ g ∈ G, g%2=1)
    (legs : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g)
    (sieved : ∀ g ∈ G, ∀ b ∈ B g, ∀ q : ℕ, Nat.Prime q → q≠2 →
      q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2)
    (lower : ∀ g ∈ G, ∀ k < X, floor g ≤
      (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
       + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3)
    (surplus : 3*Y < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  apply interval start lo hi G B floor gsmall legs _ lower surplus p turn
  intro g hg b hb a c ap _ cp _ eq
  obtain ⟨bp,bg⟩ := legs g hg b hb
  exact H2PrimeLegs.sieve (odd g hg) bp bg (sieved g hg b hb) ap cp eq


/-- The conservative floor used in the 201–1,000,000 interval certificate
fits the half-turn floor even when rounding adds one old length per side. -/
theorem old_floor_le {L R mid both q excluded : ℕ}
    (oneSide : mid ≤ max L R) (twoSides : both ≤ L+R) (reserve : 4 ≤ excluded) :
    max (mid-q) (both-2*q) - (excluded+1) ≤
      ((L-2*((q+1)/2)) + (R-2*((q+1)/2))) - 3 := by
  omega

end H2IntervalCertificate
end

noncomputable section
/-! Replay an interval table using upper-triangular rows of squared norms.
A bit in the collision mask marks equal norms arising from different
larger legs. Numerical witnesses are independent of the permutation. -/
namespace H2IntervalReplay
open Finset OMAHalfTurnPrice H2LongRows

structure State where
  squares : ℕ
  reached : ℕ
  collisions : ℕ
deriving DecidableEq

def step (s : State) (a : ℕ) : State :=
  let sq := s.squares ||| (1 <<< (a*a))
  let row := sq <<< (a*a)
  ⟨sq,s.reached ||| row,s.collisions ||| (s.reached &&& row)⟩

def scan : ℕ → State
  | 0 => ⟨0,0,0⟩
  | k+1 => step (scan k) (k+1)

private theorem square_hit {b k : ℕ} (bp : 0< b) (bk : b≤ k) :
    (scan k).squares.testBit (b*b) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [scan,step,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : b=k+1
    · subst b
      right
      simp [Nat.one_shiftLeft]
    · exact Or.inl (ih (by omega))

private theorem current_row {a b : ℕ} (bp : 0< b) (ba : b≤ a) :
    ((scan a).squares <<< (a*a)).testBit (a^2+b^2) := by
  rw [Nat.testBit_shiftLeft,pow_two,pow_two]
  simp [square_hit bp ba]

private theorem reached_hit {a b k : ℕ} (bp : 0< b) (ba : b≤ a) (ak : a≤ k) :
    (scan k).reached.testBit (a^2+b^2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change ((scan k).reached ||| ((scan (k+1)).squares <<< ((k+1)*(k+1)))).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases e : a=k+1
    · subst a; exact Or.inr (current_row bp ba)
    · exact Or.inl (ih (by omega))

private theorem collision_persists {k j d : ℕ} (hi : k≤ j)
    (h : (scan k).collisions.testBit d) : (scan j).collisions.testBit d := by
  induction j with
  | zero =>
    cases k with
    | zero => exact h
    | succ k => omega
  | succ j ih =>
    by_cases e : k=j+1
    · simpa [← e] using h
    · simp only [scan,step,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inl (ih (by omega))

private theorem collision_hit {a b g c k : ℕ} (bp : 0< b) (ba : b≤ a)
    (cp : 0< c) (cg : c≤ g) (ag : a< g) (gk : g≤ k) (eq : a^2+b^2=g^2+c^2) :
    (scan k).collisions.testBit (g^2+c^2) := by
  apply collision_persists gk
  cases g with
  | zero => omega
  | succ g =>
    change ((scan g).collisions ||| ((scan g).reached &&&
      ((scan (g+1)).squares <<< ((g+1)*(g+1))))).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨eq ▸ reached_hit bp ba (by omega : a≤ g), current_row cp cg⟩

private theorem unique_ordered {k g b a c : ℕ} (bp : 0< b) (bg : b≤ g) (gk : g≤ k)
    (cp : 0< c) (ca : c≤ a) (ak : a≤ k) (eq : a^2+c^2=g^2+b^2)
    (clean : (scan k).collisions.testBit (g^2+b^2)=false) : a=g ∧ c=b := by
  have same : a=g := by
    rcases lt_trichotomy a g with lt | e | gt
    · have h := collision_hit cp ca bp bg lt gk eq
      simp [clean] at h
    · exact e
    · have h := collision_hit bp bg cp ca gt ak eq.symm
      simp [eq,clean] at h
  subst a
  have sq : c^2=b^2 := Nat.add_left_cancel eq
  exact ⟨rfl,by nlinarith only [sq, Nat.zero_le c, Nat.zero_le b]⟩

theorem clean_unique {Y g b a c : ℕ} (bp : 0< b) (bg : b< g) (gy : g< Y)
    (ap : 0< a) (ay : a< Y) (cp : 0< c) (cy : c< Y) (eq : a^2+c^2=g^2+b^2)
    (clean : (scan (Y-1)).collisions.testBit (g^2+b^2)=false) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  rcases le_total c a with h | h
  · exact Or.inl (unique_ordered bp bg.le (by omega) cp h (by omega) eq clean)
  · obtain ⟨r,s⟩ := unique_ordered bp bg.le (by omega) ap h (by omega)
      ((Nat.add_comm _ _).trans eq) clean
    exact Or.inr ⟨s,r⟩

def bit (m k : ℕ) : Bool := decide ((m >>> k)%2=1)

private theorem bit_eq (m k : ℕ) : bit m k = m.testBit k := by
  rw [bit,← Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero]

def prefixCount (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => prefixCount m k + (bit m k).toNat

def lengths (X m : ℕ) := (range X).filter (fun b => bit m b)

private theorem prefix_card (m k : ℕ) : (lengths k m).card = prefixCount m k := by
  induction k with
  | zero => simp [lengths,prefixCount]
  | succ k ih =>
    rw [lengths,range_add_one,filter_insert]
    by_cases h : bit m k = true
    · rw [if_pos h,card_insert_of_notMem (fun e => Nat.lt_irrefl k
        (mem_range.mp (mem_filter.mp e).1))]
      simp [prefixCount,h,← ih,lengths]
    · simp [h,prefixCount,← ih,lengths]

private theorem cut_prefix {X k : ℕ} (m : ℕ) (hk : k< X) :
    ((lengths X m).filter (fun b => b≤ k)).card = prefixCount m (k+1) := by
  rw [← prefix_card]
  congr 1
  ext b
  simp only [lengths,mem_filter,mem_range]
  constructor
  · rintro ⟨⟨_,bit⟩,le⟩; exact ⟨by omega,bit⟩
  · rintro ⟨lt,bit⟩; exact ⟨⟨by omega,bit⟩,by omega⟩

theorem lengths_le_card {X k : ℕ} (m : ℕ) (hk : k< X) :
    ((lengths X m).filter (fun b => b≤ k)).card = prefixCount m (k+1) := cut_prefix m hk

private theorem prefix_mono (m : ℕ) {a b : ℕ} (h : a≤ b) : prefixCount m a ≤ prefixCount m b := by
  rw [← prefix_card,← prefix_card]
  apply card_le_card
  exact filter_subset_filter _ (range_mono h)

def rowOK (X Y width M m f g : ℕ) : Bool :=
  if m=0 then decide (f=0) else
  ((List.range X).all (fun b => !(bit m b) ||
     (decide (0< b ∧ b< g) && !(bit M (g^2+b^2))))) &&
  ((List.range ((X-1)/width+1)).all (fun j =>
    let q := 2*((Y-g+1)/2)
    decide (f ≤ ((prefixCount m (j*width+1)-q) + (prefixCount m (X-(j+1)*width+1)-q))-3)))

def verify (X Y width M : ℕ) (mask floor : ℕ → ℕ) : Bool :=
  (List.range X).all (fun g => rowOK X Y width M (mask g) (floor g) g) &&
  decide (3*Y < ((List.range X).map floor).sum)

private theorem range_sum (f : ℕ → ℕ) (X : ℕ) :
    ((List.range X).map f).sum = ∑ g ∈ range X, f g := by
  induction X with
  | zero => simp
  | succ X ih => simp [List.range_succ,sum_range_succ,ih]

/-- The mask and the floor array are literal certificate inputs. The width
checks consecutive blocks of anchor columns by monotonicity at both ends. -/
theorem replay_up_to {X Y n width M K : ℕ} [NeZero n] (start : 3< X) (lo : X≤ n) (hi : n≤ Y)
    (width_pos : 0< width) (cap : Y-1≤ K) (exactMask : (scan K).collisions=M)
    (mask floor : ℕ → ℕ) (checked : verify X Y width M mask floor = true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  simp only [verify,Bool.and_eq_true] at checked
  obtain ⟨rows,large⟩ := checked
  have intervals (g : ℕ) (hg : g∈range X) := List.all_eq_true.mp rows g
    (List.mem_range.mpr (mem_range.mp hg))
  have data (g : ℕ) (hg : g∈range X) (b : ℕ) (hb : b∈lengths X (mask g)) :
      (0< b ∧ b< g) ∧ (scan (Y-1)).collisions.testBit (g^2+b^2)=false := by
    obtain ⟨bx,hit⟩ := mem_filter.mp hb
    have r := intervals g hg
    by_cases empty : mask g=0
    · simp [empty,bit_eq] at hit
    · simp only [rowOK,if_neg empty,Bool.and_eq_true] at r
      have q := List.all_eq_true.mp r.1 b (List.mem_range.mpr (mem_range.mp bx))
      simp only [hit,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
        Bool.not_eq_true'] at q
      have h : (0< b ∧ b< g) ∧ (scan K).collisions.testBit (g^2+b^2)=false := by
        simpa only [exactMask,bit_eq] using q
      refine ⟨h.1,?_⟩
      cases v : (scan (Y-1)).collisions.testBit (g^2+b^2) with
      | false => rfl
      | true =>
        have e := collision_persists cap v
        simp [h.2] at e
  apply H2IntervalCertificate.interval start lo hi (range X)
    (fun g => lengths X (mask g)) floor (fun _ hg => mem_range.mp hg)
    (fun g hg b hb => (data g hg b hb).1)
  · intro g hg b hb a c ap ay cp cy eq
    have d := data g hg b hb
    exact clean_unique d.1.1 d.1.2 ((mem_range.mp hg).trans_le (lo.trans hi)) ap ay cp cy eq d.2
  · intro g hg k hk
    have r := intervals g hg
    by_cases empty : mask g=0
    · simp only [rowOK,if_pos empty,decide_eq_true_eq] at r
      simp [r]
    · simp only [rowOK,if_neg empty,Bool.and_eq_true] at r
      let j := k/width
      have jle : j≤(X-1)/width := Nat.div_le_div_right (by omega : k≤ X-1)
      have q := List.all_eq_true.mp r.2 j (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at q
      have l1 : j*width≤ k := Nat.div_mul_le_self _ _
      have modw := Nat.mod_lt k width_pos
      have kd : k%width+j*width=k := by simpa [j,Nat.mul_comm] using Nat.mod_add_div k width
      have l2 : X-(j+1)*width+1≤ X-1-k+1 := by rw [Nat.add_mul,one_mul]; omega
      have leftBound := prefix_mono (mask g) (Nat.succ_le_succ l1)
      have rightBound := prefix_mono (mask g) l2
      rw [cut_prefix _ hk,cut_prefix _ (by omega)]
      exact q.trans (Nat.sub_le_sub_right (Nat.add_le_add (Nat.sub_le_sub_right leftBound _)
        (Nat.sub_le_sub_right rightBound _)) _)
  · have sum := of_decide_eq_true large
    simpa [range_sum] using sum
  · exact turn

theorem replay {X Y n width M : ℕ} [NeZero n] (start : 3< X) (lo : X≤ n) (hi : n≤ Y)
    (width_pos : 0< width) (exactMask : (scan (Y-1)).collisions=M)
    (mask floor : ℕ → ℕ) (checked : verify X Y width M mask floor = true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card :=
  replay_up_to start lo hi width_pos le_rfl exactMask mask floor checked p turn

end H2IntervalReplay
end

noncomputable section
namespace H2Range201To250
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def collisionMask : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000020000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000100000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000004000002000000000000000000000000000002000000000000000400000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000020000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000004000000002000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000010000000000000000002000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000020000000000000000000000000000000000000000000010000000000002000000000000000000000000000000000000000000100010000000000000000000000000000000000000002000000000000000000000000000000000000000000002000000000000000002002000000000000000000000000000000000000000000000000000000100000000000000000100000000000000000000200000000000000000000000020000000000020000000000000000000004000000000000000000000000000000000000000000000000002000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020010000000100000000000000000000000000000000400000000000000000000000000000020000000000000000004000000000000000000000000000000010000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000002000000000000000000000000000000000000020000000000000000000000000000000010000000000000000000000000000000000000000000000000000020400000000000000000000000000000000000000000000000000040000000000000002000000000400000000000000000000000000000000000000000000000000000000000000000004000000000000000400000020000000000000000000000000000200000000000000000000000020000000000000000000000000000000000000002000000000000000300020000000000000000000000000000000000000002000000000000000000000000000000100020000000000000020000010000000000404000000000000000000000000000000000002000000000000000000000004000000000000020000002000000000020002000000000000000000020004000000000000002000000000000000000000000100040000000000000000002000000000000000100000000020000020000000000000000000000000000006000020000000000000000000000002020000000000000000000000000020000000000000000000000000002000000000000000000000000400000000000000000000000000000004000000000400000010000000000000000000000020000000000000000000000000000000000000000000000000200000000000000000000000020000000000000000000000000000000000000000000400000000000000000004000000000000000000000000100000000002000102000000000000000000000000000000002004040000000000000002100000000020002000000000000000001400000000000000020000000004000000000000000000000000000000000004000000000000000000000000000004000000100000020000000000000420000000000000000000000002100000000000000000002000000002000000000000000000000000020000000002000000000000000004000000000000000000000000000000000020000000000000000000000000000000002000010000000500020000000000000000000000000000000000000000000000000000000000020002000000000400000000000000020000200000000001000010000000000000000000000000000002000000000000000000000000000010002000000000000400002200000000000000010000002002000000002000000000020000000000000420000000000000000000000000000020000002000100000000000000000000000000000000000000040002000000000000000000000000000000100000010000000002020000000000000400000000022000000000000000000000000000000010002000000000000400000000000002020000000000000400000000000000000000000020000000000010000000000400000000000000000000000004000000000000000420000404000000000000000002000000000000000000000000000000000024020010000000000000000000000020000200000000020000000400000000000000022000000004000000000000000000000000000000010000000022000000002000002004010400000000002000000000000000020000000000000000000002020000000002000000000000002000002000000002000004000000000000100000000000000000000000000000000004000000000000000004000404022000000000000000010000040000020000000000002000000000002100000000000000000400000000000000000000000000000020000020040000020004200000000000000000000010000000000000000000000002000002000030010000000000000000000000000100000400000004000000002000000000000000100000000020000000000000000000000400200000020000100400200020000000000000000000020000000004000000000010000000000420002002000000000000000000000000000002000400000010000000020000010002100000000000000000000020000000000000022000000000000000200002040000000000002000000000000000000000002000000000000000002000002000000000020400000000000002000021000004000400000006000000000000000000000000000004000200000000000000002000020000000000020420000000000000020000000020002400000010002000000004040002000400000002010000000400300000000000000010000000002000010000100010000000002000000004000000000020020000000004000000020000000020010000200000000000000000000420020020000000000002000002100100000000000002000000200000000020000000000100000400000002000426000000000400001000000000000020000000002100000000220000100022000004002000000000000002000000000002000000020000000000100004000000000000000000002000010004000000020000000004000002000000020100102004000004000000020400100000040000000000000002000020000000000100000004030030000000002000002000100000002002000420000400000000020000000000000400000000002000000004000002000420000000000100000400010000000000000000040000020000020000020002000000000010000400000002000420000004000020000000000000122420200000000000000004000006000000000000000000000010010020100000040000000000020000000000000000000410002004000004000006000020000000000100020000000002000000000010000000020400010002000004002002040000002004000000000020000000000004020400002400000000000000020000002004000001000402000000000100020020201000002000000000002000000006000000000020000400002402020004020000100010000022040000020000000000000020000000002000000014010000000000000200000000000404130000000020000010040000020404200000000022020000000020000000000000000000002210000020130000000002000404000000002000020020220002000400002002000100000020000404000400030000002000001000000002020000000110020000020004002000100020000000000000060002010000000400000020002002200004000000120010000000002100000000010000020424000012002100040024010000000010000200000000020000000006002000300000050000100002000000140400000000100000002100000000000020020012000002020000002000000420000000000006000000002002000001000400000000020004000000000420000020002000020004100020000520300000000000020000000006110700000000002000002004000002002400000212000000020004000000000006010000060102000000200020020000000014002000020000020000002410000020000400021000040020000402000010000100020010000004100024000000000502020020000002010000000200002004000000000502100400020000040024022002020000000003000012002000120000000000100404000600002100020404100000000020000004000001022000000022040420000400000002000004030002000420000010020100000010040000000020002000122000002004220000000402000012200400000004010002120014020200020000200004000000002400000002012100020000023002100410000000000100020004010020000400000002002000120024010422000420200006040000000000200100000020120410001400000020000102100420000000002420000002000026000000000400002102100404210404110500000000002000010200000402020000020214002002020012002002000020000100040000000424012002022004000000002020060000012000302020000004022404001000010002000420010410062000120004002000100002000400020502020206020000000420000010002000020016022000102104002000002200020002202032000523002002000104000404002002120420010200000514022402010402000420320020042400010024210002020030020500002000020404010032001004022210000102022004000000100020010020042400020004220012000100002014020102020402012104000420000020102002020024000206000402002010000420120404200400122421000024102400000024000022000402062100022000020024012002100020200120042010020004012004000405000412222004020000000422310406020020002100001404000002000004000030062105022014212002100020002000000030020402000006020420002200000104000004060202002420002000002030020000100004040020010410002002022004000400100502020402000010001024000412022402000414022220020004000120100222002000102504020000030002022400100304000520020030010202122420200000042000002006200002000420000010011000100004020006112000040000002120000400030424010420020012040000020402200002160435000000002004052426000002000024000000012002020020022022100410000002060116000000320014000424002000002502000004010022100422000600002404021024000600000120000000022100030404220000100020010022002030002024000002000402040030002400022424012006020534000000000000002004310002000026000030230102020012000000000400000600100120000006000006002022000014040220110004000002012220000000102400020400122400000424022230002000030004020000020400000420042122020004000002010400100012002400120004032400120524000001002000221002100012000420010000002102000024000004140400002000122514020000002422000024000710002100000024010024122122000020052002020104000020020403000014000100000204000026000420040020102110001400020402002420200112040402020000210006102400020002022020020000010006020000020414000000022406000500100020010000102010022004210010000622100012000124020004000422100400000604000000030000002012020424022010042004020000222002000620010020000102040006012412001020000220022004102004030004000430022400140000030026210400002001000010002400000014000000320022000106002102001020000002000406000030002122022404212022000400000400022000020004020000003000000214020022120100040400100430001404042106000004010022000400020404002424022405000002100004020200002410030004030022000420020410042120000100220022100200012004020004020604110002200424060010002102020004010500100022000026020010000002202002000421000000000000050120000006100420002202020430222104000002000400200014042020002006000000102421000020200000020006000100020400100210012000000014000006020410020020102102020004000022050020002102001502020032030006000404000002012004003004040000000120100414042020022004002002020035000004200102020104012014000424012210000000020004002002100400002000102222020400110422000021000410022004020024000002102410000200000122021020030212010400000010040424000004230400120430020004002000022000002410000120040022002000020016020020100420000004002304020424200002012000100000002400020206010000000024020000102000002400010102000420000010070100020020000002100420000026102120000004000002021420000410002104200000020002100022000420042020000024320400000404010002012120020006000402302402042600022004001106042200020000102010020002020024010002100022002000200424020000010002020020002606022100120024020003100400000002052000000406030000000020000114002120020000010004000424002206000012021404100022002404020000022000020424200006000400020020002100020205020420002402100010000020020004010402102000000420042410000024230030000421002414012400100206022100002024000300002100022006000400020420000000042100020004012002000001000020120406020024002106200422100010000500000414000022100034000004060501020000002006062420000420020000110002010002300420000100002404023100020006002022000010002404120000200002012420002002100100000604020022020400020210000500122034050002000520002000042000010004020104000724000010200000022020020000100420022200000100001020010032000420010016002004000020010022100520000000022022010404112400002004100200002100020104000402000422021000020302020006202002000420020014002000020014000006110420000020030000021002000402000424302000042100010014000006142003020402000004020024010022012024000236000020020000012000100402020402002036002004220102040600002020002102020006000000000430020400022504201404030004032424000012020120000000230002140030000000102012000000020402000520000210020020022406002002100030010000142120022002300004000402020114002004020410000002320410040204002000020004010224000400022030042000102000201002102404002100002002022001000004000420000000022500000006050202100430020002000000020404022122040121020012022100122104020400100002000220002024200024000002010402002410002022020004011002000024002400010400022024112000000424000010020004022000002406100414000000060512020002210002000020000010002004020204012002000030002224002430230504020000020400100004002002000004202000120001000400000522000006110026000520000100002000020034010026022420000002040200022404010010000420020002002102102006000022100020032204002004021004100402002020100012060122120006000000110420000020202000020000000112000004002430002100020402000202000420002400042102020404222402020400000110021000000410030000100424000304102000002024010100000422000014012400000104022406100020000400202100020004030002200020060230002000020016000000100402020000100004000024200036020023002410000404100404020022010402010002000110021400040002000020022020002004002004200006102431000004002020010220110002001420000610002100120004002000022404000002042104020006120022000420000014022002020006010020230500020000002414021404002002000020200010050504020022000000102420022400000110000306000010000420100614002020102000012604100020000020000420020006210000000403020026000000060020000022102404010200012100023004142002010426000402062100020400010122102432002000000004020100000012200400100010002024012104020002120022202002062004020104130010000026000010202000000006010000100520020002100026021004000002000400010030002002022004202002020420020000102002040420100002002022002214000520200000010002020030000004002200010006200406022401100010012500120004000002000020040024102102020002010400002020000430042200020004200020120600000002022000020424110102020420000010002004022014000400100402001000000120022020210402020400002402000120020004020002120020002601122000020404000030002000000010042002002514000404000021000000002110060006022000000502122230000000000404010022000422000000042014020004202002020024000016000020020122000406100420030420012120202024000002020400100014000400020000230420100025000004002002022004000020003420000214002100230404000002100400020004002526002000010002000620000110000002030004010502000420000620000000021002030212002024002004042000100014000002062420010000000010022004010402200022000120020500020004002002100424000000142000010020222000000403100400022000120300000002120410000020002102022024010022000422010020040004020000210000100401002100002032000004030024000422020200000000122004040226100400210402042400020402200034022222020110002104000004000402100020020401000420021004000012000420000412020100020024200000142420002024020100020002102004022420010002002406000004010006100500220000062010020024002106002001000030002100040404000020320022000200012000021000002420020400002010002101022016212002040500020020102400000024120002000404000210000004020030000406110420000400022700000006220026000020000010003002020404032500000022020200000020022400010030022020102010040120020414020102102400000404202104020000020002000404002010002104022024010202100404000000042402022400300402000420000400012024100004000020100022040002100100021024110002000022000404042420030402010000122520002000002000020004000002020406100210010000000006000002000024200020042300020404010004032420000030000100102002002000030420000202002030001004000500000422020010022404000002001002100224020000002100020004012014200400000510002000020404020002100406002000102002020004110002040425000012002104020000000402120022002204000110020424060011012420000120042102000020010422122522000000102420000026000016000002010204022100022000000200100400002022040100020524200412000400020030002000020014000006000412000000000004031000012022000420100036020120020400220102100004030000022104042004010002000400100220002004010006010020112020000400002002020004020422020421002420002000020210000002100400010204002102023024002000020522000010062000002004212006140400000004020002020000012002200020000004000402200124000002020430020004042024020024000002010400000432000100020412030004100520000200002000020004140402002500200010020122120004200020000627000002322000002000100000000424000216000406022000030002100420020022042020010000010122000400100004002000020204020022102036000000002500002004110004000020020410002002000006200502000101000420020420022004000102000020020210002000120404020402120432001000040404020100010002002620000436000020002034010002102414000300012000021006010002002020200414060020020014220000102420000000000102000026000022030400100404002104020404012002020420022000100004022004202000000020100010202124040000002402102024020600102120001004020006000400012010040000022004010022140020020000002000040006000410220424062012002100020022022023000402000024102100020024210010000400102002022500022204010102120400002004000000021000000310002420000024012000020006200002000421000000002010020404100006002024000410002000300014070004102022000102042200010426200002000007002010012106022104000002000420000400020520001024002002000424000010040104120004222002120424002000000024010200000006000420002012022000100400020002100002000400020110020004300000000420002414002000060024012000000400020200002420022100110002020420220002052000000404000002100400000022000100000022010402001420000300022100000016010000102022002004062400022000000022002020000010003020020404000002120400020224002104021024160402010002010010002020020000210002100001000422002012020404030026000406002230000002220020000500100420010022050102000004022400000120000410022000020004030404300030000200102012032004000000000420000010040104020106002000100434000000122520002400010012020020040010002000020006000006002520000100040020022400210106002401020002002100102006000000100420020006002010220000010002000024020032062102122004010000100604000404000020030004000022000404100610000402020016002024000424202000002102020004200400040422010000001002020000030002300424000000022010211004010512020400000002002000120024000002140002020120002500022004002000022424000234000100000004002002100004002024172000020402000002000401020030002502020010000006102020000200022104020000010402000400102002042420000404210502000520000000000014002024010020000020020210022020020014040024100422012400002100020006120012022400020010002100000204000006000420000402002006001024022422000120100014060200000000002002002425002000100500060025010402000022000212002400020006000002100130000026062000000004332000000420020014012004020424000400122404000020002100021002000200000422100110042600122020210020110424000002010004020404002112000400000202012504002004000002100430000402042000020104000002000020000400220400000006030000100004002000102022021404120402000000202410000120000024200002000420000000022510020004002006020420040010000120020020010002000400021400022004000004200036022001000014202000030404000022100020000206002000002006000010022420120114002000020404020000120403002000002000060006010122000420002032000100020014000102120020020000040104002002200406000220100004002120000010030002000422000400100000021420000410000424000010002100020104202000100421010004002102020000000402202420120220020006000014012002020400021020042004020024010002000620002010000402020100022002102430000204002012001004010222000400000100040020020004011006100230000420002400022004002004022520020030002002000004040022130000000000020104000404210026010420022012000000022004012002100422000220020420020020102402000400200410042500000022220120100434000000002000022404100002000002000210022102120004010400000120000004042030020004022000040403000010002106020034000022000422000400002500223004012000020400002014022205120010210000120434000420002006000102010000000420000210032024020004000006002024000002140100020406010020010402100012202100020400002102100500020000002020021020000004000420102010042000030004200002142420002000000100000002020012000024002202002000120024010024102420000000002620030004010402000023000400000400022006022000100420000200100110020402000002000406000030002502000024000002030010020020002010000004000422020424040222010100020026000006100424010100042100000026200006000420000010002000120422012022100020000402002000000404012200020402020410042002020104200002100400000000202024022204010000001020002410002104020400030002100520002000040014020002100002000021000004022402002024000404302400010200122000003004112012000020020030042000022004212402000422000002100002020004000420000400020014002500020024000202100020000020010500020000300022000420000010000120060010010006100400002220000000000004040022000420002012042420100104000000100401020004022102022005000000030420100300002020010024000002122404000404102000020004212012000424000430020104000204000002002030010200020112021000010402000420002004000100002004210402100422022000102000022424020006002022000010002020220100040000100422000004142124020000000402000600010030002000022006010002000402002500020000021004030104002400000012000120020400220022120030000006002100000004000006202420120014002404020004010002002020020002042020010406200000000023000430202120000004020002000414002200002500020006102022020420000010040000020414220400100522000102022014020000132002000424020200012000000020020002100402000400062520000024010002000020000034002002020204010000100020060002002006001006000122000400002000002004020414000022000421000000202110020004010006010500000212000022000402010004100020020400060024022004010010000421102010000020020400002006100020040202002100020004020010000424002004042100020010200002142404020020002002030004000002200500000012022102120004000002100420000020000420020024230000010424000000022400000004010402120010002204002000220004012006000020020030042100020006003404100424020002010100020004102002002002000610022100120404010020010430000000040002020404200102000420000010000004002000000402102424000020102120001020020002000420000414020000022004030002000105000004002020022200110002002422110210002002020004000420100400020000022100020024200012000420000002002100040024012020100520000206000400001002020002022420100400042504000004200002120020000400002020020006020002000400000130000400020004010204102420000000002200020004220412000421002010002000120414000102000422022400002104022024012002000004100014040120020002010002120420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem mask_exact : (scan 249).collisions=collisionMask := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev Gain {n : ℕ} (p : Equiv.Perm (Fin n)) :=
  ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
    3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card

namespace I201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0xfff79770ee92ac816114079d4f298c1710a941da85b58a2148,
  0x74bea04c708e0720440180210146429c40318e031007218a22,
  0x3bda5fd7653a5006b4ad22521c058c231440b1a54a42d43128,
  0x7975627ad600286800468429680a4600a10318062425431a0,
  0xdf779af41a42b190641140604ca319ca3094a408843114450,
  0x5bdbfc4dae33d60039854b4ec7212b130af418e24392718ca,
  0x2e61dbe49144709424184c330061018a1290a42984609c210,
  0x12d74a6a6690a4091282802c4008521001234006940140124,
  0xbecfd135091116852143580714a96b11521109034a441580,
  0x2fe04518882384e229427014802144320ca02802320c830,
  0x3d4a7a5c878c03310ea730610ad855906e43065794aa215c,
  0x8f9cf509c643182619c26290e52884280ca33948029c800,
  0xad91d004852e480a12000c2452140529624a5231a10958c,
  0x61fd220011a8494052b580281880b429481002b50c0a4a8,
  0x3741430988228c27184213924001466714e1390a7014600,
  0xe2b250a38c87484c37200b11d68301653bd01608ae50c8,
  0xa36e13180305c662986511127014611808530c41384202,
  0x5d91ac4048503080284a4435a4611080a02d015812a40c,
  0x3e85082b185691814b505604882a50d620250b524295a0,
  0xd02409c223900010c87204a238407094a61180218c242,
  0x24b8655b10f535e31b40f30d471a5855940f70d4c3316,
  0x80319040000071102029881284a32808610846114670,
  0x0,
  0x0,
  0x4c521c812194319c4129053390c7188e519022094842,
  0x510ac695e71a08e100055a1ae305ca1294c1302d09c2,
  0x7280c428444204e511ca2218c239c05294c1388650]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[63, 39, 49, 35, 35, 57, 28, 14, 31, 18, 45, 25, 23, 17, 21, 31, 9, 10, 14, 7, 31, 2, 0, 0, 4, 7, 2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (200-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (200-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify 201 205 5 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 201≤ n) (hi : n≤205)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay_up_to (by decide) lo hi (by decide) (by decide) mask_exact B floor checked p turn
end I201

namespace I206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x1aeffdcfef48d3bdc142c44628ab0810e61447101c93accf514a,
  0xbefe7bb4bf3d4153806611002314641902731c21098e121cc32,
  0x7e2f737b3af525882a585214042810d4a52d2102c0a10128084,
  0x3ff5bf2ffc8c420d4940c610a8404214308c624a143009024ac,
  0x2cbbbb58c6188701c6019867280072888d10ce300084304842,
  0xfff79770ee92ac816114079d4f298c1710a941da85b58a2148,
  0x74bea04c708e0720440180210146429c40318e031007218a22,
  0x3bda5fd7653a5006b4ad22521c058c231440b1a54a42d43128,
  0x7975627ad600286800468429680a4600a10318062425431a0,
  0xdf779af41a42b190641140604ca319ca3094a408843114450,
  0x5bdbfc4dae33d60039854b4ec7212b130af418e24392718ca,
  0x2e61dbe49144709424184c330061018a1290a42984609c210,
  0x12d74a6a6690a4091282802c4008521001234006940140124,
  0xbecfd135091116852143580714a96b11521109034a441580,
  0x2fe04518882384e229427014802144320ca02802320c830,
  0x3d4a7a5c878c03310ea730610ad855906e43065794aa215c,
  0x8f9cf509c643182619c26290e52884280ca33948029c800,
  0xad91d004852e480a12000c2452140529624a5231a10958c,
  0x61fd220011a8494052b580281880b429481002b50c0a4a8,
  0x3741430988228c27184213924001466714e1390a7014600,
  0xe2b250a38c87484c37200b11d68301653bd01608ae50c8,
  0xa36e13180305c662986511127014611808530c41384202,
  0x5d91ac4048503080284a4435a4611080a02d015812a40c,
  0x3e85082b185691814b505604882a50d620250b524295a0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[64, 53, 34, 37, 32, 57, 29, 43, 24, 29, 48, 22, 3, 25, 7, 38, 16, 18, 6, 14, 21, 3, 1, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (205-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (205-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify 206 210 5 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 206≤ n) (hi : n≤210)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay_up_to (by decide) lo hi (by decide) (by decide) mask_exact B floor checked p turn
end I206

namespace I211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x3dcf775d7dbbef4396f595a7195c52a9ca70d8b598c4690667a42,
  0x1fadeefdd98616ea690424384c510ca2214050986210807080e42,
  0xfdff7b9b75fd881c1031ac095a56a58d2b404421256112d01180,
  0x777ff7bcad47ee498621096a508431a0492a00902d6a5a82800c,
  0x3feef77f8771346a09c622880598845080050140500cc1180872,
  0x1aeffdcfef48d3bdc142c44628ab0810e61447101c93accf514a,
  0xbefe7bb4bf3d4153806611002314641902731c21098e121cc32,
  0x7e2f737b3af525882a585214042810d4a52d2102c0a10128084,
  0x3ff5bf2ffc8c420d4940c610a8404214308c624a143009024ac,
  0x2cbbbb58c6188701c6019867280072888d10ce300084304842,
  0xfff79770ee92ac816114079d4f298c1710a941da85b58a2148,
  0x74bea04c708e0720440180210146429c40318e031007218a22,
  0x3bda5fd7653a5006b4ad22521c058c231440b1a54a42d43128,
  0x7975627ad600286800468429680a4600a10318062425431a0,
  0xdf779af41a42b190641140604ca319ca3094a408843114450,
  0x5bdbfc4dae33d60039854b4ec7212b130af418e24392718ca,
  0x2e61dbe49144709424184c330061018a1290a42984609c210,
  0x0,
  0xbecfd135091116852143580714a96b11521109034a441580,
  0x0,
  0x3d4a7a5c878c03310ea730610ad855906e43065794aa215c,
  0x8f9cf509c643182619c26290e52884280ca33948029c800,
  0xad91d004852e480a12000c2452140529624a5231a10958c,
  0x0,
  0x3741430988228c27184213924001466714e1390a7014600,
  0xe2b250a38c87484c37200b11d68301653bd01608ae50c8,
  0x0,
  0x0,
  0x0,
  0x0,
  0x24b8655b10f535e31b40f30d471a5855940f70d4c3316]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[76, 37, 47, 40, 27, 54, 42, 24, 26, 21, 46, 18, 32, 13, 19, 38, 11, 0, 16, 0, 29, 5, 8, 0, 3, 12, 0, 0, 0, 0, 16]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (210-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (210-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify 211 216 6 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 211≤ n) (hi : n≤216)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay_up_to (by decide) lo hi (by decide) (by decide) mask_exact B floor checked p turn
end I211

namespace I217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0xfffffdf3dfdb77df8729945304b131c673054031c6321c65298670,
  0x7fffdfbfeb1dd6a6b92672884409476a5a009dc0284894842c284c,
  0x3eeffdf76d9fd60ee7bda4009c4f204601184708ce10848130c420,
  0x16bf753fdfbaaf3356d29028081844a1214a909495ac28104421a8,
  0x3b5dfda7ef4337f199c35054b08003005621a429105401a061408,
  0x2ffac7b2df7efa8650a4843102330003208823988109486290430,
  0x3dcf775d7dbbef4396f595a7195c52a9ca70d8b598c4690667a42,
  0x1fadeefdd98616ea690424384c510ca2214050986210807080e42,
  0xfdff7b9b75fd881c1031ac095a56a58d2b404421256112d01180,
  0x777ff7bcad47ee498621096a508431a0492a00902d6a5a82800c,
  0x3feef77f8771346a09c622880598845080050140500cc1180872,
  0x1aeffdcfef48d3bdc142c44628ab0810e61447101c93accf514a,
  0xbefe7bb4bf3d4153806611002314641902731c21098e121cc32,
  0x7e2f737b3af525882a585214042810d4a52d2102c0a10128084,
  0x3ff5bf2ffc8c420d4940c610a8404214308c624a143009024ac,
  0x2cbbbb58c6188701c6019867280072888d10ce300084304842,
  0xfff79770ee92ac816114079d4f298c1710a941da85b58a2148,
  0x74bea04c708e0720440180210146429c40318e031007218a22,
  0x3bda5fd7653a5006b4ad22521c058c231440b1a54a42d43128,
  0x7975627ad600286800468429680a4600a10318062425431a0,
  0xdf779af41a42b190641140604ca319ca3094a408843114450,
  0x5bdbfc4dae33d60039854b4ec7212b130af418e24392718ca,
  0x2e61dbe49144709424184c330061018a1290a42984609c210,
  0x0,
  0xbecfd135091116852143580714a96b11521109034a441580]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[66, 49, 41, 41, 30, 28, 67, 27, 36, 29, 16, 44, 32, 15, 16, 12, 36, 9, 22, 4, 11, 29, 1, 0, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (216-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (216-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify 217 222 6 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 217≤ n) (hi : n≤222)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay_up_to (by decide) lo hi (by decide) (by decide) mask_exact B floor checked p turn
end I217

namespace I223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x3ff7fe7bfdf79fbdd94fce35a06a5a5294a5681804052d0118509488,
  0x1dffffffa5f7adffad7432c0731c040184529025198653086300c812,
  0xffff6ffbff55fe7fe5daa3b565611a2191434bca559149305494acc,
  0x3cffffeff77eb7118e5bdc830182409861104c52044628c0120c072,
  0x3fdfb7ffefeff6cbb7657b428431200100c695256a1214040140508,
  0x1fdeffb3ffe7dfbf91a907320210a50a1846a52c2810c601a02242c,
  0xfffffdf3dfdb77df8729945304b131c673054031c6321c65298670,
  0x7fffdfbfeb1dd6a6b92672884409476a5a009dc0284894842c284c,
  0x3eeffdf76d9fd60ee7bda4009c4f204601184708ce10848130c420,
  0x16bf753fdfbaaf3356d29028081844a1214a909495ac28104421a8,
  0x3b5dfda7ef4337f199c35054b08003005621a429105401a061408,
  0x2ffac7b2df7efa8650a4843102330003208823988109486290430,
  0x3dcf775d7dbbef4396f595a7195c52a9ca70d8b598c4690667a42,
  0x1fadeefdd98616ea690424384c510ca2214050986210807080e42,
  0xfdff7b9b75fd881c1031ac095a56a58d2b404421256112d01180,
  0x777ff7bcad47ee498621096a508431a0492a00902d6a5a82800c,
  0x3feef77f8771346a09c622880598845080050140500cc1180872,
  0x1aeffdcfef48d3bdc142c44628ab0810e61447101c93accf514a,
  0xbefe7bb4bf3d4153806611002314641902731c21098e121cc32,
  0x7e2f737b3af525882a585214042810d4a52d2102c0a10128084,
  0x3ff5bf2ffc8c420d4940c610a8404214308c624a143009024ac,
  0x2cbbbb58c6188701c6019867280072888d10ce300084304842,
  0xfff79770ee92ac816114079d4f298c1710a941da85b58a2148]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[53, 45, 68, 37, 33, 38, 56, 40, 31, 31, 19, 18, 57, 17, 26, 19, 6, 34, 22, 3, 5, 2, 26]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (222-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (222-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify 223 228 6 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 223≤ n) (hi : n≤228)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay_up_to (by decide) lo hi (by decide) (by decide) mask_exact B floor checked p turn
end I223

namespace I229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0xfffffff7dfefffd9f5fd377b98d751240b520514a929084630a14b120,
  0x7ffeffdbf5bf3d7eedd9256a4bdab4ac225082300c080216310943100,
  0x3fdfdffffdf3fee77c7efb144f32cc511ca530c601180221c04280e40,
  0x1fff7dffffffe7fb7deafe578ce3435480906f411c06b9ef0a9e25a00,
  0xffff7ffdff5ff77f1fe93d615309e311481284c739803118c4214452,
  0x7ff7f7effad7f72938fae63d4d0b00d614ac424886108103181480a0,
  0x3ff7fe7bfdf79fbdd94fce35a06a5a5294a5681804052d0118509488,
  0x1dffffffa5f7adffad7432c0731c040184529025198653086300c812,
  0xffff6ffbff55fe7fe5daa3b565611a2191434bca559149305494acc,
  0x3cffffeff77eb7118e5bdc830182409861104c52044628c0120c072,
  0x3fdfb7ffefeff6cbb7657b428431200100c695256a1214040140508,
  0x1fdeffb3ffe7dfbf91a907320210a50a1846a52c2810c601a02242c,
  0xfffffdf3dfdb77df8729945304b131c673054031c6321c65298670,
  0x7fffdfbfeb1dd6a6b92672884409476a5a009dc0284894842c284c,
  0x3eeffdf76d9fd60ee7bda4009c4f204601184708ce10848130c420,
  0x16bf753fdfbaaf3356d29028081844a1214a909495ac28104421a8,
  0x3b5dfda7ef4337f199c35054b08003005621a429105401a061408,
  0x2ffac7b2df7efa8650a4843102330003208823988109486290430,
  0x3dcf775d7dbbef4396f595a7195c52a9ca70d8b598c4690667a42,
  0x1fadeefdd98616ea690424384c510ca2214050986210807080e42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[57, 40, 46, 66, 51, 35, 44, 34, 59, 27, 22, 28, 47, 31, 21, 21, 9, 8, 49, 8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (228-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (228-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify 229 234 6 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 229≤ n) (hi : n≤234)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay_up_to (by decide) lo hi (by decide) (by decide) mask_exact B floor checked p turn
end I229

namespace I235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x3ffffffffffef77fdf7fafb79ab689c5239c4230cc538c87210c2384e50,
  0x1fffbffffff7ad9bbefee3fe391416a8842b021611884b00d431ac00004,
  0xfffff7fb7fffff87bd7f537c95a4ca52d02005210a823529095254b124,
  0x7bfffffffcefffef7b1e7b9aded7816618847220a7318a109c46294232,
  0x3fffffffdfddf7dffa771f6e79d0ed3c2c534096290358d6e098c66312,
  0x1fbffffdffeffb287f9d7e21a6638ec42902321c003884128ca5010610,
  0xfffffff7dfefffd9f5fd377b98d751240b520514a929084630a14b120,
  0x7ffeffdbf5bf3d7eedd9256a4bdab4ac225082300c080216310943100,
  0x3fdfdffffdf3fee77c7efb144f32cc511ca530c601180221c04280e40,
  0x1fff7dffffffe7fb7deafe578ce3435480906f411c06b9ef0a9e25a00,
  0xffff7ffdff5ff77f1fe93d615309e311481284c739803118c4214452,
  0x7ff7f7effad7f72938fae63d4d0b00d614ac424886108103181480a0,
  0x3ff7fe7bfdf79fbdd94fce35a06a5a5294a5681804052d0118509488,
  0x1dffffffa5f7adffad7432c0731c040184529025198653086300c812,
  0xffff6ffbff55fe7fe5daa3b565611a2191434bca559149305494acc,
  0x3cffffeff77eb7118e5bdc830182409861104c52044628c0120c072,
  0x3fdfb7ffefeff6cbb7657b428431200100c695256a1214040140508,
  0x1fdeffb3ffe7dfbf91a907320210a50a1846a52c2810c601a02242c]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[72, 46, 56, 59, 71, 38, 47, 32, 37, 57, 42, 25, 34, 24, 49, 16, 12, 18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (234-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (234-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify 235 240 6 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 235≤ n) (hi : n≤240)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay_up_to (by decide) lo hi (by decide) (by decide) mask_exact B floor checked p turn
end I235

namespace I241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0xfffffffffffffffbffdff775f7bb5df7a5e95bda8715c659d29329a550c6,
  0x7fffffffffd3df7edeffd7efa7ec718cf319c86194a00146221801000c20,
  0x3fffffffffffffebbfb7bd9edcd5ed4b561225096042d0a505285a843100,
  0x1ffffffffffb7efff70f7f4ddca72d631bd29180c8124200080b009614a8,
  0xfffffffffdffffbdf3facbd69de75f163190e6100e62944110841108872,
  0x7fffffbbfffbffffbd8bee5eb7ac8f691e253c6308460238c2114082a0c,
  0x3ffffffffffef77fdf7fafb79ab689c5239c4230cc538c87210c2384e50,
  0x1fffbffffff7ad9bbefee3fe391416a8842b021611884b00d431ac00004,
  0xfffff7fb7fffff87bd7f537c95a4ca52d02005210a823529095254b124,
  0x7bfffffffcefffef7b1e7b9aded7816618847220a7318a109c46294232,
  0x3fffffffdfddf7dffa771f6e79d0ed3c2c534096290358d6e098c66312,
  0x1fbffffdffeffb287f9d7e21a6638ec42902321c003884128ca5010610,
  0xfffffff7dfefffd9f5fd377b98d751240b520514a929084630a14b120,
  0x7ffeffdbf5bf3d7eedd9256a4bdab4ac225082300c080216310943100,
  0x3fdfdffffdf3fee77c7efb144f32cc511ca530c601180221c04280e40,
  0x1fff7dffffffe7fb7deafe578ce3435480906f411c06b9ef0a9e25a00]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[101, 48, 54, 48, 50, 54, 58, 36, 42, 49, 59, 29, 35, 23, 25, 47]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (240-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (240-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify 241 247 6 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 241≤ n) (hi : n≤247)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay_up_to (by decide) lo hi (by decide) (by decide) mask_exact B floor checked p turn
end I241

namespace I248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x7ffffffffffbfffff7deffa3337328bdcd5ad4952d2b18568124604a5610a8,
  0x3ffffffffff7dff7ffefefff46f9bfd31ce7615e3118a229cc600067014e00,
  0x1ffffffffffffbfdfbefde77fbabdb5af1b5cc38dc648ca5425ae281607196,
  0xfffffffffffdff77fdd7f99fb5fce33d645bd443184e61108619c86100230,
  0x7fffffffffffffefaeff5ff5fb4fca36b1444a4ab4b58920009485a861524,
  0x3ffffffffff7fffdff5fddedeff743e2e594ca52469529681ac0140d0a58c,
  0x1fffffffffd7fe7bfdfdabe26f1f6a738e768486210c2188a121005198800,
  0xfffffffffffffffbffdff775f7bb5df7a5e95bda8715c659d29329a550c6,
  0x7fffffffffd3df7edeffd7efa7ec718cf319c86194a00146221801000c20,
  0x3fffffffffffffebbfb7bd9edcd5ed4b561225096042d0a505285a843100,
  0x1ffffffffffb7efff70f7f4ddca72d631bd29180c8124200080b009614a8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[85, 79, 93, 71, 67, 74, 51, 102, 44, 53, 43]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (247-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (247-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : verify 248 250 7 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 248≤ n) (hi : n≤250)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay_up_to (by decide) lo hi (by decide) (by decide) mask_exact B floor checked p turn
end I248

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem interval {n : ℕ} [NeZero n] (lo : 201≤ n) (hi : n≤250)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  by_cases cut222 : n≤222
  ·
    by_cases cut210 : n≤210
    ·
      by_cases cut205 : n≤205
      ·
        exact I201.certified (by omega) (by omega) p turn
      ·
        exact I206.certified (by omega) (by omega) p turn
    ·
      by_cases cut216 : n≤216
      ·
        exact I211.certified (by omega) (by omega) p turn
      ·
        exact I217.certified (by omega) (by omega) p turn
  ·
    by_cases cut234 : n≤234
    ·
      by_cases cut228 : n≤228
      ·
        exact I223.certified (by omega) (by omega) p turn
      ·
        exact I229.certified (by omega) (by omega) p turn
    ·
      by_cases cut240 : n≤240
      ·
        exact I235.certified (by omega) (by omega) p turn
      ·
        by_cases cut247 : n≤247
        ·
          exact I241.certified (by omega) (by omega) p turn
        ·
          exact I248.certified (by omega) (by omega) p turn

end H2Range201To250
end

noncomputable section
namespace H2IntervalSweep
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay

/-- Move the trial column by one. The left prefix gains its next bit and
the right prefix loses its last bit, so each column takes constant work. -/
def sweep (m q f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | t+1, k, r, L, R => decide (f≤((L-q)+(R-q))-3) &&
      sweep m q f t (k+1) (r-1) (L+(bit m (k+1)).toNat) (R-(bit m r).toNat)

private theorem sweep_spec {m q f t k r : ℕ} (rt : t≤ r+1)
    (ok : sweep m q f t k r (prefixCount m (k+1)) (prefixCount m (r+1))=true) :
    ∀ z< t, f≤((prefixCount m (k+z+1)-q)+(prefixCount m (r-z+1)-q))-3 := by
  induction t generalizing k r with
  | zero => omega
  | succ t ih =>
    rw [sweep,Bool.and_eq_true] at ok
    intro z hz
    cases z with
    | zero => simpa only [Nat.add_zero,Nat.sub_zero] using of_decide_eq_true ok.1
    | succ z =>
      have nextR : prefixCount m (r+1)-(bit m r).toNat=prefixCount m ((r-1)+1) := by
        rw [show (r-1)+1=r by omega,prefixCount,Nat.add_sub_cancel]
      have next := ok.2
      rw [nextR] at next
      have e := ih (k := k+1) (r := r-1) (by omega) next z (by omega)
      simpa only [show k+1+z=k+(z+1) by omega,show r-1-z=r-(z+1) by omega] using e

def row (X Y M m f g : ℕ) : Bool :=
  if m=0 then decide (f=0) else
  ((List.range X).all (fun b => !(bit m b) ||
     (decide (0< b ∧ b< g) && !(bit M (g^2+b^2))))) &&
  sweep m (2*((Y-g+1)/2)) f X 0 (X-1) (bit m 0).toNat (prefixCount m X)

def check (X Y M : ℕ) (mask floor : ℕ → ℕ) : Bool :=
  (List.range X).all (fun g => row X Y M (mask g) (floor g) g) &&
    decide (3*Y < ((List.range X).map floor).sum)

/-- A standalone row floor. Its verification is independent of the
method used to certify uniqueness of squared norms. -/
def floorOK (X Y g m f : ℕ) : Bool :=
  if f=0 then true else
    sweep m (2*((Y-g+1)/2)) f X 0 (X-1) (bit m 0).toNat (prefixCount m X)

theorem lower {X Y g m f : ℕ} (xp : 0< X) (ok : floorOK X Y g m f=true)
    (k : ℕ) (hk : k< X) :
    f ≤ (((lengths X m).filter (fun b => b≤ k)).card-2*((Y-g+1)/2) +
      (((lengths X m).filter (fun b => b≤ X-1-k)).card-2*((Y-g+1)/2)))-3 := by
  by_cases zero : f=0
  · simp [zero]
  simp only [floorOK,if_neg zero] at ok
  have data : sweep m (2*((Y-g+1)/2)) f X 0 (X-1)
      (prefixCount m (0+1)) (prefixCount m (X-1+1)) = true := by
    rw [show X-1+1=X by omega,show prefixCount m (0+1)=(bit m 0).toNat by simp [prefixCount]]
    exact ok
  rw [lengths_le_card _ hk,lengths_le_card _ (by omega)]
  simpa only [Nat.zero_add] using sweep_spec (by omega : X≤(X-1)+1) data k hk

private theorem sweep_of_bounds {m q f t k r : ℕ} (rt : t≤ r+1)
    (floor : ∀ z< t, f≤((prefixCount m (k+z+1)-q)+(prefixCount m (r-z+1)-q))-3) :
    sweep m q f t k r (prefixCount m (k+1)) (prefixCount m (r+1))=true := by
  induction t generalizing k r with
  | zero => rfl
  | succ t ih =>
    rw [sweep,Bool.and_eq_true]
    refine ⟨decide_eq_true (by simpa using floor 0 (by omega)),?_⟩
    by_cases stop : t=0
    · simp [stop,sweep]
    have nextR : prefixCount m (r+1)-(bit m r).toNat=prefixCount m ((r-1)+1) := by
      rw [show r-1+1=r by omega,prefixCount,Nat.add_sub_cancel]
    rw [nextR]
    apply ih (by omega)
    intro z hz
    simpa only [show k+1+z=k+(z+1) by omega,show r-1-z=r-(z+1) by omega] using
      floor (z+1) (by omega)

/-- An independently computed subset of the mask suffices to certify the
two-sided window minimum. -/
theorem of_subset {X Y g m f : ℕ} (xp : 0< X) (B : Finset ℕ) (sub : B⊆lengths X m)
    (floor : ∀ k< X, f≤((B.filter (fun b => b≤ k)).card-2*((Y-g+1)/2) +
        ((B.filter (fun b => b≤ X-1-k)).card-2*((Y-g+1)/2)))-3) :
    floorOK X Y g m f=true := by
  by_cases hf : f=0
  · simp [floorOK,hf]
  rw [floorOK,if_neg hf]
  have right : X-1+1=X := by omega
  have left : prefixCount m (0+1)=(bit m 0).toNat := by simp [prefixCount]
  have result := @sweep_of_bounds m (2*((Y-g+1)/2)) f X 0 (X-1) (by omega)
  rw [left,right] at result
  apply result
  intro k hk
  have mono (a : ℕ) (ha : a< X) : (B.filter (fun b => b≤ a)).card ≤ prefixCount m (a+1) := by
    rw [← lengths_le_card m ha]
    exact card_le_card (filter_subset_filter _ sub)
  simpa only [Nat.zero_add] using (floor k hk).trans (Nat.sub_le_sub_right
    (Nat.add_le_add (Nat.sub_le_sub_right (mono k hk) _) (Nat.sub_le_sub_right (mono _ (by omega)) _)) _)

private theorem check_sound {X Y M : ℕ} (xp : 0< X) (mask floor : ℕ → ℕ)
    (ok : check X Y M mask floor=true) : verify X Y 1 M mask floor=true := by
  simp only [check,Bool.and_eq_true] at ok
  simp only [verify,Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr ?_,ok.2⟩
  intro g hg
  have src := List.all_eq_true.mp ok.1 g hg
  by_cases empty : mask g=0
  · simpa only [row,rowOK,if_pos empty] using src
  simp only [row,if_neg empty,Bool.and_eq_true] at src
  simp only [rowOK,if_neg empty,Bool.and_eq_true]
  refine ⟨src.1,List.all_eq_true.mpr ?_⟩
  intro j hj
  have jk := List.mem_range.mp hj
  simp only [Nat.div_one] at jk
  have data : sweep (mask g) (2*((Y-g+1)/2)) (floor g) X 0 (X-1)
      (prefixCount (mask g) (0+1)) (prefixCount (mask g) (X-1+1)) = true := by
    rw [show X-1+1=X by omega,show prefixCount (mask g) (0+1)=(bit (mask g) 0).toNat by
      simp [prefixCount]]
    exact src.2
  have e := sweep_spec (by omega : X≤(X-1)+1) data j (by omega)
  simp only [Nat.zero_add] at e
  simpa only [Nat.mul_one,show X-(j+1)=X-1-j by omega,decide_eq_true_eq] using e

theorem replay {X Y n M K : ℕ} [NeZero n] (start : 3< X) (lo : X≤ n) (hi : n≤ Y)
    (cap : Y-1≤ K) (exactMask : (scan K).collisions=M)
    (mask floor : ℕ → ℕ) (checked : check X Y M mask floor=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card :=
  replay_up_to start lo hi (by decide : 0<1) cap exactMask mask floor
    (check_sound (by omega) mask floor checked) p turn

end H2IntervalSweep
end

noncomputable section
namespace H2Range251To400
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def collisionMask : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000400000000000000000000000000000000000000000000020000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020010000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000000000000000020000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000100000002000000000020000000000000000000000000020000000000000000000000000000000000000000000000400000000000000000000000000000100000000000000000000000000000020000000000000000400000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000004000002000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000002000000000000000000000020000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000020000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000002000000000000000000000000000000400000000002000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000020000000000000000000000000000000000000000002000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000004200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100002000000000000000000000000000000000000000000000000000000000000000000000100000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000400000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000004000000000000000000002002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000010000000000000000000002000020000000000000000000000000000400000000000000020000000000002000000000000000000000000000000000000010000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000200000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000100400000000000000000000000000000020000010000000000004000002000000000000000000000000000002000000000000000002000000000004000000000000000000000000000000000020000000000000000000002000000100000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000020000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020400000000200000000000000000000000000000020020000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000020000000000000000000100000000000000000000000000000000000000000002000000040000000000000000000000000000000000000000000000010020000000000000000000000000000004000000020200002000000000000000000000000010040000000000000002000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000004000000000020000000000000000000050000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000400002000000000000000000000000000000000000020000000000000000000000002000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000010004000400000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000200000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000400000000000000000000000000000000000000000000000400000002000000000000000000020000000010000000002000000000020000000000000004000000000000000000000000000000000000000000000000000000000400000004000000020000000000000000000000000000000000000000000000000000002000000400000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000020000000100000000000000000000000000000000000400000000000000000000200000000020000000000000000004000000000000000000000000002000000000000020000000000000000000000000000000000000000000000000000000000400000000002000000010000000000000000000000002000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000020000010000000000000020000000000000002000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000002000400000600000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002400000000000000000000000000000000000400000000000000020004000004000000000000000000000000000000002000000000000000020000000002000000100000000000000000000000000000000000000000000000000002000000002000000000000000000000000000000000022000000020000000000000000000000000000000000000000000000000000000000000000000000420000000000000000000000000000000000000000000000000000004000000000000040000000000011000000000000000000000000000000000000000000000000002000000000000000020000000000000000000000002000000000000000000000000000000100000000000000000000000000000000400000000002002000000000000000000000000000100000000000000000020000000000000000000000000000000000400000000000000000002000400000000000000000004000000010000000000000000000400000000000000000000000000000000000000000000000000000000002000000000000000000010000000200000000000000000000000020000000000000000000020000000000000100000000000000010000002000000020000000100000000020010000000002000000000000000000000000000000000000400000000000000000000000020000002000000000000000000000000000000000000000030000000000000000002000000000000000000000004000000000000000000000000000000000000000002000004000000000000000000000000000000000000000000000000102000000000000000000000000002000400000000000002000000000000000000000000000000000000000000000000000000040000000000000000000000000000002000000000000000000000000000000000000000000000100000000400000000000000000002000000000000000000000000000000000020000000000004020000000000000000000000020000000000000000002400000000000000000000000000000000000000000400000000000000000000000000002000020000200000000000000000000000000000000000000100000000000000000000000000000400000000000200000000000000000000000000000000020400000002000000100000000000002000000000000020000000040000000000000002000000000400002000000000000000000420000000000000000000000000020000000000000100000004000000000000000000000000000000002000000000000204000020020000000000000000010000000000000000000000000000000000000000000000010000000020000000000000000000000000000000000000000000000004000002000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000002000000000000000002000000000000000000000004000000000000000000000000020002010000002000020002000000000000000400000000000000002000020004000000000000000000002000000000000000000000000000000000000000000000100000000000002000001000000000000000000000000000000004000004100000000002000000000400020000000000000000000000000000000022000000000000020000000000200000000000000010000000000020000000000000000000000020020000000002000000000000000100000000000000000000002000000000000000100000000020000000000000000000000200000400000000000100020000000000000000000020000002100000000000000000000000000400020004000000000400000010000000000000000000000004000000000000000000000000000000002000000000120000000000000000000000100000000000000000000000000000000100000030000000000000000024000000000000000002000000000000000400000000000000100000000000000400020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000004000000000000000000002000000000000000000000000000000000000000000000000400000000000000000000000002000000000000000000002000000002000400000000002000000000000000000020000000000000000000000020100000000000000000000000000000000000000000000004000000000000000000000400000000000000000002000000000000000100000004000000000024000000000104000020000000000020000000020000000000000400000000000000020010000004000000000000000000000002000000000000000020000000000000000000000000020000002000000000000000000002000000000000000000000000000000000400000000000000100000000000000400000000000000000000000000000420000000000000000000000000100000000000000000000000000000000400000400000000020000000000000000000000100100000000200002000000000010000000000000000000000000000000000000000004000000000000020000000420000004000000000000000000000000020000000000000000000010002000000000000000000000000000000000020020000000000000000400010000020104000000000000000000000002000000000000000000000000000200020000010000000000000002000000000000000000000400000010002000000000040002000020000000000000000004000002000000010000000000000000000000002400000001002000000000100000000020000000022402000000000000000000000000000010000000100002000000000200000000000000010000000002000000002000000000000000000000000000000000000004020000100000000000002004001000000000000000000000000000000400000000000000000000000000002200000000000000000000000002000000000000000000000000000000000004000000000400000000002000000000000002200120000000100000000000000000000004000000000000020000000000000000000000000000020000000000000000000000000000000000012000000000000000000000000000000020000400000000000000000000000000000000000004000000000000000022000000000002000000000000200000000000000000000000020000000000000000000010000000020002000000000000000020000000020404000000000600000010000000000000000000000000000020000020000000000002000000000000000000000004000000000004000000002400000000000000000020000200000002000000000000000010000000000000000004000000000021000000000000000020000002000400000000000400000000002000020000000004042000000000000000000002000000000000000000000000000020002010000000020000000000000000000000000100000000200000000002000000000000000000010000000000000000002000020000000000000000100000040000020100000000000000000000000000000004000000000420000000000020000004000000002020000000000000000000000000000000000400002000000010002000000000000000000000000000010002000004000002000000020004002402100000000000000010000000000000000000000020000000000000000400000000000000000000000000010020002000000000000000100400000000100000000200000000010004000000000000000014000000002000000000000200000000000000020200000000000004000000000100020000010000000000020000002000000000000004000020000000002000000000000020000020010200000010200000000000000000000000000000000020000000000404000000000000000100010000000400000000002000000000000000100000000020000000000000000000000400000100000000000000000400000000000200000400020000040000000002000000000000000000000000000020000000000002000000000000000000000020000000000004000002000000002000102000000000020004000020000000200000000000000002000000000000002000001000000400000400000000000000000000000000040000000000000020002004000000000000000000000000200000040002100000000000000402020000100000000020000000000000000000000000000400000000000000020000000000000020000000002000000004000002000400000002002000000000000000000000000010000002020000000000000020000000040000000020000000000000000010010000000000000000000000002000000000000000000002000004100000000004020000000400000400000000000004000004010002022000000200000000000000000000000000000000000500000000002000000100000000002020000000000020100000040000000000000002000000000400200000000000020000200000000000000000000102000000000000000420020006000000000004000000000400000000002000020004002004000000000410000000000000000000100000000200000100020000000000000000000014002000000000000000020000000000000000000000000000000000000000020000000020000002000000000002040000000000000000000500000000000000000000000000000030000002002020000000000000000024000000000100000000000000040000000000000000020000000002000000000000000000000004000000000000000000040024020000000100000000000000000000000000000000000400000000000000000000000002000000000012002002000002200000000000000000000000000000100000000020000000002400020020000000000400000000022000000004000002000420000020000100000000010000000000000000002000000000000002020000000004000000000000000000100010000024000000020002000000000000000100000000020010000000000400000400000000000000000000000000002000000404000420020000000020000000000000001000000000000000000000000000000000010002000000020000000010020000020002000000000220000000000404000000000020000000002000000000000000000000002000000000100004000000000024040000000000000000012000000000000000002000000000000100100400000000012000000000010000000020000010002000000000000000000002000000000000000004000004002000000012002000000000000400000002000000002000002404000000000000020000000202000000001002100100000000020000020000000000001000000400000020000000000000100010000000040000000000000000000020000000000000020004000000100000000000000004000404002000000000000000000000000000000002000002000000000000000000000000000000000004000000022002000000100000002020052020000000000000000420000000002000020004000004000000000200000000000004010000020020000010040000020004200002000000000400000000000000000000000000020000000000000004000020000400010400000100000002000012030000000000000000000004000002000020000000000000000000000000000000200400040000000000002000100400000000002000000020000000000400000200000000002020000000000020000000100001000000000020000400000000000000000400020000000420000000000000000000000006002000000002002020000000010002000020000400000400020006000000000400000010000000000000000022002000000000002100000000000002000000000010200100020000010002000000002200000002020000000002000000010000000020000000020000040020000000022000000004002000200000000000000000000000000000000000001100000000000004000000000000000000022004000000000000000000000220012100000004000002000004200100000000000010000000002400000000000002000000000000000400000000000004020400000000002020020000002000020000000000000400000000000000000000000002000102000000000002021004020110000000000000002000000000000020100400000000000000020000010000000400000002002100000024000002000420000004100000010000000010002020000000000400100404000000000000000000002000000000000000000400000020000000000004010002000420000000000000020000000004000000002000020000200000000004000020000024000200000000200002000000020000000000000000000000110000000002000000010000000000000020000400002002000000000400000001010000000100000000000000000020002000000000102004000400100002000000020000000004200002000000000000000100000000000024000022000000000000001000000000000020000004002100000000200000100020000020000000020002000002002400000000000000020000000004002400000000000002020000100000010000000012000000000002000004122400000000000000000000000200000002000000042000100404000002040010000000000130000004000000000000000000000000200000020002100004000000000000020000000000000400000420020000000024002000000022000200000000000020000000002420000000000000000000010022000010000000102000000204012000000000000002002000000100000400000400000000010000020020000000000400000010002000002004000002010400000000000000000000000102000000002000000000020020000000000200000000000102000000000002000000100200002400020000000006000000200020000000000004100000020020000030000000000004000400000000000004022000020000000000000000000010002000000010210000000000000000000400000000000002020024000410002000002014000000100000000000020001000002000002000000000100000000060400010000000000000000000006020000040002000400100010040000002000000002000020020000000100002004000002000022000030000100020000012002000000000002000000000004000000000400000004002004000000000000000000000600000100000000000420002100000000000001000404000000002001000000000000020000010000000026000000000000200000000002100020000020040000000000000000010400000020022000020000000002000410020000000000000004100402002022000400002000000000200000000000000002100000000004000000000000000010022000020000000000000000000002040010000000200002000420000010000000000414000000000004002200000100000004030000000020002000040020020004000400000100000000002000000004000004000020030200000000000000000002100400020000102400020100202020020020000400002000000000010000100000040004000000000002010000000400000002000400000100000000002420000000020000000024000010010020000012000000000400000002000100000000002220000004000000020401100000030100000004000002000000000000002000001000000002000404000010000002000000022400100020000402000002000024010002020000000000002000000004000004100020000000002020000000010010000020002010002000000200000002000400000204000000000000040104000000000030040000020004001002000000010004000500020000000002000400020000002000100000010020000000000002002004022000000000000020000010200000022016000000200400000000002000021002020002000000000000000100000002000000000424000000000000020404000002000420000000000000100000000400000400200000000110000000000006000420000100000000000026010500000000000200002000000100020000000400000000042002020000000000102400000020102000000404000002000420000000000004020014010000000420000024020200020000000010000001000006000020000002020002100010030000000000020000010000000000000004040000002004012020100400020000000000000000000012000004000200002000000000000022000030000000000100000000000000002002000000000100020020002400100400000000112010001000020000000002020000000004020004002002002000000004202100002006000000010004002202000400020004000000100000000500000004020000010000000001000000002004020000000000100420000200000100020400020002000420000002040004000004010000000000000000002020020200000002000000000410000020020406000000000424002000000000000020000002000400002410002022040000000004000120002000020010010024100000000404002000000100000020200002100000000002000410000000000004220400040204002000002400000202100020000000000020010006000002000400000014000100000004000002100002020000020000000024100000010020000002002000100004210000020420002000000000022100010000020420000001002020000024040002000420010400052400020000100002000000020002020000000000000000300100002620000006021000000120000020000010002004000004000000000404000002102100020404010404000002000200000000000000002002000030000004002000000000220002000020000012010000000002000002000000000000022100020006100010010002000102000300000000000022100400000000002000020020000002001400020010000004020000000004100020200004040100000000210002000004000030003000000004020000102020002001102000000000110400002020000010022022022004000000100002000400000110000004000000000400000204000100020004012000000402000000002400000004002000000320000020002006000100002002000020002000000000000000000200000420130000060000120400000000100015000020000000020000000400002400000400002000020404000106000400032004002504002000200000000020100010000000000004030000000420000002010400020020000002000000002000040200032024000000100020000000002000020004000002200000000210020000000004002000002020000000140010020404300002000400000000000422000004000000220010000000000100021000000002000400000116020100000010000002002404000004000000002000000006000400000410000400100000000022000020000402040002020100022000000020000010000004000000010000000400002000002000001000002022000420000410000100000020000000120424000000000000002600000006000020000020000002102004010400000500020000060400020004002016000000000010002100040504000002000022000000002110200000100002002000000010002220020004212022100400000000000000020404000000002004040210000000020020020004102004020002002010000000210422020420000000000000120400000002000420020002002000000004040000000420000030002000010004202000100001002400020104000000000012020006000004000000020020000406000420001000020000000000010006022620000004010100000100020002100400000200100004000024002002000000020020040420020014210020120600000000102000002004000000002400020000000100030000000000000400000100002110020004000002000420000000020404000000000022102400000300000400011000050522000000202010000000122004000002000030000424000020060000000010013400020100002100000004020402000002002000042024000020300000040026020002002002120000000402100004000000000512001020010002020420000000022002000004210002000413000000122400000004100102000020000204002000000400000004100020000020142000020404220000002402100010000102002014000000000120020400012002003000000022020020010032040120022000200002100421020000002104022006000412000020000002002000030000072004100120000402002000030000000420002400100002000520020200000022100400012220002002000006010020000500100010000122020014032002120010000000000010060422000002002020020600002400200104000006120402200000042004000020200000000020030010021000000206010000000424000600020000220004012002000400000010002200120124002002002430000102002104040600000020000420002010000100122400000002100420001002042030000004000412000401000410200420020100020024100020000200002100022004112202000400030000042006020002022002100114002404000004020204012020001420000010002004200020002002002022000004040510020002212004022400000024020500040002010100102420000200102420002006020412000520200022042020100110000024102403000020002100020024020022000400002214002020000420010002000404020000052206020004312020000420000012020420020030000002300030002400002100001006020012000020022412002000120024010406162020000002100002000600000400000124000214002004020014000003002400030004100400002526000006000622000030202004002034020000120434000204000014021000010500000020202022050102102004201022000400020006002004020024010002000020000630002400120004040020110022000002002000020426222502000400020010001000002604002000010000000000022112021000000402032020000110042402100012030006020025002500002020000204010006202400010214030100020004002504100022000020062100022404002000000420000010002002000022002022100402020021020000020404102102000104002010042100002434020002100420000020200034020002010004030420000600000026020036000024120422002002042400032000110006000025020010001000000404000400100422060202002104001004002420000000100000002320120000211002000020020400022400000004002012020420142010000024220406000002120420010424102122000120210002040120002010022020100004010402100000020200002000200004010020000422002414062000000120000000120414000404212100020004000002030020060422002100020404030204000414202020060003020000220006022400020000002102100200000006100030002000120000221406012000010022020012000000120004212006000020000000002030030626000410000402000000000124120000000002100424022020060102022004100002040404000012000102122000000002302400000624022010013004002201002520100014002400020024000022100420010000002500020004000004020424110022002000020016000422000420000420002200002026010022020005000010002000060014022406000430010100030100020420040402012424000100042004000004200000102021000004000404022002022006200020040212002122030004000001102406000404040114020004320010000406002000002000022600010100200430002100122012023400110622000400000024000020020000002006002404030004002102002024010402000022120610000420202004030002100014000000042002020004000020020021000034200000030124000402100402000220000500021006000016000424020010040000120004200020100720000026002000000400012110020400020220002026302004000402100020000102102214020000000004052020000514202102020024032000100420022220112020030000122006000404230010022102120006001000000432000000302102040004000420000022000230000004100002010002002400002100040400020004030526020420002000212000020006000002100000040000002420021400112004010400102002040102020420200002142501000020002000000404000122020420000032022000022034000000120030200004000304002004202000000220100400002026000015010002300420020404000000003000010126000024000012062120000006201004150020010400002102000004000402020400000030020120000004010002000022000002102000000020200102020406000412010500120130022002000010020624022000200000070400002400000032040000000006011022100020000402020024022104030404002420000200002000020434022020110002000404002120000404010006010720000010022004020400010006100424000202000020013400100002022004020000002600000004220402100421022406020410000204110022001024030214002020020014000400102520002000040016020000002102000023020010000000062024000122000402002020010500000004000002002422000014000401120012210400120420020004010000002004000020000422020000002004030424040006122010000000042100000004232020010424000010203000000024000022100012020600002006022104100002000420100000050102020404000002100200002006200100022400020010000024000010002500000020050002100522002000040022020424002004000321000030022000002002000400032420000402102000021006100010002406000404022400020026210000000411000100002000070224002002000420100230002402022002020102100420201520042400000002000406022020000014002100120004012000210000000202020000020404100424022402020030042124000010200402102616000000120100020000012002000424140010002000020004032002100414002000030006020000320000060421000000020022002120000024320420000602020024221004012000000020002024042500020000030020000405002004202410020104000002022400002010002020110014000226020022020420042106020004110004020420100100000020020004012004302032000004102000001002040402020400000006002204020400200102102230000000002100060405020000003000122310002120020004010000020406003400012000030004200010000421022010012000020004000422100422010000000414023002000202000020110100060400100034201002140432000000102020000126012002000002040010020500220500020400022020022004000122020004200022010404000030002104060226000006100420002000102002010400022003000420000000010200122000022006100401000022020100002004000002020420010010000004022004010000100404020004040422030004230410000420102402002102020002020022122024000604102100001020000000000420000400000703000010210402120024002000220010060002100102000020120620022100002024000002100402000000062410002504000412020000020104002000100010010404100402040220012000000024000012020004200030032000020114200002040020000402000100022004010000000420000112000102000402010306000020023024140024002004000002000421122410002020030004022022102020020600102122000004040010000120002530042220000414000002002401020000020000020020110002220400022010022100020004022007002404010000042100020000000002000620100004003100100004000022120410022004002424023404000200000024210012002020000006222000100421002000002002020400022016010400100600000004122024050026020400000020002012020420010002002004000010200506022421000002100034000200012110023006010012000420000410040021000024012126000004020002100000020206100000000122000016012000020000000402000400002000122100000504300006020402000430200422020024030002000102000224000424021006012004020420202000002004002104000006100422020400110400002006000020010020040516000500030000012024100420000022042002010004200022002000100030033500020404000020200420000022000110023004100002020422102130040420000400202002100424022400002004000006030404000420022211002004020010000020100002010004040102000006310412030524000000002000020004002000100410000200122004021404040002000422200400042402122004200000120030010004020004020000010402200404110420002000102012020402102020020500002030020404030002002421020000000100100004000424100020010002010100020406122002000502020014000704020010010002000624000020002004030420000122001400000214000100000100020000122404000002002402000024300004042000020010002000020002010402200120000220002012022006012200000420000410002104020124200400120412000000102104000006010020001022000610002102020004030000000520200020040020020002002002000401000010032024000014000404302434050000002000021100000022010000200016062000000404232000100006022022002000030006020422000404012010000020100102000102000422000400002104020020200006040620102002202504022000000002122430000221002000000026000016000120020002060104000004002026100021000024102100040104010000002402000210000020020000000402120410000024002400010006202102000601000030012002120400000000110420050000000012020020010006022400000022002102120014030122160422000000002010020024000424000004022210000000202404000024100420000402042324020004000000002600000414202002122000012002020134000100002004001400030004020420012000040006022406220402002420000000020110000004000022002420000210022420020022002006100120001004002402020000100000000423000010001100020420000002100006012200002100020006050022000420000100002600130034010020102420000006000422000000130406000420002602002120000004000102002030020020042010002004020012040200020020002020110004032002122026000400000000201004020412000406000034000400132024202000040425000022020104020204000402030520002002000002020002012002100434200000140022000024010002000402102010032004020102000020000420020204002010022000020205000426000010002100020426001002100502000000102020022204000004000004000010002500200004000022102420000002000120000400210410002020030100003004000004030000020420000004000420010504010402002024000412042400020004002000122424010000002104060402100020200000000230020102020404010602000112000402062014020400200000060520000010000000060030000004120420000200022506200126010200000420000014002405000006012000100121000422022000022004010010020424000212002102000502020002102000202000042204002004000022010420002412000100120404000002122430040200002014023020000100022400020002042122010000200022140400012400100100020001120406000000030401002002030014010000100400000022042002000104302420022001000014022100022434002002000400000020102400020004030026010000302012060700120012210102120030000020002400000006000002020120042210012000120006000422000020002404140110020004200004002402030114000004020004022002000410000020030422021002002122000422120410020104002024200424100410000020000020020004000402001424000200022104000002070004002420202000000210002404122012000021020000202102020404020000300420030320122120001404002002010402030010002004002400212020000024020000102402020400110006020420040016020400000000000202100420020004030100000006200002022402000114002404020000010006012032000004002020020004040022000402000024042004020524000002110405000004202024022200010010020020100010000004022024012602100420000100040000022020110112000624102004000100100206002002100400070400022400021006100002000122000410062122020006222420000500000400110000000226000002000420120210002100020506000001020010002404062100020000230026000424000030000020020000010002000400020302002402003004100002000420000010042420000124000020010020000006000110002400032024000420122004002104012030002020102400200000000400030004200006000400000410202002040014020022120006002224000100222000100622030420120010040002100000010404100421000002022410030006102002002022000410000000020404002000100026001406012000020404200002020400000414022104000004010002200420040020010400021004022120022420000010000126022012200002100031022000102104040404000012002420002202022000100404050102100014020400002422002004030000000201100030000002000006002002000010020200000502021426010012000424020112040105000004210002000422000004000000020020020500202420100004022020022014020400102400000006042000020020010012000022000030003402062004000024102420002204002020020004000502020402020020012200020010001000020420000100102100020024000026002424000210020000100004010002110024002400122004002000200102002021020412000020122104000406100024000020102120020404040400000422000030000220030420230002040404002024000022030204110012000400000000002502220004000424100022212000070010002020112402020420000502002100040024030506100422042002002000221004020022000004200014060000020006000002102420000022002102000123000002030000000210002400020016012106000002001002000200020004212420000020100002000520120410000102122420002420002104201000020002000402120004042020020024013400100511000000222000020004020010001124100614002002020004000000000430000000002002020104200026000420020402002404022624012002102100002000020004221420010114002020000002070400002112200002120430000004002000022006110004002000000210000100202406010000120426000000142000020004300010002401000410202020140000000020010420020222002000022404010002002520102010060400020020210002000620000102022424002006020500000006000412002020020024020222100004001002002500020004122000020424100410000106020214000400110516020200022000000020002020000024002030052102020004020002000436000000020500060500010006200400002104002000000000020002100022000000162000030002010402000020000014002000020214022004000404020000002112001020040400012100000012002020020004200124060421020002020000032004100002000422100200010426100000000002100430200406062500000004020022000502002010002400000200000402102022000200102422001004010404000420000030000020000026200102120000012020020104000024100002010420022030002504320020010402112430000000000001020004000002040403002004012000000124000022120400000302000000022004012004002020000412022000020010211020100020000006002002030404110130202400020200002006122424000002000412000000152102000004230002000020002410020100020410010404012504002022020420001104000006000420010010002000022400002402100005020000222110000002012002000020040212000002020434002022122402021020000400030004010122020003100020002400120004002004100400042200010124021002102004000400020020042100002016010006102020000400002004020404000420200422000202002100200014000400002020020400102110020002000022000424100014002020132002012002000422000100020000010004020102020424002010040122000100000000140424010000002126000000010412200400000210020000120404030002100022000000142012020002220000000500020000000004020104022402300410000424002120021004002212000420020020042406020004200002142400000102200402000002012006003020000034000124100104000023000420020000040402020404000012010024020010020500022016000000122502020404102020031000000002002500000414062100120000020006020001002002002102020224100002020022000130002022022022050400000424000000012214002024210004020021000400002020000206000002100034000202002502220004010404020424100010042107020404000002100000002000122000002404000000000420002030020400022000002207020020002000040130000402200406010420012002003000122000010020100500020203102010002004010016000000000012020120022404200020100020000402302012000004120410002404102015002000020004010002000030200400042000020004102102002520002030020502020404002000120420000600120120001024010600020022230000042400020404010002040022000104020032020402000030000420142030012100000006042002100410021400020100020006210006002520020010002102120020030022020404000222000414022400000102002020002004042004000026200000120401000000202020020020000022001122010600002020000014030000100400002004042004020402300502042404010030022002000004000022100020060000000110223004002422000004000014000202020000010006122421000000002420040020022000000420000014022000030002000602102020030020062100020104000000000002000112002000000014000402102120002600020400032004010004000420202012000000002424221100020422000024010104020001112006000420022704020500002014020022100030000000020204000104020012000027020010003000020200000000010420032200100112021004000402000404000010022004020004002402000531022000002010060020010006000422010232020104002110000002122414000104042120002020200000020400000012000004000006010002302022000006022000030006040404000420102000012100120406002022002401000000102102020424002010000420020432022000202004012004100100000000042020000000230406020421000400000500040124000102102022002200000120021022100412000020000012042500120020212420102720000400000030020204002002200404000000002026100102000002010422003000002404000004220000020422000116000402000400030002100420020220000012220006070012000420300412042000020004000124002220010000000020002004100020020400040234002100020000000022000410220400020000032004202022020224102000022100032004020000102400000002020100021500020002000400002420002002000004210002120420000000202414010004010500202000000210022000020004000421120400020000102100020024010032040002000020002400020026010002020424020000102402021004002402000020000430050400100002202000100210000100002004002104010402022420022014000000120004050026100004001026142000020404220010000021010014202004060000002402000000010204002120000420000006000400000410022102022004030002022424002004000002060000100410020420000200002122000004020422000420020004142214020404030000010420000430000400022007010000120022000000000026201126000020020022100014000500020000202002000422000000010110022006010402022420000202000120220010000002122410000024042214000020000126000421100012012000000404022006100010000600022022000404000000002422100410042022020034000000100200020400002400020004010022200400042031002402100400002004100024010022000302020002002402000420000012002120100004010004000022000200102400003004100100000020020430040500002500002000120621020006102100020107100002010000040034022404010002002004000430220000050000020004010022002406000034002020120002000402100420002002002002001024010220000420020010002104022004000020000023000000202422030400100014020400000630002004030034060002100404010020000102002000312002000200100110020002020404010022220530000222000012021400112202000420000002002024020034201406100422002000102400020420020002010120000004002100020004050200120400000020012020020006300032000407012000000500022014000004000424022000002102020004122032010400000000040000022024000106100400020004002006012002010022002022140210002400200404000402102022200400040100020002330000010424002520021120020204002020110400000024002002003004040002020100000030022400030010202002150410000000020100060020002002002404000600002402000000010002120420002406062000020020010000000021000400002100020506000002120400000300000114020004000012002000202420002100000404210002110522020002002000020624002406000120120010010124122000000206020010010000060020002024210000020422032010200020120006000002100424000401000000020402050024002420002014040206000004202002120400020420022110020004000002000400000132002000000036010100120402000000000400020520200002020621000004002000100004020002120430052004002000221006012022000102200110002020002014230004000025020400302004020000022032000400000410000102020426000104000412002000042514022020002400000620000020000106020000010002100024002620102004002004020536000004000012042400030004001022140022000004000402000004010004202420002214002000020000002000100500020400102000020424310010060021100032002500020014020526120430000200002104000400010402002020020000060700000006031000000520000000220000030006000106202020000220002400120004000200132420000022040100000402200422000404100014002004002004012022000502002100022000031024010402000424000004050000022010002000100024002402012110020004000012020420100300002020020004050402102120001002062010020004200000000620020030000100040430020000102002000404002502021006000022030024002002040021000004210006102212000024010000022024002006000424022003000020000010000220102420000002002200020404310022000002000036003120062004010000102520000600002004020002022002002400120010000424032406001022010601000400200104022404030002012524010210000400120000030002020024000000062420000024200410040022000410022000002204000122100024000204120100022004002426000420000010002101000024200002020410000004102002000100100002000424000430010104000020022000100410202000000100022420020012002624000000002004100014030020100120000202022000021420110106000420000004042102022004020000020620022020002100000004000012022400040030002106000004002022000520002004042612000004300502042503112030200402020000000400120000030002022010000004000006000020222010042004020020010402000023000022122000022000110404020020000214010102020414000002120402000020010000020006200000000420000510022100020434002406100420002000000004201002040020000424100012020100000102200002100420020400022004002204010024010024000214002022020404030220020420020504040010000004002012000403002010012020122004020006020400030002022106021400012404010520000014022000020000212102100400000002000400040224020022000422000000000000030124000200002010020004102500022004210000000420100024000002060226000022100400020004102000021004010006000400100010042606100004000402100020000000030120020401000002200020120320000500022002010002120410020002050030030004002002000026000430022122020000000000300424002000002112020104100002000000032010002404100014210020000420000022100000060004032000002402002212000500002024040002000420001400042520000004020002000420020114002000022002010002300024020620002000010000002010000002000412042000020514200420022407000004100120020022100032012020102032000400000404000102102024200120000006000002210102000401100020003020002004000002000400022604022400020004020012000024000010040000020016010004100523002000000012020024020400000100060600032100000004002003100420000000142101020024010020010422000010020006000000000406120030000220002006001006010232020402002014012400020426000022100420000000222110002604002004022402000014002120020400040520110020000400002202020004100112000401120016002004022004000000022420042000000122021102110010000420000406002020000000230006120420000404102000020200010100000020050014002002020102022000100420010020142320000004000402010004022000202104160010010002020502000202000400202000100402020402002034040100020020000002100025000420002434000002000022003422002402022000020404030006100010020100042000000104210000000425000012013024020004000100302416020000100024023404030000000420100000002100030404010006100504000004220000002020020012002420010202002000002104060002102022030000002100020004000412000124010012220400020004010420000424040204002024021424020010002400010010012500020100202000000416022002002100060004002000000000002234000102020002030200110420000420002024030000200414002421000010002000020006000020100022000302002500020004020004000404020010042004000024000402122600000400020020012006002006001020102420032002020004002006000424002006040130000000310402040020002002002100000024020402200500000000022030020004040022000100000014040020100014220404102003030000002102020106100002032400000210022000020004000000000420001000022410012004210026000420000006000102120020002006002420000220100502003004040022020420200012042020000400010400140000020020002004020604002022000420122414010100210004000402120400000000002100020026200010000426022110002000100220010022102026000201000002020000010400002404000400062100100004000402102000000004122024020000012400000422000210002400222004010400000420022004142001030404020002000420100030002002022500000006020020020000002100003004000206022024110110020220122010202002000401002022000002000204010102001422022216002404022000000020110024010404060520020002000000002022102010002120000424020002100406000200002000001006000112020420000030042006022004200402000430002000020114020000002402020400010406000002300036010002100420000500100402022104010502040024000410202020000004002400100020010220002122020000100002000400200020060502120400210020000631000000022010020004000006000404002012002000000420002007100420022000040112002004210002042500120014002020020004010002100000000400000010022024130414000004022000000320020004200002140400020002012122020000000026000500022010022102120004002020102422000000160400002000020002020421022024002500042106000006020430000206000010001004000202010020000130002000020006021404120420002100002000020000002122202404000210002100122004040002000404020002012400020400310022000400002010020004002004030000300430000200022002010004000000020120020400042404022022020002100025010000302000020404020000010420070220000022000006010402100100000000022422020004212004020424000410000100022604000002100426000102000500221000000010002420020002042100000002230000100023002024012000020004000506002000020212002502020410000002102404002400040220020002002020010404000010223000040414010002100022060100102004021004100002020420100026040000000510220406040424000400012100000204030030020000002010002000122004012202002420000400120001020000100400002421000010002000020104002002100422002220102124020420010000000402022410040000020020031004120402000004200410000420010002000420000224032024000012000404122420200100002004002004100016000200020010002100020014010020112000042602002000021424000102000400020414002204010034200026000021000000000500020004010002003022100210000000020402050402000424002022062000002104000002000421000000020006120420002402302020000004020100002004032021000406000114042104020024201002112002000400002400010006100000020020000410032402020024020002100010002022042102020000002012002420020520002000100236030100102420000200102000000404170022000020000014042400020414220020000422020002002122020005002004000400102210002524132000000002000424000402062000020020220402000404102002000120022520000404020400030004022100021000010402022400100110022400030006032004100022000002120010060006010010000422000020002402200004000000120010000004002100020024012012020424000412002100040024010002100030000200000000021004102006022424300000050000100006200022140402000000102020022104000410010020020012000002220400032000000424001000002006010000212002002401002410212100020004000000020424002020102010021004100420000520300004000102020000010406110720000004002022002004000022002420020212002000020024000400100016010002060102020100202022020020000014002000020004020000002410042020000400021004050020000402100010002300020010020506100424002020000522020020010002010004000204002004200000000502100402020000042024022006020502000223000012002020130000000000100426000600002100020404102010000020002004000003022004010022040431000400002002002004030002000420000010020124000110042002100020002020132120002024220002000422100012220400000004010022120014020206020000230004000204002420000032012100020006023002100411020000002104022004010030000400000202002000120024010422000424200006040010020000210100000620120410001422000121000106100420000200012420001006010026000020000420002102100404230404110504000020002000010204100402020000022614002002020116002002000024000120040010020424012002022424000000002020062000012000302020000004022404001000010022000420110410062000120104002020100002000420020502020206020000000420002110002000020016022000102104002000002200020002202032000523002002000104000404002002120420010200000514022402010402000420320020042400010024210002020030020500002000020404010032001004022210000102022004000000100020010020042400020004220012000100002014020102020402012104000420000020102002020024000206000402002010000420120404200400122421000024102400000024000022000402062100022000020024012002100020200120042010020004012004000405000412222004020000000422310406020020002100001404000002000004000030062105022014212002100020002000000030020402000006020420002200000104000004060202002420002000002030020000100004040020010410002002022004000400100502020402000010001024000412022402000414022220020004000120100222002000102504020000030002022400100304000520020030010202122420200000042000002006200002000420000010011000100004020006112000040000002120000400030424010420020012040000020402200002160435000000002004052426000002000024000000012002020020022022100410000002060116000000320014000424002000002502000004010022100422000600002404021024000600000120000000022100030404220000100020010022002030002024000002000402040030002400022424012006020534000000000000002004310002000026000030230102020012000000000400000600100120000006000006002022000014040220110004000002012220000000102400020400122400000424022230002000030004020000020400000420042122020004000002010400100012002400120004032400120524000001002000221002100012000420010000002102000024000004140400002000122514020000002422000024000710002100000024010024122122000020052002020104000020020403000014000100000204000026000420040020102110001400020402002420200112040402020000210006102400020002022020020000010006020000020414000000022406000500100020010000102010022004210010000622100012000124020004000422100400000604000000030000002012020424022010042004020000222002000620010020000102040006012412001020000220022004102004030004000430022400140000030026210400002001000010002400000014000000320022000106002102001020000002000406000030002122022404212022000400000400022000020004020000003000000214020022120100040400100430001404042106000004010022000400020404002424022405000002100004020200002410030004030022000420020410042120000100220022100200012004020004020604110002200424060010002102020004010500100022000026020010000002202002000421000000000000050120000006100420002202020430222104000002000400200014042020002006000000102421000020200000020006000100020400100210012000000014000006020410020020102102020004000022050020002102001502020032030006000404000002012004003004040000000120100414042020022004002002020035000004200102020104012014000424012210000000020004002002100400002000102222020400110422000021000410022004020024000002102410000200000122021020030212010400000010040424000004230400120430020004002000022000002410000120040022002000020016020020100420000004002304020424200002012000100000002400020206010000000024020000102000002400010102000420000010070100020020000002100420000026102120000004000002021420000410002104200000020002100022000420042020000024320400000404010002012120020006000402302402042600022004001106042200020000102010020002020024010002100022002000200424020000010002020020002606022100120024020003100400000002052000000406030000000020000114002120020000010004000424002206000012021404100022002404020000022000020424200006000400020020002100020205020420002402100010000020020004010402102000000420042410000024230030000421002414012400100206022100002024000300002100022006000400020420000000042100020004012002000001000020120406020024002106200422100010000500000414000022100034000004060501020000002006062420000420020000110002010002300420000100002404023100020006002022000010002404120000200002012420002002100100000604020022020400020210000500122034050002000520002000042000010004020104000724000010200000022020020000100420022200000100001020010032000420010016002004000020010022100520000000022022010404112400002004100200002100020104000402000422021000020302020006202002000420020014002000020014000006110420000020030000021002000402000424302000042100010014000006142003020402000004020024010022012024000236000020020000012000100402020402002036002004220102040600002020002102020006000000000430020400022504201404030004032424000012020120000000230002140030000000102012000000020402000520000210020020022406002002100030010000142120022002300004000402020114002004020410000002320410040204002000020004010224000400022030042000102000201002102404002100002002022001000004000420000000022500000006050202100430020002000000020404022122040121020012022100122104020400100002000220002024200024000002010402002410002022020004011002000024002400010400022024112000000424000010020004022000002406100414000000060512020002210002000020000010002004020204012002000030002224002430230504020000020400100004002002000004202000120001000400000522000006110026000520000100002000020034010026022420000002040200022404010010000420020002002102102006000022100020032204002004021004100402002020100012060122120006000000110420000020202000020000000112000004002430002100020402000202000420002400042102020404222402020400000110021000000410030000100424000304102000002024010100000422000014012400000104022406100020000400202100020004030002200020060230002000020016000000100402020000100004000024200036020023002410000404100404020022010402010002000110021400040002000020022020002004002004200006102431000004002020010220110002001420000610002100120004002000022404000002042104020006120022000420000014022002020006010020230500020000002414021404002002000020200010050504020022000000102420022400000110000306000010000420100614002020102000012604100020000020000420020006210000000403020026000000060020000022102404010200012100023004142002010426000402062100020400010122102432002000000004020100000012200400100010002024012104020002120022202002062004020104130010000026000010202000000006010000100520020002100026021004000002000400010030002002022004202002020420020000102002040420100002002022002214000520200000010002020030000004002200010006200406022401100010012500120004000002000020040024102102020002010400002020000430042200020004200020120600000002022000020424110102020420000010002004022014000400100402001000000120022020210402020400002402000120020004020002120020002601122000020404000030002000000010042002002514000404000021000000002110060006022000000502122230000000000404010022000422000000042014020004202002020024000016000020020122000406100420030420012120202024000002020400100014000400020000230420100025000004002002022004000020003420000214002100230404000002100400020004002526002000010002000620000110000002030004010502000420000620000000021002030212002024002004042000100014000002062420010000000010022004010402200022000120020500020004002002100424000000142000010020222000000403100400022000120300000002120410000020002102022024010022000422010020040004020000210000100401002100002032000004030024000422020200000000122004040226100400210402042400020402200034022222020110002104000004000402100020020401000420021004000012000420000412020100020024200000142420002024020100020002102004022420010002002406000004010006100500220000062010020024002106002001000030002100040404000020320022000200012000021000002420020400002010002101022016212002040500020020102400000024120002000404000210000004020030000406110420000400022700000006220026000020000010003002020404032500000022020200000020022400010030022020102010040120020414020102102400000404202104020000020002000404002010002104022024010202100404000000042402022400300402000420000400012024100004000020100022040002100100021024110002000022000404042420030402010000122520002000002000020004000002020406100210010000000006000002000024200020042300020404010004032420000030000100102002002000030420000202002030001004000500000422020010022404000002001002100224020000002100020004012014200400000510002000020404020002100406002000102002020004110002040425000012002104020000000402120022002204000110020424060011012420000120042102000020010422122522000000102420000026000016000002010204022100022000000200100400002022040100020524200412000400020030002000020014000006000412000000000004031000012022000420100036020120020400220102100004030000022104042004010002000400100220002004010006010020112020000400002002020004020422020421002420002000020210000002100400010204002102023024002000020522000010062000002004212006140400000004020002020000012002200020000004000402200124000002020430020004042024020024000002010400000432000100020412030004100520000200002000020004140402002500200010020122120004200020000627000002322000002000100000000424000216000406022000030002100420020022042020010000010122000400100004002000020204020022102036000000002500002004110004000020020410002002000006200502000101000420020420022004000102000020020210002000120404020402120432001000040404020100010002002620000436000020002034010002102414000300012000021006010002002020200414060020020014220000102420000000000102000026000022030400100404002104020404012002020420022000100004022004202000000020100010202124040000002402102024020600102120001004020006000400012010040000022004010022140020020000002000040006000410220424062012002100020022022023000402000024102100020024210010000400102002022500022204010102120400002004000000021000000310002420000024012000020006200002000421000000002010020404100006002024000410002000300014070004102022000102042200010426200002000007002010012106022104000002000420000400020520001024002002000424000010040104120004222002120424002000000024010200000006000420002012022000100400020002100002000400020110020004300000000420002414002000060024012000000400020200002420022100110002020420220002052000000404000002100400000022000100000022010402001420000300022100000016010000102022002004062400022000000022002020000010003020020404000002120400020224002104021024160402010002010010002020020000210002100001000422002012020404030026000406002230000002220020000500100420010022050102000004022400000120000410022000020004030404300030000200102012032004000000000420000010040104020106002000100434000000122520002400010012020020040010002000020006000006002520000100040020022400210106002401020002002100102006000000100420020006002010220000010002000024020032062102122004010000100604000404000020030004000022000404100610000402020016002024000424202000002102020004200400040422010000001002020000030002300424000000022010211004010512020400000002002000120024000002140002020120002500022004002000022424000234000100000004002002100004002024172000020402000002000401020030002502020010000006102020000200022104020000010402000400102002042420000404210502000520000000000014002024010020000020020210022020020014040024100422012400002100020006120012022400020010002100000204000006000420000402002006001024022422000120100014060200000000002002002425002000100500060025010402000022000212002400020006000002100130000026062000000004332000000420020014012004020424000400122404000020002100021002000200000422100110042600122020210020110424000002010004020404002112000400000202012504002004000002100430000402042000020104000002000020000400220400000006030000100004002000102022021404120402000000202410000120000024200002000420000000022510020004002006020420040010000120020020010002000400021400022004000004200036022001000014202000030404000022100020000206002000002006000010022420120114002000020404020000120403002000002000060006010122000420002032000100020014000102120020020000040104002002200406000220100004002120000010030002000422000400100000021420000410000424000010002100020104202000100421010004002102020000000402202420120220020006000014012002020400021020042004020024010002000620002010000402020100022002102430000204002012001004010222000400000100040020020004011006100230000420002400022004002004022520020030002002000004040022130000000000020104000404210026010420022012000000022004012002100422000220020420020020102402000400200410042500000022220120100434000000002000022404100002000002000210022102120004010400000120000004042030020004022000040403000010002106020034000022000422000400002500223004012000020400002014022205120010210000120434000420002006000102010000000420000210032024020004000006002024000002140100020406010020010402100012202100020400002102100500020000002020021020000004000420102010042000030004200002142420002000000100000002020012000024002202002000120024010024102420000000002620030004010402000023000400000400022006022000100420000200100110020402000002000406000030002502000024000002030010020020002010000004000422020424040222010100020026000006100424010100042100000026200006000420000010002000120422012022100020000402002000000404012200020402020410042002020104200002100400000000202024022204010000001020002410002104020400030002100520002000040014020002100002000021000004022402002024000404302400010200122000003004112012000020020030042000022004212402000422000002100002020004000420000400020014002500020024000202100020000020010500020000300022000420000010000120060010010006100400002220000000000004040022000420002012042420100104000000100401020004022102022005000000030420100300002020010024000002122404000404102000020004212012000424000430020104000204000002002030010200020112021000010402000420002004000100002004210402100422022000102000022424020006002022000010002020220100040000100422000004142124020000000402000600010030002000022006010002000402002500020000021004030104002400000012000120020400220022120030000006002100000004000006202420120014002404020004010002002020020002042020010406200000000023000430202120000004020002000414002200002500020006102022020420000010040000020414220400100522000102022014020000132002000424020200012000000020020002100402000400062520000024010002000020000034002002020204010000100020060002002006001006000122000400002000002004020414000022000421000000202110020004010006010500000212000022000402010004100020020400060024022004010010000421102010000020020400002006100020040202002100020004020010000424002004042100020010200002142404020020002002030004000002200500000012022102120004000002100420000020000420020024230000010424000000022400000004010402120010002204002000220004012006000020020030042100020006003404100424020002010100020004102002002002000610022100120404010020010430000000040002020404200102000420000010000004002000000402102424000020102120001020020002000420000414020000022004030002000105000004002020022200110002002422110210002002020004000420100400020000022100020024200012000420000002002100040024012020100520000206000400001002020002022420100400042504000004200002120020000400002020020006020002000400000130000400020004010204102420000000002200020004220412000421002010002000120414000102000422022400002104022024012002000004100014040120020002010002120420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem mask_exact : (scan 399).collisions=collisionMask := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev Gain {n : ℕ} (p : Equiv.Perm (Fin n)) :=
  ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
    3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card

namespace I251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x5026b4225a10d5a0e9505c233545001206b127005a43216c3a804300cc13d2,
  0x428c6201040318452046720c22208c1200c7080e3814a20040218080388230,
  0x1620252112428149431a54b42823111284842b5a1291a44150c614a40b484,
  0x8035a06b0a9405004848c23124020a8491ac094052818560124604a5610a8,
  0x100cc1200c121c85088c219440310651148620463118a029cc600067014e00,
  0x6c4008b23dc303cc20b0624b9a20a50a105cc30dc608ca5025ae281607196,
  0x38c6731822198e2294440186019c833144129401084861108619c86100230,
  0x40425230084900520125231a9480a1691040248b4a48920009485a861524,
  0x41408281046b4a10b0ac025a90342e2a4004a12449509681ac0140d0a58c,
  0x90800084611422190e10800410820110e52808221042188a121005198800,
  0x2591614b8a4329015b10d231e6391cf125e91b5a8315c659d29329a550c6,
  0x288c120003100213904421047004e019c02114a00146221801000c20,
  0xb42d0252842404231a02908d4912541121025096042d0a505285a843100,
  0xa0840b084495a46a105434040a021231a121180c8124200080b009614a8,
  0x80639c25304841344010480294610d023190a6100e62944110841108872,
  0x1990a50802694893348b6246b7280e291e05386308460238c2114082a0c,
  0x6601cc5114a131c4638883290a60940219c4230cc538c87210c2384e50,
  0x12c0152461129090090802c210004a0842b021611884b00d431ac00004,
  0x409294010058c4852049500405004a52d02005210a823529095254b124,
  0x611102021c2208c6630c61184253006218847220a7318a109c46294232,
  0x20272298078de20892711c4c39c0c53408534096290358d6e098c66312,
  0x8810880501085394642104218c802902321c003884128ca5010610,
  0x1401252152d299884352163189640240b520514a929084630a14b120,
  0x1425850a40c0848440125680ad284ac225082300c080216310943100,
  0x200cc51888408c86004a63140630c8511ca530c601180221c04280e40,
  0x18b31805509883112928da478c23435480906f411c06b9ef0a9e25a00,
  0x20c011106609435318c118404301e311481284c739803118c4214452,
  0x0,
  0x0,
  0x0,
  0x45ac2d134051b84d608a231525611a2191434bca559149305494acc,
  0x0,
  0x0,
  0x0,
  0x47188a0194a77808521845304b131c673054031c6321c65298670,
  0x0,
  0x0,
  0x0,
  0x0,
  0x0,
  0x19c923545431634292f595a7195c52a9ca70d8b598c4690667a42]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[61, 37, 56, 44, 41, 62, 32, 38, 39, 16, 67, 12, 25, 14, 19, 27, 31, 10, 15, 24, 29, 3, 11, 1, 1, 27, 6, 0, 0, 0, 15, 0, 0, 0, 6, 0, 0, 0, 0, 0, 10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (250-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (250-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 251 259 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 251≤ n) (hi : n≤259)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I251

namespace I260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x46218c10046401c2121800188262940509c46108e02088429ca428024184e00,
  0x90054908c0a18d2a0894350d004282962443405410cc61401611296a4a162100,
  0xb4084a1a0201ac4140409508030006000563188484a8094002a0804b40d400a8,
  0x45010a53904408d47380c23088708c143902319c0419863200013942701ca02,
  0x1a1234b509690e83840948d455bc86718025bc0a2a5044288f43c293b4280bcc,
  0x6738084314c2210611906128085010eb0048229082118c41044619423194040,
  0x252b001485a9404a008188084096b40c4802c61528015042b401031884b48c,
  0xa56152803529403a10118d014814b5cd291254203849589291ac0a5096048c,
  0x2400c47200441088138001010871806620c2200c2031c4211881384c1204220,
  0x5026b4225a10d5a0e9505c233545001206b127005a43216c3a804300cc13d2,
  0x428c6201040318452046720c22208c1200c7080e3814a20040218080388230,
  0x1620252112428149431a54b42823111284842b5a1291a44150c614a40b484,
  0x8035a06b0a9405004848c23124020a8491ac094052818560124604a5610a8,
  0x100cc1200c121c85088c219440310651148620463118a029cc600067014e00,
  0x6c4008b23dc303cc20b0624b9a20a50a105cc30dc608ca5025ae281607196,
  0x38c6731822198e2294440186019c833144129401084861108619c86100230,
  0x40425230084900520125231a9480a1691040248b4a48920009485a861524,
  0x41408281046b4a10b0ac025a90342e2a4004a12449509681ac0140d0a58c,
  0x90800084611422190e10800410820110e52808221042188a121005198800,
  0x2591614b8a4329015b10d231e6391cf125e91b5a8315c659d29329a550c6,
  0x0,
  0xb42d0252842404231a02908d4912541121025096042d0a505285a843100,
  0x0,
  0x80639c25304841344010480294610d023190a6100e62944110841108872,
  0x1990a50802694893348b6246b7280e291e05386308460238c2114082a0c,
  0x6601cc5114a131c4638883290a60940219c4230cc538c87210c2384e50,
  0x0,
  0x409294010058c4852049500405004a52d02005210a823529095254b124,
  0x611102021c2208c6630c61184253006218847220a7318a109c46294232,
  0x20272298078de20892711c4c39c0c53408534096290358d6e098c66312]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[45, 54, 34, 50, 67, 38, 39, 52, 26, 49, 20, 43, 28, 28, 45, 18, 22, 26, 2, 56, 0, 13, 0, 9, 10, 17, 0, 3, 7, 19]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (259-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (259-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 260 268 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 260≤ n) (hi : n≤268)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I260

namespace I269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0xa5294a941428621020b405010854242147000295816a1894358d4002c0050c02524,
  0x9280250118d0a5086a0a8285042a00c49029694080240968184420a54318003504,
  0x10861380011886411041088e521ce2102c2084c3094c5310c1004641902438c840,
  0x1c0408234310b090e21a04a728e5704af109ea4016c014e10a8a542d821a447031c,
  0x398e4004c1110a31cc45194e331401189c419446098f408c2531c4110ca3210e12,
  0x10008c424042b0810958c4202c00088204a440100085206902468129020ac61108,
  0x1491244040c220842858542029495200980849421400ac630a9435804140402024,
  0x194650184328826298a1200e209c61384c128446300c13942409cc601840108242,
  0xa4144932cca5850d710a65058039d27181a87346532da352d8b0a8415196d0116,
  0x46218c10046401c2121800188262940509c46108e02088429ca428024184e00,
  0x90054908c0a18d2a0894350d004282962443405410cc61401611296a4a162100,
  0xb4084a1a0201ac4140409508030006000563188484a8094002a0804b40d400a8,
  0x45010a53904408d47380c23088708c143902319c0419863200013942701ca02,
  0x1a1234b509690e83840948d455bc86718025bc0a2a5044288f43c293b4280bcc,
  0x6738084314c2210611906128085010eb0048229082118c41044619423194040,
  0x252b001485a9404a008188084096b40c4802c61528015042b401031884b48c,
  0xa56152803529403a10118d014814b5cd291254203849589291ac0a5096048c,
  0x2400c47200441088138001010871806620c2200c2031c4211881384c1204220,
  0x5026b4225a10d5a0e9505c233545001206b127005a43216c3a804300cc13d2,
  0x428c6201040318452046720c22208c1200c7080e3814a20040218080388230,
  0x1620252112428149431a54b42823111284842b5a1291a44150c614a40b484,
  0x8035a06b0a9405004848c23124020a8491ac094052818560124604a5610a8,
  0x100cc1200c121c85088c219440310651148620463118a029cc600067014e00,
  0x6c4008b23dc303cc20b0624b9a20a50a105cc30dc608ca5025ae281607196,
  0x38c6731822198e2294440186019c833144129401084861108619c86100230,
  0x40425230084900520125231a9480a1691040248b4a48920009485a861524]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[47, 47, 48, 67, 58, 32, 34, 39, 66, 31, 35, 21, 32, 54, 19, 24, 36, 14, 29, 6, 25, 16, 11, 32, 3, 7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (268-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (268-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 269 277 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 269≤ n) (hi : n≤277)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I269

namespace I278
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x242828000214042052042088401214b08d415010108d03008485812b400481ac03424,
  0x421380853044021c09298e108c0739065040e701c83119c200064198a7114e6380410,
  0x150d3a06913862705a12bd2508061500c1530aa1a5cc188cb52404699a47080a6b16,
  0x84294a22148010063000042180618044180c519804100a330c0721c6628041180410,
  0x1488295204818d42488435216112d0a4a42a0a4034ac2a489225894252d0b00d690a0,
  0x401020090b525091a44110c431a50842d22509424204b5850900401509291a508400,
  0x2111c023084021c4521864210a231c8008c072800009800180c6180453048108ca42,
  0x428110ee69c450092c13481710ca1ad4c024e76192d19d243310769c0d7084750da,
  0x320020008e2280c6110c53802119881188640980538c042986400c4130c07018c00,
  0xa5294a941428621020b405010854242147000295816a1894358d4002c0050c02524,
  0x9280250118d0a5086a0a8285042a00c49029694080240968184420a54318003504,
  0x10861380011886411041088e521ce2102c2084c3094c5310c1004641902438c840,
  0x1c0408234310b090e21a04a728e5704af109ea4016c014e10a8a542d821a447031c,
  0x398e4004c1110a31cc45194e331401189c419446098f408c2531c4110ca3210e12,
  0x10008c424042b0810958c4202c00088204a440100085206902468129020ac61108,
  0x1491244040c220842858542029495200980849421400ac630a9435804140402024,
  0x194650184328826298a1200e209c61384c128446300c13942409cc601840108242,
  0xa4144932cca5850d710a65058039d27181a87346532da352d8b0a8415196d0116,
  0x46218c10046401c2121800188262940509c46108e02088429ca428024184e00,
  0x90054908c0a18d2a0894350d004282962443405410cc61401611296a4a162100,
  0xb4084a1a0201ac4140409508030006000563188484a8094002a0804b40d400a8,
  0x45010a53904408d47380c23088708c143902319c0419863200013942701ca02,
  0x1a1234b509690e83840948d455bc86718025bc0a2a5044288f43c293b4280bcc,
  0x6738084314c2210611906128085010eb0048229082118c41044619423194040,
  0x252b001485a9404a008188084096b40c4802c61528015042b401031884b48c,
  0xa56152803529403a10118d014814b5cd291254203849589291ac0a5096048c]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[46, 59, 73, 37, 62, 39, 29, 71, 34, 34, 29, 30, 52, 41, 13, 15, 22, 52, 15, 19, 5, 16, 38, 3, 10, 20]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (277-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (277-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 278 287 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 278≤ n) (hi : n≤287)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I278

namespace I288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x4c23485621294318160000230050b4080a485030016a12949420091084a5214a5800240c,
  0x230c250142418083188c3104e419404384e519000398c228c0609cc420c01314c3308800,
  0x18b1042620da43982e0b54e500ac090c6321096bd2269d4239823190a66b46c0140872c8,
  0x3048701c22190242026510c0431483008836100700045108c710081390c400047280a72,
  0x10148101480424a1200a841484430202a0816a4a8205210010402125211a54042123100,
  0x2302d481806a42562181001a5434002b1230b105610250558d280090858c084206b02c,
  0x900401ce3284e2210030804409082184221080600c840942711c023880708861000a10,
  0xd38c6c53c207a5250b0a7511490b56f41183099cd12cc5211271198708546431a571c2,
  0x8c018c0428c201042431025180a4018e31188101c83286472180510c41290a7308022,
  0xa5806000d4048043508494a00108443480e11090240162025025a4094a82900d28004,
  0x242828000214042052042088401214b08d415010108d03008485812b400481ac03424,
  0x421380853044021c09298e108c0739065040e701c83119c200064198a7114e6380410,
  0x150d3a06913862705a12bd2508061500c1530aa1a5cc188cb52404699a47080a6b16,
  0x84294a22148010063000042180618044180c519804100a330c0721c6628041180410,
  0x1488295204818d42488435216112d0a4a42a0a4034ac2a489225894252d0b00d690a0,
  0x401020090b525091a44110c431a50842d22509424204b5850900401509291a508400,
  0x2111c023084021c4521864210a231c8008c072800009800180c6180453048108ca42,
  0x428110ee69c450092c13481710ca1ad4c024e76192d19d243310769c0d7084750da,
  0x320020008e2280c6110c53802119881188640980538c042986400c4130c07018c00,
  0xa5294a941428621020b405010854242147000295816a1894358d4002c0050c02524,
  0x9280250118d0a5086a0a8285042a00c49029694080240968184420a54318003504,
  0x10861380011886411041088e521ce2102c2084c3094c5310c1004641902438c840,
  0x1c0408234310b090e21a04a728e5704af109ea4016c014e10a8a542d821a447031c,
  0x398e4004c1110a31cc45194e331401189c419446098f408c2531c4110ca3210e12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[49, 54, 78, 44, 36, 46, 30, 72, 43, 30, 32, 44, 58, 22, 45, 22, 12, 56, 18, 19, 13, 13, 35, 24]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (287-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (287-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 288 297 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 288≤ n) (hi : n≤297)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I288

namespace I298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x71752a1810918c02025090884858d0a4ad404a80910c0050ce20246308960421625a563080,
  0xfea3b063018c018ce7114a2198840846421841194041142310446008a7198a409446190630,
  0x99843b02608ccf2056a12c0d2048623922311280182c011c828c8b02d8a2184d024c16818,
  0x2f07d04501c63110c421cc30982210ca42842c3044718ca015c81314600906721c65218270,
  0x1a7b0948d0a124080080a1044042d085086202d02184080a0204000b50960084600290802c,
  0x3e0c2500411a1011050a4ad085a120488200042350d2102c0212821485690840312940584,
  0x408884001c0218487094832802211887110641184700c24218271002220c6208c81300050,
  0x31261018110c0b221443ac0c7084a09105715ec63446008c8494c542cc01306a495831a04,
  0x6b944631044180470002229c2008c22398a008c852046021c44004841002210862394652,
  0xc523085430a9415051948c0b50568525011b8481012350c3a40961481401292318569100,
  0x4c23485621294318160000230050b4080a485030016a12949420091084a5214a5800240c,
  0x230c250142418083188c3104e419404384e519000398c228c0609cc420c01314c3308800,
  0x18b1042620da43982e0b54e500ac090c6321096bd2269d4239823190a66b46c0140872c8,
  0x3048701c22190242026510c0431483008836100700045108c710081390c400047280a72,
  0x10148101480424a1200a841484430202a0816a4a8205210010402125211a54042123100,
  0x2302d481806a42562181001a5434002b1230b105610250558d280090858c084206b02c,
  0x900401ce3284e2210030804409082184221080600c840942711c023880708861000a10,
  0xd38c6c53c207a5250b0a7511490b56f41183099cd12cc5211271198708546431a571c2,
  0x8c018c0428c201042431025180a4018e31188101c83286472180510c41290a7308022,
  0xa5806000d4048043508494a00108443480e11090240162025025a4094a82900d28004,
  0x242828000214042052042088401214b08d415010108d03008485812b400481ac03424,
  0x421380853044021c09298e108c0739065040e701c83119c200064198a7114e6380410,
  0x150d3a06913862705a12bd2508061500c1530aa1a5cc188cb52404699a47080a6b16,
  0x84294a22148010063000042180618044180c519804100a330c0721c6628041180410,
  0x1488295204818d42488435216112d0a4a42a0a4034ac2a489225894252d0b00d690a0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[63, 58, 64, 65, 33, 43, 39, 61, 36, 45, 31, 38, 61, 26, 19, 31, 17, 55, 28, 12, 16, 27, 42, 8, 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (297-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (297-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 298 307 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 298≤ n) (hi : n≤307)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I298

namespace I308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x243e417aa63160429610804a400295a4410210102828405005002a0814a5894150c29009684ac,
  0x37e29f2c4c66002430ca4198c21186131405204e73082110c65294c12800608c07210a7398442,
  0x17f78c14f8c8622823138056042502809129a5601e70290c0a9ab1108f29c80221613bd011900,
  0x61975d209611463314912084530043010a11156431847304250980511c6021c07090a1398000,
  0x1e85e65f52c6910429408434886808862500290a5085256a1000a084280212b508605002a50c,
  0x15508fd468829581405a042181484ac614292290d42400001a1614a4411204802d01009221a0,
  0xac8a1c18a188801104400c60094a431ca3104a301ca3088e4010a5110603908428c02288a10,
  0x717f1348dad4a980609ae11121395e929c4b7094b1088c69dc240162535093b44f134c35a06,
  0x2cf339ca30984200864014263140710c0230c8219c8430c4030067318a118404210a3014612,
  0x3b52da908440428624a16802040004484006242801181425246b50501100011042058400488,
  0x71752a1810918c02025090884858d0a4ad404a80910c0050ce20246308960421625a563080,
  0xfea3b063018c018ce7114a2198840846421841194041142310446008a7198a409446190630,
  0x99843b02608ccf2056a12c0d2048623922311280182c011c828c8b02d8a2184d024c16818,
  0x2f07d04501c63110c421cc30982210ca42842c3044718ca015c81314600906721c65218270,
  0x1a7b0948d0a124080080a1044042d085086202d02184080a0204000b50960084600290802c,
  0x3e0c2500411a1011050a4ad085a120488200042350d2102c0212821485690840312940584,
  0x408884001c0218487094832802211887110641184700c24218271002220c6208c81300050,
  0x31261018110c0b221443ac0c7084a09105715ec63446008c8494c542cc01306a495831a04,
  0x6b944631044180470002229c2008c22398a008c852046021c44004841002210862394652,
  0xc523085430a9415051948c0b50568525011b8481012350c3a40961481401292318569100,
  0x4c23485621294318160000230050b4080a485030016a12949420091084a5214a5800240c,
  0x230c250142418083188c3104e419404384e519000398c228c0609cc420c01314c3308800,
  0x18b1042620da43982e0b54e500ac090c6321096bd2269d4239823190a66b46c0140872c8,
  0x3048701c22190242026510c0431483008836100700045108c710081390c400047280a72,
  0x10148101480424a1200a841484430202a0816a4a8205210010402125211a54042123100,
  0x2302d481806a42562181001a5434002b1230b105610250558d280090858c084206b02c,
  0x0,
  0xd38c6c53c207a5250b0a7511490b56f41183099cd12cc5211271198708546431a571c2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[55, 68, 68, 54, 44, 39, 46, 83, 43, 21, 43, 41, 43, 48, 12, 26, 18, 43, 15, 28, 14, 20, 43, 9, 1, 15, 0, 38]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (307-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (307-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 308 318 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 308≤ n) (hi : n≤318)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I308

namespace I319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x27dfd75bae43dcf6a1e523104005014b0a92850048125404092048c630096318d28484410a84a4a4,
  0x127ad23bd92298529688410284142809000490a443120684a92a5002012001481201ac2b10002004,
  0xcd8bdde763ae31b90c03c610102518086104c23540530c8401807108242904420c4128c41214430,
  0x7bdc75eecf33f28515ac6ad07529a55a42b614e92094b28584398ad4852c500e3185442ace66392,
  0x27f328ae1cdb514c06280001144119c85308e200441080e3088a6018c410421284c600045100862,
  0x1dc97b62583285229096a52d0012020009020a40202822000604a00308568188494042b4250208c,
  0x47f3e5ad39f386d00d0148d4942443188411246b4a12910d485a16218d03589221056252041124,
  0x370ba7f881e57948111482188a1080a4180c418804000e138cc0104a2094202800439826088450,
  0x39b77196ee1c6c11c6001caa4152b204a541823099e9025ca2a5423a841780cf60500585487a90,
  0x1fcdae6697770908520ce230c8520cc209000198c400c242006189805204a708882118c4110642,
  0x93387fc5a5214140c4b80d604a963024035a1260894b40569124095816a52c0b1816010c29428,
  0x243e417aa63160429610804a400295a4410210102828405005002a0814a5894150c29009684ac,
  0x37e29f2c4c66002430ca4198c21186131405204e73082110c65294c12800608c07210a7398442,
  0x17f78c14f8c8622823138056042502809129a5601e70290c0a9ab1108f29c80221613bd011900,
  0x61975d209611463314912084530043010a11156431847304250980511c6021c07090a1398000,
  0x1e85e65f52c6910429408434886808862500290a5085256a1000a084280212b508605002a50c,
  0x15508fd468829581405a042181484ac614292290d42400001a1614a4411204802d01009221a0,
  0xac8a1c18a188801104400c60094a431ca3104a301ca3088e4010a5110603908428c02288a10,
  0x717f1348dad4a980609ae11121395e929c4b7094b1088c69dc240162535093b44f134c35a06,
  0x2cf339ca30984200864014263140710c0230c8219c8430c4030067318a118404210a3014612,
  0x3b52da908440428624a16802040004484006242801181425246b50501100011042058400488,
  0x71752a1810918c02025090884858d0a4ad404a80910c0050ce20246308960421625a563080,
  0xfea3b063018c018ce7114a2198840846421841194041142310446008a7198a409446190630,
  0x99843b02608ccf2056a12c0d2048623922311280182c011c828c8b02d8a2184d024c16818]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[64, 42, 52, 92, 43, 40, 60, 37, 70, 38, 55, 37, 47, 54, 33, 27, 18, 29, 64, 27, 5, 25, 19, 27]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (318-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (318-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 319 329 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 319≤ n) (hi : n≤329)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I319

namespace I330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0xd77ddb3ccfde36f40d0e185e6239042008472840200482380c22980328444184610182019ce4214822,
  0xbffb7f5efc2f3559b1010962da50310d401880910d211894042101481614a82b101480ad0100421420,
  0x7f7bd774ddb58a3cc833a84d1a0021002a0842858d6012840408281256a4a90140122021005a02b100,
  0x139fa55dc77b97c4f902f2140310cc3204840102491462190043004000c2200086004e20104119ce12,
  0x14d3fd8efe9cb4af2b7a12e09900024ac60ca3380044386d705247080812c680896362c25520c2108a,
  0x79f779f0f7967ef756379580139c8109827308c051c4729865310d31084139886084a23902309ca40,
  0x6eb19dff1b3e8765431c80a5a9284842040c6a0a86118440508620014a48d024a06308942481031a0,
  0x1771eccf6cf7b47b23418685040a0ac081244950b085886a484211a0210a8625054110d0b02940400,
  0x1fad3390ffd3ea059943408822946700483204c309c8020c821840e1908430c47200e02106020cc02,
  0xb73fedeb5fdb7d077296c13922795c611905281a90a08b51ca2134656b5611916213143511a9034c,
  0x5fefef4ab3c9c4b8614110a5084e03140331001290252004200ce709482188c410ca32008718c860,
  0x27dfd75bae43dcf6a1e523104005014b0a92850048125404092048c630096318d28484410a84a4a4,
  0x127ad23bd92298529688410284142809000490a443120684a92a5002012001481201ac2b10002004,
  0xcd8bdde763ae31b90c03c610102518086104c23540530c8401807108242904420c4128c41214430,
  0x7bdc75eecf33f28515ac6ad07529a55a42b614e92094b28584398ad4852c500e3185442ace66392,
  0x27f328ae1cdb514c06280001144119c85308e200441080e3088a6018c410421284c600045100862,
  0x1dc97b62583285229096a52d0012020009020a40202822000604a00308568188494042b4250208c,
  0x47f3e5ad39f386d00d0148d4942443188411246b4a12910d485a16218d03589221056252041124,
  0x370ba7f881e57948111482188a1080a4180c418804000e138cc0104a2094202800439826088450,
  0x39b77196ee1c6c11c6001caa4152b204a541823099e9025ca2a5423a841780cf60500585487a90,
  0x1fcdae6697770908520ce230c8520cc209000198c400c242006189805204a708882118c4110642,
  0x93387fc5a5214140c4b80d604a963024035a1260894b40569124095816a52c0b1816010c29428,
  0x243e417aa63160429610804a400295a4410210102828405005002a0814a5894150c29009684ac,
  0x37e29f2c4c66002430ca4198c21186131405204e73082110c65294c12800608c07210a7398442,
  0x17f78c14f8c8622823138056042502809129a5601e70290c0a9ab1108f29c80221613bd011900]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[59, 51, 50, 39, 69, 67, 49, 45, 43, 77, 45, 43, 23, 30, 73, 20, 19, 43, 17, 50, 16, 35, 15, 28, 35]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (329-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (329-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 330 341 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 330≤ n) (hi : n≤341)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I330

namespace I342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x1e7f53eedfffde75f3afb26df20ce17302320866298230180409085314e029c04088e4110a119482190420,
  0xfffeff5b59ffdb6ff9e5d5bcc8715c921c0b0a565428c71994a1a5e61a10030981785a471d22218607156,
  0x5ff7ffd76b9756bbdad72c63b4a921806129022110e019c45290a4310830044110480014a40882618c600,
  0x3ffefebefb735bd35eae6ad0d2b9cc2042d405a002109634016b004001ac29125081080a5216908d41424,
  0x1f76f7fdbdfb625ebeba26d01631bd60524081294058522485225806842409124400a4431084b0a128080,
  0xfbffbdf7bdfdf58d5d3cfaf50d0711064314e111053310c131487081e7198e3110c5114073840520ca70,
  0x6bfeffdbff3f8e771dfb6b5ad29403201ac4a86643162135824a1007a881500aa4182f081c842ca12152,
  0x1fff75bf8ee6fd7be033d4729c21b0044190450048d20801304c019c051804409446100a010066218230,
  0xeabefeaaef725fbdb56d829315282310509404610ac034214800929085281880b1a90810c034046a4a0,
  0x7f5e9ffd5ebfb4bded847b4ab285020a868185004c0625212b00d09008234084b08d014246012901488,
  0x6a58be3cae326ddb629d673a8252188211440304e428422000c009442000a229883100c328024300440,
  0x3ffdfbdef7bdf98d9e7b09cf4a5041844e1b407680c14a08f11de048d6c41d25304a453dab72560038c,
  0xd77ddb3ccfde36f40d0e185e6239042008472840200482380c22980328444184610182019ce4214822,
  0xbffb7f5efc2f3559b1010962da50310d401880910d211894042101481614a82b101480ad0100421420,
  0x7f7bd774ddb58a3cc833a84d1a0021002a0842858d6012840408281256a4a90140122021005a02b100,
  0x139fa55dc77b97c4f902f2140310cc3204840102491462190043004000c2200086004e20104119ce12,
  0x14d3fd8efe9cb4af2b7a12e09900024ac60ca3380044386d705247080812c680896362c25520c2108a,
  0x79f779f0f7967ef756379580139c8109827308c051c4729865310d31084139886084a23902309ca40,
  0x6eb19dff1b3e8765431c80a5a9284842040c6a0a86118440508620014a48d024a06308942481031a0,
  0x1771eccf6cf7b47b23418685040a0ac081244950b085886a484211a0210a8625054110d0b02940400,
  0x1fad3390ffd3ea059943408822946700483204c309c8020c821840e1908430c47200e02106020cc02,
  0xb73fedeb5fdb7d077296c13922795c611905281a90a08b51ca2134656b5611916213143511a9034c,
  0x5fefef4ab3c9c4b8614110a5084e03140331001290252004200ce709482188c410ca32008718c860]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[64, 96, 52, 60, 51, 78, 71, 39, 49, 43, 27, 83, 39, 30, 30, 17, 49, 47, 28, 25, 23, 57, 25]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (341-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (341-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 342 353 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 342≤ n) (hi : n≤353)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I342

namespace I354
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0xfbd7ffe1fff5eafce7ff2934a7a37a581131484a4042a5810812440424295014348163400621a02042409100,
  0x5f7fbdbfdfdff3fdfd0d5dbde7fd7759500734610291052d4108d215096048d49121490884a428431ac21084,
  0x7bffbbf7fdf7b74d33bcedacde4ffc2243983484a308c8120c6129c81118c6390422042501c22008c039c270,
  0x3fffff7dfe7de37f5db7eddf52e95785aa48d231b144214c5425a239d0e409a6619270a9050a0ed1284b500e,
  0x1fbfff7bfec79add7d296f39da648eb419c53a944101ca010403210a3010a200847104a1204c1104c4304822,
  0xf5ffffd5b7f7ffdafd37b91d85fab9e57b5a1095046842c234050240d43508211046b1250012d4248941108,
  0x3eea77ffffafebf9f3f92db99ec2842d225a9210ad635810302908000610a10950c420080b00c604000a12c,
  0x37dd5bffdfce9ff5d98ef1dfe4f11e329d4630047004832142220c4118045394a40042211c60018e0380240,
  0x1fffff607ffffab7af7ddf8f9f4f734e87bc043310b194ea090a61390c485a71252e02dce20c6071ca81142,
  0xbbffffffc37dda53ddf2ffb3b39cf1ad86610c601994408006010e001cc301424390c3104a531485004820,
  0x7fffacfb77d6ff9b62369351be61dae4bc092052060009020a162185095054a00049124681842b5004a080,
  0x3fa5dfdbfff7b9ece7567cbda5675ad024816342123c002b0094b024671a10950d404ac231814858043424,
  0x1e7f53eedfffde75f3afb26df20ce17302320866298230180409085314e029c04088e4110a119482190420,
  0xfffeff5b59ffdb6ff9e5d5bcc8715c921c0b0a565428c71994a1a5e61a10030981785a471d22218607156,
  0x5ff7ffd76b9756bbdad72c63b4a921806129022110e019c45290a4310830044110480014a40882618c600,
  0x3ffefebefb735bd35eae6ad0d2b9cc2042d405a002109634016b004001ac29125081080a5216908d41424,
  0x1f76f7fdbdfb625ebeba26d01631bd60524081294058522485225806842409124400a4431084b0a128080,
  0xfbffbdf7bdfdf58d5d3cfaf50d0711064314e111053310c131487081e7198e3110c5114073840520ca70,
  0x6bfeffdbff3f8e771dfb6b5ad29403201ac4a86643162135824a1007a881500aa4182f081c842ca12152,
  0x1fff75bf8ee6fd7be033d4729c21b0044190450048d20801304c019c051804409446100a010066218230,
  0xeabefeaaef725fbdb56d829315282310509404610ac034214800929085281880b1a90810c034046a4a0]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[58, 75, 73, 97, 51, 60, 44, 47, 88, 44, 42, 57, 44, 78, 31, 38, 32, 59, 50, 18, 29]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (353-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (353-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 354 365 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 354≤ n) (hi : n≤365)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I354

namespace I366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x1dffbfffffde5ffdffb7fe9fb9ef47fe2d98ec59dab221cf08c45728821a48961ce27a104031a1100e4229c12258,
  0xfff7ff7ffeffef7f9fbf7fdff2ffc73daf515261994b111c0600c463980531c8428063100c53906120c6339c400,
  0x77fff7fdffff77eb6f7fdfacbf73f5d1dcaf4b4c64a1ec4a4a0410802350a2a125205a42110c0a5286240529008,
  0x3fbfdcffffbffdbfeff0dcfdd53f2edda72caf5248f3844042568100095284310c6940923480224a94050043004,
  0x1fdff7dfb3fff7f3dfeff5c7dd0abd396a7215e9294c808805380e5190462044019800080472002709460284030,
  0xfffdffffdffffdff7fff7d73efd95f6db5e73b8877ad8b539297014c33421331693082d53d207318700d25231c,
  0x7ff7ffeffeffe56bdc7f5ae55dfe3fb5873dc5734427394250846429c063002108087100622044100881388420,
  0x3fff77f7ff7f73fbbf88af9ed4f731eb1cb598af794248010c4a104685046000423421224012340121109495a8,
  0x1ffffffefdef7fb76dffcb96de75ff9778cae5ad4300928104004050b5a121028435082902d02025011a1434a4,
  0xffffffeffddbf374fbf7ef7f664b318e729467410e3190013904628801180211848400ce03144709400018820,
  0x5fdffffdfb3b9ffffd6f7b5ebbe50f10ded6098c714a03000e284ec4a042509611b8e46b9804002b089842810,
  0x3ffebdfffefef5ddfffb3f7279d77d8e129a9725c46224212186510420150231888320c053882211c46010250,
  0xfbd7ffe1fff5eafce7ff2934a7a37a581131484a4042a5810812440424295014348163400621a02042409100,
  0x5f7fbdbfdfdff3fdfd0d5dbde7fd7759500734610291052d4108d215096048d49121490884a428431ac21084,
  0x7bffbbf7fdf7b74d33bcedacde4ffc2243983484a308c8120c6129c81118c6390422042501c22008c039c270,
  0x3fffff7dfe7de37f5db7eddf52e95785aa48d231b144214c5425a239d0e409a6619270a9050a0ed1284b500e,
  0x1fbfff7bfec79add7d296f39da648eb419c53a944101ca010403210a3010a200847104a1204c1104c4304822,
  0xf5ffffd5b7f7ffdafd37b91d85fab9e57b5a1095046842c234050240d43508211046b1250012d4248941108,
  0x3eea77ffffafebf9f3f92db99ec2842d225a9210ad635810302908000610a10950c420080b00c604000a12c,
  0x37dd5bffdfce9ff5d98ef1dfe4f11e329d4630047004832142220c4118045394a40042211c60018e0380240,
  0x1fffff607ffffab7af7ddf8f9f4f734e87bc043310b194ea090a61390c485a71252e02dce20c6071ca81142]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[95, 83, 67, 60, 51, 106, 48, 50, 49, 41, 61, 47, 34, 57, 49, 77, 26, 40, 19, 25, 63]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (365-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (365-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 366 378 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 366≤ n) (hi : n≤378)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I366

namespace I379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x3fffffffffff7fffff6feffb7ff7dfe9f9f5ddbcf94c66972f7b1e44a4a5404c02a5a4685056110c00024615ac0a088,
  0x1fffffffefbffeb3f7efff49f9dfeeef9676173deb4bd631a0ab58969485290240040c4a10c084802a4a14008960188,
  0xfdfffffff7ffb7ffd719df7fbfebf97f3bfed55ece57b59239d6619420390e41940410c6138487014c21886111c850,
  0x7ffdfffbffffffebffeb7ddbe6bf77eb7bdef8db72dc172de0089e5739ca4a4432308328c8e2002a110a238c061b46,
  0x3fffffffffeffdff7ff7d7f7fc67baf997beef51e90bccf28dea7388c7100c6310c22908028cc519805088e4384460,
  0x1feffffefffff57bfffcefaacf7b8796f86af3a4b5e4714a361429605a4000210108c084084208c0340d280a829004,
  0xffffffffff7fffb7efbffb7f95f57bd3ff29f3ed5adcb0d52e1a80b101494150b1056a185490ac615a02b10148088,
  0x7fffefffffeffbffd75effbced6fe9d67b8ab394ce31c4729464218c2108201802109485288c0104a231400380802,
  0x3fffefdffffdffffdff7adfdff8f676fe37b5a609de77a9ad539e4285a0291c31254f71028194886ac654112050c0,
  0x1ffbffff9fffffbefffeb77defef0cb9d65ce28ee59caf6144e4380a620805384253008321c602984209021298c10,
  0xffffffffff7f7f7fdf7fed3bd3f7b435db63d731c9039fa41525211014a1a16a02c03185205090818d481084a02c,
  0x7fffffffffffeb367fbfbf2753bb7de9efe35253ac09329aa00d295084000020008005a46a521431844848522588,
  0x3ffffffbef7fffff57ef37dcbf2dd7eed77b53ce93140551ce30142329004000c4088c7180231948038cc6100870,
  0x1dffbfffffde5ffdffb7fe9fb9ef47fe2d98ec59dab221cf08c45728821a48961ce27a104031a1100e4229c12258,
  0xfff7ff7ffeffef7f9fbf7fdff2ffc73daf515261994b111c0600c463980531c8428063100c53906120c6339c400,
  0x77fff7fdffff77eb6f7fdfacbf73f5d1dcaf4b4c64a1ec4a4a0410802350a2a125205a42110c0a5286240529008,
  0x3fbfdcffffbffdbfeff0dcfdd53f2edda72caf5248f3844042568100095284310c6940923480224a94050043004]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[95, 76, 91, 102, 91, 55, 82, 53, 94, 66, 63, 49, 53, 77, 60, 49, 37]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (378-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (378-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 379 391 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 379≤ n) (hi : n≤391)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I379

namespace I392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def masks : Array ℕ := #[0x7ffffffffffffdfef5ffffffff7ef3e5bf6e7f1fdbdb07a418c7789af1946f304e330c8710cc1094222046408007114612,
  0x3fffffffffffff7dfffdbffffffeff6eef7b7ffb3dddfed6739d0d7986c7890d224e55b0c94054a698ad4b0c3729ca504c,
  0x1fffffffffffff6fefb9ff39ffe7fdefbf0efbfc8d1ecf738ca5a14c69d4603184530026208e238422200860902100c850,
  0xffffffffffffffffffd9b7db7e7fddb76dbe15f7af6e5ef365c1721293b585681ac610244b0ac4142103488495a068100,
  0x7fffffffffffffffffffffeaf4ddf4ff69bcf6a5fb7dd94696acef129635ad4962c20521295a463401620a84048921020,
  0x3ffffffffff7fff5fdfffbfdff9c7f9ebce6ef7e6e3be71b9ec3950333c0708c8630c251008021c61300a019820010632,
  0x1ffffffff7ffff7ffffbfff7fdfffa7cebcdfb7f9a7b8d8c3bd6f6b46d7a8ee301e94800c6958372089508cb710ce2804,
  0xfffffffffffffdffdffdf7dfffdfdf73bf6714377dcb639527b8c7511c67314f110c230102610007104c109001314022,
  0x7ffffffffffffdfdffceff7bf5efde7ef4be2d7971acad5b50d7856c624252b0ad01028214010800c490a00008901080,
  0x3ffffffffffffffbdffbf3f75dfaffd5d5bec9da67f53969d85aa634215214a58d00504620044a0886852c2050422528,
  0x1ffffdbffffffffffdffffe677b6f3ffd5f9fe62b90ef3b88c089e4190030948831c0238c603086130cc1214c3210210,
  0xfffffffffffffdfffbffffffbeffd2ffddfe7fd1d52d491f8cd7144b3bd6b2994541885089e33b54b32cc4484093358]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floors : Array ℕ := #[116, 148, 89, 107, 110, 90, 131, 90, 69, 84, 74, 127]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def B (g : ℕ) := masks.getD (391-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private def floor (g : ℕ) := floors.getD (391-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem checked : H2IntervalSweep.check 392 400 collisionMask B floor=true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem certified {n : ℕ} [NeZero n] (lo : 392≤ n) (hi : n≤400)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  H2IntervalSweep.replay (by decide) lo hi (by decide) mask_exact B floor checked p turn
end I392

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem interval {n : ℕ} [NeZero n] (lo : 251≤ n) (hi : n≤400)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  by_cases cut318 : n≤318
  ·
    by_cases cut277 : n≤277
    ·
      by_cases cut259 : n≤259
      ·
        exact I251.certified (by omega) (by omega) p turn
      ·
        by_cases cut268 : n≤268
        ·
          exact I260.certified (by omega) (by omega) p turn
        ·
          exact I269.certified (by omega) (by omega) p turn
    ·
      by_cases cut297 : n≤297
      ·
        by_cases cut287 : n≤287
        ·
          exact I278.certified (by omega) (by omega) p turn
        ·
          exact I288.certified (by omega) (by omega) p turn
      ·
        by_cases cut307 : n≤307
        ·
          exact I298.certified (by omega) (by omega) p turn
        ·
          exact I308.certified (by omega) (by omega) p turn
  ·
    by_cases cut353 : n≤353
    ·
      by_cases cut329 : n≤329
      ·
        exact I319.certified (by omega) (by omega) p turn
      ·
        by_cases cut341 : n≤341
        ·
          exact I330.certified (by omega) (by omega) p turn
        ·
          exact I342.certified (by omega) (by omega) p turn
    ·
      by_cases cut378 : n≤378
      ·
        by_cases cut365 : n≤365
        ·
          exact I354.certified (by omega) (by omega) p turn
        ·
          exact I366.certified (by omega) (by omega) p turn
      ·
        by_cases cut391 : n≤391
        ·
          exact I379.certified (by omega) (by omega) p turn
        ·
          exact I392.certified (by omega) (by omega) p turn

end H2Range251To400
end

noncomputable section
/- Finite incidence argument for the half-turn problem.
   Geometry is an explicit input: this file does not assert the four-gain conjecture. -/
namespace H2Counting

open Finset

variable {X A C : Type*} [LinearOrder A] [DecidableEq C]

def pairs (a : Finset A) := (a ×ˢ a).filter (fun p => p.1 < p.2)

def ties (a : Finset A) (f : A → C) :=
  (pairs a).filter (fun p => f p.1 = f p.2)

theorem distinct_plus_ties (a : Finset A) (f : A → C) :
    a.card ≤ (a.image f).card + (ties a f).card := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert x a hx ih =>
    have mono : ties a f ⊆ ties (insert x a) f := by
      intro p h
      simp only [ties, pairs, mem_filter, mem_product, mem_insert] at *
      exact ⟨⟨⟨Or.inr h.1.1.1, Or.inr h.1.1.2⟩, h.1.2⟩, h.2⟩
    rw [card_insert_of_notMem hx, image_insert]
    by_cases ex : f x ∈ a.image f
    · rw [insert_eq_of_mem ex]
      obtain ⟨y, hy, eq⟩ := mem_image.mp ex
      have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
      have strict : ties a f ⊂ ties (insert x a) f := by
        refine ⟨mono, ?_⟩
        intro sub
        rcases lt_or_gt_of_ne hxy with lt | gt
        · have h := sub (show (x,y) ∈ ties (insert x a) f by simp [ties, pairs, lt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
        · have h := sub (show (y,x) ∈ ties (insert x a) f by simp [ties, pairs, gt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2
      have := card_lt_card strict
      omega
    · rw [card_insert_of_notMem ex]
      have := card_le_card mono
      omega

private theorem count_by_columns {Y : Type*} (s : Finset X) (t : Finset Y)
    (p : X → Y → Prop) [DecidableRel' : ∀ x y, Decidable (p x y)]
    (b : ℕ) (cap : ∀ y ∈ t, (s.filter (fun x => p x y)).card ≤ b) :
    ∑ x ∈ s, (t.filter (p x)).card ≤ t.card * b := by
  calc
    _ = ∑ x ∈ s, ∑ y ∈ t, if p x y then 1 else 0 := by simp
    _ = ∑ y ∈ t, (s.filter (fun x => p x y)).card := by rw [sum_comm]; simp
    _ ≤ ∑ _y ∈ t, b := sum_le_sum cap
    _ = _ := by simp

/-- At a candidate cell x, f x gives the color of each anchor.
    A fixed anchor sees any one old color at most B times. A fixed pair
    of anchors ties at most L times. The budget forces four fresh colors. -/
theorem exists_four (s : Finset X) (a : Finset A) (old : Finset C)
    (f : X → A → C) (B L : ℕ)
    (circle : ∀ i ∈ a, ∀ c ∈ old, (s.filter (fun x => f x i = c)).card ≤ B)
    (line : ∀ p ∈ pairs a, (s.filter (fun x => f x p.1 = f x p.2)).card ≤ L)
    (budget : 3 * s.card + a.card * (old.card * B) + a.card.choose 2 * L < a.card * s.card) :
    ∃ x ∈ s, 4 ≤ (a.image (f x) \ old).card := by
  have oldCap (i : A) (hi : i ∈ a) :
      (s.filter (fun x => f x i ∈ old)).card ≤ old.card * B := by
    rw [← sum_card_fiberwise_eq_card_filter s old (fun x => f x i)]
    exact (sum_le_sum (circle i hi)).trans (by simp)
  have totalOld := count_by_columns s a (fun x i => f x i ∈ old) (old.card * B) oldCap
  have totalTies : ∑ x ∈ s, (ties a (f x)).card ≤ a.card.choose 2 * L := by
    have h := count_by_columns s (pairs a) (fun x p => f x p.1 = f x p.2) L line
    rw [show (pairs a).card = a.card.choose 2 from card_product_filter_lt] at h
    exact h
  by_contra! bad
  have one (x : X) (hx : x ∈ s) :
      a.card ≤ 3 + (a.filter (fun i => f x i ∈ old)).card + (ties a (f x)).card := by
    have hsub : a.image (f x) ∩ old ⊆ (a.filter (fun i => f x i ∈ old)).image (f x) := by
      intro c hc
      obtain ⟨hmem, hold⟩ := mem_inter.mp hc
      obtain ⟨i, hi, eq⟩ := mem_image.mp hmem
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, eq.symm ▸ hold⟩, eq⟩
    have hm := (card_le_card hsub).trans card_image_le
    have he := card_sdiff_add_card_inter (a.image (f x)) old
    have hd := distinct_plus_ties a (f x)
    have hb := bad x hx
    omega
  have tot := sum_le_sum one
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    Nat.mul_comm s.card a.card, Nat.mul_comm s.card 3] at tot
  omega

end H2Counting
end

noncomputable section
namespace H2Bridge

open Finset H2Counting

def colors {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2)

def view {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (i : Fin n) : ℤ :=
  ((p.1 : ℤ) - i)^2 + ((σ p.2 : ℤ) - σ i)^2

/-- Two different anchors can tie at most once in each candidate row. -/
theorem bisector_unique {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y z i j : Fin n}
    (hne : i ≠ j) (h : view σ (x,y) i = view σ (x,y) j)
    (h' : view σ (x,z) i = view σ (x,z) j) : y = z := by
  dsimp only [view] at h h'
  have eq : ((σ y : ℤ) - σ z) * ((σ i : ℤ) - σ j) = 0 := by
    nlinarith only [h, h']
  rcases mul_eq_zero.mp eq with e | e
  · apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)
  · apply False.elim
    apply hne
    apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)

theorem bisector_bound {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Finset (Fin n × Fin n)) {i j : Fin n} (hne : i ≠ j) :
    (s.filter (fun p => view σ p i = view σ p j)).card ≤ (s.image Prod.fst).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact mem_image_of_mem _ (mem_filter.mp hp).1
  · rintro ⟨x,y⟩ hp ⟨x',z⟩ hq he
    change x = x' at he
    subst x'
    exact Prod.ext rfl (bisector_unique σ hne (mem_filter.mp hp).2 (mem_filter.mp hq).2)

/-- The hypotheses still to be instantiated by the geometry. A cell (x,σ y)
    is encoded by (x,y). Only old colors seen from the candidate cells matter. -/
def certificate {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (s : Finset (Fin n × Fin n)) (a : Finset (Fin n)) (old : Finset ℤ) (B L : ℕ),
    (∀ p ∈ s, p.1 ≠ p.2 ∧
      (∀ i : Fin n, (i = p.1 ∨ i = p.2) → ¬ (i.rev = p.1 ∨ i.rev = p.2))) ∧
    (∀ p ∈ s, ∀ i ∈ a, i ≠ p.1 ∧ i ≠ p.2) ∧
    (∀ p ∈ s, ∀ i ∈ a, view σ p i ∈ colors σ → view σ p i ∈ old) ∧
    (∀ i ∈ a, ∀ c ∈ old, (s.filter (fun p => view σ p i = c)).card ≤ B) ∧
    (s.image Prod.fst).card ≤ L ∧
    3 * s.card + a.card * (old.card * B) + a.card.choose 2 * L < a.card * s.card

theorem visible {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y i : Fin n)
    (hx : i ≠ x) (hy : i ≠ y) :
    view σ (x,y) i ∈ colors (σ * Equiv.swap x y) := by
  have e : (σ * Equiv.swap x y) i = σ i := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
  have ex : (σ * Equiv.swap x y) x = σ y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  apply mem_image.mpr
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨(i,x), by simp [h], ?_⟩
    dsimp only [view]
    rw [e, ex]
    ring
  · refine ⟨(x,i), by simp [h], ?_⟩
    dsimp only [view]
    rw [ex, e]

theorem certified_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : certificate σ) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  obtain ⟨s, a, old, B, L, good, fixed, cover, circle, line, budget⟩ := h
  have tiesCap (ij : Fin n × Fin n) (hij : ij ∈ pairs a) :
      (s.filter (fun p => view σ p ij.1 = view σ p ij.2)).card ≤ L :=
    (bisector_bound σ s (mem_filter.mp hij).2.ne).trans line
  obtain ⟨⟨x,y⟩, hv, gain⟩ := exists_four s a old (view σ) B L circle tiesCap budget
  refine ⟨x, y, (good _ hv).1, (good _ hv).2, gain.trans (card_le_card ?_)⟩
  intro c hc
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
  obtain ⟨hx, hy⟩ := fixed _ hv i hi
  exact mem_sdiff.mpr ⟨visible σ x y i hx hy, fun hold => hn (cover _ hv i hi hold)⟩

/-- This is an implication, not an unconditional proof of the target. -/
theorem to_submitted_step
    (geometry : ∀ n : ℕ, 6 ≤ n → ∀ σ : Equiv.Perm (Fin n),
      Fin.revPerm * σ * Fin.revPerm = σ → certificate σ) :
    OMA.R_oeis_a320574_R1_H2_R1.H2 := by
  intro n hn σ hσ
  exact certified_swap σ (geometry n hn σ hσ)

end H2Bridge
end

namespace H2SwapTailCore
open Finset

/-- The strong row-exchange property on a specified board. -/
abbrev Swap {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧
    (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
    4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card

/-- A surplus over the row-exchange trials gives four new colors on this board. -/
theorem of_average {n : ℕ} (σ : Equiv.Perm (Fin n))
    (trials : ∃ x : Fin n, ∃ s : Finset (Fin n),
      (∀ y ∈ s, H2LongRows.legal x y) ∧
      3 * s.card < ∑ y ∈ s, (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card) :
    Swap σ := by
  classical
  obtain ⟨x, s, legal, more⟩ := trials
  have hit : ∃ y ∈ s, 4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card := by
    by_contra! fail
    have bounded := sum_le_sum (s := s) (g := fun _ => 3)
      (fun y hy => Nat.le_of_lt_succ (fail y hy))
    simp only [sum_const, smul_eq_mul] at bounded
    omega
  obtain ⟨y, hy, gain⟩ := hit
  exact ⟨x, y, (legal y hy).1, (legal y hy).2, gain⟩


end H2SwapTailCore

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n par lo hi σ turn
  letI : NeZero n := ⟨by omega⟩
  apply H2SwapTailCore.of_average σ
  by_cases h : n ≤ 250
  · exact H2Range201To250.interval lo h σ turn
  exact H2Range251To400.interval (by omega) hi σ turn
