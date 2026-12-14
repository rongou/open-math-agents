import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
namespace H2MidRow
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate

def allowed {n : ℕ} (a : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => j ≠ a ∧ j ≠ a.rev ∧ j ≠ j.rev)

def side {n : ℕ} (left : Bool) (a c : Fin n) (B : Finset ℕ) :=
  (allowed a).filter (fun j => (if left then j< c else c< j) ∧ gap j c∈B)

def floor {n : ℕ} (a c : Fin n) (g : ℕ) (B : Finset ℕ) : ℕ :=
  let C:=2*((n-g+1)/2)
  ((side true a c B).card-C)+((side false a c B).card-C)

private theorem side_old {n : ℕ} (l : Bool) (a c : Fin n) (O : Finset ℕ) :
    (side l a c O).card ≤ O.card := by
  apply card_le_card_of_injOn (fun j => gap j c)
  · exact fun j hj => (mem_filter.mp hj).2.2
  · intro i hi j hj eq
    have h := (mem_filter.mp hi).2.1
    have h' := (mem_filter.mp hj).2.1
    apply Fin.ext
    change gap i c=gap j c at eq
    unfold gap at eq
    cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h h' <;>
      change _ < _ at h h' <;> omega

private theorem subtract_old {n : ℕ} (l : Bool) (a c : Fin n) (B O : Finset ℕ) :
    (side l a c B).card-O.card ≤ (side l a c (B\O)).card := by
  have sub : side l a c B ⊆ side l a c (B\O) ∪ side l a c O := by
    intro j hj
    obtain ⟨ok,dir,b⟩ := mem_filter.mp hj
    by_cases old : gap j c∈O
    · exact mem_union_right _ (mem_filter.mpr ⟨ok,dir,old⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ok,dir,mem_sdiff.mpr ⟨b,old⟩⟩)
  have h:=(card_le_card sub).trans (card_union_le _ _)
  have k:=side_old l a c O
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

theorem trials {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (uniq : ∀ g, Protected g (B g))
    (enough : 3*(allowed (p 0)).card < ∑ g, floor (p 0) (p g) g.val (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let a:=p 0
  let O (g : Fin n):=(B g).filter (fun b => ((g.val^2+b^2:ℕ):ℤ)∈colors p)
  let F (g : Fin n):=B g \ O g
  let J (g : Fin n):=side true a (p g) (F g) ∪ side false a (p g) (F g)
  let G (g : Fin n):=(J g).image p.symm
  let T:=(allowed a).image p.symm
  have gap_bounds (u v : Fin n) (ne : u≠v) : 0< gap u v ∧ gap u v< n := by
    have hv:=v.isLt
    have hu:=u.isLt
    have neq : u.val≠v.val := fun e => ne (Fin.ext e)
    unfold gap; omega
  have cap (g : Fin n) : (O g).card ≤ 2*((n-g.val+1)/2) := by
    apply old_lengths p turn
    intro b hb i j ij e
    have u := gap_bounds i j ij.ne
    have v := gap_bounds (p i) (p j) (p.injective.ne ij.ne)
    exact uniq g b hb _ _ u.1 u.2 v.1 v.2 e
  have reverse (i : Fin n) : p i.rev=(p i).rev := by
    have h:=DFunLike.congr_fun turn i.rev
    change (p i.rev.rev).rev = p i.rev at h
    simpa only [Fin.rev_rev] using h.symm
  have member (g : Fin n) {j : Fin n} (hj : j∈J g) :
      j∈allowed a ∧ gap j (p g)∈F g := by
    rcases mem_union.mp hj with h|h <;>
      exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have facts (g y : Fin n) (hy : y∈G g) : gap (p y) (p g)∈F g := by
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
    simpa only [Equiv.apply_symm_apply] using (member g hj).2
  have count (g : Fin n) : floor a (p g) g.val (B g) ≤ (G g).card := by
    have l:=subtract_old true a (p g) (B g) (O g)
    have r:=subtract_old false a (p g) (B g) (O g)
    have dis : Disjoint (side true a (p g) (F g)) (side false a (p g) (F g)) := by
      apply disjoint_left.mpr
      intro j x y
      exact (show j< p g from (mem_filter.mp x).2.1).not_gt
        (show p g< j from (mem_filter.mp y).2.1)
    have eq : (G g).card=(side true a (p g) (F g)).card+(side false a (p g) (F g)).card := by
      unfold G J
      rw [card_image_of_injective _ p.symm.injective,card_union_of_disjoint dis]
    rw [eq]; dsimp [F,floor]
    have h:=cap g
    omega
  apply interval_trials p 0 univ T G
  · intro g _ y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨j,(member g hj).1,rfl⟩
  · intro y hy
    obtain ⟨j,hj,eq⟩ := mem_image.mp hy
    have py : p y=j := by rw [←eq,Equiv.apply_symm_apply]
    obtain ⟨diff,opp,mid⟩ := (mem_filter.mp hj).2
    apply legal_of_exclusions
    · intro z
      have v:=congrArg Fin.val z
      simp only [Fin.val_rev,Fin.val_zero] at v; omega
    · intro z
      apply mid
      rw [←py,←reverse,z]
    · intro z
      exact diff (by rw [←py,←z])
    · intro z
      apply opp
      rw [←py,z,reverse]
  · intro g _ y hy
    obtain ⟨inB,absent⟩:=mem_sdiff.mp (facts g y hy)
    have b:=legs g _ inB
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at b; omega
    · intro eq; subst y; simp [gap] at b
    · rw [view_zero]
      exact fun old => absent (mem_filter.mpr ⟨inB,old⟩)
  · intro y _ g _ k _ gy ky eq
    have bg:=(mem_sdiff.mp (facts g y gy)).1
    have bk:=(mem_sdiff.mp (facts k y ky)).1
    have gs:=legs g _ bg
    have ks:=legs k _ bk
    rw [view_zero,view_zero] at eq
    have e : k.val^2+gap (p y) (p k)^2=g.val^2+gap (p y) (p g)^2 := by exact_mod_cast eq.symm
    rcases uniq g _ bg k.val _ (by omega) k.isLt ks.1 (by have := k.isLt; omega) e with h|h
    · exact Fin.ext h.1.symm
    · apply Fin.ext; omega
  · have sz : T.card=(allowed a).card := card_image_of_injective _ p.symm.injective
    rw [sz]
    exact enough.trans_le (sum_le_sum (fun g _ => count g))

theorem dual {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (F : Fin n → Fin n → ℕ)
    (U V : Fin n → ℤ) (budget : ℕ)
    (bound : ∀ g, U g+V (p g) ≤ (F g (p g):ℤ)+F g.rev (p g).rev)
    (reserve : 2*(budget:ℤ) < (∑ g,U g)+(∑ c,V c)) :
    budget < ∑ g,F g (p g) := by
  have rev (i : Fin n) : p i.rev=(p i).rev := by
    have h:=DFunLike.congr_fun turn i.rev
    change (p i.rev.rev).rev = p i.rev at h
    simpa only [Fin.rev_rev] using h.symm
  have perm : (∑ g,V (p g))=∑ c,V c := Equiv.sum_comp p V
  have reverse : (∑ g,(F g.rev (p g).rev:ℤ))=∑ g,(F g (p g):ℤ) := by
    simp_rw [←rev]
    exact Equiv.sum_comp Fin.revPerm (fun g => (F g (p g):ℤ))
  have h:=sum_le_sum (s:=univ) (fun g _ => bound g)
  rw [sum_add_distrib,sum_add_distrib,perm,reverse] at h
  have result : (budget:ℤ)<∑ g,(F g (p g):ℤ) := by omega
  have cast (s : Finset (Fin n)) : ((∑ g∈s,F g (p g):ℕ):ℤ)=∑ g∈s,(F g (p g):ℤ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [sum_insert,hi,ih]
  exact Int.ofNat_lt.mp (by rw [cast univ]; exact result)

end H2MidRow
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
namespace H2MidRaw
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate
def raw (n g l r : ℕ) : ℕ := ((l-2*((n-g+1)/2))+(r-2*((n-g+1)/2)))-(1+n%2)
private theorem after_removing (B O : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (B.filter P).card-O.card ≤ ((B\O).filter P).card := by
  have eq : (B\O).filter P = B.filter P \ O := by ext b; simp [and_assoc,and_comm]
  rw [eq]
  have a := card_sdiff_add_card_inter (B.filter P) O
  have b : ((B.filter P) ∩ O).card ≤ O.card := card_le_card inter_subset_right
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

theorem certified {n : ℕ} [NeZero n] (hn : 3 < n)
    (B : Fin n → Finset ℕ)
    (short : ∀ g, ∀ b ∈ B g, 0 < b ∧ b < g.val)
    (unique : ∀ g, Protected g (B g))
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p)
    (surplus : 3*(n-2-n%2) < ∑ g, raw n g.val (leftCount (p g) (B g)) (rightCount (p g) (B g))) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let middle : Fin n := if n%2=0 then 0 else ⟨(n-1)/2,by omega⟩
  let bad : Finset (Fin n) := {0,(0 : Fin n).rev,middle}
  have badcard : bad.card=2+n%2 := by
    have rn : (0:Fin n).rev≠0 := by
      intro e
      have v:=congrArg Fin.val e
      simp only [Fin.val_rev,Fin.val_zero] at v; omega
    by_cases parity : n%2=0
    · simp [bad,middle,parity,rn,Ne.symm rn,Finset.card_insert_of_notMem]
    · have m0 : middle≠0 := by intro e; have v:=congrArg Fin.val e; simp [middle,parity] at v; omega
      have mr : middle≠(0:Fin n).rev := by
        intro e; have v:=congrArg Fin.val e
        simp [middle,parity,Fin.val_rev] at v; omega
      have odd : n%2=1 := by omega
      simp [bad,odd,rn,Ne.symm rn,m0,mr,Ne.symm m0,Ne.symm mr,Finset.card_insert_of_notMem]
  let trials := (univ : Finset (Fin n)) \ bad
  let old (g : Fin n) := (B g).filter (fun b => ((g.val^2+b^2 : ℕ) : ℤ) ∈ colors p)
  let F (g : Fin n) := B g \ old g
  let good (g : Fin n) := ((cols (p g) (F g)).image p.symm) \ bad
  have boundGap (a b : Fin n) (ne : a ≠ b) : 0 < gap a b ∧ gap a b < n := by
    have va := a.isLt
    have vb := b.isLt
    have ev : a.val ≠ b.val := fun e => ne (Fin.ext e)
    unfold gap; omega
  have cap (g : Fin n) : (old g).card ≤ 2*((n-g.val+1)/2) := by
    apply old_lengths p turn
    intro b hb i j ij e
    have u := boundGap i j ij.ne
    have v := boundGap (p i) (p j) (p.injective.ne ij.ne)
    exact unique g b hb _ _ u.1 u.2 v.1 v.2 e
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
      have odd : n%2≠0 := by omega
      simp only [middle,if_neg odd]; omega
  have facts (g y : Fin n) (hy : y ∈ good g) :
      gap (p y) (p g) ∈ F g := by
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_sdiff.mp hy).1
    subst y
    simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hj).2
  have counts (g : Fin n) : raw n g.val (leftCount (p g) (B g)) (rightCount (p g) (B g)) ≤ (good g).card := by
    have L := after_removing (B g) (old g) (fun b => b ≤ (p g).val)
    have R := after_removing (B g) (old g) (fun b => (p g).val+b < n)
    change leftCount (p g) (B g) - (old g).card ≤ leftCount (p g) (F g) at L
    change rightCount (p g) (B g) - (old g).card ≤ rightCount (p g) (F g) at R
    have C := count_columns (p g) (F g) (fun b hb => (short g b (mem_sdiff.mp hb).1).1)
    have imageSize := card_image_of_injective (cols (p g) (F g)) p.symm.injective
    have d := card_sdiff_add_card_inter ((cols (p g) (F g)).image p.symm) bad
    have exclude : 0∉(cols (p g) (F g)).image p.symm := by
      intro h
      obtain ⟨j,hj,hj0⟩:=mem_image.mp h
      have j0 : j=p 0 := by simpa using congrArg p hj0
      subst j
      have mem:=(mem_filter.mp hj).2
      obtain ⟨hb,notOld⟩:=mem_sdiff.mp mem
      have bg:=short g _ hb
      have distinct : (0:Fin n)< g := by
        change (0:ℕ)< g.val; omega
      have appears : ((g.val^2+gap (p 0) (p g)^2:ℕ):ℤ)∈colors p := by
        rw [←view_zero]
        exact mem_image.mpr ⟨(0,g),mem_filter.mpr ⟨mem_univ _,distinct⟩,rfl⟩
      exact notOld (mem_filter.mpr ⟨hb,appears⟩)
    have sub : ((cols (p g) (F g)).image p.symm) ∩ bad ⊆ bad.erase 0 := by
      intro y hy
      exact mem_erase.mpr ⟨fun eq => exclude (eq ▸ (mem_inter.mp hy).1),(mem_inter.mp hy).2⟩
    have sz := card_le_card sub
    rw [card_erase_of_mem (show (0:Fin n)∈bad by simp [bad]),badcard] at sz
    have o:=cap g
    change raw n g.val (leftCount (p g) (B g)) (rightCount (p g) (B g)) ≤
      (((cols (p g) (F g)).image p.symm) \ bad).card
    unfold raw
    omega
  apply interval_trials p 0 univ trials good
  · intro g _ y hy
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
  · exact legalTrials
  · intro g hg y hy
    obtain ⟨hb,absent⟩ := mem_sdiff.mp (facts g y hy)
    have small := short g _ hb
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at small
    · intro eq; subst y; simp [gap] at small
    · rw [view_zero]
      exact fun present => absent (mem_filter.mpr ⟨hb,present⟩)
  · intro y _ g hg t ht gy ty e
    have gb := (mem_sdiff.mp (facts g y gy)).1
    have tb := (mem_sdiff.mp (facts t y ty)).1
    have gs := short g _ gb
    have ts := short t _ tb
    rw [view_zero,view_zero] at e
    have eq : t.val^2 + gap (p y) (p t)^2 = g.val^2 + gap (p y) (p g)^2 := by
      exact_mod_cast e.symm
    rcases unique g _ gb t.val _ (by omega) t.isLt ts.1 (by have := t.isLt; omega) eq with h | h
    · exact Fin.ext h.1.symm
    · omega
  · have tc : trials.card=n-2-n%2 := by
      have h:=Finset.card_sdiff_add_card_inter (univ:Finset (Fin n)) bad
      simp only [univ_inter,card_univ,Fintype.card_fin] at h
      change ((univ:Finset (Fin n)) \ bad).card=_
      omega
    rw [tc]
    exact surplus.trans_le (sum_le_sum (fun g _ => counts g))

end H2MidRaw
end

noncomputable section
namespace H2MidPackReplay
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2IntervalReplay

def bits (a : Array Nat) (g : ℕ) := ((a.getD 0 0) >>> (128*g)) % (1 <<< 128)
def pref (n : ℕ) (a : Array Nat) (g k : ℕ) := ((a.getD 0 0) >>> (7*(g*n+k))) % 128
def val (a : Array Int) (k : ℕ) := a.getD k 0
def rcost (n : ℕ) (P : Array Nat) (g c : ℕ) :=
  H2MidRaw.raw n g (pref n P g c) (pref n P g (n-1-c))

theorem replay {n M : ℕ} [NeZero n] (hn : 3< n)
    (masks pre : Array Nat) (u v : Array Int)
    (collision : (scan (n-1)).collisions=M)
    (legs : ∀ g b : Fin n, bit (bits masks g.val) b.val=true →
      0< b.val ∧ b.val< g.val ∧ M.testBit (g.val^2+b.val^2)=false)
    (p0 : ∀ g : Fin n, pref n pre g.val 0=(bit (bits masks g.val) 0).toNat)
    (next : ∀ g k : Fin n, 0< k.val → pref n pre g.val k.val=
      pref n pre g.val (k.val-1)+(bit (bits masks g.val) k.val).toNat)
    (bd : ∀ g c : Fin n, (g=g.rev ↔ c=c.rev) →
      val u g.val+val v c.val ≤ (rcost n pre g.val c.val:ℤ)+rcost n pre g.rev.val c.rev.val)
    (sum : 2*((3*(n-2-n%2):ℕ):ℤ) <
      (∑ g : Fin n,val u g.val)+(∑ c : Fin n,val v c.val))
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  let B (g : Fin n):=lengths n (bits masks g.val)
  have checks (g : Fin n) (b : ℕ) (hb : b∈B g) :
      0< b ∧ b< g.val ∧ M.testBit (g.val^2+b^2)=false := by
    obtain ⟨inside,on⟩:=mem_filter.mp hb
    exact legs g ⟨b,mem_range.mp inside⟩ on
  have cprefix (g : Fin n) (k : ℕ) (hk : k< n) :
      prefixCount (bits masks g.val) (k+1)=pref n pre g.val k := by
    induction k with
    | zero => simpa [prefixCount] using (p0 g).symm
    | succ t ih =>
      have eq:=next g ⟨t+1,hk⟩ (by simp)
      simpa only [Nat.add_one_sub_one,←ih (by omega),prefixCount] using eq.symm
  have roweq (g c : Fin n) : H2MidRaw.raw n g.val (leftCount c (B g)) (rightCount c (B g)) =
      rcost n pre g.val c.val := by
    have r : (B g).filter (fun b => c.val+b< n)=(B g).filter (fun b=> b≤ n-1-c.val) := by
      ext b
      have h:=c.isLt
      simp only [mem_filter]
      constructor <;> rintro ⟨hb,k⟩ <;> exact ⟨hb,by omega⟩
    unfold rcost leftCount rightCount
    rw [r,show B g=lengths n (bits masks g.val) from rfl,
      lengths_le_card _ c.isLt,lengths_le_card _ (show n-1-c.val< n by omega),
      cprefix g _ c.isLt,cprefix g _ (by omega)]
  have unique : ∀ g, Protected g (B g) := by
    intro g b hb a c ap an cp cn eq
    obtain ⟨bp,bg,clean⟩:=checks g b hb
    exact clean_unique bp bg g.isLt ap an cp cn eq (by rwa [collision])
  apply H2MidRaw.certified hn B (fun g b hb => ⟨(checks g b hb).1,(checks g b hb).2.1⟩) unique p turn
  simp_rw [roweq]
  apply H2MidRow.dual p turn (fun g c => rcost n pre g.val c.val)
    (fun g=> val u g.val) (fun c=> val v c.val) _ _ sum
  intro g
  have comm:=DFunLike.congr_fun turn g.rev
  change (p g.rev.rev).rev=p g.rev at comm
  rw [Fin.rev_rev] at comm
  apply bd g (p g)
  rw [comm]
  exact ⟨congrArg p,fun h => p.injective h⟩

end H2MidPackReplay
end

noncomputable section
namespace H2MidPackFast
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay H2MidPackReplay

def every (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f
def legOK (n M : ℕ) (a : Array ℕ) : Bool :=
  every n fun g => every n fun b => !(bit (bits a g) b) ||
    (decide (0< b ∧ b< g) && !(M.testBit (g^2+b^2)))
def prefixOK (n : ℕ) (a p : Array ℕ) : Bool :=
  every n fun g => every n fun k =>
    pref n p g k == (if k=0 then 0 else pref n p g (k-1))+(bit (bits a g) k).toNat
def dualOK (n : ℕ) (pre : Array ℕ) (u v : Array ℤ) : Bool :=
  every n fun g => every n fun c =>
    if (2*g==n-1) != (2*c==n-1) then true else
      decide (val u g+val v c ≤ (rcost n pre g c:ℤ)+rcost n pre (n-1-g) (n-1-c))
def total (n : ℕ) (u : Array ℤ) := ((List.range n).map (val u)).sum

private theorem at_index {n : ℕ} {f : ℕ → Bool} (h : every n f=true) (i : Fin n) :
    f i.val=true := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

private theorem range_total (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum=∑ i∈range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,sum_range_succ,ih]

private theorem total_fin (n : ℕ) (a : Array ℤ) :
    total n a=∑ i : Fin n,val a i.val := by
  unfold total
  rw [range_total]
  symm
  apply sum_bij (fun i _ => i.val)
  · intro i _; exact mem_range.mpr i.isLt
  · intro i _ j _ eq; exact Fin.ext eq
  · intro k hk; exact ⟨⟨k,mem_range.mp hk⟩,mem_univ _,rfl⟩
  · intro i _; rfl

theorem replay {n M : ℕ} [NeZero n] (hn : 3< n) (a pre : Array ℕ) (u v : Array ℤ)
    (collision : (scan (n-1)).collisions=M) (lc : legOK n M a)
    (pc : prefixOK n a pre) (dc : dualOK n pre u v)
    (surplus : 2*((3*(n-2-n%2):ℕ):ℤ)< total n u+total n v)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  apply H2MidPackReplay.replay hn a pre u v collision _ _ _ _ _ p turn
  · intro g b on
    have h:=at_index (at_index lc g) b
    simpa only [on,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
      Bool.not_eq_true',and_assoc] using h
  · intro g
    have h:=at_index (at_index pc g) (0:Fin n)
    simpa using h
  · intro g k hk
    have h:=at_index (at_index pc g) k
    simpa [Nat.ne_of_gt hk] using h
  · intro g c compat
    have natural (s : Fin n) : s=s.rev ↔ 2*s.val=n-1 := by
      have h:=s.isLt
      rw [Fin.ext_iff,Fin.val_rev]
      omega
    rw [natural,natural] at compat
    have same : (2*g.val==n-1)=(2*c.val==n-1) := by
      by_cases h : 2*g.val=n-1
      · simp [h,compat.mp h]
      · have hc : 2*c.val≠n-1 := fun e => h (compat.mpr e)
        simp [h,hc]
    have h:=at_index (at_index dc g) c
    simp only [same,bne_self_eq_false,Bool.false_eq_true,if_false,decide_eq_true_eq] at h
    simpa only [Fin.val_rev,show n-(g.val+1)=n-1-g.val by omega,
      show n-(c.val+1)=n-1-c.val by omega] using h
  · simpa only [←total_fin] using surplus

end H2MidPackFast
end

noncomputable section
namespace H2MidPinned
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate

theorem comm {n : ℕ} {p : Equiv.Perm (Fin n)} (turn : Fin.revPerm*p*Fin.revPerm=p) (i : Fin n) :
    p i.rev=(p i).rev := by
  have h:=DFunLike.congr_fun turn i.rev
  change (p i.rev.rev).rev=p i.rev at h
  simpa only [Fin.rev_rev] using h.symm

private theorem turns {n : ℕ} (p : Fin n → Fin n) (h : ∀ i, p i.rev = (p i).rev)
    (i j : Fin n) (eq : i.val + j.val + 1 = n) : (p i).val + (p j).val + 1 = n := by
  have same : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
  rw [same,h,Fin.val_rev]
  have := (p i).isLt
  omega

theorem pinned_cap {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (g : Fin n) (B : Finset ℕ) (prot : Protected g B) :
    ((B.erase (gap (p 0) (p g))).filter (fun b => ((g.val^2+b^2 : ℕ):ℤ)∈colors p)).card
       ≤ 2*((n-g.val+1)/2)-1 := by
  classical
  let rows (f : Fin n → Fin n) := (univ : Finset (Fin (n-g.val))).image (H1LongRows.colLeg f g.val)
  let T:= rows p ∪ rows p.symm
  let b0:=gap (p 0) (p g)
  have sym (i : Fin n) : p.symm i.rev=(p.symm i).rev := by
    apply p.injective
    rw [p.apply_symm_apply,comm turn,p.apply_symm_apply]
  have h1:=H1LongRows.halfturn_row_capacity (g:=g.val) p (turns p (comm turn))
  have h2:=H1LongRows.halfturn_row_capacity (g:=g.val) p.symm (turns p.symm sym)
  change (rows p).card ≤ _ at h1
  change (rows p.symm).card ≤ _ at h2
  have cap : T.card≤2*((n-g.val+1)/2) := by
    have h:=card_union_le (rows p) (rows p.symm)
    change (rows p ∪ rows p.symm).card≤ _
    omega
  have found : b0∈T := mem_union_left _ (H1LongRows.in_row_image p 0 g (by simp [H1Exceptional.gap]))
  have positive (u v : Fin n) (d : u≠v) : 0< gap u v ∧ gap u v< n := by
    have h:=u.isLt; have h':=v.isLt
    have k : u.val≠v.val := fun e=> d (Fin.ext e)
    unfold gap; omega
  have sub : (B.erase b0).filter (fun b => ((g.val^2+b^2 : ℕ):ℤ)∈colors p) ⊆ T.erase b0 := by
    intro b hb
    obtain ⟨er,old⟩:=mem_filter.mp hb
    obtain ⟨ne,inB⟩:=mem_erase.mp er
    apply mem_erase.mpr ⟨ne,?_⟩
    obtain ⟨⟨i,j⟩,edge,eq⟩:=mem_image.mp old
    have ij:=(mem_filter.mp edge).2
    rw [label_eq] at eq
    have e : gap i j^2+gap (p i) (p j)^2=g.val^2+b^2 := by exact_mod_cast eq
    have z:=positive i j ij.ne; have w:=positive (p i) (p j) (p.injective.ne ij.ne)
    rcases prot b inB _ _ z.1 z.2 w.1 w.2 e with ⟨x,y⟩|⟨x,y⟩
    · exact mem_union_left _ (y ▸ H1LongRows.in_row_image p i j x)
    · apply mem_union_right; rw [←x]
      have v:=H1LongRows.in_row_image p.symm (p i) (p j) y
      change H1Exceptional.gap i j∈(univ : Finset (Fin (n-g.val))).image (H1LongRows.colLeg p.symm g.val)
      simpa only [Equiv.symm_apply_apply] using v
  have h:=card_le_card sub
  rw [card_erase_of_mem found] at h
  exact h.trans (Nat.sub_le_sub_right cap 1)

end H2MidPinned
end

noncomputable section
namespace H2MidCond
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate
def raw (n g l r z m : ℕ) : ℕ := ((l-(2*((n-g+1)/2)-1))+(r-(2*((n-g+1)/2)-1)))-(z+m)

def middle {n : ℕ} [NeZero n] : Fin n := if n%2=0 then 0 else ⟨(n-1)/2,by have := NeZero.pos n; omega⟩

def hit (B : Finset ℕ) (b : ℕ) : ℕ := if b∈B then 1 else 0

private theorem after_removing (B O : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (B.filter P).card-O.card ≤ ((B\O).filter P).card := by
  have eq : (B\O).filter P = B.filter P \ O := by ext b; simp [and_assoc,and_comm]
  rw [eq]
  have a := card_sdiff_add_card_inter (B.filter P) O
  have b : ((B.filter P) ∩ O).card ≤ O.card := card_le_card inter_subset_right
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

theorem certified {n : ℕ} [NeZero n] (hn : 3 < n)
    (B : Fin n → Finset ℕ)
    (short : ∀ g, ∀ b ∈ B g, 0 < b ∧ b < g.val)
    (unique : ∀ g, Protected g (B g))
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p)
    (cap : ∀ g, ((B g).filter (fun b => ((g.val^2+b^2 : ℕ):ℤ)∈colors p)).card ≤ 2*((n-g.val+1)/2)-1)
    (surplus : 3*(n-2-n%2) < ∑ g, raw n g.val (leftCount (p g) (B g)) (rightCount (p g) (B g))
      (hit (B g) (gap (p (0:Fin n).rev) (p g))) ((n%2)*hit (B g) (gap (p middle) (p g)))) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let bad : Finset (Fin n) := {0,(0 : Fin n).rev,middle}
  have badcard : bad.card=2+n%2 := by
    have rn : (0:Fin n).rev≠0 := by
      intro e
      have v:=congrArg Fin.val e
      simp only [Fin.val_rev,Fin.val_zero] at v; omega
    by_cases parity : n%2=0
    · simp [bad,middle,parity,rn,Ne.symm rn,Finset.card_insert_of_notMem]
    · have m0 : middle≠(0:Fin n) := by intro e; have v:=congrArg Fin.val e; simp [middle,parity] at v; omega
      have mr : middle≠(0:Fin n).rev := by
        intro e; have v:=congrArg Fin.val e
        simp [middle,parity,Fin.val_rev] at v; omega
      have odd : n%2=1 := by omega
      simp [bad,odd,rn,Ne.symm rn,m0,mr,Ne.symm m0,Ne.symm mr,Finset.card_insert_of_notMem]
  let trials := (univ : Finset (Fin n)) \ bad
  let old (g : Fin n) := (B g).filter (fun b => ((g.val^2+b^2 : ℕ) : ℤ) ∈ colors p)
  let F (g : Fin n) := B g \ old g
  let good (g : Fin n) := ((cols (p g) (F g)).image p.symm) \ bad
  have boundGap (a b : Fin n) (ne : a ≠ b) : 0 < gap a b ∧ gap a b < n := by
    have va := a.isLt
    have vb := b.isLt
    have ev : a.val ≠ b.val := fun e => ne (Fin.ext e)
    unfold gap; omega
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
      have odd : n%2≠0 := by omega
      simp only [middle,if_neg odd]; omega
  have facts (g y : Fin n) (hy : y ∈ good g) :
      gap (p y) (p g) ∈ F g := by
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_sdiff.mp hy).1
    subst y
    simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hj).2
  have counts (g : Fin n) : raw n g.val (leftCount (p g) (B g)) (rightCount (p g) (B g))
      (hit (B g) (gap (p (0:Fin n).rev) (p g))) ((n%2)*hit (B g) (gap (p middle) (p g))) ≤ (good g).card := by
    have L := after_removing (B g) (old g) (fun b => b ≤ (p g).val)
    have R := after_removing (B g) (old g) (fun b => (p g).val+b < n)
    change leftCount (p g) (B g) - (old g).card ≤ leftCount (p g) (F g) at L
    change rightCount (p g) (B g) - (old g).card ≤ rightCount (p g) (F g) at R
    have C := count_columns (p g) (F g) (fun b hb => (short g b (mem_sdiff.mp hb).1).1)
    have imageSize := card_image_of_injective (cols (p g) (F g)) p.symm.injective
    have d := card_sdiff_add_card_inter ((cols (p g) (F g)).image p.symm) bad
    have exclude : 0∉(cols (p g) (F g)).image p.symm := by
      intro h
      obtain ⟨j,hj,hj0⟩:=mem_image.mp h
      have j0 : j=p 0 := by simpa using congrArg p hj0
      subst j
      have mem:=(mem_filter.mp hj).2
      obtain ⟨hb,notOld⟩:=mem_sdiff.mp mem
      have bg:=short g _ hb
      have distinct : (0:Fin n)< g := by
        change (0:ℕ)< g.val; omega
      have appears : ((g.val^2+gap (p 0) (p g)^2:ℕ):ℤ)∈colors p := by
        rw [←view_zero]
        exact mem_image.mpr ⟨(0,g),mem_filter.mpr ⟨mem_univ _,distinct⟩,rfl⟩
      exact notOld (mem_filter.mpr ⟨hb,appears⟩)
    let X:=(cols (p g) (F g)).image p.symm
    let r:=(0:Fin n).rev
    let R:Finset (Fin n):=if gap (p r) (p g)∈B g then {r} else ∅
    let M:Finset (Fin n):=if n%2≠0 ∧ gap (p middle) (p g)∈B g then {middle} else ∅
    have seen (y : Fin n) (hy : y∈X) : gap (p y) (p g)∈B g := by
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
      simpa only [Equiv.apply_symm_apply] using (mem_sdiff.mp (mem_filter.mp hj).2).1
    have sub : X∩bad ⊆ R∪M := by
      intro y hy
      obtain ⟨obs,banned⟩:=mem_inter.mp hy
      rcases (by simpa only [bad,mem_insert,mem_singleton] using banned : y=0 ∨ y=r ∨ y=middle) with e|e|e
      · subst y; exact False.elim (exclude obs)
      · subst y; exact mem_union_left _ (by simp [R,seen _ obs])
      · subst y
        have odd : n%2≠0 := by
          intro even
          have z : (middle:Fin n)=0 := by simp [middle,even]
          exact exclude (z ▸ obs)
        exact mem_union_right _ (by simp [M,odd,seen _ obs])
    have sr : R.card=hit (B g) (gap (p r) (p g)) := by by_cases b : gap (p r) (p g)∈B g <;> simp [R,hit,b]
    have sm : M.card=(n%2)*hit (B g) (gap (p middle) (p g)) := by
      by_cases odd : n%2=0
      · simp [M,odd]
      · have one : n%2=1 := by omega
        by_cases b : gap (p middle) (p g)∈B g <;> simp [M,hit,one,b]
    have sz:=(card_le_card sub).trans (card_union_le R M)
    rw [sr,sm] at sz
    have o:=cap g
    change (old g).card≤ _ at o
    change raw n g.val (leftCount (p g) (B g)) (rightCount (p g) (B g))
      (hit (B g) (gap (p r) (p g))) ((n%2)*hit (B g) (gap (p middle) (p g))) ≤ (X \ bad).card
    change (X \ bad).card+(X∩bad).card=X.card at d
    change X.card=(cols (p g) (F g)).card at imageSize
    unfold raw
    omega
  apply interval_trials p 0 univ trials good
  · intro g _ y hy
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
  · exact legalTrials
  · intro g hg y hy
    obtain ⟨hb,absent⟩ := mem_sdiff.mp (facts g y hy)
    have small := short g _ hb
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at small
    · intro eq; subst y; simp [gap] at small
    · rw [view_zero]
      exact fun present => absent (mem_filter.mpr ⟨hb,present⟩)
  · intro y _ g hg t ht gy ty e
    have gb := (mem_sdiff.mp (facts g y gy)).1
    have tb := (mem_sdiff.mp (facts t y ty)).1
    have gs := short g _ gb
    have ts := short t _ tb
    rw [view_zero,view_zero] at e
    have eq : t.val^2 + gap (p y) (p t)^2 = g.val^2 + gap (p y) (p g)^2 := by
      exact_mod_cast e.symm
    rcases unique g _ gb t.val _ (by omega) t.isLt ts.1 (by have := t.isLt; omega) eq with h | h
    · exact Fin.ext h.1.symm
    · omega
  · have tc : trials.card=n-2-n%2 := by
      have h:=Finset.card_sdiff_add_card_inter (univ:Finset (Fin n)) bad
      simp only [univ_inter,card_univ,Fintype.card_fin] at h
      change ((univ:Finset (Fin n)) \ bad).card=_
      omega
    rw [tc]
    exact surplus.trans_le (sum_le_sum (fun g _ => counts g))

end H2MidCond
end

noncomputable section
namespace H2MidCondReplay
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2IntervalReplay
open H2MidPackReplay H2MidPackFast

def diff (x y : ℕ) := x-y+(y-x)

def bHit (m : Array ℕ) (g k : ℕ) := (bit (bits m g) k).toNat

def eHit (m : Array ℕ) (g k pin : ℕ) := if k=pin then 0 else bHit m g k

def count (n : ℕ) (m pre : Array ℕ) (g k pin : ℕ) :=
  pref n pre g k - (if pin≤ k then bHit m g pin else 0)

def cost (n a : ℕ) (m pre : Array ℕ) (g c : ℕ) :=
  let pin:=diff a c
  H2MidCond.raw n g (count n m pre g c pin) (count n m pre g (n-1-c) pin)
    (eHit m g (diff (n-1-a) c) pin) ((n%2)*eHit m g (diff ((n-1)/2) c) pin)

def compat (n a g c : ℕ) := ((g==0)==(c==a)) &&
  ((g==n-1)==(c==n-1-a)) && ((2*g==n-1)==(2*c==n-1))

private theorem erase_prefix {n : ℕ} (m k b : ℕ) (bk : b< n) :
    (((lengths n m).erase b).filter (fun z=> z≤ k)).card=
      ((lengths n m).filter (fun z=> z≤ k)).card-(if b≤ k then (bit m b).toNat else 0) := by
  have eq : ((lengths n m).erase b).filter (fun z=> z≤ k)=((lengths n m).filter (fun z=> z≤ k)).erase b := by
    ext z; simp [and_assoc,and_comm,and_left_comm]
  rw [eq]
  by_cases le : b≤ k
  · rw [if_pos le]
    by_cases B : bit m b=true
    · rw [B,Bool.toNat_true,card_erase_of_mem]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr bk,B⟩,le⟩
    · have abs : b∉(lengths n m).filter (fun z=> z≤ k) := fun h=> B (mem_filter.mp (mem_filter.mp h).1).2
      simp [Finset.erase_eq_of_notMem abs,Bool.eq_false_iff.mpr B]
  · have abs : b∉(lengths n m).filter (fun z=> z≤ k) := fun h=> le (mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem abs,if_neg le,Nat.sub_zero]

theorem replay {n M : ℕ} [NeZero n] (hn : 3< n) (m pre : Array ℕ)
    (coll : (scan (n-1)).collisions=M)
    (legs : ∀ g b : Fin n, bit (bits m g.val) b.val=true →
      0< b.val ∧ b.val< g.val ∧ M.testBit (g.val^2+b.val^2)=false)
    (p0 : ∀ g : Fin n, pref n pre g.val 0=(bit (bits m g.val) 0).toNat)
    (step : ∀ g k : Fin n, 0< k.val → pref n pre g.val k.val=
      pref n pre g.val (k.val-1)+(bit (bits m g.val) k.val).toNat)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p)
    (U V : Fin n → ℤ)
    (bd : ∀ g c : Fin n, compat n (p 0).val g.val c.val=true →
      U g+V c ≤ (cost n (p 0).val m pre g.val c.val:ℤ)+cost n (p 0).val m pre g.rev.val c.rev.val)
    (reserve : 2*((3*(n-2-n%2):ℕ):ℤ)<(∑ g,U g)+(∑ c,V c)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  let B (g : Fin n):=lengths n (bits m g.val)
  let pin (g : Fin n):=gap (p 0) (p g)
  let A (g : Fin n):=(B g).erase (pin g)
  have check (g : Fin n) (b : ℕ) (hb : b∈B g) :
      0< b ∧ b< g.val ∧ M.testBit (g.val^2+b^2)=false := by
    obtain ⟨inside,on⟩:=mem_filter.mp hb
    exact legs g ⟨b,mem_range.mp inside⟩ on
  have unique (g : Fin n) : Protected g (B g) := by
    intro b hb a c ap an cp cn eq
    obtain ⟨bp,bg,clean⟩:=check g b hb
    exact clean_unique bp bg g.isLt ap an cp cn eq (by rwa [coll])
  have prefEq (g : Fin n) (k : ℕ) (hk : k< n) :
      prefixCount (bits m g.val) (k+1)=pref n pre g.val k := by
    induction k with
    | zero => simpa [prefixCount] using (p0 g).symm
    | succ t ih =>
      have eq:=step g ⟨t+1,hk⟩ (by simp)
      simpa only [Nat.add_one_sub_one,←ih (by omega),prefixCount] using eq.symm
  have gapSmall (u v : Fin n) : gap u v< n := by
    have :=u.isLt; have :=v.isLt; unfold gap; omega
  have counted (g : Fin n) (k : ℕ) (hk : k< n) :
      ((A g).filter (fun z=> z≤ k)).card = count n m pre g.val k (pin g) := by
    dsimp [A,B,count]; rw [erase_prefix _ _ _ (gapSmall _ _),lengths_le_card _ hk,prefEq g k hk]; rfl
  have hit (g : Fin n) (u : ℕ) (hu : u< n) : H2MidCond.hit (A g) u=eHit m g.val u (pin g) := by
    by_cases eq : u=pin g <;> by_cases on : bit (bits m g.val) u=true <;>
      simp_all [H2MidCond.hit,A,B,eHit,bHit,lengths,mem_range]
  have middle : ∀ m0 : Fin n, m0=m0.rev → p m0=m0 := by
    intro m0 fixed
    have z := H2MidPinned.comm turn m0
    rw [←fixed] at z
    apply Fin.ext
    have h1:=congrArg Fin.val fixed; have h2:=congrArg Fin.val z
    simp only [Fin.val_rev] at h1 h2
    have :=m0.isLt; have :=(p m0).isLt; omega
  have row (g : Fin n) : H2MidCond.raw n g.val (leftCount (p g) (A g)) (rightCount (p g) (A g))
      (H2MidCond.hit (A g) (gap (p (0:Fin n).rev) (p g))) ((n%2)*H2MidCond.hit (A g) (gap (p H2MidCond.middle) (p g)))=
      cost n (p 0).val m pre g.val (p g).val := by
    have cmp : (A g).filter (fun b=>(p g).val+b< n)=(A g).filter (fun b=> b≤ n-1-(p g).val) := by
      ext b; simp only [mem_filter]; have :=(p g).isLt
      constructor <;> rintro ⟨hb,h⟩ <;> exact ⟨hb,by omega⟩
    unfold cost leftCount rightCount
    rw [cmp,counted g _ (p g).isLt,counted g _ (by have := (p g).isLt; omega),hit g _ (gapSmall _ _),hit g _ (gapSmall _ _),H2MidPinned.comm turn]
    have mval : n%2≠0 → (p H2MidCond.middle).val=(n-1)/2 := by
      intro odd
      have fixed : (H2MidCond.middle:Fin n)=(H2MidCond.middle:Fin n).rev := by
        apply Fin.ext; simp [H2MidCond.middle,odd,Fin.val_rev]; omega
      rw [middle _ fixed]; simp [H2MidCond.middle,odd]
    have r : (p 0).rev.val=n-1-(p 0).val := by rw [Fin.val_rev]; omega
    by_cases parity:n%2=0
    · simp only [parity,Nat.zero_mul,pin,gap,diff,r]
    · simp only [pin,gap,diff,r,mval parity]
  apply H2MidCond.certified hn A (fun g b hb=>⟨(check g b (mem_erase.mp hb).2).1,(check g b (mem_erase.mp hb).2).2.1⟩)
    (fun g b hb=> unique g b (mem_erase.mp hb).2) p turn (fun g=> H2MidPinned.pinned_cap p turn g (B g) (unique g))
  simp_rw [row]
  apply H2MidRow.dual p turn (fun g c=> cost n (p 0).val m pre g.val c.val) U V _ _ reserve
  intro g; apply bd
  have comm:=H2MidPinned.comm turn
  have eq0 : g.val=0 ↔ (p g).val=(p 0).val := by
    rw [←Fin.ext_iff]; change g.val=0 ↔ _; exact ⟨fun e=> congrArg p (Fin.ext e),fun e=> congrArg Fin.val (p.injective e)⟩
  have eqN : g.val=n-1 ↔ (p g).val=n-1-(p 0).val := by
    have e : g=(0:Fin n).rev ↔ p g=(p 0).rev := by rw [←comm]; exact p.apply_eq_iff_eq.symm
    simp only [Fin.ext_iff,Fin.val_rev,Fin.val_zero,Nat.zero_add] at e
    omega
  have eqM : 2*g.val=n-1 ↔ 2*(p g).val=n-1 := by
    have e : g=g.rev ↔ p g=(p g).rev := by rw [←comm]; exact p.apply_eq_iff_eq.symm
    simp only [Fin.ext_iff,Fin.val_rev] at e
    have :=g.isLt; have :=(p g).isLt; omega
  have matchB (u v w z : ℕ) (eq : u=v ↔ w=z) : (u==v)=(w==z) := by
    by_cases e : u=v
    · simp [e,eq.mp e]
    · have f : w≠z := fun h=> e (eq.mpr h)
      simp [e,f]
  simp only [compat,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨matchB _ _ _ _ eq0,matchB _ _ _ _ eqN⟩,matchB _ _ _ _ eqM⟩

end H2MidCondReplay
end

noncomputable section
namespace H2MidCondFast
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay H2MidPackReplay H2MidPackFast H2MidCondReplay

def coeff (n m a i : ℕ) : ℤ := ((m >>> (8*(a*n+i))) % 256 : ℕ)-(128:ℤ)

def rowBound (n a : ℕ) (m pre : Array ℕ) (u v : ℕ) : Bool :=
  every n fun g=> every n fun c=> !compat n a g c ||
    decide (coeff n u a g+coeff n v a c ≤ (cost n a m pre g c:ℤ)+cost n a m pre (n-1-g) (n-1-c))

def rowTotal (n a u : ℕ) : ℤ := ((List.range n).map (coeff n u a)).sum

def surplus (n a u v : ℕ) : Bool := decide (2*((3*(n-2-n%2):ℕ):ℤ)< rowTotal n a u+rowTotal n a v)

private theorem at_index {n : ℕ} {f : ℕ→Bool} (h : every n f=true) (i : Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

theorem at_allowed {n : ℕ} {f : ℕ→Bool} (h : every n (fun a => (2*a==n-1) || f a)=true)
    (a : Fin n) (ok : 2*a.val≠n-1) : f a.val=true := by
  have v:=at_index h a
  simpa [ok] using v

private theorem coeff_sum (n a u : ℕ) : rowTotal n a u=∑ k : Fin n,coeff n u a k.val := by
  have h (j : ℕ) : ((List.range j).map (coeff n u a)).sum=∑ k∈range j,coeff n u a k := by
    induction j with
    | zero => simp
    | succ j ih => simp [List.range_succ,sum_range_succ,ih]
  unfold rowTotal; rw [h]
  symm; apply sum_bij (fun i _=> i.val)
  · intro i _; exact mem_range.mpr i.isLt
  · intro i hi j hj eq; exact Fin.ext eq
  · intro k hk; exact ⟨⟨k,mem_range.mp hk⟩,mem_univ _,rfl⟩
  · intro i _; rfl

theorem replay {n M : ℕ} [NeZero n] (hn : 3< n) (m pre : Array ℕ) (u v : ℕ)
    (collision : (scan (n-1)).collisions=M) (lc : legOK n M m) (pc : prefixOK n m pre)
    (db : ∀ a : Fin n, 2*a.val≠n-1 → rowBound n a.val m pre u v=true)
    (sr : ∀ a : Fin n, 2*a.val≠n-1 → surplus n a.val u v=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s,legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  let a:=p 0
  have center : 2*a.val≠n-1 := by
    intro bad
    have fixed : a=a.rev := by apply Fin.ext; rw [Fin.val_rev]; have :=a.isLt; omega
    change p 0=(p 0).rev at fixed
    rw [←H2MidPinned.comm turn] at fixed
    have fail:=congrArg Fin.val (p.injective fixed); simp [Fin.val_rev] at fail; omega
  refine H2MidCondReplay.replay hn m pre collision ?_ ?_ ?_ p turn (fun g=> coeff n u a.val g.val) (fun c=> coeff n v a.val c.val) ?_ ?_
  · intro g b on
    have h:=at_index (at_index lc g) b
    simpa only [on,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',and_assoc] using h
  · intro g; have h:=at_index (at_index pc g) (0:Fin n); simpa using h
  · intro g k hk; have h:=at_index (at_index pc g) k; simpa [Nat.ne_of_gt hk] using h
  · intro g c allowed
    have h:=at_index (at_index (db a center) g) c
    change compat n a.val g.val c.val=true at allowed
    simp only [allowed,Bool.not_true,Bool.false_or,decide_eq_true_eq] at h
    simpa only [Fin.val_rev,show n-(g.val+1)=n-1-g.val by omega,show n-(c.val+1)=n-1-c.val by omega] using h
  · have h:=sr a center
    simpa only [surplus,decide_eq_true_eq,coeff_sum] using h

end H2MidCondFast
end

noncomputable section
namespace H2MidCond56
open H2MidPackFast H2MidCondFast
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x7ffff3edee7b500000000000000000003ffff7cf35ca520000000000000000001ffffb589234880000000000000000000ffffffb5415ac00000000000000000007fffaeb19ca5200000000000000000003fdff9d4e59c400000000000000000001f7de7039407200000000000000000000ffffd997b50c000000000000000000007ef6405285ac0000000000000000000017d527a98c60000000000000000000001ef7b9ad734e000000000000000000000bbee5798e100000000000000000000007a05a4235280000000000000000000001ca5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pre : Array Nat := #[0x52a54274c95223448501f3c74e1b3464c172c58b15284c911224078f1c3460b162848810203860a10203040808100000004c99325488d121407cf1d386cd19305cb152850992224078f1e3868c162c58a12244080e182850a10203060c10202040803e7cf9f3c74e1b3464c172c54a13244480f1c3468c162c50a1220408101c3870c183050a14284060c102040408102000004a952a54a911a24280f9e3a70d9a3260b962a50992224078e1a3060b142848910203870e1c3870c18285080c182040400042850a1428501f3c74e1b3464c172c54a132444890203c70d1a3060b142850a12204080e182850a10203060c102020408042850a142850a03e78e9c3668c99305cb15284c911203c78f1c3460c162c50a14244070e1c3060a10204060808102040003468d1a3468d1a3260b962a54a1324448101e3868c183058a122448912244880e183060a1420408102040810182020408042850a142850a14280f9e3a70d9a3260b962a50992224078f1c3468d182c58b14284880e183050810183040810204040002e5cb972e5cb972e5cb15284c911224078e1a3460b162c50a142850a142848910204070e183060c18285080c18204040002c58b162c58b162c58b162a54a1324448101e3c70e1a3468c183058a12204070e183060a10204080c102040808000000003c78f1e3c78f1e3c78f1e3a70d9a3464c172c58a942648911203c78f1c3468c182c50a12244070c18305081018306080803060c183060c183060c18305cb962a50a13244480f1e3868c183058b14284880e183060a10204080c10102040810000000224489122448912244891224480f1c3468c183060c183058b142448810203870e1c3860c183050810183040810102000002e5cb972e5cb972e5cb972e5cb972c54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3468d1a3058b162850a142848810204070c142850a10183060c182040810100000003060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a142040608080204081020408102040810204081020408101e3868d1a3460b162c58b142850912204080e183060c14203060c10102040802040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3468c162c50a12204070e1c3870e1c3050a10203060c183040408102040002850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58a952a50a1324448101e3868c183058a12244080e18305080c18306080801c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c10100000002040810204081020408102040810204081020408101e3c78f1c3468c182c50a1224408101c3870c14285080c18204040001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183058b162c50a1428509101c3870c142850a10182040808100000002850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a14285091224488101c3870c183060c18284081018202040801a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058b1428488101c3860a14203060810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3460c183060b14284880e183050a1018304040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c305081018202040801224489122448912244891224489122448912244891224489122448912244080e1c3050a14284060c18304081010200000142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b142448912203870e18284080c10100000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c14204060808010204081020408102040810204081020408102040810204081020408102040810204080e182850a10183060c1010204080162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a1018204040001020408102040810204081020408102040810204081020408102040810204081020408101c3860a14204060c1820404000122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058a12204070c1420406080800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870c18285080c18204040001224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284081018202040801020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1420304040800c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18204040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040608080060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060808004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408080020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Nat := 0xa89b8f969193899184878c858187808680808080808080808080808080808080808080808080808086808781858c878491899391968f9ba8a79b8d969193899085868c848186808580808080808080808080808080808080808080808080808085808681848c868590899391968d9ba7a69b8e979193899085878c848188808580808080808080808080808080808080808080808080808085808881848c878590899391978e9ba6a59b8e969091879084868c848086808580808080808080808080808080808080808080808080808085808680848c868490879190968e9ba5a49b8e979193889185878b858187808580808080808080808080808080808080808080808080808085808781858b878591889391978e9ba4a39b8e979192899084868c858187808580808080808080808080808080808080808080808080808085808781858c868490899291978e9ba3a39b8e979193899085878c868087808680808080808080808080808080808080808080808080808086808780868c878590899391978e9ba3a29b8f979093879085868c858187808580808080808080808080808080808080808080808080808085808781858c868590879390978f9ba2a29b8e979193889185868b868187808580808080808080808080808080808080808080808080808085808781868b868591889391978e9ba2a29b8d969093878f83868b848086808580808080808080808080808080808080808080808080808085808680848b86838f879390968d9ba2a29b8f979193889185868d858087808680808080808080808080808080808080808080808080808086808780858d868591889391978f9ba2a19b8e979193899085878c868087808680808080808080808080808080808080808080808080808086808780868c878590899391978e9ba1a19b8f979093899085868b868087808580808080808080808080808080808080808080808080808085808780868b868590899390978f9ba1a19c909992948a9186888d878188808780808080808080808080808080808080808080808080808087808881878d8886918a949299909ca1a19b8e979294899185888d878187808780808080808080808080808080808080808080808080808087808781878d888591899492978e9ba1a19b90989293899184888e868287808680808080808080808080808080808080808080808080808086808782868e88849189939298909ba19f9c8f989294899185888d868188808680808080808080808080808080808080808080808080808086808881868d888591899492988f9c9f9f9b8f9892948a9186888c868088808680808080808080808080808080808080808080808080808086808880868c8886918a9492988f9b9f9f9c90999294899286888d868188808780808080808080808080808080808080808080808080808087808881868d88869289949299909c9f9e9b90999294899286898d878188808780808080808080808080808080808080808080808080808087808881878d89869289949299909b9e9f9b8f979193899085888c868187808680808080808080808080808080808080808080808080808086808781868c888590899391978f9b9f9e9c90989294899286888d878188808780808080808080808080808080808080808080808080808087808881878d88869289949298909c9e9f9b8f989093879185878b868187808580808080808080808080808080808080808080808080808085808781868b878591879390988f9b9f9f9b8f9992948a9286888d888188808680808080808080808080808080808080808080808080808086808881888d8886928a9492998f9b9fa19b8e979193889184878c858187808580808080808080808080808080808080808080808080808085808781858c878491889391978e9ba1a09b8f989193899185878d878187808680808080808080808080808080808080808080808080808086808781878d878591899391988f9ba0a09c8f989294899185888c878188808680808080808080808080808080808080808080808080808086808881878c888591899492988f9ca0a09c8f989292899185878c888088808680808080808080808080808080808080808080808080808086808880888c878591899292988f9ca0a09c8f989292899185878c888088808680808080808080808080808080808080808080808080808086808880888c878591899292988f9ca0a09c8f989294899185888c878188808680808080808080808080808080808080808080808080808086808881878c888591899492988f9ca0a09b8f989193899185878d878187808680808080808080808080808080808080808080808080808086808781878d878591899391988f9ba0a19b8e979193889184878c858187808580808080808080808080808080808080808080808080808085808781858c878491889391978e9ba19f9b8f9992948a9286888d888188808680808080808080808080808080808080808080808080808086808881888d8886928a9492998f9b9f9f9b8f989093879185878b868187808580808080808080808080808080808080808080808080808085808781868b878591879390988f9b9f9e9c90989294899286888d878188808780808080808080808080808080808080808080808080808087808881878d88869289949298909c9e9f9b8f979193899085888c868187808680808080808080808080808080808080808080808080808086808781868c888590899391978f9b9f9e9b90999294899286898d878188808780808080808080808080808080808080808080808080808087808881878d89869289949299909b9e9f9c90999294899286888d868188808780808080808080808080808080808080808080808080808087808881868d88869289949299909c9f9f9b8f9892948a9186888c868088808680808080808080808080808080808080808080808080808086808880868c8886918a9492988f9b9f9f9c8f989294899185888d868188808680808080808080808080808080808080808080808080808086808881868d888591899492988f9c9fa19b90989293899184888e868287808680808080808080808080808080808080808080808080808086808782868e88849189939298909ba1a19b8e979294899185888d878187808780808080808080808080808080808080808080808080808087808781878d888591899492978e9ba1a19c909992948a9186888d878188808780808080808080808080808080808080808080808080808087808881878d8886918a949299909ca1a19b8f979093899085868b868087808580808080808080808080808080808080808080808080808085808780868b868590899390978f9ba1a19b8e979193899085878c868087808680808080808080808080808080808080808080808080808086808780868c878590899391978e9ba1a29b8f979193889185868d858087808680808080808080808080808080808080808080808080808086808780858d868591889391978f9ba2a29b8d969093878f83868b848086808580808080808080808080808080808080808080808080808085808680848b86838f879390968d9ba2a29b8e979193889185868b868187808580808080808080808080808080808080808080808080808085808781868b868591889391978e9ba2a29b8f979093879085868c858187808580808080808080808080808080808080808080808080808085808781858c868590879390978f9ba2a39b8e979193899085878c868087808680808080808080808080808080808080808080808080808086808780868c878590899391978e9ba3a39b8e979192899084868c858187808580808080808080808080808080808080808080808080808085808781858c868490899291978e9ba3a49b8e979193889185878b858187808580808080808080808080808080808080808080808080808085808781858b878591889391978e9ba4a59b8e969091879084868c848086808580808080808080808080808080808080808080808080808085808680848c868490879190968e9ba5a69b8e979193899085878c848188808580808080808080808080808080808080808080808080808085808881848c878590899391978e9ba6a79b8d969193899085868c848186808580808080808080808080808080808080808080808080808085808681848c868590899391968d9ba7a89b8f969193899184878c858187808680808080808080808080808080808080808080808080808086808781858c878491899391968f9ba8
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Nat := 0x808080808080808080808080808080807f7f7f7e7d7d7d7c7c7d7b7b7b7b7d7c7c7d7d7d7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7f7d7d7d7c7d7c7c7c7c7c7c7d7c7d7d7d7f7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7b7c7c7b7c7c7b7c7c7b7d7d7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7d7d7d7c7c7c7c7d7d7d7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7c7c7c7b7b7b7b7c7c7c7d7d7e7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7c7b7b7b7b7c7c7c7d7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7e7d7c7c7b7b7a7a7b7b7c7c7d7e7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7d7c7c7b7b7b7b7c7c7d7d7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7f7f7e7e7d7c7c7b7b7a7a7b7b7c7c7d7e7e7f7f7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7d7c7c7c7c7d7d7d7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7c7c7b7b7b7b7b7b7c7c7c7d7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7c7c7b7b7a7a7b7b7c7c7d7d7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7c7c7b7a7a7b7c7c7c7d7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7c7c7c7b7b7a7a79797a7a7b7b7c7c7c7d7d7e7f7f808080808080808080808080808080808080808080808080808080808080807f7f7e7e7c7d7c7c7b7a7a7a7a7a7a7b7c7c7d7c7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7c7c7b7b7b7a7a7b7b7b7c7c7c7d7e7e7e7f808080808080808080808080808080808080808080808080808080808080807f807f7e7d7d7c7c7c7b7b7a7a7a7a7b7b7c7c7c7d7d7e7f807f8080808080808080808080808080808080808080808080808080808080808080807d7e7d7d7b7b7b7b7b7a7a7b7b7b7b7b7d7d7e7d8080808080808080808080808080808080808080808080808080808080808080807f7f7e807d7c7c7c7b7b7a7a7a7a7a7a7b7b7c7c7c7d807e7f7f808080808080808080808080808080808080808080808080808080808080807e7e7e807c7c7c7c7a7a797979797a7a7c7c7c7c807e7e7e8080808080808080808080808080808080808080808080808080808080808080807f7f7e807d7d7c7b7b7b7b7b7b7b7b7c7d7d807e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7c807c7b7a7a7a7a7a7a7a7a7b7c807c7d7e7f7f7f808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d807c7c7b7b7b7b7b7b7c7c807d7e7e7f7f7f808080808080808080808080808080808080808080808080808080808080807f7f7e7d7e7c7c7c807b7a7a78787a7a7b807c7c7c7e7d7e7f7f808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d7d807c7b7b7b7b7c807d7d7d7e7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7c7b7b807a7a7a7a807b7b7c7d7d7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7c7d7c7b7b807a7a807b7b7c7d7c7d7d7e7f7f7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7c7b7b7b7b80807b7b7b7b7c7d7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7c7b7b7b7b80807b7b7b7b7c7d7d7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7c7d7c7b7b807a7a807b7b7c7d7c7d7d7e7f7f7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7c7b7b807a7a7a7a807b7b7c7d7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d7d807c7b7b7b7b7c807d7d7d7e7e7f7f7f808080808080808080808080808080808080808080808080808080808080807f7f7e7d7e7c7c7c807b7a7a78787a7a7b807c7c7c7e7d7e7f7f808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d807c7c7b7b7b7b7b7b7c7c807d7e7e7f7f7f808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7c807c7b7a7a7a7a7a7a7a7a7b7c807c7d7e7f7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e807d7d7c7b7b7b7b7b7b7b7b7c7d7d807e7f7f8080808080808080808080808080808080808080808080808080808080808080807e7e7e807c7c7c7c7a7a797979797a7a7c7c7c7c807e7e7e808080808080808080808080808080808080808080808080808080808080807f7f7e807d7c7c7c7b7b7a7a7a7a7a7a7b7b7c7c7c7d807e7f7f8080808080808080808080808080808080808080808080808080808080808080807d7e7d7d7b7b7b7b7b7a7a7b7b7b7b7b7d7d7e7d8080808080808080808080808080808080808080808080808080808080808080807f807f7e7d7d7c7c7c7b7b7a7a7a7a7b7b7c7c7c7d7d7e7f807f808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7c7c7b7b7b7a7a7b7b7b7c7c7c7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7c7d7c7c7b7a7a7a7a7a7a7b7c7c7d7c7e7e7f7f808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7c7c7c7b7b7a7a79797a7a7b7b7c7c7c7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7c7c7b7a7a7b7c7c7c7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7c7c7b7b7a7a7b7b7c7c7d7d7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7c7c7b7b7b7b7b7b7c7c7c7d7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7d7c7c7c7c7d7d7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7f7f7e7e7d7c7c7b7b7a7a7b7b7c7c7d7e7e7f7f7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7d7c7c7b7b7b7b7c7c7d7d7d7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7e7d7c7c7b7b7a7a7b7b7c7c7d7e7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7c7b7b7b7b7c7c7c7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7c7c7c7b7b7b7b7c7c7c7d7d7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7d7d7d7c7c7c7c7d7d7d7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7b7c7c7b7c7c7b7c7c7b7d7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7f7d7d7d7c7d7c7c7c7c7c7c7d7c7d7d7d7f7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7d7c7c7d7b7b7b7b7d7c7c7d7d7d7e7f7f7f80808080808080808080808080808080
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def collisions : Nat := 0x4000000000000000020000000002000000000000000000000000000000000000000000020000000000000000000000000000000000000020000000004002000000000000010000000000004000002000000000000000000000000000000000020000000002004020000010002100004000020000000000020022000000400020000002000000004000002002420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==56-1) || rowBound 56 a m pre u v
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked0 : every 4 (fun k=> good (0+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked4 : every 4 (fun k=> good (4+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked8 : every 4 (fun k=> good (8+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked12 : every 4 (fun k=> good (12+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked16 : every 4 (fun k=> good (16+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked20 : every 4 (fun k=> good (20+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked24 : every 4 (fun k=> good (24+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked28 : every 4 (fun k=> good (28+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked32 : every 4 (fun k=> good (32+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked36 : every 4 (fun k=> good (36+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked40 : every 4 (fun k=> good (40+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked44 : every 4 (fun k=> good (44+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked48 : every 4 (fun k=> good (48+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked52 : every 4 (fun k=> good (52+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 56) : good a.val=true := by
  by_cases h0 : a.val < 4
  · have step := List.all_eq_true.mp checked0 (a.val-0) (List.mem_range.mpr (by omega))
    simpa only [show 0+(a.val-0)=a.val by omega] using step
  by_cases h4 : a.val < 8
  · have step := List.all_eq_true.mp checked4 (a.val-4) (List.mem_range.mpr (by omega))
    simpa only [show 4+(a.val-4)=a.val by omega] using step
  by_cases h8 : a.val < 12
  · have step := List.all_eq_true.mp checked8 (a.val-8) (List.mem_range.mpr (by omega))
    simpa only [show 8+(a.val-8)=a.val by omega] using step
  by_cases h12 : a.val < 16
  · have step := List.all_eq_true.mp checked12 (a.val-12) (List.mem_range.mpr (by omega))
    simpa only [show 12+(a.val-12)=a.val by omega] using step
  by_cases h16 : a.val < 20
  · have step := List.all_eq_true.mp checked16 (a.val-16) (List.mem_range.mpr (by omega))
    simpa only [show 16+(a.val-16)=a.val by omega] using step
  by_cases h20 : a.val < 24
  · have step := List.all_eq_true.mp checked20 (a.val-20) (List.mem_range.mpr (by omega))
    simpa only [show 20+(a.val-20)=a.val by omega] using step
  by_cases h24 : a.val < 28
  · have step := List.all_eq_true.mp checked24 (a.val-24) (List.mem_range.mpr (by omega))
    simpa only [show 24+(a.val-24)=a.val by omega] using step
  by_cases h28 : a.val < 32
  · have step := List.all_eq_true.mp checked28 (a.val-28) (List.mem_range.mpr (by omega))
    simpa only [show 28+(a.val-28)=a.val by omega] using step
  by_cases h32 : a.val < 36
  · have step := List.all_eq_true.mp checked32 (a.val-32) (List.mem_range.mpr (by omega))
    simpa only [show 32+(a.val-32)=a.val by omega] using step
  by_cases h36 : a.val < 40
  · have step := List.all_eq_true.mp checked36 (a.val-36) (List.mem_range.mpr (by omega))
    simpa only [show 36+(a.val-36)=a.val by omega] using step
  by_cases h40 : a.val < 44
  · have step := List.all_eq_true.mp checked40 (a.val-40) (List.mem_range.mpr (by omega))
    simpa only [show 40+(a.val-40)=a.val by omega] using step
  by_cases h44 : a.val < 48
  · have step := List.all_eq_true.mp checked44 (a.val-44) (List.mem_range.mpr (by omega))
    simpa only [show 44+(a.val-44)=a.val by omega] using step
  by_cases h48 : a.val < 52
  · have step := List.all_eq_true.mp checked48 (a.val-48) (List.mem_range.mpr (by omega))
    simpa only [show 48+(a.val-48)=a.val by omega] using step
  by_cases h52 : a.val < 56
  · have step := List.all_eq_true.mp checked52 (a.val-52) (List.mem_range.mpr (by omega))
    simpa only [show 52+(a.val-52)=a.val by omega] using step
  exact False.elim (by have :=a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 56)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 56, ∃ s : Finset (Fin 56), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidCondFast.replay (M:=collisions) (by decide) m pre u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a ha=> by have check:=all_rows a; simpa [good,ha] using check)
    (at_allowed (n:=56) (f:=fun a => surplus 56 a u v) (by decide +kernel)) p turn
end H2MidCond56
end

noncomputable section
namespace H2MidPack58
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x1fffffff8dca12c000000000000000000fffffdff69ce120000000000000000007ffff3adea7b500000000000000000003ffff7cf34ca520000000000000000001ffffb509234880000000000000000000fff7f7a5415ac00000000000000000007fff8e319ca5200000000000000000003fdff9d4e59c400000000000000000001f7de6039407200000000000000000000ff795997b50c000000000000000000007ee4405285ac0000000000000000000017d427a98c600000000000000000000016f7b9ad734e000000000000000000000a96e5798e100000000000000000000007205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x52a54274c95223448501f3c74e1b3464c172c54a13244480f1c3460b162c58a12244070c183050a1020408101830608101000152a54a54274c95223448501f3c74e1b3464c172c54a1426488901e3868c162c50912204080e182850a10182040810202040804e9d3a74c95223448501f3c74e1b3464c172c54a14284c911224080f1c3868c162850912204080e18284080c102020400000012a54a952a446890a03e78e9c3668c982e58a94264c911203c70e1c3460b142850910203870e182850a10203060c10202040803c78f1e3c78e9c3668c982e58a9426488901e3868c182c50a122440810204070e1c3060c142850a101830408101020408000011224489122448501f3c74e1b3464c172c58a9426488901e3c70d182c58a142848910203870e1c3870c18285080c18204040003e7cf9f3e7cf9f3c74e1b3464c172c54a13244480f1e3c78e1a3060c182c50a142848810203860a14284080c183040808102010a142850a142850a03e78e9c3668c99305cb15284c911203c78f1c3460c162c50a14244070e1c3060a10204060808102040003264c993264c993264c172c54a1426488901e3c70d182c58b1424489122448912203860c182850810204081020406080810200e9d3a74e9d3a74e9d3a70d9a3260b962a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040002a54a952a54a952a54a95284c911203c78e1a3060c162c58b142850a142850a1224408101c3860c183060a1420306081010000a952a54a952a54a952a54a952850992224078f1c3868d1a3468c183058a12204070e183060a10204080c102040808000000003a74e9d3a74e9d3a74e9d3a74e1c3668d19305cb162a50992244480f1e3c70d1a3060b1428489101c3060c14204060c1820200a952a54a952a54a952a54a952a50a132648912224480f1e3868c183058b14284880e183060a10204080c1010204081000000020408102040810204081020408101e3868d1a3060c183060c162c50912204080e1c3870e183060c14204060c10204040800000b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870d1a3468c162c58a142850a1220408101c3050a14284060c183060810204040000000c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a14204060808020408102040810204081020408102040810204078e1a3468d182c58b162c50a142448810203860c18305080c183040408102008102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3058b1428488101c3870e1c3870c14284080c183060c10102040810000a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162a54a94284c911204078e1a3060c162848910203860c14203060c182020070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c1010000000204081020408102040810204081020408102040810204078f1e3c70d1a3060b142848910204070e1c3050a142030608101000078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c162c58b142850a14244070e1c3050a14284060810202040000000a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142448912204070e1c3060c183060a102040608081020068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c162c50a12204070e18285080c1820408101000068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70d183060c182c50a12203860c14284060c101020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c3050810182020408012244891224489122448912244891224489122448912244891224489122448910203870c142850a10183060c1020404080000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c50912244880e1c3860a102030404000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c142040608080102040810204081020408102040810204081020408102040810204081020408102040810203860a14284060c1830404081020058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a101820404000102040810204081020408102040810204081020408102040810204081020408102040810204070e18285081018306081010000489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1628488101c305081018202003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3060a14203060810100004891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a10204060808102004081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285080c10102003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060810100002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142840608080081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101820200183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18306080800408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810202000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[27,31,26,23,10,18,12,17,5,12,3,4,10,5,0,5,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0,5,10,4,3,12,5,17,12,18,10,23,26,31,27]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-2,-2,-3,-3,-4,-4,-4,-5,-5,-5,-5,-5,-5,-5,-5,-4,-4,-4,-3,-3,-2,-2,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x4000002000000000020000000002000000000000000000000000000000000000000000020000000002000000000000400000000000200020000000004002000000000000010040000020004000002000000000000000000000500000002000020000010002004020000010202100404002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 58)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 58, ∃ s : Finset (Fin 58), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack58
end

noncomputable section
namespace H2MidPack60
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x7ffff36f7994c62000000000000000003ffffff2ed435ac000000000000000001ffffff78dca12c000000000000000000ffffddff21ce120000000000000000007ffdf3adea7b500000000000000000003ffff6cf34ca520000000000000000001fbffb509234880000000000000000000fff3f5a5415ac00000000000000000005fff86319ca5200000000000000000003f9f59d4e59c400000000000000000001f75c6039407200000000000000000000ff795997b50c000000000000000000003ea0405285ac00000000000000000000179427a98c600000000000000000000014f7b9ad734e000000000000000000000a96e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x50a13a64a911a24280f9e3a70d9a3260b962a54a94264c911224078e1a3460b1424489101c3870c182850a10183060c101020408054a9529509d325488d121407cf1d386cd19305cb15284c911204080f1e3868c182c50a122440810204070c18285080c182040400050a14284e992a446890a03e78e9c3668c982e58a9426488901e3c70d182c58b1628489101c3060c142840810204060c18204040004e9d3a74e992a446890a03e78e9c3668c982e58a95284c912224078e1a3058a122448810204080e182850a10182040810202040804c993264c992a446890a03e78e9c3668c99305cb152850a132444890203c70e1a3058a142448810203860a102030408081000000048912244891223448501f3c74e1b3464c172c54a132448890203c70e1c3460b142850910203870e182850a10203060c10202040803a74e9d3a74e9d386cd19305cb962a50992224078e1a3060b14284891020408101c3870c183050a14284060c1020404081020000040810204081020407cf1d386cd19305cb152850a13244480f1c3868d182c58a142848910203870e1c3870c18285080c18204040003a74e9d3a74e9d3a74e1c3668c982e58a9426488901e3870e1c3868c183060b142850a12204080e182850a10203060c10202040803c78f1e3c78f1e3c78f1d386cd19305cb972c54a132448891203c78f1c3460c162c50a14244070e1c3060a10204060808102040002e5cb972e5cb972e5cb972c54a1324488901e3c70e1a3058b162c509122448912244880e183060a142040810204081018202040803a74e9d3a74e9d3a74e9d3a70d9a3260b962a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040002448912244891224489122448911203c70d1a3060b162c58b162c50a142850a142848910204070e183060c18285080c18204040002850a142850a142850a142850a14264c911203c78f1c3868d1a3468c183058a12204070e183060a10204080c102040808000000003870e1c3870e1c3870e1c3870e1c366cd1a3464c172c58a942648911203c78f1c3468c182c50a12244070c18305081018306080802a54a952a54a952a54a952a54a952a50a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c70e1a3468c183060c183058b142448810203870e1c3860c183050810183040810102000002c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3468d1a3058b162850a142848810204070c142850a10183060c182040810100000003060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a1420406080802040810204081020408102040810204081020408101e3868d1a3460b162c58b142850912204080e183060c14203060c101020408020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468c162c50a12204070e1c3870e1c3050a10203060c183040408102040002850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58a952a50a1324448101e3868c183058a12244080e18305080c18306080801c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c101000000020408102040810204081020408102040810204081020408101e3c78f1c3468c182c50a1224408101c3870c14285080c18204040001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183058b162c50a1428509101c3870c142850a10182040808100000002850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a14285091224488101c3870c183060c18284081018202040801a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058b1428488101c3860a14203060810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3460c183060b14284880e183050a1018304040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c3050810182020408012244891224489122448912244891224489122448912244891224489122448912244080e1c3050a14284060c18304081010200000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b142448912203870e18284080c10100000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c142040608080102040810204081020408102040810204081020408102040810204081020408102040810204080e182850a10183060c1010204080162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a10182040400010204081020408102040810204081020408102040810204081020408102040810204081020408101c3860a14204060c18204040001224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058a12204070c1420406080800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870c18285080c182040400012244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142840810182020408010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1420304040800c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18204040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142840608080081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040608080060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830608080040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408080020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[27,31,24,25,23,21,7,15,10,14,5,10,2,4,8,4,0,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,0,4,8,4,2,10,5,14,10,15,7,21,23,25,24,31,27]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-2,-3,-3,-4,-4,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-4,-4,-3,-3,-2,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x400000000000000000020000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000020000000000000010004000002000400000020000000102000000000000000000000000000000000000000000020000010002400000000000400000000000200022000000004002000000020000410040000020024000002100000002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 60)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 60, ∃ s : Finset (Fin 60), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack60
end

noncomputable section
namespace H2MidPack62
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x1ffffffce730c62200000000000000000ffffffff5e73b58000000000000000007ffff36f7104c62000000000000000003ffffff0ed435ac000000000000000001ffffff78cca12c000000000000000000ffffddd721ce120000000000000000007ffdf3acea7b500000000000000000003ffff6cf34ca520000000000000000001faffb509234880000000000000000000fff2f1a5415ac0000000000000000000577b86319ca5200000000000000000003f9e59d4e59c400000000000000000001f55c6039407200000000000000000000df795997b50c000000000000000000003c20405285ac00000000000000000000179427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x52a54274c95223448501f3c74e1b3464c172c54a13244480f1c3870d182c58b1424408101c3060c18305081020406081020404081020183060bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911204078f1c3460b162c50910204070c14284060c10202000004a952a5488d121407cf1d386cd19305cb15284c91224448101e3870d182c50a12203870e1c3060c183060a14284060c183040408102014a952a54a84e992a446890a03e78e9c3668c982e58a9426488901e3c78f1e3868c182c50a122440810204070c18285080c18204040004e9d3a74e9d325488d121407cf1d386cd19305cb15284c911203c70e1a3058a142850910204070c183050a102040810183060810100012a54a952a54a911a24280f9e3a70d9a3260b962a5099324448101e3868d183058a122448810204080e182850a10182040810202040804a952a54a952a5488d121407cf1d386cd193060b962a509932648890203c78e1a3468c162850912204080e18284080c1020204000000122448912244891223448501f3c74e1b3464c172c54a132448890203c70e1c3460b142850910203870e182850a10203060c10202040803870e1c3870e1c3870d9a3260b962c54a9426488901e3868c182c50a122440810204070e1c3060c142850a10183040810102040800000f1e3c78f1e3c78f1e3c74e1b3464c172c54a132448911224078e1a3468d182c58a142848910203870e1c3870c18285080c18204040003468d1a3468d1a3468d1a3264c182e58a95284c911224078e1c3870e1a3060c182c50a142848810203860a14284080c18304080810200e9d3a74e9d3a74e9d3a74e9c3668c982e58b162a509922448891203c78f1c3460c162c50a14244070e1c3060a10204060808102040002c58b162c58b162c58b162c58a942648891204078f1c3868c162c58b1424489122448912203860c182850810204081020406080810200e1c3870e1c3870e1c3870e1c386cd1a3260b962a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040002040810204081020408102040810203c70d183060c182c58b162c58b142850a142850a1224408101c3860c183060a1420306081010000a142850a142850a142850a142850a14264c911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b3468d19305cb162a50992244480f1e3c70d1a3060b1428489101c3060c14204060c1820200a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3868d1a3060c183060c162c50912204080e1c3870e183060c14204060c10204040800000b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3468c162c58a142850a1220408101c3050a14284060c183060810204040000000c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a142040608080204081020408102040810204081020408102040810204078e1a3468d182c58b162c50a142448810203860c18305080c1830404081020081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3058b1428488101c3870e1c3870c14284080c183060c10102040810000a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a94284c911204078e1a3060c162848910203860c14203060c182020070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c10100000002040810204081020408102040810204081020408102040810204078f1e3c70d1a3060b142848910204070e1c3050a142030608101000078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c162c58b142850a14244070e1c3050a14284060810202040000000a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a142448912204070e1c3060c183060a102040608081020068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c162c50a12204070e18285080c1820408101000068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70d183060c182c50a12203860c14284060c101020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c30508101820204080122448912244891224489122448912244891224489122448912244891224489122448910203870c142850a10183060c1020404080000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c50912244880e1c3860a102030404000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c1420406080801020408102040810204081020408102040810204081020408102040810204081020408102040810203860a14284060c1830404081020058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a1018204040001020408102040810204081020408102040810204081020408102040810204081020408102040810204070e182850810183060810100004891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1628488101c305081018202003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3060a142030608101000048912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a102040608081020040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285080c10102003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060810100002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428406080800810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101820200183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060808004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810202000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[26,38,20,27,20,20,19,18,5,11,7,9,3,8,0,3,6,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,1,6,3,0,8,3,9,7,11,5,18,19,20,20,27,20,38,26]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-2,-3,-4,-4,-4,-4,-5,-6,-6,-5,-6,-6,-5,-6,-6,-5,-4,-4,-4,-4,-3,-2,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x400000000000000000020000000000000000000000000000400000000000000020000000004000000000000000000000000000000000000000000000000020000000000000400000000000000000000000000000220000000000000010004000002000420000020000000102000000000000004000000002000000004010000020022000010002400000004000402000004000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 62)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 62, ∃ s : Finset (Fin 62), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack62
end

noncomputable section
namespace H2MidPack64
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x7ffffdfb5eb6b0a000000000000000003ffffd5bf0d6310800000000000000001ffffffce730c62200000000000000000ffffffff5e73b58000000000000000007ffff36f7104c62000000000000000003fff7f90a1435ac000000000000000001fdbdef40cca12c000000000000000000ffffddd721ce120000000000000000007bfdb3acea7b500000000000000000003f7fd4cf34ca520000000000000000001fab7b509234880000000000000000000fff2b1a5415ac0000000000000000000577986319ca5200000000000000000003f8859d4e59c400000000000000000001f11c60394072000000000000000000009d795997b50c000000000000000000003820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x58b15aa52a13a64a911a24280f9e3a70d9a3260b972c54a1324448901e3c70e1a3058a14244880e1c3050a102030408102040408000000004e9d3a64a911a24280f9e3a70d9a3260b962a509932448891203c78e1a3058a122448912203870c18284081020304081020204081020000052a54a9509d325488d121407cf1d386cd19305cb15284c911203c70e1c3460b162c50910204070c183060c1420408101820408101020408060c183060bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911204078f1c3460b162c50910204070c14284060c10202000004a952a54a95223448501f3c74e1b3464c172c54a132448911204078e1c3460b14284880e1c3870c183060c182850a10183060c1010204080468d1a3468d1a24280f9e3a70d9a3260b962a54a13244480f1c3468d183060c182c58a142850a122440810204070c18285080c1820404000408102040810203e78e9c3668c99305cb962a50993244480f1e3868c162c50a142850a1424408101c3060c142840810204060c18204040004a952a54a952a54a911a24280f9e3a70d9a3260b962a5099324448101e3868d183058a122448810204080e182850a1018204081020204080468d1a3468d1a3468d121407cf9e3a70d9a3260b972c54a94264c992224080f1e3868d1a3058a142448810203860a102030408081000000042850a142850a142850a03e78e9c366cd19305cb15284c9122244810203c70e1c3460b142850910203870e182850a10203060c10202040803468d1a3468d1a3468d1a3260b962a50a132648911204078e1a3060b14284891020408101c3870c183050a14284060c102040408102000003a74e9d3a74e9d3a74e9d3a70d9a3260b962a509922244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040003264c993264c993264c993264c182e5cb15285099222408101e3870e1c3868c183060b142850a12204080e182850a10203060c10202040803468d1a3468d1a3468d1a3468d19305cb15284c99326489122448891203c78f1c3460c162c50a14244070e1c3060a10204060808102040002850a142850a142850a142850a1426488901e3c78f1c3870e1a3058b162c509122448912244880e183060a142040810204081018202040803468d1a3468d1a3468d1a3468d1a3464c99305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3060c183060b162c58b162c50a142850a142848910204070e183060c18285080c1820404000264c993264c993264c993264c993264c9932448911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b366cd1a3464c172c58a942648911203c78f1c3468c182c50a12244070c18305081018306080802850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70e1a3468c183060c183058b142448810203870e1c3860c183050810183040810102000002c58b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468d1a3058b162850a142848810204070c142850a10183060c182040810100000003060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a14204060808020408102040810204081020408102040810204081020408101e3868d1a3460b162c58b142850912204080e183060c14203060c1010204080204081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468c162c50a12204070e1c3870e1c3050a10203060c183040408102040002850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952a50a1324448101e3868c183058a12244080e18305080c18306080801c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c1010000000204081020408102040810204081020408102040810204081020408101e3c78f1c3468c182c50a1224408101c3870c14285080c18204040001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183058b162c50a1428509101c3870c142850a10182040808100000002850a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a14285091224488101c3870c183060c18284081018202040801a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058b1428488101c3860a14203060810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3460c183060b14284880e183050a1018304040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c30508101820204080122448912244891224489122448912244891224489122448912244891224489122448912244080e1c3050a14284060c18304081010200000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b142448912203870e18284080c10100000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c1420406080801020408102040810204081020408102040810204081020408102040810204081020408102040810204080e182850a10183060c1010204080162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a101820404000102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c3860a14204060c182040400012244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058a12204070c1420406080800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870c18285080c1820404000122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428408101820204080102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1420304040800c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18204040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428406080800810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040608080060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18306080800408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408080020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[29,24,23,36,16,17,11,17,16,13,5,7,4,6,0,5,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,5,0,6,4,7,5,13,16,17,11,17,16,36,23,24,29]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-2,-2,-3,-3,-3,-3,-4,-5,-5,-5,-5,-5,-5,-5,-5,-4,-3,-3,-3,-3,-2,-2,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x400000000000000000000000000000020000000000000000000000000000000000000002000000000000000000000000000000000000020000000000000000000002000000000000000000000000000000500000000000000000420000000000000000000000000000400000000000000020000000004000000000000000000000000000000002000000200000100020000000020002400000010000000000000000000000620000000002000010004000002000420000020002000102000000000100404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 64)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 64, ∃ s : Finset (Fin 64), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack64
end

noncomputable section
namespace H2MidPack66
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x1ffffef7fb9af43d60000000000000000fffff7f1f7190e5000000000000000007ffffdfb5ea6b0a000000000000000003ffffd5bf0d6310800000000000000001fffdefce520c62200000000000000000ffffff7f5e73b58000000000000000007ffff16e7104c62000000000000000003fff7f90a1435ac000000000000000001fdadef40cca12c0000000000000000005fbf985721ce120000000000000000007bfc83acea7b500000000000000000003f7fd4cf34ca520000000000000000001fab6b509234880000000000000000000ffd2b1a5415ac0000000000000000000567986319ca520000000000000000000178859d4e59c400000000000000000001f11c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x64c98b05eb96ac56a94a84e992a446890a03e78f1d386cd1a3260b962a50992244480f1e3c70d1a3060b14244080e1c3870e18284060c10202015ab56a94a84e992a446890a03e78e9c3668c982e5cb15284c91120408101e3868c162c50910204080e183060a142850a101820408081000000056ad5ab54a54274c95223448501f3c74e1b3464c172c58a942648890203c70e1a3460b1424488101c3870c14284080c1020408101020000000013a74e9d3a64a911a24280f9e3a70d9a3260b962a509932448891203c78e1a3058a122448912203870c1828408102030408102020408102000004a952a54a95223448501f3c74e1b3464c172c58a942648911203c70d183060b142448910203870e183060c1830508102040608102040408102017af5ebd7af5eb96ac56a94a84e992a446890a03e78e9c3668c982e5cb15284c911204078f1c3460b162c50910204070c14284060c1020200000468d1a3468d1a3448501f3c74e1b3464c172c54a132444810204078f1c3468c162850a12203870e1c3060c183060a14284060c183040408102011a3468d1a3468d1a24280f9e3a70d9a3260b962a54a13244480f1c3468d183060c182c58a142850a122440810204070c18285080c18204040003e7cf9f3e7cf9f3e7cf1d386cd193060b962c54a94264c911203c78e1a3058b142850a142850910204070c183050a10204081018306081010000f1e3c78f1e3c78f1e3c78e9d386cd19305cb962a5099222408101e3870e1c3868d183058a122448810204080e182850a10182040810202040804081020408102040810203e78e9c386cd19305cb152850a13264c9932648890203c78e1a3468c162850912204080e18284080c102020400000010a142850a142850a142850a03e78e9c366cd19305cb15284c9122244810203c70e1c3460b142850910203870e182850a10203060c10202040803264c993264c993264c993264c172c54a132648911224078f1c3468c182c50a122440810204070e1c3060c142850a10183040810102040800000e1c3870e1c3870e1c3870e1c386cd19305cb15284c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040003060c183060c183060c183060c182e5cb162a50a142648890204078e1c3870e1a3060c182c50a142848810203860a14284080c18304080810200c183060c183060c183060c183060c182e5cb15284c99326489122448891203c78f1c3460c162c50a14244070e1c3060a10204060808102040002850a142850a142850a142850a142850992224078f1e3c70e1c3868c162c58b1424489122448912203860c182850810204081020406080810200c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183060c182c58b162c58b142850a142850a1224408101c3860c183060a1420306081010000993264c993264c993264c993264c993264c9932448911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3468d19305cb162a50992244480f1e3c70d1a3060b1428489101c3060c14204060c1820200a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3868d1a3060c183060c162c50912204080e1c3870e183060c14204060c10204040800000b162c58b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3468c162c58a142850a1220408101c3050a14284060c183060810204040000000c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a1420406080802040810204081020408102040810204081020408102040810204078e1a3468d182c58b162c50a142448810203860c18305080c18304040810200810204081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3058b1428488101c3870e1c3870c14284080c183060c10102040810000a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a94284c911204078e1a3060c162848910203860c14203060c182020070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c101000000020408102040810204081020408102040810204081020408102040810204078f1e3c70d1a3060b142848910204070e1c3050a142030608101000078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c162c58b142850a14244070e1c3050a14284060810202040000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142448912204070e1c3060c183060a102040608081020068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c162c50a12204070e18285080c1820408101000068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70d183060c182c50a12203860c14284060c101020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c305081018202040801224489122448912244891224489122448912244891224489122448912244891224489122448910203870c142850a10183060c1020404080000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c50912244880e1c3860a102030404000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c14204060808010204081020408102040810204081020408102040810204081020408102040810204081020408102040810203860a14284060c1830404081020058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a10182040400010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070e1828508101830608101000048912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1628488101c305081018202003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3060a1420306081010000489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1020406080810200408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285080c10102003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060810100002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101820200183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830608080040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810202000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[39,29,26,22,17,33,13,14,9,12,12,12,5,6,5,5,1,5,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,5,1,5,5,6,5,12,12,12,9,14,13,33,17,22,26,29,39]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-2,-2,-3,-3,-4,-4,-5,-5,-5,-5,-5,-6,-6,-6,-6,-5,-5,-5,-5,-5,-4,-4,-3,-3,-2,-2,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x20000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000400000000000000000000000400000000000000000000000000000020000000000000000000000000000000000000002000000000020000000000000000100000000020000002000000000000002000000000000000000000000000000500000000000000000420000020000000000004000002000400000000000000020000000024000000000000000000020000000000102000000202000100020000000020002400000010000004020002000004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 66)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 66, ∃ s : Finset (Fin 66), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack66
end

noncomputable section
namespace H2MidPack68
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x7ffffefee1b5690840000000000000003ffffffdf6b61cc520000000000000001ffffef77b9ad43d60000000000000000fffff7f1f7190e5000000000000000007ffffdfb5a26b0a000000000000000003ffffd4bd0d6310800000000000000001fefdebce520c62200000000000000000ffffff3b5e73b58000000000000000007fef714a7104c62000000000000000003ffd7710a1435ac000000000000000001fdadeb40cca12c0000000000000000005fbf985721ce120000000000000000007bfc83acea7b500000000000000000001d3b14cf34ca520000000000000000000f216b509234880000000000000000000ff52b1a5415ac0000000000000000000523986319ca520000000000000000000158859d4e59c400000000000000000001711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x58b15aa52a13a64a911a24280f9e3a70d9a3260b962c54a13244480f1e3868c183060c162850910203870c18284080c18304081020404081020400060c182f5cb562b54a54274c95223448501f3c74e1b3464c172c54a1426488901e3c70d1a3060b142848810204080e182850a10183060c102020408060c18305eb96ac56a94a84e992a446890a03e78e9c386cd193060b962a54a1324448901e3870e1a3060b162848910203870e1c3860a10183040808056ad5ab56a94a84e992a446890a03e78e9c3668c982e5cb15284c91120408101e3868c162c50910204080e183060a142850a101820408081000000052a54a952a54274c95223448501f3c74e1b3464c172c54a1426488901e3870d183058b142448810204070e1c3050a102030408102040408000000004a952a54a952a446890a03e78e9c3668c982e58a942648891204078f1e3870d182c50a122448912203870c182840810203040810202040810200000468d1a3468d1a3448501f3c74e1b3668c982e58a95284c911224080f1c3460c182c50912244080e1c3860c183060c142040810182040810102040805ab56ad5ab56ad5ab15aa52a13a64a911a24280f9e3a70d9a3260b962a54a942648911204078f1c3460b162c50910204070c14284060c10202000003e7cf9f3e7cf9f3e7cf1d386cd19305cb152a50992224480f1c3870e1a3460c182c58a14284880e1c3870c183060c182850a10183060c101020408040810204081020408101f3c74e1b3464c172c54a14264c911204078e1a3468d183060c182c58a142850a122440810204070c18285080c18204040003c78f1e3c78f1e3c78f1e3a70d9a3260b972c54a94284c912224078e1c3468c162c50a142850a1424408101c3060c142840810204060c18204040003c78f1e3c78f1e3c78f1e3c78e9d386cd19305cb962a5099222408101e3870e1c3868d183058a122448810204080e182850a10182040810202040804081020408102040810204080f9e3a70e1b3464c172c54a14284c993264c992224080f1e3868d1a3058a142448810203860a1020304080810000000366cd9b366cd9b366cd9b366cd9b3464c182e5cb962a50a1324489122244810203c70e1c3460b142850910203870e182850a10203060c10202040802a54a952a54a952a54a952a54a952a50992224489020408101e3c70d1a3060b14284891020408101c3870c183050a14284060c10204040810200000366cd9b366cd9b366cd9b366cd9b3668c982e58a94264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002c58b162c58b162c58b162c58b162c58a952850a13264c99222408101e3870e1c3868c183060b142850a12204080e182850a10203060c10202040802e5cb972e5cb972e5cb972e5cb972e5cb972c58a95284c99326489122448891203c78f1c3460c162c50a14244070e1c3060a1020406080810204000264c993264c993264c993264c993264c99324488901e3c78f1c3870e1a3058b162c509122448912244880e183060a142040810204081018202040803264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c183060b162c58b162c50a142850a142848910204070e183060c18285080c1820404000264c993264c993264c993264c993264c993264c9932448911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd1a3464c172c58a942648911203c78f1c3468c182c50a12244070c18305081018306080802850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70e1a3468c183060c183058b142448810203870e1c3860c183050810183040810102000002c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468d1a3058b162850a142848810204070c142850a10183060c182040810100000003060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a142040608080204081020408102040810204081020408102040810204081020408101e3868d1a3460b162c58b142850912204080e183060c14203060c10102040802040810204081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468c162c50a12204070e1c3870e1c3050a10203060c183040408102040002850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952a50a1324448101e3868c183058a12244080e18305080c18306080801c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c10100000002040810204081020408102040810204081020408102040810204081020408101e3c78f1c3468c182c50a1224408101c3870c14285080c18204040001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183058b162c50a1428509101c3870c142850a10182040808100000002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285091224488101c3870c183060c18284081018202040801a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058b1428488101c3860a14203060810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3460c183060b14284880e183050a1018304040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c305081018202040801224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c3050a14284060c18304081010200000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b142448912203870e18284080c10100000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c14204060808010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080e182850a10183060c1010204080162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a1018204040001020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c3860a14204060c1820404000122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058a12204070c1420406080800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870c18285080c18204040001224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284081018202040801020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1420304040800c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18204040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040608080060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060808004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408080020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[28,35,34,26,20,18,14,29,8,11,7,9,10,8,2,5,2,4,0,4,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,4,0,4,2,5,2,8,10,9,7,11,8,29,14,18,20,26,34,35,28]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-2,-2,-3,-3,-4,-5,-5,-5,-5,-5,-6,-6,-6,-6,-6,-6,-5,-5,-5,-5,-5,-4,-3,-3,-2,-2,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000002000000000400002000000000000000000400000000000000000000000000000020020000000000000004000000000000002000002000000004022000000000000000100000000020000002000020000010002000000000000000000000010004000500000000000000000420000020002000000004000002000400000000000010020000002024000021000004002000020004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 68)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 68, ∃ s : Finset (Fin 68), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack68
end

noncomputable section
namespace H2MidPack70
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x1fffff6fbcf788ce22000000000000000ffffffdbbc8d435a00000000000000007ffffefee1a5680840000000000000003fffff7df6341cc520000000000000001ffffef76b9ad43d60000000000000000fff777d1e7190e5000000000000000007ffffd7b5a26b0a000000000000000003fffed4bc0d6310800000000000000001defdeace520c62200000000000000000ffffef3b5e73b58000000000000000007fef304a7104c62000000000000000003efc7610a1435ac000000000000000001f5ac6b40cca12c0000000000000000005f97985721ce120000000000000000007bdc83acea7b500000000000000000001d3314cf34ca520000000000000000000f216b509234880000000000000000000f252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x60c17ae5ab15aa52a13a64a911a24280f9e3a70d9b3464c982e58a94284c911204080f1c3460c162848810204070e1c3860a1428406081020404081020172e5cb562b54a54274c95223448501f3c74e1b3464c172c54a142648911203c78e1a3058b162850a14244080e1c3060c1830508101830404080000000054a952a52a13a64a911a24280f9e3a70d9a3260b962a50a13244480f1c3468c162850a1428488101c3870c18285080c18204081020408101020408100016ad5ab56ac56a94a84e992a446890a03e78e9c3668c982e5cb15284c912224078e1a3460b162c58a122440810204080e182850a10183060c10202040805ebd7af5ebd72d58ad529509d325488d121407cf1d386cd9a3260b972c54a142648911224078e1c3868c182c58a12244080e1c3870e18284060c10202013a74e9d3a74e992a446890a03e78e9c366cd193060b962a54a1324448101e3c78f1c3460b162c50910204080e183060a142850a101820408081000000050a142850a14284e992a446890a03e78e9c3668c982e58a94264c912224078e1c3460c162c5091220408101c3870c14284080c1020408101020000000011a3468d1a3468d1a24280f9e3a70d9a3260b962a5099224448101e3c70e1c3468c1628489122448912203870c18284081020304081020204081020000042850a142850a1428501f3c78e9c3668d19305cb152850992224080f1e3870d183060b142448910203870e183060c18305081020406081020404081020162c58b162c58b162c58ad529509d325488d121407cf1d386cd193260b962a54a942648911204078f1c3460b162c50910204070c14284060c10202000003a74e9d3a74e9d3a74e9d386cd19305cb15284c992224078f1e3868d1a3468d183060b162850a12203870e1c3060c183060a14284060c18304040810200e9d3a74e9d3a74e9d3a74e9c3668c98305cb15284c91224488901e3c70d1a3468d183060c182c58a142850a122440810204070c18285080c1820404000366cd9b366cd9b366cd9b366cd19305cb162a54a13264891120408101e3870d1a3058b142850a142850910204070c183050a10204081018306081010000e1c3870e1c3870e1c3870e1c3870d9b3464c172c54a95285099222408101e3870e1c3868d183058a122448810204080e182850a10182040810202040803e7cf9f3e7cf9f3e7cf9f3e7cf9f3c74e1b3668c982e5cb152850a13264c9932648890203c78e1a3468c162850912204080e18284080c10202040000000d1a3468d1a3468d1a3468d1a3468d1a3260b972c58b152850a1324489122244810203c70e1c3460b142850910203870e182850a10203060c10202040802a54a952a54a952a54a952a54a952a54a9426488912240810204078f1c3468c182c50a122440810204070e1c3060c142850a10183040810102040800000c183060c183060c183060c183060c18305cb152850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952850a14284c9932648890204078e1c3870e1a3060c182c50a142848810203860a14284080c18304080810200b972e5cb972e5cb972e5cb972e5cb972e5cb972c58a95284c99326489122448891203c78f1c3460c162c50a14244070e1c3060a1020406080810204000244891224489122448912244891224489122448912224078f1e3c70e1c3868c162c58b1424489122448912203860c182850810204081020406080810200c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183060c182c58b162c58b142850a142850a1224408101c3860c183060a1420306081010000993264c993264c993264c993264c993264c993264c9932448911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3468d19305cb162a50992244480f1e3c70d1a3060b1428489101c3060c14204060c1820200a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3868d1a3060c183060c162c50912204080e1c3870e183060c14204060c10204040800000b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3468c162c58a142850a1220408101c3050a14284060c183060810204040000000c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a14204060808020408102040810204081020408102040810204081020408102040810204078e1a3468d182c58b162c50a142448810203860c18305080c183040408102008102040810204081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3058b1428488101c3870e1c3870c14284080c183060c10102040810000a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a94284c911204078e1a3060c162848910203860c14203060c182020070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c1010000000204081020408102040810204081020408102040810204081020408102040810204078f1e3c70d1a3060b142848910204070e1c3050a142030608101000078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c162c58b142850a14244070e1c3050a14284060810202040000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142448912204070e1c3060c183060a102040608081020068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c162c50a12204070e18285080c1820408101000068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70d183060c182c50a12203860c14284060c101020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c3050810182020408012244891224489122448912244891224489122448912244891224489122448912244891224489122448910203870c142850a10183060c1020404080000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c50912244880e1c3860a102030404000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c142040608080102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810203860a14284060c1830404081020058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a101820404000102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070e18285081018306081010000489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1628488101c305081018202003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3060a14203060810100004891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a10204060808102004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285080c10102003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060810100002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142840608080081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101820200183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18306080800408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810202000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[32,30,21,28,31,20,16,13,10,25,5,7,6,6,8,6,1,3,0,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,0,3,1,6,8,6,6,7,5,25,10,13,16,20,31,28,21,30,32]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-2,-2,-2,-3,-3,-4,-5,-5,-5,-5,-6,-6,-6,-6,-6,-6,-5,-5,-5,-5,-4,-3,-3,-2,-2,-2,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000020000000000000000000000002000000000020000000000000000000000100000000000000000000000000000020000000000000000000000040000000000000002100000000400002000000000000000000400000000000000000000000000000020020000040000020004000000000100002000002000000004022000100000000000122000000020050002000022000010002000000000200002000400010006000500020000000000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 70)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 70, ∃ s : Finset (Fin 70), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack70
end

noncomputable section
namespace H2MidPack72
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x7ffffc77fd8e31c042000000000000003ffffffebdbdef48dc000000000000001fffff6f9cf780ce22000000000000000ffffffdbbc8d435a00000000000000007fffdefee1a5680840000000000000003fffff79f6141cc520000000000000001ff7fea7699ad43d60000000000000000fdf7775167190e5000000000000000007ffffd7b5a26b0a000000000000000003ffbed43c0d6310800000000000000001defd48ce520c62200000000000000000ffffeb3b5e73b58000000000000000007fcf104a7104c62000000000000000002efc4610a1435ac000000000000000001f5ac6b40cca12c0000000000000000005f97985721ce120000000000000000003b9c83acea7b500000000000000000001d3314cf34ca520000000000000000000d216b509234880000000000000000000d252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x5ab562b54a54274c95223448501f3c74e1b3464c183060b962a54a13244480f1c3460c162850a14244070e1c3860a14285080c1020408102040808102040806eddbb66ad19b262c17ae5ab15aa52a13a64a911a24280f9e3a70d9a3464c982e58a95284c992224078f1c3460b16284880e1c3060c142850a1018304040005cb972e5ab15aa52a13a64a911a24280f9e3a70d9a3264c172e58a942648912224078f1e3868c162c509101c3870e1c3870e182850a10182040810102040805cb972e5cb562b54a54274c95223448501f3c74e1b3464c172c54a142648911203c78e1a3058b162850a14244080e1c3060c1830508101830404080000000052a54a952a54274c95223448501f3c74e1b3464c182e58a94284c911203c70d1a3058a142850a12204070e1c3060a14203060810204081020404081020400056ad5ab56ad5aa52a13a64a911a24280f9e3a70d9a3260b962a54a132444891203c70d183058a142850a122440810204080e182850a10183060c102020408056ad5ab56ad5ab54a54274c9522344890a03e78e9c3668c98305cb962c58a94264c91122408101e3870e1a3060b162848910203870e1c3860a10183040808048912244891224488d121407cf1e3a70d9a3264c172c58a94264c911204078f1c3870e1a3460b162c50910204080e183060a142850a101820408081000000050a142850a142850a13a64a911a24280f9e3a70d9a3260b962a5099324488901e3870d183058b142448810204070e1c3050a1020304081020404080000000042850a142850a142850a03e78e9c3668c982e58b15284c911224078f1c3868d1a3468c1628489122448912203870c1828408102030408102020408102000003c78f1e3c78f1e3c78f1e3a70d9b3464c172e58a942648891204078f1e3870e1c3460c182c50912244080e1c3860c183060c1420408101820408101020408056ad5ab56ad5ab56ad5ab56a94a84e992a446890a03e78e9c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c1020200000366cd9b366cd9b366cd9b366cd19305cb15284c912244480f1c3870e1a3468d1a3460c182c58a14284880e1c3870c183060c182850a10183060c10102040803468d1a3468d1a3468d1a3468d193260b962c54a132444810204078f1e3c70d1a3468d183060c182c58a142850a122440810204070c18285080c1820404000366cd9b366cd9b366cd9b366cd9b3464c172c58a95284c9922444810204078e1c3468c162c50a142850a1424408101c3060c142840810204060c18204040003870e1c3870e1c3870e1c3870e1c3870d9b3464c172c54a95285099222408101e3870e1c3868d183058a122448810204080e182850a10182040810202040803a74e9d3a74e9d3a74e9d3a74e9d3a74e9c3668d19305cb972c54a14284c993264c992224080f1e3868d1a3058a142448810203860a10203040808100000003468d1a3468d1a3468d1a3468d1a3468d1a3260b972c58b152850a1324489122244810203c70e1c3460b142850910203870e182850a10203060c10202040802850a142850a142850a142850a142850a14284c912224489020408101e3c70d1a3060b14284891020408101c3870c183050a14284060c102040408102000002e5cb972e5cb972e5cb972e5cb972e5cb972e58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a142850a13264c99222408101e3870e1c3868c183060b142850a12204080e182850a10203060c10202040802e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972c58a95284c99326489122448891203c78f1c3460c162c50a14244070e1c3060a102040608081020400024489122448912244891224489122448912244891224488901e3c78f1c3870e1a3058b162c509122448912244880e183060a142040810204081018202040803264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c183060b162c58b162c50a142850a142848910204070e183060c18285080c1820404000264c993264c993264c993264c993264c993264c993264c9932448911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd1a3464c172c58a942648911203c78f1c3468c182c50a12244070c18305081018306080802850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70e1a3468c183060c183058b142448810203870e1c3860c183050810183040810102000002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468d1a3058b162850a142848810204070c142850a10183060c182040810100000003060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a1420406080802040810204081020408102040810204081020408102040810204081020408101e3868d1a3460b162c58b142850912204080e183060c14203060c101020408020408102040810204081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468c162c50a12204070e1c3870e1c3050a10203060c183040408102040002850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952a50a1324448101e3868c183058a12244080e18305080c18306080801c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c101000000020408102040810204081020408102040810204081020408102040810204081020408101e3c78f1c3468c182c50a1224408101c3870c14285080c18204040001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058b162c50a1428509101c3870c142850a10182040808100000002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285091224488101c3870c183060c18284081018202040801a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058b1428488101c3860a14203060810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3460c183060b14284880e183050a1018304040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c3050810182020408012244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c3050a14284060c18304081010200000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b142448912203870e18284080c10100000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c142040608080102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080e182850a10183060c1010204080162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a10182040400010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c3860a14204060c18204040001224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058a12204070c1420406080800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870c18285080c182040400012244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142840810182020408010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1420304040800c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18204040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142840608080081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040608080060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830608080040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408080020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[27,44,27,28,18,22,26,16,15,9,6,22,4,5,5,5,6,5,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,5,6,5,5,5,4,22,6,9,15,16,26,22,18,28,27,44,27]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-2,-2,-2,-3,-4,-4,-4,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-4,-4,-4,-3,-2,-2,-2,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x4000000000000000000000002000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000400000000000000000004000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000100000000000000000020000000000000000000100000000020000000000000000000000002000000000020000000400000000000000100000000000000000002000000000022000000000000004000000040000020000010002100000000400002000000000000000000400000002000000000004000000000020020000040000020004000000000104002000002000000004022000100000000000122000000024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 72)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 72, ∃ s : Finset (Fin 72), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack72
end

noncomputable section
namespace H2MidPack74
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x1fffffffacb5644a1a400000000000000fffffffff5591495ac000000000000007ffffc77bd8631c042000000000000003ffffffebdbd6f48dc000000000000001fffff6f9ce780ce22000000000000000ffffffd3940d435a00000000000000007fffd6dce1a5680840000000000000003fffff79e6141cc520000000000000001ff6fea7699ad43d60000000000000000fdf7735167190e5000000000000000007ffeed4b5a26b0a000000000000000003dfbed43c0d6310800000000000000001deed48ce520c62200000000000000000f5f5eb3b5e73b58000000000000000007dc7104a7104c62000000000000000002eec4610a1435ac000000000000000001d5ac6b40cca12c0000000000000000005e17985721ce120000000000000000002b9c83acea7b500000000000000000001c3314cf34ca5200000000000000000005216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x60c17ae5ab15aa52a13a64a911a24280f9e3a70d9a3260b962a5099224448901e3c78e1c3460c162c50a12204080e1c3870c183050a10204081018204040810001a3468cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911204078f1c3868d182c58b142850a1224408101c3870c18285080c182040400056ad5ab54a54274c95223448501f3c74e1b3464c172c58b162a50993244480f1e3868c162c5091224489101c3870e182850a142030408102040810202040810201b366cd9b3568cd93160bd72d58ad529509d325488d121407cf1d386cd193260c172c54a142648911203c70e1a3460b16284880e1c3060c142850a1018304040005ab56ad5ab562b54a54274c95223448501f3c74e1b3464c182e58b15284c911224480f1c3870d182c58b14244070e1c3870e1c3860a1428406081020404081020152a54a952a54a54274c95223448501f3c74e1b3464c172c54a1324448101e3c78e1a3060c162c50a142850a14244080e1c3060c183050810183040408000000004c993264c993264a911a24280f9e3a70d9a3260b962a54a142648911204078e1a3468c162850a1428488101c3870c18285080c182040810204081010204081000152a54a952a54a9529509d325488d121407cf1d386cd19305cb15285099222408101e3868c183058a142850a122440810204080e182850a10183060c102020408054a952a54a952a54a94a84e992a446890a1407cf9e3a70d9a3260c172e58b162a509932444890204078e1c3868c182c58a12244080e1c3870e18284060c10202011a3468d1a3468d1a346890a03e78e9d386cd193060b962a54a132448911204078f1c3870e1a3460b162c50910204080e183060a142850a101820408081000000048912244891224489122446890a03e78e9c3668c982e58b15284c99222448101e3c78e1c3460c162c5091220408101c3870c14284080c10204081010200000000102040810204081020408101f3c74e1c3668c982e58b15284c911224078f1c3868d1a3468c1628489122448912203870c1828408102030408102020408102000003a74e9d3a74e9d3a74e9d3a74e1b3468c982e58b15284c99222448101e3c78e1c3870d183060b142448910203870e183060c1830508102040608102040408102013a74e9d3a74e9d3a74e9d3a74e992a4468d1224280f9e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000003264c993264c993264c993264c99305cb1528509922244891203c70e1c3868d1a3468d183060b162850a12203870e1c3060c183060a14284060c18304040810200c993264c993264c993264c993264c98305cb152a509922444810204078f1e3c70d1a3468d183060c182c58a142850a122440810204070c18285080c18204040003468d1a3468d1a3468d1a3468d1a3468c982e5cb162a54a13264891120408101e3870d1a3058b142850a142850910204070c183050a10204081018306081010000d1a3468d1a3468d1a3468d1a3468d1a3468c99305cb152a54a95285099222408101e3870e1c3868d183058a122448810204080e182850a10182040810202040803870e1c3870e1c3870e1c3870e1c3870e1c386cd9a3464c172e5cb152850a13264c9932648890203c78e1a3468c162850912204080e18284080c10202040000000c993264c993264c993264c993264c993264c99305cb162c58b152850a1324489122244810203c70e1c3460b142850910203870e182850a10203060c1020204080264c993264c993264c993264c993264c993264c99324488912240810204078f1c3468c182c50a122440810204070e1c3060c142850a10183040810102040800000b162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a952850a14284c9932648890204078e1c3870e1a3060c182c50a142848810203860a14284080c18304080810200b972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972c58a95284c99326489122448891203c78f1c3460c162c50a14244070e1c3060a10204060808102040002448912244891224489122448912244891224489122448912224078f1e3c70e1c3868c162c58b1424489122448912203860c182850810204081020406080810200c993264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183060c182c58b162c58b142850a142850a1224408101c3860c183060a1420306081010000993264c993264c993264c993264c993264c993264c993264c9932448911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3468d19305cb162a50992244480f1e3c70d1a3060b1428489101c3060c14204060c1820200a142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3868d1a3060c183060c162c50912204080e1c3870e183060c14204060c10204040800000b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3468c162c58a142850a1220408101c3050a14284060c183060810204040000000c183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a142040608080204081020408102040810204081020408102040810204081020408102040810204078e1a3468d182c58b162c50a142448810203860c18305080c1830404081020081020408102040810204081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3058b1428488101c3870e1c3870c14284080c183060c10102040810000a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a94284c911204078e1a3060c162848910203860c14203060c182020070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c10100000002040810204081020408102040810204081020408102040810204081020408102040810204078f1e3c70d1a3060b142848910204070e1c3050a142030608101000078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c162c58b142850a14244070e1c3050a14284060810202040000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142448912204070e1c3060c183060a102040608081020068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c162c50a12204070e18285080c1820408101000068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70d183060c182c50a12203860c14284060c101020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c30508101820204080122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448910203870c142850a10183060c1020404080000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c50912244880e1c3860a102030404000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c1420406080801020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810203860a14284060c1830404081020058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a1018204040001020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070e182850810183060810100004891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1628488101c305081018202003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3060a142030608101000048912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a102040608081020040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285080c10102003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060810100002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428406080800810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101820200183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060808004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810202000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[30,35,23,40,23,19,14,19,22,14,10,6,5,19,3,4,4,5,5,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,5,5,4,4,3,19,5,6,10,14,22,19,14,19,23,40,23,35,30]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-3,-3,-3,-4,-4,-4,-4,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-5,-4,-4,-4,-4,-3,-3,-3,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x4000000000000000000000002000000000000000000000004000000000000000000000000000000000000002000000000000000000000000000000400000000020000000004000000000000000000000000000000000000000000000006000000000000000002000000000000000000000000000000100020000000000000020002000000000000000100000000020004000200000000000000002000000004020002000400000000000000100400000002000000002000000000022000000002000004000014040000020002010002100400000400022002000004000010000400000206000000020004000002000020020000040002020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 74)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 74, ∃ s : Finset (Fin 74), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack74
end

noncomputable section
namespace H2MidPack76
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x7fffffbf6d6ace7739800000000000003fffff7d5dcf611c23200000000000001fffffffa4b5244a1a400000000000000fffffffff5591495ac000000000000007ffffc37bd8631c042000000000000003ffff7febdb16f48dc000000000000001ffbff6b90a780ce22000000000000000ffff7dd3940d435a00000000000000007fffd6dca1a5680840000000000000003dfff779a6141cc520000000000000001fd6fca7699ad43d60000000000000000fdf7731167190e5000000000000000007f7eed4b5a26b0a0000000000000000035fbad43c0d6310800000000000000001dee908ce520c62200000000000000000f575eb3b5e73b58000000000000000003dc3104a7104c62000000000000000002ec84610a1435ac000000000000000001d5ac6b40cca12c0000000000000000001e17985721ce12000000000000000000239c83acea7b500000000000000000000c3314cf34ca5200000000000000000005216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x6eddb3568cd93160bd72d58ad529509d325488d121407cf9e3a70d9a3264c172e58a9528509922444890203c70e1c3460b162c50910203860a142840608102020000062c58b05eb96ac56a94a84e992a446890a03e78e9c366cd19305cb162a54a142648891203c70e1c3460b142848810204080e1c3870c142040810203060c18202040805cb972e5ab15aa52a13a64a911a24280f9e3a70d9a3260b962a50992224080f1e3c70e1c3468c162c50a122448810203870e1c3060c1428408102040608101020400068d1a3468cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911204078f1c3868d182c58b142850a1224408101c3870c18285080c182040400054a952a54a94a84e992a446890a03e78e9c3668c982e58a952a54a94264c911203c78e1a3058b142448912244070e1c3860a14285080c10204081020408081020408066cd9b366cd9b262c17ae5ab15aa52a13a64a911a2428501f3c74e1b3464c172e58b15284c912224080f1c3870e1a3460b16284880e1c3060c142850a10183040400050a142850a14284e992a446890a03e78f1d386cd19305cb15285099224448901e3870e1a3468d1a3060b162c509101c3870e1c3870e182850a101820408101020408050a142850a1428509d325488d121407cf1d386cd193060b962a5099324448101e3c78e1a3060c162c50a142850a14244080e1c3060c183050810183040408000000004a952a54a952a54a95223448501f3c74e1b3464c172c54a14264c911224078f1c3460c182c58a142850a12204070e1c3060a1420306081020408102040408102040004e9d3a74e9d3a74e9d3a64a911a3448501f3c74e1b3464c172c58a94264c911203c78f1c3468c183058a142850a122440810204080e182850a10183060c102020408050a142850a142850a14284e992a446890a14080f9e3c74e1b3464c18305cb962c58a94264c91122408101e3870e1a3060b162848910203870e1c3860a101830408080448912244891224489122448501f3c74e1c3668c982e5cb15285099222448901e3c78f1c3870e1a3460b162c50910204080e183060a142850a1018204080810000000468d1a3468d1a3468d1a3468d121407cf1d3870d9a3260b962c54a132648891204078f1e3870d183058b142448810204070e1c3050a102030408102040408000000003c78f1e3c78f1e3c78f1e3c78f1d3870d9b3464c172c54a942648911224078f1c3868d1a3468c1628489122448912203870c182840810203040810202040810200000366cd9b366cd9b366cd9b366cd9b3464c182e58a94284c91122408101e3c78f1e3870e1c3460c182c50912244080e1c3860c183060c142040810182040810102040804c993264c993264c993264c993264c9522344890a14080f9e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000002e5cb972e5cb972e5cb972e5cb972e5cb962a509932444810204080f1c3870e1a3468d1a3460c182c58a14284880e1c3870c183060c182850a10183060c10102040802e5cb972e5cb972e5cb972e5cb972e5cb962c54a1326488912240810204078f1e3c70d1a3468d183060c182c58a142850a122440810204070c18285080c18204040003468d1a3468d1a3468d1a3468d1a3468d1a3260b972c58a95284c9922444810204078e1c3468c162c50a142850a1424408101c3060c142840810204060c18204040003264c993264c993264c993264c993264c993264c99305cb152a54a95285099222408101e3870e1c3868d183058a122448810204080e182850a1018204081020204080366cd9b366cd9b366cd9b366cd9b366cd9b366cd9a3468d19305cb972c54a14284c993264c992224080f1e3868d1a3058a142448810203860a10203040808100000003060c183060c183060c183060c183060c183060c18305cb162c58b152850a1324489122244810203c70e1c3460b142850910203870e182850a10203060c1020204080264c993264c993264c993264c993264c993264c993264c912224489020408101e3c70d1a3060b14284891020408101c3870c183050a14284060c102040408102000002c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a952a54a142850a13264c99222408101e3870e1c3868c183060b142850a12204080e182850a10203060c10202040802e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972c58a95284c99326489122448891203c78f1c3460c162c50a14244070e1c3060a1020406080810204000244891224489122448912244891224489122448912244891224488901e3c78f1c3870e1a3058b162c509122448912244880e183060a142040810204081018202040803264c993264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c183060b162c58b162c50a142850a142848910204070e183060c18285080c1820404000264c993264c993264c993264c993264c993264c993264c993264c9932448911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd1a3464c172c58a942648911203c78f1c3468c182c50a12244070c18305081018306080802850a142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70e1a3468c183060c183058b142448810203870e1c3860c183050810183040810102000002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468d1a3058b162850a142848810204070c142850a10183060c182040810100000003060c183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a14204060808020408102040810204081020408102040810204081020408102040810204081020408101e3868d1a3460b162c58b142850912204080e183060c14203060c1010204080204081020408102040810204081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468c162c50a12204070e1c3870e1c3050a10203060c183040408102040002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952a50a1324448101e3868c183058a12244080e18305080c18306080801c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c1010000000204081020408102040810204081020408102040810204081020408102040810204081020408101e3c78f1c3468c182c50a1224408101c3870c14285080c18204040001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058b162c50a1428509101c3870c142850a10182040808100000002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285091224488101c3870c183060c18284081018202040801a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058b1428488101c3860a14203060810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3460c183060b14284880e183050a1018304040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c30508101820204080122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c3050a14284060c18304081010200000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b142448912203870e18284080c10100000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c1420406080801020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080e182850a10183060c1010204080162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a101820404000102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c3860a14204060c182040400012244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058a12204070c1420406080800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870c18285080c1820404000122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428408101820204080102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1420304040800c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18204040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428406080800810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040608080060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18306080800408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408080020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[43,33,26,35,20,36,19,18,12,16,20,12,9,7,5,18,2,3,4,4,4,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,4,4,3,2,18,5,7,9,12,20,16,12,18,19,36,20,35,26,33,43]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-2,-3,-3,-3,-4,-5,-5,-5,-5,-6,-6,-6,-7,-7,-7,-8,-8,-7,-7,-7,-6,-6,-6,-5,-5,-5,-5,-4,-3,-3,-3,-2,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x2000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000400000004000000000000000000000002000020000000000000000004000002000000000000000020000000000000002000000000000000000000000400000400000000020000000004000000000420000000000000000000000000000000000006000000000002000002000000000000002000000000200000100020000000000000020002000000000000000100000000020004000200000400000000002200000004020002000400000000000000100410000002000020002400000100022000002002000004000014040020020002010002100420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 76)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 76, ∃ s : Finset (Fin 76), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack76
end

noncomputable section
namespace H2MidPack78
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x1fffffbf7f4b78d234880000000000000fffffddf3fcc7384a7000000000000007fffffbf6d6ac67739800000000000003fffff7d5dce601c23200000000000001ffffdffa435044a1a400000000000000fffffffdf5591495ac000000000000007ffefc37bc8631c042000000000000003ffff7feb5b16f48dc000000000000001ffbff6b90a780ce22000000000000000fffb7cd0940d435a00000000000000002fedd290a1a5680840000000000000003dfff779a6141cc520000000000000001fd6fca7699ad43d60000000000000000fde7611167190e500000000000000000777ced4b5a26b0a0000000000000000035fbad43c0d63108000000000000000019ee108ce520c62200000000000000000f515eb3b5e73b58000000000000000002cc3104a7104c62000000000000000002e484610a1435ac000000000000000001d5ac6b40cca12c0000000000000000000e17985721ce12000000000000000000239c83acea7b500000000000000000000c3314cf34ca5200000000000000000005216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x68d19b262c17ae5ab15aa52a13a64a911a24280f9e3c74e1b3464c182e58a942648891204080f1e3868d182c50912244880e1c3060c142850a10183040810102040800001a3468cd93160bd72d58ad529509d325488d121407cf1e3a70d9b3464c172c58b15284c911203c70e1c3460c183058a12244880e183060c182850a10203060c10100000006cd9b366ad19b262c17ae5ab15aa52a13a64a911a24280f9e3c74e1b3464c182e58b1528509932444890203c78e1a3468d182c58b14244080e182850a10182040808000017af5ebd7ae5ab15aa52a13a64a911a24280f9e3a70d9a3264c172c54a14264c912224078f1c3460c182c50912244070e1c3870e1c3870c142040810203060c182020408056ad5ab56ad529509d325488d121407cf1d386cd193060b962a50992224078e1c3468d183060c182c50a122440810204080e1c3870c183050a102040810182040408100019b366cd9b366c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a95284c911204078f1c3868d182c58b142850a1224408101c3870c18285080c182040400050a142850a14284e992a446890a03e78e9c3668d19305cb152850a14284c912224078e1c3460b14285091224489101c3870e182850a14203040810204081020204081020193264c993264c993160bd72d58ad529509d325488d1214080f9e3a70d9a3260b962c54a94264c912224080f1c3870e1a3460b16284880e1c3060c142850a10183040400050a142850a142850a13a64a911a24280f9e3c74e1b3464c172c54a142648911224078e1c3868d1a3468c182c58b14244070e1c3870e1c3860a1428406081020404081020122448912244891224488d121407cf1d386cd19305cb962a54a132444810203c70e1a3468d1a3060c162c50a142850a14244080e1c3060c183050810183040408000000003a74e9d3a74e9d3a74e9d3a70e1b3464c172c54a94264c911204078f1e3870d1a3460c183060b162850a1428488101c3870c18285080c18204081020408101020408100013a74e9d3a74e9d3a74e9d3a64a911a3448501f3c74e1b3464c172c58a94264c911203c78f1c3468c183058a142850a122440810204080e182850a10183060c102020408050a142850a142850a142850a13a64a911a242850203e78f1d386cd193060c172e58b162a509932444890204078e1c3868c182c58a12244080e1c3870e18284060c1020200f9f3e7cf9f3e7cf9f3e7cf9f3e78e9c3668c99305cb152a54a13244889020408101e3c78f1c3870e1a3460b162c50910204080e183060a142850a101820408081000000042850a142850a142850a142850a1407cf1e3a70d9b3464c172c58b15284c99222448101e3c78e1c3460c162c5091220408101c3870c14284080c102040810102000000000f1e3c78f1e3c78f1e3c78f1e3c78f1d3870d9b3464c172c54a942648911224078f1c3868d1a3468c1628489122448912203870c1828408102030408102020408102000003264c993264c993264c993264c993264c172e5cb15284c9922240810204078f1e3c78e1c3870d183060b142448910203870e183060c1830508102040608102040408102012244891224489122448912244891224488d1214080f9f3c78f1e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000002a54a952a54a952a54a952a54a952a54a952a50a1324489112040810203c70e1c3868d1a3468d183060b162850a12203870e1c3060c183060a14284060c18304040810200b162c58b162c58b162c58b162c58b162c58b152a5099224488912240810204078f1e3c70d1a3468d183060c182c58a142850a122440810204070c18285080c18204040003468d1a3468d1a3468d1a3468d1a3468d1a3468c982e5cb162a54a13264891120408101e3870d1a3058b142850a142850910204070c183050a10204081018306081010000c183060c183060c183060c183060c183060c183060c18305cb152a54a95285099222408101e3870e1c3868d183058a122448810204080e182850a1018204081020204080366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3668d1a3464c172e5cb152850a13264c9932648890203c78e1a3468c162850912204080e18284080c10202040000000c183060c183060c183060c183060c183060c183060c18305cb162c58b152850a1324489122244810203c70e1c3460b142850910203870e182850a10203060c1020204080264c993264c993264c993264c993264c993264c993264c99324488912240810204078f1c3468c182c50a122440810204070e1c3060c142850a10183040810102040800000b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a952a54a952850a14284c9932648890204078e1c3870e1a3060c182c50a142848810203860a14284080c18304080810200b972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972c58a95284c99326489122448891203c78f1c3460c162c50a14244070e1c3060a102040608081020400024489122448912244891224489122448912244891224489122448912224078f1e3c70e1c3868c162c58b1424489122448912203860c182850810204081020406080810200c993264c993264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183060c182c58b162c58b142850a142850a1224408101c3860c183060a1420306081010000993264c993264c993264c993264c993264c993264c993264c993264c9932448911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3468d19305cb162a50992244480f1e3c70d1a3060b1428489101c3060c14204060c1820200a142850a142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3868d1a3060c183060c162c50912204080e1c3870e183060c14204060c10204040800000b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3468c162c58a142850a1220408101c3050a14284060c183060810204040000000c183060c183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a1420406080802040810204081020408102040810204081020408102040810204081020408102040810204078e1a3468d182c58b162c50a142448810203860c18305080c18304040810200810204081020408102040810204081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3058b1428488101c3870e1c3870c14284080c183060c10102040810000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a94284c911204078e1a3060c162848910203860c14203060c182020070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c101000000020408102040810204081020408102040810204081020408102040810204081020408102040810204078f1e3c70d1a3060b142848910204070e1c3050a142030608101000078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c162c58b142850a14244070e1c3050a14284060810202040000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142448912204070e1c3060c183060a102040608081020068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c162c50a12204070e18285080c1820408101000068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70d183060c182c50a12203860c14284060c101020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c305081018202040801224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448910203870c142850a10183060c1020404080000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c50912244880e1c3860a102030404000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c14204060808010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810203860a14284060c1830404081020058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a10182040400010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070e1828508101830608101000048912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1628488101c305081018202003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3060a1420306081010000489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1020406080810200408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285080c10102003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060810100002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101820200183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830608080040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810202000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[35,37,39,28,18,31,16,32,15,12,6,13,17,7,6,6,3,14,0,1,3,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,3,1,0,14,3,6,6,7,17,13,6,12,15,32,16,31,18,28,39,37,35]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-2,-3,-3,-3,-3,-4,-4,-4,-5,-5,-6,-6,-6,-6,-6,-7,-7,-6,-6,-6,-6,-6,-5,-5,-4,-4,-4,-3,-3,-3,-3,-2,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000004002000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000010000000002000000400000404000000000000000000000002000020000004000000000004000002000000000000000020000000000000002020000000000000000000000400000400000000020000000004000002000420000000000100000000000000000000000006000000000002000002020020000000002104000000200002100020000000000000020002000000000400000100000000020004000200102400000000002200020004020402000420000010000000120414000102000422022400002104022024012002000004100014040120020002010002120420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 78)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 78, ∃ s : Finset (Fin 78), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack78
end

noncomputable section
namespace H2MidPack80
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x7fffff5f6f9e272808520000000000003fffffffbe7bda56948c0000000000001fffffbf7d4b58d234880000000000000fffffddf3fcc7384a7000000000000007fffffbf6d68c27739800000000000003fffff751dc6601c23200000000000001ffdfdfea435044a1a400000000000000fffffbfdf1591495ac000000000000007dfefc36948631c042000000000000003ffff7deb5b16f48dc000000000000001ffbff6b90a780ce22000000000000000fffb5cd0940d435a00000000000000002fedd290a1a56808400000000000000039dfe739a6141cc520000000000000001fd2b8a7699ad43d60000000000000000fde5611167190e500000000000000000777cad4b5a26b0a0000000000000000035b0ad43c0d63108000000000000000011c6108ce520c62200000000000000000f515eb3b5e73b58000000000000000002cc3104a7104c62000000000000000000a484610a1435ac00000000000000000095ac6b40cca12c0000000000000000000e17985721ce12000000000000000000239c83acea7b500000000000000000000c3314cf34ca5200000000000000000005216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x64c98b05eb96ac56a94a84e992a446890a03e78e9c366cd1a3260b962a54a1326488901e3870e1a3058a142850912244070c183050a102040810204080c183060c102020408072e5cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668d19305cb152a54a1324448901e3868d182c58a142848910203860c1428508101830608102040400064c993262c17ae5ab15aa52a13a64a911a24280f9e3a70e1b3464c172c58a942648891204078f1e3870d183058b142448912203870c183050a14284060c1020404081020000068d1a3468cd93160bd72d58ad529509d325488d121407cf1e3a70d9b3464c172c58b15284c911203c70e1c3460c183058a12244880e183060c182850a10203060c101000000068d1a3468d19b262c17ae5ab15aa52a13a64a911a24280f9e3a70e1b3464c172c58a94284c912224480f1e3870e1c3460c183060b162c50910203860a142840608102020000058b162c58b162b54a54274c95223448501f3c74e1b3464c172c58a94264c9122244891203c70e1a3058b162c50912244070e1c3870e1c3870c142040810203060c182020408052a54a952a54a9509d325488d121407cf1e3a70d9a3260b972c54a13244480f1e3870d1a3460c183060b1428489102040810203870e1c3060c1428408102040608101020400062c58b162c58b162c17ae5ab15aa52a13a64a911a24280f9e3a70e1b3464c172c54a1426488901e3c78f1c3868d182c58b142850a1224408101c3870c18285080c18204040004891224489122448911a24280f9f3c74e1b3464c172e58a94264889122448901e3c70d1a3060c162c50a142448912244070e1c3860a14285080c10204081020408081020408062c58b162c58b162c58b05eb96ac56a94a84e992a446890a03e7cf1d386cd1a3260b962c54a94264c912224080f1c3870e1a3460b16284880e1c3060c142850a10183040400050a142850a142850a14284e992a446890a03e78f1d386cd19305cb15285099224448901e3870e1a3468d1a3060b162c509101c3870e1c3870e182850a1018204081010204080468d1a3468d1a3468d1a346890a03e78e9c3668c982e58b1528509932444810203c70e1a3468d1a3060c162c50a142850a14244080e1c3060c183050810183040408000000003a74e9d3a74e9d3a74e9d3a74e9c386cd19305cb152a5099324448101e3c78e1c3468d183060c182c58a142850a12204070e1c3060a142030608102040810204040810204000468d1a3468d1a3468d1a3468d1a242810203e78e9d386cd19305cb152a54a132448911203c78f1c3468c183058a142850a122440810204080e182850a10183060c10202040804a952a54a952a54a952a54a952a5488d121407cf1e3a74e9c386cd9a3260c18305cb962c58a94264c91122408101e3870e1a3060b162848910203870e1c3860a1018304080803c78f1e3c78f1e3c78f1e3c78f1e3c74e1b3464c182e58a942850993244889020408101e3c78f1c3870e1a3460b162c50910204080e183060a142850a101820408081000000040810204081020408102040810204080f9e3a74e1b3468c982e58a952a50a132648891204078f1e3870d183058b142448810204070e1c3050a102030408102040408000000003468d1a3468d1a3468d1a3468d1a3468d193060b972c54a94264c9932648911224078f1c3868d1a3468c1628489122448912203870c1828408102030408102020408102000002c58b162c58b162c58b162c58b162c58b162a54a95284c912244889020408101e3c78f1e3870e1c3460c182c50912244080e1c3860c183060c1420408101820408101020408048912244891224489122448912244891224488d1214080f9f3c78f1e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000002a54a952a54a952a54a952a54a952a54a952a54a94284c9122444810204080f1c3870e1a3468d1a3460c182c58a14284880e1c3870c183060c182850a10183060c10102040802850a142850a142850a142850a142850a142850a14284c99224488912240810204078f1e3c70d1a3468d183060c182c58a142850a122440810204070c18285080c18204040003060c183060c183060c183060c183060c183060c18305cb972c58a95284c9922444810204078e1c3468c162c50a142850a1424408101c3060c142840810204060c18204040003060c183060c183060c183060c183060c183060c183060c18305cb152a54a95285099222408101e3870e1c3868d183058a122448810204080e182850a1018204081020204080366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9a3468d19305cb972c54a14284c993264c992224080f1e3868d1a3058a142448810203860a10203040808100000003060c183060c183060c183060c183060c183060c183060c18305cb162c58b152850a1324489122244810203c70e1c3460b142850910203870e182850a10203060c1020204080264c993264c993264c993264c993264c993264c993264c993264c912224489020408101e3c70d1a3060b14284891020408101c3870c183050a14284060c102040408102000002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a142850a13264c99222408101e3870e1c3868c183060b142850a12204080e182850a10203060c10202040802e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972c58a95284c99326489122448891203c78f1c3460c162c50a14244070e1c3060a10204060808102040002448912244891224489122448912244891224489122448912244891224488901e3c78f1c3870e1a3058b162c509122448912244880e183060a142040810204081018202040803264c993264c993264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c183060b162c58b162c50a142850a142848910204070e183060c18285080c1820404000264c993264c993264c993264c993264c993264c993264c993264c993264c9932448911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd1a3464c172c58a942648911203c78f1c3468c182c50a12244070c18305081018306080802850a142850a142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70e1a3468c183060c183058b142448810203870e1c3860c183050810183040810102000002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468d1a3058b162850a142848810204070c142850a10183060c182040810100000003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a142040608080204081020408102040810204081020408102040810204081020408102040810204081020408101e3868d1a3460b162c58b142850912204080e183060c14203060c10102040802040810204081020408102040810204081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468c162c50a12204070e1c3870e1c3050a10203060c183040408102040002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952a50a1324448101e3868c183058a12244080e18305080c18306080801c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c10100000002040810204081020408102040810204081020408102040810204081020408102040810204081020408101e3c78f1c3468c182c50a1224408101c3870c14285080c18204040001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058b162c50a1428509101c3870c142850a10182040808100000002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285091224488101c3870c183060c18284081018202040801a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058b1428488101c3860a14203060810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3460c183060b14284880e183050a1018304040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c305081018202040801224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c3050a14284060c18304081010200000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b142448912203870e18284080c10100000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c14204060808010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080e182850a10183060c1010204080162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a1018204040001020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c3860a14204060c1820404000122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058a12204070c1420406080800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870c18285080c18204040001224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284081018202040801020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1420304040800c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18204040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040608080060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060808004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408080020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[31,42,30,35,33,22,15,27,10,28,12,8,5,10,14,5,6,4,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,4,6,5,14,10,5,8,12,28,10,27,15,22,33,35,30,42,31]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5,-5,-6,-6,-6,-6,-6,-6,-6,-6,-6,-6,-5,-5,-5,-4,-4,-4,-4,-3,-3,-2,-2,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x4000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000010000020000000004002000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000020004200000000000000010000000002000000400000404000000000000000000000002000020000004000000020004010002000004000000000020002000000000002020000000000000020000000400000400000000022000000004000002000420000000000100000004010000000020000006000000001002020002022020000000002104000004200002120020000400002020020006000002000400000130000400020004010204102420000000002200020004220412000421002010002000120414000102000422022400002104022024012002000004100014040120020002010002120420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 80)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 80, ∃ s : Finset (Fin 80), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack80
end

noncomputable section
namespace H2MidPack82
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x1fffffffff994ef380650000000000000ffffff7dffe7396f3bd40000000000007fffff5f6b9e260808520000000000003fffffffbe7b5a56948c0000000000001fffffbf7d4b58d234880000000000000fffff5df3fcc5384a7000000000000007fffffbd6d60c27739800000000000003fffff750dc6601c23200000000000001fedfd7ea435044a1a400000000000000fffff9bd71591495ac000000000000007dfefc36148631c042000000000000003ffff7deb5b16f48dc000000000000001ff37f4390a780ce22000000000000000fffb5cd0940d435a00000000000000002fed5290a1a56808400000000000000031dfc739a6141cc520000000000000001fc2b8a7699ad43d60000000000000000ede1611167190e5000000000000000007734ad4b5a26b0a0000000000000000035b0ad43c0d63108000000000000000011c6108ce520c62200000000000000000f515eb3b5e73b58000000000000000000cc3104a7104c62000000000000000000a484610a1435ac00000000000000000095ac6b40cca12c0000000000000000000e17985721ce12000000000000000000239c83acea7b500000000000000000000c3314cf34ca5200000000000000000005216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x70e1bb66ad19b262c17ae5ab15aa52a13a64a911a24280f9e3a70d9a3260b962a509922448890204078f1c3870d182c58a12203870e1828408102040810204060810202040000001fbf7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e9d325488d1224280f9e3a70d9a3260b962c58a94264c99222408101e3c70d1a3058a12244880e18305080c10202040005ebd7af5cb562b54a54274c95223448501f3c74e1b3464c182e5cb15284c912224080f1e3868c183058a1220408101c3870c142850a1428408102040810203060c18304080810201c3870e1c376cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c982e58a942850992224080f1c3868d182c58a142848910203860c1428508101830608102040400064c993264c98b05eb96ac56a94a84e992a446890a03e78e9c386cd19305cb162a5099222448101e3c78e1c3460c162c50912244880e1c3060c142850a1018304081010204080000193264c993264c582f5cb562b54a54274c95223448501f3c78e9d386cd1a3260b962a54a9426488901e3868d1a3058b162c50a12244880e183060c182850a10203060c101000000064c993264c993262c17ae5ab15aa52a13a64a911a24280f9e3a70d9a3464c172c58a95284c99222448101e3870e1c3870d183060c182c58b14244080e182850a10182040808000015ab56ad5ab56ad5aa52a13a64a911a24280f9e3a70d9a3260b962a54a1324488912040810203c70e1a3058b162c50912244070e1c3870e1c3870c142040810203060c18202040804e9d3a74e9d3a74e9d325488d121407cf9e3a74e1b3464c172c58a95284c911203c78e1c3468d183060c182c50a122440810204080e1c3870c183050a1020408101820404081000172e5cb972e5cb972e5cb562b54a54274c95223448501f3c74e1b3464c99305cb962a5099324488901e3c78f1c3868d182c58b142850a1224408101c3870c18285080c1820404000468d1a3468d1a3468d1a3448501f3c78e9c3668c982e58b15284c9112040810203c70e1a3060c183058b14285091224489101c3870e182850a1420304081020408102020408102018b162c58b162c58b162c58b05eb96ac56a94a84e992a446890a03e7cf1d386cd1a3260b962c54a94264c912224080f1c3870e1a3460b16284880e1c3060c142850a10183040400048912244891224489122448911a24280f9e3a70d9b3668c99305cb15284c9122244891224078e1c3868d1a3468c182c58b14244070e1c3870e1c3860a142840608102040408102011a3468d1a3468d1a3468d1a346890a03e78e9c3668c982e58b1528509932444810203c70e1a3468d1a3060c162c50a142850a14244080e1c3060c183050810183040408000000003870e1c3870e1c3870e1c3870e1c386cd9a3260b962a50a132448891204078f1e3870d1a3460c183060b162850a1428488101c3870c18285080c18204081020408101020408100010a142850a142850a142850a142850a03e7cf9f3c74e1c3668c982e58a952a54a132448911203c78f1c3468c183058a142850a122440810204080e182850a10183060c1020204080489122448912244891224489122448911a24280f9e3a74e9d3a70e1b3668c983060c172e58b162a509932444890204078e1c3868c182c58a12244080e1c3870e18284060c1020200e1c3870e1c3870e1c3870e1c3870e1c386cd193260b972c54a13264c993244889020408101e3c78f1c3870e1a3460b162c50910204080e183060a142850a10182040808100000003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3a70d9b3464c18305cb162a54a94284c99222448101e3c78e1c3460c162c5091220408101c3870c14284080c102040810102000000000d1a3468d1a3468d1a3468d1a3468d1a3468d193060b972c54a94264c9932648911224078f1c3868d1a3468c1628489122448912203870c1828408102030408102020408102000002c58b162c58b162c58b162c58b162c58b162c58a952a54a1324489122240810204078f1e3c78e1c3870d183060b142448910203870e183060c18305081020406081020404081020122448912244891224489122448912244891224488d1214080f9f3c78f1e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000002850a142850a142850a142850a142850a142850a142850a1324489112040810203c70e1c3868d1a3468d183060b162850a12203870e1c3060c183060a14284060c18304040810200a142850a142850a142850a142850a142850a142850a14284c99224488912240810204078f1e3c70d1a3468d183060c182c58a142850a122440810204070c18285080c18204040003060c183060c183060c183060c183060c183060c183060c172e5cb162a54a13264891120408101e3870d1a3058b142850a142850910204070c183050a10204081018306081010000c183060c183060c183060c183060c183060c183060c183060c18305cb152a54a95285099222408101e3870e1c3868d183058a122448810204080e182850a1018204081020204080366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3668d1a3464c172e5cb152850a13264c9932648890203c78e1a3468c162850912204080e18284080c10202040000000c183060c183060c183060c183060c183060c183060c183060c18305cb162c58b152850a1324489122244810203c70e1c3460b142850910203870e182850a10203060c1020204080264c993264c993264c993264c993264c993264c993264c993264c99324488912240810204078f1c3468c182c50a122440810204070e1c3060c142850a10183040810102040800000b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952850a14284c9932648890204078e1c3870e1a3060c182c50a142848810203860a14284080c18304080810200b972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972c58a95284c99326489122448891203c78f1c3460c162c50a14244070e1c3060a1020406080810204000244891224489122448912244891224489122448912244891224489122448912224078f1e3c70e1c3868c162c58b1424489122448912203860c182850810204081020406080810200c993264c993264c993264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183060c182c58b162c58b142850a142850a1224408101c3860c183060a1420306081010000993264c993264c993264c993264c993264c993264c993264c993264c993264c9932448911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3468d19305cb162a50992244480f1e3c70d1a3060b1428489101c3060c14204060c1820200a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3868d1a3060c183060c162c50912204080e1c3870e183060c14204060c10204040800000b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3468c162c58a142850a1220408101c3050a14284060c183060810204040000000c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a14204060808020408102040810204081020408102040810204081020408102040810204081020408102040810204078e1a3468d182c58b162c50a142448810203860c18305080c183040408102008102040810204081020408102040810204081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870d1a3058b1428488101c3870e1c3870c14284080c183060c10102040810000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a94284c911204078e1a3060c162848910203860c14203060c182020070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c1010000000204081020408102040810204081020408102040810204081020408102040810204081020408102040810204078f1e3c70d1a3060b142848910204070e1c3050a142030608101000078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c162c58b142850a14244070e1c3050a14284060810202040000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142448912204070e1c3060c183060a102040608081020068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c162c50a12204070e18285080c1820408101000068d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70d183060c182c50a12203860c14284060c101020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c3050810182020408012244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448910203870c142850a10183060c1020404080000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c50912244880e1c3860a102030404000000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c142040608080102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810203860a14284060c1830404081020058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a101820404000102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070e18285081018306081010000489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1628488101c305081018202003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3060a14203060810100004891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a10204060808102004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285080c10102003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060810100002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142840608080081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101820200183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18306080800408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810202000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[37,53,24,38,28,30,28,18,12,23,7,26,8,7,4,8,12,4,5,3,0,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,3,5,4,12,8,4,7,8,26,7,23,12,18,28,30,28,38,24,53,37]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-2,-3,-3,-3,-4,-4,-5,-5,-5,-5,-6,-6,-6,-7,-7,-7,-7,-7,-7,-6,-6,-6,-5,-5,-5,-5,-4,-4,-3,-3,-3,-2,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x20000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000002000000000020000000000000000000000000000000000000000000000000000020000000000000000000000000000000004000000000000000000000000000000200000000000000000000400000000010000020000000004002000000000002000000000000000002000000000000000000400000000000000000000000000000000000400000000000000000000010030000000040000020004200002000000000010000000002000000400000404000000000000000000020002000020000014000000020004010002000004000000000020002000000000002420100000002000020000000400000400000000022000000004200002000420000002000100040004012000000420000206000400001002020002022420100400042504000004200002120020000400002020020006020002000400000130000400020004010204102420000000002200020004220412000421002010002000120414000102000422022400002104022024012002000004100014040120020002010002120420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 82)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 82, ∃ s : Finset (Fin 82), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack82
end

noncomputable section
namespace H2MidPack84
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x7fffff6b3f73b5894a0a8000000000003fffffffcbd6d52868508000000000001fffffffff194ef380650000000000000ffffff7dffe7396f3bd40000000000007ffffd5f6b9c260808520000000000003fffdfffae5b4a56948c0000000000001ffeff9f3d0a58d234880000000000000fffff5df3dcc5384a7000000000000007fffffbd6d60c27739800000000000003fffbf7509c6601c232000000000000017edf95e0035044a1a400000000000000ffbff9b571591495ac000000000000007dfadc32148631c0420000000000000035fff3d6b5b16f48dc000000000000001ff36f4390a780ce22000000000000000fffb18d0940d435a00000000000000002be51290a1a56808400000000000000031ddc739a6141cc520000000000000001fc2b8a7699ad43d60000000000000000edc1611167190e5000000000000000003734ad4b5a26b0a0000000000000000010b0ad43c0d63108000000000000000011c6108ce520c62200000000000000000f515eb3b5e73b58000000000000000000cc3104a7104c62000000000000000000a484610a1435ac00000000000000000095ac6b40cca12c0000000000000000000e17985721ce12000000000000000000239c83acea7b500000000000000000000c3314cf34ca5200000000000000000005216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x6ad5a3364c582f5cb562b54a54274c95223448501f3c78e9c386cd9a3264c982e58a94264c911204080f1c3468c162c50a1220408101c3870c182850a10203060c183060810102000006ad5ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a952a50a1324448101e3c70d1a3058b142848910204070e183060c18284080c183060c102020408102000006eddbb76cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c54a13244891222408101e3c70e1c3460b16284880e1c3860a1020408102040810182040808100000007efdfbf7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e9d325488d1224280f9e3a70d9a3260b962c58a94264c99222408101e3c70d1a3058a12244880e18305080c10202040005ab56ad5ab562b54a54274c95223448501f3c74e1b3464c182e5cb162a50992224480f1e3870d182c58b142440810204070e1c3050a142850a102040810204080c183060c102020408068d1a3468d1a3364c582f5cb562b54a54274c9522446890a03e78e9c3668c982e58b152a509922448891203c78e1a3460c182c58a142848910203860c142850810183060810204040005ab56ad5ab56ad58ad529509d325488d1214280f9e3a70d9a3260c182e58a94264c992224078f1c3870e1c3468c183058b142448912203870c183050a14284060c1020404081020000062c58b162c58b162c17ae5ab15aa52a13a64a911a24280f9e3a74e1c3668c99305cb152850a1324448101e3868d1a3058b162c50a12244880e183060c182850a10203060c101000000064c993264c993264c98b05eb96ac56a94a84e992a446890a03e78e9c3668d19305cb162a54a132648891204078e1c3870e1c3460c183060b162c50910203860a142840608102020000052a54a952a54a952a54a84e992a446890a03e78e9c3668d19305cb15285099222448101e3c78f1e3870e1a3058b162c50912244070e1c3870e1c3870c142040810203060c182020408042850a142850a142850a14080f9e3a70d9a3464c182e58a94264891222448101e3868c183060c183060c183060b1428489102040810203870e1c3060c1428408102040608101020400058b162c58b162c58b162c58ad529509d325488d1a24280f9e3a70d9a3260c182e58b15285099324488901e3c78f1c3868d182c58b142850a1224408101c3870c18285080c18204040004081020408102040810204080f9e3a70d9b3464c172c54a94284c912224078f1e3c78e1a3468c183060c162c50a142448912244070e1c3860a14285080c1020408102040808102040805ab56ad5ab56ad5ab56ad5ab56ac56ad52a52a13a64a911a24280f9e3a74e9c3668c993060b962c54a94264c912224080f1c3870e1a3460b16284880e1c3060c142850a101830404000468d1a3468d1a3468d1a3468d1a3448501f3c74e1b3468d193060b962c54a13244889122448901e3870e1a3468d1a3060b162c509101c3870e1c3870e182850a101820408101020408042850a142850a142850a142850a14280f9e3a70d9a3260b962a50a1324489122240810203c70e1a3468d1a3060c162c50a142850a14244080e1c3060c183050810183040408000000003264c993264c993264c993264c993264c98305cb962a50992244889120408101e3c78e1c3468d183060c182c58a142850a12204070e1c3060a1420306081020408102040408102040004081020408102040810204081020408101f3c78f1e3a70d9b3464c182e58a952a54a132448911203c78f1c3468c183058a142850a122440810204080e182850a10183060c10202040804891224489122448912244891224489122446890a03e78e9d3a74e9c386cd9a3260c18305cb962c58a94264c91122408101e3870e1a3060b162848910203870e1c3860a101830408080366cd9b366cd9b366cd9b366cd9b366cd9b3668c98305cb162a50993264c993244889020408101e3c78f1c3870e1a3460b162c50910204080e183060a142850a10182040808100000003a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e9c366cd193060c172c58a952a50a132648891204078f1e3870d183058b142448810204070e1c3050a102030408102040408000000002e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972c58b162c54a94264c9932648911224078f1c3868d1a3468c1628489122448912203870c1828408102030408102020408102000002c58b162c58b162c58b162c58b162c58b162c58b162a54a95284c912244889020408101e3c78f1e3870e1c3460c182c50912244080e1c3860c183060c14204081018204081010204080489122448912244891224489122448912244891224488d1214080f9f3c78f1e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000002850a142850a142850a142850a142850a142850a142850a14284c9122444810204080f1c3870e1a3468d1a3460c182c58a14284880e1c3870c183060c182850a10183060c10102040802850a142850a142850a142850a142850a142850a142850a14284c99224488912240810204078f1e3c70d1a3468d183060c182c58a142850a122440810204070c18285080c18204040003060c183060c183060c183060c183060c183060c183060c18305cb972c58a95284c9922444810204078e1c3468c162c50a142850a1424408101c3060c142840810204060c18204040003060c183060c183060c183060c183060c183060c183060c183060c18305cb152a54a95285099222408101e3870e1c3868d183058a122448810204080e182850a1018204081020204080366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9a3468d19305cb972c54a14284c993264c992224080f1e3868d1a3058a142448810203860a10203040808100000003060c183060c183060c183060c183060c183060c183060c183060c18305cb162c58b152850a1324489122244810203c70e1c3460b142850910203870e182850a10203060c1020204080264c993264c993264c993264c993264c993264c993264c993264c993264c912224489020408101e3c70d1a3060b14284891020408101c3870c183050a14284060c102040408102000002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a142850a13264c99222408101e3870e1c3868c183060b142850a12204080e182850a10203060c10202040802e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972c58a95284c99326489122448891203c78f1c3460c162c50a14244070e1c3060a102040608081020400024489122448912244891224489122448912244891224489122448912244891224488901e3c78f1c3870e1a3058b162c509122448912244880e183060a142040810204081018202040803264c993264c993264c993264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3060c183060b162c58b162c50a142850a142848910204070e183060c18285080c1820404000264c993264c993264c993264c993264c993264c993264c993264c993264c993264c9932448911203c78f1c3868d1a3468c183058a12204070e183060a10204080c10204080800000000366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd1a3464c172c58a942648911203c78f1c3468c182c50a12244070c18305081018306080802850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c70e1a3468c183060c183058b142448810203870e1c3860c183050810183040810102000002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162a54a14284c9922448891203c78e1c3460b142848810203860a14204060810102000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468d1a3058b162850a142848810204070c142850a10183060c182040810100000003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a1420406080802040810204081020408102040810204081020408102040810204081020408102040810204081020408101e3868d1a3460b162c58b142850912204080e183060c14203060c101020408020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101e3c70e1a3468c182c50a12204070e183050810183060810204040001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3468c162c50a12204070e1c3870e1c3050a10203060c183040408102040002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952a50a1324448101e3868c183058a12244080e18305080c18306080801c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868c183058b142850910204080e183060c14203060c101000000020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101e3c78f1c3468c182c50a1224408101c3870c14285080c18204040001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058b162c50a1428509101c3870c142850a10182040808100000002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1324448101e3868c183058b14284880e1830508101830404000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285091224488101c3870c183060c18284081018202040801a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058b1428488101c3860a14203060810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c162c58a122448910203870e18284081018202040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3460c183060b14284880e183050a1018304040801e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c3050810182020408012244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c3050a14284060c18304081010200000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428488101c3860a1018304081010204000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b142448912203870e18284080c10100000001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c142040608080102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080e182850a10183060c1010204080162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a142448910203860a10182040400010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c3860a14204060c18204040001224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183058a12204070c1420406080800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e18284080c10202040800e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870c18285080c182040400012244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142840810182020408010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c1420406080800a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1420304040800c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18204040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142840608080081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040608080060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830608080040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408080020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[34,34,34,51,20,33,22,27,26,16,8,20,6,22,8,7,3,8,11,4,5,0,0,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,5,4,11,8,3,7,8,22,6,20,8,16,26,27,22,33,20,51,34,34,34]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-2,-3,-3,-4,-4,-4,-5,-6,-6,-6,-6,-7,-7,-8,-8,-8,-8,-8,-8,-8,-8,-7,-7,-6,-6,-6,-6,-5,-4,-4,-4,-3,-3,-2,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000020000000020000000000000000000000000000004000000000000000000000000000000000020000000000000000004000010000000000000000000000000000000000000000000002100000000020000000000000004000000000000000000000000000000000000020000000000000000000000000000000004000000000420000000000000000020200000000000000000002400000000010000020000000004002000000000002000000020000010002000000000000000000400000000000000000004000000002000000400000000000004000000010030000000040000020004200002000020000010000004002000000402002404000000000100000020020002000420000014000000020004010002000104000004002020022000100000002420100000002002020004000420100400020000022100020024200012000420000002002100040024012020100520000206000400001002020002022420100400042504000004200002120020000400002020020006020002000400000130000400020004010204102420000000002200020004220412000421002010002000120414000102000422022400002104022024012002000004100014040120020002010002120420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 84)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 84, ∃ s : Finset (Fin 84), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack84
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

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro n par lo hi σ turn
  obtain ⟨t, ht⟩ := par
  interval_cases n
  · exact H2SwapTailCore.of_average σ (H2MidCond56.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack58.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack60.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack62.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack64.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack66.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack68.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack70.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack72.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack74.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack76.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack78.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack80.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack82.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack84.trials σ turn)
