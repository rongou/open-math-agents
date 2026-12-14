import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
namespace H2MidUnion
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2MidRow

def entries {n : ℕ} (l : Bool) (a c : Fin n) (B : Finset ℕ) :=
  (side l a c B).image (fun j => gap j c)

def price {n : ℕ} (a c : Fin n) (g : ℕ) (B : Finset ℕ) : ℕ :=
  let l:=entries true a c B
  let r:=entries false a c B
  let cap:=2*((n-g+1)/2)-1
  ((l∪r).card-cap)+((l∩r).card-cap)

private theorem sz_entries {n : ℕ} (l : Bool) (a c : Fin n) (B : Finset ℕ) :
    (entries l a c B).card=(side l a c B).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  have h:=(mem_filter.mp hi).2.1; have k:=(mem_filter.mp hj).2.1
  apply Fin.ext
  change gap i c=gap j c at eq; unfold gap at eq
  cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h k <;>
    change _ < _ at h k <;> omega

private theorem entry_diff {n : ℕ} (l : Bool) (a c : Fin n) (B O : Finset ℕ) :
    entries l a c (B\O)=entries l a c B \ O := by
  ext b; constructor
  · intro hit; obtain ⟨j,hj,rfl⟩:=mem_image.mp hit
    obtain ⟨ok,dir,mem⟩:=mem_filter.mp hj
    obtain ⟨inB,out⟩:=mem_sdiff.mp mem
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨j,mem_filter.mpr ⟨ok,dir,inB⟩,rfl⟩,out⟩
  · intro h; obtain ⟨inside,out⟩:=mem_sdiff.mp h
    obtain ⟨j,hj,rfl⟩:=mem_image.mp inside
    obtain ⟨ok,dir,mem⟩:=mem_filter.mp hj
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨ok,dir,mem_sdiff.mpr ⟨mem,out⟩⟩,rfl⟩

private theorem union_bound (L R O : Finset ℕ) (q : ℕ) (cap : O.card≤ q) :
    ((L∪R).card-q)+((L∩R).card-q) ≤ (L\O).card+(R\O).card := by
  have unionEq : (L\O)∪(R\O)=(L∪R)\O := by ext b; simp; tauto
  have interEq : (L\O)∩(R\O)=(L∩R)\O := by ext b; simp; tauto
  have total:=card_union_add_card_inter (L\O) (R\O)
  rw [unionEq,interEq] at total
  have sub (X : Finset ℕ) : X.card-q≤(X\O).card := by
    have h:=card_sdiff_add_card_inter X O
    have k : (X∩O).card≤ O.card := card_le_card inter_subset_right
    omega
  exact (Nat.add_le_add (sub _) (sub _)).trans_eq total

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
    (cap : ∀ g, ((B g).filter (fun b=> ((g.val^2+b^2:ℕ):ℤ)∈colors p)).card ≤ 2*((n-g.val+1)/2)-1)
    (enough : 3*(allowed (p 0)).card < ∑ g, price (p 0) (p g) g.val (B g)) :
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
  have count (g : Fin n) : price a (p g) g.val (B g) ≤ (G g).card := by
    have dis : Disjoint (side true a (p g) (F g)) (side false a (p g) (F g)) := by
      apply disjoint_left.mpr
      intro j x y
      exact (show j< p g from (mem_filter.mp x).2.1).not_gt
        (show p g< j from (mem_filter.mp y).2.1)
    have eq : (G g).card=(side true a (p g) (F g)).card+(side false a (p g) (F g)).card := by
      unfold G J
      rw [card_image_of_injective _ p.symm.injective,card_union_of_disjoint dis]
    rw [eq,←sz_entries,←sz_entries]
    dsimp [F]; rw [entry_diff,entry_diff]
    exact union_bound _ _ (O g) _ (cap g)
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


end H2MidUnion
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
namespace H2MidPop
open Finset H2IntervalReplay

theorem bit_compat (m k : ℕ) : bit m k=m.testBit k := by
  rw [bit,←Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero]

def coef (m k : ℕ) := ((m >>> (4*k)) %16)
def pop (table : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,m => coef table (m%256)+pop table k (m>>>8)

private theorem add_prefix (m a k : ℕ) : prefixCount m (a+k)=prefixCount m a+prefixCount (m>>> a) k := by
  induction k with
  | zero=> simp [prefixCount]
  | succ k h=>
    change prefixCount m (a+k)+(bit m (a+k)).toNat=prefixCount m a+(prefixCount (m>>> a) k+(bit (m>>> a) k).toNat)
    rw [h,bit_compat,bit_compat,Nat.testBit_shiftRight,Nat.add_assoc]

private theorem mod_prefix (m : ℕ) (k : ℕ) (h : k≤8) : prefixCount (m%256) k=prefixCount m k := by
  induction k with
  | zero=> rfl
  | succ k ih=>
    have e : (m%256).testBit k=m.testBit k := by
      change (m%2^8).testBit k=_; rw [Nat.testBit_mod_two_pow]; simp [show k<8 by omega]
    simp only [prefixCount,bit_compat,ih (by omega),e]

theorem prefix_pop (table : ℕ) (look : ∀ i : Fin 256,coef table i.val=prefixCount i.val 8)
    (m k : ℕ) : prefixCount m (8*k)=pop table k m := by
  induction k generalizing m with
  | zero=> rfl
  | succ k ih=>
    rw [show 8*(k+1)=8+8*k by omega,add_prefix,ih,pop,look ⟨m%256,Nat.mod_lt _ (by decide)⟩,mod_prefix _ _ (by decide)]

theorem card_pop (table m : ℕ) (look : ∀ i : Fin 256,coef table i.val=prefixCount i.val 8) :
    (lengths 64 m).card=pop table 8 m := by
  have h:=lengths_le_card m (show 63<64 by decide)
  have eq : (lengths 64 m).filter (fun z=> z≤63)=lengths 64 m := by
    ext z; simp only [mem_filter,and_iff_left_iff_imp]
    exact fun hz=> by have := mem_range.mp (mem_filter.mp hz).1; omega
  rw [eq] at h; exact h.trans (prefix_pop table look m 8)

def masked (m k : ℕ) := m ^^^ (m &&& (1 <<< k))
theorem bit_masked (m b k : ℕ) : (masked m k).testBit b=true ↔ m.testBit b=true ∧ b≠k := by
  simp only [masked,Nat.testBit_xor,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases e : b=k
  · subst b; cases H : m.testBit k <;> simp [H]
  · have d : k≠b := Ne.symm e
    cases H : m.testBit b <;> simp [H,d,e]

def columns (n a : ℕ) :=
  let base:=masked (masked ((1<<<n)-1) a) (n-1-a)
  if n%2=0 then base else masked base ((n-1)/2)

theorem bit_columns {n : ℕ} (hn : 0< n) (a j : ℕ) : (columns n a).testBit j=true ↔
    j< n ∧ j≠a ∧ j≠n-1-a ∧ 2*j≠n-1 := by
  unfold columns
  by_cases e : n%2=0
  · rw [if_pos e,bit_masked,bit_masked,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; omega
  · rw [if_neg e,bit_masked,bit_masked,bit_masked,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; omega

end H2MidPop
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
namespace H2MidUnionMasks
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidUnion H2MidPop H2MidPackReplay H2MidCondReplay H2IntervalReplay

private theorem allowed_nat {n : ℕ} (a j : Fin n) : j∈allowed a ↔
    j.val≠a.val ∧ j.val≠n-1-a.val ∧ 2*j.val≠n-1 := by
  simp only [allowed,mem_filter,mem_univ,true_and,ne_eq,Fin.ext_iff,Fin.val_rev]
  have :=a.isLt;have :=j.isLt;omega

private theorem allowed_rev {n : ℕ} (a j : Fin n) : j.rev∈allowed a ↔j∈allowed a := by
  rw [allowed_nat,allowed_nat,Fin.val_rev]; have :=j.isLt;have :=a.isLt;omega

private theorem natural_entry {n : ℕ} (a j : Fin n) : (columns n a.val).testBit j.val=true ↔ j∈allowed a := by
  rw [bit_columns (by have :=a.isLt;omega),allowed_nat]; simp [j.isLt]

theorem left {n : ℕ} (a c : Fin n) (A : Finset ℕ) (pos : ∀ b∈A,0< b) (b : ℕ) :
    b∈entries true a c A ↔ b∈A ∧ (columns n a.val).testBit (n-1-c.val+b)=true := by
  constructor
  · intro h; obtain ⟨j,hj,rfl⟩:=mem_image.mp h
    obtain ⟨ok,less,leg⟩:=mem_filter.mp hj;change j< c at less
    have ar : j.rev.val=n-1-c.val+gap j c := by rw [Fin.val_rev];unfold gap; have :=j.isLt;have :=c.isLt;change _< _ at less;omega
    exact ⟨leg,ar ▸ (natural_entry a j.rev).mpr ((allowed_rev a j).mpr ok)⟩
  · rintro ⟨hb,on⟩;have bp:=pos b hb
    have f:=c.isLt
    have lim:=(bit_columns (by omega) a.val _).mp on
    let j:Fin n:=⟨c.val-b,by omega⟩
    have less : j< c := by change c.val-b< c.val;omega
    have ar : j.rev.val=n-1-c.val+b := by simp only [j,Fin.val_rev];omega
    have leg : gap j c=b := by simp only [gap,j];omega
    have ok : j∈allowed a := (allowed_rev a j).mp ((natural_entry a j.rev).mp (ar.symm ▸ on))
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨ok,less,leg ▸ hb⟩,leg⟩

theorem right {n : ℕ} (a c : Fin n) (A : Finset ℕ) (pos : ∀ b∈A,0< b) (b : ℕ) :
    b∈entries false a c A ↔ b∈A ∧ (columns n a.val).testBit (c.val+b)=true := by
  constructor
  · intro h; obtain ⟨j,hj,rfl⟩:=mem_image.mp h
    obtain ⟨ok,less,leg⟩:=mem_filter.mp hj;change c< j at less
    have ar : j.val=c.val+gap j c := by unfold gap;change _< _ at less;omega
    exact ⟨leg,ar ▸ (natural_entry a j).mpr ok⟩
  · rintro ⟨hb,on⟩;have bp:=pos b hb
    have lim:=(bit_columns (by have :=c.isLt;omega) a.val _).mp on
    let j:Fin n:=⟨c.val+b,lim.1⟩
    have less : c< j := by change c.val< c.val+b;omega
    have leg : gap j c=b := by simp only [gap,j];omega
    have ok : j∈allowed a := (natural_entry a j).mp on
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨ok,less,leg ▸ hb⟩,leg⟩

def costs (table n a base g c : ℕ) : ℕ :=
  let keep:=masked base (diff a c)
  let legal:=columns n a
  let l:=legal >>> (n-1-c)
  let r:=legal >>> c
  let cap:=2*((n-g+1)/2)-1
  (pop table 8 (keep &&& (l|||r))-cap)+(pop table 8 (keep &&& (l&&&r))-cap)

theorem price_costs {n : ℕ} (a c : Fin n) (g base table : ℕ)
    (look : ∀ i : Fin 256,coef table i.val=prefixCount i.val 8)
    (pos : ∀ b∈lengths 64 base,0< b) :
    price a c g ((lengths 64 base).erase (gap a c))=costs table n a.val base g c.val := by
  let A:=(lengths 64 base).erase (gap a c)
  let keep:=masked base (diff a.val c.val)
  let l:=columns n a.val >>> (n-1-c.val)
  let r:=columns n a.val >>> c.val
  have leg (b : ℕ) (hb:b∈A) := pos b (mem_erase.mp hb).2
  have inA (b : ℕ) : b∈A ↔ b<64 ∧ keep.testBit b=true := by
    simp only [A,keep,mem_erase,lengths,mem_filter,mem_range,bit_compat,bit_masked,diff,gap];tauto
  have unionEq : entries true a c A∪entries false a c A=lengths 64 (keep &&& (l|||r)) := by
    ext b; simp only [mem_union,left a c A leg,right a c A leg,inA,lengths,mem_filter,mem_range,
      bit_compat,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true,l,r,Nat.testBit_shiftRight];tauto
  have interEq : entries true a c A∩entries false a c A=lengths 64 (keep &&& (l&&&r)) := by
    ext b; simp only [mem_inter,left a c A leg,right a c A leg,inA,lengths,mem_filter,mem_range,
      bit_compat,Nat.testBit_and,Bool.and_eq_true,l,r,Nat.testBit_shiftRight];tauto
  change (entries true a c A∪entries false a c A).card-_+((entries true a c A∩entries false a c A).card-_) = _
  rw [unionEq,interEq,card_pop _ _ look,card_pop _ _ look];rfl

end H2MidUnionMasks
end

noncomputable section
namespace H2MidDiagonal
open H2IntervalReplay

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

theorem clean_unique {Y g b a c : ℕ} (bp : 0< b) (bg : b≤ g) (gy : g< Y)
    (ap : 0< a) (ay : a< Y) (cp : 0< c) (cy : c< Y) (eq : a^2+c^2=g^2+b^2)
    (clean : (scan (Y-1)).collisions.testBit (g^2+b^2)=false) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  rcases le_total c a with h | h
  · exact Or.inl (unique_ordered bp bg (by omega) cp h (by omega) eq clean)
  · obtain ⟨r,s⟩ := unique_ordered bp bg (by omega) ap h (by omega)
      ((Nat.add_comm _ _).trans eq) clean
    exact Or.inr ⟨s,r⟩

end H2MidDiagonal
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
namespace H2MidUnionFast
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidUnion H2MidPop H2MidPackReplay H2MidCondReplay H2MidCondFast H2IntervalReplay H2MidPackFast

def legOK (n M : ℕ) (m : Array ℕ) := every n fun g=> every 64 fun b=>!(bits m g).testBit b ||
  (decide (0< b ∧ b≤ g) && !M.testBit (g^2+b^2))

def bound (n a table : ℕ) (m : Array ℕ) (u v : ℕ) := every n fun g=> every n fun c=>
  !compat n a g c || decide (coeff n u a g+coeff n v a c≤
    (H2MidUnionMasks.costs table n a (bits m g) g c:ℤ)+H2MidUnionMasks.costs table n a (bits m (n-1-g)) (n-1-g) (n-1-c))

private theorem at_index {n : ℕ} {f : ℕ→Bool} (h : every n f=true) (i : Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

private theorem total_coeff (n a u : ℕ) : rowTotal n a u=∑ k : Fin n,coeff n u a k.val := by
  have h (j : ℕ) : ((List.range j).map (coeff n u a)).sum=∑ k∈range j,coeff n u a k := by
    induction j with
    | zero=> simp
    | succ j ih=> simp [List.range_succ,sum_range_succ,ih]
  unfold rowTotal;rw [h];symm;apply sum_bij (fun i _=> i.val)
  · intro i _;exact mem_range.mpr i.isLt
  · intro i hi j hj eq;exact Fin.ext eq
  · intro k hk;exact ⟨⟨k,mem_range.mp hk⟩,mem_univ _,rfl⟩
  · intro i _;rfl

private theorem allowable {n : ℕ} (hn : 3< n) (a : Fin n) (ac : 2*a.val≠n-1) : (allowed a).card≤ n-2-n%2 := by
  let m:Fin n:=⟨(n-1)/2,by omega⟩
  let base:Finset (Fin n):={a,a.rev}
  let bad:=if n%2=0 then base else insert m base
  have ar : a≠a.rev := by intro eq;have e:=congrArg Fin.val eq;rw [Fin.val_rev] at e;have :=a.isLt;omega
  have bs : base.card=2 := by simp [base,ar,Finset.card_insert_of_notMem]
  have bc : bad.card=2+n%2 := by
    by_cases even:n%2=0
    · simp [bad,even,bs]
    · have par:n%2=1 := by omega
      have ma : m≠a := by intro eq; have v:=congrArg Fin.val eq;change (n-1)/2=a.val at v;omega
      have mr : m≠a.rev := by intro eq;have v:=congrArg Fin.val eq;change (n-1)/2=a.rev.val at v;rw [Fin.val_rev] at v;have :=a.isLt;omega
      have notin:m∉base := by simp [base,ma,mr]
      simp [bad,par,notin,bs,Finset.card_insert_of_notMem]
  have sub : allowed a⊆univ\bad := by
    intro j hj;obtain ⟨d,o,k⟩:=(mem_filter.mp hj).2
    apply mem_sdiff.mpr ⟨mem_univ _,?_⟩
    by_cases even:n%2=0
    · simpa [bad,even,base] using And.intro d o
    · have jm : j≠m := by
        intro eq;subst j;apply k;apply Fin.ext;rw [Fin.val_rev];change (n-1)/2=n-((n-1)/2+1);omega
      simp [bad,even,base,jm,d,o]
  have h:=card_sdiff_add_card_inter (univ:Finset (Fin n)) bad
  rw [univ_inter,card_univ,Fintype.card_fin,bc] at h
  exact (card_le_card sub).trans (by omega)

theorem replay {n M : ℕ} [NeZero n] (hn:3< n) (m:Array ℕ) (table u v :ℕ)
    (collision:(scan (n-1)).collisions=M) (legs:legOK n M m=true)
    (look:every 256 (fun z=> H2MidPop.coef table z==prefixCount z 8)=true)
    (db:∀ a:Fin n,2*a.val≠n-1 → bound n a.val table m u v=true)
    (sr:∀ a:Fin n,2*a.val≠n-1 → surplus n a.val u v=true)
    (p:Equiv.Perm (Fin n)) (turn:Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s,legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  let a:=p 0
  have comm:=H2MidPinned.comm turn
  have center : 2*a.val≠n-1 := by
    intro bad
    have fixed : a=a.rev := by apply Fin.ext; rw [Fin.val_rev]; have :=a.isLt; omega
    change p 0=(p 0).rev at fixed; rw [←comm] at fixed
    have fail:=congrArg Fin.val (p.injective fixed);simp [Fin.val_rev] at fail;omega
  let B (g:Fin n):=lengths 64 (bits m g.val)
  let A (g:Fin n):=(B g).erase (gap a (p g))
  have checks (g:Fin n) (b:ℕ) (hb:b∈B g) : 0< b ∧ b≤ g.val ∧ M.testBit (g.val^2+b^2)=false := by
    obtain ⟨inside,on⟩:=mem_filter.mp hb
    rw [bit_compat] at on
    have h:=at_index (at_index legs g) (⟨b,mem_range.mp inside⟩:Fin 64)
    simpa only [on,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',and_assoc] using h
  have uni (g:Fin n) : H2IntervalCertificate.Protected g (B g) := by
    intro b hb r s rp rn sp sn eq
    obtain ⟨bp,bg,clean⟩:=checks g b hb
    exact H2MidDiagonal.clean_unique bp bg g.isLt rp rn sp sn eq (by rwa [collision])
  have costEq (g:Fin n) : price a (p g) g.val (A g)=H2MidUnionMasks.costs table n a.val (bits m g.val) g.val (p g).val := by
    apply H2MidUnionMasks.price_costs
    · intro k;exact beq_iff_eq.mp (at_index look k)
    · intro b hb;exact (checks g b hb).1
  apply H2MidUnion.trials hn p turn A (fun g b hb=>⟨(checks g b (mem_erase.mp hb).2).1,(checks g b (mem_erase.mp hb).2).2.1⟩)
    (fun g b hb=> uni g b (mem_erase.mp hb).2) (fun g=> H2MidPinned.pinned_cap p turn g (B g) (uni g))
  change 3*(allowed a).card < ∑ g,price a (p g) g.val (A g)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 3 (allowable hn a center))
  simp_rw [costEq]
  apply H2MidRow.dual p turn (fun g c=> H2MidUnionMasks.costs table n a.val (bits m g.val) g.val c.val)
    (fun g=> coeff n u a.val g.val) (fun c=> coeff n v a.val c.val)
  · intro g
    have equ (r:Fin n) : g=r ↔ p g=p r := p.apply_eq_iff_eq.symm
    have e0:=equ 0; have eN:=equ (0:Fin n).rev;have eM:=equ g.rev
    rw [comm] at eN eM
    simp only [Fin.ext_iff,Fin.val_rev,Fin.val_zero,Nat.zero_add] at e0 eN eM
    have a0 : g.val=0 ↔ (p g).val=a.val := e0
    have aN : g.val=n-1 ↔ (p g).val=n-1-a.val := by dsimp [a];omega
    have aM : 2*g.val=n-1 ↔ 2*(p g).val=n-1 := by have :=g.isLt;have :=(p g).isLt;omega
    have bool (i j k l:ℕ) (eq:i=j ↔ k=l) : (i==j)=(k==l) := by
      by_cases h:i=j
      · simp [h,eq.mp h]
      · have z:k≠l:=fun x=> h (eq.mpr x);simp [h,z]
    have same : compat n a.val g.val (p g).val=true := by
      simp only [compat,Bool.and_eq_true,beq_iff_eq];exact ⟨⟨bool _ _ _ _ a0,bool _ _ _ _ aN⟩,bool _ _ _ _ aM⟩
    have k:=at_index (at_index (db a center) g) (p g)
    simp only [same,Bool.not_true,Bool.false_or,decide_eq_true_eq] at k
    simpa only [Fin.val_rev,show n-(g.val+1)=n-1-g.val by omega,show n-((p g).val+1)=n-1-(p g).val by omega] using k
  · have k:=sr a center;simpa only [surplus,decide_eq_true_eq,total_coeff] using k

end H2MidUnionFast
end

noncomputable section
namespace H2MidUnion57
open H2MidUnionFast H2MidPackFast
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0xfffffdff69ce120000000000000000007ffff3edee7b500000000000000000003ffff7cf34ca520000000000000000001ffffb589234880000000000000000000fff7f7a5415ac00000000000000000007fffaeb19ca5200000000000000000003fdff9d4e59c400000000000000000001f7de6039407200000000000000000000fffbd997b50c000000000000000000007ef6405285ac0000000000000000000017d427a98c60000000000000000000001ef7b9ad734e000000000000000000000a96e5798e100000000000000000000007a05a4235280000000000000000000001ca5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Nat := 0xa89e9790919290898d86858e8581868085808080808080808080808080808080808080808080808085808681858e85868d8990929190979ea8a79e968f919190898d85858e8582868085808080808080808080808080808080808080808080808085808682858e85858d899091918f969ea7a69d968f92928f888d85858d8581858085808080808080808080808080808080808080808080808085808581858d85858d888f92928f969da6a59e958f91918f878d85848d8581868085808080808080808080808080808080808080808080808085808681858d84858d878f91918f959ea5a59e968f91928f888d86858d8581868085808080808080808080808080808080808080808080808085808681858d85868d888f92918f969ea5a59f958f929291888c85858d8582868085808080808080808080808080808080808080808080808085808682858d85858c889192928f959fa5a39f968f919290878c86848d8582868084808080808080808080808080808080808080808080808084808682858d84868c879092918f969fa3a29d968f91908f878c85838b8481858084808080808080808080808080808080808080808080808084808581848b83858c878f90918f969da2a29e958e91918f878d86848d8581868084808080808080808080808080808080808080808080808084808681858d84868d878f91918e959ea2a19e968f91928f878d85858d8581858084808080808080808080808080808080808080808080808084808581858d85858d878f92918f969ea1a29d968f909290878c85848d8581858085808080808080808080808080808080808080808080808085808581858d84858c879092908f969da2a29e968e90918f878d85848d8581858084808080808080808080808080808080808080808080808084808581858d84858d878f91908e969ea2a09f978e92938f888d85858c8582858084808080808080808080808080808080808080808080808084808582858c85858d888f93928e979fa09f9e958f919190878c86848d8581858084808080808080808080808080808080808080808080808084808581858d84868c879091918f959e9f9f9f978f919290888d85848d8581858084808080808080808080808080808080808080808080808084808581858d84858d889092918f979f9fa09f968e90918f878c84848d8481858084808080808080808080808080808080808080808080808084808581848d84848c878f91908e969fa0a09f9690919290878d85858d8581858084808080808080808080808080808080808080808080808084808581858d85858d8790929190969fa09e9f968f91928f888c85858c8581858084808080808080808080808080808080808080808080808084808581858c85858c888f92918f969f9e9e9f948d908f8f868c85848c8481858084808080808080808080808080808080808080808080808084808581848c84858c868f8f908d949f9e9e9e968e90918f878c85848c8581858084808080808080808080808080808080808080808080808084808581858c84858c878f91908e969e9e9c9f9791929391898f86868f8582858084808080808080808080808080808080808080808080808084808582858f86868f8991939291979f9c9c9f968e919190878d85848d8581858084808080808080808080808080808080808080808080808084808581858d84858d879091918e969f9c9e9d968f92918f888d86858d8581858084808080808080808080808080808080808080808080808084808581858d85868d888f91928f969d9e9b9e948e91908f868d86858d8481858084808080808080808080808080808080808080808080808084808581848d85868d868f90918e949e9b9d9e968f929290888c86858d8582858084808080808080808080808080808080808080808080808084808582858d85868c889092928f969e9d9e9e968e919290878e85858c8581858084808080808080808080808080808080808080808080808084808581858c85858e879092918e969e9e9c9f9690919291888e86858e8582858084808080808080808080808080808080808080808080808084808582858e85868e8891929190969f9c9d9e978f92928f888e86858d8582858084808080808080808080808080808080808080808080808084808582858d85868e888f92928f979e9d8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080809d9e978f92928f888e86858d8582858084808080808080808080808080808080808080808080808084808582858d85868e888f92928f979e9d9c9f9690919291888e86858e8582858084808080808080808080808080808080808080808080808084808582858e85868e8891929190969f9c9e9e968e919290878e85858c8581858084808080808080808080808080808080808080808080808084808581858c85858e879092918e969e9e9d9e968f929290888c86858d8582858084808080808080808080808080808080808080808080808084808582858d85868c889092928f969e9d9b9e948e91908f868d86858d8481858084808080808080808080808080808080808080808080808084808581848d85868d868f90918e949e9b9e9d968f92918f888d86858d8581858084808080808080808080808080808080808080808080808084808581858d85868d888f91928f969d9e9c9f968e919190878d85848d8581858084808080808080808080808080808080808080808080808084808581858d84858d879091918e969f9c9c9f9791929391898f86868f8582858084808080808080808080808080808080808080808080808084808582858f86868f8991939291979f9c9e9e968e90918f878c85848c8581858084808080808080808080808080808080808080808080808084808581858c84858c878f91908e969e9e9e9f948d908f8f868c85848c8481858084808080808080808080808080808080808080808080808084808581848c84858c868f8f908d949f9e9e9f968f91928f888c85858c8581858084808080808080808080808080808080808080808080808084808581858c85858c888f92918f969f9ea09f9690919290878d85858d8581858084808080808080808080808080808080808080808080808084808581858d85858d8790929190969fa0a09f968e90918f878c84848d8481858084808080808080808080808080808080808080808080808084808581848d84848c878f91908e969fa09f9f978f919290888d85848d8581858084808080808080808080808080808080808080808080808084808581858d84858d889092918f979f9f9f9e958f919190878c86848d8581858084808080808080808080808080808080808080808080808084808581858d84868c879091918f959e9fa09f978e92938f888d85858c8582858084808080808080808080808080808080808080808080808084808582858c85858d888f93928e979fa0a29e968e90918f878d85848d8581858084808080808080808080808080808080808080808080808084808581858d84858d878f91908e969ea2a29d968f909290878c85848d8581858085808080808080808080808080808080808080808080808085808581858d84858c879092908f969da2a19e968f91928f878d85858d8581858084808080808080808080808080808080808080808080808084808581858d85858d878f92918f969ea1a29e958e91918f878d86848d8581868084808080808080808080808080808080808080808080808084808681858d84868d878f91918e959ea2a29d968f91908f878c85838b8481858084808080808080808080808080808080808080808080808084808581848b83858c878f90918f969da2a39f968f919290878c86848d8582868084808080808080808080808080808080808080808080808084808682858d84868c879092918f969fa3a59f958f929291888c85858d8582868085808080808080808080808080808080808080808080808085808682858d85858c889192928f959fa5a59e968f91928f888d86858d8581868085808080808080808080808080808080808080808080808085808681858d85868d888f92918f969ea5a59e958f91918f878d85848d8581868085808080808080808080808080808080808080808080808085808681858d84858d878f91918f959ea5a69d968f92928f888d85858d8581858085808080808080808080808080808080808080808080808085808581858d85858d888f92928f969da6a79e968f919190898d85858e8582868085808080808080808080808080808080808080808080808085808682858e85858d899091918f969ea7a89e9790919290898d86858e8581868085808080808080808080808080808080808080808080808085808681858e85868d8990929190979ea8
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Nat := 0x80808080808080808080808080808080807f7e7d7d7d7c7c7b7c7b7a807a7b7c7b7c7c7d7d7d7e7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7b7c7c7b7b7b807b7b7b7c7c7b7d7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7d7c7c7b7b7a7b807b7a7b7b7c7c7d7d7e7e7e8080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7c7c7b7b7a7b807b7a7b7b7c7c7d7d7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7d7d7d7c7b7b7b7b7b807b7b7b7b7b7c7d7d7d7f7f8080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7d7c7b7b7b7b7b807b7b7b7b7b7c7d7e7e7e7e7f8080808080808080808080808080808080808080808080808080807f808080807f7f7e7e7d7d7c7c7c7c7b7b807b7b7c7c7c7c7d7d7e7e7f7f808080807f808080808080808080808080808080808080808080808080808080807f7f7e7f7d7d7d7c7c7c7b807b7c7c7c7d7d7d7f7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7c7c7b7b7b807b7b7b7c7c7d7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7c7c7c7b7b807b7b7c7c7c7d7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7c7d7c7c7b7b807b7b7c7c7d7c7d7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7d7c7c7b7b807b7b7c7c7d7d7d7e7f7f7f8080808080808080808080808080808080808080808080808080808080807f80807f7e7e7e7e7d7d7c7b7c7b7b807b7b7c7b7c7d7d7e7e7e7e7f80807f80808080808080808080808080808080808080808080808080808080807f7f7f7e7e7c7d7c7c7b7b7b807b7b7b7c7c7d7c7e7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7c7c7c7b7a7b807b7a7b7c7c7c7e7d7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7d7c7c7b807b7c7c7d7d7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c7c7c7c7b7b807b7b7c7c7c7c7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c7c7c7b7b807b7b7c7c7c7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7c7d7c7b7c807c7b7c7d7c7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807f807f7e7d7d7c7c7b7b807b7b7c7c7d7d7e7f807f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d807c7b7b7b7b797a807a797b7b7b7b7c807d7e7e7f8080808080808080808080808080808080808080808080808080808080808080807e7f7f7e807d7c7c7c7b7b807b7b7c7c7c7d807e7f7f7e808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d807c7b7b7b7a807a7b7b7b7c807d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d807d7b7b7c807c7b7b7d807d7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7c807b7a7a807a7a7b807c7d7d7e7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c7c7c807c7b807b7c807c7c7c7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7c7c7b7b807a807a807b7b7c7c7d7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7d7d7c7b7b7a8080807a7b7b7c7d7d7e7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7d7d7c7b7b7a8080807a7b7b7c7d7d7e7e7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7c7c7b7b807a807a807b7b7c7c7d7d7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c7c7c807c7b807b7c807c7c7c7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7c807b7a7a807a7a7b807c7d7d7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d807d7b7b7c807c7b7b7d807d7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d807c7b7b7b7a807a7b7b7b7c807d7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807e7f7f7e807d7c7c7c7b7b807b7b7c7c7c7d807e7f7f7e8080808080808080808080808080808080808080808080808080808080808080807f7e7e7d807c7b7b7b7b797a807a797b7b7b7b7c807d7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f807f7e7d7d7c7c7b7b807b7b7c7c7d7d7e7f807f808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7c7d7c7b7c807c7b7c7d7c7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c7c7c7b7b807b7b7c7c7c7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c7c7c7c7b7b807b7b7c7c7c7c7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7d7c7c7b807b7c7c7d7d7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7c7c7c7b7a7b807b7a7b7c7c7c7e7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7c7d7c7c7b7b7b807b7b7b7c7c7d7c7e7e7f7f7f80808080808080808080808080808080808080808080808080808080807f80807f7e7e7e7e7d7d7c7b7c7b7b807b7b7c7b7c7d7d7e7e7e7e7f80807f8080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7d7c7c7b7b807b7b7c7c7d7d7d7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7c7d7c7c7b7b807b7b7c7c7d7c7d7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7c7c7c7b7b807b7b7c7c7c7d7d7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7c7c7b7b7b807b7b7b7c7c7d7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7f7d7d7d7c7c7c7b807b7c7c7c7d7d7d7f7e7f7f808080808080808080808080808080808080808080808080808080807f808080807f7f7e7e7d7d7c7c7c7c7b7b807b7b7c7c7c7c7d7d7e7e7f7f808080807f8080808080808080808080808080808080808080808080808080807f7e7e7e7e7d7c7b7b7b7b7b807b7b7b7b7b7c7d7e7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080807f7f7d7d7d7c7b7b7b7b7b807b7b7b7b7b7c7d7d7d7f7f8080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7c7c7b7b7a7b807b7a7b7b7c7c7d7d7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7d7c7c7b7b7a7b807b7a7b7b7c7c7d7d7e7e7e8080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7b7c7c7b7b7b807b7b7b7c7c7b7d7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7c7c7b7c7b7a807a7b7c7b7c7c7d7d7d7e7f8080808080808080808080808080808080
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def collisions : Nat := 0x4000002000000000020000000002000000000000000000000000000000000000000000020000000000000000000000000000000000000020000000004002000000000000010000000020004000002000000000000000000000100000000000020000010002004020000010002100004000020000000020020032000000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==57-1) || bound 57 a table m u v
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
theorem checked56 : every 1 (fun k=> good (56+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 57) : good a.val=true := by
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
  by_cases h56 : a.val < 57
  · have step := List.all_eq_true.mp checked56 (a.val-56) (List.mem_range.mpr (by omega))
    simpa only [show 56+(a.val-56)=a.val by omega] using step
  exact False.elim (by have :=a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 57)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 57, ∃ s : Finset (Fin 57), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidUnionFast.replay (M:=collisions) (by decide) m table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a ha=> by have check:=all_rows a; simpa [good,ha] using check)
    (H2MidCondFast.at_allowed (n:=57) (f:=fun a => H2MidCondFast.surplus 57 a u v) (by decide +kernel)) p turn
end H2MidUnion57
end

noncomputable section
namespace H2MidCond59
open H2MidPackFast H2MidCondFast
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x3ffffff2ef435ac000000000000000001fffffff8dca12c000000000000000000fffffdff29ce120000000000000000007ffff3adea7b500000000000000000003ffff6cf34ca520000000000000000001ffffb509234880000000000000000000fff3f7a5415ac00000000000000000007fff8e319ca5200000000000000000003f9f59d4e59c400000000000000000001f7de6039407200000000000000000000ff795997b50c000000000000000000003ea0405285ac00000000000000000000179427a98c600000000000000000000016f7b9ad734e000000000000000000000a96e5798e100000000000000000000007205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pre : Array Nat := #[0x2b56a94a84e992a446890a03e78e9c3668c982e58a942648891224080f1c3468c16284891020408101c3060a14203060810100014a952a13a64a911a24280f9e3a70d9a3260b962a50992224078e1a3058b162c50912203860c182850810204080c183040808000a54a952a13a64a911a24280f9e3a70d9a3260b962a50993244480f1c3460b142850912204080e182850a10182040810202040804e9d3a74e992a446890a03e78e9c3668c982e58a94285099222448101e3870d182c50a1224408101c3050810182040408000000244891224488d121407cf1d386cd19305cb15284c912224080f1c3870d182c50a14244080e1c3860a14284080c18304080810200f1e3c78f1e3c74e1b3464c172c54a13244480f1c3460c1628509122040810203870e183060a14285080c1820408081020400000850a142850a14280f9e3a70d9a3260b962a54a9426488901e3c70d182c58a142848910203870e1c3870c18285080c18204040003e7cf9f3e7cf9f3e78e9c3668c982e58a9426488901e3c78f1c3460c183058a142850910204070c1428508101830608101020401e3c78f1e3c78f1e3c74e1b3464c172e5cb15284c912224480f1e3c70d183058b1428509101c3870c18284081018202040810000c993264c993264c993260b962a50a13244480f1e3868c162c58a12244891224489101c3060c142840810204081020304040810074e9d3a74e9d3a74e9d3a70d9a3260b962a54a132444891204078f1c3468d182c58b14284880e1830508101830408102040400024489122448912244891224488901e3868d183058b162c58b162850a142850a142448810203870c183060c14284060c10202000142850a142850a142850a142850993244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000e9d3a74e9d3a74e9d3a74e9d3a70e1b3468c982e58b15284c912224078f1e3868d183058a14244880e183060a10203060c1010054a952a54a952a54a952a54a952a50a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000002040810204081020408102040810203c70d1a3460c183060c182c58a1224408101c3870e1c3060c18284080c182040808100000162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3868d1a3460b162c50a142850910204080e182850a14203060c183040810202000000060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a14204060808020408102040810204081020408102040810204080f1c3468d1a3058b162c58a142848910204070c183060a1018306080810204010204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d182c58a14244080e1c3870e1c3860a14204060c183060808102040800050a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c54a952850992224080f1c3460c182c50912204070c18284060c183040400e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c18304040000000810204081020408102040810204081020408102040810203c78f1e3868d183058a142448810203870e182850a101830408080003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c182c58b162850a14284880e1c3860a14285080c102040408000000142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a122448910203870e183060c1830508102030404081003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460c182c58a14244080e1c3050a101830408102020000d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3868c183060c1628509101c3060a142030608081003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c3050810182020408012244891224489122448912244891224489122448912244891224489122448912204070e182850a14203060c1820408081000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162848912244070e1c30508101820200000003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c142040608080102040810204081020408102040810204081020408102040810204081020408102040810204070c14285080c1830608081020400b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e1828406081010000408102040810204081020408102040810204081020408102040810204081020408102040810203870c14284080c18304080800024489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c182c50910203860a1020304040070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e183050a10183040808000244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14204080c1010204008102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808100183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c10202000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1018202002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080c101000c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060808004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040400102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Nat := 0xa99c9a9a938b8f8e8b858982838b848083808380808080808080808080808080808080808080808083808380848b838289858b8e8f8b939a9a9ca9a99c999a938b8e8e8b858982848a848083808380808080808080808080808080808080808080808083808380848a848289858b8e8e8b939a999ca9a79b9a9a928a8d8d8b858881838a838083808380808080808080808080808080808080808080808083808380838a838188858b8d8d8a929a9a9ba7a79b999a938b8f8d8b858982828a838082808380808080808080808080808080808080808080808083808280838a828289858b8d8f8b939a999ba7a69b9a99938b8e8c8b858982838a838082808280808080808080808080808080808080808080808082808280838a838289858b8c8e8b93999a9ba6a79b9a99928b8e8d8b85898283898280828083808080808080808080808080808080808080808080838082808289838289858b8d8e8b92999a9ba7a59c9a9a948b8f8e8c868a83848b838083808380808080808080808080808080808080808080808083808380838b84838a868c8e8f8b949a9a9ca5a59c9b99938b8d8e8c868983848b838083808280808080808080808080808080808080808080808082808380838b848389868c8e8d8b93999b9ca5a59b9a9a938c8f8e8b858a83848b848082808280808080808080808080808080808080808080808082808280848b84838a858b8e8f8c939a9a9ba5a49c9b9b938b8f8e8c878a83848c848082808280808080808080808080808080808080808080808082808280848c84838a878c8e8f8b939b9b9ca4a59b9999938a8e8c8a848881838a838082808280808080808080808080808080808080808080808082808280838a838188848a8c8e8a9399999ba5a39b9a9b938a8e8d8b848883838a848083808380808080808080808080808080808080808080808083808380848a838388848b8d8e8a939b9a9ba3a49a9a99938b8d8d8c858982838a838083808280808080808080808080808080808080808080808082808380838a838289858c8d8d8b93999a9aa4a49b999a938b8d8d8b85888182898380838082808080808080808080808080808080808080808080828083808389828188858b8d8d8b939a999ba4a49b9a9a938a8d8e8a868982828a838082808280808080808080808080808080808080808080808082808280838a828289868a8e8d8a939a9a9ba4a39c9a9a938a8e8d8b868982828a838082808280808080808080808080808080808080808080808082808280838a828289868b8d8e8a939a9a9ca3a09c9a9b938c8f8e8c868a83838b848082808280808080808080808080808080808080808080808082808280848b83838a868c8e8f8c939b9a9ca0a09b9a9a938a8d8d8c858982838a838083808280808080808080808080808080808080808080808082808380838a838289858c8d8d8a939a9a9ba0a09c9a9b938b8f8e8c868a82838a838082808280808080808080808080808080808080808080808082808280838a83828a868c8e8f8b939b9a9ca09e9b999a92898d8b8a83888183898380828082808080808080808080808080808080808080808080828082808389838188838a8b8d89929a999b9e9e9b9a99938a8e8d8b84888183898380828082808080808080808080808080808080808080808080828082808389838188848b8d8e8a93999a9b9e9f9b9b9a938b8e8e8c858983848b848082808280808080808080808080808080808080808080808082808280848b848389858c8e8e8b939a9b9b9f9f9c9a9a938b8f8e8d868a83848b838082808280808080808080808080808080808080808080808082808280838b84838a868d8e8f8b939a9a9c9f9e9c9a9b938a8f8d8b84898283898380828082808080808080808080808080808080808080808080828082808389838289848b8d8f8a939b9a9c9e9c9b999a938b8f8d8b858982838b838082808280808080808080808080808080808080808080808082808280838b838289858b8d8f8b939a999b9c9d9c9a99928a8e8d8b85888182898380828082808080808080808080808080808080808080808080828082808389828188858b8d8e8a92999a9c9d9e9c9a99938b8f8e8c858a83838b838082808280808080808080808080808080808080808080808082808280838b83838a858c8e8f8b93999a9c9e9e9d9b9a948c8f8e8d868b83848b838082808280808080808080808080808080808080808080808082808280838b84838b868d8e8f8c949a9b9d9e9d9c9a99938c8e8d8b858a82838b838082808280808080808080808080808080808080808080808082808280838b83828a858b8d8e8c93999a9c9d80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080809d9c9a99938c8e8d8b858a82838b838082808280808080808080808080808080808080808080808082808280838b83828a858b8d8e8c93999a9c9d9e9d9b9a948c8f8e8d868b83848b838082808280808080808080808080808080808080808080808082808280838b84838b868d8e8f8c949a9b9d9e9e9c9a99938b8f8e8c858a83838b838082808280808080808080808080808080808080808080808082808280838b83838a858c8e8f8b93999a9c9e9d9c9a99928a8e8d8b85888182898380828082808080808080808080808080808080808080808080828082808389828188858b8d8e8a92999a9c9d9c9b999a938b8f8d8b858982838b838082808280808080808080808080808080808080808080808082808280838b838289858b8d8f8b939a999b9c9e9c9a9b938a8f8d8b84898283898380828082808080808080808080808080808080808080808080828082808389838289848b8d8f8a939b9a9c9e9f9c9a9a938b8f8e8d868a83848b838082808280808080808080808080808080808080808080808082808280838b84838a868d8e8f8b939a9a9c9f9f9b9b9a938b8e8e8c858983848b848082808280808080808080808080808080808080808080808082808280848b848389858c8e8e8b939a9b9b9f9e9b9a99938a8e8d8b84888183898380828082808080808080808080808080808080808080808080828082808389838188848b8d8e8a93999a9b9e9e9b999a92898d8b8a83888183898380828082808080808080808080808080808080808080808080828082808389838188838a8b8d89929a999b9ea09c9a9b938b8f8e8c868a82838a838082808280808080808080808080808080808080808080808082808280838a83828a868c8e8f8b939b9a9ca0a09b9a9a938a8d8d8c858982838a838083808280808080808080808080808080808080808080808082808380838a838289858c8d8d8a939a9a9ba0a09c9a9b938c8f8e8c868a83838b848082808280808080808080808080808080808080808080808082808280848b83838a868c8e8f8c939b9a9ca0a39c9a9a938a8e8d8b868982828a838082808280808080808080808080808080808080808080808082808280838a828289868b8d8e8a939a9a9ca3a49b9a9a938a8d8e8a868982828a838082808280808080808080808080808080808080808080808082808280838a828289868a8e8d8a939a9a9ba4a49b999a938b8d8d8b85888182898380838082808080808080808080808080808080808080808080828083808389828188858b8d8d8b939a999ba4a49a9a99938b8d8d8c858982838a838083808280808080808080808080808080808080808080808082808380838a838289858c8d8d8b93999a9aa4a39b9a9b938a8e8d8b848883838a848083808380808080808080808080808080808080808080808083808380848a838388848b8d8e8a939b9a9ba3a59b9999938a8e8c8a848881838a838082808280808080808080808080808080808080808080808082808280838a838188848a8c8e8a9399999ba5a49c9b9b938b8f8e8c878a83848c848082808280808080808080808080808080808080808080808082808280848c84838a878c8e8f8b939b9b9ca4a59b9a9a938c8f8e8b858a83848b848082808280808080808080808080808080808080808080808082808280848b84838a858b8e8f8c939a9a9ba5a59c9b99938b8d8e8c868983848b838083808280808080808080808080808080808080808080808082808380838b848389868c8e8d8b93999b9ca5a59c9a9a948b8f8e8c868a83848b838083808380808080808080808080808080808080808080808083808380838b84838a868c8e8f8b949a9a9ca5a79b9a99928b8e8d8b85898283898280828083808080808080808080808080808080808080808080838082808289838289858b8d8e8b92999a9ba7a69b9a99938b8e8c8b858982838a838082808280808080808080808080808080808080808080808082808280838a838289858b8c8e8b93999a9ba6a79b999a938b8f8d8b858982828a838082808380808080808080808080808080808080808080808083808280838a828289858b8d8f8b939a999ba7a79b9a9a928a8d8d8b858881838a838083808380808080808080808080808080808080808080808083808380838a838188858b8d8d8a929a9a9ba7a99c999a938b8e8e8b858982848a848083808380808080808080808080808080808080808080808083808380848a848289858b8e8e8b939a999ca9a99c9a9a938b8f8e8b858982838b848083808380808080808080808080808080808080808080808083808380848b838289858b8e8f8b939a9a9ca9
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Nat := 0x80808080808080808080808080808080807f7e7d7d7d7d7c7c7c7c7a7b807b7a7c7c7c7c7d7d7d7d7e7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7c7c7c7c7c7b807b7c7c7c7c7c7d7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f807e7f7e7e7e7c7d7d7c7c7c807c7c7c7d7d7c7e7e7e7f7e807f8080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7e7c7d7c7b7b7c807c7b7b7c7d7c7e7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807e7e7d7e7d7c7c7b7b7b7c807c7b7b7b7c7c7d7e7d7e7e80808080808080808080808080808080808080808080808080808080808080808080807f807e7e7d7d7c7c7c7c7c7c807c7c7c7c7c7c7d7d7e7e807f80808080808080808080808080808080808080808080808080808080808080807f807f7e7e7d7d7c7c7b7b7b7b7b807b7b7b7b7b7c7c7d7d7e7e7f807f80808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7b7c7c7b7b7a807a7b7b7c7c7b7c7d7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7b7c7c7a7a7b807b7a7a7c7c7b7d7d7d7d7e7f8080808080808080808080808080808080808080808080808080808080807f8080807e7d7d7c7c7c7b7b7a7a7a7980797a7a7a7b7b7c7c7c7d7d7e8080807f808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7d7d7d7c7c7c807c7c7c7d7d7d7e7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080807f807f7e7d7d7d7d7c7d7c7c7c7c807c7c7c7c7d7c7d7d7d7d7e7f807f8080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7d7c7b7c7b807b7c7b7c7d7c7d7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807e7f7e7e7d7d7c7b7c7c807c7c7b7c7d7d7e7e7f7e808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7e7e7b7c7b7b7b7a807a7b7b7b7c7b7e7e7d7e7e8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7c7c7c7c7b7b807b7b7c7c7c7c7e7d7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7d7c7d7c7b7b7c7a7b7a807a7b7a7c7b7b7c7d7c7d7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7b7d7c7c7c7c807c7c7c7c7d7b7d7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7d7c7b7c7b7b7b807b7b7b7c7b7c7d7d7e7e808080808080808080808080808080808080808080808080808080808080808080808080807f807e7e7e7d7d7d7c7c7d807d7c7c7d7d7d7e7e7e807f8080808080808080808080808080808080808080808080808080808080808080808080807f7e807e7e7c7c7d7c7c7d807d7c7c7d7c7c7e7e807e7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d807c7b7c7c7c7b7b807b7b7c7c7c7b7c807d7d7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d807b7b7c7b7b7a807a7b7b7c7b7b807d7d7d7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7e807c7c7c7b7c807c7b7c7c7c807e7d7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7b807c7a7a7b807b7a7a7c807b7d7d7d7d7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7c807c7c7b807b7c7c807c7d7e7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7d7e7d7d7b7b7c807b7b807b7b807c7b7b7d7d7e7d7e7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7c7d7c7d7b7b7b7a807a807a807a7b7b7b7d7c7d7c7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7c7c7b7a8080807a7b7c7c7d7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7c7c7b7a8080807a7b7c7c7d7d7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7c7d7c7d7b7b7b7a807a807a807a7b7b7b7d7c7d7c7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7e7d7e7d7d7b7b7c807b7b807b7b807c7b7b7d7d7e7d7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7c807c7c7b807b7c7c807c7d7e7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7b807c7a7a7b807b7a7a7c807b7d7d7d7d7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7e807c7c7c7b7c807c7b7c7c7c807e7d7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d807b7b7c7b7b7a807a7b7b7c7b7b807d7d7d7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d807c7b7c7c7c7b7b807b7b7c7c7c7b7c807d7d7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7e807e7e7c7c7d7c7c7d807d7c7c7d7c7c7e7e807e7f8080808080808080808080808080808080808080808080808080808080808080808080807f807e7e7e7d7d7d7c7c7d807d7c7c7d7d7d7e7e7e807f808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7d7c7b7c7b7b7b807b7b7b7c7b7c7d7d7e7e808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7b7d7c7c7c7c807c7c7c7c7d7b7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7d7c7d7c7b7b7c7a7b7a807a7b7a7c7b7b7c7d7c7d7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7c7c7c7c7b7b807b7b7c7c7c7c7e7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7e7e7b7c7b7b7b7a807a7b7b7b7c7b7e7e7d7e7e808080808080808080808080808080808080808080808080808080808080808080808080807e7f7e7e7d7d7c7b7c7c807c7c7b7c7d7d7e7e7f7e808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7d7c7b7c7b807b7c7b7c7d7c7d7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080807f807f7e7d7d7d7d7c7d7c7c7c7c807c7c7c7c7d7c7d7d7d7d7e7f807f8080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7d7d7d7c7c7c807c7c7c7d7d7d7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080807f8080807e7d7d7c7c7c7b7b7a7a7a7980797a7a7a7b7b7c7c7c7d7d7e8080807f8080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7b7c7c7a7a7b807b7a7a7c7c7b7d7d7d7d7e7f808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7b7c7c7b7b7a807a7b7b7c7c7b7c7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080807f807f7e7e7d7d7c7c7b7b7b7b7b807b7b7b7b7b7c7c7d7d7e7e7f807f80808080808080808080808080808080808080808080808080808080808080807f807e7e7d7d7c7c7c7c7c7c807c7c7c7c7c7c7d7d7e7e807f80808080808080808080808080808080808080808080808080808080808080808080807e7e7d7e7d7c7c7b7b7b7c807c7b7b7b7c7c7d7e7d7e7e80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7e7c7d7c7b7b7c807c7b7b7c7d7c7e7d7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080807f807e7f7e7e7e7c7d7d7c7c7c807c7c7c7d7d7c7e7e7e7f7e807f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7c7c7c7c7c7b807b7c7c7c7c7c7d7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7c7c7c7c7a7b807b7a7c7c7c7c7d7d7d7d7e7f8080808080808080808080808080808080
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def collisions : Nat := 0x20000000000000010004000002000000000020000000102000000000000000000000000000000000000000000020000010002000000000000400000000000200020000000004002000000020000010040000020024000002100000002000000100000500000002000020000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==59-1) || rowBound 59 a m pre u v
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
theorem checked56 : every 3 (fun k=> good (56+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 59) : good a.val=true := by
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
  by_cases h56 : a.val < 59
  · have step := List.all_eq_true.mp checked56 (a.val-56) (List.mem_range.mpr (by omega))
    simpa only [show 56+(a.val-56)=a.val by omega] using step
  exact False.elim (by have :=a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 59)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 59, ∃ s : Finset (Fin 59), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidCondFast.replay (M:=collisions) (by decide) m pre u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a ha=> by have check:=all_rows a; simpa [good,ha] using check)
    (at_allowed (n:=59) (f:=fun a => surplus 59 a u v) (by decide +kernel)) p turn
end H2MidCond59
end

noncomputable section
namespace H2MidPack61
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0xffffffff5e73b58000000000000000007ffff36f7994c62000000000000000003ffffff2ed435ac000000000000000001ffffff78cca12c000000000000000000ffffddff21ce120000000000000000007ffdf3acea7b500000000000000000003ffff6cf34ca520000000000000000001fbffb509234880000000000000000000fff2f1a5415ac00000000000000000005fff86319ca5200000000000000000003f9e59d4e59c400000000000000000001f75c6039407200000000000000000000df795997b50c000000000000000000003ea0405285ac00000000000000000000179427a98c600000000000000000000004f7b9ad734e000000000000000000000a96e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x3060bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911204078f1c3460b162c50910204070c14284060c102020000050a14274c95223448501f3c74e1b3464c172c54a95284c992224480f1c3468c162848912203870e183050a14203060c182020408100a952a54a54274c95223448501f3c74e1b3464c172c54a132444810203c78e1a3060b14284891020408101c3060a14203060810100013a74e9d3a64a911a24280f9e3a70d9a3260b962a50992224078e1c3460b142850a12204080e183060a142040810203060c10202000274e9d3a74e992a446890a03e78e9c3668c982e58a95284c912224078e1a3058a122448810204080e182850a10182040810202040804a952a54a952a446890a03e78e9c3668c98305cb15284c99324448101e3c70d1a3460b142848910204070c142040608101020000000912244891224488d121407cf1d386cd19305cb15284c912224080f1c3870d182c50a14244080e1c3860a14284080c18304080810200e9d3a74e9d3a74e9c3668c982e5cb15284c911203c70d183058a142448810204080e1c3860c182850a1420306081020204081000001e3c78f1e3c78f1e3c74e1b3464c172c54a132448911224078e1a3468d182c58a142848910203870e1c3870c18285080c18204040003a74e9d3a74e9d3a74e9c386cd19305cb15284c911203c70e1c3870d183060c162850a1424408101c3050a14204060c18204040810074e9d3a74e9d3a74e9d3a70d9a3260b962c58a942648912224480f1e3c70d183058b1428509101c3870c18284081018202040810000b972e5cb972e5cb972e5cb962a50992244480f1e3870d182c58b1628489122448912244070c183050a102040810204080c101020401c3870e1c3870e1c3870e1c386cd1a3260b962a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040002448912244891224489122448912224078e1a3460c162c58b162c58a142850a142850912204080e1c3060c183050a1018304080800050a142850a142850a142850a142850993244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b3668d1a3260b962c54a1324488901e3c78e1a3460c162850912203860c18284080c18304040152a54a952a54a952a54a952a54a952a50a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1c3468d183060c183060b162848910204070e1c3870c183060a10203060810202040000058b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1a3468d182c58b142850a142440810203860a14285080c183060c102040808000000183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a142040608080204081020408102040810204081020408102040810203c70d1a3468c162c58b162850a1224408101c3060c18284060c18202040810040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3460b162850910203870e1c3870e182850810183060c182020408102000142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b152a54a142648890203c70d183060b1424488101c3060a10183060c101003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c18304040000000810204081020408102040810204081020408102040810204080f1e3c78e1a3460c162850912204080e1c3860a14284060c102020000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060b162c58a142850a12203870e182850a14203040810102000000050a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142848912244080e1c3860c183060c14204080c101020400d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d183060b162850910203870c14284060c1020408080003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3060c183058a14244070c18285080c182020400f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c305081018202040801224489122448912244891224489122448912244891224489122448912244891224488101c3860a14285080c18306081020204000002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a1224489101c3870c142040608080000000e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c14204060808010204081020408102040810204081020408102040810204081020408102040810204081020408101c3050a14203060c1820204081002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e1828406081010000408102040810204081020408102040810204081020408102040810204081020408102040810204080e1c3050a10203060c10202000091224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060b14244080e18284080c101001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860c14284060c102020000912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285081020304040810020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1018202040060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183040808000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a101820200204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102030404003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18306080800408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081010004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[36,26,27,22,20,21,16,6,9,9,8,4,6,1,2,8,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,8,2,1,6,4,8,9,9,6,16,21,20,22,27,26,36]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-2,-2,-3,-3,-4,-4,-4,-5,-5,-5,-5,0,-5,-5,-5,-5,-4,-4,-4,-3,-3,-2,-2,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x400000000000000000020000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000220000000000000010004000002000400000020000000102000000000000000000000000000000000010000000022000010002400000000000400000000000200022010000004002000000020000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 61)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 61, ∃ s : Finset (Fin 61), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack61
end

noncomputable section
namespace H2MidCond63
open H2MidPackFast H2MidCondFast
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x3ffffd5bf0d6b10800000000000000001ffffffce730c62200000000000000000ffffffff5e73b58000000000000000007ffff36f7104c62000000000000000003fff7fb0a1435ac000000000000000001ffbfff78cca12c000000000000000000ffffddd721ce120000000000000000007bfdb3acea7b500000000000000000003fffd6cf34ca520000000000000000001fabfb509234880000000000000000000fff2b1a5415ac0000000000000000000577b86319ca5200000000000000000003f8859d4e59c400000000000000000001f51c60394072000000000000000000009f795997b50c000000000000000000003c20405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pre : Array Nat := #[0x28509d325488d121407cf1d386cd19305cb1528509932448890203c70d182c50a142850910203870c14284080c1020408081020408000014a952a13a64a911a24280f9e3a70d9a3260b962a50992224078e1c3868c162c58a12204080e183060c1828408102030408102020408100c183060bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911204078f1c3460b162c50910204070c14284060c10202000004a952a54a911a24280f9e3a70d9a3260b962a509922448890203c70e1a3058a14244070e1c3860c183060c14285080c183060808102040244891224488d121407cf1d386cd19305cb162a50992224078e1c3460c183060b162850a14284891020408101c3060a14203060810100013264c993264c95223448501f3c74e1c3668c982e58a9426488901e3870d182c50a142848810203860c182850810204080c183040808000952a54a952a54a911a24280f9e3a70d9a3260b962a5099324448101e3868d183058a122448810204080e182850a1018204081020204080468d1a3468d1a346890a03e7cf1d386cd19305cb962a54a13264c911204078f1c3468d182c50a1224408101c305081018204040800000023468d1a3468d1a346890a03e78e9c3668c982e58a94264c912224080f1c3870d182c50a14244080e1c3860a14284080c18304080810200d9b366cd9b366cd9b3668c982e58a952850993244480f1c3460c1628509122040810203870e183060a14285080c182040808102040000074e9d3a74e9d3a74e9d3a70d9a3260b962a509922244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040003468d1a3468d1a3468d1a3464c98305cb152a50992224480f1c3870e1c3460c183058a142850910204070c1428508101830608101020401a3468d1a3468d1a3468d1a3464c172c54a13264c9922448912224480f1e3c70d183058b1428509101c3870c18284081018202040810000a952a54a952a54a952a54a952a50992224080f1e3870e1c3460b162c58a12244891224489101c3060c14284081020408102030404081006cd9b366cd9b366cd9b366cd9b3668d1a3260b962a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040002040810204081020408102040810204078e1a3060c183058b162c58b162850a142850a142448810203870c183060c14284060c1020200013264c993264c993264c993264c993264c912244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b366cd9a3468c982e58b15284c912224078f1e3868d183058a14244880e183060a10203060c1010050a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3870d1a3460c183060c182c58a1224408101c3870e1c3060c18284080c182040808100000162c58b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d1a3460b162c50a142850910204080e182850a14203060c183040810202000000060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a142040608080204081020408102040810204081020408102040810204080f1c3468d1a3058b162c58a142848910204070c183060a10183060808102040102040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d182c58a14244080e1c3870e1c3860a14204060c183060808102040800050a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c54a952850992224080f1c3460c182c50912204070c18284060c183040400e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c183040400000008102040810204081020408102040810204081020408102040810203c78f1e3868d183058a142448810203870e182850a101830408080003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c182c58b162850a14284880e1c3860a14285080c102040408000000142850a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a122448910203870e183060c1830508102030404081003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460c182c58a14244080e1c3050a101830408102020000d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3868c183060c1628509101c3060a142030608081003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c30508101820204080122448912244891224489122448912244891224489122448912244891224489122448912204070e182850a14203060c1820408081000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162848912244070e1c30508101820200000003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c1420406080801020408102040810204081020408102040810204081020408102040810204081020408102040810204070c14285080c1830608081020400b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e18284060810100004081020408102040810204081020408102040810204081020408102040810204081020408102040810203870c14284080c183040808000244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c182c50910203860a1020304040070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e183050a101830408080002448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14204080c10102040081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808100183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c10202000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a10182020020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080c101000c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830608080040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040400102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Nat := 0xa69aa395939591938e8688878684868080878080808080808080808080808080808080808080808080808080808780808684868788868e9391959395a39aa6a59ba294929591918e8787888582868080868080808080808080808080808080808080808080808080808080808680808682858887878e9191959294a29ba5a49ba296949492938e8788888683868080888080808080808080808080808080808080808080808080808080808880808683868888878e9392949496a29ba4a39aa294939491928e8888878582868080868080808080808080808080808080808080808080808080808080808680808682858788888e9291949394a29aa3a39ba295939590938d8888888784878080888080808080808080808080808080808080808080808080808080808880808784878888888d9390959395a29ba3a29aa296929591928e8788888783868080878080808080808080808080808080808080808080808080808080808780808683878888878e9291959296a29aa2a19ba295929691928f8887888684878080878080808080808080808080808080808080808080808080808080808780808784868887888f9291969295a29ba1a09aa093929390918b8787878482858080878080808080808080808080808080808080808080808080808080808780808582848787878b9190939293a09aa09f9aa19492948f928d8787868482868080868080808080808080808080808080808080808080808080808080808680808682848687878d928f949294a19a9f9e9aa294939590928e8887878683868080878080808080808080808080808080808080808080808080808080808780808683868787888e9290959394a29a9e9e9ba293939490928c8788868683868080878080808080808080808080808080808080808080808080808080808780808683868688878c9290949393a29b9e9c9aa293909490928c8585858582858080848080808080808080808080808080808080808080808080808080808480808582858585858c9290949093a29a9c9d9aa194929590918d8787878483858080878080808080808080808080808080808080808080808080808080808780808583848787878d9190959294a19a9d9c9aa29392938f928c8786858482858080878080808080808080808080808080808080808080808080808080808780808582848586878c928f939293a29a9c9c9ca396949492948e8888888784868080878080808080808080808080808080808080808080808080808080808780808684878888888e9492949496a39c9c9c9aa394939591948e8787878683868080878080808080808080808080808080808080808080808080808080808780808683868787878e9491959394a39a9c9a9ca495939492948e8887868684878080868080808080808080808080808080808080808080808080808080808680808784868687888e9492949395a49c9a9b9ba295939591948e8788888584868080878080808080808080808080808080808080808080808080808080808780808684858888878e9491959395a29b9b9b9aa294929491948d8687868483858080858080808080808080808080808080808080808080808080808080808580808583848687868d9491949294a29a9b9a9aa294929490938d8787868683858080878080808080808080808080808080808080808080808080808080808780808583868687878d9390949294a29a9a9a9ba395939591938e8787868683868080878080808080808080808080808080808080808080808080808080808780808683868687878e9391959395a39b9a989ba295919490938d8585858483858080868080808080808080808080808080808080808080808080808080808680808583848585858d9390949195a29b98999ca396939593928f8889888784878080878080808080808080808080808080808080808080808080808080808780808784878889888f9293959396a39c999a9aa294929490928d8786878581858080878080808080808080808080808080808080808080808080808080808780808581858786878d9290949294a29a9a9b9ca296949591948e8989888783888080878080808080808080808080808080808080808080808080808080808780808883878889898e9491959496a29c9b989ba395929691938e8788878683868080878080808080808080808080808080808080808080808080808080808780808683868788878e9391969295a39b989a9ba295919490928d8686868483858080858080808080808080808080808080808080808080808080808080808580808583848686868d9290949195a29b9a979ba395929692928f8788888784868080878080808080808080808080808080808080808080808080808080808780808684878888878f9292969295a39b97989aa394939591928e8988888583878080878080808080808080808080808080808080808080808080808080808780808783858888898e9291959394a39a989a9aa293929590928d8887878683878080878080808080808080808080808080808080808080808080808080808780808783868787888d9290959293a29a9a9a9ba295939591928f8888878684868080878080808080808080808080808080808080808080808080808080808780808684868788888f9291959395a29b9a8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080809a9ba295939591928f8888878684868080878080808080808080808080808080808080808080808080808080808780808684868788888f9291959395a29b9a9a9aa293929590928d8887878683878080878080808080808080808080808080808080808080808080808080808780808783868787888d9290959293a29a9a989aa394939591928e8988888583878080878080808080808080808080808080808080808080808080808080808780808783858888898e9291959394a39a98979ba395929692928f8788888784868080878080808080808080808080808080808080808080808080808080808780808684878888878f9292969295a39b979a9ba295919490928d8686868483858080858080808080808080808080808080808080808080808080808080808580808583848686868d9290949195a29b9a989ba395929691938e8788878683868080878080808080808080808080808080808080808080808080808080808780808683868788878e9391969295a39b989b9ca296949591948e8989888783888080878080808080808080808080808080808080808080808080808080808780808883878889898e9491959496a29c9b9a9aa294929490928d8786878581858080878080808080808080808080808080808080808080808080808080808780808581858786878d9290949294a29a9a999ca396939593928f8889888784878080878080808080808080808080808080808080808080808080808080808780808784878889888f9293959396a39c99989ba295919490938d8585858483858080868080808080808080808080808080808080808080808080808080808680808583848585858d9390949195a29b989a9ba395939591938e8787868683868080878080808080808080808080808080808080808080808080808080808780808683868687878e9391959395a39b9a9a9aa294929490938d8787868683858080878080808080808080808080808080808080808080808080808080808780808583868687878d9390949294a29a9a9b9aa294929491948d8687868483858080858080808080808080808080808080808080808080808080808080808580808583848687868d9491949294a29a9b9b9ba295939591948e8788888584868080878080808080808080808080808080808080808080808080808080808780808684858888878e9491959395a29b9b9a9ca495939492948e8887868684878080868080808080808080808080808080808080808080808080808080808680808784868687888e9492949395a49c9a9c9aa394939591948e8787878683868080878080808080808080808080808080808080808080808080808080808780808683868787878e9491959394a39a9c9c9ca396949492948e8888888784868080878080808080808080808080808080808080808080808080808080808780808684878888888e9492949496a39c9c9c9aa29392938f928c8786858482858080878080808080808080808080808080808080808080808080808080808780808582848586878c928f939293a29a9c9d9aa194929590918d8787878483858080878080808080808080808080808080808080808080808080808080808780808583848787878d9190959294a19a9d9c9aa293909490928c8585858582858080848080808080808080808080808080808080808080808080808080808480808582858585858c9290949093a29a9c9e9ba293939490928c8788868683868080878080808080808080808080808080808080808080808080808080808780808683868688878c9290949393a29b9e9e9aa294939590928e8887878683868080878080808080808080808080808080808080808080808080808080808780808683868787888e9290959394a29a9e9f9aa19492948f928d8787868482868080868080808080808080808080808080808080808080808080808080808680808682848687878d928f949294a19a9fa09aa093929390918b8787878482858080878080808080808080808080808080808080808080808080808080808780808582848787878b9190939293a09aa0a19ba295929691928f8887888684878080878080808080808080808080808080808080808080808080808080808780808784868887888f9291969295a29ba1a29aa296929591928e8788888783868080878080808080808080808080808080808080808080808080808080808780808683878888878e9291959296a29aa2a39ba295939590938d8888888784878080888080808080808080808080808080808080808080808080808080808880808784878888888d9390959395a29ba3a39aa294939491928e8888878582868080868080808080808080808080808080808080808080808080808080808680808682858788888e9291949394a29aa3a49ba296949492938e8788888683868080888080808080808080808080808080808080808080808080808080808880808683868888878e9392949496a29ba4a59ba294929591918e8787888582868080868080808080808080808080808080808080808080808080808080808680808682858887878e9191959294a29ba5a69aa395939591938e8688878684868080878080808080808080808080808080808080808080808080808080808780808684868788868e9391959395a39aa6
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Nat := 0x80808080808080808080808080808080807f7f7e7d7d7d7d7c7c7c7b7a7a7a807a7a7a7b7c7c7c7d7d7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7d7c7d7d7b7b7b7a7a7a807a7a7a7b7b7b7d7d7c7d7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7c7c7c7d7b7a7a79798079797a7a7b7d7c7c7c7e7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7c7c7d7b7b7a7a7a807a7a7a7b7b7d7c7c7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7e7d7c7c7c7a7b797a7980797a797b7a7c7c7c7d7e7e7e7e808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7e7c7c7c7c7b7a7a7a807a7a7a7b7c7c7c7c7e7d7e7e80808080808080808080808080808080808080808080808080808080808080808080808080807f7d7d7c7d7c7c7b7b79797a807a79797b7b7c7c7d7c7d7d7f808080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7e7e7c7b7b7c7a807a7c7b7b7c7e7e7d7e7e80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7e7e7b7c7a7b7b807b7b7a7c7b7e7e7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7c7d7d7c7c7a7a7980797a7a7c7c7d7d7c7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7d7c7c7a7a7a807a7a7a7c7c7d7c7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f7e7e7e7d7c7c7b7b7c807c7b7b7c7c7d7e7e7e7f7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7c7b7b7b7a807a7b7b7b7c7d7d7d7d7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f807f7f7d7e7d7c7d7b7b7a807a7b7b7d7c7d7e7d7f7f807f808080808080808080808080808080808080808080808080808080808080808080808080807e7d7c7d7d7b7b7c7a7b797a7980797a797b7a7c7b7b7d7d7c7d7e8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7d7d7d7d7b7a7a7a807a7a7a7b7d7d7d7d7e7d7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807e807e7c7c7c7d7c7b7a7b79797a807a79797b7a7b7c7d7c7c7c7e807e80808080808080808080808080808080808080808080808080808080808080808080807f7f7f7d7d7c7c7c7b7b7a7a7a807a7a7a7b7b7c7c7c7d7d7f7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7d7d7d7d7b7c7b7b7b807b7b7b7c7b7d7d7d7d7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7c7c7c7b7b7a807a7b7b7c7c7c7d7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f807d7d7d7c7d7d7c7a7a7980797a7a7c7d7d7c7d7d7d807f8080808080808080808080808080808080808080808080808080808080808080808080808080807e807d7e7e7d7b7c7b7b7b807b7b7b7c7b7d7e7e7d807e808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7c807b7b7b7b7b797a7980797a797b7b7b7b7b807c7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e807d7d7b7c7b7b7a807a7b7b7c7b7d7d807e7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f807e7e7d7d7d7b807c797a787979807979787a797c807b7d7d7d7e7e807f80808080808080808080808080808080808080808080808080808080808080808080807e7e7d7d7c7d807c7b7a7a7a807a7a7a7b7c807d7c7d7d7e7e8080808080808080808080808080808080808080808080808080808080808080808080808080807e7d7d7e7d7c807b7b7b7c807c7b7b7b807c7d7e7d7d7e80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7c7d7c7c7c7b807a7a7a807a7a7a807b7c7c7c7d7c7d7e7f808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7c7c7c7a7a807a7a807a7a807a7a7c7c7c7d7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7d7b7b7a80798079807a7b7b7d7d7d7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7c7c7c7c7b7a7a8080807a7a7b7c7c7c7c7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7c7c7c7c7b7a7a8080807a7a7b7c7c7c7c7d7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7d7b7b7a80798079807a7b7b7d7d7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7c7c7c7a7a807a7a807a7a807a7a7c7c7c7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7c7d7c7c7c7b807a7a7a807a7a7a807b7c7c7c7d7c7d7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807e7d7d7e7d7c807b7b7b7c807c7b7b7b807c7d7e7d7d7e8080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7d7c7d807c7b7a7a7a807a7a7a7b7c807d7c7d7d7e7e80808080808080808080808080808080808080808080808080808080808080808080807f807e7e7d7d7d7b807c797a787979807979787a797c807b7d7d7d7e7e807f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7e807d7d7b7c7b7b7a807a7b7b7c7b7d7d807e7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7c807b7b7b7b7b797a7980797a797b7b7b7b7b807c7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080807e807d7e7e7d7b7c7b7b7b807b7b7b7c7b7d7e7e7d807e8080808080808080808080808080808080808080808080808080808080808080808080808080807f807d7d7d7c7d7d7c7a7a7980797a7a7c7d7d7c7d7d7d807f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7c7c7c7b7b7a807a7b7b7c7c7c7d7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7d7d7d7d7b7c7b7b7b807b7b7b7c7b7d7d7d7d7f7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7d7d7c7c7c7b7b7a7a7a807a7a7a7b7b7c7c7c7d7d7f7f7f80808080808080808080808080808080808080808080808080808080808080808080807e807e7c7c7c7d7c7b7a7b79797a807a79797b7a7b7c7d7c7c7c7e807e80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7d7d7d7d7b7a7a7a807a7a7a7b7d7d7d7d7e7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807e7d7c7d7d7b7b7c7a7b797a7980797a797b7a7c7b7b7d7d7c7d7e808080808080808080808080808080808080808080808080808080808080808080808080807f807f7f7d7e7d7c7d7b7b7a807a7b7b7d7c7d7e7d7f7f807f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7c7b7b7b7a807a7b7b7b7c7d7d7d7d7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f7e7e7e7d7c7c7b7b7c807c7b7b7c7c7d7e7e7e7f7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7d7c7c7a7a7a807a7a7a7c7c7d7c7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7c7d7d7c7c7a7a7980797a7a7c7c7d7d7c7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7e7e7b7c7a7b7b807b7b7a7c7b7e7e7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7e7e7c7b7b7c7a807a7c7b7b7c7e7e7d7e7e808080808080808080808080808080808080808080808080808080808080808080808080808080807f7d7d7c7d7c7c7b7b79797a807a79797b7b7c7c7d7c7d7d7f80808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7e7c7c7c7c7b7a7a7a807a7a7a7b7c7c7c7c7e7d7e7e808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7e7d7c7c7c7a7b797a7980797a797b7a7c7c7c7d7e7e7e7e808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7c7c7d7b7b7a7a7a807a7a7a7b7b7d7c7c7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7c7c7c7d7b7a7a79798079797a7a7b7d7c7c7c7e7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7d7c7d7d7b7b7b7a7a7a807a7a7a7b7b7b7d7d7c7d7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7d7c7c7c7b7a7a7a807a7a7a7b7c7c7c7d7d7d7d7e7f7f8080808080808080808080808080808080
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def collisions : Nat := 0x20000000000000000000000000000000000000002000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000500000000000000000020000000000000000000000000000400000000000000020000000004000000000000000000000000000000002000000000000100020000000020000400000010000000000000000000000220000000002000010004000002000420000020000000102000000000100004000000002100000004010000020022000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==63-1) || rowBound 63 a m pre u v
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
theorem checked56 : every 4 (fun k=> good (56+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked60 : every 3 (fun k=> good (60+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 63) : good a.val=true := by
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
  by_cases h56 : a.val < 60
  · have step := List.all_eq_true.mp checked56 (a.val-56) (List.mem_range.mpr (by omega))
    simpa only [show 56+(a.val-56)=a.val by omega] using step
  by_cases h60 : a.val < 63
  · have step := List.all_eq_true.mp checked60 (a.val-60) (List.mem_range.mpr (by omega))
    simpa only [show 60+(a.val-60)=a.val by omega] using step
  exact False.elim (by have :=a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 63)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 63, ∃ s : Finset (Fin 63), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidCondFast.replay (M:=collisions) (by decide) m pre u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a ha=> by have check:=all_rows a; simpa [good,ha] using check)
    (at_allowed (n:=63) (f:=fun a => surplus 63 a u v) (by decide +kernel)) p turn
end H2MidCond63
end

noncomputable section
namespace H2MidCond65
open H2MidPackFast H2MidCondFast
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0xfffff7f1f7190e5000000000000000007ffffdfb5eb6b0a000000000000000003ffffd5bf0d6310800000000000000001ffffefce720c62200000000000000000ffffff7f5e73b58000000000000000007ffff36e7104c62000000000000000003fff7f90a1435ac000000000000000001fdadef40cca12c000000000000000000dfbf985721ce120000000000000000007bfca3acea7b500000000000000000003f7fd4cf34ca520000000000000000001fab6b509234880000000000000000000ffd2b1a5415ac0000000000000000000567986319ca5200000000000000000003f8859d4e59c400000000000000000001f11c60394072000000000000000000008d795997b50c000000000000000000002820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pre : Array Nat := #[0x2b56a94a84e992a446890a03e78e9c3668c982e5cb15284c91120408101e3868c162c50910204080e183060a142850a101820408081000000058b162b54a54274c95223448501f3c74e1b3464c172e58a942648891203c78e1c3460b1428489101c3860a14204060810204080810000000009d3a74e992a446890a03e78e9c3668c982e58a94264c912224480f1e3868c162848912244880e1c3060a10204080c1020408081020408000013a74e9d3a64a911a24280f9e3a70d9a3260b962a50993244480f1c3468d182c50a14244070e1c3060c183060a10204080c1020408081020402f5ebd7af5eb96ac56a94a84e992a446890a03e78e9c3668c982e5cb15284c911204078f1c3460b162c50910204070c14284060c102020000048912244891223448501f3c74e1b3464c172c54a132444891203c78e1a3460b1428509101c3870e183060c183050a14203060c1820204081008d1a3468d1a346890a03e78e9c3668c982e58a95284c911203c70d1a3460c183060b162850a14284891020408101c3060a1420306081010000f9f3e7cf9f3e7cf9e3a70d9a3260c172c58a95284c992224078f1c3460b162850a142850a12204080e183060a142040810203060c102020001f3e7cf9f3e7cf9f3e78e9d386cd19305cb962a5099222408101e3870e1c3868d183058a122448810204080e182850a101820408102020408042850a142850a142850a03e78e9d386cd19305cb152a54a14264c99324448101e3c70d1a3460b142848910204070c142040608101020000000850a142850a142850a14280f9e3a70d9b3464c172c54a132448891204080f1c3870d182c50a14244080e1c3860a14284080c18304080810200c993264c993264c993264c982e58a94264c912224480f1e3868d183058a142448810204080e1c3860c182850a1420306081020204081000001c3870e1c3870e1c3870e1c386cd19305cb15284c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040003060c183060c183060c183060c172e58b152850a132444810203c70e1c3870d183060c162850a1424408101c3050a14204060c18204040810068d1a3468d1a3468d1a3468d1a3464c172c54a13264c9922448912224480f1e3c70d183058b1428509101c3870c18284081018202040810000a142850a142850a142850a142850a13244480f1e3c78e1c3870d182c58b1628489122448912244070c183050a102040810204080c10102040193264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001c3870e1c3870e1c3870e1c3870e1c3870e1a3460c183060c162c58b162c58a142850a142850912204080e1c3060c183050a101830408080004c993264c993264c993264c993264c993264c912244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b366cd9b3668d1a3260b962c54a1324488901e3c78e1a3460c162850912203860c18284080c18304040142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1c3468d183060c183060b162848910204070e1c3870c183060a10203060810202040000058b162c58b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3468d182c58b142850a142440810203860a14285080c183060c102040808000000183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a1420406080802040810204081020408102040810204081020408102040810203c70d1a3468c162c58b162850a1224408101c3060c18284060c182020408100408102040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3460b162850910203870e1c3870e182850810183060c182020408102000142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b152a54a142648890203c70d183060b1424488101c3060a10183060c101003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c183040400000008102040810204081020408102040810204081020408102040810204080f1e3c78e1a3460c162850912204080e1c3860a14284060c102020000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060b162c58a142850a12203870e182850a14203040810102000000050a142850a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142848912244080e1c3860c183060c14204080c101020400d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d183060b162850910203870c14284060c1020408080003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3060c183058a14244070c18285080c182020400f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c3050810182020408012244891224489122448912244891224489122448912244891224489122448912244891224488101c3860a14285080c18306081020204000002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a1224489101c3870c142040608080000000e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c142040608080102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c3050a14203060c1820204081002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e18284060810100004081020408102040810204081020408102040810204081020408102040810204081020408102040810204080e1c3050a10203060c102020000912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060b14244080e18284080c101001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860c14284060c1020200009122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850810203040408100204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1018202040060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183040808000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1018202002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102030404003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060808004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081010004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Nat := 0xa99d9596a0918f8d8b8f8b868686868285808086808080808080808080808080808080808080808080808080808680808582868686868b8f8b8d8f91a096959da9a89e9595a0908f8d8b8e8b868685858185808086808080808080808080808080808080808080808080808080808680808581858586868b8e8b8d8f90a095959ea8a79e95959f8f8e8d8b8f8a848584858085808085808080808080808080808080808080808080808080808080808580808580858485848a8f8b8d8e8f9f95959ea7a69e95959f918d8d8b8f8b858584848285808085808080808080808080808080808080808080808080808080808580808582848485858b8f8b8d8d919f95959ea6a59d95959f918f8d8b8e8c868686848285808086808080808080808080808080808080808080808080808080808680808582848686868c8e8b8d8f919f95959da5a59f97979f928f8e8c908b868786868286808086808080808080808080808080808080808080808080808080808680808682868687868b908c8e8f929f97979fa5a49e96969f928e8d8b8f8c868686858285808086808080808080808080808080808080808080808080808080808680808582858686868c8f8b8d8e929f96969ea4a39e95959f908e8e8b8e8c868586858285808086808080808080808080808080808080808080808080808080808680808582858685868c8e8b8e8e909f95959ea3a29f95959f908e8d8b8e8a858585848285808085808080808080808080808080808080808080808080808080808580808582848585858a8e8b8d8e909f95959fa2a39e95959f918d8d8a8e8b858584848185808085808080808080808080808080808080808080808080808080808580808581848485858b8e8a8d8d919f95959ea3a39d9696a0918e8d8b8f8b868685858285808086808080808080808080808080808080808080808080808080808680808582858586868b8f8b8d8e91a096969da3a39e95969f8f8f8d8b8e8b868686848186808085808080808080808080808080808080808080808080808080808580808681848686868b8e8b8d8f8f9f96959ea3a19c95959f8f8e8d8a8e8a858585848085808085808080808080808080808080808080808080808080808080808580808580848585858a8e8a8d8e8f9f95959ca1a09e95949f918d8c8a8e8b848585848284808085808080808080808080808080808080808080808080808080808580808482848585848b8e8a8c8d919f94959ea0a09e95969e918d8c8b8e8b858585848185808085808080808080808080808080808080808080808080808080808580808581848585858b8e8b8c8d919e96959ea0a09f9596a0918f8d8b8f8c868586858285808085808080808080808080808080808080808080808080808080808580808582858685868c8f8b8d8f91a096959fa09e9f9596a0908d8c8b908b858585848185808085808080808080808080808080808080808080808080808080808580808581848585858b908b8c8d90a096959f9e9e9f9695a0908d8d8b8f8a858584858085808085808080808080808080808080808080808080808080808080808580808580858485858a8f8b8d8d90a095969f9e9d9f9696a0928e8c8b908b858685858285808085808080808080808080808080808080808080808080808080808580808582858586858b908b8c8e92a096969f9d9d9f95959f918e8d8b8f8b858684838185808085808080808080808080808080808080808080808080808080808580808581838486858b8f8b8d8e919f95959f9d9d9f96959f918d8d8b8f8a858585848284808085808080808080808080808080808080808080808080808080808580808482848585858a8f8b8d8d919f95969f9d9c9e96969f918d8d8c908b858585848284808085808080808080808080808080808080808080808080808080808580808482848585858b908c8d8d919f96969e9c9a9d94969f928d8d8b908b858684858285808085808080808080808080808080808080808080808080808080808580808582858486858b908b8d8d929f96949d9a9b9e96969f918d8c8b8e8b858585858185808085808080808080808080808080808080808080808080808080808580808581858585858b8e8b8c8d919f96969e9b9a9d96969f928e8d8c8f8c858685858185808085808080808080808080808080808080808080808080808080808580808581858586858c8f8c8d8e929f96969d9a9c9f95969f928d8d8a8f8b858585858285808085808080808080808080808080808080808080808080808080808580808582858585858b8f8a8d8d929f96959f9c9b9f97959f928e8e8b908c858686858385808085808080808080808080808080808080808080808080808080808580808583858686858c908b8e8e929f95979f9b999e95969f928d8d8b908b868685868385808085808080808080808080808080808080808080808080808080808580808583868586868b908b8d8d929f96959e999a9e95949f908f8e8b8e8c868686858285808085808080808080808080808080808080808080808080808080808580808582858686868c8e8b8e8f909f94959e9a999e96959f908e8d8b8e8b858685848285808085808080808080808080808080808080808080808080808080808580808582848586858b8e8b8d8e909f95969e999a9f9797a1918f8e8c908c868686868285808085808080808080808080808080808080808080808080808080808580808582868686868c908c8e8f91a197979f9a9d9e9695a0918e8d8b8f8c868686858285808085808080808080808080808080808080808080808080808080808580808582858686868c8f8b8d8e91a095969e9d80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080809d9e9695a0918e8d8b8f8c868686858285808085808080808080808080808080808080808080808080808080808580808582858686868c8f8b8d8e91a095969e9d9a9f9797a1918f8e8c908c868686868285808085808080808080808080808080808080808080808080808080808580808582868686868c908c8e8f91a197979f9a999e96959f908e8d8b8e8b858685848285808085808080808080808080808080808080808080808080808080808580808582848586858b8e8b8d8e909f95969e999a9e95949f908f8e8b8e8c868686858285808085808080808080808080808080808080808080808080808080808580808582858686868c8e8b8e8f909f94959e9a999e95969f928d8d8b908b868685868385808085808080808080808080808080808080808080808080808080808580808583868586868b908b8d8d929f96959e999b9f97959f928e8e8b908c858686858385808085808080808080808080808080808080808080808080808080808580808583858686858c908b8e8e929f95979f9b9c9f95969f928d8d8a8f8b858585858285808085808080808080808080808080808080808080808080808080808580808582858585858b8f8a8d8d929f96959f9c9a9d96969f928e8d8c8f8c858685858185808085808080808080808080808080808080808080808080808080808580808581858586858c8f8c8d8e929f96969d9a9b9e96969f918d8c8b8e8b858585858185808085808080808080808080808080808080808080808080808080808580808581858585858b8e8b8c8d919f96969e9b9a9d94969f928d8d8b908b858684858285808085808080808080808080808080808080808080808080808080808580808582858486858b908b8d8d929f96949d9a9c9e96969f918d8d8c908b858585848284808085808080808080808080808080808080808080808080808080808580808482848585858b908c8d8d919f96969e9c9d9f96959f918d8d8b8f8a858585848284808085808080808080808080808080808080808080808080808080808580808482848585858a8f8b8d8d919f95969f9d9d9f95959f918e8d8b8f8b858684838185808085808080808080808080808080808080808080808080808080808580808581838486858b8f8b8d8e919f95959f9d9d9f9696a0928e8c8b908b858685858285808085808080808080808080808080808080808080808080808080808580808582858586858b908b8c8e92a096969f9d9e9f9695a0908d8d8b8f8a858584858085808085808080808080808080808080808080808080808080808080808580808580858485858a8f8b8d8d90a095969f9e9e9f9596a0908d8c8b908b858585848185808085808080808080808080808080808080808080808080808080808580808581848585858b908b8c8d90a096959f9ea09f9596a0918f8d8b8f8c868586858285808085808080808080808080808080808080808080808080808080808580808582858685868c8f8b8d8f91a096959fa0a09e95969e918d8c8b8e8b858585848185808085808080808080808080808080808080808080808080808080808580808581848585858b8e8b8c8d919e96959ea0a09e95949f918d8c8a8e8b848585848284808085808080808080808080808080808080808080808080808080808580808482848585848b8e8a8c8d919f94959ea0a19c95959f8f8e8d8a8e8a858585848085808085808080808080808080808080808080808080808080808080808580808580848585858a8e8a8d8e8f9f95959ca1a39e95969f8f8f8d8b8e8b868686848186808085808080808080808080808080808080808080808080808080808580808681848686868b8e8b8d8f8f9f96959ea3a39d9696a0918e8d8b8f8b868685858285808086808080808080808080808080808080808080808080808080808680808582858586868b8f8b8d8e91a096969da3a39e95959f918d8d8a8e8b858584848185808085808080808080808080808080808080808080808080808080808580808581848485858b8e8a8d8d919f95959ea3a29f95959f908e8d8b8e8a858585848285808085808080808080808080808080808080808080808080808080808580808582848585858a8e8b8d8e909f95959fa2a39e95959f908e8e8b8e8c868586858285808086808080808080808080808080808080808080808080808080808680808582858685868c8e8b8e8e909f95959ea3a49e96969f928e8d8b8f8c868686858285808086808080808080808080808080808080808080808080808080808680808582858686868c8f8b8d8e929f96969ea4a59f97979f928f8e8c908b868786868286808086808080808080808080808080808080808080808080808080808680808682868687868b908c8e8f929f97979fa5a59d95959f918f8d8b8e8c868686848285808086808080808080808080808080808080808080808080808080808680808582848686868c8e8b8d8f919f95959da5a69e95959f918d8d8b8f8b858584848285808085808080808080808080808080808080808080808080808080808580808582848485858b8f8b8d8d919f95959ea6a79e95959f8f8e8d8b8f8a848584858085808085808080808080808080808080808080808080808080808080808580808580858485848a8f8b8d8e8f9f95959ea7a89e9595a0908f8d8b8e8b868685858185808086808080808080808080808080808080808080808080808080808680808581858586868b8e8b8d8f90a095959ea8a99d9596a0918f8d8b8f8b868686868285808086808080808080808080808080808080808080808080808080808680808582868686868b8f8b8d8f91a096959da9
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Nat := 0x8080808080808080808080808080808080807f7e7e7d7d7d7c7c7b7b7b7a7a7a807a7a7a7b7b7b7c7c7d7d7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7d7d7c7c7c7b7a7a7a807a7a7a7b7c7c7c7d7d7d7e7e7e80808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7e7c7d7d7c7c7c7b7b7b807b7b7b7c7c7c7d7d7c7e7e7e7e80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7d7d7c7c7b7b7b807b7b7b7c7c7d7d7d7d7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807f807e7e7e7e7c7c7c7b7b7a7a7a807a7a7a7b7b7c7c7c7e7e7e7e807f80808080808080808080808080808080808080808080808080808080808080808080807e7f7e7d7e7d7c7c7b7c7a7b7a797a807a797a7b7a7c7b7c7c7d7e7d7e7f7e80808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7b7b7b7a7a7a807a7a7a7b7b7b7c7c7d7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7d7d7c7b7b7b7a7a7a807a7a7a7b7b7b7c7d7d7d7e7e7e80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7d7d7c7c7b7b7b7b807b7b7b7b7c7c7d7d7d7d7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7d7c7c7b7b7b807b7b7b7c7c7d7d7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080807f807f7f7e7e7d7d7c7d7c7c7b7b7a7a807a7a7b7b7c7c7d7c7d7d7e7e7f7f807f80808080808080808080808080808080808080808080808080808080808080808080807f7e7f7e7d7d7c7b7c7b7a7a7a807a7a7a7b7c7b7c7d7d7e7f7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7e7d7d7c7c7b7b7a7b807b7a7b7b7c7c7d7d7e7e7e7e80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d7d7c7c7c7c7c7b807b7c7c7c7c7c7d7d7d7e7e7f7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7c7c7c7c7c7b7b7b807b7b7b7c7c7c7c7c7d7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7d7d7c7c7b7c7b7a7a7a807a7a7a7b7c7b7c7c7d7d7d7e7e80808080808080808080808080808080808080808080808080808080808080808080808080807e7d7e7d7d7d7d7d7c7b7b7b7b807b7b7b7b7c7d7d7d7d7d7e7d7e80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7c7c7c7c7b7b7b807b7b7b7c7c7c7c7d7d7d7d7e7f808080808080808080808080808080808080808080808080808080808080808080807f8080807f7e7e7d7c7c7c7c7c7b7b7a7b807b7a7b7b7c7c7c7c7c7d7e7e7f8080807f80808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7c7d7b7c7b7b7b807b7b7b7c7b7d7c7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f807e7e7d7d7d7c7c7c7b7b7b807b7b7b7c7c7c7d7d7d7e7e807f8080808080808080808080808080808080808080808080808080808080808080808080808080807e807c7d7d7c7d7c7c7b7b7b807b7b7b7c7c7d7c7d7d7c807e80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d807c7c7c7c7b7b7b7a7b807b7a7b7b7b7c7c7c7c807d7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d807d7d7c7c7c7b7b7b807b7b7b7c7c7c7d7d807d7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c807b7b7b7c7b7a7b807b7a7b7c7b7b7b807c7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7e7c807c7c7c7b7b7b807b7b7b7c7c7c807c7e7e7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7d7d7d7c7c807b7b7b7a7a807a7a7b7b7b807c7c7d7d7d7d7e7e8080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7d7c7c7d7b7b807b7a7a7b807b7a7a7b807b7b7d7c7c7d7d7e7e808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7d7c7c7b807a7a7980797a7a807b7c7c7d7e7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f807f7f7e7e7e7d7c7c7b7c807a7b807b7a807c7b7c7c7d7e7e7e7f7f807f808080808080808080808080808080808080808080808080808080808080808080807e7f7e7d7c7c7c7c7c7b7b7b7a807a807a807a7b7b7b7c7c7c7c7c7d7e7f7e8080808080808080808080808080808080808080808080808080808080808080808080807e7d7e7d7d7d7c7c7b7b7b7a8080807a7b7b7b7c7c7d7d7d7e7d7e808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807e7d7e7d7d7d7c7c7b7b7b7a8080807a7b7b7b7c7c7d7d7d7e7d7e8080808080808080808080808080808080808080808080808080808080808080808080807e7f7e7d7c7c7c7c7c7b7b7b7a807a807a807a7b7b7b7c7c7c7c7c7d7e7f7e808080808080808080808080808080808080808080808080808080808080808080807f807f7f7e7e7e7d7c7c7b7c807a7b807b7a807c7b7c7c7d7e7e7e7f7f807f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7d7c7c7b807a7a7980797a7a807b7c7c7d7e7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7d7c7c7d7b7b807b7a7a7b807b7a7a7b807b7b7d7c7c7d7d7e7e8080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7d7d7d7c7c807b7b7b7a7a807a7a7b7b7b807c7c7d7d7d7d7e7e8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7e7c807c7c7c7b7b7b807b7b7b7c7c7c807c7e7e7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c807b7b7b7c7b7a7b807b7a7b7c7b7b7b807c7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d807d7d7c7c7c7b7b7b807b7b7b7c7c7c7d7d807d7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d807c7c7c7c7b7b7b7a7b807b7a7b7b7b7c7c7c7c807d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807e807c7d7d7c7d7c7c7b7b7b807b7b7b7c7c7d7c7d7d7c807e8080808080808080808080808080808080808080808080808080808080808080808080808080807f807e7e7d7d7d7c7c7c7b7b7b807b7b7b7c7c7c7d7d7d7e7e807f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7c7d7b7c7b7b7b807b7b7b7c7b7d7c7d7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080807f8080807f7e7e7d7c7c7c7c7c7b7b7a7b807b7a7b7b7c7c7c7c7c7d7e7e7f8080807f808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7c7c7c7c7b7b7b807b7b7b7c7c7c7c7d7d7d7d7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807e7d7e7d7d7d7d7d7c7b7b7b7b807b7b7b7b7c7d7d7d7d7d7e7d7e80808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7d7d7c7c7b7c7b7a7a7a807a7a7a7b7c7b7c7c7d7d7d7e7e80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7c7c7c7c7c7b7b7b807b7b7b7c7c7c7c7c7d7e7f7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d7d7c7c7c7c7c7b807b7c7c7c7c7c7d7d7d7e7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7e7d7d7c7c7b7b7a7b807b7a7b7b7c7c7d7d7e7e7e7e8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f7e7d7d7c7b7c7b7a7a7a807a7a7a7b7c7b7c7d7d7e7f7e7f80808080808080808080808080808080808080808080808080808080808080808080807f807f7f7e7e7d7d7c7d7c7c7b7b7a7a807a7a7b7b7c7c7d7c7d7d7e7e7f7f807f80808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7d7c7c7b7b7b807b7b7b7c7c7d7d7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7d7d7c7c7b7b7b7b807b7b7b7b7c7c7d7d7d7d7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7d7d7c7b7b7b7a7a7a807a7a7a7b7b7b7c7d7d7d7e7e7e808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7b7b7b7a7a7a807a7a7a7b7b7b7c7c7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080807e7f7e7d7e7d7c7c7b7c7a7b7a797a807a797a7b7a7c7b7c7c7d7e7d7e7f7e80808080808080808080808080808080808080808080808080808080808080808080807f807e7e7e7e7c7c7c7b7b7a7a7a807a7a7a7b7b7c7c7c7e7e7e7e807f808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7d7d7c7c7b7b7b807b7b7b7c7c7d7d7d7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7e7c7d7d7c7c7c7b7b7b807b7b7b7c7c7c7d7d7c7e7e7e7e80808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7d7d7c7c7c7b7a7a7a807a7a7a7b7c7c7c7d7d7d7e7e7e808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7d7c7c7b7b7b7a7a7a807a7a7a7b7b7b7c7c7d7d7d7e7e7f808080808080808080808080808080808080
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def collisions : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000020000000000000000000000000000000000000002000000000020000000000000000100000000020000002000000000000002000000000000000000000000000000500000000000000000420000000000000000000000002000400000000000000020000000004000000000000000000020000000000102000000202000100020000000020002400000010000000020000000000000622000000102000030004010002000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==65-1) || rowBound 65 a m pre u v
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
theorem checked56 : every 4 (fun k=> good (56+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked60 : every 4 (fun k=> good (60+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked64 : every 1 (fun k=> good (64+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 65) : good a.val=true := by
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
  by_cases h56 : a.val < 60
  · have step := List.all_eq_true.mp checked56 (a.val-56) (List.mem_range.mpr (by omega))
    simpa only [show 56+(a.val-56)=a.val by omega] using step
  by_cases h60 : a.val < 64
  · have step := List.all_eq_true.mp checked60 (a.val-60) (List.mem_range.mpr (by omega))
    simpa only [show 60+(a.val-60)=a.val by omega] using step
  by_cases h64 : a.val < 65
  · have step := List.all_eq_true.mp checked64 (a.val-64) (List.mem_range.mpr (by omega))
    simpa only [show 64+(a.val-64)=a.val by omega] using step
  exact False.elim (by have :=a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 65)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 65, ∃ s : Finset (Fin 65), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidCondFast.replay (M:=collisions) (by decide) m pre u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a ha=> by have check:=all_rows a; simpa [good,ha] using check)
    (at_allowed (n:=65) (f:=fun a => surplus 65 a u v) (by decide +kernel)) p turn
end H2MidCond65
end

noncomputable section
namespace H2MidPack67
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x3ffffffdf6b61cc520000000000000001ffffef7fb9af43d60000000000000000fffff7f1f7190e5000000000000000007ffffdfb5aa6b0a000000000000000003ffffd4bf0d6310800000000000000001fffdefce520c62200000000000000000ffffff3b5e73b58000000000000000007ffff16a7104c62000000000000000003fff7790a1435ac000000000000000001fdadeb40cca12c0000000000000000005fbf985721ce120000000000000000007bfc83acea7b500000000000000000001d3b14cf34ca520000000000000000001fab6b509234880000000000000000000ffd2b1a5415ac0000000000000000000523986319ca520000000000000000000158859d4e59c400000000000000000001f11c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x3060bd72d58ad529509d325488d121407cf1d386cd19305cb152850992224078f1c3468c182c50a122040810203860a14284060c1830408081020193264c582f5cb562b54a54274c95223448501f3c78e9c3668d19305cb15284c912224078f1e3868d183058a12204070e1c3870c14203060810100ad5ab56a94a84e992a446890a03e78e9c3668c982e5cb15284c91120408101e3868c162c50910204080e183060a142850a101820408081000000054a952a54a54274c95223448501f3c74e1b3464c172c54a9426488901e3c70d1a3060b142848910203870e1828508101820408102020400000000264c993264c95223448501f3c74e1b3464c172c54a132448891204080f1e3868c162848912244880e1c3060a10204080c1020408081020408000012a54a952a54a911a24280f9e3a70d9a3260b962c54a1324488901e3868c183058a1224488101c3870c183060c1828408102030408102020408100b56ad5ab56ad5ab15aa52a13a64a911a24280f9e3a70d9a3260b962a54a942648911204078f1c3460b162c50910204070c14284060c102020000044891224489122448501f3c74e1b3464c172c54a13244480f1e3c78e1c3460c162c50a14244070e1c3860c183060c14285080c1830608081020402244891224489122448501f3c74e1b3464c172c54a142648891203c70d1a3460c183060b162850a14284891020408101c3060a1420306081010000f1e3c78f1e3c78f1e3c74e1b3464c172e58a952850992244480f1c3868d182c58a142850a142848810203860c182850810204080c18304080800078f1e3c78f1e3c78f1e3c78e9d386cd19305cb962a5099222408101e3870e1c3868d183058a122448810204080e182850a1018204081020204080408102040810204081020407cf1d3870d9a3260b962a50a14264c993264c911204078f1c3468d182c50a1224408101c30508101820404080000001b366cd9b366cd9b366cd9b366cd193060b972e58a94284c9122448891204080f1c3870d182c50a14244080e1c3860a14284080c18304080810200c993264c993264c993264c993260b962a509932448891203c78e1a3460c1628509122040810203870e183060a14285080c182040808102040000070e1c3870e1c3870e1c3870e1c386cd19305cb15284c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002c58b162c58b162c58b162c58b162c54a942850993264c911204080f1c3870e1c3460c183058a142850910204070c142850810183060810102040172e5cb972e5cb972e5cb972e5cb972e5cb162a54a13264c9922448912224480f1e3c70d183058b1428509101c3870c18284081018202040810000a142850a142850a142850a142850a14284c911203c78f1e3870e1c3460b162c58a12244891224489101c3060c142840810204081020304040810064c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d183060c183058b162c58b162850a142850a142448810203870c183060c14284060c1020200013264c993264c993264c993264c993264c993264c912244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9a3468c982e58b15284c912224078f1e3868d183058a14244880e183060a10203060c1010050a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3870d1a3460c183060c182c58a1224408101c3870e1c3060c18284080c182040808100000162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d1a3460b162c50a142850910204080e182850a14203060c183040810202000000060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a1420406080802040810204081020408102040810204081020408102040810204080f1c3468d1a3058b162c58a142848910204070c183060a101830608081020401020408102040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d182c58a14244080e1c3870e1c3860a14204060c183060808102040800050a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c54a952850992224080f1c3460c182c50912204070c18284060c183040400e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c1830404000000081020408102040810204081020408102040810204081020408102040810203c78f1e3868d183058a142448810203870e182850a101830408080003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c182c58b162850a14284880e1c3860a14285080c102040408000000142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a122448910203870e183060c1830508102030404081003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460c182c58a14244080e1c3050a101830408102020000d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3868c183060c1628509101c3060a142030608081003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c305081018202040801224489122448912244891224489122448912244891224489122448912244891224489122448912204070e182850a14203060c1820408081000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162848912244070e1c30508101820200000003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c14204060808010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c14285080c1830608081020400b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e182840608101000040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810203870c14284080c1830408080002448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c182c50910203860a1020304040070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e183050a1018304080800024489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14204080c101020400810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808100183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c10202000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a101820200204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080c101000c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18306080800408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040400102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[33,39,24,25,17,17,27,12,10,8,8,12,7,5,5,3,3,0,3,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,3,0,3,3,5,5,7,12,8,8,10,12,27,17,17,25,24,39,33]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-2,-3,-3,-4,-5,-5,-5,-5,-5,-5,-6,-6,0,-6,-6,-5,-5,-5,-5,-5,-5,-4,-3,-3,-2,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x20000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000400002000000000000000000400000000000000000000000000000020000000000000000000000000000000000000002000000000022000000000000000100000000020000002000000000010002000000000000000000000010000000500000000000000000420000020002000000004000002000400000000000010020000002024000001000000002000020000000000102000000202002100021000000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 67)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 67, ∃ s : Finset (Fin 67), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack67
end

noncomputable section
namespace H2MidCond69
open H2MidPackFast H2MidCondFast
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0xffffffdbbc8d435a00000000000000007ffffefee1a5680840000000000000003ffffffdf6b61cc520000000000000001ffffef76b9ad43d60000000000000000ffff77d1e7190e5000000000000000007ffffdfb5a26b0a000000000000000003fffed4bc0d6310800000000000000001fefdebce520c62200000000000000000ffffef3b5e73b58000000000000000007fef714a7104c62000000000000000003efc7610a1435ac000000000000000001fdaceb40cca12c0000000000000000005fb7985721ce120000000000000000007bfc83acea7b500000000000000000001d3b14cf34ca520000000000000000000f216b509234880000000000000000000f252b1a5415ac0000000000000000000523986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pre : Array Nat := #[0x2e5cb562b54a54274c95223448501f3c74e1b3464c172c54a142648911203c78e1a3058b162850a14244080e1c3060c1830508101830404080000000054a9529509d325488d121407cf1d386cd19305cb152850992224078e1a3460b142850a14244080e1c3860c14284060c10204081020408081020408000c183060bd72d58ad529509d325488d121407cf1d386cd19305cb152850992224078f1c3468c182c50a122040810203860a14284060c183040808102017af5ebd7ae5ab15aa52a13a64a911a24280f9e3a70d9b3464c172e58a94284c912224480f1c3870d183058b1424488101c3870e1c305080c182040402850a1428509d325488d121407cf1d386cd193060b962a54a1324448101e3c78f1c3460b162c50910204080e183060a142850a101820408081000000052a54a952a54a84e992a446890a03e78e9c3668c982e58a94284c911203c70e1a3060b162848910204080e1c3860a14204060810204080810000000008d1a3468d1a346890a03e78e9c3668c982e58a942648911204078f1c3870d1a3058a122448912244880e1c3060a10204080c1020408081020408000011a3468d1a3468d1a24280f9e3a70d9b3464c172c54a942648891204078e1a3060c162848912204070e1c3060c183060a10204080c1020408081020402c58b162c58b162c58ad529509d325488d121407cf1d386cd193260b962a54a942648911204078f1c3460b162c50910204070c14284060c10202000003e7cf9f3e7cf9f3e7cf9e3a70d9a3260b962a54a1324448901e3870e1c3468c183058b1428509101c3870e183060c183050a14203060c18202040810074e9d3a74e9d3a74e9d3a70d9a3260c172c54a132448912224078f1c3468d1a3460c183060b162850a14284891020408101c3060a1420306081010000e9d3a74e9d3a74e9d3a74e9c3668c982e58b1528509932444891203c70e1a3460b162850a142850a12204080e183060a142040810203060c102020001d3a74e9d3a74e9d3a74e9d3a74e1c3668c982e58b15285099222408101e3870e1c3868d183058a122448810204080e182850a1018204081020204080408102040810204081020408101f3c74e1c3668c982e58a942850993264c99324448101e3c70d1a3460b142848910204070c1420406081010200000006cd9b366cd9b366cd9b366cd9b366cd193060b972e58a94284c9122448891204080f1c3870d182c50a14244080e1c3860a14284080c18304080810200a952a54a952a54a952a54a952a54a95284c9112244810204080f1e3868d183058a142448810204080e1c3860c182850a142030608102020408100000183060c183060c183060c183060c18305cb152850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002c58b162c58b162c58b162c58b162c58b152a50a14264c9932444810203c70e1c3870d183060c162850a1424408101c3050a14204060c1820404081005cb972e5cb972e5cb972e5cb972e5cb972e5cb162a54a13264c9922448912224480f1e3c70d183058b1428509101c3870c1828408101820204081000091224489122448912244891224489122448912244480f1e3c78e1c3870d182c58b1628489122448912244070c183050a102040810204080c10102040193264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460c183060c162c58b162c58a142850a142850912204080e1c3060c183050a101830408080004c993264c993264c993264c993264c993264c993264c912244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3668d1a3260b962c54a1324488901e3c78e1a3460c162850912203860c18284080c18304040142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1c3468d183060c183060b162848910204070e1c3870c183060a10203060810202040000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3468d182c58b142850a142440810203860a14285080c183060c102040808000000183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a14204060808020408102040810204081020408102040810204081020408102040810203c70d1a3468c162c58b162850a1224408101c3060c18284060c1820204081004081020408102040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3460b162850910203870e1c3870e182850810183060c182020408102000142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b152a54a142648890203c70d183060b1424488101c3060a10183060c101003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c1830404000000081020408102040810204081020408102040810204081020408102040810204080f1e3c78e1a3460c162850912204080e1c3860a14284060c102020000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060b162c58a142850a12203870e182850a14203040810102000000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142848912244080e1c3860c183060c14204080c101020400d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d183060b162850910203870c14284060c1020408080003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3060c183058a14244070c18285080c182020400f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c30508101820204080122448912244891224489122448912244891224489122448912244891224489122448912244891224488101c3860a14285080c18306081020204000002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a1224489101c3870c142040608080000000e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c1420406080801020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c3050a14203060c1820204081002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e182840608101000040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080e1c3050a10203060c1020200009122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060b14244080e18284080c101001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860c14284060c10202000091224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428508102030404081002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1018202040060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183040808000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a10182020020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102030404003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830608080040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081010004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Nat := 0xad99a0a195958d8e98898787878986828483828082808082808080808080808080808080808080808080808080828080828082838482868987878789988e8d9595a1a099adab999ea195948c8e98888788878986828383828082808082808080808080808080808080808080808080808080828080828082838382868987888788988e8c9495a19e99abaa999fa195948d8f98898587858a86828383828082808082808080808080808080808080808080808080808080828080828082838382868a85878589988f8d9495a19f99aaa9999fa395978f8f99898888878b87838583828081808082808080808080808080808080808080808080808080828080818082838583878b87888889998f8f9795a39f99a9a8999fa193968d8f99898788888b87838382818082808082808080808080808080808080808080808080808080828080828081828383878b88888789998f8d9693a19f99a8a8999fa394968d90988a8888878b87828483818082808082808080808080808080808080808080808080808080828080828081838482878b8788888a98908d9694a39f99a8a7999ea295958a8f98898686868a86828382828081808082808080808080808080808080808080808080808080828080818082828382868a86868689988f8a9595a29e99a7a69a9fa294958d8f988a8988868a86828483818082808082808080808080808080808080808080808080808080828080828081838482868a8688898a988f8d9594a29f9aa6a7979fa194948c8e98888786868986818282818082808082808080808080808080808080808080808080808080828080828081828281868986868788988e8c9494a19f97a7a6999fa294958d8f998a8888878a87838483818082808082808080808080808080808080808080808080808080828080828081838483878a8788888a998f8d9594a29f99a6a6999fa296958c8e98898688858a85828383818082808081808080808080808080808080808080808080808080818080828081838382858a85888689988e8c9596a29f99a6a498a0a295958d8f998a8789868a86828383828081808082808080808080808080808080808080808080808080828080818082838382868a8689878a998f8d9595a2a098a4a4989fa194958d8e988a878885898582838381808180808280808080808080808080808080808080808080808082808081808183838285898588878a988e8d9594a19f98a4a5999fa294958d8f98898685868986828382818082808081808080808080808080808080808080808080808080818080828081828382868986858689988f8d9594a29f99a5a3989ea193938c8e98888687848985818282818081808081808080808080808080808080808080808080808080818080818081828281858984878688988e8c9393a19e98a3a4969ea293948c8d98878686858785828282818081808081808080808080808080808080808080808080808080818080818081828282858785868687988d8c9493a29e96a4a1999ea195958d8f98898888878a87828383818081808081808080808080808080808080808080808080808080818080818081838382878a87888889988f8d9595a19e99a1a299a0a295958b8e97898687868886828283818081808081808080808080808080808080808080808080808080818080818081838282868886878689978e8b9595a2a099a2a199a0a295968e90998a8888878b87838482818081808081808080808080808080808080808080808080808080818080818081828483878b8788888a99908e9695a2a099a1a09b9ea194968e8f998a888a878b87838382828081808081808080808080808080808080808080808080808080818080818082828383878b878a888a998f8e9694a19e9ba0a1999fa294948d8d98898687858985828282818081808081808080808080808080808080808080808080808080818080818081828282858985878689988d8d9494a29f99a19f989fa295958c8f98888687868986838383818081808081808080808080808080808080808080808080808080818080818081838383868986878688988f8c9595a29f989f9f9aa0a296968e909a8b8788878b87838483818081808081808080808080808080808080808080808080808080818080818081838483878b8788878b9a908e9696a2a09a9f9e9aa0a295968e8f98898787868b87828382818081808081808080808080808080808080808080808080808080818080818081828382878b86878789988f8e9695a2a09a9e9c999ea193958c8e988a8586868a86828182818081808081808080808080808080808080808080808080808080818080818081828182868a8686858a988e8c9593a19e999c9c989fa295978e8f988a8789868b87838482818081808081808080808080808080808080808080808080808080818080818081828483878b8689878a988f8e9795a29f989c9c999fa294968c8f99898687878b87828383818081808081808080808080808080808080808080808080808080818080818081838382878b87878689998f8c9694a29f999c9c9ba0a295978e90998a8788868b86828483818081808081808080808080808080808080808080808080808080818080818081838482868b8688878a99908e9795a2a09b9c9b999fa294948c8d98888686858a86818382818081808081808080808080808080808080808080808080808080818080818081828381868a85868688988d8c9494a29f999b99999fa194958c8e98888788858985828382818081808081808080808080808080808080808080808080808080818080818081828382858985888788988e8c9594a19f99999a9a9fa295968d8f98898889898988828382818081808081808080808080808080808080808080808080808080818080818081828382888989898889988f8d9695a29f9a9a9d9aa0a395968e8f998a8787868a86828483818081808081808080808080808080808080808080808080808080818080818081838482868a8687878a998f8e9695a3a09a9d9d9aa0a195968e8f998a8788868a86838483818081808081808080808080808080808080808080808080808080818080818081838483868a8688878a998f8e9695a1a09a9d9d9ba0a395978e8f99898888898b87828483818082808081808080808080808080808080808080808080808080818080828081838482878b89888889998f8e9795a3a09b9d8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080809d9ba0a395978e8f99898888898b87828483818082808081808080808080808080808080808080808080808080818080828081838482878b89888889998f8e9795a3a09b9d9d9aa0a195968e8f998a8788868a86838483818081808081808080808080808080808080808080808080808080818080818081838483868a8688878a998f8e9695a1a09a9d9d9aa0a395968e8f998a8787868a86828483818081808081808080808080808080808080808080808080808080818080818081838482868a8687878a998f8e9695a3a09a9d9a9a9fa295968d8f98898889898988828382818081808081808080808080808080808080808080808080808080818080818081828382888989898889988f8d9695a29f9a9a99999fa194958c8e98888788858985828382818081808081808080808080808080808080808080808080808080818080818081828382858985888788988e8c9594a19f99999b999fa294948c8d98888686858a86818382818081808081808080808080808080808080808080808080808080818080818081828381868a85868688988d8c9494a29f999b9c9ba0a295978e90998a8788868b86828483818081808081808080808080808080808080808080808080808080818080818081838482868b8688878a99908e9795a2a09b9c9c999fa294968c8f99898687878b87828383818081808081808080808080808080808080808080808080808080818080818081838382878b87878689998f8c9694a29f999c9c989fa295978e8f988a8789868b87838482818081808081808080808080808080808080808080808080808080818080818081828483878b8689878a988f8e9795a29f989c9c999ea193958c8e988a8586868a86828182818081808081808080808080808080808080808080808080808080818080818081828182868a8686858a988e8c9593a19e999c9e9aa0a295968e8f98898787868b87828382818081808081808080808080808080808080808080808080808080818080818081828382878b86878789988f8e9695a2a09a9e9f9aa0a296968e909a8b8788878b87838483818081808081808080808080808080808080808080808080808080818080818081838483878b8788878b9a908e9696a2a09a9f9f989fa295958c8f98888687868986838383818081808081808080808080808080808080808080808080808080818080818081838383868986878688988f8c9595a29f989fa1999fa294948d8d98898687858985828282818081808081808080808080808080808080808080808080808080818080818081828282858985878689988d8d9494a29f99a1a09b9ea194968e8f998a888a878b87838382828081808081808080808080808080808080808080808080808080818080818082828383878b878a888a998f8e9694a19e9ba0a199a0a295968e90998a8888878b87838482818081808081808080808080808080808080808080808080808080818080818081828483878b8788888a99908e9695a2a099a1a299a0a295958b8e97898687868886828283818081808081808080808080808080808080808080808080808080818080818081838282868886878689978e8b9595a2a099a2a1999ea195958d8f98898888878a87828383818081808081808080808080808080808080808080808080808080818080818081838382878a87888889988f8d9595a19e99a1a4969ea293948c8d98878686858785828282818081808081808080808080808080808080808080808080808080818080818081828282858785868687988d8c9493a29e96a4a3989ea193938c8e98888687848985818282818081808081808080808080808080808080808080808080808080818080818081828281858984878688988e8c9393a19e98a3a5999fa294958d8f98898685868986828382818082808081808080808080808080808080808080808080808080818080828081828382868986858689988f8d9594a29f99a5a4989fa194958d8e988a878885898582838381808180808280808080808080808080808080808080808080808082808081808183838285898588878a988e8d9594a19f98a4a498a0a295958d8f998a8789868a86828383828081808082808080808080808080808080808080808080808080828080818082838382868a8689878a998f8d9595a2a098a4a6999fa296958c8e98898688858a85828383818082808081808080808080808080808080808080808080808080818080828081838382858a85888689988e8c9596a29f99a6a6999fa294958d8f998a8888878a87838483818082808082808080808080808080808080808080808080808080828080828081838483878a8788888a998f8d9594a29f99a6a7979fa194948c8e98888786868986818282818082808082808080808080808080808080808080808080808080828080828081828281868986868788988e8c9494a19f97a7a69a9fa294958d8f988a8988868a86828483818082808082808080808080808080808080808080808080808080828080828081838482868a8688898a988f8d9594a29f9aa6a7999ea295958a8f98898686868a86828382828081808082808080808080808080808080808080808080808080828080818082828382868a86868689988f8a9595a29e99a7a8999fa394968d90988a8888878b87828483818082808082808080808080808080808080808080808080808080828080828081838482878b8788888a98908d9694a39f99a8a8999fa193968d8f99898788888b87838382818082808082808080808080808080808080808080808080808080828080828081828383878b88888789998f8d9693a19f99a8a9999fa395978f8f99898888878b87838583828081808082808080808080808080808080808080808080808080828080818082838583878b87888889998f8f9795a39f99a9aa999fa195948d8f98898587858a86828383828082808082808080808080808080808080808080808080808080828080828082838382868a85878589988f8d9495a19f99aaab999ea195948c8e98888788878986828383828082808082808080808080808080808080808080808080808080828080828082838382868987888788988e8c9495a19e99abad99a0a195958d8e98898787878986828483828082808082808080808080808080808080808080808080808080828080828082838482868987878789988e8d9595a1a099ad
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Nat := 0x808080808080808080808080808080808080807f7e7e7d7e7c7d7c7c7c7b7a7b7a7a807a7a7b7a7b7c7c7c7d7c7e7d7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7c7d7d7c7c7c7a7a7b807b7a7a7c7c7c7d7d7c7e7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d7d7d7c7b7c7b7b7a7a807a7a7b7b7c7b7c7d7d7d7d7e7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080807f807f7e7d7d7c7c7b7a7b7b7a7a7a7a7980797a7a7a7a7b7b7a7b7c7c7d7d7e7f807f808080808080808080808080808080808080808080808080808080808080808080807f807f7e7d7d7e7d7b7b7c7a7a797a79798079797a797a7a7c7b7b7d7e7d7d7e7f807f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7d7b7c7b797a7a79798079797a7a797b7c7b7d7d7d7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7b7c7d7b7b7b7a807a7b7b7b7d7c7b7d7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c7d7c7b7b7a7b7a787a807a787a7b7a7b7b7c7d7c7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f807f7f7e7d7e7d7d7c7b7b7c7b7a807a7b7c7b7b7c7d7d7e7d7e7f7f807f7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7d7c7d7b7b7b7a7a7a79798079797a7a7a7b7b7b7d7c7d7d7d7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7e7d7d7d7c7c7b7b7b797b807b797b7b7b7c7c7d7d7d7e7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7d7c7c7c7b7b7b7a7a7a807a7a7a7b7b7b7c7c7c7d7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807f807f7e7e7e7d7d7d7c7c7b7b7a7a7b807b7a7a7b7b7c7c7d7d7d7e7e7e7f807f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7d7c7c7b7b7b7b7b7a807a7b7b7b7b7b7c7c7d7d7d7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7d7b7c7c7b797b807b797b7c7c7b7d7d7d7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7f7e7e7e7d7d7c7c7c7c7b807b7c7c7c7c7d7d7e7e7e7f7e7e80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c7c7c7b7a7a7a797b807b797a7a7a7b7c7c7c7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f80807e7f7d7d7e7d7c7b7c7b7b797a807a797b7b7c7b7c7d7e7d7d7f7e80807f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7d7d7d7c7c7c7b7a7a7a797979807979797a7a7a7b7c7c7c7d7d7d7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f80807f7d7d7d7c7c7b7a7a797a787779807977787a797a7a7b7c7c7d7d7d7f80807f8080808080808080808080808080808080808080808080808080808080808080808080807f807f7f7f7d7e7c7c7b7d7c7b7b7b807b7b7b7c7d7b7c7c7e7d7f7f7f807f8080808080808080808080808080808080808080808080808080808080808080808080808080807e807e7e7d7d7c7d7c7b7b7b7a7a807a7a7b7b7b7c7d7c7d7d7e7e807e80808080808080808080808080808080808080808080808080808080808080808080808080807e7f7f7e807d7c7b7b7b7a7a7a7a7a7980797a7a7a7a7a7b7b7b7c7d807e7f7f7e808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e807c7d7b7b7b7b7a7a7a7a807a7a7a7a7b7b7b7b7d7c807e7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f7e807d7d7c7c7b7a7b7b7a807a7b7b7a7b7c7c7d7d807e7f7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d807b7c7b7a7a7a7a7a807a7a7a7a7a7b7c7b807d7d7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f807e7e7e7e7d7c807b7b7b7a7b7b7980797b7b7a7b7b7b807c7d7e7e7e7e807f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7d7b807a7a7b7a797a807a797a7b7a7a807b7d7c7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7f7d7e7c7d807b7c7c7b7b807b7b7c7c7b807d7c7e7d7f7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7d7c7c7b807b79797b807b79797b807b7c7c7d7d7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7c7b79807979798079797980797b7c7c7c7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7c7c7c7b7a7b807a7a807a7a807b7a7b7c7c7c7c7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7c7d7c7b7b7a7b7a807b807b807a7b7a7b7b7c7d7c7d7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7c7c7b7b7b7a7a797980808079797a7a7b7b7b7c7c7d7d7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7c7c7b7b7b7a7a797980808079797a7a7b7b7b7c7c7d7d7e7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7c7d7c7b7b7a7b7a807b807b807a7b7a7b7b7c7d7c7d7d7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7c7c7c7b7a7b807a7a807a7a807b7a7b7c7c7c7c7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7c7b79807979798079797980797b7c7c7c7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7d7c7c7b807b79797b807b79797b807b7c7c7d7d7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7f7d7e7c7d807b7c7c7b7b807b7b7c7c7b807d7c7e7d7f7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7d7b807a7a7b7a797a807a797a7b7a7a807b7d7c7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080807f807e7e7e7e7d7c807b7b7b7a7b7b7980797b7b7a7b7b7b807c7d7e7e7e7e807f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d807b7c7b7a7a7a7a7a807a7a7a7a7a7b7c7b807d7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f7e807d7d7c7c7b7a7b7b7a807a7b7b7a7b7c7c7d7d807e7f7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e807c7d7b7b7b7b7a7a7a7a807a7a7a7a7b7b7b7b7d7c807e7f7f7f808080808080808080808080808080808080808080808080808080808080808080808080807e7f7f7e807d7c7b7b7b7a7a7a7a7a7980797a7a7a7a7a7b7b7b7c7d807e7f7f7e80808080808080808080808080808080808080808080808080808080808080808080808080807e807e7e7d7d7c7d7c7b7b7b7a7a807a7a7b7b7b7c7d7c7d7d7e7e807e8080808080808080808080808080808080808080808080808080808080808080808080808080807f807f7f7f7d7e7c7c7b7d7c7b7b7b807b7b7b7c7d7b7c7c7e7d7f7f7f807f8080808080808080808080808080808080808080808080808080808080808080808080807f80807f7d7d7d7c7c7b7a7a797a787779807977787a797a7a7b7c7c7d7d7d7f80807f8080808080808080808080808080808080808080808080808080808080808080808080807f7f7d7d7d7c7c7c7b7a7a7a797979807979797a7a7a7b7c7c7c7d7d7d7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f80807e7f7d7d7e7d7c7b7c7b7b797a807a797b7b7c7b7c7d7e7d7d7f7e80807f80808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c7c7c7b7a7a7a797b807b797a7a7a7b7c7c7c7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7f7e7e7e7d7d7c7c7c7c7b807b7c7c7c7c7d7d7e7e7e7f7e7e80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7d7b7c7c7b797b807b797b7c7c7b7d7d7d7e7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7d7c7c7b7b7b7b7b7a807a7b7b7b7b7b7c7c7d7d7d7e7f7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f807f7e7e7e7d7d7d7c7c7b7b7a7a7b807b7a7a7b7b7c7c7d7d7d7e7e7e7f807f808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7d7c7c7c7b7b7b7a7a7a807a7a7a7b7b7b7c7c7c7d7e7e7e7e7f808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7e7d7d7d7c7c7b7b7b797b807b797b7b7b7c7c7d7d7d7e7e7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7d7c7d7b7b7b7a7a7a79798079797a7a7a7b7b7b7d7c7d7d7d7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080807f7f807f7f7e7d7e7d7d7c7b7b7c7b7a807a7b7c7b7b7c7d7d7e7d7e7f7f807f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c7d7c7b7b7a7b7a787a807a787a7b7a7b7b7c7d7c7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7b7c7d7b7b7b7a807a7b7b7b7d7c7b7d7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7d7d7b7c7b797a7a79798079797a7a797b7c7b7d7d7d7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080807f807f7e7d7d7e7d7b7b7c7a7a797a79798079797a797a7a7c7b7b7d7e7d7d7e7f807f808080808080808080808080808080808080808080808080808080808080808080807f807f7e7d7d7c7c7b7a7b7b7a7a7a7a7980797a7a7a7a7b7b7a7b7c7c7d7d7e7f807f80808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d7d7d7c7b7c7b7b7a7a807a7a7b7b7c7b7c7d7d7d7d7e7e7f7f7f808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7c7d7d7c7c7c7a7a7b807b7a7a7c7c7c7d7d7c7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7e7c7d7c7c7c7b7a7b7a7a807a7a7b7a7b7c7c7c7d7c7e7d7e7e7f80808080808080808080808080808080808080
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def collisions : Nat := 0x20000000000000000000000000000020000000000000000000000000000000000020000000000000000000000100000000000000000000000000000020000000000000000000000000000000000000002100000000400002000000000000000000400000000000000000000000000000020020000000000020004000000000100002000002000000004022000100000000000120000000020010002000020000010002000000000000002000000010004000500020000000000000420020020002100000006000002100400000000000010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==69-1) || rowBound 69 a m pre u v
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
theorem checked56 : every 4 (fun k=> good (56+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked60 : every 4 (fun k=> good (60+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked64 : every 4 (fun k=> good (64+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked68 : every 1 (fun k=> good (68+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 69) : good a.val=true := by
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
  by_cases h56 : a.val < 60
  · have step := List.all_eq_true.mp checked56 (a.val-56) (List.mem_range.mpr (by omega))
    simpa only [show 56+(a.val-56)=a.val by omega] using step
  by_cases h60 : a.val < 64
  · have step := List.all_eq_true.mp checked60 (a.val-60) (List.mem_range.mpr (by omega))
    simpa only [show 60+(a.val-60)=a.val by omega] using step
  by_cases h64 : a.val < 68
  · have step := List.all_eq_true.mp checked64 (a.val-64) (List.mem_range.mpr (by omega))
    simpa only [show 64+(a.val-64)=a.val by omega] using step
  by_cases h68 : a.val < 69
  · have step := List.all_eq_true.mp checked68 (a.val-68) (List.mem_range.mpr (by omega))
    simpa only [show 68+(a.val-68)=a.val by omega] using step
  exact False.elim (by have :=a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 69)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 69, ∃ s : Finset (Fin 69), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidCondFast.replay (M:=collisions) (by decide) m pre u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a ha=> by have check:=all_rows a; simpa [good,ha] using check)
    (at_allowed (n:=69) (f:=fun a => surplus 69 a u v) (by decide +kernel)) p turn
end H2MidCond69
end

noncomputable section
namespace H2MidPack71
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x3ffffffebdbdef48dc000000000000001fffff6fbcf788ce22000000000000000ffffffdbbc8d435a00000000000000007ffffefee1a5680840000000000000003fffff79f6141cc520000000000000001ffffeb76b9ad43d60000000000000000fff777d1e7190e5000000000000000007ffffd7b5a26b0a000000000000000003ffbed43c0d6310800000000000000001defdeace520c62200000000000000000ffffeb3b5e73b58000000000000000007fef304a7104c62000000000000000002efc6610a1435ac000000000000000001f5ac6b40cca12c0000000000000000005f97985721ce120000000000000000007bdc83acea7b500000000000000000001d3314cf34ca520000000000000000000f216b509234880000000000000000000f252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x376ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668d193260b962a54a1326488901e3c70d182c58a12203870c183050a14284060c101000183060bd72d58ad529509d325488d121407cf1d386cd9a3264c172c54a142648890204078e1a3060b142440810203870e1c3050a142030408102020408100b972e5cb562b54a54274c95223448501f3c74e1b3464c172c54a142648911203c78e1a3058b162850a14244080e1c3060c1830508101830404080000000054a952a54a54274c95223448501f3c74e1b3464c172c54a1426488901e3868d182c50a142850910203870e183050a10183040810204081020204081020002b56ad5ab56a94a84e992a446890a03e78e9c3668c982e58a95284c911224480f1c3460c162850a1428489102040810203860a14284060c1830408081020172e5cb972e5cb562b54a54274c95223448501f3c74e1b3468c99305cb962a50a132448891203c70e1c3460c162c50912204070e1c3870c142030608101009d3a74e9d3a74e992a446890a03e78e9c366cd193060b962a54a1324448101e3c78f1c3460b162c50910204080e183060a142850a101820408081000000050a142850a1428509d325488d121407cf1d386cd19305cb15284c992244480f1c3868c182c58a122440810203870e18285081018204081020204000000002142850a142850a14280f9e3a70d9a3260b962c54a1324448901e3c70e1a3468d1a3058a122448912244880e1c3060a10204080c1020408081020408000010a142850a142850a14280f9e3c74e1b3468c982e58a94284c911204078f1c3868c183058a1224488101c3870c183060c1828408102030408102020408100ad5ab56ad5ab56ad5ab56a94a84e992a446890a03e78e9c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000003a74e9d3a74e9d3a74e9d3a70d9a3260b962a50993244480f1e3c70d1a3468d1a3060c162c50a14244070e1c3860c183060c14285080c1830608081020401b366cd9b366cd9b366cd9b3668d19305cb962a509922244891203c78f1c3468d1a3460c183060b162850a14284891020408101c3060a1420306081010000d9b366cd9b366cd9b366cd9b3668c982e58b152a509932448890204080f1c3868d182c58a142850a142848810203860c182850810204080c18304080800070e1c3870e1c3870e1c3870e1c3870d9b3464c172c54a95285099222408101e3870e1c3868d183058a122448810204080e182850a10182040810202040803e7cf9f3e7cf9f3e7cf9f3e7cf9f3e78e9c366cd19305cb962a50a14264c993264c911204078f1c3468d182c50a1224408101c30508101820404080000001a3468d1a3468d1a3468d1a3468d1a3468c982e5cb162c54a14284c9122448891204080f1c3870d182c50a14244080e1c3860a14284080c18304080810200a952a54a952a54a952a54a952a54a952a54a1324448912040810203c78e1a3460c1628509122040810203870e183060a14285080c182040808102040000060c183060c183060c183060c183060c18305cb152850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a50a142850993264c911204080f1c3870e1c3460c183058a142850910204070c142850810183060810102040172e5cb972e5cb972e5cb972e5cb972e5cb972e5cb162a54a13264c9922448912224480f1e3c70d183058b1428509101c3870c18284081018202040810000912244891224489122448912244891224489122448911203c78f1e3870e1c3460b162c58a12244891224489101c3060c142840810204081020304040810064c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d183060c183058b162c58b162850a142850a142448810203870c183060c14284060c1020200013264c993264c993264c993264c993264c993264c993264c912244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9a3468c982e58b15284c912224078f1e3868d183058a14244880e183060a10203060c1010050a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3870d1a3460c183060c182c58a1224408101c3870e1c3060c18284080c182040808100000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d1a3460b162c50a142850910204080e182850a14203060c183040810202000000060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a14204060808020408102040810204081020408102040810204081020408102040810204080f1c3468d1a3058b162c58a142848910204070c183060a1018306080810204010204081020408102040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d182c58a14244080e1c3870e1c3860a14204060c183060808102040800050a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c54a952850992224080f1c3460c182c50912204070c18284060c183040400e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c18304040000000810204081020408102040810204081020408102040810204081020408102040810203c78f1e3868d183058a142448810203870e182850a101830408080003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c182c58b162850a14284880e1c3860a14285080c102040408000000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a122448910203870e183060c1830508102030404081003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460c182c58a14244080e1c3050a101830408102020000d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3868c183060c1628509101c3060a142030608081003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c3050810182020408012244891224489122448912244891224489122448912244891224489122448912244891224489122448912204070e182850a14203060c1820408081000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162848912244070e1c30508101820200000003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c142040608080102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c14285080c1830608081020400b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e1828406081010000408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810203870c14284080c18304080800024489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c182c50910203860a1020304040070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e183050a10183040808000244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14204080c1010204008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808100183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c10202000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1018202002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080c101000c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060808004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040400102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[42,32,27,21,22,30,17,17,9,11,21,6,4,6,6,8,5,1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1,5,8,6,6,4,6,21,11,9,17,17,30,22,21,27,32,42]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-2,-3,-3,-3,-4,-5,-5,-6,-6,-6,-6,-6,-6,0,-6,-6,-6,-6,-6,-6,-5,-5,-4,-3,-3,-3,-2,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x400000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000100000000000000000020000000000000000000100000000020000000000000000000000002000000000020000000000000000000000100000000000000000002000000000020000000000000000000000040000000000010002100000000400002000000000000000000400000000000000000000000000000020020000040000020004000000000100002000002000000004022000100000000000122000000020050002000022000010002000000000200022000410010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 71)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 71, ∃ s : Finset (Fin 71), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack71
end

noncomputable section
namespace H2MidPack73
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0xfffffffff5591695ac000000000000007ffffc77fd8e31c042000000000000003ffffffebdbdef48dc000000000000001fffff6f9ce780ce22000000000000000ffffffd39c0d435a00000000000000007fffdefee1a5680840000000000000003fffff79e6141cc520000000000000001ff7fea7699ad43d60000000000000000fdf7735167190e5000000000000000007ffefd6b5a26b0a000000000000000003ffbed43c0d6310800000000000000001deed48ce520c62200000000000000000fdf5eb3b5e73b58000000000000000007fcf104a7104c62000000000000000002eec4610a1435ac000000000000000001f5ac6b40cca12c0000000000000000005e97985721ce120000000000000000003b9c83acea7b500000000000000000001c3314cf34ca520000000000000000000d216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x356ad19b262c17ae5ab15aa52a13a64a911a24280f9e3a70d9a3260b962a5099222448101e3c70e1a3060c162c58b1428488101c3870c18285080c18204040005ab56ac56a94a84e992a446890a03e78e9c3668c983060c172c54a9426488901e3868c182c50a14284880e1c3870c142850a1018204081020408101020408100ddbb76ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668d193260b962a54a1326488901e3c70d182c58a12203870c183050a14284060c10100016ad5ab56ac56a94a84e992a446890a03e78e9c3668c98305cb162a5099222448901e3870e1a3058b16284880e1c3870e1c3870c14285080c1020408081020402b56ad5ab56a94a84e992a446890a03e78e9c3668c982e58a942648891204080f1c3468d182c50a142850a14244080e1c3060c1830508101830404080000000052a54a952a54a84e992a446890a03e78e9c3668c98305cb152850992224078e1a3460b142850a14244080e1c3860c14284060c10204081020408081020408000a952a54a952a54a54274c95223448501f3c74e1b3464c172c54a142648890204078e1a3060c162850a1428489102040810203860a14284060c183040808102015ab56ad5ab56ad5aa52a13a64a911a2448501f3c74e1b3464c182e5cb162c54a132648891204080f1c3870d183058b1424488101c3870e1c305080c1820404023468d1a3468d1a346890a03e78e9d386cd193060b962a54a132448911204078f1c3870e1a3460b162c50910204080e183060a142850a10182040808100000004c993264c993264c99325488d121407cf1d386cd193060b962a5099224448901e3c70e1a3060b162848910204080e1c3860a1420406081020408081000000000850a142850a142850a14280f9e3a70d9a3260b962c54a1324448901e3c70e1a3468d1a3058a122448912244880e1c3060a10204080c102040808102040800000e9d3a74e9d3a74e9d3a74e9c3668d19305cb162a509932444890203c78f1c3870e1a3060c162848912204070e1c3060c183060a10204080c1020408081020402850a142850a142850a1428509d325488d1224280f9e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c1020200000366cd9b366cd9b366cd9b366cd9a3260b962a5099224488901e3870e1c3468d1a3468c183058b1428509101c3870e183060c183050a14203060c18202040810064c993264c993264c993264c993260c172c54a94264891120408101e3c78f1c3468d1a3460c183060b162850a14284891020408101c3060a1420306081010000d9b366cd9b366cd9b366cd9b366cd9a3260b962c54a94264c9122240810203c70e1a3460b162850a142850a12204080e183060a142040810203060c102020001b366cd9b366cd9b366cd9b366cd9b366cd1a3260b962c54a95285099222408101e3870e1c3868d183058a122448810204080e182850a10182040810202040803a74e9d3a74e9d3a74e9d3a74e9d3a74e9d386cd1a3260b972e58a942850993264c99324448101e3c70d1a3460b142848910204070c14204060810102000000064c993264c993264c993264c993264c993264c172c58b162c54a14284c9122448891204080f1c3870d182c50a14244080e1c3860a14284080c18304080810200a142850a142850a142850a142850a142850a1426489112244810204080f1e3868d183058a142448810204080e1c3860c182850a142030608102020408100000162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a942850a14264c9932444810203c70e1c3870d183060c162850a1424408101c3050a14204060c1820404081005cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb162a54a13264c9922448912224480f1e3c70d183058b1428509101c3870c18284081018202040810000912244891224489122448912244891224489122448912244480f1e3c78e1c3870d182c58b1628489122448912244070c183050a102040810204080c10102040193264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460c183060c162c58b162c58a142850a142850912204080e1c3060c183050a101830408080004c993264c993264c993264c993264c993264c993264c993264c912244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3668d1a3260b962c54a1324488901e3c78e1a3460c162850912203860c18284080c18304040142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1c3468d183060c183060b162848910204070e1c3870c183060a10203060810202040000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3468d182c58b142850a142440810203860a14285080c183060c102040808000000183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a142040608080204081020408102040810204081020408102040810204081020408102040810203c70d1a3468c162c58b162850a1224408101c3060c18284060c18202040810040810204081020408102040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3460b162850910203870e1c3870e182850810183060c182020408102000142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b152a54a142648890203c70d183060b1424488101c3060a10183060c101003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c18304040000000810204081020408102040810204081020408102040810204081020408102040810204080f1e3c78e1a3460c162850912204080e1c3860a14284060c102020000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060b162c58a142850a12203870e182850a14203040810102000000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142848912244080e1c3860c183060c14204080c101020400d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d183060b162850910203870c14284060c1020408080003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3060c183058a14244070c18285080c182020400f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c305081018202040801224489122448912244891224489122448912244891224489122448912244891224489122448912244891224488101c3860a14285080c18306081020204000002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a1224489101c3870c142040608080000000e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c14204060808010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c3050a14203060c1820204081002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e1828406081010000408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080e1c3050a10203060c10202000091224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060b14244080e18284080c101001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860c14284060c102020000912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14285081020304040810020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1018202040060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183040808000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a101820200204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102030404003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18306080800408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081010004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[37,27,39,26,20,19,18,25,13,14,7,7,18,4,3,5,5,6,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,6,5,5,3,4,18,7,7,14,13,25,18,19,20,26,39,27,37]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-3,-3,-4,-4,-4,-5,-5,-5,-6,-6,-6,-6,-7,0,-7,-6,-6,-6,-6,-5,-5,-5,-4,-4,-4,-3,-3,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x4000000000000000000000002000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000400000000000000000004000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000100000000000000000020002000000000000000100000000020000000200000000000000002000000000020002000400000000000000100000000002000000002000000000022000000000000004000010040000020002010002100000000400002002000000000010000400000202000000000004000002000020020000040000020004010000000104002010002002000004022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 73)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 73, ∃ s : Finset (Fin 73), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack73
end

noncomputable section
namespace H2MidPack75
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x3fffff7d5dcf611c23200000000000001fffffffacb5244a1a400000000000000fffffffff5591495ac000000000000007ffffc37bd8631c042000000000000003ffff7febdb96f48dc000000000000001fffff6f98e780ce22000000000000000ffffffd3940d435a00000000000000007fffd6dca1a5680840000000000000003dfff779a6141cc520000000000000001ff6fea7699ad43d60000000000000000fdf7731167190e5000000000000000007ffeed4b5a26b0a0000000000000000035fbad43c0d6310800000000000000001dee908ce520c62200000000000000000f5f5eb3b5e73b58000000000000000003dc3104a7104c62000000000000000002ec84610a1435ac000000000000000001d5ac6b40cca12c0000000000000000001e17985721ce120000000000000000002b9c83acea7b500000000000000000000c3314cf34ca5200000000000000000005216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x3162c17ae5ab15aa52a13a64a911a24280f9e3a70d9b3464c172c58a952850992224480f1c3870d182c50a122040810203870e1c3050810204080c183060808102017af5eb96ac56a94a84e992a446890a03e78e9c3668c982e58a942648891204078e1c3868d182c58a142448910204070e1c3860c182850810204080c102020408000d1a3468cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c911204078f1c3868d182c58b142850a1224408101c3870c18285080c182040400054a952a54a54274c95223448501f3c74e1b3464c172c54a952a54a1326488901e3c70d182c58a122448912203870e1c3050a14284060810204081020404081020403468d1a3468cd93160bd72d58ad529509d325488d1224280f9e3a70d9a3260c172e58a94264c911224078e1c3868d182c58a12203870c183050a14284060c101000162c58b162c58ad529509d325488d121407cf1d386cd19305cb962a54a132444810203c70e1c3868c162c58a12203870e1c3870e1c3050a142030408102020408100a952a54a952a54a54274c95223448501f3c74e1b3464c172c54a1324448101e3c78e1a3060c162c50a142850a14244080e1c3060c183050810183040408000000004a952a54a952a54a911a24280f9e3a70d9a3260b962a50a132648891203c78e1a3060c162c50a142850910203870e183050a1018304081020408102020408102000274e9d3a74e9d3a74e992a4468d121407cf1d386cd19305cb162a50993244480f1e3c70d1a3060c162850a1428489102040810203860a14284060c1830408081020152a54a952a54a952a54a54274c9522344850a03e7cf1d386cd193060b972c58b15284c9922244810203c70e1c3460c162c50912204070e1c3870c142030608101008912244891224489122448501f3c74e1c3668c982e5cb15285099222448901e3c78f1c3870e1a3460b162c50910204080e183060a142850a1018204080810000000489122448912244891224488d121407cf1d386cd19305cb162a509932444890203c78f1c3868c182c58a122440810203870e18285081018204081020204000000001e3c78f1e3c78f1e3c78f1e3c74e1c366cd19305cb152a5099224448901e3c70e1a3468d1a3058a122448912244880e1c3060a10204080c102040808102040800000d9b366cd9b366cd9b366cd9b3668c98305cb1528509922244810203c78f1e3c70e1c3868c183058a1224488101c3870c183060c18284081020304081020204081009d3a74e9d3a74e9d3a74e9d3a74e992a4468d1224280f9e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000002e5cb972e5cb972e5cb972e5cb972e5cb15284c9922240810204078e1c3870d1a3468d1a3060c162c50a14244070e1c3860c183060c14285080c183060808102040172e5cb972e5cb972e5cb972e5cb972e58b15284c992224489020408101e3c78f1c3468d1a3460c183060b162850a14284891020408101c3060a1420306081010000d1a3468d1a3468d1a3468d1a3468d1a3464c172e58b152a509932448890204080f1c3868d182c58a142850a142848810203860c182850810204080c18304080800064c993264c993264c993264c993264c993264c99305cb152a54a95285099222408101e3870e1c3868d183058a122448810204080e182850a10182040810202040803870e1c3870e1c3870e1c3870e1c3870e1c3870d9b3468c982e5cb962a50a14264c993264c911204078f1c3468d182c50a1224408101c3050810182040408000000183060c183060c183060c183060c183060c183060c172c58b162c54a14284c9122448891204080f1c3870d182c50a14244080e1c3860a14284080c18304080810200993264c993264c993264c993264c993264c993264c99224448912040810203c78e1a3460c1628509122040810203870e183060a14285080c182040808102040000058b162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a952a50a142850993264c911204080f1c3870e1c3460c183058a142850910204070c142850810183060810102040172e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb162a54a13264c9922448912224480f1e3c70d183058b1428509101c3870c182840810182020408100009122448912244891224489122448912244891224489122448911203c78f1e3870e1c3460b162c58a12244891224489101c3060c142840810204081020304040810064c993264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d183060c183058b162c58b162850a142850a142448810203870c183060c14284060c1020200013264c993264c993264c993264c993264c993264c993264c993264c912244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9a3468c982e58b15284c912224078f1e3868d183058a14244880e183060a10203060c1010050a142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3870d1a3460c183060c182c58a1224408101c3870e1c3060c18284080c182040808100000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d1a3460b162c50a142850910204080e182850a14203060c183040810202000000060c183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a142040608080204081020408102040810204081020408102040810204081020408102040810204080f1c3468d1a3058b162c58a142848910204070c183060a10183060808102040102040810204081020408102040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d182c58a14244080e1c3870e1c3860a14204060c183060808102040800050a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c54a952850992224080f1c3460c182c50912204070c18284060c183040400e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c183040400000008102040810204081020408102040810204081020408102040810204081020408102040810203c78f1e3868d183058a142448810203870e182850a101830408080003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c182c58b162850a14284880e1c3860a14285080c102040408000000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a122448910203870e183060c1830508102030404081003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460c182c58a14244080e1c3050a101830408102020000d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3868c183060c1628509101c3060a142030608081003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c30508101820204080122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912204070e182850a14203060c1820408081000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162848912244070e1c30508101820200000003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c1420406080801020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c14285080c1830608081020400b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e18284060810100004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810203870c14284080c183040808000244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c182c50910203860a1020304040070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e183050a101830408080002448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14204080c10102040081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808100183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c10202000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a10182020020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080c101000c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830608080040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040400102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[32,28,32,22,35,23,15,13,13,22,9,9,5,4,15,3,2,4,3,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,3,4,2,3,15,4,5,9,9,22,13,13,15,23,35,22,32,28,32]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-2,-3,-3,-3,-3,-4,-4,-4,-4,-5,-5,-5,-5,-6,-6,0,-6,-6,-5,-5,-5,-5,-4,-4,-4,-4,-3,-3,-3,-3,-2,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000004000000000000000000000002000020000000000000000004000000000000000000000020000000000000002000000000000000000000000000000400000000020000000004000000000020000000000000000000000000000000000006000000000000000002000000000000002000000000000000100020000000000000020002000000000000000100000000020004000200000000000000002000000004020002000400000000000000100410000002000020002000000100022000002002000004000014040020020002010002100420000400022002000004000010000420000216000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 75)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 75, ∃ s : Finset (Fin 75), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack75
end

noncomputable section
namespace H2MidPack77
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0xfffffddf3fccf384a7000000000000007fffffbf6d6ace7739800000000000003fffff7d5dce601c23200000000000001fffffffa4b5244a1a400000000000000fffffffdf5591495ac000000000000007ffefc37bc8631c042000000000000003ffff7febdb16f48dc000000000000001ffbff6b90a780ce22000000000000000fffb7cd2940d435a00000000000000006fefd6dca1a5680840000000000000003dfff779a6141cc520000000000000001fd6fca7699ad43d60000000000000000fde7611167190e5000000000000000007f7eed4b5a26b0a0000000000000000035fbad43c0d6310800000000000000001dee908ce520c62200000000000000000f515eb3b5e73b58000000000000000002dc3104a7104c62000000000000000002ec84610a1435ac000000000000000001d5ac6b40cca12c0000000000000000000e17985721ce12000000000000000000239c83acea7b500000000000000000000c3314cf34ca5200000000000000000005216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x356ad19b262c17ae5ab15aa52a13a64a911a24280f9f3c74e1c3668c982e5cb962a50992224078f1e3868d1a3058a12244880e183060c182850a10203060c10100000006eddbb66ad19b262c17ae5ab15aa52a13a64a911a24280f9f3c74e1b3464c982e5cb152a50a132448891204078e1c3868c162c58a12204070c14285080c102040400000bd7af5eb96ac56a94a84e992a446890a03e78e9c3668c99305cb15285099324488901e3c70d183060b1424489101c3870e1c3870e1c3050810204080c1830608081020172e5cb972d58ad529509d325488d121407cf1d386cd19305cb15284c911204078f1e3870e1a3460b16285091224408101c3870e183060a1420408102030408081020003366cd9b366c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a95284c911204078f1c3868d182c58b142850a1224408101c3870c18285080c182040400050a142850a14274c95223448501f3c74e1b3468c982e58a942850a142648911203c70e1a3058a142848912244880e1c3870c142850a1018204081020408101020408100cd9b366cd9b366c98b05eb96ac56a94a84e992a446890a1407cf1d386cd19305cb962c54a132448890203c70e1c3868d182c58a12203870c183050a14284060c101000142850a142850a14274c95223448501f3c78e9c3668c982e58a94284c912224480f1c3870d1a3468d183058b16284880e1c3870e1c3870c14285080c102040808102040254a952a54a952a54a911a24280f9e3a70d9a3260c172c58a942648891224078f1c3870d1a3060c162c50a142850a14244080e1c3060c18305081018304040800000000468d1a3468d1a3468d1a2428501f3c74e1b3468c982e58a94284c992224480f1e3868c183058b142850a14244080e1c3860c14284060c102040810204080810204080009d3a74e9d3a74e9d3a74e992a4468d121407cf1d386cd19305cb162a50993244480f1e3c70d1a3060c162850a1428489102040810203860a14284060c1830408081020142850a142850a142850a14274c9522344850a0407cf1e3a70d9a3260c182e5cb162c54a132648891204080f1c3870d183058b1424488101c3870e1c305080c182040401f3e7cf9f3e7cf9f3e7cf9f3e78e9c3668c99305cb152a54a13244889020408101e3c78f1c3870e1a3460b162c50910204080e183060a142850a1018204080810000000468d1a3468d1a3468d1a3468d1a24280f9e3a70e1b3464c172c58a94264c911224080f1e3c70e1a3060b162848910204080e1c3860a142040608102040808100000000078f1e3c78f1e3c78f1e3c78f1e3c74e1c366cd19305cb152a5099224448901e3c70e1a3468d1a3058a122448912244880e1c3060a10204080c102040808102040800000d9b366cd9b366cd9b366cd9b366cd9a3260c172c54a142648891204080f1e3c78f1c3870e1a3060c162848912204070e1c3060c183060a10204080c102040808102040244891224489122448912244891224488d1214080f9f3c78f1e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000002c58b162c58b162c58b162c58b162c58b162a54a13264889020408101e3870e1c3468d1a3468c183058b1428509101c3870e183060c183050a14203060c1820204081005cb972e5cb972e5cb972e5cb972e5cb972e58b15284c992224489020408101e3c78f1c3468d1a3460c183060b162850a14284891020408101c3060a1420306081010000d1a3468d1a3468d1a3468d1a3468d1a3468d19305cb962c54a94264c9122240810203c70e1a3460b162850a142850a12204080e183060a142040810203060c10202000183060c183060c183060c183060c183060c183060c18305cb152a54a95285099222408101e3870e1c3868d183058a122448810204080e182850a1018204081020204080366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3468d1a3260b972e58a942850993264c99324448101e3c70d1a3460b142848910204070c14204060810102000000060c183060c183060c183060c183060c183060c183060c172c58b162c54a14284c9122448891204080f1c3870d182c50a14244080e1c3860a14284080c18304080810200993264c993264c993264c993264c993264c993264c99326489112244810204080f1e3868d183058a142448810204080e1c3860c182850a142030608102020408100000162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a952a54a942850a14264c9932444810203c70e1c3870d183060c162850a1424408101c3050a14204060c1820404081005cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb162a54a13264c9922448912224480f1e3c70d183058b1428509101c3870c182840810182020408100009122448912244891224489122448912244891224489122448912244480f1e3c78e1c3870d182c58b1628489122448912244070c183050a102040810204080c10102040193264c993264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460c183060c162c58b162c58a142850a142850912204080e1c3060c183050a101830408080004c993264c993264c993264c993264c993264c993264c993264c993264c912244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3668d1a3260b962c54a1324488901e3c78e1a3460c162850912203860c18284080c18304040142850a142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1c3468d183060c183060b162848910204070e1c3870c183060a10203060810202040000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3468d182c58b142850a142440810203860a14285080c183060c102040808000000183060c183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a1420406080802040810204081020408102040810204081020408102040810204081020408102040810203c70d1a3468c162c58b162850a1224408101c3060c18284060c182020408100408102040810204081020408102040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3460b162850910203870e1c3870e182850810183060c182020408102000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b152a54a142648890203c70d183060b1424488101c3060a10183060c101003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c183040400000008102040810204081020408102040810204081020408102040810204081020408102040810204080f1e3c78e1a3460c162850912204080e1c3860a14284060c102020000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060b162c58a142850a12203870e182850a14203040810102000000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142848912244080e1c3860c183060c14204080c101020400d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d183060b162850910203870c14284060c1020408080003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3060c183058a14244070c18285080c182020400f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c3050810182020408012244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224488101c3860a14285080c18306081020204000002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a1224489101c3870c142040608080000000e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c142040608080102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c3050a14203060c1820204081002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e18284060810100004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080e1c3050a10203060c102020000912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060b14244080e18284080c101001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860c14284060c1020200009122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850810203040408100204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1018202040060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183040808000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1018202002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102030404003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060808004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081010004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[36,43,26,25,29,19,32,18,11,11,12,19,6,8,5,4,13,1,1,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,3,1,1,13,4,5,8,6,19,12,11,11,18,32,19,29,25,26,43,36]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1,-2,-3,-3,-3,-4,-4,-4,-5,-5,-6,-6,-6,-6,-6,-7,0,-7,-6,-6,-6,-6,-6,-5,-5,-4,-4,-4,-3,-3,-3,-2,-1,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000002000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000010000000002000000400000004000000000000000000000002000020000000000000000004000002000000000000000020000000000000002000000000000000000000000400000400000000020000000004000002000420000000000100000000000000000000000006000000000002000002020000000000002100000000200000100020000000000000020002000000000000000100000000020004000200100400000000002200000004020002000400000010000000120410000102000022002400000100022000012002000004100014040120020002010002120420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 77)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 77, ∃ s : Finset (Fin 77), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack77
end

noncomputable section
namespace H2MidPack79
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x3fffffffbe7bda56948c0000000000001fffffbf7f4b78d234880000000000000fffffddf3fcc7384a7000000000000007fffffbf6d6ac27739800000000000003fffff7d1dce601c23200000000000001ffffdffa435044a1a400000000000000fffffbfdf1591495ac000000000000007ffefc37bc8631c042000000000000003ffff7deb5b16f48dc000000000000001ffbff6b90a780ce22000000000000000fffb7cd0940d435a00000000000000002fedd290a1a56808400000000000000039dfe739a6141cc520000000000000001fd6fca7699ad43d60000000000000000fde7611167190e500000000000000000777cad4b5a26b0a0000000000000000035b2ad43c0d63108000000000000000019ee108ce520c62200000000000000000f515eb3b5e73b58000000000000000002cc3104a7104c62000000000000000000a484610a1435ac00000000000000000195ac6b40cca12c0000000000000000000e17985721ce12000000000000000000239c83acea7b500000000000000000000c3314cf34ca5200000000000000000005216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x3972e1bb66ad19b262c17ae5ab15aa52a13a64a911a24280f9e3a70d9a3464c172c54a95284c911224078e1a3460b162850a12244080e183050a14204060c18204081010001a3468cd93160bd72d58ad529509d325488d121407cf1e3a70d9a3260c172c54a132444890204078f1c3468c162848912244070e183060a14285080c1820408081020400000d1a3468cd93160bd72d58ad529509d325488d121407cf1e3a70d9b3464c172c58b15284c911203c70e1c3460c183058a12244880e183060c182850a10203060c10100000006ad5ab56ad19b262c17ae5ab15aa52a13a64a911a24280f9e3a74e1b3464c172e58a95284c99224448101e3c70e1a3060c183058b1628488101c3050a142030408101000002e5cb972e5cb562b54a54274c95223448501f3c74e1b3464c182e58a94264c91224488901e3c70d183060b1424489101c3870e1c3870e1c3050810204080c183060808102015ab56ad5ab56a94a84e992a446890a03e78e9c3668c98305cb15284c911203c70e1a3468c183060c1628509122040810204070e1c3860c182850810204080c102020408000c58b162c58b162c17ae5ab15aa52a13a64a911a24280f9e3a70e1b3464c172c54a1426488901e3c78f1c3868d182c58b142850a1224408101c3870c18285080c182040400050a142850a1428509d325488d121407cf1d386cd1a3260b962a50a142850992244480f1c3868c162850a122448912203870e1c3050a14284060810204081020404081020403162c58b162c58b162c17ae5ab15aa52a13a64a911a24280f9f3c74e1b3468c982e58b152a509932448890203c70e1c3868d182c58a12203870c183050a14284060c101000142850a142850a1428509d325488d121407cf1e3a70d9a3260b962a50a132448891203c70e1c3468d1a3460c162c58a12203870e1c3870e1c3050a1420304081020204081009122448912244891224488d121407cf1d386cd19305cb962a54a132444810203c70e1a3468d1a3060c162c50a142850a14244080e1c3060c183050810183040408000000003a74e9d3a74e9d3a74e9d3a74e1c3668c982e58a95284c992224080f1e3c70e1a3468c183060c162c50a142850910203870e183050a101830408102040810202040810200023468d1a3468d1a3468d1a346890a04080f9e3a74e1b3464c172c54a95284c912244480f1e3c70d1a3060c162850a1428489102040810203860a14284060c1830408081020142850a142850a142850a1428509d325488d121428101f3c78e9c3668c983060b972c58b15284c9922244810203c70e1c3460c162c50912204070e1c3870c142030608101007cf9f3e7cf9f3e7cf9f3e7cf9f3e78e9c3668c99305cb152a54a13244889020408101e3c78f1c3870e1a3460b162c50910204080e183060a142850a10182040808100000004081020408102040810204081020407cf1d3a70d9a3464c172c54a9528509932444890203c78f1c3868c182c58a122440810203870e18285081018204081020204000000001b366cd9b366cd9b366cd9b366cd9b3668c993060b962c54a14284c99224448901e3c70e1a3468d1a3058a122448912244880e1c3060a10204080c102040808102040800000c993264c993264c993264c993264c993260b972e58a94264c9112040810203c78f1e3c70e1c3868c183058a1224488101c3870c183060c1828408102030408102020408100912244891224489122448912244891224488d1214080f9f3c78f1e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000002a54a952a54a952a54a952a54a952a54a952a54a1426489122240810204078e1c3870d1a3468d1a3060c162c50a14244070e1c3860c183060c14285080c183060808102040142850a142850a142850a142850a142850a142850a132648912224489020408101e3c78f1c3468d1a3460c183060b162850a14284891020408101c3060a1420306081010000c993264c993264c993264c993264c993264c993260b972e58b152a509932448890204080f1c3868d182c58a142850a142848810203860c182850810204080c18304080800060c183060c183060c183060c183060c183060c183060c18305cb152a54a95285099222408101e3870e1c3868d183058a122448810204080e182850a1018204081020204080366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd1a3468c982e5cb962a50a14264c993264c911204078f1c3468d182c50a1224408101c3050810182040408000000183060c183060c183060c183060c183060c183060c183060c172c58b162c54a14284c9122448891204080f1c3870d182c50a14244080e1c3860a14284080c18304080810200993264c993264c993264c993264c993264c993264c993264c99224448912040810203c78e1a3460c1628509122040810203870e183060a14285080c182040808102040000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a952a54a952a50a142850993264c911204080f1c3870e1c3460c183058a142850910204070c142850810183060810102040172e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb162a54a13264c9922448912224480f1e3c70d183058b1428509101c3870c1828408101820204081000091224489122448912244891224489122448912244891224489122448911203c78f1e3870e1c3460b162c58a12244891224489101c3060c142840810204081020304040810064c993264c993264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d183060c183058b162c58b162850a142850a142448810203870c183060c14284060c1020200013264c993264c993264c993264c993264c993264c993264c993264c993264c912244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9a3468c982e58b15284c912224078f1e3868d183058a14244880e183060a10203060c1010050a142850a142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3870d1a3460c183060c182c58a1224408101c3870e1c3060c18284080c182040808100000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d1a3460b162c50a142850910204080e182850a14203060c183040810202000000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a1420406080802040810204081020408102040810204081020408102040810204081020408102040810204080f1c3468d1a3058b162c58a142848910204070c183060a101830608081020401020408102040810204081020408102040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d182c58a14244080e1c3870e1c3860a14204060c183060808102040800050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c54a952850992224080f1c3460c182c50912204070c18284060c183040400e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c1830404000000081020408102040810204081020408102040810204081020408102040810204081020408102040810203c78f1e3868d183058a142448810203870e182850a101830408080003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c182c58b162850a14284880e1c3860a14285080c102040408000000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a122448910203870e183060c1830508102030404081003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460c182c58a14244080e1c3050a101830408102020000d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3868c183060c1628509101c3060a142030608081003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c305081018202040801224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912204070e182850a14203060c1820408081000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162848912244070e1c30508101820200000003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c14204060808010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c14285080c1830608081020400b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e182840608101000040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810203870c14284080c1830408080002448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c182c50910203860a1020304040070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e183050a1018304080800024489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14204080c101020400810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808100183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c10202000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a101820200204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080c101000c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18306080800408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040400102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[40,34,32,37,22,19,26,15,27,15,7,6,9,17,5,7,4,3,11,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,11,3,4,7,5,17,9,6,7,15,27,15,26,19,22,37,32,34,40]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-3,-3,-4,-4,-4,-4,-5,-5,-5,-6,-7,-7,-7,-7,0,-7,-7,-7,-7,-6,-5,-5,-5,-4,-4,-4,-4,-3,-3,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x2000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000020000000004002000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000020000200000000000000010000000002000000400000404000000000000000000000002000020000004000000000004010002000000000000000020000000000000002020000000000000000000000400000400000000022000000004000002000420000000000100000000010000000000000006000000001002000002022020000000002104000000200002100020000000002000020002000000000400000110000000020004010200102400000000002200020004220412000421002010002000120414000102000422022400002104022024012002000004100014040120020002010002120420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 79)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 79, ∃ s : Finset (Fin 79), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack79
end

noncomputable section
namespace H2MidPack81
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0xffffff7dffe7396f3bd40000000000007fffff5f6f9e272808520000000000003fffffffbe7bda56948c0000000000001fffffbf7d4b58d234880000000000000fffff5df3fcc5384a7000000000000007fffffbf6d68c27739800000000000003fffff750dc6601c23200000000000001fedfdfea435044a1a400000000000000fffffbbdf1591495ac000000000000007dfefc36948631c042000000000000003ffff7deb5b16f48dc000000000000001ffbff6b90a780ce22000000000000000fffb5cd0940d435a00000000000000002fedd290a1a56808400000000000000039dfe739a6141cc520000000000000001fc2b8a7699ad43d60000000000000000ede1611167190e500000000000000000777cad4b5a26b0a0000000000000000035b0ad43c0d63108000000000000000011c6108ce520c62200000000000000000f515eb3b5e73b58000000000000000002cc3104a7104c62000000000000000000a484610a1435ac00000000000000000095ac6b40cca12c0000000000000000000e17985721ce12000000000000000000239c83acea7b500000000000000000000c3314cf34ca5200000000000000000005216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x3f7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e9d325488d1224280f9e3a70d9a3260b962c58a94264c99222408101e3c70d1a3058a12244880e18305080c102020400064c993160bd72d58ad529509d325488d121407cf1d386cd9a3464c172c54a94264c911203c70e1c3460b142850a12244880e183060a1420408102040810183060c182040408100e5cb972e1bb66ad19b262c17ae5ab15aa52a13a64a911a24280f9e3a70d9a3464c172c54a95284c911224078e1a3460b162850a12244080e183050a14204060c1820408101000193264c993160bd72d58ad529509d325488d121407cf1d3870d9a3260b962c54a132444890203c78f1c3868c182c58a1224489101c3860c182850a1420306081020204081000003264c993264c582f5cb562b54a54274c95223448501f3c78e9d386cd1a3260b962a54a9426488901e3868d1a3058b162c50a12244880e183060c182850a10203060c101000000068d1a3468d1a3364c582f5cb562b54a54274c95223448501f3c74e1c3668c982e58b15285099224448901e3c70e1c3868c183060c162c58a12204070c14285080c102040400000ad5ab56ad5ab56a94a84e992a446890a03e78e9c3668c982e58a95284c9122244810204080f1c3868c162c58b1424489101c3870e1c3870e1c3050810204080c1830608081020142850a142850a14274c9522344850203e78f1d386cd19305cb962a50992224078f1c3868d1a3060c183058a14244881020408101c3870e183060a1420408102030408081020003060c183060c183060bd72d58ad529509d325488d121407cf1d386cd9a3260c172c54a1426488901e3c78f1c3868d182c58b142850a1224408101c3870c18285080c1820404000489122448912244891223448501f3e78e9c3668c982e5cb15284c9112244891203c78e1a3460c182c58a142848912244880e1c3870c142850a1018204081020408101020408100c58b162c58b162c58b162c17ae5ab15aa52a13a64a911a24280f9f3c74e1b3468c982e58b152a509932448890203c70e1c3868d182c58a12203870c183050a14284060c101000142850a142850a142850a14274c95223448501f3c78e9c3668c982e58a94284c912224480f1c3870d1a3468d183058b16284880e1c3870e1c3870c14285080c10204080810204023468d1a3468d1a3468d1a346890a03e78e9c3668c982e58b1528509932444810203c70e1a3468d1a3060c162c50a142850a14244080e1c3060c183050810183040408000000003a74e9d3a74e9d3a74e9d3a74e9d3870d9a3260b962a54a132648890203c78f1c3868d1a3060c183058b142850a14244080e1c3860c14284060c102040810204080810204080008d1a3468d1a3468d1a3468d1a346890a04080f9e3a74e1b3464c172c54a95284c912244480f1e3c70d1a3060c162850a1428489102040810203860a14284060c183040808102012244891224489122448912244891223448501f3c74e9d3a74e1c366cd193060c182e5cb162c54a132648891204080f1c3870d183058b1424488101c3870e1c305080c182040401c3870e1c3870e1c3870e1c3870e1c386cd193260b972c54a13264c993244889020408101e3c78f1c3870e1a3460b162c50910204080e183060a142850a10182040808100000004081020408102040810204081020408101f3c74e9c3668d19305cb152a54a14264c911224080f1e3c70e1a3060b162848910204080e1c3860a142040608102040808100000000068d1a3468d1a3468d1a3468d1a3468d1a3464c182e5cb152a50993264c99224448901e3c70e1a3468d1a3058a122448912244880e1c3060a10204080c102040808102040800000b162c58b162c58b162c58b162c58b162c58b152a54a9426489122444810204080f1e3c78f1c3870e1a3060c162848912204070e1c3060c183060a10204080c1020408081020402448912244891224489122448912244891224488d1214080f9f3c78f1e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000002a54a952a54a952a54a952a54a952a54a952a54a952850992244889020408101e3870e1c3468d1a3468c183058b1428509101c3870e183060c183050a14203060c18202040810050a142850a142850a142850a142850a142850a142850a132648912224489020408101e3c78f1c3468d1a3460c183060b162850a14284891020408101c3060a1420306081010000c183060c183060c183060c183060c183060c183060c182e5cb962c54a94264c9122240810203c70e1a3460b162850a142850a12204080e183060a142040810203060c10202000183060c183060c183060c183060c183060c183060c183060c18305cb152a54a95285099222408101e3870e1c3868d183058a122448810204080e182850a1018204081020204080366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3468d1a3260b972e58a942850993264c99324448101e3c70d1a3460b142848910204070c14204060810102000000060c183060c183060c183060c183060c183060c183060c183060c172c58b162c54a14284c9122448891204080f1c3870d182c50a14244080e1c3860a14284080c18304080810200993264c993264c993264c993264c993264c993264c993264c99326489112244810204080f1e3868d183058a142448810204080e1c3860c182850a142030608102020408100000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a942850a14264c9932444810203c70e1c3870d183060c162850a1424408101c3050a14204060c1820404081005cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb162a54a13264c9922448912224480f1e3c70d183058b1428509101c3870c1828408101820204081000091224489122448912244891224489122448912244891224489122448912244480f1e3c78e1c3870d182c58b1628489122448912244070c183050a102040810204080c10102040193264c993264c993264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460c183060c162c58b162c58a142850a142850912204080e1c3060c183050a101830408080004c993264c993264c993264c993264c993264c993264c993264c993264c993264c912244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b3668d1a3260b962c54a1324488901e3c78e1a3460c162850912203860c18284080c18304040142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1c3468d183060c183060b162848910204070e1c3870c183060a10203060810202040000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3468d182c58b142850a142440810203860a14285080c183060c102040808000000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a14204060808020408102040810204081020408102040810204081020408102040810204081020408102040810203c70d1a3468c162c58b162850a1224408101c3060c18284060c1820204081004081020408102040810204081020408102040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3460b162850910203870e1c3870e182850810183060c182020408102000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b152a54a142648890203c70d183060b1424488101c3060a10183060c101003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c1830404000000081020408102040810204081020408102040810204081020408102040810204081020408102040810204080f1e3c78e1a3460c162850912204080e1c3860a14284060c102020000f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060b162c58a142850a12203870e182850a14203040810102000000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142848912244080e1c3860c183060c14204080c101020400d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d183060b162850910203870c14284060c1020408080003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3060c183058a14244070c18285080c182020400f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c30508101820204080122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224488101c3860a14285080c18306081020204000002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a1224489101c3870c142040608080000000e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c1420406080801020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c3050a14203060c1820204081002c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e182840608101000040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080e1c3050a10203060c1020200009122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060b14244080e18284080c101001c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860c14284060c10202000091224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1428508102030404081002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1018202040060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183040808000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a10182020020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102030404003060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c1830608080040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081010004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[51,30,37,29,28,31,15,14,22,9,23,11,5,4,5,12,2,5,2,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,2,5,2,12,5,4,5,11,23,9,22,14,15,31,28,29,37,30,51]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-2,-2,-2,-2,-3,-3,-4,-4,-4,-5,-5,-5,-5,-6,-6,0,-6,-6,-5,-5,-5,-5,-4,-4,-4,-3,-3,-2,-2,-2,-2,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x20000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000002000000000020000000000000000000000000000000000000000000000000000020000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000010000020000000004002000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010030000000000000020004200000000000000010000000002000000400000404000000000000000000020002000020000014000000020004010002000004000000000020002000000000002020100000000000020000000400000400000000022000000004000002000420000000000100000004010000000020000006000000001002020002022020100000002104000004200002120020000400002020020006020002000400000130000400020004010204102420000000002200020004220412000421002010002000120414000102000422022400002104022024012002000004100014040120020002010002120420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 81)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 81, ∃ s : Finset (Fin 81), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack81
end

noncomputable section
namespace H2MidPack83
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x3fffffffcbd6d5286a508000000000001fffffffff994ef380650000000000000ffffff7dffe7396f3bd40000000000007fffff5f6b9e260808520000000000003fffffffae5b4a56948c0000000000001fffffbf7d4b58d234880000000000000fffff5df3fcc5384a7000000000000007fffffbd6d60c27739800000000000003fffbf7509c6601c23200000000000001fedf97ea035044a1a400000000000000ffbff9bd71591495ac000000000000007dfafc32148631c042000000000000003dfff3d6b5b16f48dc000000000000001ff37f4390a780ce22000000000000000fffb18d0940d435a00000000000000002fed5290a1a56808400000000000000031ddc739a6141cc520000000000000001fc2b8a7699ad43d60000000000000000ede1611167190e5000000000000000003734ad4b5a26b0a0000000000000000010b0ad43c0d63108000000000000000011c6108ce520c62200000000000000000f515eb3b5e73b58000000000000000000cc3104a7104c62000000000000000000a484610a1435ac00000000000000000095ac6b40cca12c0000000000000000000e17985721ce12000000000000000000239c83acea7b500000000000000000000c3314cf34ca5200000000000000000005216b5092348800000000000000000005252b1a5415ac0000000000000000000423986319ca520000000000000000000158859d4e59c400000000000000000000711c60394072000000000000000000008d795997b50c000000000000000000000820405285ac00000000000000000000139427a98c600000000000000000000004f7b9ad734e000000000000000000000296e5798e100000000000000000000005205a42352800000000000000000000014a5af675a800000000000000000000008c8638c2300000000000000000000000f335c35b5e00000000000000000000001c61298e6200000000000000000000000152dab48c00000000000000000000000b5a06a18400000000000000000000000c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000011ad499ac0000000000000000000000001995b52c00000000000000000000000044398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000000274f1a40000000000000000000000000256b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000003dd772000000000000000000000000005631280000000000000000000000000006bd240000000000000000000000000018cef0000000000000000000000000000d79de0000000000000000000000000001cc62000000000000000000000000000297ec0000000000000000000000000000b52c0000000000000000000000000000577200000000000000000000000000007bde00000000000000000000000000000ed2000000000000000000000000000015ac000000000000000000000000000007fc00000000000000000000000000000272000000000000000000000000000003de0000000000000000000000000000007a000000000000000000000000000000fc0000000000000000000000000000002c0000000000000000000000000000003e0000000000000000000000000000001e0000000000000000000000000000000e00000000000000000000000000000006000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def pfx : Array Nat := #[0x366cd5a3364c582f5cb562b54a54274c95223448501f3c74e1b3464c172c58b152a5099222448101e3870d183058b142848912204070e1c3870c14284080c183040808102040800001c3870ddb3568cd93160bd72d58ad529509d325488d121407cf1d386cd19305cb15284c9122444810203c78e1c3868c162c509101c3870c14204081020408102030408101020000000fdfbf7ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e9d325488d1224280f9e3a70d9a3260b962c58a94264c99222408101e3c70d1a3058a12244880e18305080c10202040005ebd7af5eb96ac56a94a84e992a446890a03e78e9c3668c98305cb962a5099224448101e3c70d183060b142440810203870e182850a1428508102040810204060c183060810102040356ad5ab56ad19b262c17ae5ab15aa52a13a64a911a24280f9e3a70d9a3260b962c54a942648912224480f1e3868d183060b162850a12244080e183050a14204060c1820408101000193264c993264c582f5cb562b54a54274c95223448501f3c74e1c3668c982e58b15284c911224080f1e3c70e1a3060b162848912244070e183060a14285080c1820408081020400000c993264c993264c582f5cb562b54a54274c95223448501f3c78e9d386cd1a3260b962a54a9426488901e3868d1a3058b162c50a12244880e183060c182850a10203060c101000000064c993264c993264c582f5cb562b54a54274c95223448501f3c74e1b3468c982e58b152a509932444890203c70e1c3870e1a3060c183058b1628488101c3050a142030408101000002952a54a952a54a952a13a64a911a24280f9e3a70d9a3464c172c54a142648891204078f1e3c78e1c3868c162c58b1424489101c3870e1c3870e1c3050810204080c183060808102012a54a952a54a952a54a911a24280f9e3a74e1b3668c982e58a952a50a13244480f1c3868d183060c183060c1628509122040810204070e1c3860c182850810204080c102020408000b56ad5ab56ad5ab56ad5ab15aa52a13a64a91223448501f3c74e1b3464c99305cb962a5099324488901e3c78f1c3868d182c58b142850a1224408101c3870c18285080c182040400042850a142850a142850a14280f9e3a70e1b3464c172c58a95284c911203c78f1e3c70d1a3460c183060b162850a122448912203870e1c3050a14284060810204081020404081020402e5cb972e5cb972e5cb972e5cb562b54a94a84e992a446890a03e78e9d3a70d9a3264c182e58b152a509932448890203c70e1c3868d182c58a12203870c183050a14284060c1010001224489122448912244891224488d121407cf1d386cd9b3464c982e58a9426489112244891203c70e1c3468d1a3460c162c58a12203870e1c3870e1c3050a142030408102020408100850a142850a142850a142850a14280f9e3a70d9a3260b962a50a1324489122240810203c70e1a3468d1a3060c162c50a142850a14244080e1c3060c183050810183040408000000003870e1c3870e1c3870e1c3870e1c3870d9b3464c172c54a142648911224080f1e3c70e1a3468c183060c162c50a142850910203870e183050a1018304081020408102020408102000204081020408102040810204081020407cf1e3c78e9c366cd193060b962a54a95284c912244480f1e3c70d1a3060c162850a1428489102040810203860a14284060c183040808102012244891224489122448912244891224488d121407cf1d3a74e9d3870d9b3464c183060b972c58b15284c9922244810203c70e1c3460c162c50912204070e1c3870c1420306081010070e1c3870e1c3870e1c3870e1c3870e1c386cd193260b972c54a13264c993244889020408101e3c78f1c3870e1a3460b162c50910204080e183060a142850a10182040808100000003a74e9d3a74e9d3a74e9d3a74e9d3a74e9d3a74e1b3668c983060b962c54a9528509932444890203c78f1c3868c182c58a122440810203870e1828508101820408102020400000000172e5cb972e5cb972e5cb972e5cb972e5cb972e5cb162c58b152a50993264c99224448901e3c70e1a3468d1a3058a122448912244880e1c3060a10204080c102040808102040800000b162c58b162c58b162c58b162c58b162c58b162c54a952a5099224489112040810203c78f1e3c70e1c3868c183058a1224488101c3870c183060c18284081020304081020204081009122448912244891224489122448912244891224488d1214080f9f3c78f1e3a74e1c3668c98305cb962a54a942648911204078f1c3460b162c50910204070c14284060c10202000002850a142850a142850a142850a142850a142850a142850a1426489122240810204078e1c3870d1a3468d1a3060c162c50a14244070e1c3860c183060c14285080c183060808102040142850a142850a142850a142850a142850a142850a142850a132648912224489020408101e3c78f1c3468d1a3460c183060b162850a14284891020408101c3060a1420306081010000c183060c183060c183060c183060c183060c183060c183060b972e58b152a509932448890204080f1c3868d182c58a142850a142848810203860c182850810204080c18304080800060c183060c183060c183060c183060c183060c183060c183060c18305cb152a54a95285099222408101e3870e1c3868d183058a122448810204080e182850a1018204081020204080366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd1a3468c982e5cb962a50a14264c993264c911204078f1c3468d182c50a1224408101c3050810182040408000000183060c183060c183060c183060c183060c183060c183060c183060c172c58b162c54a14284c9122448891204080f1c3870d182c50a14244080e1c3860a14284080c18304080810200993264c993264c993264c993264c993264c993264c993264c993264c99224448912040810203c78e1a3460c1628509122040810203870e183060a14285080c182040808102040000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a13264c9122244890203c78e1a3468d182c58a142848910203870e1c3870c18285080c18204040002a54a952a54a952a54a952a54a952a54a952a54a952a54a952a54a952a50a142850993264c911204080f1c3870e1c3460c183058a142850910204070c142850810183060810102040172e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb972e5cb162a54a13264c9922448912224480f1e3c70d183058b1428509101c3870c18284081018202040810000912244891224489122448912244891224489122448912244891224489122448911203c78f1e3870e1c3460b162c58a12244891224489101c3060c142840810204081020304040810064c993264c993264c993264c993264c993264c993264c993264c993264c993260c18305cb162a54a132444891204078f1c3468d182c58b14284880e183050810183040810204040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d183060c183058b162c58b162850a142850a142448810203870c183060c14284060c1020200013264c993264c993264c993264c993264c993264c993264c993264c993264c993264c912244480f1e3c70e1a3468d1a3060c1628488101c3860c182840810203040810202000000000d9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9b366cd9a3468c982e58b15284c912224078f1e3868d183058a14244880e183060a10203060c1010050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a132648912224480f1e3868c183058b14284880e183060a10204080c101020408100000001e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3870d1a3460c183060c182c58a1224408101c3870e1c3060c18284080c182040808100000162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58a952850a132648912224480f1e3870d182c50a12204080e1828508101820404080000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d1a3460b162c50a142850910204080e182850a14203060c183040810202000000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c18305cb152850a132448911204078f1c3460c183060b1428489101c3860a14204060808020408102040810204081020408102040810204081020408102040810204081020408102040810204080f1c3468d1a3058b162c58a142848910204070c183060a1018306080810204010204081020408102040810204081020408102040810204081020408102040810204081020408102040810204078f1c3868d1a3060b1428488101c3860c14204060c1820408101000070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3868d182c58a14244080e1c3870e1c3860a14204060c183060808102040800050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c9122448890203c78f1c3870d182c50a12203870c18284081018202040802c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c54a952850992224080f1c3460c182c50912204070c18284060c183040400e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1a3060c162c50a142440810203860c18305080c18304040000000810204081020408102040810204081020408102040810204081020408102040810204081020408102040810203c78f1e3868d183058a142448810203870e182850a101830408080003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1c3468d182c58b1428489101c3860a14204060c1820404000183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c182c58b162850a14284880e1c3860a14285080c102040408000000142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284c911204078e1a3060c162c50a12203860c14204060c101000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a122448910203870e183060c1830508102030404081003468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468c183058a1224408101c3050810204060810102040001a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3460c182c58a14244080e1c3050a101830408102020000d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3468d1a3058b162848912244080e1c3860a102040608081020078f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3868c183060c1628509101c3060a142030608081003c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3c78e1a3058b14244080e1c3050810182020408012244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912204070e182850a14203060c1820408081000000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a12204070e18284060c1020404081000058b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162848912244070e1c30508101820200000003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3460c162c509101c3870c142040608080102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204070c14285080c1830608081020400b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162c58b162850912244080e1828406081010000408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810203870c14284080c18304080800024489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244080e1c30508101820204080183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c182c50910203860a1020304040070e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3860a10203040808102003870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e1c3870e183050a10183040808000244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244891224489122448912244070c1420304040000a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14204080c1010204008102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408101c305081018202002850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a14284060808100183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c142030404000060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c10202000050a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a142850a1018202002040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204080c101000c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060c183060808004081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040400102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020408102040810204081020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Array Int := #[35,38,49,24,32,28,27,28,15,12,20,8,21,9,6,5,8,12,4,6,0,0,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,6,4,12,8,5,6,9,21,8,20,12,15,28,27,28,32,24,49,38,35]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Array Int := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-2,-3,-3,-4,-4,-5,-5,-6,-6,-7,-7,-7,-7,-8,-8,-8,-9,0,-9,-8,-8,-8,-7,-7,-7,-7,-6,-6,-5,-5,-4,-4,-3,-3,-2,-2,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def coll : Nat := 0x20000000000000000000000000000000000000004000000000000000000000000000000000020000000000000000004000010000000000000000000000000000000000000000000002100000000020000000000000000000000000000000000000000000000000000020000000000000000000000000000000004000000000020000000000000000000200000000000000000002400000000010000020000000004002000000000002000000000000010002000000000000000000400000000000000000000000000002000000400000000000000000000010030000000040000020004200002000020000010000000002000000400002404000000000100000000020002000020000014000000020004010002000104000000002020002000100000002420100000002000020000000400100400000000022100000004200012000420000002002100040024012020100520000206000400001002020002022420100400042504000004200002120020000400002020020006020002000400000130000400020004010204102420000000002200020004220412000421002010002000120414000102000422022400002104022024012002000004100014040120020002010002120420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 83)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 83, ∃ s : Finset (Fin 83), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidPackFast.replay (M:=coll) (by decide) m pfx u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) p turn
end H2MidPack83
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

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n par lo hi σ turn
  obtain ⟨t, ht⟩ := par
  interval_cases n
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidUnion57.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidCond59.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack61.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidCond63.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidCond65.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack67.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidCond69.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack71.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack73.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack75.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack77.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack79.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack81.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidPack83.trials σ turn)
  · omega
