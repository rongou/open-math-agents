import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
namespace H2MidPool
open Finset OMAHalfTurnPrice H2LongRows H2IntervalCertificate H2MidRow

def gross {n : ℕ} (a c : Fin n) (B : Finset ℕ) : ℕ :=
  (side true a c B).card+(side false a c B).card

def oldLegs {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) (g : Fin n) :=
  (B g).filter (fun b => ((g.val^2+b^2:ℕ):ℤ)∈colors p)

def spectrum {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) : Finset ℕ :=
  univ.biUnion (fun g => (oldLegs p B g).image (fun b=> g.val^2+b^2))

def loss {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) : ℕ :=
  ∑ g,gross (p 0) (p g) (oldLegs p B g)

def Separated {n : ℕ} (B : Fin n → Finset ℕ) : Prop :=
  ∀ (g k : Fin n) (b c : ℕ), b∈B g → c∈B k → g.val^2+b^2=k.val^2+c^2 → g=k

theorem spectrum_mem {n : ℕ} {p : Equiv.Perm (Fin n)} {B : Fin n → Finset ℕ} {d : ℕ}
    (hd : d∈spectrum p B) : ∃ g, ∃ b∈B g, ((d:ℕ):ℤ)∈colors p ∧ g.val^2+b^2=d := by
  obtain ⟨g,_,hb⟩:=mem_biUnion.mp hd
  obtain ⟨b,old,rfl⟩:=mem_image.mp hb
  exact ⟨g,b,(mem_filter.mp old).1,(mem_filter.mp old).2,rfl⟩

theorem spectrum_card {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) (sep : Separated B) :
    (spectrum p B).card=∑ g,(oldLegs p B g).card := by
  classical
  have dis : (↑(univ : Finset (Fin n)):Set (Fin n)).PairwiseDisjoint
      (fun g=>(oldLegs p B g).image (fun b=> g.val^2+b^2)) := by
    intro g hg k hk ne;apply disjoint_left.mpr
    intro x ix jx;obtain ⟨b,hb,rfl⟩:=mem_image.mp ix;obtain ⟨c,hc,eq⟩:=mem_image.mp jx
    exact ne (sep g k b c (mem_filter.mp hb).1 (mem_filter.mp hc).1 eq.symm)
  rw [spectrum,card_biUnion dis];apply sum_congr rfl
  intro g _;apply card_image_of_injective;intro b c eq
  have sq:b^2=c^2:=Nat.add_left_cancel eq;nlinarith only [sq,Nat.zero_le b,Nat.zero_le c]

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

private theorem split_side {n : ℕ} (l : Bool) (a c : Fin n) (B O : Finset ℕ) :
    (side l a c B).card ≤ (side l a c (B\O)).card + (side l a c O).card := by
  have sub : side l a c B ⊆ side l a c (B\O) ∪ side l a c O := by
    intro j hj;obtain ⟨ok,dir,b⟩:=mem_filter.mp hj
    by_cases present : gap j c∈O
    · exact mem_union_right _ (mem_filter.mpr ⟨ok,dir,present⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨ok,dir,mem_sdiff.mpr ⟨b,present⟩⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem loss_le {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n → Finset ℕ) (sep : Separated B) :
    loss p B≤2*(spectrum p B).card := by
  rw [spectrum_card p B sep,two_mul,←sum_add_distrib]
  apply sum_le_sum;intro g _
  exact Nat.add_le_add (side_old true _ _ _) (side_old false _ _ _)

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

theorem trials_of_loss {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (sep : Separated B)
    (enough : 3*(allowed (p 0)).card+loss p B < ∑ g, gross (p 0) (p g) (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let a:=p 0
  let O (g : Fin n):=oldLegs p B g
  let F (g : Fin n):=B g \ O g
  let J (g : Fin n):=side true a (p g) (F g) ∪ side false a (p g) (F g)
  let G (g : Fin n):=(J g).image p.symm
  let T:=(allowed a).image p.symm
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
  have count (g : Fin n) : gross a (p g) (B g)≤(G g).card+gross a (p g) (O g) := by
    have l:=split_side true a (p g) (B g) (O g)
    have r:=split_side false a (p g) (B g) (O g)
    have dis : Disjoint (side true a (p g) (F g)) (side false a (p g) (F g)) := by
      apply disjoint_left.mpr
      intro j x y
      exact (show j< p g from (mem_filter.mp x).2.1).not_gt
        (show p g< j from (mem_filter.mp y).2.1)
    have eq : (G g).card=(side true a (p g) (F g)).card+(side false a (p g) (F g)).card := by
      unfold G J
      rw [card_image_of_injective _ p.symm.injective,card_union_of_disjoint dis]
    rw [eq];dsimp [F,gross];omega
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
    exact sep g k _ _ bg bk e.symm
  · have sz : T.card=(allowed a).card := card_image_of_injective _ p.symm.injective
    rw [sz]
    have h:=sum_le_sum (s:=univ) (fun g _ => count g)
    rw [sum_add_distrib] at h
    change (∑ g,gross a (p g) (B g)) ≤ (∑ g,(G g).card)+loss p B at h
    change 3*(allowed a).card+loss p B < ∑ g,gross a (p g) (B g) at enough
    omega


end H2MidPool
end

noncomputable section
namespace H2MidPoolCorner
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidPool

private theorem side_bound {n : ℕ} (l : Bool) (a c : Fin n) (B : Finset ℕ) : (side l a c B).card≤ B.card := by
  apply card_le_card_of_injOn (fun j=> gap j c)
  · intro j hj;exact (mem_filter.mp hj).2.2
  · intro i hi j hj eq
    have h:=(mem_filter.mp hi).2.1;have k:=(mem_filter.mp hj).2.1
    apply Fin.ext;change gap i c=gap j c at eq;unfold gap at eq
    cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h k <;> change _ < _ at h k <;> omega

private theorem gross_bound {n : ℕ} (a c : Fin n) (B : Finset ℕ) : gross a c B≤2*B.card := by
  rw [two_mul];exact Nat.add_le_add (side_bound true _ _ _) (side_bound false _ _ _)

private theorem singleton_bound {n : ℕ} (a c : Fin n) : gross a c {gap a c}≤1 := by
  have excluded (j : Fin n) {l : Bool} (h : j∈side l a c {gap a c}) : j≠a :=
    (mem_filter.mp (mem_filter.mp h).1).2.1
  have same (j : Fin n) {l : Bool} (h : j∈side l a c {gap a c}) : gap j c=gap a c :=
    mem_singleton.mp (mem_filter.mp h).2.2
  by_cases lower : a.val≤ c.val
  · have none : side true a c {gap a c}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro j h
      have dir : j< c := (mem_filter.mp h).2.1
      have eq:=same j h;apply excluded j h;apply Fin.ext
      unfold gap at eq;change _ < _ at dir;omega
    unfold gross;rw [none,card_empty,Nat.zero_add]
    simpa only [card_singleton] using side_bound false a c {gap a c}
  · have none : side false a c {gap a c}=∅ := by
      apply eq_empty_iff_forall_notMem.mpr;intro j h
      have dir : c< j := (mem_filter.mp h).2.1
      have eq:=same j h;apply excluded j h;apply Fin.ext
      unfold gap at eq;change _ < _ at dir;omega
    unfold gross;rw [none,card_empty,Nat.add_zero]
    simpa only [card_singleton] using side_bound true a c {gap a c}

private theorem pin_bound {n : ℕ} (a c : Fin n) (O : Finset ℕ) (pin : gap a c∈O) : gross a c O+1≤2*O.card := by
  let b:=gap a c
  have split (l:Bool) : (side l a c O).card ≤ (side l a c (O.erase b)).card+(side l a c {b}).card := by
    have sub : side l a c O⊆side l a c (O.erase b)∪side l a c {b} := by
      intro j hj;obtain ⟨ok,dir,z⟩:=mem_filter.mp hj
      by_cases e : gap j c=b
      · exact mem_union_right _ (mem_filter.mpr ⟨ok,dir,mem_singleton.mpr e⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨ok,dir,mem_erase.mpr ⟨e,z⟩⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have u:=split true;have v:=split false;have first:=gross_bound a c (O.erase b);have second:=singleton_bound a c
  change gross a c {b}≤1 at second
  have sz:=card_erase_of_mem pin;change (O.erase b).card=O.card-1 at sz
  have pos:=card_pos.mpr (show O.Nonempty from ⟨_,pin⟩)
  dsimp [gross] at first second ⊢;omega

def corner {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) : ℕ :=
  (0:Fin n).rev.val^2+gap (p 0) (p (0:Fin n).rev)^2

theorem loss_plus_one {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (B : Fin n→Finset ℕ)
    (sep : Separated B) (K : ℕ)
    (canonical : ∀ (g : Fin n) (b : ℕ), b∈B g → g.val^2+b^2=corner p → g=(0:Fin n).rev)
    (cap : (insert (corner p) (spectrum p B)).card≤ K) : loss p B+1≤2*K := by
  classical
  by_cases h : corner p∈spectrum p B
  · rw [insert_eq_of_mem h] at cap
    let k:Fin n:=(0:Fin n).rev
    let b0:=gap (p 0) (p k)
    obtain ⟨g,b,hb,used,eq⟩:=spectrum_mem h
    have eg : g=k:=canonical _ _ hb eq;subst g
    change k.val^2+b^2=k.val^2+b0^2 at eq
    have sq : b^2=b0^2:=Nat.add_left_cancel eq
    have eb : b=b0:=by nlinarith only [sq,Nat.zero_le b,Nat.zero_le b0]
    subst b
    have pinned : b0∈oldLegs p B k := mem_filter.mpr ⟨hb,used⟩
    have cut:=pin_bound (p 0) (p k) (oldLegs p B k) pinned
    let f(g:Fin n):=gross (p 0) (p g) (oldLegs p B g)
    let t(g:Fin n):=(oldLegs p B g).card
    have rest:=sum_le_sum (s:=(univ:Finset (Fin n)).erase k) (fun g _=> gross_bound (p 0) (p g) (oldLegs p B g))
    change (∑ g∈univ.erase k,f g)≤∑ g∈univ.erase k,2*t g at rest
    simp only [two_mul,sum_add_distrib] at rest
    have cf:=sum_erase_add univ f (mem_univ k)
    have ct:=sum_erase_add univ t (mem_univ k)
    rw [spectrum_card p B sep] at cap
    change (∑ g,t g)≤ K at cap;change f k+1≤2*t k at cut
    change (∑ g,f g)+1≤2*K;omega
  · rw [card_insert_of_notMem h] at cap
    have u:=loss_le p B sep;omega

end H2MidPoolCorner
end

noncomputable section
namespace H2PoolOld
open Finset OMAHalfTurnPrice

def dist {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) : ℕ :=
  gap i j ^ 2 + gap (p i) (p j) ^ 2

def rowColors {n : ℕ} (p : Equiv.Perm (Fin n)) (g : ℕ) : Finset ℕ :=
  ((edges n).filter fun e => gap e.1 e.2 = g).image fun e => dist p e.1 e.2

/-- The labels on actual edges with at least one long leg. Column gaps are
    row gaps of the transposed permutation. -/
def pool {n : ℕ} (p : Equiv.Perm (Fin n)) (T : ℕ) : Finset ℕ :=
  ((range n).filter fun g => T ≤ g).biUnion fun g =>
    rowColors p g ∪ rowColors p.symm g

def capacity (n T : ℕ) : ℕ :=
  ∑ g ∈ (range n).filter (fun g => T ≤ g), 2 * ((n-g+1)/2)

private theorem gap_swap {n : ℕ} (i j : Fin n) : gap j i = gap i j := by
  unfold gap
  omega

private theorem gap_mirror {n : ℕ} (i j : Fin n) : gap j.rev i.rev = gap i j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold gap
  rw [Fin.val_rev, Fin.val_rev]
  omega

private theorem gap_range {n : ℕ} (i j : Fin n) (ne : i ≠ j) :
    0 < gap i j ∧ gap i j < n := by
  have hi := i.isLt
  have hj := j.isLt
  have h : i.val ≠ j.val := fun eq => ne (Fin.ext eq)
  unfold gap
  omega

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (turn : Fin.revPerm*p*Fin.revPerm=p) (i : Fin n) : p i.rev=(p i).rev := by
  have h := DFunLike.congr_fun turn i.rev
  change (p i.rev.rev).rev = p i.rev at h
  simpa only [Fin.rev_rev] using h.symm

private theorem row_cap {n : ℕ} (p : Equiv.Perm (Fin n))
    (mirror : ∀ i, p i.rev=(p i).rev) (g : ℕ) :
    (rowColors p g).card ≤ (n-g+1)/2 := by
  let reps := ((edges n).filter fun e => gap e.1 e.2=g ∧ e.1.val<(n-g+1)/2)
  have cover : rowColors p g ⊆ reps.image (fun e => dist p e.1 e.2) := by
    intro q hq
    obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hq
    obtain ⟨he,hh⟩ := mem_filter.mp h
    have ij : i< j := (mem_filter.mp he).2
    change gap i j = g at hh
    by_cases early : i.val < (n-g+1)/2
    · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨he,hh,early⟩,rfl⟩
    · have late : j.rev.val < (n-g+1)/2 := by
        have hi := i.isLt
        have hj := j.isLt
        change i.val< j.val at ij
        unfold gap at hh
        rw [Fin.val_rev]
        omega
      refine mem_image.mpr ⟨(j.rev,i.rev),mem_filter.mpr ⟨?_,(gap_mirror i j).trans hh,late⟩,?_⟩
      · exact mem_filter.mpr ⟨mem_univ _,Fin.rev_lt_rev.mpr ij⟩
      · simp only [dist,mirror,gap_mirror]
  have count : reps.card ≤ (range ((n-g+1)/2)).card := by
    apply card_le_card_of_injOn (fun e : Edge n => e.1.val)
    · intro e he
      exact mem_range.mpr (mem_filter.mp he).2.2
    · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk h
      have ij : i< j := (mem_filter.mp (mem_filter.mp hi).1).2
      have kl : k< l := (mem_filter.mp (mem_filter.mp hk).1).2
      have g1 : gap i j=g := (mem_filter.mp hi).2.1
      have g2 : gap k l=g := (mem_filter.mp hk).2.1
      change i.val=k.val at h
      change i.val< j.val at ij
      change k.val< l.val at kl
      unfold gap at g1 g2
      have second : j.val = l.val := by omega
      exact Prod.ext (Fin.ext h) (Fin.ext second)
  exact (card_le_card cover).trans (card_image_le.trans (count.trans_eq (card_range _)))

/-- At row gap g, at most one representative of each half-turn pair is needed. -/
theorem row_bound {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) (g : ℕ) :
    (rowColors p g).card ≤ (n-g+1)/2 :=
  row_cap p (commutes turn) g

theorem col_bound {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) (g : ℕ) :
    (rowColors p.symm g).card ≤ (n-g+1)/2 := by
  apply row_cap
  intro i
  apply p.injective
  rw [p.apply_symm_apply, commutes turn, p.apply_symm_apply]

theorem pool_card {n : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) (T : ℕ) :
    (pool p T).card ≤ capacity n T := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro g _
  exact (card_union_le _ _).trans (by
    have h := row_bound p turn g
    have h' := col_bound p turn g
    omega)

private theorem row_mem {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (ne : i ≠ j) :
    dist p i j ∈ rowColors p (gap i j) := by
  rcases lt_or_gt_of_ne ne with h | h
  · exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩,rfl⟩
  · refine mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,gap_swap i j⟩,?_⟩
    simp only [dist,gap_swap i j,gap_swap (p i) (p j)]

/-- One actual long representation suffices, including when the same color
    has another representation with two short legs. -/
theorem edge_mem {n T : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (ij : i ≠ j)
    (wide : T ≤ gap i j ∨ T ≤ gap (p i) (p j)) : dist p i j ∈ pool p T := by
  rcases wide with r | c
  · exact mem_biUnion.mpr ⟨gap i j,mem_filter.mpr ⟨mem_range.mpr (gap_range i j ij).2,r⟩,
      mem_union_left _ (row_mem p i j ij)⟩
  · have ne := p.injective.ne ij
    refine mem_biUnion.mpr ⟨gap (p i) (p j),mem_filter.mpr ⟨mem_range.mpr (gap_range _ _ ne).2,c⟩,
      mem_union_right _ ?_⟩
    have e : dist p.symm (p i) (p j)=dist p i j := by simp [dist, Nat.add_comm]
    exact e ▸ row_mem p.symm (p i) (p j) ne

theorem selected_subset_pool {n T : ℕ} (p : Equiv.Perm (Fin n)) (D : Finset ℕ)
    (old : ∀ d ∈ D, (d : ℤ) ∈ OMAHalfTurnPrice.colors p)
    (wide : ∀ d ∈ D, ∀ r s : ℕ, 0 < r → r < n → 0 < s → s < n →
      r ^ 2 + s ^ 2 = d → T ≤ r ∨ T ≤ s) :
    D ⊆ pool p T := by
  intro d hd
  obtain ⟨⟨i,j⟩,he,eq⟩ := mem_image.mp (old d hd)
  have ij : i< j := (mem_filter.mp he).2
  have hr := gap_range i j ij.ne
  have hc := gap_range (p i) (p j) (p.injective.ne ij.ne)
  rw [label_eq] at eq
  have same : dist p i j=d := by exact_mod_cast eq
  exact same ▸ edge_mem p i j ij.ne (wide d hd _ _ hr.1 hr.2 hc.1 hc.2 same)

theorem bound {n T : ℕ} (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p)
    (D : Finset ℕ) (old : ∀ d ∈ D, (d : ℤ) ∈ OMAHalfTurnPrice.colors p)
    (wide : ∀ d ∈ D, ∀ r s : ℕ, 0 < r → r < n → 0 < s → s < n →
      r ^ 2 + s ^ 2 = d → T ≤ r ∨ T ≤ s) :
    D.card ≤ capacity n T :=
  (card_le_card (selected_subset_pool p D old wide)).trans (pool_card p turn T)

end H2PoolOld
end

noncomputable section
namespace H2MidPool
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidPoolCorner

def Wide {n : ℕ} (T : ℕ) (B : Fin n → Finset ℕ) : Prop :=
  ∀ (g : Fin n) (b : ℕ), b ∈ B g → ∀ (r s : ℕ), 0 < r → r < n → 0 < s → s < n →
    r^2+s^2=g.val^2+b^2 → T ≤ r ∨ T ≤ s

theorem in_pool {n : ℕ} (p : Equiv.Perm (Fin n)) (T : ℕ) (B : Fin n→Finset ℕ) (large : Wide T B) :
    spectrum p B⊆H2PoolOld.pool p T := by
  apply H2PoolOld.selected_subset_pool p (spectrum p B)
  · intro d hd;obtain ⟨g,b,hb,old,eq⟩:=spectrum_mem hd;exact old
  · intro d hd r s rp rn sp sn eq
    obtain ⟨g,b,hb,old,e⟩:=spectrum_mem hd
    exact large g b hb r s rp rn sp sn (eq.trans e.symm)

theorem corner_pool {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n)) (T : ℕ) (inside : T≤ n-1) :
    corner p∈H2PoolOld.pool p T := by
  let k:Fin n:=(0:Fin n).rev
  have kval : k.val=n-1 := by simp [k,Fin.val_rev]
  have length : gap (0:Fin n) k=k.val := by simp [gap]
  have ne : (0:Fin n)≠k := by intro h;have v:=congrArg Fin.val h;change 0=k.val at v;omega
  have long : T≤ gap (0:Fin n) k ∨ T≤ gap (p 0) (p k) := Or.inl (by rw [length,kval];exact inside)
  have h:=H2PoolOld.edge_mem p (0:Fin n) k ne long
  change gap (0:Fin n) k^2+gap (p 0) (p k)^2∈H2PoolOld.pool p T at h
  rw [length] at h;exact h

theorem trials {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (T : ℕ) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (sep : Separated B) (large : Wide T B)
    (enough : 3*(allowed (p 0)).card+2*H2PoolOld.capacity n T < ∑ g,gross (p 0) (p g) (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  have subset:=in_pool p T B large
  have cap:=(card_le_card subset).trans (H2PoolOld.pool_card p turn T)
  have bound:=loss_le p B sep
  exact trials_of_loss hn p turn B legs sep (by omega)

theorem trials_corner {n : ℕ} [NeZero n] (hn : 3< n) (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm*p*Fin.revPerm=p) (T : ℕ) (inside : T≤ n-1) (B : Fin n → Finset ℕ)
    (legs : ∀ g, ∀ b∈B g, 0< b ∧ b≤ g.val) (sep : Separated B) (large : Wide T B)
    (canonical : ∀ (g : Fin n) (b : ℕ), b∈B g → g.val^2+b^2=corner p → g=(0:Fin n).rev)
    (enough : 3*(allowed (p 0)).card+2*H2PoolOld.capacity n T ≤ ∑ g,gross (p 0) (p g) (B g)) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  have subset:=insert_subset (corner_pool hn p T inside) (in_pool p T B large)
  have cap:=(card_le_card subset).trans (H2PoolOld.pool_card p turn T)
  have bound:=loss_plus_one p B sep _ canonical cap
  exact trials_of_loss hn p turn B legs sep (by omega)

end H2MidPool
end

noncomputable section
namespace H2PoolOwner
open Finset H2IntervalReplay H2MidPackReplay H2MidPackFast

def owner (table d : ℕ) : ℕ := (table >>> (6*d)) % 64

def legsOK (n table : ℕ) (m : Array ℕ) : Bool :=
  every n fun g => every 64 fun b => !(bits m g).testBit b ||
    decide (0< b ∧ b≤ g ∧ owner table (g^2+b^2)=g+1)

def shortOK (T table : ℕ) : Bool :=
  every T fun r => every T fun s => r==0 || s==0 || owner table (r^2+s^2)==0

def edgeOK (n table : ℕ) : Bool :=
  every n fun i => i==0 || owner table ((n-1)^2+i^2)==0 || owner table ((n-1)^2+i^2)==n

private theorem within {n : ℕ} {f : ℕ→Bool} (h : every n f=true) (i : Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

theorem label {n table : ℕ} {m : Array ℕ} (ok : legsOK n table m=true)
    (g : Fin n) (b : ℕ) (inB : b∈lengths 64 (bits m g.val)) :
    0< b ∧ b≤ g.val ∧ owner table (g.val^2+b^2)=g.val+1 := by
  obtain ⟨inside,on⟩ := mem_filter.mp inB
  rw [H2MidPop.bit_compat] at on
  have h := within (within ok g) (⟨b,mem_range.mp inside⟩ : Fin 64)
  simpa only [on,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

theorem wide {T n table : ℕ} {m : Array ℕ} (ok : legsOK n table m=true)
    (safe : shortOK T table=true) (g : Fin n) (b : ℕ) (inB : b∈lengths 64 (bits m g.val))
    (r s : ℕ) (rp : 0 < r) (sp : 0 < s) (eq : r ^ 2 + s ^ 2 = g.val ^ 2 + b ^ 2) :
    T ≤ r ∨ T ≤ s := by
  by_contra contrary
  have hr : r < T := by omega
  have hs : s < T := by omega
  have check := within (within safe (⟨r,hr⟩:Fin T)) (⟨s,hs⟩:Fin T)
  have no : owner table (r^2+s^2)=0 := by
    simpa [Nat.ne_of_gt rp,Nat.ne_of_gt sp] using check
  rw [eq,(label ok g b inB).2.2] at no
  omega

theorem edge {n table : ℕ} {m : Array ℕ} (ok : legsOK n table m=true)
    (chk : edgeOK n table=true) (g : Fin n) (b : ℕ) (inB : b∈lengths 64 (bits m g.val))
    (i : ℕ) (pos : 0 < i) (hi : i < n) (eq : g.val ^ 2 + b ^ 2 = (n-1)^2 + i^2) :
    g.val = n-1 := by
  have h := within chk (⟨i,hi⟩:Fin n)
  have e : owner table ((n-1)^2+i^2)=0 ∨ owner table ((n-1)^2+i^2)=n := by
    simpa [Nat.ne_of_gt pos] using h
  rw [←eq,(label ok g b inB).2.2] at e
  omega

end H2PoolOwner
end

noncomputable section
namespace H2PoolDual
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidUnion H2MidPop H2MidPackReplay H2MidCondReplay H2MidCondFast H2IntervalReplay H2MidPackFast H2MidPool

def rowGross (n a table base c : ℕ) : ℕ :=
  let legal:=columns n a
  pop table 8 (base &&& (legal >>> (n-1-c))) + pop table 8 (base &&& (legal >>> c))

def rowBound (n a table : ℕ) (m : Array ℕ) (u v : ℕ) := every n fun g=> every n fun c=>
  !compat n a g c || decide (coeff n u a g+coeff n v a c≤
    (rowGross n a table (bits m g) c:ℤ)+rowGross n a table (bits m (n-1-g)) (n-1-c))

def surplus (n a K u v : ℕ) : Bool := decide (2*(K:ℤ)< rowTotal n a u+rowTotal n a v)

private theorem at_index {n : ℕ} {f : ℕ→Bool} (h : every n f=true) (i : Fin n) : f i.val=true :=
  List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)

private theorem entries_card {n : ℕ} (l : Bool) (a c:Fin n) (B:Finset ℕ) :
    (entries l a c B).card=(side l a c B).card := by
  apply card_image_of_injOn;intro i hi j hj eq
  have h:=(mem_filter.mp hi).2.1;have k:=(mem_filter.mp hj).2.1
  apply Fin.ext;change gap i c=gap j c at eq;unfold gap at eq
  cases l <;> simp only [Bool.false_eq_true,if_false,if_true] at h k <;> change _ < _ at h k <;> omega

theorem gross_eq {n : ℕ} (a c:Fin n) (base table:ℕ)
    (look : ∀ i:Fin 256,H2MidPop.coef table i.val=prefixCount i.val 8)
    (pos : ∀ b∈lengths 64 base,0< b) :
    gross a c (lengths 64 base)=rowGross n a.val table base c.val := by
  let B:=lengths 64 base
  have L : entries true a c B=lengths 64 (base &&& (columns n a.val >>> (n-1-c.val))) := by
    ext b;rw [H2MidUnionMasks.left a c B pos];simp only [B,lengths,mem_filter,mem_range,bit_compat,
      Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true];tauto
  have R : entries false a c B=lengths 64 (base &&& (columns n a.val >>> c.val)) := by
    ext b;rw [H2MidUnionMasks.right a c B pos];simp only [B,lengths,mem_filter,mem_range,bit_compat,
      Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true];tauto
  change (side true a c B).card+(side false a c B).card=_
  rw [←entries_card,←entries_card,L,R,card_pop _ _ look,card_pop _ _ look];rfl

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

theorem first_off_center {n : ℕ} [NeZero n] (hn:3< n) (p:Equiv.Perm (Fin n))
    (turn:Fin.revPerm*p*Fin.revPerm=p) : 2*(p 0).val≠n-1 := by
  intro bad
  have fixed : p 0=(p 0).rev := by apply Fin.ext;rw [Fin.val_rev];have :=(p 0).isLt;omega
  rw [←H2MidPinned.comm turn] at fixed
  have fail:=congrArg Fin.val (p.injective fixed);simp [Fin.val_rev] at fail;omega

theorem allowed_card_le {n : ℕ} (hn : 3< n) (a : Fin n) (ac : 2*a.val≠n-1) : (allowed a).card≤ n-2-n%2 := by
  let m:Fin n:=⟨(n-1)/2,by omega⟩
  let base:Finset (Fin n):={a,a.rev}
  let bad:=if n%2=0 then base else insert m base
  have ar : a≠a.rev := by intro eq;have e:=congrArg Fin.val eq;rw [Fin.val_rev] at e;have :=a.isLt;omega
  have bs : base.card=2 := by simp [base,ar,Finset.card_insert_of_notMem]
  have bc : bad.card=2+n%2 := by
    by_cases even:n%2=0
    · simp [bad,even,bs]
    · have par:n%2=1 := by omega
      have ma:m≠a := by intro eq;have v:=congrArg Fin.val eq;change (n-1)/2=a.val at v;omega
      have mr:m≠a.rev := by intro eq;have v:=congrArg Fin.val eq;change (n-1)/2=a.rev.val at v;rw [Fin.val_rev] at v;have :=a.isLt;omega
      have notin:m∉base := by simp [base,ma,mr]
      simp [bad,par,notin,bs,Finset.card_insert_of_notMem]
  have sub : allowed a⊆univ\bad := by
    intro j hj;obtain ⟨d,o,k⟩:=(mem_filter.mp hj).2
    apply mem_sdiff.mpr ⟨mem_univ _,?_⟩
    by_cases even:n%2=0
    · simpa [bad,even,base] using And.intro d o
    · have jm:j≠m := by
        intro eq;subst j;apply k;apply Fin.ext;rw [Fin.val_rev];change (n-1)/2=n-((n-1)/2+1);omega
      simp [bad,even,base,jm,d,o]
  have h:=card_sdiff_add_card_inter (univ:Finset (Fin n)) bad
  rw [univ_inter,card_univ,Fintype.card_fin,bc] at h
  exact (card_le_card sub).trans (by omega)

theorem gross_bound {n : ℕ} [NeZero n] (hn:3< n) (m:Array ℕ) (table u v K :ℕ)
    (pos:∀ (g:Fin n) (b:ℕ),b∈lengths 64 (bits m g.val) → 0< b)
    (look:every 256 (fun z=> H2MidPop.coef table z==prefixCount z 8)=true)
    (db:∀ a:Fin n,2*a.val≠n-1 → rowBound n a.val table m u v=true)
    (sr:∀ a:Fin n,2*a.val≠n-1 → surplus n a.val K u v=true)
    (p:Equiv.Perm (Fin n)) (turn:Fin.revPerm*p*Fin.revPerm=p) :
    K<∑ g,gross (p 0) (p g) (lengths 64 (bits m g.val)) := by
  let a:=p 0
  have comm:=H2MidPinned.comm turn
  have center:=first_off_center hn p turn
  have lp (k:Fin 256) := beq_iff_eq.mp (at_index look k)
  have row (g:Fin n) : gross a (p g) (lengths 64 (bits m g.val))=rowGross n a.val table (bits m g.val) (p g).val := gross_eq a (p g) (bits m g.val) table lp (pos g)
  change K<∑ g,gross a (p g) (lengths 64 (bits m g.val));simp_rw [row]
  apply H2MidRow.dual p turn (fun g c=> rowGross n a.val table (bits m g.val) c.val)
    (fun g=> coeff n u a.val g.val) (fun c=> coeff n v a.val c.val)
  · intro g
    have equ (r:Fin n) : g=r ↔ p g=p r := p.apply_eq_iff_eq.symm
    have e0:=equ 0;have eN:=equ (0:Fin n).rev;have eM:=equ g.rev
    rw [comm] at eN eM
    simp only [Fin.ext_iff,Fin.val_rev,Fin.val_zero,Nat.zero_add] at e0 eN eM
    have a0:g.val=0 ↔(p g).val=a.val:=e0
    have aN:g.val=n-1 ↔(p g).val=n-1-a.val:=by dsimp [a];omega
    have aM:2*g.val=n-1 ↔2*(p g).val=n-1:=by have :=g.isLt;have :=(p g).isLt;omega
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

end H2PoolDual
end

noncomputable section
namespace H2PoolReplay
open Finset OMAHalfTurnPrice H2LongRows H2MidRow H2MidPool H2MidPoolCorner
open H2IntervalReplay H2MidPackReplay H2MidPackFast

theorem trials {n : ℕ} [NeZero n] (hn : 3 < n) (T : ℕ) (inside : T ≤ n-1)
    (K : ℕ) (m : Array ℕ) (owners table u v : ℕ)
    (budget : 3*(n-2-n%2)+2*H2PoolOld.capacity n T ≤ K+1)
    (valid : H2PoolOwner.legsOK n owners m=true) (safe : H2PoolOwner.shortOK T owners=true)
    (edge : H2PoolOwner.edgeOK n owners=true)
    (look : every 256 (fun z => H2MidPop.coef table z == prefixCount z 8)=true)
    (db : ∀ a : Fin n, 2*a.val ≠ n-1 → H2PoolDual.rowBound n a.val table m u v=true)
    (sr : ∀ a : Fin n, 2*a.val ≠ n-1 → H2PoolDual.surplus n a.val K u v=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y∈s, legal x y) ∧
      3*s.card < ∑ y∈s,(colors (p*Equiv.swap x y) \ colors p).card := by
  let B (g : Fin n) := lengths 64 (bits m g.val)
  have checked := H2PoolOwner.label valid
  apply H2MidPool.trials_corner hn p turn T inside B
  · exact fun g b hb => ⟨(checked g b hb).1,(checked g b hb).2.1⟩
  · intro g k b c hb hc eq
    have eg := (checked g b hb).2.2
    rw [eq,(checked k c hc).2.2] at eg
    apply Fin.ext; omega
  · intro g b hb r s rp _ sp _ eq
    exact H2PoolOwner.wide valid safe g b hb r s rp sp eq
  · intro g b hb eq
    let z := p (0 : Fin n)
    let w := p (0 : Fin n).rev
    have different : z ≠ w := by
      intro matchAt
      have same := congrArg Fin.val (p.injective matchAt)
      simp [Fin.val_rev] at same
      omega
    have dv : z.val ≠ w.val := fun h => different (Fin.ext h)
    have zl := z.isLt
    have wl := w.isLt
    have pos : 0 < gap z w := by unfold gap; omega
    have hi : gap z w < n := by unfold gap; omega
    apply Fin.ext
    simpa only [Fin.val_rev,Fin.val_zero,Nat.zero_add] using
      H2PoolOwner.edge valid edge g b hb (gap z w) pos hi
        (by simpa only [corner,Fin.val_rev,Fin.val_zero,Nat.zero_add,z,w] using eq)
  · have bound := H2PoolDual.gross_bound hn m table u v K
      (fun g b hb => (checked g b hb).1) look db sr p turn
    have cnt := H2PoolDual.allowed_card_le hn (p 0) (H2PoolDual.first_off_center hn p turn)
    change 3*(allowed (p 0)).card + 2*H2PoolOld.capacity n T ≤
      ∑ g,gross (p 0) (p g) (lengths 64 (bits m g.val))
    omega

end H2PoolReplay
end

noncomputable section
namespace H2Pooled49
open H2MidPackFast H2MidCondFast H2PoolDual
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x1fffffffffffe00000000000000000000ffffffffefbe000000000000000000007ffffffdbefc000000000000000000003ffffdeffbde000000000000000000001ffff779bf7a000000000000000000000fedfe567dae0000000000000000000007fefaf777bc0000000000000000000003dfef3cd2f00000000000000000000001ff35c37b5e0000000000000000000000ffe13b8f6200000000000000000000007952dabcac00000000000000000000000b5a06a1a400000000000000000000001c693dd67200000000000000000000000cbde75b8e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def owners : Nat := 0x31000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100000003002f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40000000000c00000bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100000000000003000000002f02e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c40000000000000000c00000000000bc0000b8000000000000000000000000000000000000000000000000000000000000000000000000000000000003100000000000000000003000000000000002f00000002e02d000000000000000000000000000000000000000000000000000000000000000000000c40000000000000000000000c00000000000000000bc0000000000b80000b4000000000000000000000000000000000000000000000000000003100000000000000000000000003000000000000000000002f00000000000002e00000002d02c000000000000000000000000000000000000c40000000000000000000000000000c00000000000000000000000bc0000000000000000b80000000000b40000b0000000000000000003100000000000000000000000000000003000000000000000000000000002f00000000000000000002e00000000000002d00000002cc6b000000000000000000000000000000000c00000000000000000000000000000bc0000000000000000000000b80000000000031000b40000000000b00000ac000000000000003000000000000000000000000000000002f00000000000000000000000002ec4000000000000000002d00000000000002c000000c2b02a000000000000000000000000000000bc0000000000000000031000000000b80000000000000000000000b40000000030000000b00000000000ac0000a8000000000002f000000000c4000000000000000000002e000000000000000000000000c2d00000000000000000002c00000000000002b000bf102a029000000000000000000000000000b80000000000000030000000000000b40000000000000000000000c4000002f000000000ac0000000000a80000a4000000002e000000c0000000000000000000000002d000031000000000000000bc002c00000000000000000002b000000000000030b80000029028000000000000c40000000000b4000000000002f000000000000000b00000000000000000c00000ac002e000000031000a80000000000a40000a0000002d000bc0000000000000000000000000030000000000000c40000b8000002b00000000000000000002a00000002f000b69000000028027000c00000031000000000b0000000002e000000000000000000ac0000000000bc0000000000aad030c40000000000a40000000000a000009c002cb8000000000000000000000002f000031000c00000000000b4000000002a00000000000000000002902e000000b00028c40000be7030000000000000000000ac000002d000000000000000000000ab1000b80000000000c2f02ca40000000000000000a000000000009c0000c6b000000000000000000030000000bc002a000000000000b0000003100002900000000000000002d028c00000ac0000baf000000026c65000000000000000a8002c000000000030000000000000b71000bc002e00000002b000a00000000000000000c00000c40000b0002a94000002f00002d000b80000000000031030000000ac0000000000000028000000bc002cc4000002702ec00000000026000000025024031000000000a6f000000030000000000000c40000a2d00000000000002a000000c31000000000000000980000ac002ec69000900030b4000002f000031000000028000000a80000c40000b80000027000bf100002d000b00030c4000000000003100000002ec40000c3102ac40000000000b40000ac0030000000bc0000b80000029000c0000098000000000002f030a8000000002eb2b000000000000000bc0030000000027000c00000b8003002f000c00030000000ac0000000000be502e02d000000024000000000000029000b00000b80000beb000b400000000009af00000002e000000bc002c94000002f000a40000bc002a02f00000000000000000002eb40000000026a00000000000bab000029000aad00000002e0000009c0024000000b80000b40000ac0000000000b0002ab8000002d02e000000b8002e94000002b02cb40000000000900000a8000002d000000026b000000000000000000000000000009ed02c000000000028b6b00000002402d000b00000b40000000000b40000ac0000027000000000a00000000000b0000002b02a00000090002c000000000000a40000000028000000a8002c02500000000002b00000002c029000b0002c000000ae700000000000000000000002b000a80000000000000000ac00280000009c0000900000029000000000ac000000000002b000a00000ac0000a6b00000002a0000000000240000000000280290000000009400009c002a000000000000a40000a8000000000090002a000000000000aa5000980000000000000000a400000000000000009c0024029000000026940000000000000000000028000000029000000000000000000000a250000290009c0000a40000029028a40000000026000000027000a000000000000000000000000000009c0000000000a000000250009000280270000000260000000000000000000000289400000000240000000000000000000000000000009e50000000000000009000000000000000009c00000000000000000000009c0000027000000000025000000000980000000000000000900026000000000000000000000000000000025026000000000000000000000000940000980000900000000000000000000000000000000024000000000000000000025000000000000000940000000000025000000024000000000000940000000000900000000000000000000024000000000000000000000000000000000000000000000000000000000024000000900024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Nat := 0xaea9a6a7a29da2999d989690959880808080808080808080808080808080808080808098959096989d99a29da2a7a6a9aeaea9a5a7a29ea1999c97968f959780808080808080808080808080808080808080808097958f96979c99a19ea2a7a5a9aeaea9a5a6a19ea1989d989790949880808080808080808080808080808080808080808098949097989d98a19ea1a6a5a9aeaea9a5a6a19ca1989c989690959780808080808080808080808080808080808080808097959096989c98a19ca1a6a5a9aeaea9a5a6a19da0989b98958f949780808080808080808080808080808080808080808097948f95989b98a09da1a6a5a9aeaea9a5a6a19ca0989b97968f959880808080808080808080808080808080808080808098958f96979b98a09ca1a6a5a9aeaea9a5a6a19da1989c989690959880808080808080808080808080808080808080808098959096989c98a19da1a6a5a9aeaea9a5a6a19da0999a98958f949680808080808080808080808080808080808080808096948f95989a99a09da1a6a5a9aeaea9a5a6a19da0989b97958f949780808080808080808080808080808080808080808097948f95979b98a09da1a6a5a9aeaea9a5a6a19da1989c97958e939880808080808080808080808080808080808080808098938e95979c98a19da1a6a5a9aeaea9a5a6a19da0989b97958e949780808080808080808080808080808080808080808097948e95979b98a09da1a6a5a9aeaea9a5a6a19ca1989b98958e959780808080808080808080808080808080808080808097958e95989b98a19ca1a6a5a9aeaea9a5a6a19ca1989c98968f959880808080808080808080808080808080808080808098958f96989c98a19ca1a6a5a9aeaea9a5a6a19ca1989b97958f949780808080808080808080808080808080808080808097948f95979b98a19ca1a6a5a9aeaea9a5a6a19da1989c97958e949780808080808080808080808080808080808080808097948e95979c98a19da1a6a5a9aeaea9a5a6a19ca0989b97958e939780808080808080808080808080808080808080808097938e95979b98a09ca1a6a5a9aeaea9a5a6a19da1989c989690959880808080808080808080808080808080808080808098959096989c98a19da1a6a5a9aeaea9a5a6a19da0999c98958e949680808080808080808080808080808080808080808096948e95989c99a09da1a6a5a9aeaea9a5a6a29ea19a9c98968f949780808080808080808080808080808080808080808097948f96989c9aa19ea2a6a5a9aeaea9a5a7a29ea1999c98968f949780808080808080808080808080808080808080808097948f96989c99a19ea2a7a5a9aeaea9a5a6a29da19a9c98958e959680808080808080808080808080808080808080808096958e95989c9aa19da2a6a5a9aeaea9a5a6a19da1999c98948f939580808080808080808080808080808080808080808095938f94989c99a19da1a6a5a9aeaea9a5a6a19ca0989c98958f949780808080808080808080808080808080808080808097948f95989c98a09ca1a6a5a9aeaea9a5a7a19ea1989c97968f949780808080808080808080808080808080808080808097948f96979c98a19ea1a7a5a9ae80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080aea9a5a7a19ea1989c97968f949780808080808080808080808080808080808080808097948f96979c98a19ea1a7a5a9aeaea9a5a6a19ca0989c98958f949780808080808080808080808080808080808080808097948f95989c98a09ca1a6a5a9aeaea9a5a6a19da1999c98948f939580808080808080808080808080808080808080808095938f94989c99a19da1a6a5a9aeaea9a5a6a29da19a9c98958e959680808080808080808080808080808080808080808096958e95989c9aa19da2a6a5a9aeaea9a5a7a29ea1999c98968f949780808080808080808080808080808080808080808097948f96989c99a19ea2a7a5a9aeaea9a5a6a29ea19a9c98968f949780808080808080808080808080808080808080808097948f96989c9aa19ea2a6a5a9aeaea9a5a6a19da0999c98958e949680808080808080808080808080808080808080808096948e95989c99a09da1a6a5a9aeaea9a5a6a19da1989c989690959880808080808080808080808080808080808080808098959096989c98a19da1a6a5a9aeaea9a5a6a19ca0989b97958e939780808080808080808080808080808080808080808097938e95979b98a09ca1a6a5a9aeaea9a5a6a19da1989c97958e949780808080808080808080808080808080808080808097948e95979c98a19da1a6a5a9aeaea9a5a6a19ca1989b97958f949780808080808080808080808080808080808080808097948f95979b98a19ca1a6a5a9aeaea9a5a6a19ca1989c98968f959880808080808080808080808080808080808080808098958f96989c98a19ca1a6a5a9aeaea9a5a6a19ca1989b98958e959780808080808080808080808080808080808080808097958e95989b98a19ca1a6a5a9aeaea9a5a6a19da0989b97958e949780808080808080808080808080808080808080808097948e95979b98a09da1a6a5a9aeaea9a5a6a19da1989c97958e939880808080808080808080808080808080808080808098938e95979c98a19da1a6a5a9aeaea9a5a6a19da0989b97958f949780808080808080808080808080808080808080808097948f95979b98a09da1a6a5a9aeaea9a5a6a19da0999a98958f949680808080808080808080808080808080808080808096948f95989a99a09da1a6a5a9aeaea9a5a6a19da1989c989690959880808080808080808080808080808080808080808098959096989c98a19da1a6a5a9aeaea9a5a6a19ca0989b97968f959880808080808080808080808080808080808080808098958f96979b98a09ca1a6a5a9aeaea9a5a6a19da0989b98958f949780808080808080808080808080808080808080808097948f95989b98a09da1a6a5a9aeaea9a5a6a19ca1989c989690959780808080808080808080808080808080808080808097959096989c98a19ca1a6a5a9aeaea9a5a6a19ea1989d989790949880808080808080808080808080808080808080808098949097989d98a19ea1a6a5a9aeaea9a5a7a29ea1999c97968f959780808080808080808080808080808080808080808097958f96979c99a19ea2a7a5a9aeaea9a6a7a29da2999d989690959880808080808080808080808080808080808080808098959096989d99a29da2a7a6a9ae
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Nat := 0x807e7f8080808080808080808080808080807f7f7f7f7f8080807f7f7f7f7f8080808080808080808080808080807f7e807e808080808080808080808080808080808080807f7f807f807f807f7f808080808080808080808080808080808080807e7d7e80807f8080808080808080808080808080808080808080808080808080808080808080808080808080807f80807e7d7e7e8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f807f8080808080808080808080808080808080808080808080808080808080808080808080808080807f807f7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7d7d7e7e8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7d7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7f7f8080808080808080808080808080807f807f807e807e807f807f8080808080808080808080808080807f7f7e7e7e7e7f807f808080808080808080808080807f807f7f7f7f807f7f7f7f807f808080808080808080808080807f807f7e7e7e7f80807f80808080808080808080808080807f8080807f807f8080807f80808080808080808080808080807f80807f7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7d7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7d7e7e7f8080808080808080808080808080808080807f7f8080807f7f8080808080808080808080808080808080807f7e7e808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7f8080808080808080808080808080808080807f7f8080807f7f8080808080808080808080808080808080807f7e7e7d7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7d7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7f80807f80808080808080808080808080807f8080807f807f8080807f80808080808080808080808080807f80807f7e7e7e7f807f808080808080808080808080807f807f7f7f7f807f7f7f7f807f808080808080808080808080807f807f7e7e7e7e7f7f8080808080808080808080808080807f807f807e807e807f807f8080808080808080808080808080807f7f7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7d7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7e7e8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7d7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7d7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7f807f8080808080808080808080808080808080808080808080808080808080808080808080808080807f807f7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7d7e80807f8080808080808080808080808080808080808080808080808080808080808080808080808080807f80807e7d7e808080808080808080808080808080808080807f7f807f807f807f7f808080808080808080808080808080808080807e807e7f8080808080808080808080808080807f7f7f7f7f8080807f7f7f7f7f8080808080808080808080808080807f7e80
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==49-1) || H2PoolDual.rowBound 49 a table m u v
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked0 : every 4 (fun k => good (0+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked4 : every 4 (fun k => good (4+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked8 : every 4 (fun k => good (8+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked12 : every 4 (fun k => good (12+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked16 : every 4 (fun k => good (16+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked20 : every 4 (fun k => good (20+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked24 : every 4 (fun k => good (24+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked28 : every 4 (fun k => good (28+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked32 : every 4 (fun k => good (32+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked36 : every 4 (fun k => good (36+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked40 : every 4 (fun k => good (40+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked44 : every 4 (fun k => good (44+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked48 : every 1 (fun k => good (48+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 49) : good a.val=true := by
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
  by_cases h48 : a.val < 49
  · have step := List.all_eq_true.mp checked48 (a.val-48) (List.mem_range.mpr (by omega))
    simpa only [show 48+(a.val-48)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 49)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 49, ∃ s : Finset (Fin 49), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=49) (by decide) 35 (by decide) 361 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun a ha => by have step := all_rows a; simpa [good,ha] using step)
    (at_allowed (n:=49) (f:=fun a => H2PoolDual.surplus 49 a 361 u v) (by decide +kernel)) p turn
end H2Pooled49
end

noncomputable section
namespace H2Pooled51
open H2MidPackFast H2MidCondFast H2PoolDual
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x7fffffffffffe00000000000000000003fffffffbfbfe00000000000000000001fffffffffffe00000000000000000000fffffbf6afbe000000000000000000007ff76fadbefc000000000000000000003ffffdaffbde000000000000000000001ffff779bf7a000000000000000000000fedda567dae0000000000000000000007fe7af777bc00000000000000000000018f873cd2f00000000000000000000001fb35c37b5e0000000000000000000000fe613b8f6200000000000000000000007152dabcac00000000000000000000000b5a06a1a400000000000000000000001c693dd672000000000000000000000004bde75b8e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def owners : Nat := 0x33000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033032000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc0000c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033000000032031000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc0000000000c80000c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033000000000000032000000031030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cc0000000000000000c80000000000c40000c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003300000000000000000003200000000000003100000003002f000000000000000000000000000000000000000000000000000000000000000000000000000cc0000000000000000000000c80000000000000000c40000000000c00000bc000000000000000000000000000000000000000000000000000000000003300000000000000000000000003200000000000000000003100000000000003000000002f02e000000000000000000000000000000000000000000cc0000000000000000000000000000c80000000000000000000000c40000000000000000c00000000000bc0000b8000000000000000000000003300000000000000000000000000000003200000000000000000000000003100000000000000000003000000000000002f00000002e02d000cc0000000000000000000000000000000000c80000000000000000000000000000c40000000000000000000000c00000000000000000bf3000000000b80000b40000000000000000000032000000000000000000000000000000031000000000000000000000000030000000cc000000000002f00000000000002e00000002d02cc80000000000000000000000000000000000c40000000000000000000000033000c00000000000000000000000bc0000000000000032b80000000000b40000b00000000000000000031000000000000000cc000000000000003000000000000000000000000002f000c8000000000000002e00000000000002d00000002cc6b000033000000000000000000000000000c00000000000000000000032000000bc0000000000000000000000b80000000000cf1000b40000000000b00000ac0000000000000030000000000000c8000000000000000002f00000000000000003300000002ec4000000000000000002d00000000000002c000000c2b032000000000000000000000000000000cc0000000000000000031000000000b80000000000000000000000b40000c80030000000b00000000000af3000a8000000000002f000000000c4000000000000000000002e000000000032000000000000c2d000cc000000000000002c00000000000002b000bf102a029000000000000000000000c80000b80000033000000030000000000000b40000000000000000000000c4000002f000000000ac0032000000cc0000a4000000002e000000c0000000000000000000000002d000031000000000000000cb302c00000000000000000002b000000000000030b80000029028000000000000c40000cc0032b4000000000002f000000000000000b00000000000000000c00000ac002e033000031000c80000000000a40000a0000002d000bc0000000000000000000000cc0030000000000032c40000b8000002b00000000000000000002a000000033000b69000000028027000c80000031000000000b0000000002e000000cc0000000000ac0000000000bc0032000000aad030c40000000000a73000000000a000009c002cb80000000000c8000000000002f000cf1000c00000000000b4000000002a00000000003200000003302e000000b00028c40000be7030000000000000000000cc000002d000000000000000000000ab1000b80000033000c2f032a40000000000000000a00000000000cc0000c6b000000000c80000000030000000bf302a000000000000b00000031032029000cc000000000002d028c00000ac0000bb3000c80026c65000000000000000cc002c000000000032000000033000b71000bc002e000000ceb000c80000000000033000c00000c40000cc003294000003300002d000cc0000033000cf1030000000ac0000000000000032000000bc002cc4000002702ec80000000026000000025032031000000000a6f000c80030000000000032c40000a2d000c80000000032000000cb1032000000000000980000ac002ec69000900030b4000002f000031000000028000000a80000c40000b80000027000bf100002d000b00030c4000000000003100000002ec40000c3102ac40000000000b40000ac0030000000bc0000b80000029000c0000098000000000002f030a8000000002eb2b000000000000000bc0030000000027000c00000b8003002f000c00030000000ac0000000000be502e02d000000024000000000000029000b00000b80000beb000b400000000009af00000002e000000bc002c94000002f000a40000bc002a02f00000000000000000002eb40000000026a00000000000bab000029000aad00000002e0000009c0024000000b80000b40000ac0000000000b0002ab8000002d02e000000b8002e94000002b02cb40000000000900000a8000002d000000026b000000000000000000000000000009ed02c000000000028b6b00000002402d000b00000b40000000000b40000ac0000027000000000a00000000000b0000002b02a00000090002c000000000000a40000000028000000a8002c02500000000002b00000002c029000b0002c000000ae700000000000000000000002b000a80000000000000000ac00280000009c0000900000029000000000ac000000000002b000a00000ac0000a6b00000002a0000000000240000000000280290000000009400009c002a000000000000a40000a8000000000090002a000000000000aa5000980000000000000000a400000000000000009c0024029000000026940000000000000000000028000000029000000000000000000000a250000290009c0000a40000029028a40000000026000000027000a000000000000000000000000000009c0000000000a000000250009000280270000000260000000000000000000000289400000000240000000000000000000000000000009e50000000000000009000000000000000009c00000000000000000000009c0000027000000000025000000000980000000000000000900026000000000000000000000000000000025026000000000000000000000000940000980000900000000000000000000000000000000024000000000000000000025000000000000000940000000000025000000024000000000000940000000000900000000000000000000024000000000000000000000000000000000000000000000000000000000024000000900024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Nat := 0xb0abafa4a3a6a39ea2979d98969097988080808080808080808080808080808080808098979096989d97a29ea3a6a3a4afabb0b0abafa4a3a7a39da2979d98969097988080808080808080808080808080808080808098979096989d97a29da3a7a3a4afabb0b0abafa4a3a7a39da2979d98969096988080808080808080808080808080808080808098969096989d97a29da3a7a3a4afabb0b0abafa4a2a6a39ea2979d98969097988080808080808080808080808080808080808098979096989d97a29ea3a6a2a4afabb0b0abafa4a2a6a39ca2979d97969096988080808080808080808080808080808080808098969096979d97a29ca3a6a2a4afabb0b0abafa4a3a6a39da1979d97969096988080808080808080808080808080808080808098969096979d97a19da3a6a3a4afabb0b0abafa4a3a7a39da1979d97969197988080808080808080808080808080808080808098979196979d97a19da3a7a3a4afabb0b0abafa4a3a7a39ea1969d97959097988080808080808080808080808080808080808098979095979d96a19ea3a7a3a4afabb0b0abafa4a3a6a39da1959b97959096978080808080808080808080808080808080808097969095979b95a19da3a6a3a4afabb0b0abafa4a3a7a39ea0959b96959095978080808080808080808080808080808080808097959095969b95a09ea3a7a3a4afabb0b0abafa4a3a7a39ea1969c97959096988080808080808080808080808080808080808098969095979c96a19ea3a7a3a4afabb0b0abafa4a3a6a39da1959c97958f96988080808080808080808080808080808080808098968f95979c95a19da3a6a3a4afabb0b0abafa4a3a7a49da1969c97959096988080808080808080808080808080808080808098969095979c96a19da4a7a3a4afabb0b0abafa4a3a7a39da2979c98969096988080808080808080808080808080808080808098969096989c97a29da3a7a3a4afabb0b0abafa4a3a6a39ca1959b97968f96978080808080808080808080808080808080808097968f96979b95a19ca3a6a3a4afabb0b0abafa4a2a6a39da2969d97968f96978080808080808080808080808080808080808097968f96979d96a29da3a6a2a4afabb0b0abafa4a2a6a39ca1959b96958f94978080808080808080808080808080808080808097948f95969b95a19ca3a6a2a4afabb0b0abafa4a2a7a39ea2959b97959096978080808080808080808080808080808080808097969095979b95a29ea3a7a2a4afabb0b0abafa4a2a7a39ea1969d98968f96978080808080808080808080808080808080808097968f96989d96a19ea3a7a2a4afabb0b0abafa4a2a6a39ca1959c97958f95978080808080808080808080808080808080808097958f95979c95a19ca3a6a2a4afabb0b0abafa4a3a6a39da1959d97958f96978080808080808080808080808080808080808097968f95979d95a19da3a6a3a4afabb0b0abafa4a3a6a39ca1959c96958e95978080808080808080808080808080808080808097958e95969c95a19ca3a6a3a4afabb0b0abafa4a3a6a39da2969d98969096978080808080808080808080808080808080808097969096989d96a29da3a6a3a4afabb0b0abafa4a3a7a39da1969c97969096978080808080808080808080808080808080808097969096979c96a19da3a7a3a4afabb0b0abafa4a3a7a39ea1969c97959096978080808080808080808080808080808080808097969095979c96a19ea3a7a3a4afabb0808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080b0abafa4a3a7a39ea1969c97959096978080808080808080808080808080808080808097969095979c96a19ea3a7a3a4afabb0b0abafa4a3a7a39da1969c97969096978080808080808080808080808080808080808097969096979c96a19da3a7a3a4afabb0b0abafa4a3a6a39da2969d98969096978080808080808080808080808080808080808097969096989d96a29da3a6a3a4afabb0b0abafa4a3a6a39ca1959c96958e95978080808080808080808080808080808080808097958e95969c95a19ca3a6a3a4afabb0b0abafa4a3a6a39da1959d97958f96978080808080808080808080808080808080808097968f95979d95a19da3a6a3a4afabb0b0abafa4a2a6a39ca1959c97958f95978080808080808080808080808080808080808097958f95979c95a19ca3a6a2a4afabb0b0abafa4a2a7a39ea1969d98968f96978080808080808080808080808080808080808097968f96989d96a19ea3a7a2a4afabb0b0abafa4a2a7a39ea2959b97959096978080808080808080808080808080808080808097969095979b95a29ea3a7a2a4afabb0b0abafa4a2a6a39ca1959b96958f94978080808080808080808080808080808080808097948f95969b95a19ca3a6a2a4afabb0b0abafa4a2a6a39da2969d97968f96978080808080808080808080808080808080808097968f96979d96a29da3a6a2a4afabb0b0abafa4a3a6a39ca1959b97968f96978080808080808080808080808080808080808097968f96979b95a19ca3a6a3a4afabb0b0abafa4a3a7a39da2979c98969096988080808080808080808080808080808080808098969096989c97a29da3a7a3a4afabb0b0abafa4a3a7a49da1969c97959096988080808080808080808080808080808080808098969095979c96a19da4a7a3a4afabb0b0abafa4a3a6a39da1959c97958f96988080808080808080808080808080808080808098968f95979c95a19da3a6a3a4afabb0b0abafa4a3a7a39ea1969c97959096988080808080808080808080808080808080808098969095979c96a19ea3a7a3a4afabb0b0abafa4a3a7a39ea0959b96959095978080808080808080808080808080808080808097959095969b95a09ea3a7a3a4afabb0b0abafa4a3a6a39da1959b97959096978080808080808080808080808080808080808097969095979b95a19da3a6a3a4afabb0b0abafa4a3a7a39ea1969d97959097988080808080808080808080808080808080808098979095979d96a19ea3a7a3a4afabb0b0abafa4a3a7a39da1979d97969197988080808080808080808080808080808080808098979196979d97a19da3a7a3a4afabb0b0abafa4a3a6a39da1979d97969096988080808080808080808080808080808080808098969096979d97a19da3a6a3a4afabb0b0abafa4a2a6a39ca2979d97969096988080808080808080808080808080808080808098969096979d97a29ca3a6a2a4afabb0b0abafa4a2a6a39ea2979d98969097988080808080808080808080808080808080808098979096989d97a29ea3a6a2a4afabb0b0abafa4a3a7a39da2979d98969096988080808080808080808080808080808080808098969096989d97a29da3a7a3a4afabb0b0abafa4a3a7a39da2979d98969097988080808080808080808080808080808080808098979096989d97a29da3a7a3a4afabb0b0abafa4a3a6a39ea2979d98969097988080808080808080808080808080808080808098979096989d97a29ea3a6a3a4afabb0
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Nat := 0x807d7e7f7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f7e7d807d807e7f7f7f808080808080808080808080808080807f80808080807f808080808080808080808080808080807f7f7f7e807d7d7d807f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f807d7d7d7d7e807e80808080808080808080808080808080808080808080808080808080808080808080808080808080807e807e7d7d7d7d7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7d7e7f7e7f80808080808080808080808080808080807f7f807f7f80808080808080808080808080808080807f7e7f7e7d7d7d7d7e7e7f80808080808080808080808080808080807f807f807f807f80808080808080808080808080808080807f7e7e7d7d7d7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7e7e7f807f80808080808080808080808080808080807f7f7f807f7f7f80808080808080808080808080808080807f807f7e7e7d7d7e7f7e7f808080808080808080808080808080807f7f7f807f7f7f808080808080808080808080808080807f7e7f7e7d7d7d7e7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d7d7e7e7e7f808080808080808080808080808080807f7f7f807f7f7f808080808080808080808080808080807f7e7e7e7d7d7c7d7e7e7d7f7f8080808080808080808080808080807f807f807f807f8080808080808080808080808080807f7f7d7e7e7d7c7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7d7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7c7e7f7e7f808080808080808080808080808080808080807f807f808080808080808080808080808080808080807f7e7f7e7c7d7d7e7e7f808080808080808080808080808080808080807f807f808080808080808080808080808080808080807f7e7e7d7d7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7c7d7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7d7d7e7e7f808080808080808080808080808080808080807f807f808080808080808080808080808080808080807f7e7e7d7d7d7e7e7f7f7f808080808080808080808080808080807f7f8080807f7f808080808080808080808080808080807f7f7f7e7e7d8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807d7e7e7f7f7f808080808080808080808080808080807f7f8080807f7f808080808080808080808080808080807f7f7f7e7e7d7d7d7e7e7f808080808080808080808080808080808080807f807f808080808080808080808080808080808080807f7e7e7d7d7c7d7e7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7c7d7e7f7f808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7e7e7f808080808080808080808080808080808080807f807f808080808080808080808080808080808080807f7e7e7d7d7c7e7f7e7f808080808080808080808080808080808080807f807f808080808080808080808080808080808080807f7e7f7e7c7d7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7c7d7e7e7d7f7f8080808080808080808080808080807f807f807f807f8080808080808080808080808080807f7f7d7e7e7d7c7d7d7e7e7e7f808080808080808080808080808080807f7f7f807f7f7f808080808080808080808080808080807f7e7e7e7d7d7d7e7e7f7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d7d7e7f7e7f808080808080808080808080808080807f7f7f807f7f7f808080808080808080808080808080807f7e7f7e7d7d7e7e7f807f80808080808080808080808080808080807f7f7f807f7f7f80808080808080808080808080808080807f807f7e7e7d7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7d7d7d7e7e7f80808080808080808080808080808080807f807f807f807f80808080808080808080808080808080807f7e7e7d7d7d7d7e7f7e7f80808080808080808080808080808080807f7f807f7f80808080808080808080808080808080807f7e7f7e7d7d7d7d7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7d7e7f808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7d7d7d7d7e807e80808080808080808080808080808080808080808080808080808080808080808080808080808080807e807e7d7d7d7d807f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f807d7d7d807e7f7f7f808080808080808080808080808080807f80808080807f808080808080808080808080808080807f7f7f7e807d807d7e7f7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7f7e7d80
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==51-1) || H2PoolDual.rowBound 51 a table m u v
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked0 : every 4 (fun k => good (0+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked4 : every 4 (fun k => good (4+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked8 : every 4 (fun k => good (8+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked12 : every 4 (fun k => good (12+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked16 : every 4 (fun k => good (16+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked20 : every 4 (fun k => good (20+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked24 : every 4 (fun k => good (24+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked28 : every 4 (fun k => good (28+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked32 : every 4 (fun k => good (32+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked36 : every 4 (fun k => good (36+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked40 : every 4 (fun k => good (40+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked44 : every 4 (fun k => good (44+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked48 : every 3 (fun k => good (48+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 51) : good a.val=true := by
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
  by_cases h48 : a.val < 51
  · have step := List.all_eq_true.mp checked48 (a.val-48) (List.mem_range.mpr (by omega))
    simpa only [show 48+(a.val-48)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 51)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 51, ∃ s : Finset (Fin 51), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=51) (by decide) 35 (by decide) 431 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun a ha => by have step := all_rows a; simpa [good,ha] using step)
    (at_allowed (n:=51) (f:=fun a => H2PoolDual.surplus 51 a 431 u v) (by decide +kernel)) p turn
end H2Pooled51
end

noncomputable section
namespace H2MidUnion53
open H2MidUnionFast H2MidPackFast
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x1ffffffb5c15ac0000000000000000000ffffeff59ca5200000000000000000007ffffddee59c400000000000000000003ffff72b9407200000000000000000001ffffdd97b50c00000000000000000000fffec25285ac000000000000000000007ff76fa98c60000000000000000000003effb9ad734e000000000000000000001fbee5798e10000000000000000000000fecda4235280000000000000000000007fe5af675a800000000000000000000018c8638c2300000000000000000000001f335c35b5e00000000000000000000005c61298e6200000000000000000000006152dab48c00000000000000000000000b5a06a18400000000000000000000001c693dd672000000000000000000000004bde75b8e00000000000000000000000065318e700000000000000000000000031ad499ac0000000000000000000000011995b52c000000000000000000000000c4398e500000000000000000000000003de57b5c000000000000000000000000022906720000000000000000000000001274f1a40000000000000000000000000a56b68c00000000000000000000000003314e7200000000000000000000000001c37ada000000000000000000000000013dd77200000000000000000000000000d631280000000000000000000000000046bd240000000000000000000000000038cef0000000000000000000000000000d79de0000000000000000000000000009cc62000000000000000000000000000697ec0000000000000000000000000000b52c0000000000000000000000000001577200000000000000000000000000007bde00000000000000000000000000004ed2000000000000000000000000000015ac000000000000000000000000000017fc00000000000000000000000000000a72000000000000000000000000000003de0000000000000000000000000000027a000000000000000000000000000001fc000000000000000000000000000000ac0000000000000000000000000000007e0000000000000000000000000000001e0000000000000000000000000000001e0000000000000000000000000000000e000000000000000000000000000000060000000000000000000000000000000200000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Nat := 0xa59a978f928c89918684888185828180828380808080808080808080808080808080808382808182858188848691898c928f979aa5a39a9791928b89918784898186828180828380808080808080808080808080808080808382808182868189848791898b9291979aa3a2999790928a89918684888186828180828380808080808080808080808080808080808382808182868188848691898a92909799a2a39a9690928b89908684878186828180828380808080808080808080808080808080808382808182868187848690898b9290969aa3a19a9790928c8b9186868981878180808283808080808080808080808080808080808083828080818781898686918b8c9290979aa1a29a9791918d8a9187858981878280808283808080808080808080808080808080808083828080828781898587918a8d9191979aa2a09a9791928c8a9187858981878180808183808080808080808080808080808080808083818080818781898587918a8c9291979aa0a09a9791938c8a9287858881868281808183808080808080808080808080808080808083818081828681888587928a8c9391979aa0a09a9791928c8a9186858881878280808282808080808080808080808080808080808082828080828781888586918a8c9291979aa0a09a9691928b89918585888186828080818280808080808080808080808080808080808281808082868188858591898b9291969aa0a09b9792938c8b9287858882878281808182808080808080808080808080808080808082818081828782888587928b8c9392979ba09f9a9791928b8a9187858981878180808182808080808080808080808080808080808082818080818781898587918a8b9291979a9f9f9a978f918b89918683878186818080818280808080808080808080808080808080808281808081868187838691898b918f979a9f9f9a9790928c8a9286858981878280808282808080808080808080808080808080808082828080828781898586928a8c9290979a9f9c9a9790938b8b9087858982878280808182808080808080808080808080808080808082818080828782898587908b8b9390979a9c9c9b9890938c8a9187858981878181808182808080808080808080808080808080808082818081818781898587918a8c9390989b9c9a9a9790938a89918785898187818080818280808080808080808080808080808080808281808081878189858791898a9390979a9a9a9a978f928a89918684888186818080818280808080808080808080808080808080808281808081868188848691898a928f979a9a9a9a9791928b89918684888085828080828280808080808080808080808080808080808282808082858088848691898b9291979a9a9a9a9891938c8a9087858980878281808282808080808080808080808080808080808082828081828780898587908a8c9391989a9a999a9790928c8a9187838881878180808182808080808080808080808080808080808082818080818781888387918a8c9290979a9997999790928b8a9086858981868180808182808080808080808080808080808080808082818080818681898586908a8b9290979997989b9791928b8b9188848982868180808182808080808080808080808080808080808082818080818682898488918b8b9291979b98989b9791928b8b9188858981878280808182808080808080808080808080808080808082818080828781898588918b8b9291979b98989a9791928b8a9188848981858280808182808080808080808080808080808080808082818080828581898488918a8b9291979a98979b9891938c8b9287868981888281808182808080808080808080808080808080808082818081828881898687928b8c9391989b978080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080979b9891938c8b9287868981888281808182808080808080808080808080808080808082818081828881898687928b8c9391989b97989a9791928b8a9188848981858280808182808080808080808080808080808080808082818080828581898488918a8b9291979a98989b9791928b8b9188858981878280808182808080808080808080808080808080808082818080828781898588918b8b9291979b98989b9791928b8b9188848982868180808182808080808080808080808080808080808082818080818682898488918b8b9291979b9897999790928b8a9086858981868180808182808080808080808080808080808080808082818080818681898586908a8b9290979997999a9790928c8a9187838881878180808182808080808080808080808080808080808082818080818781888387918a8c9290979a999a9a9891938c8a9087858980878281808282808080808080808080808080808080808082828081828780898587908a8c9391989a9a9a9a9791928b89918684888085828080828280808080808080808080808080808080808282808082858088848691898b9291979a9a9a9a978f928a89918684888186818080818280808080808080808080808080808080808281808081868188848691898a928f979a9a9a9a9790938a89918785898187818080818280808080808080808080808080808080808281808081878189858791898a9390979a9a9c9b9890938c8a9187858981878181808182808080808080808080808080808080808082818081818781898587918a8c9390989b9c9c9a9790938b8b9087858982878280808182808080808080808080808080808080808082818080828782898587908b8b9390979a9c9f9a9790928c8a9286858981878280808282808080808080808080808080808080808082828080828781898586928a8c9290979a9f9f9a978f918b89918683878186818080818280808080808080808080808080808080808281808081868187838691898b918f979a9f9f9a9791928b8a9187858981878180808182808080808080808080808080808080808082818080818781898587918a8b9291979a9fa09b9792938c8b9287858882878281808182808080808080808080808080808080808082818081828782888587928b8c9392979ba0a09a9691928b89918585888186828080818280808080808080808080808080808080808281808082868188858591898b9291969aa0a09a9791928c8a9186858881878280808282808080808080808080808080808080808082828080828781888586918a8c9291979aa0a09a9791938c8a9287858881868281808183808080808080808080808080808080808083818081828681888587928a8c9391979aa0a09a9791928c8a9187858981878180808183808080808080808080808080808080808083818080818781898587918a8c9291979aa0a29a9791918d8a9187858981878280808283808080808080808080808080808080808083828080828781898587918a8d9191979aa2a19a9790928c8b9186868981878180808283808080808080808080808080808080808083828080818781898686918b8c9290979aa1a39a9690928b89908684878186828180828380808080808080808080808080808080808382808182868187848690898b9290969aa3a2999790928a89918684888186828180828380808080808080808080808080808080808382808182868188848691898a92909799a2a39a9791928b89918784898186828180828380808080808080808080808080808080808382808182868189848791898b9291979aa3a59a978f928c89918684888185828180828380808080808080808080808080808080808382808182858188848691898c928f979aa5
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Nat := 0x8080808080808080808080808080807f7f7f7e7e7e7e7d7d7d7c807c7d7d7d7e7e7e7e7f7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7c7c7c7d7b807b7d7c7c7c7d7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7d7c7c807c7c7d7d7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7d7c7d7c807c7d7c7d7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7c7d7b7c7b807b7c7b7d7c7d7d7e7e7f8080808080808080808080808080808080808080808080808080807f808080807f7f7e7d7d7c7c7d7c7b807b7c7d7c7c7d7d7e7f7f808080807f80808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7c7c7b807b7c7c7c7c7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d7c7c7c7c807c7c7c7c7d7d7e7e7f7f7f808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7c7c7b807b7c7c7d7d7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080807f807f7e7e7e7d7d7d7d7c807c7d7d7d7d7e7e7e7f807f80808080808080808080808080808080808080808080808080808080807f7f7f7f7e7e7d7c7c7c7c7b807b7c7c7c7c7d7e7e7f7f7f7f80808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7d7c7c7b807b7c7c7d7d7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080807e7f7e7e7e7d7d7d807d7d7d7e7e7e7f7e8080808080808080808080808080808080808080808080808080808080807f80807f7f7e7e7e7d7d7d7c7c7b807b7c7c7d7d7d7e7e7e7f7f80807f808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7c7b807b7c7c7c7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7d7c7c7b807b7c7c7d7d7d7e7e7f808080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7d7d7c7c7b807b7c7c7d7d7d7e7e7e80808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7c807c7d7d7e7e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7f807e7d7e7e7d7d7d807d7d7d7e7e7d7e807f7f80808080808080808080808080808080808080808080808080808080808080807e7f7e807d7d7d7c7c7b807b7c7c7d7d7d807e7f7e8080808080808080808080808080808080808080808080808080808080808080807f7e7f807d7d7c7c7d807d7c7c7d7d807f7e7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e807e7c7c7c807c7c7c7e807e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d807d7c7c807c7c7d807d7d7e7e7f7f7f80808080808080808080808080808080808080808080808080808080807f7f807e7e7e7d7d7d807c7b807b7c807d7d7d7e7e7e807f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7d807c807c807d7d7d7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7c7b8080807b7c7c7c7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7c7b8080807b7c7c7c7d7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7d807c807c807d7d7d7d7e7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f807e7e7e7d7d7d807c7b807b7c807d7d7d7e7e7e807f7f80808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d807d7c7c807c7c7d807d7d7e7e7f7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e807e7c7c7c807c7c7c7e807e7e7f7f808080808080808080808080808080808080808080808080808080808080808080807f7e7f807d7d7c7c7d807d7c7c7d7d807f7e7f8080808080808080808080808080808080808080808080808080808080808080807e7f7e807d7d7d7c7c7b807b7c7c7d7d7d807e7f7e80808080808080808080808080808080808080808080808080808080808080807f7f807e7d7e7e7d7d7d807d7d7d7e7e7d7e807f7f808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7d7c807c7d7d7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080807e7e7e7d7d7d7c7c7b807b7c7c7d7d7d7e7e7e808080808080808080808080808080808080808080808080808080808080808080807f7e7e7d7d7d7c7c7b807b7c7c7d7d7d7e7e7f8080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7c7b807b7c7c7c7d7d7e7e7f7f808080808080808080808080808080808080808080808080808080807f80807f7f7e7e7e7d7d7d7c7c7b807b7c7c7d7d7d7e7e7e7f7f80807f8080808080808080808080808080808080808080808080808080808080807e7f7e7e7e7d7d7d807d7d7d7e7e7e7f7e8080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7d7c7c7b807b7c7c7d7d7d7d7e7e7f7f80808080808080808080808080808080808080808080808080808080807f7f7f7f7e7e7d7c7c7c7c7b807b7c7c7c7c7d7e7e7f7f7f7f80808080808080808080808080808080808080808080808080808080807f807f7e7e7e7d7d7d7d7c807c7d7d7d7d7e7e7e7f807f808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7c7c7b807b7c7c7d7d7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7d7d7c7c7c7c807c7c7c7c7d7d7e7e7f7f7f8080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7c7c7c7c7b807b7c7c7c7c7d7d7e7e7f7f80808080808080808080808080808080808080808080808080807f808080807f7f7e7d7d7c7c7d7c7b807b7c7d7c7c7d7d7e7f7f808080807f8080808080808080808080808080808080808080808080808080807f7e7e7d7d7c7d7b7c7b807b7c7b7d7c7d7d7e7e7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7d7c7d7c807c7d7c7d7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080807f7f7e7e7d7d7d7d7c7c807c7c7d7d7d7d7e7e7f7f808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7d7c7c7c7d7b807b7d7c7c7c7d7e7e7e7f7f8080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7e7e7d7d7d7c807c7d7d7d7e7e7e7e7f7f7f808080808080808080808080808080
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def collisions : Nat := 0x2000000000000000000000000000000000000000000000000000000000000100004000020000000000000000000000000020000000000000000000002000420000000000020000004040000000000020002000100000402200000100420020000000000020000000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==53-1) || bound 53 a table m u v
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
theorem checked52 : every 1 (fun k=> good (52+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 53) : good a.val=true := by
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
  by_cases h52 : a.val < 53
  · have step := List.all_eq_true.mp checked52 (a.val-52) (List.mem_range.mpr (by omega))
    simpa only [show 52+(a.val-52)=a.val by omega] using step
  exact False.elim (by have :=a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 53)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 53, ∃ s : Finset (Fin 53), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2MidUnionFast.replay (M:=collisions) (by decide) m table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun a ha=> by have check:=all_rows a; simpa [good,ha] using check)
    (H2MidCondFast.at_allowed (n:=53) (f:=fun a => H2MidCondFast.surplus 53 a u v) (by decide +kernel)) p turn
end H2MidUnion53
end

noncomputable section
namespace H2Pooled55
open H2MidPackFast H2MidCondFast H2PoolDual
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def m : Array Nat := #[0x7ffffffffffffe0000000000000000003ffffffffffffa0000000000000000001ffffffff7d7be0000000000000000000ffffbebb9fefe00000000000000000007ffffbfcfdbde00000000000000000003ffdff77b7b7a00000000000000000001ffffd9d7fdee00000000000000000000fff66852a7bc0000000000000000000057d527ad9ef0000000000000000000003ef7b9adfbde000000000000000000001bbee779af32000000000000000000000fa85a423d280000000000000000000005ca5af677a800000000000000000000018c863cc2700000000000000000000001f335c35b5e00000000000000000000001c61298e62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000]
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def owners : Nat := 0x37000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037036000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc0000d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037000000036035000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc0000000000d80000d40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037000000000000036000000035034000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc0000000000000000d80000000000d40000d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037000000000000000000036000000000000035000000034033000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc0000000000000000000000d80000000000000000d40000000000d00000cc0000000000000000000000000000000000000000000000000000000000000000000000037000000000000000000000000036000000000000000000035000000000000034000000033032000000000000000000000000000000000000000000000000000000dc0000000000000000000000000000d80000000000000000000000d40000000000000000d00000000000cc0000c80000000000000000000000000000000000037000000000000000000000000000000036000000000000000000000000035000000000000000000034000000000000033000000032031000000000000000dc0000000000000000000000000000000000d80000000000000000000000000000d40000000000000000000000d00000000000000000cc0000000000cb7000c40000000000000000000000000000000036000000000000000000000000000000035000000000000000000000000034000000000000000000df3000000000000032000000031030000000000000d80000000000000000000000000000000000d40000000000000000000000000000d00000037000000000000000cc0000000000000000c80000000036c40000c00000000000000000000000000000035000000000000000000000000000dc0034000000000000000000000000033000000000000000d8003200000000000003100000003002f000000000d40000000000000000037000000000000000d00000000000000000000000000000cc0036000000000000000000c80000000000000000c40000035000c00000dc0000000000000000000000000034000000000000000000000000d80000033000000000000000000000000032000000000000d7700003100000000000003000000002f02e000000d00000000000000036000000000000000000cc0000000000000000000000dc0000cb5000000000000000000000c40000000000000000c00034000000d80000b80000000000000000000000033000037000000000000000d40000000032000000000000000000000000031000000036d0000000003000000000000002f000dc002e02d000cc0000000000035000000000000000000000c80000000000000000d80000000034c40000000000037000000000c00000000000000000bf3000d40000b80000b40000000000000000000036000000000000000000dc0000000000031000000000000000000000000030035000cc000000000002f000000000d8002e00000003702cc80000000034000000000000000000000000c40000000000d40000000000033000c00036000000dc0000000000bc0000000000000032d00000000000b40000b00000000000035000031000000000db7000cc000000000000003000000000000000000000003402f000c8000000000000002ed40000dc003602d00000002cc6b000033000000000000000000000000000c00000d00000000000037032035000d80000000000000000000000b80000000000cf1000b40000000000b00000dc0034000000000036d40000000000c8000000000000000002f00000000000000003700000002ec40000000000d8000003500000000000002c000000c2b032000000dc0000000000000000000000cc0036000000000034d71000000000b80000037000000000000000b40000c80030000000d80000000000af3000ab5000dc000002f000000000c40000000000000000000036000000000032037000000000d6d000cc003400000000002c000000000000dab000df102a029000000000000000035000c80000b80000d33000037036000000000000b40000000000000000000000d40000def000000000d80034000000cc0000a4000000002e037000c0000003500000003600000002d000031000dc0000000000cb302c000000000000d80000037000000000000030b80000029034000000dc0036c40000cf5032b40000000000037000000000000000d80000d00000dc0000d40000ac002e033000037036c80000000000a40000dc0034035000bc0000db7000000000000000dc0030000000037036d40000dc0000037000dc0000000000d8002a000000035000b69000000036000000c80000031000000000d8000000002e000000cc0036d00000ac0000035000d80032000000aad036c40000000034db3000000036a00000000036b80000035000c80000d0000002f000cf1000d40000000000b4000000003403500000003200000003302ed40000b00028d00000bc0000000000000000d40000cc0034035000000000d40000035000d71000d00000033000c2f032a40000000034000000a0000000000000000002b000000000c80000000034000000bf302a000000d00000b00000031034029000cc0000d0000002d034c00000d00034b80000c80000c40000000000000000cc002c000000000032000000033000b71000bc002e000000ceb000c80000000000033000000000c4000000003200000003300002d000cc0000033000cf1030000000ac0000000000000032000000bc002cc4000000002ec80000000000000000000000031000000000a6f000c80030000000000032c40000a2d000c80000000032000000031032000000000000000000ac002e029000000030b4000002f000031000000028000000a80000c40000b80000000000bf100002d000b00000c40000000000000000000000c40000c3102ac40000000000b40000ac0030000000000000b80000029000c0000000000000000002f03000000000002e02b000000000000000bc0030000000000000c00000b8003002f000c00000000000ac0000000000bc002e02d000000000000000000000029000000000b80000beb000b4000000000002f00000002e000000bc002c00000002f000a4000000002a00000000000000000000002eb40000000000a00000000000bab000029000a8000000002e000000000000000000b80000b40000ac000000000000002ab8000002d02e000000b8002e00000000002cb40000000000000000a8000002d000000000b0000000000000000000000000000000002c000000000028b6b00000000002d000b00000000000000000b40000ac0000000000000000000000000000b0000002b02a000000000000000000000000a40000000028000000a8002c00000000000002b00000002c029000000000000000ac000000000000000000000002b000000000000000000000ac0000000000000000000000029000000000ac0000000000000000a00000ac000000000000002a000000000000000000000028029000000000000000000000000000000000a40000a8000000000000002a000000000000a80000000000000000000000a40000000000000000000000029000000000000000000000000000000028000000029000000000000000000000a00000029000000000a40000029028a40000000000000000000000000000000000000000000000000000000000000000a00000000000000028000000000000000000000000000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def table : Nat := 0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def u : Nat := 0xb4b1aba9a8a6a89a9ba59f9499919a918080808080808080808080808080808080808080808080919a9199949fa59b9aa8a6a8a9abb1b4b4b1aba9a8a7a79b9ca49f9498929b918080808080808080808080808080808080808080808080919b9298949fa49c9ba7a7a8a9abb1b4b4b1aba9a8a6a79a9ca39f9399929a918080808080808080808080808080808080808080808080919a9299939fa39c9aa7a6a8a9abb1b4b4b1aba8a9a6a89a9da39e9399929a918080808080808080808080808080808080808080808080919a9299939ea39d9aa8a6a9a8abb1b4b4b1aba9a8a6a89b9da39f949a929a918080808080808080808080808080808080808080808080919a929a949fa39d9ba8a6a8a9abb1b4b4b1aba8a8a6a89b9ba49e9499929b908080808080808080808080808080808080808080808080909b9299949ea49b9ba8a6a8a8abb1b4b4b1aba9a8a6a89a9ba49e9499919b918080808080808080808080808080808080808080808080919b9199949ea49b9aa8a6a8a9abb1b4b4b1aba8a8a6a89b9ba39e9398909a918080808080808080808080808080808080808080808080919a9098939ea39b9ba8a6a8a8abb1b4b4b1aba9a8a6a79a9ba39e9399919a918080808080808080808080808080808080808080808080919a9199939ea39b9aa7a6a8a9abb1b4b4b1aba9a8a6a79a9aa29e9398919a908080808080808080808080808080808080808080808080909a9198939ea29a9aa7a6a8a9abb1b4b4b1aba9a8a6a79a9aa39e9398919a918080808080808080808080808080808080808080808080919a9198939ea39a9aa7a6a8a9abb1b4b4b1aba9a9a6a7999aa29d9397909a918080808080808080808080808080808080808080808080919a9097939da29a99a7a6a9a9abb1b4b4b1aba9a8a6a89a9ba29e9397919a908080808080808080808080808080808080808080808080909a9197939ea29b9aa8a6a8a9abb1b4b4b1aba9a9a7a79a9aa29e9398919990808080808080808080808080808080808080808080808090999198939ea29a9aa7a7a9a9abb1b4b4b1aba9a8a7a89b9ca59e9499929b918080808080808080808080808080808080808080808080919b9299949ea59c9ba8a7a8a9abb1b4b4b1aba8a8a6a79a9aa39e9398929a908080808080808080808080808080808080808080808080909a9298939ea39a9aa7a6a8a8abb1b4b4b1aba9a8a6a8999ba39e9399919a918080808080808080808080808080808080808080808080919a9199939ea39b99a8a6a8a9abb1b4b4b1aba8a8a6a79a9ba39e9397909990808080808080808080808080808080808080808080808090999097939ea39b9aa7a6a8a8abb1b4b4b1aba9a8a6a7999ba29e9498919a918080808080808080808080808080808080808080808080919a9198949ea29b99a7a6a8a9abb1b4b4b1aba9a8a6a79a9ba39e9398909b908080808080808080808080808080808080808080808080909b9098939ea39b9aa7a6a8a9abb1b4b4b1aba9a9a7a8999ba39e9498919a8f80808080808080808080808080808080808080808080808f9a9198949ea39b99a8a7a9a9abb1b4b4b1aba9a9a7a8999ca39f9399919a918080808080808080808080808080808080808080808080919a9199939fa39c99a8a7a9a9abb1b4b4b1aba8a8a6a89a9ca59e9398919b918080808080808080808080808080808080808080808080919b9198939ea59c9aa8a6a8a8abb1b4b4b1aba9a8a7a79a9ba29e9398919a908080808080808080808080808080808080808080808080909a9198939ea29b9aa7a7a8a9abb1b4b4b1aba9a8a7a79a9ca49e9398919a918080808080808080808080808080808080808080808080919a9198939ea49c9aa7a7a8a9abb1b4b4b1aba9a8a6a89a9ca39e9498929991808080808080808080808080808080808080808080808091999298949ea39c9aa8a6a8a9abb1b4b4b1aca9a9a7a89b9aa59e9398919b918080808080808080808080808080808080808080808080919b9198939ea59a9ba8a7a9a9acb1b480808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080b4b1aca9a9a7a89b9aa59e9398919b918080808080808080808080808080808080808080808080919b9198939ea59a9ba8a7a9a9acb1b4b4b1aba9a8a6a89a9ca39e9498929991808080808080808080808080808080808080808080808091999298949ea39c9aa8a6a8a9abb1b4b4b1aba9a8a7a79a9ca49e9398919a918080808080808080808080808080808080808080808080919a9198939ea49c9aa7a7a8a9abb1b4b4b1aba9a8a7a79a9ba29e9398919a908080808080808080808080808080808080808080808080909a9198939ea29b9aa7a7a8a9abb1b4b4b1aba8a8a6a89a9ca59e9398919b918080808080808080808080808080808080808080808080919b9198939ea59c9aa8a6a8a8abb1b4b4b1aba9a9a7a8999ca39f9399919a918080808080808080808080808080808080808080808080919a9199939fa39c99a8a7a9a9abb1b4b4b1aba9a9a7a8999ba39e9498919a8f80808080808080808080808080808080808080808080808f9a9198949ea39b99a8a7a9a9abb1b4b4b1aba9a8a6a79a9ba39e9398909b908080808080808080808080808080808080808080808080909b9098939ea39b9aa7a6a8a9abb1b4b4b1aba9a8a6a7999ba29e9498919a918080808080808080808080808080808080808080808080919a9198949ea29b99a7a6a8a9abb1b4b4b1aba8a8a6a79a9ba39e9397909990808080808080808080808080808080808080808080808090999097939ea39b9aa7a6a8a8abb1b4b4b1aba9a8a6a8999ba39e9399919a918080808080808080808080808080808080808080808080919a9199939ea39b99a8a6a8a9abb1b4b4b1aba8a8a6a79a9aa39e9398929a908080808080808080808080808080808080808080808080909a9298939ea39a9aa7a6a8a8abb1b4b4b1aba9a8a7a89b9ca59e9499929b918080808080808080808080808080808080808080808080919b9299949ea59c9ba8a7a8a9abb1b4b4b1aba9a9a7a79a9aa29e9398919990808080808080808080808080808080808080808080808090999198939ea29a9aa7a7a9a9abb1b4b4b1aba9a8a6a89a9ba29e9397919a908080808080808080808080808080808080808080808080909a9197939ea29b9aa8a6a8a9abb1b4b4b1aba9a9a6a7999aa29d9397909a918080808080808080808080808080808080808080808080919a9097939da29a99a7a6a9a9abb1b4b4b1aba9a8a6a79a9aa39e9398919a918080808080808080808080808080808080808080808080919a9198939ea39a9aa7a6a8a9abb1b4b4b1aba9a8a6a79a9aa29e9398919a908080808080808080808080808080808080808080808080909a9198939ea29a9aa7a6a8a9abb1b4b4b1aba9a8a6a79a9ba39e9399919a918080808080808080808080808080808080808080808080919a9199939ea39b9aa7a6a8a9abb1b4b4b1aba8a8a6a89b9ba39e9398909a918080808080808080808080808080808080808080808080919a9098939ea39b9ba8a6a8a8abb1b4b4b1aba9a8a6a89a9ba49e9499919b918080808080808080808080808080808080808080808080919b9199949ea49b9aa8a6a8a9abb1b4b4b1aba8a8a6a89b9ba49e9499929b908080808080808080808080808080808080808080808080909b9299949ea49b9ba8a6a8a8abb1b4b4b1aba9a8a6a89b9da39f949a929a918080808080808080808080808080808080808080808080919a929a949fa39d9ba8a6a8a9abb1b4b4b1aba8a9a6a89a9da39e9399929a918080808080808080808080808080808080808080808080919a9299939ea39d9aa8a6a9a8abb1b4b4b1aba9a8a6a79a9ca39f9399929a918080808080808080808080808080808080808080808080919a9299939fa39c9aa7a6a8a9abb1b4b4b1aba9a8a7a79b9ca49f9498929b918080808080808080808080808080808080808080808080919b9298949fa49c9ba7a7a8a9abb1b4b4b1aba9a8a6a89a9ba59f9499919a918080808080808080808080808080808080808080808080919a9199949fa59b9aa8a6a8a9abb1b4
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def v : Nat := 0x807e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e807d807e7f808080808080808080808080808080808080807f80807f807f80807f808080808080808080808080808080808080807f7e807d7e7e807e80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807e807e7e7e7e7e807f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f807e7e7e7e7e7e7e808080808080808080808080808080808080808080807f807f808080808080808080808080808080808080808080807e7e7e7e7e7d7e7f8080808080808080808080808080808080807f80807f8080807f80807f8080808080808080808080808080808080807f7e7d7e7d7e7e7f808080808080808080808080808080808080808080807f807f808080808080808080808080808080808080808080807f7e7e7d7e7e7f7e8080808080808080808080808080808080808080807f8080807f8080808080808080808080808080808080808080807e7f7e7e7e7f7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7f7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7e7e7e8080808080808080808080808080808080808080807f7f807f7f8080808080808080808080808080808080808080807e7e7e7e7e7e7e7f80808080808080808080808080808080808080807f807f807f807f80808080808080808080808080808080808080807f7e7e7e7c7d7d7e7e7f80808080808080808080808080808080807f807f7f807f7f807f80808080808080808080808080808080807f7e7e7d7d7c7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7d7e7e7e7f8080808080808080808080808080808080808080807f807f8080808080808080808080808080808080808080807f7e7e7e7d7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7e7e7e7e80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7e7e7e7e7e808080808080808080808080808080808080808080807f807f808080808080808080808080808080808080808080807e7e7e7e7e7e7e7f808080808080808080808080808080808080807f80807f807f80807f808080808080808080808080808080808080807f7e7e7e7d7e7d7e7f808080808080808080808080808080808080807f807f807f807f808080808080808080808080808080808080807f7e7d7e7d7c7d7e7d7f80808080808080808080808080808080808080807f8080807f80808080808080808080808080808080808080807f7d7e7d7c7e7e7e7f808080808080808080808080808080808080808080807f807f808080808080808080808080808080808080808080807f7e7e7e7d7d7e7e7f8080808080808080808080808080808080808080807f807f8080808080808080808080808080808080808080807f7e7e7d7d7e7e7e7e7e8080808080808080808080808080808080808080807f807f8080808080808080808080808080808080808080807e7e7e7e7e7c7e7e7f7f80808080808080808080808080807f8080807f7f7f8080807f7f7f8080807f80808080808080808080808080807f7f7e7e7c808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807c7e7e7f7f80808080808080808080808080807f8080807f7f7f8080807f7f7f8080807f80808080808080808080808080807f7f7e7e7c7e7e7e7e7e8080808080808080808080808080808080808080807f807f8080808080808080808080808080808080808080807e7e7e7e7e7d7d7e7e7f8080808080808080808080808080808080808080807f807f8080808080808080808080808080808080808080807f7e7e7d7d7e7e7e7f808080808080808080808080808080808080808080807f807f808080808080808080808080808080808080808080807f7e7e7e7c7d7e7d7f80808080808080808080808080808080808080807f8080807f80808080808080808080808080808080808080807f7d7e7d7c7d7e7d7e7f808080808080808080808080808080808080807f807f807f807f808080808080808080808080808080808080807f7e7d7e7d7e7e7e7f808080808080808080808080808080808080807f80807f807f80807f808080808080808080808080808080808080807f7e7e7e7e7e7e7e808080808080808080808080808080808080808080807f807f808080808080808080808080808080808080808080807e7e7e7e7e7e7e7e80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807e7e7e7e7e7e7e7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7e7d7e7e7e7f8080808080808080808080808080808080808080807f807f8080808080808080808080808080808080808080807f7e7e7e7d7d7d7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7d7d7c7d7d7e7e7f80808080808080808080808080808080807f807f7f807f7f807f80808080808080808080808080808080807f7e7e7d7d7c7e7e7e7f80808080808080808080808080808080808080807f807f807f807f80808080808080808080808080808080808080807f7e7e7e7e7e7e7e8080808080808080808080808080808080808080807f7f807f7f8080808080808080808080808080808080808080807e7e7e7e7e7f7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7f7e7e7e7e7f7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7e7e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e7e7e7f7e7e7f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7e7e7f7e7e7e7f7e8080808080808080808080808080808080808080807f8080807f8080808080808080808080808080808080808080807e7f7e7e7d7e7e7f808080808080808080808080808080808080808080807f807f808080808080808080808080808080808080808080807f7e7e7d7e7d7e7f8080808080808080808080808080808080807f80807f8080807f80807f8080808080808080808080808080808080807f7e7d7e7e7e7e7e808080808080808080808080808080808080808080807f807f808080808080808080808080808080808080808080807e7e7e7e7e7e7e807f8080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f807e7e7e7e7e807e80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807e807e7e7d807e7f808080808080808080808080808080808080807f80807f807f80807f808080808080808080808080808080808080807f7e807d807e7f7f80808080808080808080808080808080808080808080808080808080808080808080808080808080808080808080807f7f7e80
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
def good (a : Nat) := (2*a==55-1) || H2PoolDual.rowBound 55 a table m u v
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked0 : every 4 (fun k => good (0+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked4 : every 4 (fun k => good (4+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked8 : every 4 (fun k => good (8+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked12 : every 4 (fun k => good (12+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked16 : every 4 (fun k => good (16+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked20 : every 4 (fun k => good (20+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked24 : every 4 (fun k => good (24+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked28 : every 4 (fun k => good (28+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked32 : every 4 (fun k => good (32+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked36 : every 4 (fun k => good (36+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked40 : every 4 (fun k => good (40+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked44 : every 4 (fun k => good (44+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked48 : every 4 (fun k => good (48+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem checked52 : every 3 (fun k => good (52+k))=true := by decide +kernel
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem all_rows (a : Fin 55) : good a.val=true := by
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
  by_cases h52 : a.val < 55
  · have step := List.all_eq_true.mp checked52 (a.val-52) (List.mem_range.mpr (by omega))
    simpa only [show 52+(a.val-52)=a.val by omega] using step
  exact False.elim (by have := a.isLt; omega)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem trials (p : Equiv.Perm (Fin 55)) (turn : Fin.revPerm*p*Fin.revPerm=p) :
    ∃ x : Fin 55, ∃ s : Finset (Fin 55), (∀ y∈s, H2LongRows.legal x y) ∧
      3*s.card < ∑ y∈s,(OMAHalfTurnPrice.colors (p*Equiv.swap x y) \ OMAHalfTurnPrice.colors p).card := by
  exact H2PoolReplay.trials (n:=55) (by decide) 39 (by decide) 443 m owners table u v
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (fun a ha => by have step := all_rows a; simpa [good,ha] using step)
    (at_allowed (n:=55) (f:=fun a => H2PoolDual.surplus 55 a 443 u v) (by decide +kernel)) p turn
end H2Pooled55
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

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro n par lo hi σ turn
  obtain ⟨t, ht⟩ := par
  interval_cases n
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled49.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled51.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2MidUnion53.trials σ turn)
  · omega
  · exact H2SwapTailCore.of_average σ (H2Pooled55.trials σ turn)
