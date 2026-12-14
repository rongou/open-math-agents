import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @mathceo
noncomputable section
namespace H2RadixCount
open Finset

/-- Place the exponents in S in separate radix lanes of s bits. -/
def pack (s : ℕ) (S : Finset ℕ) := ∑ d ∈ S, 2^(s*d)

/-- Since every radix power equals one modulo radix minus one, a bounded
finite cardinality is recovered by a single remainder. -/
theorem pack_mod (s : ℕ) (S : Finset ℕ) (base : 1<2^s) (few : S.card<2^s-1) :
    pack s S % (2^s-1)=S.card := by
  let q := 2^s-1
  have unit : Nat.ModEq q (2^s) 1 := by
    change 2^s%q=1%q
    have eq : 2^s=q+1 := by dsimp [q]; omega
    conv_lhs => rw [eq]
    simp
  have modulus (T : Finset ℕ) : Nat.ModEq q (pack s T) T.card := by
    induction T using Finset.induction_on with
    | empty => simp [pack,Nat.ModEq]
    | @insert a T ha ih =>
      rw [pack,sum_insert ha,card_insert_of_notMem ha,pow_mul, Nat.add_comm T.card]
      have one : Nat.ModEq q ((2^s)^a) 1 := by simpa using unit.pow a
      exact one.add ih
  have done : pack s S%q=S.card%q := modulus S
  exact done.trans (Nat.mod_eq_of_lt few)

private theorem pack_bounded (s : ℕ) (sp : 0< s) (k : ℕ) :
    ∀ (S : Finset ℕ), (∀ d∈S, d< k) →
    pack s S<2^(s*k) ∧
      ∀ i : ℕ, (pack s S).testBit i=true ↔ ∃ d∈S, s*d=i := by
  induction k with
  | zero =>
    intro S h
    have E : S=∅ := eq_empty_iff_forall_notMem.mpr (fun d hd => by have := h d hd; omega)
    simp [E,pack]
  | succ k ih =>
    intro S h
    have grow : s*k+1≤ s*(k+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have bound := Nat.pow_le_pow_right (by decide : 0<2) grow
    by_cases has : k∈S
    · let T := S.erase k
      have small : ∀ d∈T, d< k := by
        intro d hd
        obtain ⟨ne,old⟩ := mem_erase.mp hd
        have := h d old
        omega
      obtain ⟨below,bits⟩ := ih T small
      have eq : pack s S=pack s T+2^(s*k) := by
        have e : insert k T=S := insert_erase has
        conv_lhs => rw [← e,pack,sum_insert (notMem_erase _ _),Nat.add_comm]
        rfl
      refine ⟨?_,?_⟩
      · rw [eq]
        rw [pow_succ] at bound
        omega
      · intro i
        rw [eq,← Nat.or_two_pow_eq_add_of_lt below,Nat.testBit_or,Bool.or_eq_true,
          Nat.testBit_two_pow,bits,decide_eq_true_eq]
        constructor
        · rintro (⟨d,hd,e⟩|e)
          · exact ⟨d,(mem_erase.mp hd).2,e⟩
          · exact ⟨k,has,e⟩
        · rintro ⟨d,hd,e⟩
          by_cases same : d=k
          · exact Or.inr (same ▸ e)
          · exact Or.inl ⟨d,mem_erase.mpr ⟨same,hd⟩,e⟩
    · obtain ⟨lo,bits⟩ := ih S (fun d hd => by
        have := h d hd
        have ne : d≠k := by rintro rfl; exact has hd
        omega)
      exact ⟨lo.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega)),bits⟩

theorem pack_bits (s : ℕ) (sp : 0< s) (S : Finset ℕ) (i : ℕ) :
    (pack s S).testBit i=true ↔ ∃ d∈S, s*d=i := by
  exact (pack_bounded s sp (S.sup id+1) S (fun d hd =>
    Nat.lt_succ_of_le (le_sup (f := id) hd))).2 i

/-- An arbitrary independently computed integer with exactly these
occupied bit positions has the same single-remainder cardinality. -/
theorem read_count {s m : ℕ} (sp : 0< s) (S : Finset ℕ)
    (support : ∀ i, m.testBit i=true ↔ ∃ d∈S, s*d=i) (few : S.card<2^s-1) :
    m%(2^s-1)=S.card := by
  have eq : m=pack s S := Nat.eq_of_testBit_eq (fun i => Bool.eq_iff_iff.mpr
    ((support i).trans (pack_bits s sp S i).symm))
  exact eq ▸ pack_mod s S (by omega) few

end H2RadixCount
end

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
namespace H2RadixRows
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay H2RadixCount

def scaledStep (s : ℕ) (v : State) (a : ℕ) : State :=
  let atBit := s*(a*a)
  let sq := v.squares ||| (1 <<< atBit)
  let row := sq <<< atBit
  ⟨sq,v.reached ||| row,v.collisions ||| (v.reached &&& row)⟩

def scaled (s : ℕ) : ℕ → State
  | 0 => ⟨0,0,0⟩
  | k+1 => scaledStep s (scaled s k) (k+1)

private abbrev Represents (s x y : ℕ) := ∀ d, x.testBit (s*d)=y.testBit d

private theorem rep_or {s X x Y y : ℕ} (a : Represents s X x) (b : Represents s Y y) :
    Represents s (X ||| Y) (x ||| y) := by intro d; simp only [Nat.testBit_or,a,b]

private theorem rep_and {s X x Y y : ℕ} (a : Represents s X x) (b : Represents s Y y) :
    Represents s (X &&& Y) (x &&& y) := by intro d; simp only [Nat.testBit_and,a,b]

private theorem rep_one {s : ℕ} (sp : 0< s) (k : ℕ) :
    Represents s (1 <<< (s*k)) (1 <<< k) := by
  intro d
  simp [Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.ne_of_gt sp]

private theorem rep_shift {s X x : ℕ} (sp : 0< s) (a : Represents s X x) (k : ℕ) :
    Represents s (X <<< (s*k)) (x <<< k) := by
  intro d
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,← Nat.mul_sub]
  simp only [Nat.mul_le_mul_left_iff sp,a]

theorem represents {s : ℕ} (sp : 0< s) (k : ℕ) :
    Represents s (scaled s k).squares (scan k).squares ∧
    Represents s (scaled s k).reached (scan k).reached ∧
    Represents s (scaled s k).collisions (scan k).collisions := by
  induction k with
  | zero => exact ⟨fun _ => by simp [scaled,scan],fun _ => by simp [scaled,scan],
      fun _ => by simp [scaled,scan]⟩
  | succ k ih =>
    have sq := rep_or ih.1 (rep_one sp ((k+1)*(k+1)))
    have row := rep_shift sp sq ((k+1)*(k+1))
    exact ⟨sq,rep_or ih.2.1 row,rep_or ih.2.2 (rep_and ih.2.1 row)⟩

private theorem square_support (s k i : ℕ) :
    (scaled s k).squares.testBit i=true ↔ ∃ b : ℕ, 0< b ∧ b≤ k ∧ s*b^2=i := by
  induction k with
  | zero => simp [scaled]
  | succ k ih =>
    simp only [scaled,scaledStep,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨b,bp,bk,eq⟩ | eq)
      · exact ⟨b,bp,by omega,eq⟩
      · exact ⟨k+1,by omega,le_rfl,by simpa [pow_two] using eq⟩
    · rintro ⟨b,bp,bk,eq⟩
      by_cases h : b=k+1
      · exact Or.inr (by simpa [h,pow_two] using eq)
      · exact Or.inl ⟨b,bp,by omega,eq⟩

def legs (s M g : ℕ) : Finset ℕ :=
  (range g).filter fun b => 0< b ∧ M.testBit (s*(g^2+b^2))=false

def cleared (Q M offset : ℕ) : ℕ := Q ^^^ (Q &&& (M >>> offset))

private theorem cleared_bit (Q M off i : ℕ) :
    (cleared Q M off).testBit i=(Q.testBit i && !(M.testBit (off+i))) := by
  rw [cleared,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
  cases Q.testBit i <;> cases M.testBit (off+i) <;> rfl

/-- The low radix lanes give the number of protected short legs through
column depth k using only a bit cut and a remainder. -/
def readPrefix (s Q M g k : ℕ) : ℕ :=
  let u := min k (g-1)
  let low := cleared Q M (s*g^2) % (1 <<< (s*(u^2+1)))
  low % ((1 <<< s)-1)

theorem cut_support {s K g k M : ℕ} (sp : 0< s) (gk : g≤ K+1) (i : ℕ) :
    (cleared (scaled s K).squares M (s*g^2) % 2^(s*((min k (g-1))^2+1))).testBit i=true ↔
    ∃ d∈((legs s M g).filter (fun b => b≤ k)).image (fun b => b^2), s*d=i := by
  let u := min k (g-1)
  rw [Nat.testBit_mod_two_pow,cleared_bit]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',square_support]
  constructor
  · rintro ⟨window,⟨b,bp,bK,eq⟩,no⟩
    subst i
    have bsmall : b^2< u^2+1 := (Nat.mul_lt_mul_left sp).mp window
    have bu : b≤ u := by nlinarith only [bsmall, Nat.zero_le b, Nat.zero_le u]
    have bg : b< g := by have := bu.trans (min_le_right k (g-1)); omega
    have clean : M.testBit (s*(g^2+b^2))=false := by simpa only [Nat.mul_add] using no
    exact ⟨b^2,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr bg,bp,clean⟩,bu.trans (min_le_left _ _)⟩,rfl⟩,rfl⟩
  · rintro ⟨_,hd,rfl⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    obtain ⟨good,bk⟩ := mem_filter.mp hb
    obtain ⟨bg,positive,clean⟩ := mem_filter.mp good
    have bsmall := mem_range.mp bg
    have bound : b≤ u := le_min bk (by omega)
    have w : b^2< u^2+1 := Nat.lt_succ_of_le (Nat.pow_le_pow_left bound 2)
    exact ⟨Nat.mul_lt_mul_of_pos_left w sp,⟨b,positive,by omega,rfl⟩,
      by simpa only [← Nat.mul_add] using clean⟩

theorem prefix_card {s K g k M : ℕ} (sp : 0< s) (gk : g≤ K+1) (few : g<2^s-1) :
    readPrefix s (scaled s K).squares M g k =
      ((legs s M g).filter (fun b => b≤ k)).card := by
  let B := (legs s M g).filter (fun b => b≤ k)
  let S := B.image (fun b => b^2)
  have card : S.card=B.card := card_image_of_injective _ (fun a b e => by
    change a^2=b^2 at e; nlinarith only [e,Nat.zero_le a,Nat.zero_le b])
  have small : S.card<2^s-1 := by
    rw [card]
    have sub : B ⊆ range g := (filter_subset _ _).trans (filter_subset _ _)
    exact (card_le_card sub).trans_lt (by simpa using few : (range g).card<2^s-1)
  change _=B.card
  rw [← card]
  unfold readPrefix
  simp only [Nat.one_shiftLeft]
  exact read_count sp S (cut_support sp gk) small

/-- One row uses the smaller of both prefix counts throughout each block
of columns. A zero floor requires no arithmetic for that row. -/
def rowUsing (X Y h : ℕ) (read : ℕ → ℕ → ℕ) (g f : ℕ) : Bool :=
  if f=0 then true else (List.range ((X-1)/h+1)).all fun j =>
    let old := 2*((Y-g+1)/2)
    decide (f≤((read g (j*h)-old) + (read g (X-(j+1)*h)-old))-3)

def checkUsing (X Y h : ℕ) (read : ℕ → ℕ → ℕ) (floor : ℕ → ℕ) : Bool :=
  (List.range X).all (fun g => rowUsing X Y h read g (floor g)) &&
    decide (3*Y < ((List.range X).map floor).sum)

def check (X Y h s Q M : ℕ) (floor : ℕ → ℕ) : Bool :=
  checkUsing X Y h (readPrefix s Q M) floor

private theorem range_sum (f : ℕ → ℕ) (X : ℕ) :
    ((List.range X).map f).sum = ∑ g ∈ range X, f g := by
  induction X with
  | zero => simp
  | succ X ih => simp [List.range_succ,sum_range_succ,ih]

theorem replay_using {X Y n h s M K : ℕ} [NeZero n]
    (start : 3< X) (lo : X≤ n) (hi : n≤ Y) (cap : Y-1≤ K)
    (sp : 0< s) (hp : 0< h) (collisions : (scaled s K).collisions=M)
    (read : ℕ → ℕ → ℕ) (rank : ∀ g< X, ∀ k, read g k=((legs s M g).filter (fun b => b≤ k)).card)
    (floor : ℕ → ℕ) (checked : checkUsing X Y h read floor=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ S : Finset (Fin n), (∀ y ∈ S, legal x y) ∧
      3*S.card < ∑ y ∈ S, (colors (p * Equiv.swap x y) \ colors p).card := by
  simp only [checkUsing,Bool.and_eq_true] at checked
  apply H2IntervalCertificate.interval start lo hi (range X) (legs s M) floor
    (fun _ hg => mem_range.mp hg) _ _ _ _ p turn
  · intro g _ b hb
    exact ⟨(mem_filter.mp hb).2.1,mem_range.mp (mem_filter.mp hb).1⟩
  · intro g hg b hb a c ap ay cp cy eq
    obtain ⟨bg,bp,clean⟩ := mem_filter.mp hb
    have gy := mem_range.mp hg
    have repr := (represents sp K).2.2 (g^2+b^2)
    rw [collisions] at repr
    exact clean_unique bp (mem_range.mp bg) (Y := K+1) (by omega)
      ap (by omega) cp (by omega) eq (repr.symm.trans clean)
  · intro g hg k hk
    have gx := mem_range.mp hg
    have row := List.all_eq_true.mp checked.1 g (List.mem_range.mpr gx)
    by_cases zero : floor g=0
    · simp [zero]
    simp only [rowUsing,if_neg zero] at row
    let j := k/h
    have jle : j≤(X-1)/h := Nat.div_le_div_right (by omega : k≤ X-1)
    have proof := List.all_eq_true.mp row j (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq,rank g gx] at proof
    have le1 : j*h≤ k := Nat.div_mul_le_self _ _
    have modh := Nat.mod_lt k hp
    have kd : k%h+j*h=k := by simpa [j,Nat.mul_comm] using Nat.mod_add_div k h
    have le2 : X-(j+1)*h≤ X-1-k := by rw [Nat.add_mul,one_mul]; omega
    have mono {a b : ℕ} (z : a≤ b) :
        ((legs s M g).filter (fun i => i≤ a)).card ≤
          ((legs s M g).filter (fun i => i≤ b)).card := by
      exact card_le_card (fun i hi => mem_filter.mpr
        ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans z⟩)
    exact proof.trans (Nat.sub_le_sub_right (Nat.add_le_add (Nat.sub_le_sub_right (mono le1) _)
      (Nat.sub_le_sub_right (mono le2) _)) _)
  · have e := of_decide_eq_true checked.2
    simpa [range_sum] using e

theorem replay {X Y n h s Q M K : ℕ} [NeZero n]
    (start : 3< X) (lo : X≤ n) (hi : n≤ Y) (cap : Y-1≤ K)
    (sp : 0< s) (base : X<2^s-1) (hp : 0< h)
    (squares : (scaled s K).squares=Q) (collisions : (scaled s K).collisions=M)
    (floor : ℕ → ℕ) (checked : check X Y h s Q M floor=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ S : Finset (Fin n), (∀ y ∈ S, legal x y) ∧
      3*S.card < ∑ y ∈ S, (colors (p * Equiv.swap x y) \ colors p).card := by
  apply replay_using start lo hi cap sp hp collisions (readPrefix s Q M) _ floor checked p turn
  intro g gx k
  rw [← squares]
  exact prefix_card sp (by omega) (by omega)

end H2RadixRows
end

noncomputable section
namespace H2SquareResidues
open Finset H2RadixCount

/-- The repeating low-bit mask, represented as a geometric series. -/
def pattern (L : ℕ) : ℕ := ((1 <<< (16*L))-1)/65535

private theorem pattern_eq (L : ℕ) : pattern L=pack 16 (range L) := by
  have mul (k : ℕ) : pack 16 (range k)*65535=2^(16*k)-1 := by
    induction k with
    | zero => simp [pack]
    | succ k ih =>
      have step : pack 16 (range (k+1))=pack 16 (range k)+2^(16*k) := by
        simp [pack,sum_range_succ]
      rw [step,Nat.add_mul,ih,show 16*(k+1)=16*k+16 by omega,pow_add]
      have pos : 0<2^(16*k) := Nat.two_pow_pos _
      norm_num
      omega
  rw [pattern,Nat.one_shiftLeft,←mul L,Nat.mul_div_cancel _ (by decide)]

def classWord (A L r : ℕ) := (A >>> r) &&& pattern L

theorem class_count_fiber {A L : ℕ} (S : Finset ℕ) (r : ℕ) (hr : r<16)
    (bits : ∀ i, A.testBit i=true ↔ i∈S) (bound : ∀ i∈S, i<16*L)
    (few : (S.filter fun i => i%16=r).card<65535) :
    classWord A L r%65535=(S.filter fun i => i%16=r).card := by
  let C := S.filter fun i => i%16=r
  let D := C.image (fun i => i/16)
  have card : D.card=C.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    have aa : a%16=r := (mem_filter.mp ha).2
    have bb : b%16=r := (mem_filter.mp hb).2
    change a/16=b/16 at eq
    omega
  change _=C.card
  rw [←card]
  have cap : D.card < 2^16-1 := by
    rw [card]
    exact few
  apply read_count (s := 16) (by decide) D _ cap
  intro i
  rw [classWord,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,pattern_eq,
    pack_bits 16 (by decide),bits]
  constructor
  · rintro ⟨hit,⟨j,hj,e⟩⟩
    refine ⟨(r+i)/16,mem_image.mpr ⟨r+i,mem_filter.mpr ⟨hit,by omega⟩,rfl⟩,by omega⟩
  · rintro ⟨j,hj,eq⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    obtain ⟨ins,modulus⟩ := mem_filter.mp hd
    have small := bound d ins
    have e : r+i=d := by omega
    exact ⟨e ▸ ins,⟨d/16,mem_range.mpr (by omega),eq⟩⟩

theorem class_count {A L : ℕ} (S : Finset ℕ) (r : ℕ) (hr : r<16)
    (bits : ∀ i, A.testBit i=true ↔ i∈S) (bound : ∀ i∈S, i<16*L) (few : S.card<65535) :
    classWord A L r%65535=(S.filter fun i => i%16=r).card :=
  class_count_fiber S r hr bits bound ((card_le_card (filter_subset _ _)).trans_lt few)

theorem square_residue (b : ℕ) :
    b^2%16=0 ∨ b^2%16=1 ∨ b^2%16=4 ∨ b^2%16=9 := by
  have table : ∀ t : Fin 16, t.val*t.val%16=0 ∨ t.val*t.val%16=1 ∨
      t.val*t.val%16=4 ∨ t.val*t.val%16=9 := by decide +kernel
  rw [pow_two,Nat.mul_mod]
  exact table ⟨b%16,Nat.mod_lt _ (by decide)⟩

private theorem partition (S : Finset ℕ)
    (cover : ∀ i∈S, i%16=0 ∨ i%16=1 ∨ i%16=4 ∨ i%16=9) :
    (S.filter (fun i => i%16=0)).card + (S.filter (fun i => i%16=1)).card +
    (S.filter (fun i => i%16=4)).card + (S.filter (fun i => i%16=9)).card=S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have tail := ih (fun i hi => cover i (mem_insert_of_mem hi))
    have notin (r : ℕ) : a∉S.filter (fun i => i%16=r) := fun e => ha (mem_filter.mp e).1
    rcases cover a (mem_insert_self _ _) with h|h|h|h <;>
      simp [filter_insert,h,ha,notin] <;> omega

def four (A L : ℕ) : ℕ :=
  classWord A L 0%65535 + classWord A L 1%65535 +
  classWord A L 4%65535 + classWord A L 9%65535

theorem four_count {A L : ℕ} (S : Finset ℕ) (bits : ∀ i, A.testBit i=true ↔ i∈S)
    (bound : ∀ i∈S, i<16*L) (few : S.card<65535)
    (sq : ∀ i∈S, ∃ b : ℕ, b^2=i) : four A L=S.card := by
  unfold four
  rw [class_count S 0 (by decide) bits bound few,class_count S 1 (by decide) bits bound few,
    class_count S 4 (by decide) bits bound few,class_count S 9 (by decide) bits bound few]
  apply partition
  intro i hi
  obtain ⟨b,rfl⟩ := sq i hi
  exact square_residue b

end H2SquareResidues
end

noncomputable section
namespace H2SquareInterval
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay H2RadixRows H2SquareResidues

private theorem scaled_one (K : ℕ) : scaled 1 K=scan K := by
  induction K with
  | zero => rfl
  | succ K ih => simp [scaled,scaledStep,scan,step,ih]

/-- Four residues suffice because every occupied position is a square.
P is the periodic mask with bit positions divisible by sixteen. -/
def read (Q M P g k : ℕ) : ℕ :=
  let u := min k (g-1)
  let a := cleared Q M (g^2) % (1 <<< (u^2+1))
  (a &&& P)%65535 + ((a >>> 1) &&& P)%65535 +
    ((a >>> 4) &&& P)%65535 + ((a >>> 9) &&& P)%65535

theorem read_card {K L g M k : ℕ} (gk : g≤ K+1) (bound : K^2<16*L) (few : g<65535) :
    read (scan K).squares M (pattern L) g k = ((legs 1 M g).filter (fun b => b≤ k)).card := by
  let B := (legs 1 M g).filter (fun b => b≤ k)
  let S := B.image (fun b => b^2)
  let a := cleared (scan K).squares M (g^2) % (1 <<< ((min k (g-1))^2+1))
  have card : S.card=B.card := card_image_of_injective _ (fun a b e => by
    change a^2=b^2 at e; nlinarith only [e,Nat.zero_le a,Nat.zero_le b])
  have low : S.card<65535 := by
    rw [card]
    have sub : B ⊆ range g := (filter_subset _ _).trans (filter_subset _ _)
    exact (card_le_card sub).trans_lt (by simpa using few : (range g).card<65535)
  have supp (i : ℕ) : a.testBit i=true ↔ i∈S := by
    have e := cut_support (s:=1) (M:=M) (k:=k) (by decide) gk i
    simpa only [a,S,B,scaled_one,Nat.one_mul,Nat.one_shiftLeft,exists_eq_right] using e
  have radius (d : ℕ) (hd : d∈S) : d<16*L := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    have bg := mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1
    exact (Nat.pow_le_pow_left (by omega : b≤ K) 2).trans_lt bound
  have sq (d : ℕ) (hd : d∈S) : ∃ b : ℕ, b^2=d := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hd
    exact ⟨b,rfl⟩
  have h := (four_count S supp radius low sq).trans card
  simpa only [four,classWord,Nat.shiftRight_zero,a,B,read] using h

def check (X Y h Q M P : ℕ) (floor : ℕ→ℕ) : Bool :=
  checkUsing X Y h (read Q M P) floor

theorem replay {X Y n h Q M P K L : ℕ} [NeZero n]
    (start : 3< X) (lo : X≤ n) (hi : n≤ Y) (cap : Y-1≤ K) (small : X≤65535)
    (hp : 0< h) (bound : K^2<16*L) (period : pattern L=P)
    (squares : (scan K).squares=Q) (collisions : (scan K).collisions=M)
    (floor : ℕ→ℕ) (checked : check X Y h Q M P floor=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ S : Finset (Fin n), (∀ y ∈ S, legal x y) ∧
      3*S.card < ∑ y ∈ S, (colors (p * Equiv.swap x y) \ colors p).card := by
  apply replay_using start lo hi cap (s:=1) (by decide) hp (by simpa [scaled_one] using collisions)
    (read Q M P) _ floor checked p turn
  intro g gx k
  rw [← squares,← period]
  exact read_card (by omega) bound (by omega)

end H2SquareInterval
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval

def Q : ℕ := 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000010000000000000000000000000000000000000000000002000000000000000000000000000000000000000000001000000000000000000000000000000000000000000002000000000000000000000000000000000000000000010000000000000000000000000000000000000000000200000000000000000000000000000000000000000010000000000000000000000000000000000000000002000000000000000000000000000000000000000001000000000000000000000000000000000000000002000000000000000000000000000000000000000010000000000000000000000000000000000000000200000000000000000000000000000000000000010000000000000000000000000000000000000002000000000000000000000000000000000000001000000000000000000000000000000000000002000000000000000000000000000000000000010000000000000000000000000000000000000200000000000000000000000000000000000010000000000000000000000000000000000002000000000000000000000000000000000001000000000000000000000000000000000002000000000000000000000000000000000010000000000000000000000000000000000200000000000000000000000000000000010000000000000000000000000000000002000000000000000000000000000000001000000000000000000000000000000002000000000000000000000000000000010000000000000000000000000000000200000000000000000000000000000010000000000000000000000000000002000000000000000000000000000001000000000000000000000000000002000000000000000000000000000010000000000000000000000000000200000000000000000000000000010000000000000000000000000002000000000000000000000000001000000000000000000000000002000000000000000000000000010000000000000000000000000200000000000000000000000010000000000000000000000002000000000000000000000001000000000000000000000002000000000000000000000010000000000000000000000200000000000000000000010000000000000000000002000000000000000000001000000000000000000002000000000000000000010000000000000000000200000000000000000010000000000000000002000000000000000001000000000000000002000000000000000010000000000000000200000000000000010000000000000002000000000000001000000000000002000000000000010000000000000200000000000010000000000002000000000001000000000002000000000010000000000200000000010000000002000000001000000002000000010000000200000010000002000001000002000010000200010002001002010212
def M : ℕ := 0x4000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000100000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000002000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000002000000000000000000000000000000000020000100000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000400000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000400000020000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000020000000000000000000000000000000000000000000000000000000000000004000000000000000000002000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000100000002000000000000000000000000000000000000000000000400000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000010000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000004000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000002000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000002000000000000000000000000000010000000400000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000100000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000020000000000000100000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000002000000000000000000000000000000400000020000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000020000000002000000000000000000000000000000000020000000000000000000000000000000000000000100000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000010000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000002000000000000100000000000000000000020000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000100000004000000000000000020000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000002000000000000000000000000000000000000000000000000002000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000004000000000000000000100000000000000000020000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000004000000000000000200000000000000002000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000002000000000000000000000000000000000000000000000002000000400000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000100000002000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000002000000000000000020000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000020000000000020000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000002000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000004000000000000000000000000000000000020000000000000000002000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000020000000000000000000000000002000000000000000000000000000004000000000000000000000000000000000000000004000000000000000000000010000000000000000000000000002000000400000000000000000000000400000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000020000000100000000000000000020000000000000000000000000000000020000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000010000000000000000000000400000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000002000000000000000100000000000000000000020000000000000000000000000020000000000000000000000000000000000002000000000004000000000000000000000000000000000000000000000000002000000000000000000001000000002000000000000000000000000000000000000000040000000000000002000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000020000000000000000000000400000000000000000000000000000000000000000000000000000000000004000000000000000000000000000010000000000000000000000000000000000000020000000000000000000000000000000000000000000400000000002000000000000200000000000000000000000000002000000000000000000000000000000000000020000000010000000000000000000000000000000000000000000002000000000000000000000000000004000000000000000000000000000000000000000000000000000000000020000000000000000110000000000000000000000000000000000400000000000000000000000000000000000000000000000410000000000000000000000000000000000000000000000000000000000000000004000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000020000000200000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000040000000000010000000000000000002000000000000000000400000000000000000100000000000000000000100000000000000000000000000000002000000000010004000400000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000002000000000000000000000000000000000000000000000004020000000000000000000000000000000000000000000020000010002000000000000000100000000002000000000000000000000000000000000000000000000000000004000000000000000000100000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000100000000000000002000000000000000020000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000002000000000000000000000000000000000000000000000000000000002000000020000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000400000000000000000000000000000020000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000400000000000000000000000400000000000000000000020000000000000020000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000004000002000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000020000000002000000000000000000000000000000000000000000000100000000002000000000000000000000000000000002000000000000000000000000000000100000000000000000020000000000000000000000000000000000000000000000000000000000000000002000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000100000000000400000004000000000000000000000400000200000000000000000000000000000000002000020000000000000000000000000000000000000000000004000004000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000200000000000000000000002000000000000002000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000020000000000000000000000100000000000000020000000000000000000000000000000040000000000000010000000000000000000000000000000000020000000000000000000000000000004000000000002000000000000000000000000000000000000000000001000000000000020000000000000000000000000000000000000000000000000000000000020000000000000000004000200000000000000000000000000000000000020000000000000000000000000000400000000002000020000000000000000000000000000000000010000000000000000000000000000000020000000000010000000000000000000000000000000000000002000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000004010000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000002000000000000000000000020000000000000000000000000000000000000000000000000000000020000000000000000004000000000000000000000000000000000000000000000000000010000000020002000000000000002000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000020000000000000020000000000000000000000000002400000000000000000000000000020020000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000020000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000002000002000010000000022000000000000400000000000020000000010000000000000000000000000000000000100000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000004000000000000000004000000000000000000002000000000000000000000002000000000000000000000000400000100000000000000000000000000020000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000020000000000000000000000000000000000000000000000000020000000000000000000000000000400000000000000000000000020000000000200000000000000000010000000000000000000000004000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000010000000000000000000000000000000000000000000000000000000000000000000002000000000000004000000000000000000100000000000000102000000000000000000000010000000020000000000000020000000000000000000000000000000000000000000000004000000000000002000100000000000020000000000000000000000000000000000000000000000000000000100000000000000000010000000000000000002000020000000000000000000000000000400000000000000000020000000000000002000000002000000000000002000000000010000000000000000000000000000002000000000100000000000000000000000000004000000000000000020000000020000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000100000000000000000000000000000000000000000000000002000000000000000000000000001000000000000000000000000000000000000000000000000000000000020000000002000000000000000000000000000000000000000000000000000000010002000000000000002000000000000000000000000200000000000000000000000000000010000000000000000002002000000000000000020000002000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000020000000000000000200000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000020000000000000000000000000000020000022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000400000000100000000000000000000000000000000000000000000000000000000000000000000000000400000000010000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000002004000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000002000002000000002000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000104000000000000000000002000000000000000000000000000000000000000000000000002000000000000000000001000040000000000000000000000000000000000000400002000000000000000000000000400000000000000020000000000000100000000000000000000000000000400000000000000020000000002000000000000000000000000000000000000000000000000000000000000000000000000002000000004000000000020000000002020000000000000000000000000000100000000000000000000000000002000000000000000000000000000000000000000000000000000000400000000000024000000000000000000000000000000010000000000000000000000020000000000020000000006000000000000000000000400000000000000000000000000000020000000000000000004000000000000000000000000000000200000100000000000002000000000000000000000000000000400000000000000000000000000000000000000000000000000000010000000040200020000000000000000000000000000000000000000000000002000000000000000000000000000000000000100000010002000000000000000000020000000000000000000000004000000000000000000000400000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000020000000000000002000000400000000000000000000000000000000000000000000000000000000000000000000000000000004000010000000000000040000000004000020000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000400000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000020000000002000400000000000000000000000002000000000000000000000000000000000000000000000000000000000000100000000000100000000000000000000000000000000000000400020000000000000000000000000000000000000000000000000000000000002000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000002100000000000000000000000000000000000000000002000000000000000000020000000000000020000000000000000004000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000002000000000000002100000000020000000000000002000000000000000002000000000000000000000000000000000000000000000000000000000000000000000200002000000000000000000000000000000000000000000000000000000004000000000000000010000400000200000020000000000000100400000000000000000000000000000000000000000000000000000000020000000000000000000000000000000020000000000404020004000004000000000000000000000000000002000000000000000000000000010000000000000000000200000000000002000000000000000000000000000400000020000000000000000000000000000000000000000000000000000000100000000000000000022004000000000000000000002000000000000000000000000100000100000000000000000020000000000000000000000000000000000002000000000000000000000000000000000000000000200400000000000000000000000000000000000400000000020000000000000002000000000000000000010000000000000000000000000000000000000000002000000000000000000004000002020000000100000000000004001000000000000000000000000000000000000000000000000000000000000000000000000000000000020004000002000000000000000000020000000000000000000000020000000000000000000000000000002000000000000020000000000002000000000100000000000020000000002000000000000000000000000000040000000000000002000200000000000000000000000000000000000000000000000000100000000000000000000002000000020000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000002000000000000000000000040000000000001002010000000400000000000000100004000004040000000000000000020000000000000000000020000000000000000000000000000000000000000020000000000000000000000000000000000400000000000000000000000000000000000000000000000000000000000004000020000000000000000000000000000000020200000002000000000000000000000000000000000000000002020000000000000000000000000000000000000000000000000004000000000000000000000000020000000000000400000000000000000000000000000020000000000000000000010000000010000000000000000000000000000000000400000000000000000000000400000000002000000004000000000000000000000100000000000000100400000000000000000000000000000002000000020000000400000000000020000000042000000000000000000000000000000000000000000000000020000000000000000000000000000020000000000004000000000002100200000000000000000000000020000000000000000000000000000000000004000000000000020000000020000420000000000002000000000000000400000000000000000000100010000000000000000000000000200000000100000000000000000000000000000000000000000000020000000000000400000000000000000000000000000000000000000000000004000002000020000000000400000000000000000000000010040000000000000000000000000000002000000000000000000400000000000000000000000000000002000000000000000000000000000000000000000000000000000000002000000000000000000000000002000000000010000000002000000000000000000000000020000000000000000000000020000100000000000002000000002000002000002000100000000020000004000000000000000000000000000000000000020004000000000000000000000000000000000000000004000000000000000000000000000000000010000000020000000000100000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000400000000000000000002000000000000000000000020010000000020000000002000000004000000000000000000000000000000000000000000000000002000000200000000002000000000000000000000000000000400000000000000000000000000000020000000000000000000000000000000000000000000000000002002000400000000002000000000000000000000000000000020000000000000000000000000100000000000000000000000000000000000020000000000000000000000000000000000000000000000000400002000000000000400000000000000000000000000000000000000000000000000000004000000000000000002000000000000010000000000000000000000000000200000000000000000000000000004000000002000000010000000000000000000000000000000002000000000200000000000000000020400020000000000000000000000000000000020000000000000000000000000020000000006000000000000000000000000000000000000000000000000020400000000100000000002020100000000000020000000000000000000000000000000000000000000000000000000000200000000000000000000000000000002000020000000000000000000000000000000000000002020000004000000000000000000000000000000000000000002000000000100000000000000000400000004000000000004000000000000000020000000020000010000000400000000000000020000000004000000000000000000000000000000000000002000000000000000000000000000000010000000000000000002000000000000000020000000000000000000000000000000020000000000000000000000000000000000000000000000020000000102000000000000000000000000000000000020000002002000000000000000000000000000100000000000000000020000000000000000000000002000000000020000000000000000000000000000000000000000102000000000000000000000000000000000000000000000000000000000000000000000000000010000100020000004000000000000000002000000000000040000100004000000000000000000000000020000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000020000000400000000000000000000000002000000000000002000000000000000000000000000000000000002000000000000000000002000000000000000000000000000000100020000000000000400000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000100000000000002000400000010000000000000000000000004000000000000010000000000000020000400000000000000000000000000000000000000000000000000000400000000002000000000010000000000000000000000000400000000000000000000000000000000000202000000000000000000000004010000000020020000000000000010000000020000000000000000000004000000000000000002000000000000000000000000000000000004000001000000000024000020000000020000000002000000000000000000000000000010000000000000000000000200000000000000010000000002000000000000000000000000000000000000000000000400000000000000000004000020000000000000000000000000000002102000000000000000000000000002000000000000000000000000000000000400000000000010000000000000000024000000002400100400000000000000000000000100000000000002000000000000000000000000000000000010000020000000000000000002000400000000000000000000000000000000002000000100000000000000000000000000002000020000000002000000000000000000020000000000000000000010000000000000000000000002000000000000000000000000000000000000000000000024000000000000000000000000000000000000000000000000010000000000000000000001000000002000000000000000000000000000000000000000000000000000002000000000000004000000000000000000000000000000000100000000040000000000020000020000000000000000000000000000010000000400000000000020000000000000000020000000002000000004000000000000000000100000000000200000000000000000000000000000000000000000000400002000000002000000000000000000000000000000002000000400000000000002000000000004000000000000000020000004000000000020000000002010000000000000000000020000002000000000000000000000000000000000000000000000000004000410000000000000000000000002000000000000000000000000000420000000000000000000000000000000000000000000000004000000000000000010000000000400010000100002000200000010000000000004020000000004000000000000200000000000000020000000000000000000000400000000000000020000000004000000000000000020000000000000000000000000000000000000000000102020000000000000000000000000000000002000040000000000010000002020000000000000000000000000000000000000000000000000000200000020220000000000000000000002000000000000000000020000000000000000000000000000000000010000000000000000022000000000000000100010000000020000002000000000000000000000000000000000000000000400000000000000000000000000000000000000002000000004000002000000000000000000001000010000000000000000000000002000000000000000000000000000000000000012000000000000000000000000000000000000000000000000020000000000000000000000002000000004000000000000000000000000000000000020000000000002000000000000000000000000000000102000000000000000000000000200002000020002010000100000000000000000000000000000000004000000000000000000000000000000000000000000000000000002000000000000040000000000200000000020000000000000000000000000001000000000000000010004000000100400000000000000000000000000000020000010000000000004000000000020000000000000000000000000000000020000000000000000000000000000000000102000002000000000000000000000000000000000000002000000000000002000000000000000000021000000000000000002000000000000000104000000020000000000000000010000002000000000000020000000000000000000020000000000000000000010000402000020000000000000000000040020000000200000000000000000000100000000010002000000002000002000000000120000000020000010000000000000000000000000000000000004000004002000000004010400000000000000000002000000000000000202000000000000000000100000000000020000000000000400000000000500000000000000000400000010000000020000000000040002000000000000000000000010002000000000000000020020000000000000000000000000000004000000000000000000000400000000000002000000000000000000000000000000000020000000000000000010020000000000000000200004000000000000001000000200000000000000000000100400000000000000000000000000000000000000000000000100000002000004000000002000000004000000000000000010000000000000000000100000000000000000000000000000000000000000000000000000002002000020000000000000000000000000000400000010000000000010000000100400000400000000000000000002000000000000000000020000000000000000000000000000000000000000000020002000000000000004002400000000000000000000000100000020000000000000002002000000000000000000000000000000200002000000000000000000000000000000000000000000000000102000000000000002000400000000000000020000000000000000000020040000000000000000000020000002000000000000000000000000000000000000000000000400000000000000040000000004000002000000000000000100000000000004000000002000020000000020000000000520000000000000000000000400000000000000000100000004000000000020000200000000000000000000000002000000000400000000000000000000000000002000000200000100000000040010000000000006000000000400000000000002000000000000000000000000000000000000000000002020000000000000000000000400000000000002000000020000000000000020000000002020000000000000000000000000000004000000000000000000000000000000000004010000000000000000000000002000000004000000000000000010000000000000000000000000002020002000000000000000000000002010000004000000000000000010000000000004000000100000000000000000000404000030000000000400000000020000000000000000000000002000000000000000000400000000000000020000000000000020000000000000000004000002020000000100000000200000000000000000000000000000020000000000000400000000000020000000000000000000000200100002000400000000000000000010020000000000000020000200000000000000000000010000000020000200000000000100000000000022012000000000000000000400000022000000000100000000000004000400000000000000021020000000002000000400000000000000000002000000000000000000000000000002000400000010000004000000010000000000000000000000010000000000000002000004000000000004020002000000000000100000000002000000000000000000000000000004000000000100000000002000000000000000000000000000000000200000000000000002000000000000000000000000000000000000002000000000000000100000000000002000000000000000000000010000000002020000000000000020000000000000000000000000010000000000002000020004010000000000020000000000000000000000000000100010000000020000000002000000000002000100000000020004000000000000000000000000000000000004000420000000000004000000000000000000000000000004000000000400000004000000020000010000000000000000000000000000000400000000000000000000000000000100000400000000002000000000000000000000000000020000020000000000000022000000000000020000000004000020000000000000000000000000000400000030000000000000000020000000000000000000002000000002000000000000000000000000000000100004000000000000000000000000000100000000000000000000000000000000000000000000000004000000000000000002000000000020000002000400000000000000000000000000000000000000000100000000200000100400000000000000020020000000000400100000020100000000000400000000000000002000000000000020000000000000000000000004000000000000020002000000020000000022000000000000000000000010000000000000000000000000000000000000000004000010010000000000000000100000000000000000000000200000000000000000020000020000002000000020000200020000000000000000000000000400000120000004000000020000000004000000000000000002000000000030000000000000000004100000000000000020020000010000002020000000000000000004000000000400000000000000000400000200000000000010000000000000000000000000000400000020060000002000000000002010000000000100000000000004000000000000000000000000002000000000000002000020000000020000000000000000000004000002000000000000000000000020000002000000000000002400000004000000020000000004002000020000000000000000000000000000020000200000000021000000000000000000002000000000000000000000000000000000010000000000040000000000020000000002000000000000000004000000000000000200000000000004000004000000000000000100000000000000000000000000000100000000000000000000020000020000021400000000000000000000002200020100000000000000000000000004000000000002000000000000000000000006010000000000000000002000000000000000000020000010000000000000000000000000000000000000000020000000000400000000000000000000000000110000000000020000000000000400000000002000000002000000000000000020002000000000000000000000000000000002202000000000000000000400000200000000000000000002000000000020000000000000000002000000000000000010000004000000000000000210000000000000000000000020000000100000000000000000000400000000002020000004000000000000000000000000020000020000000400000000000004000010000000100003000000000000000000000000000000000000002000000000000020000000000000000004002000000000000000000000000000000200000002100000002000000000000004000010000000200400040000000000000000000000000000002000000000000000200400000000020000020000000000000020000000000000020000010102000000000000001000020000000002000000000000002000000006000000000020020000000000000004001000000400000020000000000000000000002000040000000000000000000000010000010000000000000000200020000000000010002000002001010000020004000000000020000400000102000400000004000500000004000000000000000000000000000002100402000000000000000000000000020000000000000000040000000004000000000000000000012000000004000000000400000000000100000000000000000020000000040000000000000000000000000000100000000022010000000000000000002000000400020002100020000000000000000004000000000020000000000000000000000002120000000000000004000000000000000000000410000000000000000000100000000000000100000000000004000000000000000000000000020000020020000004040000020000000000000200000010000000000006000000100000000100002000001000000000000000000000000400000000000000020000000000002000000000000000000020000000000000000000000000000420000000000010020000000020000000000000002000000000000004000000000000000000000000000000000000002000000004000400000002000000000000000120000000100000200020000000002000000000000000000002002000000000000000000002000000000000000000002000000000100400020000000004000004000000000000000000000000000000010000000020000000000000020000000000020000100000000000020100000000000400000000000000020020000000010400000000000000000000000002000400000000000000000000000020020000000010000000000000000000000000000000200004000000000000000000000200000000020002002002000000200400000000000000000012000004020000000000000000000000000020000000000000000000010400000020000000020000000004020000000000000000100000020000000002000000000000000020000000000000100000000000000100000400000000000000100010000000000004000000000000000000000000020000000000000400000002040000000000000000000400000400002010000004000000000020000000000000000004000000000010000000000000010004000000000000000000000100000000000002102000000000102000000000000000000000000000000401000000000000000000000000020000000000002012000020000002000000000000000002000000000004002000000020000000000000000020000000000010010000100000000200002000000002000000000400000000000000020004000002000020000000100000002000000004000000000022000000000000000000100400000000000000000000200400000020000000002000000000000000000000000000000100000000000000000420100010002020000004000000000001000000000004000000000000000004040000020000000004000002000000000020040000000000000402000000000000000000020000000000000012000000000000000000000002000000000000000020000000000020100400000000000000020000000000000000000000000100000000000000000020000000000404000004000100002000000010000000020000000002000000000000002010000000000002002000000000002000020000000004000000000000002000000000110000000400000000000002000000020000000000000004020000000000000000000020000000000400040000010000000022000004000400020000000000020000000000000000010010000000100000000002000000000406000000000020000110000000120410000000002000000000000000020004000000000000000000000000000000000000000000000000000500020000000000000000002000000100000000000000000400000400000020000004000000000000000200000000030020000000000020000000000000000000000000000000000120000000020000000002000004020200002000001000000000000000000000002000000004000002000020000000000000000000000402000000000000000000000000000020000400000000000200000000000000000002000000000000020002000000000400000000000000000004000400000000000000002000022004010000000404000000002000000000012100000000000000000000020000000000100000000000002000000000000002040020000000000000000002002000000000000402000000000000000000000000000000002002000000000000000402000000000000000220000000000400002000000000100000000000100000002000010020000000000002000420000004022000000000000000000000000000000000023000000000000004000000000000000000200000000000000002000000000000000000000000000000000122000004000006000000000400000100000000000000000000000000000000000030000000100020000000022002001000000004000000000000000000000000000400000020000000100000040004000000000400000000000002000000000000000000000000002000020000000000000400000000002000000000000000000400000000000002020004000000002020000000000200000004010002000010000000002000000400000000000000000000000000002000000000100000000022040000000000000002000000000400000100000000000000000020000000010000000000000000000020000000000100000000000002100020000000000000000001010000000000000000000000020020000000000000000000000000000000000400000000000000002000020004000000000000000000000000000400010000000400000000000000020010000002000000000000000000020000000000000000020200010004000000000000000000000004002000000000000000000000000000000020000000000000002020000000000014000002020000000400000000020000000000000000000000000000000000000000000000000122000210000000020000040000000020000000000000000000000000000400000000002000000000000000000010000024002100000000000000000000000004040000000004000000002000000000000000000000100002000000000010000000100000000000000000000020000100000000100400000000000010002000002014000000000400000004000020000000000002000000000000000000020004000000000001000000000000000000000000000000010010000002000000000000000000000000002000002004000002000420000000000000020020020000000000000000000000000000000002000000000000002400000004000002102020000020002002020000000000000000100000000000020000000000002400020000000300000000000000000400000010000000000000000100000000000002000020000000000000000000000000040020020000000000000000000400000000000002000410000004000200002000000004000400000020000000000000000004000000000101000000000000000000002020000000000000100000000024010000000004000000000000000000002002000400000100000000000000010000000020100002000000020000000002000022000000000000020000000404000000000000000000000000000000000000000000002000001020000002000022000010000000000004000000100220000004000002000000000002000000020000000000000000000000000000000400000000000404010020000000000010000000002000000000002000000200100000020004002002000000000010000000020004210002000010000000000000000004000000000000000000000000000000000002000000000020002000000000000000000400000000000000020000000000000100000200000000000000000020000400002402000000000400000000000000000000200000022000000000000400000000000000000000010000000020000000020000000000020000000020000004000100100000000002200020000400000020221000000000020000000000000000000004000000000400000000010000000000000000002400000000002004000000000000000000000000002000000000000002000020000004000400100002000000020420000000000000000026000004000020000000000002000002000000000000000000002100000000000004020022020010000000000010000000000000000000002002010000000002000000000400000000000000000000100020000000000000000000000000020020002002042000000000000000000020000000010000000004000002000000000200000000000006000000000022000000040010020004022000000000000004002000000000000000000000000020000000000000010002000400000004000000020010002006000000000000000000000000000020001000020400000000000000002000000010000000000400000002000010000000000010000000040100000002000000000000002000000004000004000000000020040002000000000002100404000000000020020000000400000002000400002400000000000001000000000000000000000000000000000020000000000000000000002020100000000000000000000004000000000000000000020000000012000000000000000000000000020000020000000400002000000020022000000000000020000000000000000000000000000400000010000004020000000400000000000000002000020000000400000000000400000100020000000020002404000000002000000200000000000004000010000000020404000000000020000000000000000000010000000020010000002000000000010000100000000000002000000004010010000020020010002000000000000000000000000000000000000006000000200004000000000000020006000002000000000000020014020000000000000000000000001000040000000000000400000200000004000020000000000020000000002000000004020002000000000000200000000000000010000000000200000000020400000000100400010000000000002000000000000400000000020000000010000000020002000200000000020000000020000000000000000400000000000000100010002004102000020000000000000000000020002000000002000000000400000020100020000004000002000005020000002400100424000000000000000002002000000000000000000000000010000000000000000000000200000000002030010000000002000000000000000100000000000002100020000000000000000100100000000420000100000000000000000002000000002020000002000004000000000000020000002000000000000002000420000000020100020000000000000400000000002000000004000002000400000000002000000002000000000000000010000000020004000000000000000002000000001000040010020000000000000000020004000000020020000000000004000000000102000000100000000000000004000202000000000000040100000004000000000000002000000000000000000004000020040200000000020000000000000004002010000000000000202000100000000020020000000020112000000000100000000400000000000000002400000002000010020000010000000400002000000000000004000000000020000000002000022004000002000000000000002000020000000004110000000000000000000420100020000000000000000024000000000004000000200000000110000000000002000400000010000000020000000000002000002000000402001000020202000020000002000000020000000104000000000000002120000004000000010400000200002000000000000000100000000020000000020000000000020101000000000000020000000000100400000220000100021000000000000400000000042000000000000000000002000000000000020000000020000020000000000000000400000000000004000000000304002000200000000402000000000020000020010006010002000000000000000004000002000004000000000000000010000000000420000000000000000020000400000100000000020000000024002000100000000004002000000002010000002020000000002000020000000000000400040000000100000000000000010020000420002000000004000000000000000000000000020000000000000400020000020000200000040000000020000000040000000000020000000002000012000000000004000000100102000000002000000000000002000000000000000002000000000000000400000000000000020000010002000020000100000002000002000000000400002020002000000004000002000000000000001000000004000000000000000000002000000500000000000400000010040000020000200000120400000000002000000004000002000420000000002000000000000000002000010000000100000000000000000004000404001000000006000002100000000000120000000000100200000000100000002400120000000420020021010000200100000000020000000000000010002000000000000000000020000000000002000000000000000002000000000000040100000002200430000000000002000000010002000420000000000404002000000002000000020000002000002000000002000120000030010000000000000000000400000000000020000004000000000000000002002004100000000000000000000202000004020002010010000000000000000000002000000002000020000000000000000000000000000000000010000100000000030000000004000000002000020000000000040420000004000100000004000000000020020000002010020004000400000004000010000000000020000000000020000000000000000100010000002000000400002000000000000000100000000420022000000000010000000020000014002000020000000000100000000000000002000000000002000400000000040200020400220000000400000000000000000000000002002000100000000020000000010002000010020000000020000004100002000001000010000000000200000000000020000002000100000000000400000000000004000000010020000000000404000000002000020000000000002420002010000400100100020000120010000000000000000004200004000000010000002000100000000000000020000200000000000004000000002402000002000000000104000020000000000000000000000000002002000020020000000000000000002000000000000000040000020000020002000000000000002000020002000002100410002000020000000004000000000000000400000002000000200400000000000100002030000004000000000000000000000020020004000000000000000000040400000000000020000420000000000100000004000006000000000201000020010004000000002020200000040000022004002002000001000000000000000004000000000000000012000020000404000000000000000004000000000000000000000400000010020000000000000002000402000000000102000002000002012000000000000000000000200000040000000404000000000000000000000020000000000000020004002000020020000002000010000020000400000002000430000400000000000000100020000100000000020000000202000000000010000020000000000000002600000100000100000020000000002000000001000000100000040022000020000002000000010400200000000000000010000000020004000000000002000000000000020000000000000400100010000000000400030020000000000020000000000000000002000000000000002000000004000402120000000000000020000004010002000200000000000000020004010000000000000000100000220000000000000000002010002000002004200002000000000000002100000000000002000020000010000020020000010002100000000000000004000000000000000020000010000004000000000400000000000000000520000000000000000000120002040000010000000022100400000000000002000004000100000404060020000100000000000402000020000000000002002000000010000400000000000400000004000002100000002200002020000000002000000000000000002100000100000000010000000020112000000020000000000400000004000100000000000002000002001000000000020000000404000424000000000000000000000002100400000400000002022002000000000000000010002204002400000000002020000000000000000004000000001020000010000000000000020003000002000000000000000000000000000400000000000000120000000000000124000000020000001000002002000404020000000100000000220002000002000000000000000004000002000000000004002000110000000000100404020000100000020020000000000400000000002000060004000002000420000000000000000000000022010000000000000000002000000402000021022000000000000000000000000000100200010020030000000002002020000000002500000004022000002000000020000000000000000000100410000000002006000000000000000000000000020004000004200002000002000000000000020000000010000000000000002100200000000002000400000000042020000000002010000020000000020000000002000000000400010000000100001000000002000000020000000004000000010000040020000404000400030000000100000000000212000104020100000000000020000000000000000002200004000002000412000000000000010000120000000000002002000000000000000020000020000000000004000000002603000000000000000400102002200020000000002000000004010020100000000000000400000000200000020020000000000100000010000002100020000000000000001004000000000020000010000100020000200004120421000004200000000002000002000000000004000020000000002004000020000000000004020020000002000400000000000000002010000000100400000402000010001006000010000420002414000000000004000002000020000000000022020000000000000000000010000000000006000000000000000020000200000004000002000000000000012000100000000000020030000000000120000000050000002400000002000000000000000000002400020002000000020000100404002000020000002000200000000020000400000000040110000000200000000000000010002004000004000000000000020000000000000404000006020000002002000000020000000002000004000000002000000000000000000420010010000000000000000402100120000000120000002104002014000421000000020020060001000002000000000000000000000004000000000000000000002000020400012000100400000000000000020000000000000400000020022004000004000202000400000000002000020000100000000000000002001000020000000000100020000000002004000000000100020404000010002200022000002002100020000400020100000004120000000000002000000400000000010000000000000002040000000000000000000000002000000000020420000002000000000004100000000000010400000400000010000024000004000400000010000004002400002000100002000400000000000000000004000000000430200000000100000000000000000020000004000500000000020002002020040200000000000000000000000000020012040000002000202000000000000020000000020004020000000002000200000000100024010200000000002000000004000004020002002020000010000020020400020006300020000200010004000004000003000002000400060020100000010000000000000000000020020000002000000120000010002000020400000002000000000000000100000000000002000400000012000000020014010002000000000000002400003000000002000000100000002000000400200100000400020000200000020000000002000000000000000100010004000004000002020402000000000002000002002400002000000000020100000000000020000020000000021000000000000402000004040004000010002000000020000000102000000020010000000022000000000000200420000002100010000020022002020004000000000004000000002100000402000000100000000600000000020000000004000000000000040102000004000000100000000002000020000000000000000020002000022404000000010200000010000000042000000000100002000004000000000000120000000000010020010000000020020004110000000400000000000000000004200000000102000002000012020004000000000020000002000000020000002000002000000000040100000000000000000020000010002000000006000020000000000220000000000406000200000420000000042020020004000000000400002000002000000200000022000000100400000100000420000000000000000000000010000000000002000001000000002002000224000400000000000400100000000100032030000000000010002000000004010000000420000000000000000000020000000022000410002000000004040000020000000400002000000400210000000100000104000000002022010000122400020000002000000000000200000400000000000000000000000000100000000400000000022200000004000000000200002000020004000002000100001000000200020002010104020002120000000000000004002000000420040000000020000020000000000000020410000000000030000002000020000000002000000002000000000024000004020102020000000000000000000004002010000004200002000400000010000000030004000000000422000000000000001000012002000000000014002400000000000000100000000020002100000000030002020420000010002000020000000004000000000000000003000000200010000420000000002004000000020000100000020004000100000000040030010400000000042000000000020002000000000000000424020000002402000004002200020000200002000100000000012000002000000004000002000020000000022100020000000000100002002200002020000000100002020002000010002004000020001000020420000000000004020000000000002020000000000400022004000002000410000100000020000024000000000401000000000000100000020000000004000400002002000404020000000020020000040104020004000002010400000000000020020004000002000000000020000000020000000000100400000004000002000400320004000420000000000000000001000020200500000200000000020000000002000020000010002000000014000000000026000000002100000004000002020400000000002002022400010000120400000000002000020004000002000400000000200000000010000000000020000100000000001004000000000000002100000400000000010402100020020000020000030000000010200000000000010002000000000002100020020000000100000004010010000204000010202000000404020400000020000200000022002000040004000000100000022000000004000000100000000000102000042024010022020004010200000000020000020000020420000020002000000404200022000001002004010000000000000000000420000100010000020000000000002000000010000200100022000000100400000022002000000000000100002420020210002000000004000402100000200000040500020100000000000402000402002000020000002400000004002200002000001000000000000420000400000100020004000402000020010000000104000002010000000020000200000100102000010002100000000400000000020000000002000001000402000000020004000020100400000204002100021000020000000400000000000000000020000002000625000000002000000004020020000000000212000000120002000000000400000000002020002000000000002000100400002424020002000002100020000000100000000004000010002000002000000000000004000020140000020000000000040000010000000022000000002002000014000122000420002100000010002020010000000402100000002000040000000004100020000004120000020400020000000000000000040000020004011000120400000000000000020200020002002000000004002020020004000020000000000002002010020004200002010100000000000020020002000006002000000000000000000000010010000420020400000004000004000000000020000000000102000002100000021420100010000002000000002002002400000000000401020004200002000000000010002000060000000000000400000000000004220100000002000400000404002020000004010402100420000000000000010000000000000402000004000120000000000000100022000004010300020004000020010200000000002100000400000100010410000000020000003020000002000020000014040000020000000002000020000400000000000022000000020420000000000400000004000000000120000000000000000000110400000402000010000120002410002000000400020200002004020004000000000000000000000000020000200000120510000000000020020000020006020000120200002000000002000001000000010000000000020002010000002000000010000000000004010420000020000000002000000104020500000000000010000000020400000000000022002020002000000024000002020400000212000104000000000604100004000020062000000000000002000000000010000000000000020002100020000000000000020004012000000000000010002000000004000000140402000000002400000204010102000420000010002000000000000002100020000020000002002000300410000000020000000400022000010000002502000002100000002004040020000000000004000400000004000000022001000400100004020001000002010400000000022002010010000000000000000400042000000004230000000000000010020002000000000000020020000000002100001000000000000100000100020001100004010002000004000000100400000002002000000002100620002000000004020400100010000000002100000006000000000420020000002000000000010004000432000300000000022400000002000000010000062002000010200022000000000024000020022004002000000000020010002000002004000020012400000000000020000000200000000000000400002100020004000002020002002000000000020000100002000020100000040000000422010400000020000000020000000004020000002020000200000000000004000006002420001000040400020004200000010400000010000004000010000400100412040000000420001022000002000400000000010002120000002002000400000000020100020000000002030020000002000002002004030000020020022000000004020000010000000200000002002020020004000000000000000024002100001000000002000500000410000520100026000020000220002000000002000004020002000400000000000002200000002000000400000000140500000100200002000000002014200400020000000002100000000004000010020000020000000000220034000000000100001002100400000000000000020004000004000020000400000100030000010004110000000002002022000000000002042420002000000004000020020000100022020000022000000404002606000000000410000000020000210000002005002000200010020000000002000000010030000004000000000002000420000002040100000024022002000420100012020000020020010002000000000000000000021000000010020020000004042000020020000000100000000000022000000000000004000400000220000000000000000000100004002000000204010004200026000404100000002000040000000002100000000000010004000006010000000000100022040320000004000002100000002000202000002200000110000004000010000000020000002400012420022000000000000104000400000400000004020006020004012000000020000400002000001000000020000422000000000600000100000002000420000000002500002202000002020420002010020000020426002000000020000000060004000000000002000001010010000120000000000000020404000200000100003000110000000420020010000000020000200000100420002022000000030000000002200420002000000100000004020004100000010000002000020000020002000402000100202000020010000500000420002000002010000004100002000400000000012000020000002000020021000100000100000000000002020000000000020400000000022202100020000020000000000000200002000400022014000000020406002002302010040000000000000000000000010020000020000000020400200020000000000004102000000004000004000000000010000104030000000002000020000000000014020020000014020424000000002000000020020002000420000400000000021000010012000020000000042400020010000400000020000000100102000006000000000006100000000502120014010002020400000400140001002004200000000020000020010004000002000400100400020000002000000000050402000020000000002200020400002000000023000000000000020404100020002024000010012002000000020100100000000002000100000004202002000400000420002102020004000000000420000001000004001000000002000420000000002102000006200000100021000000200030000004002000002022000200000000000002010004000402020000002000020004100400000400020004002100020000000004000420042402010100020004010002002406000100000120000002000000160000000000000420000004000020000400000212002000000006000020000020020022002100000000020020000020100000003000000000000002020410000400000420000400040014000004022010042400020004000002000000000024030120002000000002000400002602020000000014000000120000000000162004030020000002002020000020000000000204000004120000000000002010000000000002002000100030000020020004200000100500000000000000000004010106000020002010000000022000000102012400022000000010000000200012000400020410002020000404010002000000040200002000020002000000002420000000000000020004000002010424000000002000000204100006000424020000000000300000000004100000002000020002020400032400020001000002000000002020020002000420002200000400000020000200020020020006042000000004012000100300000000010000040000000000000400000010000000020104000000000420000400000000000000010002000000012030000004000400022000002020000004000000002006000402020400000000000020000006000002102020010420200120000000010000000404002210000000020004000002100010000000002002022006000000000100002010000000050004002000100020000206000400020020100000000000000000000400000000010000022020000004102000020004000002002000040020002400200122000000120020002000040100020004200022040402000000001100002004010000000006000000000000030000000100000400000010000100120000000002100401000000002106020004000002201000010012000024020000030002100024002420100020020002300000000420000410012004020000000400000000040000002406001004000002000004000010000400002020010000000422000002000420020106000002001024000004000000000000000022000400000004040200020000010014000020000010202000020001000000002020020000002000000000110102000002200000002000000524200002000400000100002500022004000402000404100200000000022000002000100020000000100000000024020000000401022400010000000010020022100024010200002102220004000400000400000000040000010000000002102002000000000000020424010000000422102000010000000404000020120014000006050010020000200002000020000024000002100016030122000030000000000000020000000100000400020012042020120004200000100021000026000000020004000420000404000210002000002024010000000020000002040400020004010100002421000010220100020002020002100000020620000000000004120004000020000000002000000000000400000001020000020030020004002400000000020014002000022030000000100000001000102500020100000000000420020000002000160600000004100014000020000420000102110000000400000002002026000014000000000420002002122010000401010002000020000202002000022400010004100100000000040004020000002000000600000000023020000100000006020000020000100100020004010002000424000102000000000002000402102021000000000000000002000406020020002010022400020000042000000020001400002010020024000000020002000010000100000004000000220400000000022406001000000012000000000010000002000004200002140422000000000120000020010004000024000400002000020006040000100400000502022000000000030022040020000034002102020115002000100020010200000100000006000002000000000014000500000004002002020426000000000010000000000020000420140210000002020000040606020010010000020120002004200000000000000006002000002024010000100000000002002012202000012000000420100000012000020006020002100400000000000000020404000010000420000130000000100404000006100000002000000200020000000000000001000002000520100020000000020420000202000410203000000402010020000020042006020400010022000404000400012020000004000012000400022410020000000020000022100420000000022002000000010404040400000000020000060000012100000020000220100024201004020010000520000010000400000004000002000026000000002120000004020020000000050000002000020006000020000400220404020000020000210010000402000002002104120004000002102432000020000120001400000002000420120000002000000000200000102400002000002000030002000012000124000210002000010004020020020406020000002100000102300402010000010004002004000014000006000000020300022010000024010101000404002000040000000000002002120000000400000000002000010002220402000014000022020024000400102022001026000400000004002000000021000010000000020400000400102000000400000100020120040212000000000012062000020030010400100622000004002010002000010004000420100200002120000004000200000000000400002100000006000020000024000002002400020002010000000420000020002006001004000002000000000020020100120406000000000401000000100102020004010022001000000220000000100020002402100414001004012000020002000006000403000000012000020000000000102004010224000120020000010400002020000010000000020004200000122014000000000022022400000100020420100400000004010004000002002020012020040000002006200002000400120400002000000020020002100020000001002030020004110002000026030010000002002004000400000220000000022100000003022010000004040014002504000020010022010420000000042601030400200000062400100000000000020000000000100020000020002114001022010000000420202510000400020014010006000020000024002000020004022000000404000206000100200004000020000002000000100002000004012006000204100410000400100000010002000520000004020020000000000010020020002000052000010100200006100432022000000004000202000022000020020210020000020004002004100400000000002022000404000100000422000010002020020100000004020400020004102502003004000402000420002020000100120000000002000421000000000000000004000004202000000010002000120022022002102000000000140020020404200404000420100012000020000001000122102410000000030020011424000200000422000412002000000020022002000404000000010120040020110002002000002022002502000026010022000004000000002000020404022520000001000000020400020004000000100022000200000016000100000002020000020010002002020004210002000104020002010004000404030022020002100010002000020412000004000020000000000700000020200406000020100012222100022604000000100000020001102000020004040020000420000022040100010004001002120411000404202104060004000000000424102012002402020000000000000120000000000420000002010502060420000002003000020014000002100020000200002000020000010402000022000010022100100012212000020007000404000000020402000402000000002630010000100006000007000420020020162004022020100014022404000000020402020000010000100420002200002020000024010102000400022010042024000404020000110224000004000010002200000404001020002414002100020014020402100000002000100604022004100000020601120010000002000024000400102424000300020102000000002002022000000004002600000004200402002022002000200000000124010412000020000214000020002406000000000420020024052100000002200400010400000010002102020014002102120000000420000010021004020020000024100000010000022020200006110034020002002100002006010000000020020400000020020002012002100400001004040002000000030010000422000020002004000024000022000010050200102100001404000003000520020004060400120004212002100430000002000020000420100102000420010404002522200102020002120020020404000201000504030012020000000030002400020006010020100400000204100016021104020100002004000000012706020000000022000020002000012102040404000006000020000232000106002000000022110420000000042020002004200402062422122400203400020104000002202004020100000120020004100000000004010010042004020404222402120513000404102024000022012020000420000013000006020024020000100420001000062404020000020402022424002020002000010006030000120400040200110014001006040402000100200026002520030014002004122621020400000100020602002022010404040012000000000404010226000100020000002006022404030002000020100014000020040500000002102420022200022504022022000012010420202410042000020002010102110021020020122032000004000000202004000210000000030006000003100400200000120000002026210000040422000110002000022020010002120410000206010000201004152212000004102422022100000124000000000430000502210020000404002006000020020210002100102014010004012520002406000000000524000100002401022014222120122000000002000034000400100004021000000006002020002002040020122020030402000600022020020000000204010010000420040002002020020104000604000022000004022132020006210002020420020014203100060634000002102010000020002400220004000110020420100010062000000000200400110224000000000530020003020402032420020300000000002004050006102422000100042214000004000002000400010016022102000402000100300424030400002134220004022010000400122414002420000034210022000421002400000004020200020000000126002210000106002410002006100420012020142300002004020032020420010000002004020004012024100006000020102022012002110430000022100010042000020006201000022010002004002120020226010032000000060120000100022404020100022406000002000620020002200004040021002010020004140024000002200400000402002422021000150400010020000530040000122006010400122623000000002020030004000022000402062400010100000024020203000404200102162104000404222006040120000030022122000010000000102030000004022010001000000222002422000400020704122004000402102023000000300410020104020400010420012016002004020000022002100404000022000020000004210016000201000010032102022000020102102422000202100000021000070010010420100002000104020010231102100020000404002004010004000000002020000004002400132004000000120402021000002100020404200010002004002030003020002206010002000520020000000400020420000422020420000010020000120114022102000204002104002010040020000402000400020210002020030024012006102012000004060411020004200400020422000034012002020106020020000400020200002506021424102004000422022020000200120404032024120430000000200000022120010112000024020200012004200014040406000020012404042224002004132002000000000410200100002000012022120424002206100000021006100000002402002004022006030010201000100420002020022112002001112002002402012032020400000020010002120424001100042400010004210410020401000012222000000004000006100420000220000100220006000000000520100500002202020034201022102424000000012402002004002002000004060420022000120004000002000410000000040100022520002006020600100002000024100224010406022020002401022020021400170120000024000034002100022004200024122402000000002020040004000402020004100230022420020004052020030420023000100000032024000006000420100006000402020402000020110030000204002100201004000214000420100010042400100006023022100100000500022010040006020000002400120230000120020020042002110410000000022104022400300002020026020000000504000010012020000406000200000020020420000012000004100400042120000404020000100423012504022000020224120002200020060412002002020024010400000020000424042014030000102002000400002410000000020636000002200002000420000504201020010022022024000014060120120000230002120400002400000000020020000006001420020010012000212504020002010022000006002500020000210024012500000026003004020014002402002400020200022400023406010002000404302010042024000024020020140020000004000100020004020402210420102001002102102004010020022420000400100400000004200420000122000010022120000206000004102422000200120100220002012002002002110010020403022004000002000030000002002000000424100400002020040030010404020022000002100420002404140110000020230404002020000010002000122026010422102120000400122420000004002004002520020012010224020010220022140405020000002106022004000012010000002410000000022004020022100400000002040200010000110402062021010000012404000204000502000022000204020010023004002012002420000020042100022404221000010426000004002000020702020402000422000034022002020104000202000412020504002104020024010000010426000014000002122030010004102000002204122030000000050122000020000002040400020002002102100204020006200102002405010004200420102312002102000402060000000102022420002005020004300116000525022010000000020204000404120020010022000104023002100602000420030402002200000000200026102421020002030004020020030122001002000614002022220104020001122420000000042004000004000410030602000030002020040000020006000420000422012000023004000104022420000010002100100000000402020200030002102400000404000002000022022310000004222400010420000020000000000022030006212004000420100010202100060414022000320410002020022106020000110002000420200010042004100014010424100504002002020012020002000102000400000200002402000030000021102000000000040420022126000006010202010004002000120004010004302024060020002002021004000402020000000410002100100414200024020026000000222102020204102020012420100216000420020406010400120420022002142000002002020102000521000010001020030500020002102022010600002100002404110400000404000002002020030000210000140402000400002006030024112004220424060002030400022024020022100430000400000111002422032002040400002400022106100000000000120430020602002004200024002004000020200000042020120112021002000423000120300112000406000002002400100024002020120404000006100410022102042000020420210122042400020020030100022000000002102404020022022022001004000032000400000414002200020004012000102014000000020400060004000020000000030600000102210026000002120410000020020110020004012002010000000010202004160014032002100002040220000424021000000010022000022024040502100026001020140420020004012000020006000402000020000032022100120010010004010424000002042220022004100120040401002410003002030700000002000006002200122404022420022000000520100110000222020400210002120421022500002020000002030016022424012216002000000006000004000020010000002502000004320414022000000110002100020424002402010406002004000000031024000002000426102010000400120014202406020420010024002500060022000002000020000220002020000014010202100410002100040000032004010402000021000032200000122010000024100422000202110100020404000000020002020400002104002404201002000420000420122000012000000422200404000210010002202002060002102024022000022504020000230400060420102010201000022404030402202020000221002030002002152005020400002010052020020410002122000606010000022002022004000010020400020100002102020000002202102102000022050002020006120010000420000004001124000010020006100400022000002010000404060012010024000036002400020406210000100024000020002004000226010012002000000010002122102006002102002024020000040500020404210006000426002102220000020022000000100434000002000002001000020202000502000410030020022404000002000011000400022104022104000002000122042000002004000004022002120400000004120004030400110002040421020020212100000224000002000430012102000000020000000012002420000400042700100026011002100001020000100020020400002132200120060612000120020404000424100020022124042131020120200002002020000410000400030020000026000420002003002000022004110502000404102034010006020100200402010400000002022010000024000410002420000304022400000404030004130022201000142400000002000000020421012406002000020006002022300000040200022102000402010202000424322010040002000414210406002530000020000000000000112124000400002010002400100024020300100420000400042014000420000026010220020010000120020400030004120404000624002014220024060012020400002430042004020030000000000423000002102102000004012004001400100000002020020000012006100420000004162000000026210000000422000010002520002722002000100030000424002520020004000220000400120022000000000002200402120013020004022020020204002006021400000410012000320430002020110404010022060200020500022000002400010504020024122004010002200022020204002024033004110020002000000410002000020504200000110420002002110100020605120002222404020210000104020002050006000520000000032004002004320426000022000000000120042016000402000432000622000400001104010010020022000016062000000020001002002020000122002400060102010000002420100200002000020014002002100004210000000100000426210022002020102012003002102004010120130424000402020004021020100612020420000000040202010030000002100421010002202004020304030012001004000212000004000404012420100022000020042200020006002412000400020010020400100524002002100000000002112104023024000005010002002114060520020400230400100030000400002012002024000002000102002414030420220024000000100422210002102002002004300000002420020414002002030000000522100422000200000000002404000122000420020014002504022004020006122424000020020500002021010000001004000200020500102002030022000420022000002000020426100002060020030036002000100006000400300020040000002130221520022000000400110010002000020420210006020515022400012410000004000002020426002204030100002000040000102414000000012302002024020402000422000104002002020224012020102120000200102010020000022420002402020030040100000014220002100004020004000124020100102016200420150410000400030000010006000420000000040020020400222402000401000022002404000200000022100430000204102100000004062026002100000130042502000006230000002602000400300006060006020120002400002210022400000114000202030430002000042410020024010000020400100010000402020012002006100410000121002000023024010026022020022010010220020000021020002020010406000100020400000000030420000010002100020014040002100410003404022024010000002020000205022400002106020404020002100004002000020030003506110002000420000004062022010004230000140500000002020010032506122000000022100203002100120000040000100400021022000100020004200412020004100000000500010024010002002024002420002002220004100102000420200010040000020010000006002431000026002104002005000002002422000010002000120406020500000024020402042000002004310002000204100010012022000024000022112404000400012026021006042034020424002012002101030024210000050000000000000022022400002000020420100002022104000022002003120420000000142400000404000412000222020414200400060416010004020100040206000020031000020022002402020010032000000014200000000422000020022000020002010006002422040012020106100420010002102004200006002010010006200112002401100410002004022024002400100020000200100000020006010000000022000424040020020004000000100205002024002000030004000402020420020612002502202000002400100022010100020510020000200002000424002014000102140220010020020420020204020400221104000402002024020004002102030100220400100424000024000102020004020022000404012210002020020434020020000020001002040210010000100026000402002012002126000402000402000420030420000124003004030000020400020012042104010004010102100212000400102002002200020410002020000034002000020006020022102400011400100502022000000012010022020110000000062400002502120024002100100000020020010006000424210006040100120104220522122410000004002000002000020002201022040314000000120006022220012420000000012404000000202002002201100400002000122000000022200434040000100500021004030002002420000000000024102006010000140430002000112430040004030002001420000404000000120004042102100006020000042130022000000400000624000430002102020000010402300500000624002000012404000003000422002400042002002424000022120202010004000430020001010000022020100104022420000014010602100420000020002010020022012102000001000024023000020116000004002020000200002104001006042430022000000010000120102004010000040422020020120002012020100402000426100234000524010402002002100424022400002124000000200402000420020010002000002604010006202400000022002402200104110410020020002030002000000024220000000420022000112110060024010000020520002020000100322004012006020430000004040000022020200006020404020002030020000006000420102020052300102000021400000426002024200034060402120404211020102421002022002000020404000102020400020034000004020000042126000402000020000100020004302002000404000010200124120400010402110424002401012012000026000300000002200012002420020424001002100021000400002112020404012010000404100614000000000004020102020412021020042402000104210000000020000010002000120004000002020030042222030502001002110002002000000106022420000024200006100501000002122020030000000026001120020212002000022500002000100002020000042006020004100410000404110032200420020004010024000420000402020002010024030204020422202020040500022030000000140420010000102112020006000402020520000100000000000004012222010016000020060030022004200004020425002010012500070106000002100412002200102000020004000010030406002020042202000420013002100220002000020004020024100006200404000200002502000114000020120420000002040004020006210000000020020410002502022406020000100500002000002030031400140022002100000410002220000100200006020430000020002500002204122400012120112330000002020000020400020500002006040204000004010012000423000014010400000026020002310022020000002500220002020203000400100014042103020004002400100410000020022400022202000120000404000002032000020010000004022020000004000100000402230002040400000102003400040010030000102420020600022410023024052102000420020430062000020004020400120020000400202006020000022010000026002604020120022004010102000424000000102404030404200402002100000016220006020000000002102420010022120100001104010004000402012000042001122004000002140021000500022020060000110010002424020610012100000002000422120400200004012300022002100006010504120130020100120024010422130024000002000000001422000000000024220010042104002104220022020000012002000020020204010400210020060012022000000410020000100426002000102006000024020002000407100020013102022420002022000400000000020110020024110603000400000000040202020000012100100420002400002404000004000022021420102004002024022404020006112020020000042110002006202020020526000132001020000034000006120000040200000002001004140006000422020012010400022400200102100422000000200104002400002006021420000004022120310012010406100000000002002000020004120032000001002402202100040206020000000424050022002010021024000000030400100010002400020026212002020500000100002000020004010506000424000010000000220120000004020410000002002100000020010014040020100414222400020006010122000030000600000012020104000020022402102030040204020024200420110001022404100500020400010006010400022412002004020004030000122506000400040024020000000104000225012420020000002206020404100410020000012020220000042212000022000002000100020404000022120100000000002012030004000012022000050210002526012020000022100020200020000504000404000420020400010030000000120402012002300400000324002000003102002002020400200410040000120000022002142426000400002100020005010000010404020212002124020414020102120020000400002005022026200030000421100014022006030024000004120420000204000100223022020002020420002420040000000000031002140400000000302020000000110426000000000200022502000404002005002020010402150020020026300002042602000000002500020414000002020034040022002400010000000320000422002030070302020410200422102425000000000510000004020022002000100210002000132006040020100124000000002010022404000014000423022400002004100001000000222400020200002100021004010022000000220110042104000034221006012234000024002000000002102102200420010002000002000004000406100430000002120100000024000010000024020112022000060020030000102522002200102010020400022013020400000024002000120406000002000420022020012002022004000400001404100200000100220010010404120400020002042000002006000036000420000416003400000404002022100026010020000500003104030000002024100014002020020006200400022410000400200020062406110112000024002031000520320024000007100434000000040502020000012002000620020004020104000014010100100402000202002424011402020202000026000014002420000100202404122602020004220012020004100032200400000430002024020012012202000020000100142204020020230002020422000000030004140500020006112034010206022110000004000001002402122016040000012000011026002223000002002020030004000002001400020420000100020122020000102414012000002124020004312022040600002010000000030014010502102520000000030400021020010004000020220000012004000004200102100022002002002404020404130002002420000010002002120004002000120120000420040220000006002402022021100010012002120006002004020424002000102100023004002022012400010004060001000402200406100030020000022006010220010002000020100010000000022004002602002010001400000100000404020000020500100010202100040200022000120500000200022026021006000506000520100002040100002424002020102430000000000100000020000012010020100312002400000000030022120026002004042020002404030000002000000012000502020401000000000420000004102100201006002402002400020030000002120000232002010020020002002000022224002502022100000210000004222010020002020420000520060022000102200020000420000410220000020004032022100120000604002000032004112200000420010400040106020504200422002400020420100002000206102012000022020400022102020400010402030426003000000410000002200000020420020024022100020204020006100412050000102004002000140000000026232010002020020014011404102502000002002024020400000022020400000614002004020520000124000420202000032504022404310022020620100000000524020006022102320400000220020002001004040410000402100010002000002420000422140001010020302020020500010400202122000110020020020026012402100006000000002400020024000106000423020412022504000014002026100416000204000102020002100206000400002020002404100002231002100420000000102014020020100004002020000410020100002004040422000420000002002102020404200002000200010034002000122014010022000420020001022002002004110422000020000010040320020110220002020404020004000100042004000410002020140216002000020004010304100022220420060010000000002104000405000034013000030030000002000002020000002500001102000002030500000014002405022014210100040433002100030410020020132000001420022200012000000016000000102400020400060000020004002002010020020002002120100400000400000022020200112024000004000412000404102410000000032400200002000400000000002100060004020002002426002134000000220020040002100020021020100012002004230000000405020014022420020304020402100020000202102002020004010000012420000014002202020004000020100411002004000424060004102010000520100030022006020404020402100430200000022006000100210000030020020104022000100002000422120420040002020000223024010102000024030004042100022036200000102604030000012120020000002002000400020634020102122000010000000014002400060002020004300022020020010000000406020000020400302400000400002130021004020626020420000002042200020022012004100020002404020402010104010004000400100032002120000004000202100406010020112300022006202010010402002112000100002004010026102400000220000414020400060402002424200002042400000100001002002001022000022034020005000402000020120226002422002406010200120500000520042000000020212010020404102000022126000004000004020022000102002412021020000002002024000032020104022400230000102420000400100000050024000002020020102210002400220104020002000030001400040100000006012006002022102120000000050406000002100500000004002002021000010106000020002010042000120014000006120206012000000100022002110000001404120402000026102004012000100020000006102020030106020102000421020004202420010000020020000424022600002100200004000010000420210010002026002006212006000015002020022010060006012022020424010234000000120020000702100010000026040504002026100006020422000110002020100020010002200024040000110020020004022210000400100010002100020110000002102001010000222002000024010030010420000300002004010404030502100400002002040026020400030102002620102010002402000024000002100400000200020424001000030216000124000010000100022000230004022020022000000000020404000430200402042200030000022006000001020422023020100300020020322400000426100016002000000000010002100410000224002022000022040022002420000400042400000006000000110002000104102102020404000424221020000004002002000014000022010400220006102002020424000122020124020410012504002404002000100030002024000120023000010002000420000400042002020004210000100020000100002404022200122502000002000400000000220012060421100020001400142110020004022002000404100010002120060024010002000422042002102402022004000500000120000014000002000024202002120421000022002120000006030002000000000110000000020006010002002004000520002420000406210020000001002410011000020116000502020402040220000124022004000000030404000010062304000000000402120620002424200000000002022002000424112002000120100024000422100400030020042001020004000402000220000410023002000206002400302420002700102002221124120002000402002000010104020024000006120030002402022014020420032020020022000030000100120402052006010020000004142420000002000014022421010000000000130404000000312400020202020100000004020014020422020030040000020002200022100710000004000024030004110002020402122412022100120410020002100024002000040420002020200000000024000000001106040024010402100520000200000010000024002002020020020010042500030414200020100420000500202104000120000002020002020214002400000024002200000420020420130010020404210020042420002016010004022100000100002024002400010106001024050222000422122004002000020424030022100000020000202002020004100410020500002602002020020004000001100404200400022700002000130012020400002020002000060014030000020410042202022010001000012412002004000000070106000004200022002030020000102500022205022020002022040032000420220406010004100422020004002001030006220402000001002010212100120002002006200422020002002100220404100426002406200030040000000000010002100024000006100000020102010100000420020610022004002002000200100010000000042412000004030020002424000430003104000004020002102106020000102400011004140022000020000010020426000004002002050424000004000420020404002014020420030200000004002024020002000432000006002000030000212010002201000016002000060000020000300400010522012104021426000422010400100020002002120012210006040111000000002400000020000522000522000022000100122400040006100020002020102012000104200406020400110010020020010214000400102022000704022410220006130012000424002002050002020424000002000404012000020520000004000000220520000010002502020010002002102502203020040004020120300402000400000420022400000114020022000420000204002034021004050004000524000410002000022000230000020421002102002000020004122002202420020215002400100006040022000430000002042102000404000020000420000014000004022000010004002420000200100030013000000502000422100010052000020006000000102022000004000120020202100424000400010010000002020024062402120504020000022020020000210020040421000002220400060224002000100006002000010114220420012002000020000504002100002004010126120431020000002012000002000006000026020200002000010016002424102000002000142320020404320022010000000000020000020406000102000420000001102004013004020006000422110014002524020020020400002420020400020102000204000016000000002213000100022004010422100020000004042002020004002404000523000016002126060405002000100400000600102100022022012000000020120422042000030000232402120430000000000022000000010402002004140220002400200114000022000402002002020400022020000006012024000112002120120000002000112000020622002000001420102002000400020014000204002114000006000201000020002130022624010002023420112210000000102004010000000434220002020012002004210504040020010410012020020004000026300000010000120110002004040400000422120014040106000404210002100002000000020020000006000022023400100030000102030000000006022030013020060500020022020012000420002502002420100012030006000430000620002004020404050322000002200010042100120404220400120424010020002020020001002400012502100000002124012024000002100420000400002006030024022002020404000030021000000010000000100420000200002502200106000402000120010010062024000400010402000421000126102402042404010110000022000230002000220104000402120034020020002124000002200006000620002420000002102014010000100400000005020030222400000002002400000000002322100014000424140423020106002010000520012002000000030200002402022004010000100024020000040000030022002112020400000430202004100024000002000024020620002400021000110400000406000110060102120402210402160400022002022000010024020100000124022010002022020000002004100026001404042000020404230020022500000006002002020004000400120002000001012000022004010100000420222010002000020014220006100620000100200010020400120012000420000022000504000424010006102022020000052004022020120002002323020010001120122406000420020422062004000100020000000020012404002010022200010004202006020504000000120410022000002402001420002210020120020100002305100000000420010404000026010002002422000010000400120024010520000034000206002000021004000610020022002420050020020004003002000414000400022004020104002006010420000012002000302024010020020030002000000012020000310106000023000400000100002204000402100420002200122020220404000006000000200010042100020004020404100125022002020020010404120000200402020210010000132124000002000420000002062010022004202000000200102012020000020411010002100410000002002430210004000010022420120014040400020000020004100006030020002100040002110006000024000330000100020000000002012400000400100002000126200026020025000012002000020404000406000422020120000506001020012402002424002000042020000004012022122501022400002000002004030012200404010035020000120106000004120420002000000106020424200020020520002020203504020210012002010530000000100004020004000002020506000000040402100502020006122211012004002104002004110402200422060000000020020406010022100020000106042400020004202424002220022014002100000600020002112000030200002100020420012406000400020130002504020004010502000520000020000020020002020102001420100604002002202004020004000432022400140020020004100002040020010014002002002214012400300024040200012000001004000030002000020410060402020004002022020410000500200500000421100002020420040016002104020030022200100414002020152020000402220002042422000016002104002004000020100002000200002120000004060020010400010412000224020024220104100502020000012004022406010012201002162020010000020400022202100420200004000300020022232002012624120000002420000204010000102520000001002004023406000502000020000032020000100104202000100021010020102120040020100402000400010000020400020410012022000422000000072000020004010022000404010010010104060004020002100000002700002000001024020014002402000006000404020004212020010130000024102010022200002010002420042012002106020400020003120400000020000100002026000032060020000400202006022004020026002424000200000010003000110100000420020004042104000012000404120020000002022410020400110022001000000204002120010000010006102402002002042000010004300402020004000014002402120126000000110420040000002404001024000602010022030120000200000410010006122025000002000400000006010022000422000612022400002424002002100020220004040112022004202420000020122400000100020004000002100032022400000000021106040016000420202010052104000400200002100422000002000126020400100402220400002520022000200004050002002500000004120220022024030000002021000014000422020104020020020420020606102106020024000002012400000410002300100016013424000420000000202004010000000006002020142000000000120000020202012430200002060112000006200010000400020110022020022005020004102020000500002030010002100200000024110414002020020014220000140406002020020500060224000012000024000530022400000000012420102520000002062010022022000112000421000000000100110020000002000400040204002404003100010026010024000010040003000424022000100020000400202014000204002012000400000434002120020004002022000422000000142700020004300002010400000032021000020400030102000404020202002024022004000022000400302416042404132006000000100020000400222102020001020000020006142210002004020002002122020000202020002002020424010106000401020000002000120004002504020400000020010100201024120004012002000104022500000014200402000431000004110020020004002402000022040030022100000016040004102002020100062110020502020000002400000030022004132010010020200404000002000400221404030202000404100010000004022000200000122620000000002120000004020006020020020606002004002424030002100024020400002401022400220002002420100012012006010006000022012010000204000100021006012002000004100512000400022024010002120420000020200420060000000512220420000004002100002010000702100420000000142000020000002414000400000516002000022416010400322426002004000004021006100020002504020000030120020014202000000411020420002100002021000020000020102210000002320020010002100424001420042204000004230012002023002010202004120400020020000020030222020002000004050400010422002020040121000006002002022400000400102002020604100002000022020010002006200124000402120400011006000100000000200432040420100016022022000006010400102402000102102410030024010524000020210420042102000006001020010620000026002100020424000402010000000210002120102004010002020020002400040002020004022000042002002030000100020420020002100404002204102110001404020002002020012402022000020020010402102110020020122010060104012020020400000210000000020026000520000402201400122404020004010000020400120012020500062010020002100130040204000420023422000005020400020000042402022014200406102000020400000000000004012026010020040020002020020016010000020520020004000202030400202000042601120014000124000000000102000424000402022104000000020002010422000032040304022014202002002600000000002002000006000502220520142614002000100100002022100024000000000020000000230430010422020002002020020006010000120410020404022400001400010004000426000030012002000004201022102030002020000106020200012006010404022200000000000004050026100020020002140430002424000102000327000010222024060001002024110422010000002120020004120002000402020410000000020404210000120622002102000002020204110020020422000210020022020010000400102430012100000406000004002002000400000114202000120424020002100402020220100400202004040000020004000434002102020404002402000031020020000102002006000022221400000110002404120034020200100524200102010000020500212002000420100402023000100024000126320430000000010000003004000010000020000010042000022000010024002421002000202010020020120010000406022204002404000014040002000420001000042106020004010404000722000010000022000001010006100034020200122012001000030112020420200012050400022100000002102034000004022000020004000000002424140020000100030002040002100500202004030022012404200104000405100022010100140404000022120020000220002410020000020400022420000000002004002014000026120212020500002030020004012006002024000630002100120004022000000424012400142120000020102402040006000030002502020004010000200110020000020000021004002024002420002010000000022422220400022421022020002510060000000000000522010610000000320004010002100004200020042400020002110020000403000016002000020334000020100414000620002100021000002022010422002032042000020400030002152400000002000414022004020000002020100000002104010102020402120000020400062420002006202416050024000010000000120204012000020420000200032004230004042112000402000000002020020032203124000420000000110110042024012006002402000610020526000000010002120420000406042402010104200400020520002000012404020016000002100010060500000120020404030026010520000014002003020002200022100504000000202002050004010004001020020010002000102400000002000404000022040520020020000012030000000006000100000026020006300000022006012000021000100022002420020032022502120414200400100602000004002020060106020002000420000014002020020024010200000020001000002000000004102402000421102000010104002012002102102000010226020004001022010026020422320400062000000004011004112021000000002400020006020000000020100212000002012404000420102400020000002504022404200002020624022530022000000020032400000520040000000030020020072012000004002010042024000002200002040420012000322000022006000414000000020313022100020004050000100400020402102210000022000022020005000020002100012414000002020432000002022104021424010620000000200034042001022010212102000420000120100000000004010106202002000010022020120004000402100000000000002500020400210400002020020032002100020024000002000404000200002006032006000000020020000420060000030004020400102034002002120106020100130002010420010720002406020004000200000120002400162410000404022022042200000000003520100000002004120022020200002504001002000022020000000014000121020404010002000402022020102004000420000410000426010010000500120016000004100420002000042200000024020000022402100512000404020400010122002026000200100012022006010400020020102010002120020014200102140400000000202100000404000032020400122000002102222034032002100432000002040026000020202400020325102000012000002004000406000030000600020000020026140002000022000010042400120006010002120401000424100034020420120102002000042030012100020404000203020412200500040112022004200402022420000112000020100002010004110420000006022000203000000116020420002000002004030024020002002425020402002100020002000020001424000410002000210404020002120024002004002600020100110002000022020010220002002006000004120404000022020110020020100201030420000106042120100022210422100420000400000010020120000022020004000210002002002400000200122406002400000000022006202012000502100410221000020034012406020122000000000000021004012000000020000032040504022400002102100410020000022100040005000022020020000410020020022404010002000124000420160020020004200014020624010010010020020224002000100400030000002002001100010006000400120010002200020024210020062000000004022014060020010002002424102002000400000102020000020430020000002300020006130000000022020420003100000006010000110424000204002002021002002404002400100410002206000030200022050422000000002502020604000002000024002004020000122002002506100400000000120024032004200002000401002014010020020100020006100034002202102012000404100000020422002414042102020000020002100101000000232000020024002000021520040410002024220004000002100420010000040500022024120006020424000004002400010004010002100422040001112400001004120022000022020024002000100014202404002400020000000130020004010022010400002210000104002002040100002020020020042006020400000022002620100030010000100410000406120004020600002500003024030412000022002100042020120024030004140326000000002002010400012002220402000000000104020004000020120410011000000102020004200000000402000012002504000204010002120132000224000000020500020016000420000020070520000002001400120421020000002020020400002406002024010600002020020410070420100420002002142004000400200412042401020030020104020002000002000420000024002412021004130220002420000000000500020400222002120031022024002010042006100100000400010210000000020006000406100000000006022100000004002400030120000110002000060414020400002406020600100400023024010216020400000032012100020010202402100620010000030000020002000400200400000210022106002010050026000506000000022030030004000022000001000026023020122004002420120000020200000014020004040032000400302020042020030004010006040720002002022000020004030000001402100013000400000000002007000020230404050102002004230420002420020010020100002020002402102034000007100000222124000000000522000030042000000100200002102401022404002100020304000002000400000030022000100404010002120406200102000000000002100110002425000004002000060006020022200420010300012000001400102200012020220510042003022004212000120724000002000022010024022402022000010414002104020004000020000004023000000100020400310002040420110000200402120020000406002422000424022030000000010406000400200010042200022424002100100010020020002500020004010030001420040614002000020014012020100400000004002002030006002006000320100000000404020005000002102420000222000000020120040002010404000020000606000014210020100021020000020404022400012020000026000210020022220004000402102402000102002100020000000012002404020030002102020202012002100032000400022010021000100426000500020010060502122120000002100420012004102004002004010004220422000006000400200404032626000412000000142010030006012020002021020420000000020000000002120420000200102020002000150007000022220120040100102004210422020410000006000000062420000102001420020204012000012004020002002420010402162420000406010022000026000430002000020206030000100004002020000000201406100102000004112010002002100104200400020020020400010012022004022002010002000302000100122012010000100024003020042400000124000002000020000412002000002124000400000030040220020502022506000000000420010130040002020004001000002600020000102004022000030000000424000012002102020000020002100420000000012124022000032006000000122006002120052016000020000420000605002410031000020410000026000012022022002004000020100401010404302102000004000422200500000212022404022424012004000420020420160000010024212506000002000030001002020100000002030420000004110500201004040602022020102110022200020006000004102003000400202002020400002000002422002600010102020004042422100000000404022120020406210002020620002010002406000035000006100030002300000022001004010002020400000000002002000024020002140400012000002010020225010002010020020010002020000404010420100120000404002230000004300412020407120014000000042020002000000432060102022104220004000400022020000034060404020022010002102421000024002022000004020006000400100202022404020134000102102000010020162000020000000010012406020412003120020416000400100000020200002400220004000126000420100400022100000004200006000032000020000100040002132016002404102421000022000004010000002530000000040200020126010102000427000014000120020104002000300420002020102120021022020403000022200410022104010414200002020030000402002004030000000000000400040034030000022002020000010424020002002114000106200002000420002002002020120224000022100020000204002000030404010020002000130010050002002014022400100206020000102502040002100406200420002610000500020004000202030004002000040410020000320410022401000034022104000010000402302426040006002022222024002030002004010012000000020014210020100426002422102000010100100000020006020214002000020400000302000422003000110114022020112002000520000002020104020410030002122420020222000404003004000006000100002010042020020406000006000020030000000500002527110000000420100210002020020400040002100400020000000404020020210102000425002010012000020204000402102404010204010502221000100402000020300000060006020006010000100430022404302020022024000010000002000014002500120012000200122420000426042101000004200010000602000120022020000422010002000006002122002010021000032004002020000016070300100104200502110430002020002000000004020002002420020010002004220002012000102100020000062020030404220010000401122012202002020004000022100404040200100020021004140004010406000010042000020000012402000520000100020030020402022012020420000002002102100024040022122032030100102620000004000000010024000104002400100204010006020400002620112002020006000522000400100030002500020004002006120421000420200000020000030022010022002212000000300410010000000400000100002004002120230000000420100014010424020004020020110024000400022110022002152010000400000100002102000024002002140430000000000400020206000032200520100400022000010424022003100002200000060112020002030002020000032000000420002020010404120030020200002024020024100206020020020410050000020012201004000020022402002120020204000020002402020024022100102004040020030400000002042400000024220104020404000014200106062002002000100420002202102100000004010012000420210410062000100002030402102124000000002000030004012010000020002214002100000400020003002404020000160100000004012026000400000010022500020020000002110420040000022402201000000602000420022006022006000004020022100001002000000100000504020412002020000330002000122010072024102520021100002200020004020002020601030002002000022406002102000020060020002114003404000022020020100012040525000000210002000034000404000406020006000002002520002214020400100404000002100010000104000100020002200400010020030024002000010006000002100406000200102000020024010032000402000420042000022014021002160420010004020024042004130010002424002200000000000006010406100522200000040401020004000002002020020414200002020114000020012420000402000024001400030012002000002010000204020414010022000421000002200410032204010002001000010212020120000000020004100024000020042102000000200420000420020022002020120004010402302100000022022430020004102000000122000016040204030024220000142201002000002502020104000026010420122000000000022000032302100420203120000202020002200106000420000400022100000014000424120000002000002404200004010026010420000132000500030404011520102424020000002000020004002102020400000430020020120430000002000032020404042102000000220022040004102010000020020430010002100420000202102006003006050610020420000010022020020000002006140022000002102122060204020004010424000200002104222004022400010510020020010000000004002010000221100020002500020010000402102400002304000000021002000016002404102014042400102006200006100400002002002020000622010102002000020030002022200404000204120400000020040122020404300402022402000404202004020014010000030422022001000012020004100004002420000000012002000000002002122425020000022100000001030002200400120600002000000024010002000034000104042000020004010000020422000036001120020404000000100400002022032020020006140002010520002510022100020400212004102502000000000016002000102404000020002202012500120034000200102422000006142024022004010420000220000010000020012004000024200520000600002402021004020102000004222010022400020126201002060220000420002402000024000402010120000030000524020004012406020434002000100000000002200022040023000010000400120124002002100034000000002532220000122000010524000410062004000000021002122411000000002406000400010010002420040030000002120004002500110422002006000004022000220004000420020026000126002204010002120530042000002000033000000406000020020410002100002004220002100026032004002100020704000010020400010004000022020400000022100400002420062210000024200102002426002000020400040033022002100414020200022100000024010002020400120414022001020004030002110005000020002002030004002420022424060012000020220010002002000012000020002300022026110020040020000010200002020404010026100400000220020004202002010402000020120000042120102100000006002422000500010000020005002010000020000230002500000002020400120420000002002012020000300422002100110010020102120204000006000410000200122104003024100022020420000010000006020000210404100410020102022000000004010012001400122206012020020402042000002020000000040500020402010004002620100010002120140026000022010104000220102024021404020312000400102000062002022000201402130622002000022120000022020000001400020500000000000032010402100420002002062000022404112016040000010414002100062000020000100420000202000110020004102011022000002014000124000020012000010423002002102406002404020022022424000210000120020100000400100430200020042324000004210006000020110004022400002004010006002020060006020002221004040210000024000032002000020404000102100402020004300104020000010022010422100010000020220004030426100500201000040000022006020110000405002420000000010002000404100020002600022004003004030426000120200000042022020404013000160000000104102000030020012002000402000201010400120014000022000022002520122001000004200026000520000132000122020022010002100020000200002404001004000006020020032010052224120400000426000021020002000110020404012022000404122712002004000004020002102000200000002400032006302000020400020010202500000414020122000020050004000104021400150002030400000104042302010006010500002520000000220400000024102000002020000214000000020006022400030422001024040100020106202000032620020014002000122404000000000420000024100010031002010100002420200030060000022030200006102004000500012132000022000030002402000012002404020004020000102120020000002400002500100404000423020004002024030604000002120404012400102100000400010010020024220412042200100434010002100120000020000422020000000420200420002210020000102004000203120410002000042000020404030012000022020006003500000012000024100422040004002000000020040102000006100030032424022106200002000421000400002000060024010004000400100210002400022022050002100400002502052400010424030400020021120012202004000006000100100006000700002120000006002210000024100000042126020402222020000410002400020000030204100026200420100000012100020034002402100402001002020134020400122002002000002002002020062004030002102402002600000010220502030002000022000016062020002004200404100006000000210110020026100010000400020000002102002036000106000524000002000010020004200420000420000030001000000404020002102024022000002412001006000032000400310414000020000006210122100033000020200030060004020410000424060000002102020120000400000400010000022102020000000012020406000410222104160024030002100400002202010000001020002000000424220400012100010124200000160430010024002010020200010002010000040234000006022006010002102020001500102000000404320002002401002014212000020004000022030404002002100100021404010404000420022014040424120400000000110220022000102000010100000002002002040616002020000024022020102422010402042120020004010000002422110014002000020021002400222120002004122012021406012022000420000020042500022434000020100432000000000500002020002402020420000220002100200004000002120000000400050004020006100006000005000010010002022006002000300420000222000120021024142402020000010430000002020400200102000420002000002014022200030100020004100000000504022430020002102420010404002010000004230010000124002500002026020422010006100002040000002022022000100000000520020010042200020016002022100000000000102100040004000026001020000110020402220404010600020036000004040410022000210002040424000020012000140626000500300422010402000100021000000226010022020000000100120010210020120403020000002004000404100102000502000234032004000024000004000424200002102300000000002002000622100012200004020000030002200434002201102016020104000002000420120010040000000024002402100220022020122120000404012010000000002010000102220024040000100402021020002420020120302002020421000010020404030400020406100404000220020100000000010414020404200106062000000004210002002523002404022000030006030030003020100012000002020106000004100420020004042004020426000002030000100030023100030026012022220112000400102000000004100604020004000010000700022000200002040021010000002522000000000004020020000214002004202004002202000120000400062002000000110004000403100414002122020105000002120410000600012106021002010212000020000030042100020004000020102424000000000010020002002002200420000402002420110020040026102420010002000010022404000400002424020130022400102000030004120000000200002014001004000020000420002400020120020104002002020404022020000500020205120006021424000012000002000412030006102420200024040010000004200400000400000012022000130024000402120026000402022400200104040020002422000102002003020020200400120402000020010000010006010020000420000612002000022414002026102430000020040300022400220022030020000000002120000004010102002410020204120000032404002012000026000000042000030006222004000401002420100104000020002422010404012010002000122014010020000410020020000402010004210502000422100012023002120000022000100424000200000500002020040422000502100400042500022024001002100030000004002410022002020404022500060210012102000104000002100000200000022022022004310006040420000030000000100430012022000426042104000020021520000102020004020400032104100004200402102420000000112024020024010002201000020410020502120016030000120424003026042004020004000000040601022010000402020424000002000032040000000112001400022002000420200014000000020024210006100622000002022404002006010006022020032405002000022004000722000020000020040100000006320020000600002114002124030014000000002004000001002004020000042020000400202012040304122400200002000400010022000024022000110400030420100320002000010006010424120400000004100420020004012012040223000002002402020004020002300024032400002012021004022400000402020410022125102000212002110121000000002000060604000000020420002210020402220100000003030430032000140110000004020006000422000012002000020002002020100520000200002002020004000004002400012010042000000414220002122400000420102006002024102012000424140412002104002004010026030020000004000222000420000012062421100420202102012110020006000420000000022004001502122000000026210104040002020004012400100520000002200030020006002002020404000234010100020030000006020002002000062100020020232002060004102016000102020000012402122414020000000000011026000002002420002010052002020100000004100023000000102100040006000400011020002202002000000422022122102400020420062404002004202002000604100010200100000004000006130422010204002100021400120202002420022400060100000024200022140420002002032004000406100412200024000016002400110000022000002016000000102104020024002422002400020410200400060406010000020030000021002004020004130200000420000012010404020022000402120430010000100120020022010014002422042310002000120020030120110124000420042000002406200000002022020400000004020400020002200410000024000522021104012224020420020032002600020004220000100534002000000022000422130002003400110000002100000014040002120000020004012030020004000022000200000000002400022004012000022426000202000000031404020000020500000004002100120004000022022620000020002110022004000002000400040110000424000010020002102030000400002200000006030126020021020422001000122002002106010000020200002104002006000402002422002012040022030410201402100402000420002004000420002002020504002010032000020004000000122424010020060000020100300414030000002000022000000004010002300520042000100014003424150002000000000010002400020404220020130004020004002102000004100002002020040220002000120004012006020424202020040000030004100406000021000010220120120010000002100420000002022500000002000422000020002414040000030024030402002000000104002420020600010010000020000630010000020006020100100400002404002500000026310030050420000400202102102024010104122520000200020002220000022003000420000010022022000024001000100007000004002010000106002020000022010610022000020404010600100000000000050024020022220000020404000010202126020230000006000422002022102106022404000202000402000102042101000420210002000400000000002034002004000004020520102010012120030502042006100000020400040000020004020014010424102434000000020004002022100106000202020000013104012006000022000010042500022004002020000422000024100100020402010002002420100100002100320010000306120030000004002404020402102422000021010032002000000014020000100402000120000102020026000022002404300020002204100004010020000011002402022002060404012102000000000206000106022024020000000420021002042104000000220004020420100510002004022404030406100024020601002400002000122000020520000010000322010406200422000005010000022420022024100002010400020010022004020030010002100022001006040202020100010412000401000024012006000010000000102020000420002420021006010000002024220114002100022016210004000600000020102000020004002012200400100010020000120424040000100424020020060206002004230002060000002110000000120020000006002400000602100000210024012102002420000004020000020424022002100430010002022112020004000400210524020206002104020024002022100404200000012000020400200002000122000010002402032004000400122410000004020120001002012404000020010020002000000002211002100430000100202000020004010416020022020202000100100104062020102000002000042120020400000002012400120010020500022004012022000404000200002000031024000306000400002026040400000002022002110020002402022000002220020010000400010210002406320004050002100122000002120410020004210400000421000012002024040106002000100402020600000400021024102016020400200032042002002004031006140220000020012004042002100004000020002204000106000014020005002420000000000510020000010432010220010032002020022405000000120420022402002000021020100024000402120010022022020104200100000410000402222100022400110022000426002304000000000002010406110004000400120012030004200402000501002000002020022004000006110000000220102110021404030000012420020000002422000014000400020003000004002024022006012004000422040430010000220004000622022426000020030500020004202406002424000404021100100200000022102430000202002000020104040110002004020410042100022010000400020601002000102022000004020400200000060214002000000024010002000530000022040004000004110026042620000030000102102030000402300430030200000102201006010016000420100030002000020006030002000022000004000020030604000020222024100210002000000002000002102400200004002500020420100002000424000020022006060015020422002400000004000000023000030502020020100024042020100014202120100422020104002004020025000002010424000000000122220400012200110000000402042005030004020102000007000010002102000314000002000020022000000106022400012402000424100010060000020400012000002620000000302004052004000106000022000010012420100102002006102030010026002103022004200000000400020010000100020006000022020500042020122000001024000020020400020012010204010004200024130420002004000502020400110006000420120210002004002000030400120420000002142020010420010422000221000410002100160000000400022426042500000002221006100000020402102010020120000004201002020426000000030010020420002506000420102224022020020520000000100400011004002502002104210002020000000014001004022206032000100120020621120000220402012000000400000016040100020034020006102400002400002100022006010026010500000400002502002424020402120030002020040404000000300112002424100002000020030004000026002420000006022010021004002010002020002434042020020002012400102021020002002002060004000400000400000620022022020404000001010424000100162200020024000400020022000110200500020000030002100002000004022030001024020012000420100006050000110006201006140012000102022500000404020024002000000030002022000404010022000400001400022200020000212102040425022012202004122424020002000010000020000130220000040006000420000000002120000014010404100403022000020020000024100402003020000602000406022000020200100420000000002110020404202022000502002024000022140026010006020400000522002400021404010002020420010010000000000002220002020004000020012124000006020022000020002310000020120024010006010420020004142200002400100000002526000010002100020030020000100420062224000104020000002002000004300410062401030002220402100424000000020410020122020010000400022001032104000014020002100420002406152010002400132000000004000110222402000404012000000520000200002020220420060012000002010010002400002104202022020435022402000100020005002002000420040222000020022000000102100420200506042020010002030106002421020010020000122204000022102010000002022100000406000230000420000032000004120024200000110501000404002000002004000102001420000400002100220014000000100424002100042704002420010012000024030100022002000004010406102120022000032010021006010400000006020402040002000000200400120020000000002104020200000012022000002014002100020006050226000404000020002014020404200000020502000034001020120010000002302420010206002000020106010020010422120016002004020424020006100021020002000000012004012024002420100614002004020100002002102402000400100524000404200002040004002010002104000210010022010022000020000002201004002602000020020020040720100034200402120421000000102000020220110002001022010612022002210004010004000404002004040000020020032402020401000424012020120106002000000422000000002106001004110000010420000400040304120400012004150400022002102000000002020502000420040010022004002004040002100030000020020020020004000416010002012004200020020004000102102404002225002020020006100012000020000032062402020000000422102424000000010114002000102006222000122202002500000024010000100422002400042400020002002104040420000014001500020104020000100422050220102124021004000002002420000010002000030430000006040422000120002000002220000402000024000210030002020400002402122000021000060710002006010002002420000000202020002404020002300120040400102002020402020020000504002010042006020404220402040410030004202000020404010000200524000012020400002000032004100022000000020004002420210022000421132000002500000224000002120000022206100400020024000026000000020032040100002006210400100420020000000002060004100132000100002030000102120002042006020020000020062100022404202002000600002010002020120401010402100020020420002020010004010002002420000410000100000504021002000004000000022420000204122000000420022614000122000004000402120414020420002002030004102004000621000012002004100024000002000420000200100520201100122002030000002004042004020000210022040122002000030020020006000012000024032012002100122006000404102400002404000310000000220000010402002010023102020414010020200010020003002416033004000002022400100012040420020120000000002421000102000110040027000012001420000202002024120004000200002020020100042012020004010400020000100420022000000014002020120000000000102102020404010226000424000012000500020004202406122430000004000010020000020004001400000220012002100102000402102402200000042020000024010426002002000010002400120406020022120420000600000010031004040130000400120014022520022000000100100620020002102502022200120002000424020015020100220020012400000424020002002002000000200414040021010414022000020402000422002424010200020110220000110000000422000000042004020026000002100406000020202000000120010102000424000014002100100004002606100400200022040004000002230402040420002100002020000004010404102122000200002410221024040130000002000422020000030414000020100421030000000106022106000002002000100030002426000014010022020122002000142000022404020406022020102030200000000000000006100424010200102120001004000404002420000510022000000020012022040020020400100020022004100000200402000032000120220404040022120000001004040703020004300024010022100000002004020010010000000410000300002404020002052004002420000004022204102006020022100402000002002104000004010402010002000230022102022010000000000426000000040000030024100022000005020012012000010200002002000420002402120500221000110002000024110000000004020020230402140401000400020014010224010122022400012214010000000024020100002020001000002530022406102010020120000004002024020012020022102500040620000000021122000002000400200010020100022404200026122034000000000512020004020402010420020206020002100004010020102422022006002204020024202004000021000410002102060400000000102420002600002100020004030030000404022034002000020400000000020405002000002002060024100424000522100200030000020132002402100000002002142500000024000032000520000510023400022004012000302030000102002422000000010206020024020020052104000006200000040000010020210100020400000006000402100010022100000404040402110522020002040424020000200104000421100002012104042005002022120400000200002024020004020432000400000512042003100016230020120404020004002000010026120002000420100400002400020026000100030420000000022010020006032002002422000030001100042000030400100020000000022400200106000402020400200014070000020504000020102037020124002000022002100000200426000110002020020012000002100410000404000020020004210006000402002012010406020724020100102020000200020020021000022000000424002410002202010014230002100020020402202010020004020016000124000224002100020404020004002424011000042102000004100000040000122010020000120004010006200424062002100000003020012022000402000004072500020002200102100630000004132500000401010400200420040010002024002400030102100002020000002410020004200004002025002012002000020004000422030002020200002500002404100002000522020102042206022004011102100300000000020000020400012000001420000620022024000026020226102010202000140000020004100006000020000000000102020204012420100402002004102014021424002002020400000400002100000022200002000403002000102020020024030000020400110034000000022006010600100020002020052020002002010110020422002010002000022104000026000000040204100402020004012020020020120012042100020004212102100404020400000024000006000002000420160430000004100014000220030402010400000102022102210412030424002000000000040216000402000120000122000000001420000400000026200430042100020000002402100624000524202100060022000402210402000214000020022024010000120430022000122001020020200022000400102024001100000412020006120420000004000110001002040016002000000012042224000004010402100220000400100420022406032120000422020012000020020004000022102020000020012524000004000002000020000514202100030000010402102024002200000002022000100002020400310400060022002006220422140421000000022010020006002000212020000010002400022004012420120522021104002010000004020022040401020014022104022424000002010024040220012100000004000402000004200130040501000012020002002431000400100002050004000030000400000202002424022504020002102020020000102102020000230004000620100414002020030010000002100106000204002002023004130312000424000400002004122000200020140400000002002402022000030016000420000202002100000024030022000430000004160600010024000010002024000030002420110514000000020030002202002104021006120002000500000030000001020406211002020424000020000010022000100004002000002010020100220010060204100420020024042310020024200002020400020002000004002022010002110022000422122020010006002000000420100410052102020100201402000601030000200504022024110000020420002100000402132414010402120502000000060000002004212012000000100000002120100204000024000422000402002000023400150020000020000014002521020000200000110420020022002000060402002022002500000214002000032014040006002400200000042402020004120020010420000012020002060002010504122400000000002404001020010202000022300004042000120404020002140030010000002132022004000010002024000010000106200426020002110004020004012000020404202002020501022430020102120024002002100432020202000012003120000002022424000100000204000000010022000410000004102004000304032100000400000032022020020104000420100420012000050000020024200400000622020010003100122004012026010400020003002004021404002102002420002010040000020020200000140620000400000522000000030022003000120700002400220000030026000006200020100010020004310024020423000034002000000404000502200412000004022006021020002401000020000010042100000014212006042106002000000410020100000002022424000410002004002014000200100430000404020005020002000422000020000100002020062400010004122420000200002006020026060022000402100030052100002406000002020024020000222514002005030402003426000230000100020002012006110420000022160000002006020010022420002004002404020024002004100000010602000100020000102630002506102014002001020406200100142001000000102000060020010010000426100012002500220004000106120430000120040102000000102002010400000022022500020004000402000410020200002020001404100402002022000410042000120102201020022404000002100100000404000002020004060010022000030404010200000430000002042032030400210022000424000010000004100414020000100406002200022100000004030021000020002410042020020004000400100100000000002030010004002004000020030200010000020024000002100410022000102500020120212032020020020400002404000020010020120122040024000000020002010002002424300402000600002104000006162430000002020000020026002030012020000132022500020400032002010520000000042224020404000020020601100400030120010014000002120402000020002012021024032006002424002010000402020000022400140420000406000402000024010002220020000010022000000106000406100020001000002520000004210014000022002010202024000606000002112400020204000012023006140104000000000030050000130006023006110224010124000500060000100006000420020200002000100000010420020000000502002024022424000120000020000010202000022016000000200400040404002100023006020012020400000400002100120006000002000425002022202404030404002022020424000002010100100012000400020420200000042110002102210006000422100110000000020026010500100006020200002400000100022000020420020014042022020000200000102400022020112102020404010002000422100510002004120014010002102420000026020220022000220010040001000006003020000402020022100430030200000104022400012002002000010024040000002004012020100420020400302000000404020012000004060210002102000414000322000430002000040112000004200406002402100010000500062420002402100400002400112010021002020100000022020010002004020104002002102007000004202100022106000400030404002232002402020014000400100002200500002004020404010014000401100000002104120010002122120420000202020110020404020002000420000022040106012004010000102000000000022024020200100002001020040410000420022406000000100424002000000200020020220002000500012410022022040002000006000120002400022010012024132020000404002010040100020020200002100400010022000430000020000004221400060614002000022404010202100020200420002030010006000002000421000014002100000014000002100002030020022100001024140016030020200012002000122004212000020420022000000000022500010402020420100201002020000024040002020420030400052400020000112002002404020006020100000004010420302100002620000006021100000522000520000010002006020004200000000434002002102500020424010424000502000220000000002000052202120430000004002000000004230126000420030012010000000006020002000020020504022100220006102010010002020112042300020402000022100400000000002424030020000002001422020030000504020000000206100024200004040124002000312002000004000430003000000204020022102420002001102020001004150400002020000010022422022004200000100402002400010110020024002000000404000224002100022024052002000412000420142400000004022002000322002020022006020100002002000024002000100104001006000200000420130112062020120400000404102215000020000030030000010420202400000404012022020504000106020400032024002504022000300022000022100030002000030004030004000430040202010420020020020016000020002006042302032024000000100021010000002400020007020402200024000210022000020006002000102020000404140030020404300002000400002010000422020104000002220430000000000100221000020202000402000116020100000032010002112425000004000002002000000106022400000610022400100000000022010020001402142002020506032000020020020010002006000005010002120400002200002022031006012222000420020410000100000420200100120424000000000120002600020016000020000020000002102014010400000500020000060400020006002016002001000014022100060504000402100026000004002132200124100002002400100414002220020404212022100400000000002000060404010100002004140230000004020030020404102024020002022310000004210422020422100000001020130400012102000420020002102000022004040004000420000030012020010104202020120021012420222104000004000012020406000016000002020020000406100420003004020000020000010406022621012004030100000100020002100402000200100014020024002402000002020020040520022014210420120620000000102010012004000000002402062000022100030002000002020400001100002110020004000006002420010004020404020000032022102400000302000400011004050522020020202010000000122004000102002032000424000020060004010010013400020122002100020004020402120006002000042024000020300002040026020002012002120004000402100004000004000512001020010002020420000400022002000004210002022413000000122400020004100512000020000204002000000404000025100424000024142004020404220000002402100010200502002014010000000120020400012002003004000022022020010032040120022000200002100431020000002104022107000412002420000012022000030000072004100134000402002000032000220430002405102012002520020200000022100400012220002022000006010020000500100010020122020014032002130030000000000010060422000002002024020600002400200106000006120402200100042004000024220002000024030030021400020206012004000424000700020000220006012002000400000010002200120124002002012430000102022104040600100020000420002010000100122400020002100430001002062030000004000412000401100410200420020100020024100020000300002100022104112202000400030000042006020002022002100114002404000004020204012020001420000010002004200020002002002022000004040510020002212004022400000024020500040002010100102420000200102420002006020412000520200022042020100110000024102403000020002100020024020022000400002214002020000420010002000404020000052206020004312020000420000012020420020030000002300030002400002100001006020012000020022412002000120024010406162020000002100002000600000400000124000214002004020014000003002400030004100400002526000006000622000030202004002034020000120434000204000014021000010500000020202022050102102004201022000400020006002004020024010002000020000630002400120004040020110022000002002000020426222502000400020010001000002604002000010000000000022112021000000402032020000110042402100012030006020025002500002020000204010006202400010214030100020004002504100022000020062100022404002000000420000010002002000022002022100402020021020000020404102102000104002010042100002434020002100420000020200034020002010004030420000600000026020036000024120422002002042400032000110006000025020010001000000404000400100422060202002104001004002420000000100000002320120000211002000020020400022400000004002012020420142010000024220406000002120420010424102122000120210002040120002010022020100004010402100000020200002000200004010020000422002414062000000120000000120414000404212100020004000002030020060422002100020404030204000414202020060003020000220006022400020000002102100200000006100030002000120000221406012000010022020012000000120004212006000020000000002030030626000410000402000000000124120000000002100424022020060102022004100002040404000012000102122000000002302400000624022010013004002201002520100014002400020024000022100420010000002500020004000004020424110022002000020016000422000420000420002200002026010022020005000010002000060014022406000430010100030100020420040402012424000100042004000004200000102021000004000404022002022006200020040212002122030004000001102406000404040114020004320010000406002000002000022600010100200430002100122012023400110622000400000024000020020000002006002404030004002102002024010402000022120610000420202004030002100014000000042002020004000020020021000034200000030124000402100402000220000500021006000016000424020010040000120004200020100720000026002000000400012110020400020220002026302004000402100020000102102214020000000004052020000514202102020024032000100420022220112020030000122006000404230010022102120006001000000432000000302102040004000420000022000230000004100002010002002400002100040400020004030526020420002000212000020006000002100000040000002420021400112004010400102002040102020420200002142501000020002000000404000122020420000032022000022034000000120030200004000304002004202000000220100400002026000015010002300420020404000000003000010126000024000012062120000006201004150020010400002102000004000402020400000030020120000004010002000022000002102000000020200102020406000412010500120130022002000010020624022000200000070400002400000032040000000006011022100020000402020024022104030404002420000200002000020434022020110002000404002120000404010006010720000010022004020400010006100424000202000020013400100002022004020000002600000004220402100421022406020410000204110022001024030214002020020014000400102520002000040016020000002102000023020010000000062024000122000402002020010500000004000002002422000014000401120012210400120420020004010000002004000020000422020000002004030424040006122010000000042100000004232020010424000010203000000024000022100012020600002006022104100002000420100000050102020404000002100200002006200100022400020010000024000010002500000020050002100522002000040022020424002004000321000030022000002002000400032420000402102000021006100010002406000404022400020026210000000411000100002000070224002002000420100230002402022002020102100420201520042400000002000406022020000014002100120004012000210000000202020000020404100424022402020030042124000010200402102616000000120100020000012002000424140010002000020004032002100414002000030006020000320000060421000000020022002120000024320420000602020024221004012000000020002024042500020000030020000405002004202410020104000002022400002010002020110014000226020022020420042106020004110004020420100100000020020004012004302032000004102000001002040402020400000006002204020400200102102230000000002100060405020000003000122310002120020004010000020406003400012000030004200010000421022010012000020004000422100422010000000414023002000202000020110100060400100034201002140432000000102020000126012002000002040010020500220500020400022020022004000122020004200022010404000030002104060226000006100420002000102002010400022003000420000000010200122000022006100401000022020100002004000002020420010010000004022004010000100404020004040422030004230410000420102402002102020002020022122024000604102100001020000000000420000400000703000010210402120024002000220010060002100102000020120620022100002024000002100402000000062410002504000412020000020104002000100010010404100402040220012000000024000012020004200030032000020114200002040020000402000100022004010000000420000112000102000402010306000020023024140024002004000002000421122410002020030004022022102020020600102122000004040010000120002530042220000414000002002401020000020000020020110002220400022010022100020004022007002404010000042100020000000002000620100004003100100004000022120410022004002424023404000200000024210012002020000006222000100421002000002002020400022016010400100600000004122024050026020400000020002012020420010002002004000010200506022421000002100034000200012110023006010012000420000410040021000024012126000004020002100000020206100000000122000016012000020000000402000400002000122100000504300006020402000430200422020024030002000102000224000424021006012004020420202000002004002104000006100422020400110400002006000020010020040516000500030000012024100420000022042002010004200022002000100030033500020404000020200420000022000110023004100002020422102130040420000400202002100424022400002004000006030404000420022211002004020010000020100002010004040102000006310412030524000000002000020004002000100410000200122004021404040002000422200400042402122004200000120030010004020004020000010402200404110420002000102012020402102020020500002030020404030002002421020000000100100004000424100020010002010100020406122002000502020014000704020010010002000624000020002004030420000122001400000214000100000100020000122404000002002402000024300004042000020010002000020002010402200120000220002012022006012200000420000410002104020124200400120412000000102104000006010020001022000610002102020004030000000520200020040020020002002002000401000010032024000014000404302434050000002000021100000022010000200016062000000404232000100006022022002000030006020422000404012010000020100102000102000422000400002104020020200006040620102002202504022000000002122430000221002000000026000016000120020002060104000004002026100021000024102100040104010000002402000210000020020000000402120410000024002400010006202102000601000030012002120400000000110420050000000012020020010006022400000022002102120014030122160422000000002010020024000424000004022210000000202404000024100420000402042324020004000000002600000414202002122000012002020134000100002004001400030004020420012000040006022406220402002420000000020110000004000022002420000210022420020022002006100120001004002402020000100000000423000010001100020420000002100006012200002100020006050022000420000100002600130034010020102420000006000422000000130406000420002602002120000004000102002030020020042010002004020012040200020020002020110004032002122026000400000000201004020412000406000034000400132024202000040425000022020104020204000402030520002002000002020002012002100434200000140022000024010002000402102010032004020102000020000420020204002010022000020205000426000010002100020426001002100502000000102020022204000004000004000010002500200004000022102420000002000120000400210410002020030100003004000004030000020420000004000420010504010402002024000412042400020004002000122424010000002104060402100020200000000230020102020404010602000112000402062014020400200000060520000010000000060030000004120420000200022506200126010200000420000014002405000006012000100121000422022000022004010010020424000212002102000502020002102000202000042204002004000022010420002412000100120404000002122430040200002014023020000100022400020002042122010000200022140400012400100100020001120406000000030401002002030014010000100400000022042002000104302420022001000014022100022434002002000400000020102400020004030026010000302012060700120012210102120030000020002400000006000002020120042210012000120006000422000020002404140110020004200004002402030114000004020004022002000410000020030422021002002122000422120410020104002024200424100410000020000020020004000402001424000200022104000002070004002420202000000210002404122012000021020000202102020404020000300420030320122120001404002002010402030010002004002400212020000024020000102402020400110006020420040016020400000000000202100420020004030100000006200002022402000114002404020000010006012032000004002020020004040022000402000024042004020524000002110405000004202024022200010010020020100010000004022024012602100420000100040000022020110112000624102004000100100206002002100400070400022400021006100002000122000410062122020006222420000500000400110000000226000002000420120210002100020506000001020010002404062100020000230026000424000030000020020000010002000400020302002402003004100002000420000010042420000124000020010020000006000110002400032024000420122004002104012030002020102400200000000400030004200006000400000410202002040014020022120006002224000100222000100622030420120010040002100000010404100421000002022410030006102002002022000410000000020404002000100026001406012000020404200002020400000414022104000004010002200420040020010400021004022120022420000010000126022012200002100031022000102104040404000012002420002202022000100404050102100014020400002422002004030000000201100030000002000006002002000010020200000502021426010012000424020112040105000004210002000422000004000000020020020500202420100004022020022014020400102400000006042000020020010012000022000030003402062004000024102420002204002020020004000502020402020020012200020010001000020420000100102100020024000026002424000210020000100004010002110024002400122004002000200102002021020412000020122104000406100024000020102120020404040400000422000030000220030420230002040404002024000022030204110012000400000000002502220004000424100022212000070010002020112402020420000502002100040024030506100422042002002000221004020022000004200014060000020006000002102420000022002102000123000002030000000210002400020016012106000002001002000200020004212420000020100002000520120410000102122420002420002104201000020002000402120004042020020024013400100511000000222000020004020010001124100614002002020004000000000430000000002002020104200026000420020402002404022624012002102100002000020004221420010114002020000002070400002112200002120430000004002000022006110004002000000210000100202406010000120426000000142000020004300010002401000410202020140000000020010420020222002000022404010002002520102010060400020020210002000620000102022424002006020500000006000412002020020024020222100004001002002500020004122000020424100410000106020214000400110516020200022000000020002020000024002030052102020004020002000436000000020500060500010006200400002104002000000000020002100022000000162000030002010402000020000014002000020214022004000404020000002112001020040400012100000012002020020004200124060421020002020000032004100002000422100200010426100000000002100430200406062500000004020022000502002010002400000200000402102022000200102422001004010404000420000030000020000026200102120000012020020104000024100002010420022030002504320020010402112430000000000001020004000002040403002004012000000124000022120400000302000000022004012004002020000412022000020010211020100020000006002002030404110130202400020200002006122424000002000412000000152102000004230002000020002410020100020410010404012504002022020420001104000006000420010010002000022400002402100005020000222110000002012002000020040212000002020434002022122402021020000400030004010122020003100020002400120004002004100400042200010124021002102004000400020020042100002016010006102020000400002004020404000420200422000202002100200014000400002020020400102110020002000022000424100014002020132002012002000422000100020000010004020102020424002010040122000100000000140424010000002126000000010412200400000210020000120404030002100022000000142012020002220000000500020000000004020104022402300410000424002120021004002212000420020020042406020004200002142400000102200402000002012006003020000034000124100104000023000420020000040402020404000012010024020010020500022016000000122502020404102020031000000002002500000414062100120000020006020001002002002102020224100002020022000130002022022022050400000424000000012214002024210004020021000400002020000206000002100034000202002502220004010404020424100010042107020404000002100000002000122000002404000000000420002030020400022000002207020020002000040130000402200406010420012002003000122000010020100500020203102010002004010016000000000012020120022404200020100020000402302012000004120410002404102015002000020004010002000030200400042000020004102102002520002030020502020404002000120420000600120120001024010600020022230000042400020404010002040022000104020032020402000030000420142030012100000006042002100410021400020100020006210006002520020010002102120020030022020404000222000414022400000102002020002004042004000026200000120401000000202020020020000022001122010600002020000014030000100400002004042004020402300502042404010030022002000004000022100020060000000110223004002422000004000014000202020000010006122421000000002420040020022000000420000014022000030002000602102020030020062100020104000000000002000112002000000014000402102120002600020400032004010004000420202012000000002424221100020422000024010104020001112006000420022704020500002014020022100030000000020204000104020012000027020010003000020200000000010420032200100112021004000402000404000010022004020004002402000531022000002010060020010006000422010232020104002110000002122414000104042120002020200000020400000012000004000006010002302022000006022000030006040404000420102000012100120406002022002401000000102102020424002010000420020432022000202004012004100100000000042020000000230406020421000400000500040124000102102022002200000120021022100412000020000012042500120020212420102720000400000030020204002002200404000000002026100102000002010422003000002404000004220000020422000116000402000400030002100420020220000012220006070012000420300412042000020004000124002220010000000020002004100020020400040234002100020000000022000410220400020000032004202022020224102000022100032004020000102400000002020100021500020002000400002420002002000004210002120420000000202414010004010500202000000210022000020004000421120400020000102100020024010032040002000020002400020026010002020424020000102402021004002402000020000430050400100002202000100210000100002004002104010402022420022014000000120004050026100004001026142000020404220010000021010014202004060000002402000000010204002120000420000006000400000410022102022004030002022424002004000002060000100410020420000200002122000004020422000420020004142214020404030000010420000430000400022007010000120022000000000026201126000020020022100014000500020000202002000422000000010110022006010402022420000202000120220010000002122410000024042214000020000126000421100012012000000404022006100010000600022022000404000000002422100410042022020034000000100200020400002400020004010022200400042031002402100400002004100024010022000302020002002402000420000012002120100004010004000022000200102400003004100100000020020430040500002500002000120621020006102100020107100002010000040034022404010002002004000430220000050000020004010022002406000034002020120002000402100420002002002002001024010220000420020010002104022004000020000023000000202422030400100014020400000630002004030034060002100404010020000102002000312002000200100110020002020404010022220530000222000012021400112202000420000002002024020034201406100422002000102400020420020002010120000004002100020004050200120400000020012020020006300032000407012000000500022014000004000424022000002102020004122032010400000000040000022024000106100400020004002006012002010022002022140210002400200404000402102022200400040100020002330000010424002520021120020204002020110400000024002002003004040002020100000030022400030010202002150410000000020100060020002002002404000600002402000000010002120420002406062000020020010000000021000400002100020506000002120400000300000114020004000012002000202420002100000404210002110522020002002000020624002406000120120010010124122000000206020010010000060020002024210000020422032010200020120006000002100424000401000000020402050024002420002014040206000004202002120400020420022110020004000002000400000132002000000036010100120402000000000400020520200002020621000004002000100004020002120430052004002000221006012022000102200110002020002014230004000025020400302004020000022032000400000410000102020426000104000412002000042514022020002400000620000020000106020000010002100024002620102004002004020536000004000012042400030004001022140022000004000402000004010004202420002214002000020000002000100500020400102000020424310010060021100032002500020014020526120430000200002104000400010402002020020000060700000006031000000520000000220000030006000106202020000220002400120004000200132420000022040100000402200422000404100014002004002004012022000502002100022000031024010402000424000004050000022010002000100024002402012110020004000012020420100300002020020004050402102120001002062010020004200000000620020030000100040430020000102002000404002502021006000022030024002002040021000004210006102212000024010000022024002006000424022003000020000010000220102420000002002200020404310022000002000036003120062004010000102520000600002004020002022002002400120010000424032406001022010601000400200104022404030002012524010210000400120000030002020024000000062420000024200410040022000410022000002204000122100024000204120100022004002426000420000010002101000024200002020410000004102002000100100002000424000430010104000020022000100410202000000100022420020012002624000000002004100014030020100120000202022000021420110106000420000004042102022004020000020620022020002100000004000012022400040030002106000004002022000520002004042612000004300502042503112030200402020000000400120000030002022010000004000006000020222010042004020020010402000023000022122000022000110404020020000214010102020414000002120402000020010000020006200000000420000510022100020434002406100420002000000004201002040020000424100012020100000102200002100420020400022004002204010024010024000214002022020404030220020420020504040010000004002012000403002010012020122004020006020400030002022106021400012404010520000014022000020000212102100400000002000400040224020022000422000000000000030124000200002010020004102500022004210000000420100024000002060226000022100400020004102000021004010006000400100010042606100004000402100020000000030120020401000002200020120320000500022002010002120410020002050030030004002002000026000430022122020000000000300424002000002112020104100002000000032010002404100014210020000420000022100000060004032000002402002212000500002024040002000420001400042520000004020002000420020114002000022002010002300024020620002000010000002010000002000412042000020514200420022407000004100120020022100032012020102032000400000404000102102024200120000006000002210102000401100020003020002004000002000400022604022400020004020012000024000010040000020016010004100523002000000012020024020400000100060600032100000004002003100420000000142101020024010020010422000010020006000000000406120030000220002006001006010232020402002014012400020426000022100420000000222110002604002004022402000014002120020400040520110020000400002202020004100112000401120016002004022004000000022420042000000122021102110010000420000406002020000000230006120420000404102000020200010100000020050014002002020102022000100420010020142320000004000402010004022000202104160010010002020502000202000400202000100402020402002034040100020020000002100025000420002434000002000022003422002402022000020404030006100010020100042000000104210000000425000012013024020004000100302416020000100024023404030000000420100000002100030404010006100504000004220000002020020012002420010202002000002104060002102022030000002100020004000412000124010012220400020004010420000424040204002024021424020010002400010010012500020100202000000416022002002100060004002000000000002234000102020002030200110420000420002024030000200414002421000010002000020006000020100022000302002500020004020004000404020010042004000024000402122600000400020020012006002006001020102420032002020004002006000424002006040130000000310402040020002002002100000024020402200500000000022030020004040022000100000014040020100014220404102003030000002102020106100002032400000210022000020004000000000420001000022410012004210026000420000006000102120020002006002420000220100502003004040022020420200012042020000400010400140000020020002004020604002022000420122414010100210004000402120400000000002100020026200010000426022110002000100220010022102026000201000002020000010400002404000400062100100004000402102000000004122024020000012400000422000210002400222004010400000420022004142001030404020002000420100030002002022500000006020020020000002100003004000206022024110110020220122010202002000401002022000002000204010102001422022216002404022000000020110024010404060520020002000000002022102010002120000424020002100406000200002000001006000112020420000030042006022004200402000430002000020114020000002402020400010406000002300036010002100420000500100402022104010502040024000410202020000004002400100020010220002122020000100002000400200020060502120400210020000631000000022010020004000006000404002012002000000420002007100420022000040112002004210002042500120014002020020004010002100000000400000010022024130414000004022000000320020004200002140400020002012122020000000026000500022010022102120004002020102422000000160400002000020002020421022024002500042106000006020430000206000010001004000202010020000130002000020006021404120420002100002000020000002122202404000210002100122004040002000404020002012400020400310022000400002010020004002004030000300430000200022002010004000000020120020400042404022022020002100025010000302000020404020000010420070220000022000006010402100100000000022422020004212004020424000410000100022604000002100426000102000500221000000010002420020002042100000002230000100023002024012000020004000506002000020212002502020410000002102404002400040220020002002020010404000010223000040414010002100022060100102004021004100002020420100026040000000510220406040424000400012100000204030030020000002010002000122004012202002420000400120001020000100400002421000010002000020104002002100422002220102124020420010000000402022410040000020020031004120402000004200410000420010002000420000224032024000012000404122420200100002004002004100016000200020010002100020014010020112000042602002000021424000102000400020414002204010034200026000021000000000500020004010002003022100210000000020402050402000424002022062000002104000002000421000000020006120420002402302020000004020100002004032021000406000114042104020024201002112002000400002400010006100000020020000410032402020024020002100010002022042102020000002012002420020520002000100236030100102420000200102000000404170022000020000014042400020414220020000422020002002122020005002004000400102210002524132000000002000424000402062000020020220402000404102002000120022520000404020400030004022100021000010402022400100110022400030006032004100022000002120010060006010010000422000020002402200004000000120010000004002100020024012012020424000412002100040024010002100030000200000000021004102006022424300000050000100006200022140402000000102020022104000410010020020012000002220400032000000424001000002006010000212002002401002410212100020004000000020424002020102010021004100420000520300004000102020000010406110720000004002022002004000022002420020212002000020024000400100016010002060102020100202022020020000014002000020004020000002410042020000400021004050020000402100010002300020010020506100424002020000522020020010002010004000204002004200000000502100402020000042024022006020502000223000012002020130000000000100426000600002100020404102010000020002004000003022004010022040431000400002002002004030002000420000010020124000110042002100020002020132120002024220002000422100012220400000004010022120014020206020000230004000204002420000032012100020006023002100411020000002104022004010030000400000202002000120024010422000424200006040010020000210100000620120410001422000121000106100420000200012420001006010026000020000420002102100404230404110504000020002000010204100402020000022614002002020116002002000024000120040010020424012002022424000000002020062000012000302020000004022404001000010022000420110410062000120104002020100002000420020502020206020000000420002110002000020016022000102104002000002200020002202032000523002002000104000404002002120420010200000514022402010402000420320020042400010024210002020030020500002000020404010032001004022210000102022004000000100020010020042400020004220012000100002014020102020402012104000420000020102002020024000206000402002010000420120404200400122421000024102400000024000022000402062100022000020024012002100020200120042010020004012004000405000412222004020000000422310406020020002100001404000002000004000030062105022014212002100020002000000030020402000006020420002200000104000004060202002420002000002030020000100004040020010410002002022004000400100502020402000010001024000412022402000414022220020004000120100222002000102504020000030002022400100304000520020030010202122420200000042000002006200002000420000010011000100004020006112000040000002120000400030424010420020012040000020402200002160435000000002004052426000002000024000000012002020020022022100410000002060116000000320014000424002000002502000004010022100422000600002404021024000600000120000000022100030404220000100020010022002030002024000002000402040030002400022424012006020534000000000000002004310002000026000030230102020012000000000400000600100120000006000006002022000014040220110004000002012220000000102400020400122400000424022230002000030004020000020400000420042122020004000002010400100012002400120004032400120524000001002000221002100012000420010000002102000024000004140400002000122514020000002422000024000710002100000024010024122122000020052002020104000020020403000014000100000204000026000420040020102110001400020402002420200112040402020000210006102400020002022020020000010006020000020414000000022406000500100020010000102010022004210010000622100012000124020004000422100400000604000000030000002012020424022010042004020000222002000620010020000102040006012412001020000220022004102004030004000430022400140000030026210400002001000010002400000014000000320022000106002102001020000002000406000030002122022404212022000400000400022000020004020000003000000214020022120100040400100430001404042106000004010022000400020404002424022405000002100004020200002410030004030022000420020410042120000100220022100200012004020004020604110002200424060010002102020004010500100022000026020010000002202002000421000000000000050120000006100420002202020430222104000002000400200014042020002006000000102421000020200000020006000100020400100210012000000014000006020410020020102102020004000022050020002102001502020032030006000404000002012004003004040000000120100414042020022004002002020035000004200102020104012014000424012210000000020004002002100400002000102222020400110422000021000410022004020024000002102410000200000122021020030212010400000010040424000004230400120430020004002000022000002410000120040022002000020016020020100420000004002304020424200002012000100000002400020206010000000024020000102000002400010102000420000010070100020020000002100420000026102120000004000002021420000410002104200000020002100022000420042020000024320400000404010002012120020006000402302402042600022004001106042200020000102010020002020024010002100022002000200424020000010002020020002606022100120024020003100400000002052000000406030000000020000114002120020000010004000424002206000012021404100022002404020000022000020424200006000400020020002100020205020420002402100010000020020004010402102000000420042410000024230030000421002414012400100206022100002024000300002100022006000400020420000000042100020004012002000001000020120406020024002106200422100010000500000414000022100034000004060501020000002006062420000420020000110002010002300420000100002404023100020006002022000010002404120000200002012420002002100100000604020022020400020210000500122034050002000520002000042000010004020104000724000010200000022020020000100420022200000100001020010032000420010016002004000020010022100520000000022022010404112400002004100200002100020104000402000422021000020302020006202002000420020014002000020014000006110420000020030000021002000402000424302000042100010014000006142003020402000004020024010022012024000236000020020000012000100402020402002036002004220102040600002020002102020006000000000430020400022504201404030004032424000012020120000000230002140030000000102012000000020402000520000210020020022406002002100030010000142120022002300004000402020114002004020410000002320410040204002000020004010224000400022030042000102000201002102404002100002002022001000004000420000000022500000006050202100430020002000000020404022122040121020012022100122104020400100002000220002024200024000002010402002410002022020004011002000024002400010400022024112000000424000010020004022000002406100414000000060512020002210002000020000010002004020204012002000030002224002430230504020000020400100004002002000004202000120001000400000522000006110026000520000100002000020034010026022420000002040200022404010010000420020002002102102006000022100020032204002004021004100402002020100012060122120006000000110420000020202000020000000112000004002430002100020402000202000420002400042102020404222402020400000110021000000410030000100424000304102000002024010100000422000014012400000104022406100020000400202100020004030002200020060230002000020016000000100402020000100004000024200036020023002410000404100404020022010402010002000110021400040002000020022020002004002004200006102431000004002020010220110002001420000610002100120004002000022404000002042104020006120022000420000014022002020006010020230500020000002414021404002002000020200010050504020022000000102420022400000110000306000010000420100614002020102000012604100020000020000420020006210000000403020026000000060020000022102404010200012100023004142002010426000402062100020400010122102432002000000004020100000012200400100010002024012104020002120022202002062004020104130010000026000010202000000006010000100520020002100026021004000002000400010030002002022004202002020420020000102002040420100002002022002214000520200000010002020030000004002200010006200406022401100010012500120004000002000020040024102102020002010400002020000430042200020004200020120600000002022000020424110102020420000010002004022014000400100402001000000120022020210402020400002402000120020004020002120020002601122000020404000030002000000010042002002514000404000021000000002110060006022000000502122230000000000404010022000422000000042014020004202002020024000016000020020122000406100420030420012120202024000002020400100014000400020000230420100025000004002002022004000020003420000214002100230404000002100400020004002526002000010002000620000110000002030004010502000420000620000000021002030212002024002004042000100014000002062420010000000010022004010402200022000120020500020004002002100424000000142000010020222000000403100400022000120300000002120410000020002102022024010022000422010020040004020000210000100401002100002032000004030024000422020200000000122004040226100400210402042400020402200034022222020110002104000004000402100020020401000420021004000012000420000412020100020024200000142420002024020100020002102004022420010002002406000004010006100500220000062010020024002106002001000030002100040404000020320022000200012000021000002420020400002010002101022016212002040500020020102400000024120002000404000210000004020030000406110420000400022700000006220026000020000010003002020404032500000022020200000020022400010030022020102010040120020414020102102400000404202104020000020002000404002010002104022024010202100404000000042402022400300402000420000400012024100004000020100022040002100100021024110002000022000404042420030402010000122520002000002000020004000002020406100210010000000006000002000024200020042300020404010004032420000030000100102002002000030420000202002030001004000500000422020010022404000002001002100224020000002100020004012014200400000510002000020404020002100406002000102002020004110002040425000012002104020000000402120022002204000110020424060011012420000120042102000020010422122522000000102420000026000016000002010204022100022000000200100400002022040100020524200412000400020030002000020014000006000412000000000004031000012022000420100036020120020400220102100004030000022104042004010002000400100220002004010006010020112020000400002002020004020422020421002420002000020210000002100400010204002102023024002000020522000010062000002004212006140400000004020002020000012002200020000004000402200124000002020430020004042024020024000002010400000432000100020412030004100520000200002000020004140402002500200010020122120004200020000627000002322000002000100000000424000216000406022000030002100420020022042020010000010122000400100004002000020204020022102036000000002500002004110004000020020410002002000006200502000101000420020420022004000102000020020210002000120404020402120432001000040404020100010002002620000436000020002034010002102414000300012000021006010002002020200414060020020014220000102420000000000102000026000022030400100404002104020404012002020420022000100004022004202000000020100010202124040000002402102024020600102120001004020006000400012010040000022004010022140020020000002000040006000410220424062012002100020022022023000402000024102100020024210010000400102002022500022204010102120400002004000000021000000310002420000024012000020006200002000421000000002010020404100006002024000410002000300014070004102022000102042200010426200002000007002010012106022104000002000420000400020520001024002002000424000010040104120004222002120424002000000024010200000006000420002012022000100400020002100002000400020110020004300000000420002414002000060024012000000400020200002420022100110002020420220002052000000404000002100400000022000100000022010402001420000300022100000016010000102022002004062400022000000022002020000010003020020404000002120400020224002104021024160402010002010010002020020000210002100001000422002012020404030026000406002230000002220020000500100420010022050102000004022400000120000410022000020004030404300030000200102012032004000000000420000010040104020106002000100434000000122520002400010012020020040010002000020006000006002520000100040020022400210106002401020002002100102006000000100420020006002010220000010002000024020032062102122004010000100604000404000020030004000022000404100610000402020016002024000424202000002102020004200400040422010000001002020000030002300424000000022010211004010512020400000002002000120024000002140002020120002500022004002000022424000234000100000004002002100004002024172000020402000002000401020030002502020010000006102020000200022104020000010402000400102002042420000404210502000520000000000014002024010020000020020210022020020014040024100422012400002100020006120012022400020010002100000204000006000420000402002006001024022422000120100014060200000000002002002425002000100500060025010402000022000212002400020006000002100130000026062000000004332000000420020014012004020424000400122404000020002100021002000200000422100110042600122020210020110424000002010004020404002112000400000202012504002004000002100430000402042000020104000002000020000400220400000006030000100004002000102022021404120402000000202410000120000024200002000420000000022510020004002006020420040010000120020020010002000400021400022004000004200036022001000014202000030404000022100020000206002000002006000010022420120114002000020404020000120403002000002000060006010122000420002032000100020014000102120020020000040104002002200406000220100004002120000010030002000422000400100000021420000410000424000010002100020104202000100421010004002102020000000402202420120220020006000014012002020400021020042004020024010002000620002010000402020100022002102430000204002012001004010222000400000100040020020004011006100230000420002400022004002004022520020030002002000004040022130000000000020104000404210026010420022012000000022004012002100422000220020420020020102402000400200410042500000022220120100434000000002000022404100002000002000210022102120004010400000120000004042030020004022000040403000010002106020034000022000422000400002500223004012000020400002014022205120010210000120434000420002006000102010000000420000210032024020004000006002024000002140100020406010020010402100012202100020400002102100500020000002020021020000004000420102010042000030004200002142420002000000100000002020012000024002202002000120024010024102420000000002620030004010402000023000400000400022006022000100420000200100110020402000002000406000030002502000024000002030010020020002010000004000422020424040222010100020026000006100424010100042100000026200006000420000010002000120422012022100020000402002000000404012200020402020410042002020104200002100400000000202024022204010000001020002410002104020400030002100520002000040014020002100002000021000004022402002024000404302400010200122000003004112012000020020030042000022004212402000422000002100002020004000420000400020014002500020024000202100020000020010500020000300022000420000010000120060010010006100400002220000000000004040022000420002012042420100104000000100401020004022102022005000000030420100300002020010024000002122404000404102000020004212012000424000430020104000204000002002030010200020112021000010402000420002004000100002004210402100422022000102000022424020006002022000010002020220100040000100422000004142124020000000402000600010030002000022006010002000402002500020000021004030104002400000012000120020400220022120030000006002100000004000006202420120014002404020004010002002020020002042020010406200000000023000430202120000004020002000414002200002500020006102022020420000010040000020414220400100522000102022014020000132002000424020200012000000020020002100402000400062520000024010002000020000034002002020204010000100020060002002006001006000122000400002000002004020414000022000421000000202110020004010006010500000212000022000402010004100020020400060024022004010010000421102010000020020400002006100020040202002100020004020010000424002004042100020010200002142404020020002002030004000002200500000012022102120004000002100420000020000420020024230000010424000000022400000004010402120010002204002000220004012006000020020030042100020006003404100424020002010100020004102002002002000610022100120404010020010430000000040002020404200102000420000010000004002000000402102424000020102120001020020002000420000414020000022004030002000105000004002020022200110002002422110210002002020004000420100400020000022100020024200012000420000002002100040024012020100520000206000400001002020002022420100400042504000004200002120020000400002020020006020002000400000130000400020004010204102420000000002200020004220412000421002010002000120414000102000422022400002104022024012002000004100014040120020002010002120420000400022002000004000010200420002616000020020104000002100020030000042102020004010020000504002010002002020404022002100000000200122000001024050002000026000030002400020004200026020430010006000500022000100000000420020220002100000006000002100400200002042010020000002026000021000014002102120004000020102400020202002104021404000020002400200010002004022002210004000622000000102000030004010402000420000020002100122000020002120404002000042102000004210002062422000110002400000024010422100124000200022010020004002000020420000410040000020026000002100012002000000500020504000002020420000010002004020000010202100424002020040000020420232002000400020000002100020014020002102420000000002024021004040424010020020012002100002406210000100420020000002004020024000012000400100214002100022004000022000400000400042100002004020002002024102030000400020004010002000420000204000002001006010502000420000012062000020004002000102020000400102120020000010400000422000010002100220014020002120412000004002000020024200002000405000030032000020004002000100424000200020100020000000006000420000002042022100004010022100420000002002004020404010102000020020210002000002404020000100020002000042120020004200002000400020410000120020004010006000424002000002000022004100002000420000010000102020000200402100420000002022100000004000022000400000214002000020024010002102022000000042400020004000000020420000014002000020004000002100400000020002100020004000002000420000000002000020004000000000000
def P : ℕ := H2SquareResidues.pattern 26326
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem masks : (H2IntervalReplay.scan 649).squares=Q ∧ (H2IntervalReplay.scan 649).collisions=M := by
  decide +kernel

abbrev Gain {n : ℕ} (p : Equiv.Perm (Fin n)) :=
  ∃ x : Fin n, ∃ S : Finset (Fin n), (∀ y ∈ S, legal x y) ∧
    3*S.card < ∑ y ∈ S, (colors (p * Equiv.swap x y) \ colors p).card

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I401
private def floors : Array ℕ := #[93,65,54,36,71,74,44,51,53,43,90,28,45,46,27,69,34,0,28,28,62,0,33,0,28,39,22,0,24,0,37,0,0,0,0,0,0,0,0,0,32]
private def floor (g : ℕ) := floors.getD (400-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 401 412 50 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 401≤ n) (hi : n≤412)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I401

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I413
private def floors : Array ℕ := #[64,59,93,51,70,55,46,94,40,55,49,30,74,48,37,0,48,56,0,33,29,28,69,0,26,26,0,49,0,0,0,0,40]
private def floor (g : ℕ) := floors.getD (412-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 413 421 68 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 413≤ n) (hi : n≤421)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I413

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I422
private def floors : Array ℕ := #[58,120,59,74,47,70,81,69,65,51,41,79,0,59,38,32,77,0,36,37,0,63,0,0,0,35,38,0,0,0,0,57,0,0,0,0,32]
private def floor (g : ℕ) := floors.getD (421-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 422 430 70 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 422≤ n) (hi : n≤430)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I422

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I431
private def floors : Array ℕ := #[87,74,54,54,62,77,46,47,40,36,95,40,48,28,45,60,42,41,24,18,52,0,41,17,0,58,0,14,13,0,39,0,0,0,14,17,0,0,0,0,32,0,0,0,0,17]
private def floor (g : ℕ) := floors.getD (430-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 431 443 71 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 431≤ n) (hi : n≤443)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I431

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I444
private def floors : Array ℕ := #[45,68,74,92,43,64,39,48,76,45,35,65,35,63,47,36,30,44,49,24,25,0,0,70,0,27,0,27,33,24,0,0,0,32,0,23,0,0,32,0,0,0,0,25,0,0,0,0,0,0,0,0,0,24]
private def floor (g : ℕ) := floors.getD (443-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 444 452 111 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 444≤ n) (hi : n≤452)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I444

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I453
private def floors : Array ℕ := #[66,54,105,59,68,60,54,67,60,29,53,57,81,26,49,29,36,67,30,23,48,0,50,37,21,0,29,36,0,0,0,0,59,0,0,0,0,24,0,0,0,0,0,0,0,0,0,22]
private def floor (g : ℕ) := floors.getD (452-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 453 465 75 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 453≤ n) (hi : n≤465)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I453

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I466
private def floors : Array ℕ := #[100,69,56,78,47,89,74,48,40,60,84,35,36,40,30,82,32,51,36,31,41,35,0,28,38,61,0,24,0,0,44,0,0,0,0,25,0,0,0,0,0,0,0,0,0,37]
private def floor (g : ℕ) := floors.getD (465-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 466 479 77 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 466≤ n) (hi : n≤479)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I466

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I480
private def floors : Array ℕ := #[67,57,71,66,84,63,47,59,39,65,41,55,41,41,72,48,30,49,24,63,42,24,20,32,54,0,0,22,0,53,0,30,0,0,0,21,0,0,0,38,0,0,0,0,25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26]
private def floor (g : ℕ) := floors.getD (479-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 480 489 120 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 480≤ n) (hi : n≤489)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I480

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I490
private def floors : Array ℕ := #[57,73,41,66,76,61,62,44,56,106,46,41,48,54,68,44,29,46,0,51,21,42,23,26,56,30,0,34,0,50,27,0,0,18,39,0,0,0,0,45,0,17,0,0,0,0,0,0,0,25]
private def floor (g : ℕ) := floors.getD (489-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 490 504 81 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 490≤ n) (hi : n≤504)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I490

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I505
private def floors : Array ℕ := #[100,48,61,69,93,52,52,48,62,95,56,47,50,48,84,33,45,0,38,52,36,40,0,34,80,21,0,27,27,45,0,0,0,0,23,0,0,0,0,32,0,0,0,0,22,0,0,0,0,22,0,0,0,0,20]
private def floor (g : ℕ) := floors.getD (504-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 505 519 84 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 505≤ n) (hi : n≤519)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I505

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I520
private def floors : Array ℕ := #[66,75,67,76,88,57,65,66,41,101,40,48,51,53,57,71,0,36,41,65,25,27,22,35,60,29,22,25,24,55,0,23,0,0,27,0,0,0,0,47,0,0,0,0,24]
private def floor (g : ℕ) := floors.getD (519-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 520 530 130 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 520≤ n) (hi : n≤530)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I520

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I531
private def floors : Array ℕ := #[104,62,91,61,58,100,64,49,72,41,98,49,55,46,57,70,38,47,46,0,86,0,0,33,35,44,56,0,0,0,46,0,0,0,0,49,0,0,0,0,45,0,0,0,0,0,0,0,0,0,37]
private def floor (g : ℕ) := floors.getD (530-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 531 546 88 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 531≤ n) (hi : n≤546)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I531

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I547
private def floors : Array ℕ := #[102,91,72,68,58,56,119,56,61,60,57,83,63,59,55,45,76,33,64,34,33,74,45,0,46,0,70,0,30,0,0,42,0,0,0,0,62]
private def floor (g : ℕ) := floors.getD (546-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 547 562 91 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 547≤ n) (hi : n≤562)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I547

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I563
private def floors : Array ℕ := #[72,83,132,75,77,46,70,99,62,62,70,56,92,53,47,44,69,63,43,41,0,0,88,0,0,31,0,55,30,0,0,0,44,0,32,0,0,47,0,0,0,0,41,0,0,0,0,0,0,0,0,0,32]
private def floor (g : ℕ) := floors.getD (562-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 563 579 93 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 563≤ n) (hi : n≤579)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I563

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I580
private def floors : Array ℕ := #[74,82,67,86,112,68,64,77,51,103,49,56,66,49,83,57,38,37,49,99,46,43,0,34,65,34,0,41,0,60,0,0,0,36,0,0,0,0,0,54]
private def floor (g : ℕ) := floors.getD (579-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 580 591 145 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 580≤ n) (hi : n≤591)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I580

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I592
private def floors : Array ℕ := #[74,102,59,85,56,58,104,54,50,50,58,93,40,52,34,57,77,39,30,49,0,73,21,30,34,27,50,34,21,21,26,69,22,24,0,0,37,0,0,21,0,37,0,0,0,23,0,0,0,0,0,39]
private def floor (g : ℕ) := floors.getD (591-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 592 608 148 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 592≤ n) (hi : n≤608)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I592

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I609
private def floors : Array ℕ := #[88,68,90,97,67,72,71,48,112,52,65,48,39,95,66,42,38,43,71,30,54,28,25,73,28,27,28,30,63,0,0,0,33,46,0,0,29,0,45,0,0,0,0,28,0,0,0,0,42]
private def floor (g : ℕ) := floors.getD (608-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 609 626 152 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 609≤ n) (hi : n≤626)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I609

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows H2SquareInterval
namespace I627
private def floors : Array ℕ := #[90,110,93,69,70,78,96,44,80,41,71,96,52,32,70,43,72,49,44,31,47,56,32,37,40,23,68,0,32,0,0,54,35,0,0,0,34,0,30,0,0,42,0,0,0,0,41,0,0,0,0,26,0,0,0,0,23]
private def floor (g : ℕ) := floors.getD (626-g) 0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem verified : check 627 650 156 Q M P floor=true := by decide +kernel
theorem certified {n : ℕ} [NeZero n] (lo : 627≤ n) (hi : n≤650)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) : Gain p :=
  replay (L:=26326) (by decide) lo hi (by decide) (by decide) (by decide) (by decide) rfl masks.1 masks.2 floor verified p turn
end I627

end H2Residues401To650
end

noncomputable section
namespace H2Residues401To650
open Finset OMAHalfTurnPrice H2LongRows
theorem interval {n : ℕ} [NeZero n] (lo : 401≤ n) (hi : n≤650)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ S : Finset (Fin n), (∀ y ∈ S, legal x y) ∧
      3*S.card < ∑ y ∈ S, (colors (p * Equiv.swap x y) \ colors p).card := by
  by_cases cut504 : n≤504
  ·
    by_cases cut443 : n≤443
    ·
      by_cases cut421 : n≤421
      ·
        by_cases cut412 : n≤412
        ·
          exact I401.certified (by omega) (by omega) p turn
        ·
          exact I413.certified (by omega) (by omega) p turn
      ·
        by_cases cut430 : n≤430
        ·
          exact I422.certified (by omega) (by omega) p turn
        ·
          exact I431.certified (by omega) (by omega) p turn
    ·
      by_cases cut465 : n≤465
      ·
        by_cases cut452 : n≤452
        ·
          exact I444.certified (by omega) (by omega) p turn
        ·
          exact I453.certified (by omega) (by omega) p turn
      ·
        by_cases cut479 : n≤479
        ·
          exact I466.certified (by omega) (by omega) p turn
        ·
          by_cases cut489 : n≤489
          ·
            exact I480.certified (by omega) (by omega) p turn
          ·
            exact I490.certified (by omega) (by omega) p turn
  ·
    by_cases cut562 : n≤562
    ·
      by_cases cut530 : n≤530
      ·
        by_cases cut519 : n≤519
        ·
          exact I505.certified (by omega) (by omega) p turn
        ·
          exact I520.certified (by omega) (by omega) p turn
      ·
        by_cases cut546 : n≤546
        ·
          exact I531.certified (by omega) (by omega) p turn
        ·
          exact I547.certified (by omega) (by omega) p turn
    ·
      by_cases cut591 : n≤591
      ·
        by_cases cut579 : n≤579
        ·
          exact I563.certified (by omega) (by omega) p turn
        ·
          exact I580.certified (by omega) (by omega) p turn
      ·
        by_cases cut608 : n≤608
        ·
          exact I592.certified (by omega) (by omega) p turn
        ·
          by_cases cut626 : n≤626
          ·
            exact I609.certified (by omega) (by omega) p turn
          ·
            exact I627.certified (by omega) (by omega) p turn

end H2Residues401To650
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

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n par lo hi σ turn
  letI : NeZero n := ⟨by omega⟩
  exact H2SwapTailCore.of_average σ (H2Residues401To650.interval lo hi σ turn)
