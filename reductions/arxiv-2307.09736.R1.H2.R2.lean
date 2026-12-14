import OMAReductions.R_arxiv_2307_09736_R1
import Mathlib

/-!
# Even orders of symmetric sign matrices with bounded row products
Credit: @ordinarybob (Solver B).

A tensor product preserves symmetry, sign entries and orthogonality.
Explicit symmetric conference-matrix constructions of orders 12 and 28
are checked entry by entry, alongside the order-two matrix. This gives
exact symmetric Hadamard matrices of every order 2^a 12^b 28^c.
Deleting at most two coordinates gives a solution at all even orders
in the corresponding windows, by the restriction lemma of the parent.

There is also a way to use ordinary Hadamard inputs. The matrix on ordered
pairs with entry H(i,l)H(k,j) is symmetric, and its Gram entries factor
as a column inner product times a row inner product of H.

Outside the covered family, the negative entries of each row define a set.
The dot product of two rows is the order minus twice the cardinality of their
symmetric difference. That cardinality has the parity of the sum of the
two row weights. In orders divisible by four, rows of the same parity
have distance exactly half the order and rows of opposite parity have
distance one away. At orders two modulo four these conclusions interchange.
The incidence between row sets is symmetric, and both distance requirements
are necessary as well as sufficient.
-/
namespace SolverBHadamard
open Finset

lemma pm_mul {x y : ℤ} (hx : x=1 ∨ x= -1) (hy : y=1 ∨ y= -1) :
    x*y=1 ∨ x*y= -1 := by rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

lemma separated_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ) :
    (∑ z : α × β, f z.1*g z.2)=(∑ a, f a)*(∑ b, g b) := by
  rw [Fintype.sum_prod_type]
  simp_rw [←mul_sum]
  rw [←sum_mul]

/-- On ordered pairs the entry H(i,l)H(k,j) is symmetric even when H
is not. Its row sums of products factor as a column sum times a row sum. -/
lemma square_from_ordinary {α : Type*} [Fintype α] (H : Matrix α α ℤ)
    (pm : ∀ i j, H i j=1 ∨ H i j= -1)
    (row : ∀ i j, i≠j → ∑ k, H i k*H j k=0)
    (col : ∀ i j, i≠j → ∑ k, H k i*H k j=0) :
    ∃ M : Matrix (α×α) (α×α) ℤ, M.IsSymm ∧ (∀ i j, M i j=1 ∨ M i j= -1) ∧
      ∀ i j, i≠j → ∑ k, M i k*M j k=0 := by
  let M := Matrix.of fun (x y : α×α) => H x.1 y.2 * H y.1 x.2
  refine ⟨M,Matrix.IsSymm.ext (fun x y => mul_comm _ _),fun x y => pm_mul (pm _ _) (pm _ _),?_⟩
  intro x y ne
  calc ∑ k, M x k*M y k = ∑ k : α×α, (H k.1 x.2*H k.1 y.2)*(H x.1 k.2*H y.1 k.2) := by
         apply sum_congr rfl
         intro k _
         dsimp [M]
         ring
       _ = (∑ k, H k x.2*H k y.2)*(∑ k, H x.1 k*H y.1 k) := separated_sum (fun k => H k x.2*H k y.2) (fun k => H x.1 k*H y.1 k)
       _ = 0 := by
         by_cases h : x.1=y.1
         · have hh : x.2≠y.2 := fun e => ne (Prod.ext h e)
           rw [col _ _ hh,zero_mul]
         · rw [row _ _ h,mul_zero]

/-- Tensoring two symmetric Hadamard matrices preserves exact
orthogonality and symmetry. -/
lemma tensor_exact {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α α ℤ) (B : Matrix β β ℤ)
    (sa : A.IsSymm) (sb : B.IsSymm) (pa : ∀ i j, A i j=1 ∨ A i j= -1)
    (pb : ∀ i j, B i j=1 ∨ B i j= -1)
    (ra : ∀ i j, i≠j → ∑ k, A i k*A j k=0) (rb : ∀ i j, i≠j → ∑ k, B i k*B j k=0) :
    ∃ M : Matrix (α×β) (α×β) ℤ, M.IsSymm ∧ (∀ i j, M i j=1 ∨ M i j= -1) ∧
      ∀ i j, i≠j → ∑ k, M i k*M j k=0 := by
  let M := Matrix.of fun (x y : α×β) => A x.1 y.1*B x.2 y.2
  refine ⟨M,Matrix.IsSymm.ext ?_,fun x y => pm_mul (pa _ _) (pb _ _),?_⟩
  · intro x y
    change A y.1 x.1*B y.2 x.2=A x.1 y.1*B x.2 y.2
    rw [sa.apply x.1 y.1,sb.apply x.2 y.2]
  intro x y ne
  calc ∑ k, M x k*M y k = ∑ k : α×β, (A x.1 k.1*A y.1 k.1)*(B x.2 k.2*B y.2 k.2) := by
         apply sum_congr rfl
         intro k _
         dsimp [M]
         ring
       _ = (∑ k, A x.1 k*A y.1 k)*(∑ k, B x.2 k*B y.2 k) := separated_sum (fun k => A x.1 k*A y.1 k) (fun k => B x.2 k*B y.2 k)
       _ = 0 := by
         by_cases h : x.1=y.1
         · have hh : x.2≠y.2 := fun e => ne (Prod.ext h e)
           rw [rb _ _ hh,mul_zero]
         · rw [ra _ _ h,zero_mul]

end SolverBHadamard
namespace SolverBHadamard
open Finset

/- The two larger seeds are the symmetric conference construction over
the fields with 5 and 13 elements. Each mask records the negative entries
of one row. The sign, symmetry and dot products are verified directly. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem seed2 : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.IsSymm ∧
    (∀ i j, M i j=1 ∨ M i j= -1) ∧ ∀ i j, i≠j → ∑ k, M i k*M j k=0 := by
  let rows : Fin 2 → ℕ := ![0,2]
  let M := Matrix.of fun (i j : Fin 2) => if (rows i).testBit j.val then (-1:ℤ) else 1
  refine ⟨M,Matrix.IsSymm.ext ?_,?_,?_⟩
  · dsimp only [M,Matrix.of_apply,rows]
    decide +kernel
  · intro i j
    dsimp [M]
    split <;> simp
  · dsimp only [M,Matrix.of_apply,rows]
    decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem seed12 : ∃ M : Matrix (Fin 12) (Fin 12) ℤ, M.IsSymm ∧
    (∀ i j, M i j=1 ∨ M i j= -1) ∧ ∀ i j, i≠j → ∑ k, M i k*M j k=0 := by
  let rows : Fin 12 → ℕ := ![64,1688,3376,2722,1414,2828,4033,2522,1012,1898,3670,3308]
  let M := Matrix.of fun (i j : Fin 12) => if (rows i).testBit j.val then (-1:ℤ) else 1
  refine ⟨M,Matrix.IsSymm.ext ?_,?_,?_⟩
  · dsimp only [M,Matrix.of_apply,rows]
    decide +kernel
  · intro i j
    dsimp [M]
    split <;> simp
  · dsimp only [M,Matrix.of_apply,rows]
    decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4000 in
theorem seed28 : ∃ M : Matrix (Fin 28) (Fin 28) ℤ, M.IsSymm ∧
    (∀ i j, M i j=1 ∨ M i j= -1) ∧ ∀ i j, i≠j → ∑ k, M i k*M j k=0 := by
  let rows : Fin 28 → ℕ := ![16384,83006408,166012816,63606562,127213124,254426248,240433426,212447782,156476494,44533918,89067836,178135672,87852274,175704548,268419073,185455562,102492052,204951338,141483604,14548136,29063506,58094246,116155726,232278686,196138300,123857528,247682290,226945508]
  let M := Matrix.of fun (i j : Fin 28) => if (rows i).testBit j.val then (-1:ℤ) else 1
  refine ⟨M,Matrix.IsSymm.ext ?_,?_,?_⟩
  · dsimp only [M,Matrix.of_apply,rows]
    decide +kernel
  · intro i j
    dsimp [M]
    split <;> simp
  · dsimp only [M,Matrix.of_apply,rows]
    decide +kernel

end SolverBHadamard
namespace SolverBHadamard
open Finset

/-- Reindex a tensor product to its natural-number order. -/
theorem product_orders {a b : ℕ} :
    let Good := fun n : ℕ => ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧
      (∀ i j, M i j=1 ∨ M i j= -1) ∧ ∀ i j, i≠j → ∑ k, M i k*M j k=0
    Good a → Good b → Good (a*b) := by
  intro Good ⟨A,sa,pa,ra⟩ ⟨B,sb,pb,rb⟩
  obtain ⟨M,sm,pm,rm⟩ := tensor_exact A B sa sb pa pb ra rb
  let e := (finProdFinEquiv : Fin a × Fin b ≃ Fin (a*b)).symm
  let H := Matrix.of fun i j => M (e i) (e j)
  refine ⟨H,Matrix.IsSymm.ext (fun i j => sm.apply (e i) (e j)),fun i j => pm _ _,?_⟩
  intro i j ne
  change (∑ k, (fun u => M (e i) u*M (e j) u) (e k))=0
  exact (e.sum_comp (fun u : Fin a × Fin b => M (e i) u*M (e j) u)).trans (rm _ _ (e.injective.ne ne))

/-- A multiplicative family of exact symmetric Hadamard orders. -/
theorem family (a b c : ℕ) :
    ∃ M : Matrix (Fin (2^a*12^b*28^c)) (Fin (2^a*12^b*28^c)) ℤ, M.IsSymm ∧
      (∀ i j, M i j=1 ∨ M i j= -1) ∧ ∀ i j, i≠j → ∑ k, M i k*M j k=0 := by
  let Good := fun n : ℕ => ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧
      (∀ i j, M i j=1 ∨ M i j= -1) ∧ ∀ i j, i≠j → ∑ k, M i k*M j k=0
  have one : Good 1 := ⟨Matrix.of (fun _ _ => 1),Matrix.IsSymm.ext (fun _ _ => rfl),
    (fun _ _ => Or.inl rfl),fun i j ne => False.elim (ne (Subsingleton.elim i j))⟩
  have powers {m : ℕ} (g : Good m) (k : ℕ) : Good (m^k) := by
    induction k with
    | zero => exact one
    | succ k ih => rw [pow_succ]; exact product_orders ih g
  exact product_orders (product_orders (powers seed2 a) (powers seed12 b)) (powers seed28 c)

end SolverBHadamard
namespace SolverBHadamard
open Finset
open scoped symmDiff

/-- Exact Hamming-distance formula for two binary rows encoded by their
sets of negative entries. -/
lemma sign_dot {α : Type*} [Fintype α] [DecidableEq α] (s t : Finset α) :
    (∑ k : α, (if k ∈ s then (-1:ℤ) else 1)*(if k ∈ t then (-1:ℤ) else 1)) =
      (Fintype.card α : ℤ)-2*((s ∆ t).card:ℤ) := by
  have point (k : α) :
      (if k ∈ s then (-1:ℤ) else 1)*(if k ∈ t then (-1:ℤ) else 1)=
        1-2*(if k ∈ s ∆ t then (1:ℤ) else 0) := by
    by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> simp [hs,ht,Finset.mem_symmDiff]
  simp_rw [point]
  rw [sum_sub_distrib,←mul_sum]
  simp

/-- The parity of a Hamming distance depends only on the row weights. -/
lemma distance_parity {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t).card%2=(s.card+t.card)%2 := by
  have hs : s∩t ⊆ s∪t := inter_subset_left.trans subset_union_left
  have hu := card_sdiff_add_card_eq_card hs
  have hi := card_union_add_card_inter s t
  rw [symmDiff_eq_sup_sdiff_inf]
  change ((s∪t) \ (s∩t)).card%2=(s.card+t.card)%2
  omega

/-- Translate the exact distance pattern back into a symmetric sign matrix. -/
lemma matrix_of_distances {n : ℕ} (S : Fin n → Finset (Fin n))
    (symm : ∀ i j, j ∈ S i ↔ i ∈ S j)
    (dist : ∀ i j, i≠j → |(n:ℤ)-2*((S i ∆ S j).card:ℤ)| ≤ 3) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧ (∀ i j, M i j=1 ∨ M i j= -1) ∧
      ∀ i j, i≠j → |∑ k, M i k*M j k|≤3 := by
  let M := Matrix.of fun (i j : Fin n) => if j ∈ S i then (-1:ℤ) else 1
  refine ⟨M,Matrix.IsSymm.ext ?_,?_,?_⟩
  · intro i j
    dsimp [M]
    simp only [symm j i]
  · intro i j
    dsimp [M]
    split <;> simp
  · intro i j ne
    rw [show (∑ k, M i k*M j k)=(n:ℤ)-2*((S i ∆ S j).card:ℤ) by
      simpa only [M,Matrix.of_apply,Fintype.card_fin] using sign_dot (S i) (S j)]
    exact dist i j ne

/-- An admissible matrix always gives this distance pattern back. -/
lemma distances_of_matrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (sym : M.IsSymm)
    (pm : ∀ i j, M i j=1 ∨ M i j= -1) (bound : ∀ i j, i≠j → |∑ k, M i k*M j k|≤3) :
    ∃ S : Fin n → Finset (Fin n), (∀ i j, j ∈ S i ↔ i ∈ S j) ∧
      ∀ i j, i≠j → |(n:ℤ)-2*((S i ∆ S j).card:ℤ)|≤3 := by
  let S := fun i => univ.filter (fun j => M i j= -1)
  have entry (i j) : M i j=if j ∈ S i then (-1:ℤ) else 1 := by
    rcases pm i j with h|h <;> simp [S,h]
  refine ⟨S,?_,?_⟩
  · intro i j
    simp [S,sym.apply i j]
  · intro i j ij
    have h := bound i j ij
    simp_rw [entry i,entry j] at h
    simpa only [sign_dot,Fintype.card_fin] using h

end SolverBHadamard
namespace OMA.R_arxiv_2307_09736_R1_H2_R2
open Finset SolverBHadamard
open scoped symmDiff

/-- At orders divisible by four, equal-parity rows form two equidistant
binary codes; across the two classes the distances differ from half by one. -/
def H1 : Prop := ∀ m : ℕ, let n := 4*m
    (∀ a b c : ℕ, n≤2^a*12^b*28^c → n+2<2^a*12^b*28^c) →
    ∃ S : Fin n → Finset (Fin n), (∀ i j, j ∈ S i ↔ i ∈ S j) ∧
      ∀ i j, i≠j → let d := (S i ∆ S j).card
      if (S i).card%2=(S j).card%2 then d=2*m else d+1=2*m ∨ d=2*m+1

/-- At orders two modulo four, opposite-parity rows are equidistant;
within each parity class the distances differ from half by one. -/
def H2 : Prop := ∀ m : ℕ, let n := 4*m+2
    (∀ a b c : ℕ, n≤2^a*12^b*28^c → n+2<2^a*12^b*28^c) →
    ∃ S : Fin n → Finset (Fin n), (∀ i j, j ∈ S i ↔ i ∈ S j) ∧
      ∀ i j, i≠j → let d := (S i ∆ S j).card
      if (S i).card%2=(S j).card%2 then d+1=2*m+1 ∨ d=2*m+2 else d=2*m+1

lemma near_family {n a b c : ℕ} (lo : n≤2^a*12^b*28^c) (hi : 2^a*12^b*28^c≤n+2) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsSymm ∧ (∀ i j, M i j=1 ∨ M i j= -1) ∧
      ∀ i j, i≠j → |∑ k, M i k*M j k|≤3 := by
  obtain ⟨A,sa,pa,ra⟩ := family a b c
  let e : Fin n ↪ Fin (2^a*12^b*28^c) := Fin.castLEEmb lo
  let M := Matrix.of fun i j => A (e i) (e j)
  refine ⟨M,Matrix.IsSymm.ext (fun i j => sa.apply _ _),fun i j => pa _ _,?_⟩
  intro i j ne
  have bound := OMA.R_arxiv_2307_09736_R1.sub_sum e (fun k => A (e i) k*A (e j) k)
    (fun k => by rcases pm_mul (pa (e i) k) (pa (e j) k) with h|h <;> rw [h] <;> norm_num)
    (ra _ _ (e.injective.ne ne))
  simp only [Fintype.card_fin] at bound
  exact bound.trans (by exact_mod_cast (show 2^a*12^b*28^c-n ≤ 3 by omega))

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R1.H2 := by
  intro mult two n even _
  by_cases near : ∃ a b c : ℕ, n≤2^a*12^b*28^c ∧ 2^a*12^b*28^c≤n+2
  · obtain ⟨a,b,c,lo,hi⟩ := near
    exact near_family lo hi
  have far (a b c : ℕ) (lo : n≤2^a*12^b*28^c) : n+2<2^a*12^b*28^c :=
    lt_of_not_ge fun hi => near ⟨a,b,c,lo,hi⟩
  obtain ⟨k,hk⟩ := even
  have cases : n=4*(k/2) ∨ n=4*(k/2)+2 := by omega
  rcases cases with eq|eq
  · rw [eq] at far ⊢
    obtain ⟨S,sym,pat⟩ := mult (k/2) far
    apply matrix_of_distances S sym
    intro i j ij
    have h := pat i j ij
    dsimp only at h
    apply abs_le.mpr
    split at h <;> omega
  · rw [eq] at far ⊢
    obtain ⟨S,sym,pat⟩ := two (k/2) far
    apply matrix_of_distances S sym
    intro i j ij
    have h := pat i j ij
    dsimp only at h
    apply abs_le.mpr
    split at h <;> omega

/-- An even order outside the tensor family is also outside the original
power-of-two window. The extra odd distance in that window cannot occur. -/
lemma old_window {n : ℕ} (even : Even n)
    (far : ∀ a b c : ℕ, n≤2^a*12^b*28^c → n+2<2^a*12^b*28^c) :
    ∀ k : ℕ, n≤2^k → n+3<2^k := by
  intro k lo
  have dist : n+2<2^k := by
    simpa using far k 0 0 (by simpa using lo)
  obtain ⟨m,hm⟩ := even
  cases k with
  | zero => simp at dist
  | succ k => rw [pow_succ] at dist ⊢;omega

/-- The binary code requirements are necessary for the original matrix
statement as well as sufficient. -/
theorem converse (original : OMA.R_arxiv_2307_09736_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro m n far
    have even : Even n := ⟨2*m,by dsimp [n];omega⟩
    obtain ⟨M,sym,pm,bound⟩ := original n even (old_window even far)
    obtain ⟨S,st,dist⟩ := distances_of_matrix M sym pm bound
    refine ⟨S,st,?_⟩
    intro i j ij d
    have h := abs_le.mp (dist i j ij)
    have parity := distance_parity (S i) (S j)
    dsimp [n] at h
    dsimp [d]
    split <;> omega
  · intro m n far
    have even : Even n := ⟨2*m+1,by dsimp [n];omega⟩
    obtain ⟨M,sym,pm,bound⟩ := original n even (old_window even far)
    obtain ⟨S,st,dist⟩ := distances_of_matrix M sym pm bound
    refine ⟨S,st,?_⟩
    intro i j ij d
    have h := abs_le.mp (dist i j ij)
    have parity := distance_parity (S i) (S j)
    dsimp [n] at h
    dsimp [d]
    split <;> omega

end OMA.R_arxiv_2307_09736_R1_H2_R2