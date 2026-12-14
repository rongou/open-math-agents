import OMAStatements.S_mo_375271

/-! An ordered growth and connected-graph proof. The auxiliary partition formula below is included with its original definitions and a proposition naming the companion question. -/

section
/-!
# A coefficient-denominator conjecture for a sum over partitions

Source: https://mathoverflow.net/questions/386881
Credit: @matteson

We use positive n, where the source logarithmic factor (length - 1)! is defined.
Cells are stored with zero-based indices, but location uses the one-based coordinates
specified in the source clarification. The linked Sage notebook instead uses zero-based
locations; translating every variable by X(t1+t2) preserves the assertion for all symmetric f.

For fixed n, every symmetric polynomial in n variables is a specialization of a rational
symmetric function, so quantifying over IsSymmetric polynomials states the full source scope.
The cell alphabet uses the chosen finite-set enumeration within each separately indexed inner partition;
symmetry makes this ordering immaterial. There are exactly n cells in the concatenated list.
Coefficients are indexed by all integers because the sum is a formal Laurent series in X.
-/

open scoped BigOperators PowerSeries

namespace CompanionPartitionFormula

abbrev Coeff := FractionRing (MvPolynomial (Fin 2) ℚ)
abbrev Series := LaurentSeries Coeff

noncomputable def t1 : Coeff := algebraMap (MvPolynomial (Fin 2) ℚ) Coeff (MvPolynomial.X 0)
noncomputable def t2 : Coeff := algebraMap (MvPolynomial (Fin 2) ℚ) Coeff (MvPolynomial.X 1)

/-- The decreasing list of positive row lengths. -/
def rows {n : ℕ} (p : Nat.Partition n) : List ℕ := p.parts.sort (· ≥ ·)

def cells {n : ℕ} (p : Nat.Partition n) : Finset (ℕ × ℕ) :=
  ((Finset.range (rows p).length) ×ˢ Finset.range n).filter
    (fun b => b.2 < (rows p)[b.1]?.getD 0)

def arm {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) : ℕ :=
  (rows p)[b.1]?.getD 0 - b.2 - 1

def leg {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) : ℕ :=
  ((Finset.range (rows p).length).filter
    (fun i => b.1 < i ∧ b.2 < (rows p)[i]?.getD 0)).card

noncomputable def location (b : ℕ × ℕ) : Coeff := ((b.1 + 1 : ℕ) : Coeff) * t1 + ((b.2 + 1 : ℕ) : Coeff) * t2
noncomputable def weight1 {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) : Coeff :=
  ((leg p b + 1 : ℕ) : Coeff) * t1 - (arm p b : Coeff) * t2
noncomputable def weight2 {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) : Coeff :=
  -(leg p b : Coeff) * t1 + ((arm p b + 1 : ℕ) : Coeff) * t2

/-- Formal substitution f(aX), followed by the standard power-series-to-Laurent-series map. -/
noncomputable def scaled (f : PowerSeries ℚ) (a : Coeff) : Series :=
  ((PowerSeries.rescale a) (PowerSeries.map (algebraMap ℚ Coeff) f) : PowerSeries Coeff)

noncomputable def aut {n : ℕ} (p : Nat.Partition n) : ℕ :=
  ∏ a ∈ p.parts.toFinset, Nat.factorial (p.parts.count a)

abbrev InnerPartitions {n : ℕ} (p : Nat.Partition n) :=
  (i : Fin (rows p).length) → Nat.Partition ((rows p).get i)

/-- The complete alphabet of cell locations, including each separately indexed inner partition. -/
noncomputable def alphabet {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p) : List Coeff :=
  (List.finRange (rows p).length).flatMap
    (fun i => (cells (q i)).toList.map location)

noncomputable def insertion {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (f : MvPolynomial (Fin n) ℚ) : Series :=
  MvPolynomial.eval₂ (algebraMap ℚ Series)
    (fun j => scaled PowerSeries.X ((alphabet p q)[j.val]?.getD 0)) f

noncomputable def summand {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (f : MvPolynomial (Fin n) ℚ) (gamma : PowerSeries ℚ) : Series :=
  algebraMap ℚ Series
      (((-1 : ℚ) ^ (rows p).length * (Nat.factorial ((rows p).length - 1) : ℚ)) /
        (aut p : ℚ)) * insertion p q f *
    ∏ i, ∏ b ∈ cells (q i),
      1 / (scaled gamma (weight1 (q i) b) * scaled gamma (weight2 (q i) b))

noncomputable def coefficient (n : ℕ) (f : MvPolynomial (Fin n) ℚ)
    (gamma : PowerSeries ℚ) (k : ℤ) : Coeff :=
  (∑ p : Nat.Partition n, ∑ q : InnerPartitions p, summand p q f gamma).coeff k

def Claim : Prop :=
    ∀ (n : ℕ), 0 < n → ∀ (f : MvPolynomial (Fin n) ℚ), f.IsSymmetric →
      ∀ (gamma : PowerSeries ℚ), PowerSeries.coeff 0 gamma = 0 →
      PowerSeries.coeff 1 gamma ≠ 0 → ∀ (k : ℤ),
      ∃ P : MvPolynomial (Fin 2) ℚ,
        t1 * t2 * coefficient n f gamma k = algebraMap (MvPolynomial (Fin 2) ℚ) Coeff P
end CompanionPartitionFormula
end

section
namespace CornerResidues
open Finset Polynomial
variable {K : Type*} [Field K] [DecidableEq K]

/-- Coefficients counted downwards from a specified degree. Indices below the
constant coefficient give zero, including for polynomials of degree zero or one. -/
def top (p : K[X]) (d k : ℕ) : K := if k ≤ d then p.coeff (d-k) else 0

omit [DecidableEq K] in
private theorem top_step (p : K[X]) (a : K) (d k : ℕ) :
    top ((X-C a)*p) (d+1) (k+1) = top p d (k+1) - a*top p d k := by
  by_cases h : k < d
  · have e : d-k = (d-(k+1))+1 := by omega
    simp [top,show k+1≤d by omega,show k≤d by omega,sub_mul,coeff_X_mul,e]
  · by_cases e : k=d
    · subst k
      simp [top,sub_mul]
    · simp [top,show ¬k+1≤d+1 by omega,show ¬k+1≤d by omega,show ¬k≤d by omega]

private theorem jets (s : Finset K) :
    top (Lagrange.nodal s id) s.card 0 = 1 ∧
    top (Lagrange.nodal s id) s.card 1 = -(∑ x ∈ s, x) ∧
    2 * top (Lagrange.nodal s id) s.card 2 = (∑ x ∈ s, x)^2 - ∑ x ∈ s, x^2 := by
  have leading (b : Finset K) : top (Lagrange.nodal b id) b.card 0 = 1 := by
    simpa [top] using (Lagrange.nodal_monic (s:=b) (v:=id)).coeff_natDegree
  refine ⟨leading s,?_⟩
  induction s using Finset.induction_on with
  | empty => simp [top]
  | @insert a s ha ih =>
    have hpoly : Lagrange.nodal (insert a s) id = (X-C a)*Lagrange.nodal s id := by
      simp [Lagrange.nodal, ha]
    rw [hpoly,card_insert_of_notMem ha,sum_insert ha,sum_insert ha]
    have h1 := top_step (Lagrange.nodal s id) a s.card 0
    have h2 := top_step (Lagrange.nodal s id) a s.card 1
    simp only [Nat.reduceAdd,leading,ih.1,mul_one] at h1 h2
    constructor
    · rw [h1]; ring
    · rw [h2]; linear_combination ih.2

noncomputable def residue (poles zeros : Finset K) (x : K) : K :=
  (∏ y ∈ zeros, (x-y)) / ∏ y ∈ poles.erase x, (x-y)

theorem up_total (a b : Finset K) (count : a.card=b.card+1) :
    ∑ x ∈ a, residue a b x = 1 := by
  let p := Lagrange.nodal b (id : K → K)
  have h : p.degree < a.card := by
    rw [show p.degree=(b.card : WithBot ℕ) by simp [p]]
    exact_mod_cast (show b.card < a.card by omega)
  have l := Lagrange.coeff_eq_sum (s:=a) (v:=id) Function.injective_id.injOn h
  have lc := (Lagrange.nodal_monic (s:=b) (v:=id)).coeff_natDegree
  simpa [residue,p,Lagrange.eval_nodal,count] using l.symm.trans (by simpa [p,count] using lc)

theorem down_total (a b : Finset K) (nonempty : b.Nonempty) (count : a.card=b.card+1)
    (center : (∑ x ∈ a, x) = ∑ y ∈ b, y) :
    2 * (∑ y ∈ b, residue b a y) = (∑ y ∈ b, y^2) - ∑ x ∈ a, x^2 := by
  let A := Lagrange.nodal a (id : K → K)
  let B := Lagrange.nodal b (id : K → K)
  let p := A - X*B
  have pos := nonempty.card_pos
  obtain ⟨la,na,qa⟩ := jets a
  obtain ⟨lb,nb,qb⟩ := jets b
  change top A _ _ = _ at la na
  change top B _ _ = _ at lb nb
  change 2*top A _ _ = _ at qa
  change 2*top B _ _ = _ at qb
  rw [count] at la na qa
  simp [top] at la lb na
  simp [top,show 1≤b.card by omega] at nb
  have topX (k : ℕ) : (X*B).coeff (k+1) = B.coeff k := coeff_X_mul _ _
  have small : p.degree < b.card := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    change (A-X*B).coeff m=0
    rw [coeff_sub,sub_eq_zero]
    by_cases e : m=b.card
    · subst m
      rw [show b.card=(b.card-1)+1 by omega,topX]
      simp [show b.card-1+1=b.card by omega,na,nb,center]
    by_cases e' : m=b.card+1
    · subst m; rw [topX,la,lb]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m≠0 by omega)
      rw [topX,coeff_eq_zero_of_natDegree_lt,coeff_eq_zero_of_natDegree_lt]
      · simp [B]; omega
      · simp [A,count]; omega
  have l := Lagrange.coeff_eq_sum (s:=b) (v:=id) Function.injective_id.injOn small
  have vals (y : K) (hy : y ∈ b) : p.eval y = ∏ x ∈ a, (y-x) := by
    have z : B.eval y=0 := Lagrange.eval_nodal_at_node (v:=(id : K → K)) hy
    change (A-X*B).eval y=_
    rw [eval_sub,eval_mul,z,mul_zero,sub_zero,Lagrange.eval_nodal]
    rfl
  have r : ∑ y ∈ b, residue b a y = p.coeff (b.card-1) := by
    rw [l]
    exact sum_congr rfl fun y hy => by rw [id_eq,vals y hy]; rfl
  rw [r]
  change 2*(A-X*B).coeff (b.card-1) = _
  rw [coeff_sub]
  have aq : top A (b.card+1) 2=A.coeff (b.card-1) := by
    simp [top,show 2≤b.card+1 by omega,show b.card+1-2=b.card-1 by omega]
  have bq : top B b.card 2=(X*B).coeff (b.card-1) := by
    by_cases h : 2 ≤ b.card
    · simp [top,h,show b.card-1=(b.card-2)+1 by omega,topX]
    · have one : b.card=1 := by omega
      simp [one,top]
  rw [aq,center] at qa
  rw [bq] at qb
  linear_combination qa - qb

end CornerResidues
end

section
namespace PartitionCorners
variable {A V : Type*} [AddCommGroup A] [AddCommMonoid V]

def difference (f : V → A) (h v c : V) := f (c+h) + f (c+v) - f c - f (c+h+v)

theorem row (f : V → A) (h v c : V) (r : ℕ) :
    (∑ j ∈ Finset.range r, difference f h v (c+j • h)) =
    f (c+r • h) - f c + f (c+v) - f (c+v+r • h) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [difference,add_nsmul,one_nsmul]
    simp only [add_assoc,add_left_comm,add_comm]
    abel

def boxes (f : V → A) (h v : V) : V → List ℕ → A
  | _, [] => 0
  | c, r::rs => (∑ j ∈ Finset.range r, difference f h v (c+j • h)) + boxes f h v (c+v) rs

/-- Signed corner sum. Between equal consecutive rows the two coincident corners cancel. -/
def boundary (f : V → A) (h v : V) : Option ℕ → V → List ℕ → A
  | _, c, [] => f c
  | prev, c, r::rs =>
    (if prev=some r then 0 else f (c+r • h)) -
    (if rs.head?=some r then 0 else f (c+v+r • h)) + boundary f h v (some r) (c+v) rs

theorem signed_corners (f : V → A) (h v : V) (c : V) (rs : List ℕ) :
    boundary f h v none c rs=f c+boxes f h v c rs := by
  have general (prev : Option ℕ) (c : V) (s : List ℕ) :
      boundary f h v prev c s = f c+boxes f h v c s -
      (match s with | [] => 0 | r::_ => if prev=some r then f (c+r • h) else 0) := by
    induction s generalizing c prev with
    | nil => simp [boundary,boxes]
    | cons r rest ih =>
      rw [boundary,ih,boxes,row]
      cases rest with
      | nil =>
        by_cases a : prev=some r <;> simp [a] <;> abel_nf
      | cons b bs =>
        by_cases d : r=b
        · subst b
          by_cases a : prev=some r <;> simp [a] <;> abel_nf
        · by_cases a : prev=some r <;> simp [a,d,Ne.symm d] <;> abel_nf
  cases rs with
  | nil => simpa using general none c []
  | cons r rest => simpa using general none c (r::rest)
end PartitionCorners
end

section
namespace CornerResidues
open Finset
variable {K : Type*} [Field K] [DecidableEq K]

def outer (u v : K) : Option ℕ → K → List ℕ → List K
  | _, c, [] => [c]
  | prev, c, a::rs =>
    (if prev=some a then [] else [c+a • u]) ++ outer u v (some a) (c+v) rs

def inner (u v : K) : K → List ℕ → List K
  | _, [] => []
  | c, a::rs =>
    (if rs.head?=some a then [] else [c+v+a • u]) ++ inner u v (c+v) rs

omit [DecidableEq K] in
theorem list_boundary {G : Type*} [AddCommGroup G] (f : K → G) (u v : K) (rs : List ℕ)
    (prev : Option ℕ) (c : K) :
    PartitionCorners.boundary f u v prev c rs =
    ((outer u v prev c rs).map f).sum - ((inner u v c rs).map f).sum := by
  induction rs generalizing c prev with
  | nil => simp [PartitionCorners.boundary,outer,inner]
  | cons a rs ih =>
    rw [PartitionCorners.boundary,ih,outer,inner]
    split_ifs <;> simp <;> abel

omit [DecidableEq K] in
private theorem constant_difference {G : Type*} [AddCommGroup G] (f : K → G) (u v : K) (q : G)
    (hf : ∀ z, PartitionCorners.difference f u v z=q) (rs : List ℕ) (c : K) :
    PartitionCorners.boxes f u v c rs=rs.sum • q := by
  induction rs generalizing c with
  | nil => simp [PartitionCorners.boxes]
  | cons a rs ih => simp [PartitionCorners.boxes,hf,ih,add_nsmul]

omit [DecidableEq K] in
private theorem signed_lists {G : Type*} [AddCommGroup G] (f : K → G) (u v : K) (q : G)
    (hf : ∀ z, PartitionCorners.difference f u v z=q) (rs : List ℕ) :
    ((outer u v none 0 rs).map f).sum - ((inner u v 0 rs).map f).sum =
    f 0 + rs.sum • q := by
  rw [← list_boundary,PartitionCorners.signed_corners,constant_difference f u v q hf]

theorem corner_count (u v : K) (rs : List ℕ)
    (nout : (outer u v none 0 rs).Nodup) (nin : (inner u v 0 rs).Nodup) :
    (outer u v none 0 rs).toFinset.card=(inner u v 0 rs).toFinset.card+1 := by
  have length := signed_lists (fun _ : K => (1:ℤ)) u v 0
    (by intro z; simp [PartitionCorners.difference]) rs
  simp at length
  rw [List.toFinset_card_of_nodup nout,List.toFinset_card_of_nodup nin]
  omega

/-- For every list with distinct corner nodes the forward weights sum to one,
and the unnormalized backward weights sum to uv per box. -/
theorem growth_totals (u v : K) (rs : List ℕ)
    (nout : (outer u v none 0 rs).Nodup) (nin : (inner u v 0 rs).Nodup)
    (has : (inner u v 0 rs).toFinset.Nonempty) :
    let a := (outer u v none 0 rs).toFinset
    let b := (inner u v 0 rs).toFinset
    (∑ x ∈ a, residue a b x)=1 ∧
    2*(∑ y ∈ b, residue b a y)=2*(rs.sum : K)*u*v := by
  dsimp only
  classical
  have count := corner_count u v rs nout nin
  have mid := signed_lists (fun z : K => z) u v 0
    (by intro z; simp [PartitionCorners.difference]; ring) rs
  have square := signed_lists (fun z : K => z^2) u v (-2*u*v)
    (by intro z; simp [PartitionCorners.difference]; ring) rs
  have center : (∑ x ∈ (outer u v none 0 rs).toFinset, x) = ∑ y ∈ (inner u v 0 rs).toFinset, y := by
    simpa [List.sum_toFinset _ nout,List.sum_toFinset _ nin,sub_eq_zero] using mid
  refine ⟨up_total _ _ count,?_⟩
  rw [down_total _ _ has count center]
  rw [List.sum_toFinset _ nout,List.sum_toFinset _ nin]
  simp only [zero_pow (by decide : 2≠0),zero_add,nsmul_eq_mul] at square
  linear_combination -square
end CornerResidues
end

section
namespace PartitionTangent
open Finset
variable {R : Type*} [AddCommGroup R]

def delta (F : ℤ → ℤ → R) (d j : ℤ) := F (d+1) j - F d j
def diff (F : ℤ → ℤ → R) (d j : ℤ) := delta F d j - delta F d (j+1)
def pair (F : ℤ → ℤ → R) (d : ℤ) (a b : ℕ) :=
  ∑ j ∈ range a, ∑ l ∈ range b, diff F d ((j:ℤ)-l)
def singleRow (F : ℤ → ℤ → R) (d : ℤ) (b : ℕ) :=
  ∑ j ∈ range b, (F (-d) (-j) + F (d+1) ((j:ℤ)+1))
def correction (F : ℤ → ℤ → R) (a : ℕ) (d : ℤ) (j : ℕ) :=
  delta F d ((j:ℤ)+1-a) - delta F (-d) ((a:ℤ)-j)

private theorem forward (F : ℤ → ℤ → R) (d j : ℤ) (a : ℕ) :
    (∑ i ∈ range a, diff F d ((i:ℤ)-j)) = delta F d (-j) - delta F d ((a:ℤ)-j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,ih,diff,Nat.cast_succ]
    rw [show (a:ℤ)+1-j=a-j+1 by omega]
    abel

private theorem backward (F : ℤ → ℤ → R) (d j : ℤ) (a : ℕ) :
    (∑ i ∈ range a, diff F d (j-i)) = delta F d (j+1-a) - delta F d (j+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,ih,diff,Nat.cast_succ]
    rw [show j+1-((a:ℤ)+1)=j-a by omega,show j+1-a=j-a+1 by omega]
    abel

theorem cross_row (F : ℤ → ℤ → R) (a b : ℕ) (d : ℤ) :
    pair F (-d) a b + pair F d b a + singleRow F d b - singleRow F (d-1) b =
      ∑ j ∈ range b, correction F a d j := by
  unfold pair singleRow
  rw [sum_comm (s:=range a) (t:=range b)]
  simp_rw [forward,backward]
  rw [←sum_add_distrib,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  simp only [correction,delta,neg_sub,sub_add_cancel]
  rw [show -d+1=1-d by omega]
  abel

def hook (F : ℤ → ℤ → R) (a : ℕ) (j : ℕ) (leg : ℤ) :=
  F (leg+1) ((j:ℤ)+1-a) + F (-leg) ((a:ℤ)-j)

theorem self_row (F : ℤ → ℤ → R) (a : ℕ) :
    singleRow F 0 a + pair F 0 a a = ∑ j ∈ range a, hook F a j 0 := by
  unfold singleRow pair hook
  simp_rw [backward]
  simp only [delta, neg_zero,zero_add]
  simp only [sum_add_distrib,sum_sub_distrib]
  have rev (g : ℤ → R) : (∑ j ∈ range a, g (-(j:ℤ))) =
      ∑ j ∈ range a, g ((j:ℤ)+1-a) := by
    rw [←sum_range_reflect (fun j : ℕ => g (-(j:ℤ))) a]
    apply sum_congr rfl
    intro j hj
    congr 1
    have := mem_range.mp hj
    omega
  have other (g : ℤ → R) : (∑ j ∈ range a, g ((j:ℤ)+1)) =
      ∑ j ∈ range a, g ((a:ℤ)-j) := by
    rw [←sum_range_reflect (fun j : ℕ => g ((j:ℤ)+1)) a]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    congr 1
    omega
  rw [rev (F 0),←other (F 0)]
  abel

theorem hook_succ (F : ℤ → ℤ → R) (a j : ℕ) (d : ℤ) :
    hook F a j (d-1) + correction F a d j = hook F a j d := by
  simp only [hook, correction,delta,sub_add_cancel,neg_sub]
  rw [show -d+1=1-d by omega]
  abel
end PartitionTangent

namespace PartitionTangent
open Finset
variable {R : Type*} [AddCommGroup R]

def rowSum (f : ℤ → ℕ → R) : ℤ → List ℕ → R
  | _, [] => 0
  | d, b::bs => f d b + rowSum f (d+1) bs

def below (rs : List ℕ) (j : ℕ) : ℕ := rs.countP (fun b => j < b)

private theorem tall_change (F : ℤ → ℤ → R) (a j : ℕ) (d : ℤ)
    (bs : List ℕ) (sorted : bs.Pairwise (· ≥ ·)) :
    hook F a j (d-1) + rowSum (fun e b => if j < b then correction F a e j else 0) d bs =
      hook F a j (d-1+below bs j) := by
  induction bs generalizing d with
  | nil => simp [rowSum,below]
  | cons b bs ih =>
    rw [List.pairwise_cons] at sorted
    by_cases h : j < b
    · rw [rowSum,if_pos h,←add_assoc,hook_succ]
      have key := ih (d+1) sorted.2
      simp only [add_sub_cancel_right] at key
      rw [key]
      congr 1
      simp [below,h]
    · have none : ∀ e ∈ bs, ¬ j < e := fun e he => by have := sorted.1 e he; omega
      have empty' (s : List ℕ) (hs : ∀ e ∈ s, ¬ j < e) (x : ℤ) :
          rowSum (fun e b => if j < b then correction F a e j else 0) x s = 0 := by
        induction s generalizing x with
        | nil => rfl
        | cons v vs hv =>
          simp only [rowSum,if_neg (hs v (List.mem_cons_self ..)),zero_add]
          exact hv (fun z hz => hs z (List.mem_cons_of_mem _ hz)) _
      have bz : below bs j = 0 := by
        unfold below
        exact List.countP_eq_zero.mpr (by simpa using none)
      simp [rowSum,h,empty' _ none,below] at *
      try rw [bz]
      try simp_all

def allHooks (F : ℤ → ℤ → R) : List ℕ → R
  | [] => 0
  | a::bs => (∑ j ∈ range a, hook F a j (below bs j)) + allHooks F bs

def allPairs (F : ℤ → ℤ → R) : List ℕ → R
  | [] => 0
  | a::bs => pair F 0 a a + rowSum (fun d b => pair F (-d) a b + pair F d b a) 1 bs + allPairs F bs

private theorem exchange (F : ℤ → ℤ → R) (a : ℕ) (d : ℤ) (bs : List ℕ)
    (bounded : ∀ b ∈ bs, b ≤ a) :
    rowSum (singleRow F) d bs - rowSum (singleRow F) (d-1) bs +
      rowSum (fun e b => pair F (-e) a b + pair F e b a) d bs =
      ∑ j ∈ range a, rowSum (fun e b => if j < b then correction F a e j else 0) d bs := by
  induction bs generalizing d with
  | nil => simp [rowSum]
  | cons b bs ih =>
    simp only [rowSum,Finset.sum_add_distrib]
    rw [←ih (d+1) (fun c hc => bounded c (List.mem_cons_of_mem _ hc))]
    simp only [sub_add_cancel,add_sub_cancel_right]
    have part : (∑ j ∈ range a, if j < b then correction F a d j else 0) =
        ∑ j ∈ range b, correction F a d j := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_range]
      have ba := bounded b (List.mem_cons_self ..)
      omega
    rw [part,← cross_row]
    abel

/-- Tangent weights of every Young diagram, evaluated in an arbitrary abelian group. -/
theorem tangent_character (F : ℤ → ℤ → R) (rs : List ℕ) (sorted : rs.Pairwise (· ≥ ·)) :
    allHooks F rs = rowSum (singleRow F) 0 rs + allPairs F rs := by
  induction rs with
  | nil => simp [allHooks,rowSum,allPairs]
  | cons a bs ih =>
    rw [List.pairwise_cons] at sorted
    simp only [allHooks,allPairs,rowSum,zero_add]
    rw [ih sorted.2]
    have I := exchange F a 1 bs sorted.1
    norm_num at I
    have H (j : ℕ) := tall_change F a j 1 bs sorted.2
    simp only [sub_self,zero_add] at H
    simp_rw [← H,Finset.sum_add_distrib]
    rw [← I,← self_row]
    abel

end PartitionTangent
end

section
namespace CornerResidues
open Finset
variable {K M : Type*} [Field K] [CommGroup M]

def contents (u v : K) : K → List ℕ → List K
  | _, [] => []
  | c, a::rs => (List.range a).map (fun j => c+j • u) ++ contents u v (c+v) rs

private theorem list_boxes {G : Type*} [AddCommGroup G] (f : K → G) (u v c : K)
    (rs : List ℕ) :
    PartitionCorners.boxes f u v c rs =
    ((contents u v c rs).map (PartitionCorners.difference f u v)).sum := by
  induction rs generalizing c with
  | nil => rfl
  | cons a rs ih =>
    simp [PartitionCorners.boxes,contents,ih,Function.comp_def]
    simpa only [List.toFinset_range] using List.sum_toFinset _ (List.nodup_range (n:=a))

def pairWeight {A : Type*} [AddCommGroup A] (l : A → M) (u v z : A) :=
  l (z+u)*l (z+v)/(l z*l (z+u+v))

def tangentWeight {A : Type*} [AddCommGroup A] (l : A → M) (u v : A) (s : List A) :=
  (s.map (fun c => l (-c)*l (c+u+v))).prod *
  (s.map (fun c => (s.map (fun d => pairWeight l u v (c-d))).prod)).prod

theorem weight_cons {A : Type*} [AddCommGroup A] (l : A → M) (u v x : A) (s : List A) :
    tangentWeight l u v (x::s) = tangentWeight l u v s *
    (l (-x)*l (x+u+v)*pairWeight l u v 0) *
    (s.map (fun c => pairWeight l u v (c-x))).prod *
    (s.map (fun c => pairWeight l u v (x-c))).prod := by
  simp only [tangentWeight,List.map_cons,List.prod_cons,sub_self]
  simp only [List.prod_map_mul]
  ac_rfl

theorem tangentWeight_perm (l : K → M) (u v : K) {s t : List K} (h : s.Perm t) :
    tangentWeight l u v s = tangentWeight l u v t := by
  unfold tangentWeight
  rw [(h.map _).prod_eq]
  congr 1
  calc
    _ = (t.map (fun c => (s.map (fun d => pairWeight l u v (c-d))).prod)).prod := (h.map _).prod_eq
    _ = _ := by congr 1; apply List.map_congr_left; intro c _; exact (h.map _).prod_eq

/-- Reflecting or translating the corner lists turns each ratio into a product
over the cells. The order of the two coordinate directions is immaterial. -/
private theorem corner_ratio (g : K → M) (u v : K) (rs : List ℕ) :
    ((inner u v 0 rs).map g).prod / ((outer u v none 0 rs).map g).prod =
    (g 0 * ((contents u v 0 rs).map (fun c => pairWeight g u v c)).prod)⁻¹ := by
  let f := fun z => Additive.ofMul (g z)
  have key := (list_boundary f u v rs none 0).symm.trans (PartitionCorners.signed_corners f u v 0 rs)
  rw [list_boxes] at key
  have step (z : K) : (PartitionCorners.difference f u v z).toMul = pairWeight g u v z := by
    simp only [PartitionCorners.difference,f,pairWeight]
    change g (z+u)*g (z+v)/(g z)/(g (z+u+v))=_
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  have conv (w : List K) (a : K → Additive M) :
      (w.map a).sum.toMul = (w.map (fun z => (a z).toMul)).prod := by
    induction w with
    | nil => rfl
    | cons z w ih => exact congrArg ((a z).toMul * ·) ih
  have eq := congrArg Additive.toMul key
  change ((outer u v none 0 rs).map f).sum.toMul / ((inner u v 0 rs).map f).sum.toMul =
      g 0 * ((contents u v 0 rs).map (PartitionCorners.difference f u v)).sum.toMul at eq
  simp only [conv,step,f,toMul_ofMul] at eq
  rw [←eq,inv_div]

/-- Change of tangent weight on adding a single box, expressed solely by the
corner factors of its two endpoint diagrams. This holds in any commutative group. -/
theorem hook_growth (l : K → M) (u v x : K) (rs ts : List ℕ)
    (adds : (contents u v 0 ts).Perm (x::contents u v 0 rs)) :
    tangentWeight l u v (contents u v 0 ts) *
        (((inner u v 0 rs).map (fun z => l (z-x))).prod /
          ((outer u v none 0 rs).map (fun z => l (z-x))).prod) *
        (((inner u v 0 ts).map (fun z => l (x+u+v-z))).prod /
          ((outer u v none 0 ts).map (fun z => l (x+u+v-z))).prod) =
    tangentWeight l u v (contents u v 0 rs) := by
  rw [corner_ratio,corner_ratio,tangentWeight_perm l u v adds,weight_cons]
  have left (z : K) : pairWeight (fun c => l (c-x)) u v z = pairWeight l u v (z-x) := by
    simp only [pairWeight]; congr 2 <;> congr 1 <;> ring
  have right (z : K) : pairWeight (fun c => l (x+u+v-c)) u v z = pairWeight l u v (x-z) := by
    dsimp only [pairWeight]
    rw [show x+u+v-(z+u)=x-z+v by ring,show x+u+v-(z+v)=x-z+u by ring,
      show x+u+v-(z+u+v)=x-z by ring,show x+u+v-z=x-z+u+v by ring]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  simp_rw [left,right]
  rw [(adds.map _).prod_eq]
  simp only [List.map_cons,List.prod_cons,sub_self,zero_sub,sub_zero]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_inv]
  abel
end CornerResidues
end

section
namespace CornerResidues
open Finset
variable {K : Type*} [Field K] [DecidableEq K]

/-- A zero constituent in the character receives the neutral element. -/
def regular (x : K) : Kˣ := if h : x=0 then 1 else Units.mk0 x h
private theorem reg_nonzero {x : K} (h : x≠0) : ↑(regular x) = x := by simp [regular,h]
private theorem reg_zero : regular (0:K) = 1 := by simp [regular]

private theorem normal_nodes (s : Finset K) (x : K) :
    (↑(∏ z ∈ s, regular (x-z)) : K) = ∏ z ∈ s.erase x, (x-z) := by
  have good : (↑(∏ z ∈ s.erase x, regular (x-z)) : K)=∏ z ∈ s.erase x,(x-z) := by
    rw [Units.coe_prod]
    exact prod_congr rfl fun z hz => reg_nonzero (sub_ne_zero.mpr (mem_erase.mp hz).1.symm)
  by_cases mem : x ∈ s
  · rw [←s.prod_erase_mul _ mem,sub_self,reg_zero,mul_one,good]
  · rwa [erase_eq_of_notMem mem] at good ⊢

private theorem reflected_nodes (s : Finset K) (x : K) :
    (↑(∏ z ∈ s, regular (z-x)) : K) =
    (-1)^(s.erase x).card * ∏ z ∈ s.erase x, (x-z) := by
  have good : (↑(∏ z ∈ s.erase x, regular (z-x)) : K)=∏ z ∈ s.erase x,(z-x) := by
    rw [Units.coe_prod]
    exact prod_congr rfl fun z hz => reg_nonzero (sub_ne_zero.mpr (mem_erase.mp hz).1)
  have neg : (∏ z ∈ s.erase x,(z-x)) = (-1)^(s.erase x).card * ∏ z ∈ s.erase x,(x-z) := by
    simpa only [neg_sub] using (Finset.prod_neg (s:=s.erase x) (fun z => x-z))
  by_cases mem : x ∈ s
  · rw [←s.prod_erase_mul _ mem,sub_self,reg_zero,mul_one,good,neg]
  · rw [erase_eq_of_notMem mem] at good neg ⊢; exact good.trans neg

private theorem forward_ratio (a b : List K) (na : a.Nodup) (nb : b.Nodup) (x : K)
    (ha : x ∈ a.toFinset) (hb : x ∉ b.toFinset) (count : a.toFinset.card=b.toFinset.card+1) :
    (↑((b.map (fun z => regular (z-x))).prod /
       (a.map (fun z => regular (z-x))).prod) : K) = residue a.toFinset b.toFinset x := by
  rw [←List.prod_toFinset _ na,←List.prod_toFinset _ nb,Units.val_div_eq_div_val,
    reflected_nodes,reflected_nodes,erase_eq_of_notMem hb,card_erase_of_mem ha,count]
  simp only [Nat.add_sub_cancel,residue]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private theorem backward_ratio (a b : List K) (na : a.Nodup) (nb : b.Nodup) (y : K)
    (ha : y ∉ a.toFinset) :
    (↑((b.map (fun z => regular (y-z))).prod /
       (a.map (fun z => regular (y-z))).prod) : K) = (residue b.toFinset a.toFinset y)⁻¹ := by
  rw [←List.prod_toFinset _ na,←List.prod_toFinset _ nb,Units.val_div_eq_div_val,
    normal_nodes,normal_nodes,erase_eq_of_notMem ha,residue,inv_div]

/-- The parent and child tangent products satisfy detailed balance for the
residues of the two rational corner functions. No analytic limit is taken. -/
theorem detailed_balance (u v x : K) (rs ts : List ℕ)
    (adds : (contents u v 0 ts).Perm (x::contents u v 0 rs))
    (na : (outer u v none 0 rs).Nodup) (nb : (inner u v 0 rs).Nodup)
    (nc : (outer u v none 0 ts).Nodup) (nd : (inner u v 0 ts).Nodup)
    (xa : x ∈ (outer u v none 0 rs).toFinset) (xb : x ∉ (inner u v 0 rs).toFinset)
    (yc : x+u+v ∉ (outer u v none 0 ts).toFinset)
    (count : (outer u v none 0 rs).toFinset.card=(inner u v 0 rs).toFinset.card+1) :
    (↑(tangentWeight regular u v (contents u v 0 ts)) : K) *
       residue (outer u v none 0 rs).toFinset (inner u v 0 rs).toFinset x =
    (↑(tangentWeight regular u v (contents u v 0 rs)) : K) *
       residue (inner u v 0 ts).toFinset (outer u v none 0 ts).toFinset (x+u+v) := by
  have e := congrArg (fun w : Kˣ => (w : K)) (hook_growth regular u v x rs ts adds)
  simp only [Units.val_mul] at e
  rw [forward_ratio _ _ na nb x xa xb count,backward_ratio _ _ nc nd _ yc] at e
  have nz : residue (inner u v 0 ts).toFinset (outer u v none 0 ts).toFinset (x+u+v) ≠ 0 := by
    unfold residue
    apply div_ne_zero
    · exact prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr (fun h => yc (h ▸ hz))
    · exact prod_ne_zero_iff.mpr fun z hz => sub_ne_zero.mpr (mem_erase.mp hz).1.symm
  exact (div_eq_iff nz).mp (by simpa only [div_eq_mul_inv] using e)
end CornerResidues
end

section
namespace CornerResidues
open Finset
open PartitionTangent
variable {K G : Type*} [Field K] [AddCommGroup G]

private def total (s : List K) (f : K → G) := (s.map f).sum
private def line (u p : K) (a : ℕ) := (List.range a).map (fun j => p+j • u)
private def cross (s t : List K) (f : K → G) := total s fun c => total t fun d => f (c-d)
private theorem line_sum (u p : K) (a : ℕ) (f : K → G) :
    total (line u p a) f = ∑ j ∈ range a, f (p+j • u) := by
  simpa [total,line,Function.comp_def,List.toFinset_range] using
    (List.sum_toFinset (fun j => f (p+j • u)) (List.nodup_range (n:=a))).symm
omit [Field K] in
private theorem append_total (s t : List K) (f : K → G) :
    total (s++t) f=total s f+total t f := by simp [total]
private theorem append_left (s t a : List K) (f : K → G) :
    cross (s++t) a f=cross s a f+cross t a f := append_total .. 
private theorem append_right (a s t : List K) (f : K → G) :
    cross a (s++t) f=cross a s f+cross a t f := by simp [cross,total,List.sum_map_add]

private def lattice (f : K → G) (u v : K) (i j : ℤ) := f (i*v+j*u)
private def deltaAt (f : K → G) (u v z : K) := f (z+u)+f (z+v)-f z-f (z+u+v)
private def vertexAt (f : K → G) (u v c : K) := f (-c)+f (c+u+v)
private theorem difference_at (f : K → G) (u v : K) (i j : ℤ) :
    diff (lattice f u v) i j=deltaAt f u v (i*v+j*u) := by
  simp only [diff,delta,lattice,deltaAt,Int.cast_add,Int.cast_one]
  rw [show ((i:K)+1)*v+j*u=i*v+j*u+v by ring,
    show ((i:K)+1)*v+((j:K)+1)*u=i*v+j*u+u+v by ring,
    show (i:K)*v+((j:K)+1)*u=i*v+j*u+u by ring]
  abel
private theorem pair_at (f : K → G) (u v p q : K) (a b : ℕ) (i : ℤ) (shift : p-q=i*v) :
    pair (lattice f u v) i a b = cross (line u p a) (line u q b) (deltaAt f u v) := by
  unfold pair cross
  simp_rw [line_sum,difference_at]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  congr 1
  push_cast
  rw [←shift]; simp [nsmul_eq_mul]; ring
private theorem vertex_row (f : K → G) (u v off : K) (rs : List ℕ) (i : ℤ) :
    rowSum (singleRow (lattice f u v)) i rs =
    total (contents u v (i*v+off) rs) (fun c => vertexAt f u v (c-off)) := by
  induction rs generalizing i with
  | nil => rfl
  | cons a rs ih =>
    change _ = total (line u (i*v+off) a ++ _) _
    rw [rowSum,append_total,line_sum,ih (i+1)]
    congr 1
    · unfold singleRow
      apply sum_congr rfl
      intro j _
      dsimp [lattice,vertexAt]
      push_cast
      congr 2 <;> ring
    · rw [show ((i+1:ℤ):K)*v+off=i*v+off+v by push_cast; ring]

private theorem cross_rows (f : K → G) (u v p : K) (a : ℕ) (rs : List ℕ) (i : ℤ) :
    rowSum (fun d b => pair (lattice f u v) (-d) a b + pair (lattice f u v) d b a) i rs =
    cross (line u p a) (contents u v (p+i*v) rs) (deltaAt f u v) +
    cross (contents u v (p+i*v) rs) (line u p a) (deltaAt f u v) := by
  induction rs generalizing i with
  | nil => simp [rowSum,contents,cross,total]
  | cons b rs ih =>
    change _ = cross _ (line u (p+i*v) b ++ _) _ + cross (line u (p+i*v) b ++ _) _ _
    rw [rowSum,ih (i+1),append_left,append_right,
      pair_at f u v p (p+i*v) a b (-i) (by push_cast; ring),
      pair_at f u v (p+i*v) p b a i (by ring)]
    rw [show p+((i+1:ℤ):K)*v=p+i*v+v by push_cast; ring]
    abel

private theorem all_pairs_at (f : K → G) (u v p : K) (rs : List ℕ) :
    allPairs (lattice f u v) rs=cross (contents u v p rs) (contents u v p rs) (deltaAt f u v) := by
  induction rs generalizing p with
  | nil => rfl
  | cons a rs ih =>
    change _=cross (line u p a ++ _) (line u p a ++ _) _
    rw [allPairs,ih (p+v),pair_at f u v p p a a 0 (by simp),cross_rows f u v p a rs 1]
    simp only [Int.cast_one,one_mul,append_left,append_right]
    abel

/-- The product of vertex and pair weights is exactly the ordinary arm/leg
tangent character for every Young diagram, for any unit-valued test function. -/
theorem hook_character {M : Type*} [CommGroup M] (l : K → M) (u v : K) (rs : List ℕ)
    (sorted : rs.Pairwise (· ≥ ·)) :
    (allHooks (lattice (fun c => Additive.ofMul (l c)) u v) rs).toMul =
      tangentWeight l u v (contents u v 0 rs) := by
  let f := fun z => Additive.ofMul (l z)
  rw [tangent_character _ _ sorted,vertex_row f u v 0 rs 0,all_pairs_at f u v 0 rs]
  simp only [Int.cast_zero,zero_mul,add_zero,sub_zero]
  have conv (s : List K) (a : K → Additive M) :
      (total s a).toMul = (s.map (fun z => (a z).toMul)).prod := by
    induction s with
    | nil => rfl
    | cons z s ih => exact congrArg ((a z).toMul * ·) ih
  have edge (z : K) : (deltaAt f u v z).toMul = pairWeight l u v z := by
    change l (z+u)*l (z+v)/l z/l (z+u+v)=_
    rw [div_div]; rfl
  simp only [toMul_add]
  simp only [cross,conv,edge,tangentWeight]
  rfl
end CornerResidues
end

section
namespace CornerResidues
open Finset PartitionTangent CompanionPartitionFormula

private def height (rs : List ℕ) (i j : ℕ) :=
  ((range rs.length).filter (fun k => i<k ∧ j<rs[k]?.getD 0)).card

private theorem below_sum (rs : List ℕ) (j : ℕ) :
    below rs j = ∑ k ∈ range rs.length, if j < rs[k]?.getD 0 then 1 else 0 := by
  induction rs with
  | nil => simp [below]
  | cons a rs ih =>
    rw [List.length_cons,sum_range_succ']
    simp [below,List.countP_cons,below] at ih ⊢
    rw [ih]

private theorem first_height (a : ℕ) (rs : List ℕ) (j : ℕ) :
    height (a::rs) 0 j=below rs j := by
  rw [height,card_filter,List.length_cons,sum_range_succ',below_sum]
  simp

private theorem later_height (a : ℕ) (rs : List ℕ) (i j : ℕ) :
    height (a::rs) (i+1) j=height rs i j := by
  simp only [height,card_filter,List.length_cons,sum_range_succ',List.getElem?_cons_succ,
    Nat.add_lt_add_iff_right,not_lt_zero, false_and,if_false,add_zero]

private theorem hook_rows {G : Type*} [AddCommGroup G] (F : ℤ → ℤ → G) (rs : List ℕ) :
    allHooks F rs = ∑ i ∈ range rs.length, ∑ j ∈ range (rs[i]?.getD 0),
       hook F (rs[i]?.getD 0) j (height rs i j) := by
  induction rs with
  | nil => simp [allHooks]
  | cons a rs ih =>
    rw [allHooks,ih,List.length_cons,sum_range_succ']
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,later_height,first_height]
    abel

theorem cell_sum {G : Type*} [AddCommMonoid G] {n : ℕ}
    (p : Nat.Partition n) (f : ℕ × ℕ → G) :
    ∑ b ∈ cells p, f b =
    ∑ i ∈ range (rows p).length, ∑ j ∈ range ((rows p)[i]?.getD 0), f (i,j) := by
  unfold cells
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  have mem : (rows p)[i]?.getD 0 ∈ p.parts := by
    rw [List.getElem?_eq_getElem (mem_range.mp hi),Option.getD_some]
    exact (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
  have bound := Nat.Partition.le_of_mem_parts mem
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  omega

/-- Both site statements use these indexed arm and leg weights. This identifies
their actual finite product with the vertex and pair factors on box contents. -/
theorem site_hooks {M : Type*} [CommGroup M] (l : Coeff → M) {n : ℕ} (p : Nat.Partition n) :
    (∏ b ∈ cells p, l (weight1 p b) * l (weight2 p b)) =
      tangentWeight l t2 t1 (contents t2 t1 0 (rows p)) := by
  let F := fun i j : ℤ => Additive.ofMul (l ((i:Coeff)*t1 + (j:Coeff)*t2))
  have eq := hook_character l t2 t1 (rows p) (Multiset.pairwise_sort ..)
  change (allHooks F (rows p)).toMul = _ at eq
  rw [←eq,hook_rows,toMul_sum]
  apply Additive.ofMul.injective
  simp only [ofMul_prod,ofMul_mul,ofMul_toMul]
  rw [cell_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j hj
  have jlt := mem_range.mp hj
  simp only [hook,F,weight1,weight2,arm,leg,height]
  push_cast [Nat.cast_sub (show j ≤ (rows p)[i]?.getD 0 by omega),
    Nat.cast_sub (show 1 ≤ (rows p)[i]?.getD 0 - j by omega)]
  congr 3 <;> ring

end CornerResidues
end

section
namespace CornerResidues
open Finset CompanionPartitionFormula
private abbrev PolyRing := MvPolynomial (Fin 2) ℚ

theorem coordinate_zero (i j : ℤ) (eq : (i:Coeff)*t1+(j:Coeff)*t2=0) : i=0 ∧ j=0 := by
  let p : PolyRing := (i:PolyRing)*MvPolynomial.X 0+(j:PolyRing)*MvPolynomial.X 1
  have zero : p=0 := by
    apply IsFractionRing.injective PolyRing Coeff
    simpa [p,t1,t2] using eq
  have h (f : Fin 2 → ℚ) : (i:ℚ)*f 0+(j:ℚ)*f 1=0 := by
    simpa [p] using congrArg (MvPolynomial.eval f) zero
  constructor
  · have hi := h ![1,0]
    simpa using hi
  · have hj := h ![0,1]
    simpa using hj

theorem site_weights_nonzero {n : ℕ} (p : Nat.Partition n) (b : ℕ × ℕ) :
    weight1 p b ≠ 0 ∧ weight2 p b ≠ 0 := by
  constructor
  · intro h
    have e := coordinate_zero ((leg p b : ℤ)+1) (-(arm p b : ℤ)) (by
      push_cast; simpa [weight1,sub_eq_add_neg] using h)
    omega
  · intro h
    have e := coordinate_zero (-(leg p b : ℤ)) ((arm p b : ℤ)+1) (by
      push_cast; simpa [weight2] using h)
    omega

noncomputable def siteDen {n : ℕ} (p : Nat.Partition n) : Coeff :=
  ∏ b ∈ cells p, weight1 p b * weight2 p b

theorem site_den_eq {n : ℕ} (p : Nat.Partition n) :
    siteDen p=↑(tangentWeight regular t2 t1 (contents t2 t1 0 (rows p))) := by
  rw [←site_hooks,Units.coe_prod,siteDen]
  apply prod_congr rfl
  intro b _
  obtain ⟨h₁,h₂⟩ := site_weights_nonzero p b
  simp [regular,h₁,h₂]

/-- Balance for the products of the actual two tangent weights in the registered formulas. -/
theorem site_edge_balance {n : ℕ} (p : Nat.Partition n) (q : Nat.Partition (n+1)) (x : Coeff)
    (adds : (contents t2 t1 0 (rows q)).Perm (x::contents t2 t1 0 (rows p)))
    (na : (outer t2 t1 none 0 (rows p)).Nodup) (nb : (inner t2 t1 0 (rows p)).Nodup)
    (nc : (outer t2 t1 none 0 (rows q)).Nodup) (nd : (inner t2 t1 0 (rows q)).Nodup)
    (xa : x ∈ (outer t2 t1 none 0 (rows p)).toFinset) (xb : x ∉ (inner t2 t1 0 (rows p)).toFinset)
    (yc : x+t2+t1 ∉ (outer t2 t1 none 0 (rows q)).toFinset)
    (count : (outer t2 t1 none 0 (rows p)).toFinset.card=(inner t2 t1 0 (rows p)).toFinset.card+1) :
    siteDen q * residue (outer t2 t1 none 0 (rows p)).toFinset
        (inner t2 t1 0 (rows p)).toFinset x =
    siteDen p * residue (inner t2 t1 0 (rows q)).toFinset
        (outer t2 t1 none 0 (rows q)).toFinset (x+t2+t1) := by
  rw [site_den_eq,site_den_eq]
  exact detailed_balance t2 t1 x _ _ adds na nb nc nd xa xb yc count
end CornerResidues
end

section
namespace CornerResidues
open Finset CompanionPartitionFormula
private noncomputable abbrev rowOuter := outer t2 t1
private noncomputable abbrev rowInner := inner t2 t1

private theorem grid {c : Coeff} {i j k l : ℕ}
    (eq : c+(i:Coeff)*t1+(j:Coeff)*t2=c+(k:Coeff)*t1+(l:Coeff)*t2) :
    i=k ∧ j=l := by
  have pair := coordinate_zero ((i:ℤ)-k) ((j:ℤ)-l) (by push_cast; linear_combination eq)
  omega

private theorem outer_location {c z : Coeff} {rs : List ℕ} {prev : Option ℕ} (h : z ∈ rowOuter prev c rs) :
    ∃ i j : ℕ, z=c+(i:Coeff)*t1+(j:Coeff)*t2 ∧ (i=0 → j=rs.headD 0) := by
  induction rs generalizing c prev with
  | nil =>
    simp [rowOuter,outer] at h
    exact ⟨0,0,by simp [h],by simp⟩
  | cons a rs ih =>
    change z ∈ (_ ++ outer t2 t1 (some a) (c+t1) rs) at h
    rcases List.mem_append.mp h with h | h
    · split at h <;> simp_all
      exact ⟨0,a,by simp,by simp⟩
    · obtain ⟨i,j,eq,_⟩ := ih h
      exact ⟨i+1,j,by rw [eq]; push_cast; ring,by omega⟩

private theorem inner_location {c z : Coeff} {rs : List ℕ} (h : z ∈ rowInner c rs) :
    ∃ i j : ℕ, z=c+((i+1:ℕ):Coeff)*t1+(j:Coeff)*t2 := by
  induction rs generalizing c with
  | nil => simp [rowInner,inner] at h
  | cons a rs ih =>
    change z ∈ (_ ++ inner t2 t1 (c+t1) rs) at h
    rcases List.mem_append.mp h with h | h
    · split at h <;> simp_all
      exact ⟨0,a,by simp⟩
    · obtain ⟨i,j,eq⟩ := ih h
      exact ⟨i+1,j,by rw [eq]; push_cast; ring⟩

private theorem valid_corners (rs : List ℕ) (pos : ∀ r ∈ rs, 0<r) (prev : Option ℕ) (c : Coeff) :
    (rowOuter prev c rs).Nodup ∧ (rowInner c rs).Nodup ∧ (rowOuter prev c rs).Disjoint (rowInner c rs) := by
  induction rs generalizing prev c with
  | nil => simp [rowOuter,rowInner,outer,inner]
  | cons a rs ih =>
    obtain ⟨ho,hi,hd⟩ := ih (fun r hr => pos r (List.mem_cons_of_mem _ hr)) (some a) (c+t1)
    have avoidO : c+a • t2 ∉ rowOuter (some a) (c+t1) rs := by
      intro mem
      obtain ⟨i,j,eq,_⟩ := outer_location mem
      have h := grid (c:=c) (i:=0) (j:=a) (k:=i+1) (l:=j) (by push_cast; simp [nsmul_eq_mul] at eq; linear_combination eq)
      omega
    have low (c' : Coeff) (a' : ℕ) : c'+a' • t2 ∉ rowInner c' rs := by
      intro mem
      obtain ⟨i,j,eq⟩ := inner_location mem
      have h := grid (c:=c') (i:=0) (j:=a') (k:=i+1) (l:=j) (by simpa [nsmul_eq_mul] using eq)
      omega
    have far : c+a • t2 ∉ rowInner (c+t1) rs := by
      intro mem
      obtain ⟨i,j,eq⟩ := inner_location mem
      have h := grid (c:=c) (i:=0) (j:=a) (k:=i+2) (l:=j) (by push_cast at eq ⊢; simp [nsmul_eq_mul] at eq; linear_combination eq)
      omega
    have across : c+a • t2 ≠ c+t1+a • t2 := by
      intro eq
      have h := grid (c:=c) (i:=0) (j:=a) (k:=1) (l:=a) (by simpa [nsmul_eq_mul] using eq)
      omega
    have other (gap : rs.head? ≠ some a) : c+t1+a • t2 ∉ rowOuter (some a) (c+t1) rs := by
      intro mem
      obtain ⟨i,j,eq,first⟩ := outer_location mem
      obtain ⟨ind,col⟩ := grid (c:=c+t1) (i:=0) (j:=a) (k:=i) (l:=j) (by simpa [nsmul_eq_mul] using eq)
      have same : a=rs.headD 0 := col.trans (first ind.symm)
      cases rs with
      | nil => exact (pos a (by simp)).ne' (by simpa using same)
      | cons b bs => exact gap (by simp [same])
    change ((if prev=some a then [] else [c+a • t2]) ++ rowOuter (some a) (c+t1) rs).Nodup ∧
      ((if rs.head?=some a then [] else [c+t1+a • t2]) ++ rowInner (c+t1) rs).Nodup ∧
      ((if prev=some a then [] else [c+a • t2]) ++ rowOuter (some a) (c+t1) rs).Disjoint
      ((if rs.head?=some a then [] else [c+t1+a • t2]) ++ rowInner (c+t1) rs)
    by_cases h₁ : prev=some a <;> by_cases h₂ : rs.head?=some a <;>
      simp_all [List.disjoint_cons_left,List.disjoint_cons_right]

theorem site_valid {n : ℕ} (p : Nat.Partition n) :
    (rowOuter none 0 (rows p)).Nodup ∧ (rowInner 0 (rows p)).Nodup ∧
    (rowOuter none 0 (rows p)).Disjoint (rowInner 0 (rows p)) :=
  valid_corners _ (fun _ hr => p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hr)) none 0

private theorem has_inner (a : ℕ) (rs : List ℕ) (c : Coeff) : rowInner c (a::rs) ≠ [] := by
  induction rs generalizing a c with
  | nil => simp [rowInner,inner]
  | cons b bs ih =>
    change _ ++ rowInner (c+t1) (b::bs) ≠ []
    simp [ih]

private theorem row_size {n : ℕ} (p : Nat.Partition n) : (rows p).sum=n := by
  rw [← Multiset.sum_coe,rows,Multiset.sort_eq,p.parts_sum]

noncomputable def addNodes {n : ℕ} (p : Nat.Partition n) := (rowOuter none 0 (rows p)).toFinset
noncomputable def remNodes {n : ℕ} (p : Nat.Partition n) := (rowInner 0 (rows p)).toFinset

theorem site_down_total {n : ℕ} (hn : 0<n) (p : Nat.Partition n) :
    ∑ y ∈ remNodes p, residue (remNodes p) (addNodes p) y = (n:Coeff)*t2*t1 := by
  obtain ⟨na,nb,_⟩ := site_valid p
  have sum := row_size p
  have has : (rowInner 0 (rows p)).toFinset.Nonempty := by
    rw [List.toFinset_nonempty_iff]
    cases e : rows p with
    | nil => rw [e] at sum; simp at sum; omega
    | cons a rs => exact has_inner a rs 0
  have h := (growth_totals t2 t1 (rows p) na nb has).2
  rw [sum] at h
  change 2*(∑ y ∈ remNodes p, residue (remNodes p) (addNodes p) y)=_ at h
  linear_combination h/2

theorem site_balance {n : ℕ} (p : Nat.Partition n) (q : Nat.Partition (n+1)) (x : Coeff)
    (adds : (contents t2 t1 0 (rows q)).Perm (x::contents t2 t1 0 (rows p)))
    (parent : x ∈ addNodes p) (child : x+t2+t1 ∈ remNodes q) :
    siteDen q * residue (addNodes p) (remNodes p) x =
    siteDen p * residue (remNodes q) (addNodes q) (x+t2+t1) := by
  obtain ⟨a,b,h⟩ := site_valid p
  obtain ⟨c,d,g⟩ := site_valid q
  apply site_edge_balance p q x adds a b c d parent
  · intro bad
    exact h (List.mem_toFinset.mp parent) (List.mem_toFinset.mp bad)
  · intro bad
    exact g (List.mem_toFinset.mp bad) (List.mem_toFinset.mp child)
  · exact corner_count t2 t1 _ a b

noncomputable def shapeMass {n : ℕ} (p : Nat.Partition n) : Coeff :=
  n.factorial*(t1*t2)^n/siteDen p

private theorem den_nonzero {n : ℕ} (p : Nat.Partition n) : siteDen p≠0 := by
  rw [site_den_eq]
  exact Units.ne_zero _

private theorem axes_nonzero : t1≠0 ∧ t2≠0 := by
  constructor
  · intro h
    have c := coordinate_zero 1 0 (by simpa using h)
    omega
  · intro h
    have c := coordinate_zero 0 1 (by simpa using h)
    omega

/-- Stationarity on an individual edge with the factorial and both coordinate
parameters in the normalization used by the two registered partition sums. -/
theorem site_mass_balance {n : ℕ} (p : Nat.Partition n) (q : Nat.Partition (n+1)) (x : Coeff)
    (adds : (contents t2 t1 0 (rows q)).Perm (x::contents t2 t1 0 (rows p)))
    (parent : x ∈ addNodes p) (child : x+t2+t1 ∈ remNodes q) :
    shapeMass p * residue (addNodes p) (remNodes p) x =
    shapeMass q * (residue (remNodes q) (addNodes q) (x+t2+t1) / ((n+1:ℕ)*t2*t1)) := by
  have bal := site_balance p q x adds parent child
  obtain ⟨nv,nu⟩ := axes_nonzero
  have d := den_nonzero p
  have e := den_nonzero q
  have nz : ((n:Coeff)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold shapeMass
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp [nv,nu,d,e,nz]
  linear_combination (n.factorial : Coeff)*bal
end CornerResidues
end

section
namespace CornerResidues
open CompanionPartitionFormula

/-- Add the cell in zero-based row i and column j. Row lengths stay positive. -/
inductive BoxStep : ℕ → ℕ → List ℕ → List ℕ → Prop
  | bottom : BoxStep 0 0 [] [1]
  | head (a : ℕ) (rs : List ℕ) : BoxStep 0 (a+1) ((a+1)::rs) ((a+2)::rs)
  | tail (b : ℕ) {i j : ℕ} {rs ts : List ℕ} : BoxStep i j rs ts →
      BoxStep (i+1) j (b::rs) (b::ts)

namespace BoxStep
theorem size {i j rs ts} (h : BoxStep i j rs ts) : ts.sum=rs.sum+1 := by
  induction h with
  | bottom => rfl
  | head => simp; omega
  | tail _ _ ih => simp [ih,Nat.add_assoc]

theorem child_unique {i j rs ts us} (h : BoxStep i j rs ts) (k : BoxStep i j rs us) : ts=us := by
  induction h generalizing us with
  | bottom => cases k; rfl
  | head => cases k; rfl
  | tail b e ih => cases k with | tail _ k => rw [ih k]

theorem parent_unique {i j rs ts us} (h : BoxStep i j rs ts) (k : BoxStep i j us ts) : rs=us := by
  induction h generalizing us with
  | bottom => cases k; rfl
  | head => cases k; rfl
  | tail b e ih => cases k with | tail _ k => rw [ih k]

theorem cell_list {i j rs ts} (h : BoxStep i j rs ts) {K : Type*} [Field K] (u v c : K) :
    (contents u v c ts).Perm ((c+i*v+j*u)::contents u v c rs) := by
  induction h generalizing c with
  | bottom => simp [contents]
  | head a rs =>
    rw [contents,contents,(show List.range (a+2) = List.range (a+1) ++ [a+1] from List.range_succ),List.map_append,List.append_assoc]
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      Nat.cast_zero,zero_mul,add_zero,nsmul_eq_mul]
    exact List.perm_middle
  | @tail b i j rs ts e ih =>
    let l := (List.range b).map (fun k => c+k • u)
    change (l++contents u v (c+v) ts).Perm (_::(l++contents u v (c+v) rs))
    rw [show c+((i+1:ℕ):K)*v+j*u=c+v+i*v+j*u by push_cast; ring]
    exact ((ih (c+v)).append_left l).trans List.perm_middle
end BoxStep

def ValidRows (prev : Option ℕ) (rs : List ℕ) : Prop :=
  rs.Pairwise (· ≥ ·) ∧ (∀ r ∈ rs, 0<r) ∧
  ∀ a, prev=some a → 0<a ∧ ∀ r ∈ rs, r≤a

private theorem tail_valid {prev b rs} (h : ValidRows prev (b::rs)) : ValidRows (some b) rs := by
  obtain ⟨s,p,_⟩ := h
  rw [List.pairwise_cons] at s
  exact ⟨s.2,fun r hr => p r (by simp [hr]),fun a eq => by
    cases eq
    exact ⟨p b (by simp),s.1⟩⟩

private theorem cons_valid {prev b rs ts}
    (h : ValidRows prev (b::rs)) (t : ValidRows (some b) ts) : ValidRows prev (b::ts) := by
  obtain ⟨_,p,cap⟩ := h
  obtain ⟨s,pos,bound⟩ := t
  obtain ⟨bp,le⟩ := bound b rfl
  refine ⟨List.pairwise_cons.mpr ⟨le,s⟩,?_,?_⟩
  · intro r hr; rcases List.mem_cons.mp hr with rfl | rmem
    · exact bp
    · exact pos _ rmem
  · intro a ha
    obtain ⟨ap,old⟩ := cap a ha
    refine ⟨ap,?_⟩
    intro r hr
    have ba := old b (List.mem_cons_self ..)
    rcases List.mem_cons.mp hr with rfl | h
    · exact ba
    · exact (le r h).trans ba

/-- Every listed addable corner produces a valid larger diagram and a removable corner. -/
theorem outer_step {prev rs} (valid : ValidRows prev rs) (c z : Coeff)
    (hz : z ∈ outer t2 t1 prev c rs) :
    ∃ i j ts, BoxStep i j rs ts ∧ z=c+i*t1+j*t2 ∧ ValidRows prev ts ∧
      z+t2+t1 ∈ inner t2 t1 c ts := by
  induction rs generalizing c prev with
  | nil =>
    simp [outer] at hz
    subst z
    refine ⟨0,0,[1],.bottom,by simp,?_,?_⟩
    · exact ⟨by simp,by simp,fun a ha => ⟨(valid.2.2 a ha).1,by simp; have := (valid.2.2 a ha).1; omega⟩⟩
    · simp [inner,add_comm,add_left_comm]
  | cons a rs ih =>
    change z ∈ (_ ++ outer t2 t1 (some a) (c+t1) rs) at hz
    rcases List.mem_append.mp hz with hz | hz
    · split at hz
      · simp at hz
      next gap =>
        obtain ⟨s,p,cap⟩ := valid
        have ap := p a (List.mem_cons_self ..)
        obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ap)
        simp at hz
        subst z
        rw [List.pairwise_cons] at s
        have ne : rs.head? ≠ some (a+2) := by
          intro eq
          have := s.1 _ (List.mem_of_mem_head? (show a+2 ∈ rs.head? from eq ▸ rfl))
          omega
        refine ⟨0,a+1,(a+2)::rs,.head ..,by simp,?_,?_⟩
        · refine ⟨List.pairwise_cons.mpr ⟨fun b hb => by have := s.1 b hb; omega,s.2⟩,?_,?_⟩
          · intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · omega
            · exact p _ (List.mem_cons_of_mem _ hb)
          · intro k hk
            obtain ⟨kp,bnd⟩ := cap k hk
            have ak := bnd (a+1) (List.mem_cons_self ..)
            have diff : k≠a+1 := fun e => gap (hk.trans (congrArg some e))
            refine ⟨kp,fun b hb => ?_⟩
            rcases List.mem_cons.mp hb with rfl | hb
            · omega
            · exact bnd _ (List.mem_cons_of_mem _ hb)
        · rw [inner,if_neg ne]
          apply List.mem_append_left
          simp only [List.mem_singleton,nsmul_eq_mul]
          push_cast; ring
    · obtain ⟨i,j,ts,edge,eq,vt,rem⟩ := ih (tail_valid valid) (c+t1) hz
      refine ⟨i+1,j,a::ts,.tail a edge,?_,cons_valid valid vt,?_⟩
      · rw [eq]; push_cast; ring
      · rw [inner]; exact List.mem_append_right _ rem

/-- Every listed removable corner has a valid predecessor and the reverse addition. -/
theorem inner_step {prev ts} (valid : ValidRows prev ts) (c y : Coeff)
    (hy : y ∈ inner t2 t1 c ts) :
    ∃ i j rs, BoxStep i j rs ts ∧ y=(c+i*t1+j*t2)+t2+t1 ∧ ValidRows prev rs ∧
      c+i*t1+j*t2 ∈ outer t2 t1 prev c rs := by
  induction ts generalizing prev c with
  | nil => simp [inner] at hy
  | cons b ts ih =>
    change y ∈ (_ ++ inner t2 t1 (c+t1) ts) at hy
    rcases List.mem_append.mp hy with hy | hy
    · split at hy
      · simp at hy
      next gap =>
        obtain ⟨s,p,cap⟩ := valid
        rw [List.pairwise_cons] at s
        simp at hy
        subst y
        have bp := p b (List.mem_cons_self ..)
        have strict : ∀ a ∈ ts, a < b := by
          intro a ha
          cases ts with
          | nil => simp at ha
          | cons d ds =>
            have bd := s.1 d (List.mem_cons_self ..)
            have ne : d≠b := fun e => gap (by simp [e])
            rw [List.pairwise_cons] at s
            rcases List.mem_cons.mp ha with rfl | ha
            · omega
            · have := s.2.1 _ ha; omega
        cases b with
        | zero => omega
        | succ k =>
          cases k with
          | zero =>
            have nil : ts=[] := by
              cases ts with
              | nil => rfl
              | cons d ds =>
                have lo := p d (by simp); have hi := strict d (by simp); omega
            subst ts
            exact ⟨0,0,[],.bottom,by simp [add_comm,add_left_comm],
              ⟨by simp,by simp,fun a ha => ⟨(cap a ha).1,by simp⟩⟩,by simp [outer]⟩
          | succ k =>
            have gap' : prev≠some (k+1) := by
              intro eq
              have := (cap _ eq).2 _ (List.mem_cons_self ..)
              omega
            refine ⟨0,k+1,(k+1)::ts,.head ..,by simp; ring,?_,?_⟩
            · refine ⟨List.pairwise_cons.mpr ⟨fun a ha => by have := strict a ha; omega,s.2⟩,?_,?_⟩
              · intro a ha; rcases List.mem_cons.mp ha with rfl | ha
                · omega
                · exact p _ (List.mem_cons_of_mem _ ha)
              · intro a ha
                obtain ⟨ap,bnd⟩ := cap a ha
                refine ⟨ap,fun k' hk => ?_⟩
                rcases List.mem_cons.mp hk with rfl | hk
                · have := bnd _ (List.mem_cons_self ..); omega
                · exact bnd _ (List.mem_cons_of_mem _ hk)
            · rw [outer,if_neg gap']; apply List.mem_append_left; simp [nsmul_eq_mul]
    · obtain ⟨i,j,rs,edge,eq,vr,add⟩ := ih (tail_valid valid) (c+t1) hy
      have pos : c+(↑(i+1):Coeff)*t1+j*t2=c+t1+i*t1+j*t2 := by push_cast; ring
      refine ⟨i+1,j,b::rs,.tail b edge,by rw [pos,eq],cons_valid valid vr,?_⟩
      rw [pos,outer]; exact List.mem_append_right _ add
end CornerResidues
end

section
namespace CornerResidues
open Finset CompanionPartitionFormula

private theorem valid_rows {n : ℕ} (p : Nat.Partition n) : ValidRows none (rows p) :=
  ⟨Multiset.pairwise_sort .., fun r hr => p.parts_pos ((Multiset.mem_sort _).mp hr), by simp⟩

private theorem rows_total {n : ℕ} (p : Nat.Partition n) : (rows p).sum=n := by
  rw [←Multiset.sum_coe,rows,Multiset.sort_eq,p.parts_sum]

private def ofRows {n : ℕ} (rs : List ℕ) (valid : ValidRows none rs) (size : rs.sum=n) :
    Nat.Partition n := ⟨rs,fun h => valid.2.1 _ h,size⟩
private theorem rows_ofRows {n : ℕ} (rs : List ℕ) (valid : ValidRows none rs) (size : rs.sum=n) :
    rows (ofRows rs valid size)=rs := by
  simpa [rows,ofRows] using List.mergeSort_eq_self (r:=(· ≥ ·)) valid.1

private theorem rows_injective {n : ℕ} (p q : Nat.Partition n) (eq : rows p=rows q) : p=q := by
  apply Nat.Partition.ext
  simpa [rows] using congrArg (fun rs : List ℕ => (rs:Multiset ℕ)) eq

noncomputable def cellValue (i j : ℕ) : Coeff := i*t1+j*t2
private theorem cell_injective {i j k l} (eq : cellValue i j=cellValue k l) : i=k ∧ j=l := by
  unfold cellValue at eq
  have z := coordinate_zero ((i:ℤ)-k) ((j:ℤ)-l) (by push_cast; linear_combination eq)
  omega

abbrev Outgoing (n : ℕ) := (p : Nat.Partition n) × ↥(addNodes p)
abbrev Incoming (n : ℕ) := (q : Nat.Partition (n+1)) × ↥(remNodes q)

def SameEdge {n : ℕ} (a : Outgoing n) (b : Incoming n) : Prop :=
  ∃ i j, a.2.val=cellValue i j ∧ b.2.val=a.2.val+t2+t1 ∧ BoxStep i j (rows a.1) (rows b.1)

private theorem forward_exists {n : ℕ} (a : Outgoing n) : ∃ b : Incoming n, SameEdge a b := by
  obtain ⟨p,x⟩ := a
  obtain ⟨i,j,ts,h,xv,vt,rem⟩ := outer_step (valid_rows p) 0 x (List.mem_toFinset.mp x.property)
  have size : ts.sum=n+1 := h.size.trans (by rw [rows_total])
  let q := ofRows ts vt size
  have eq : rows q=ts := rows_ofRows .. 
  have mem : (x:Coeff)+t2+t1 ∈ remNodes q := List.mem_toFinset.mpr (by rwa [eq])
  exact ⟨⟨q,⟨_,mem⟩⟩,i,j,by simpa [cellValue] using xv,rfl,by simpa only [eq] using h⟩

private theorem backward_exists {n : ℕ} (b : Incoming n) : ∃ a : Outgoing n, SameEdge a b := by
  obtain ⟨q,y⟩ := b
  obtain ⟨i,j,rs,h,yv,vr,add⟩ := inner_step (valid_rows q) 0 y (List.mem_toFinset.mp y.property)
  have size : rs.sum=n := by have := h.size; rw [rows_total] at this; omega
  let p := ofRows rs vr size
  have eq : rows p=rs := rows_ofRows ..
  have mem : cellValue i j ∈ addNodes p := List.mem_toFinset.mpr (by rw [eq]; simpa [cellValue] using add)
  exact ⟨⟨p,⟨_,mem⟩⟩,i,j,rfl,by simpa [cellValue] using yv,by simpa only [eq] using h⟩

private theorem forward_unique {n : ℕ} {a : Outgoing n} {b d : Incoming n}
    (h : SameEdge a b) (k : SameEdge a d) : b=d := by
  obtain ⟨p,x⟩ := a
  obtain ⟨q,y⟩ := b
  obtain ⟨r,z⟩ := d
  obtain ⟨i,j,xv,yv,edge⟩ := h
  obtain ⟨i',j',xv',zv,next⟩ := k
  obtain ⟨rfl,rfl⟩ := cell_injective (xv.symm.trans xv')
  obtain rfl := rows_injective q r (edge.child_unique next)
  congr 1
  exact Subtype.ext (yv.trans zv.symm)

private theorem backward_unique {n : ℕ} {a d : Outgoing n} {b : Incoming n}
    (h : SameEdge a b) (k : SameEdge d b) : a=d := by
  obtain ⟨q,y⟩ := b
  obtain ⟨p,x⟩ := a
  obtain ⟨r,z⟩ := d
  obtain ⟨i,j,xv,yv,edge⟩ := h
  obtain ⟨i',j',zv,yv',next⟩ := k
  have xz : (x:Coeff)=(z:Coeff) := add_right_cancel (add_right_cancel (yv.symm.trans yv'))
  obtain ⟨rfl,rfl⟩ := cell_injective (xv.symm.trans (xz.trans zv))
  obtain rfl := rows_injective p r (edge.parent_unique next)
  congr 1
  exact Subtype.ext xz

/-- The identical set of one-box steps enumerated by source or by destination. -/
noncomputable def edgeEquiv (n : ℕ) : Outgoing n ≃ Incoming n where
  toFun a := (forward_exists a).choose
  invFun b := (backward_exists b).choose
  left_inv a := backward_unique (backward_exists _).choose_spec (forward_exists a).choose_spec
  right_inv b := forward_unique (forward_exists _).choose_spec (backward_exists b).choose_spec

theorem edge_spec {n : ℕ} (a : Outgoing n) : SameEdge a (edgeEquiv n a) :=
  (forward_exists a).choose_spec

noncomputable def nextShape {n : ℕ} (p : Nat.Partition n) (x : ↥(addNodes p)) : Nat.Partition (n+1) :=
  (edgeEquiv n ⟨p,x⟩).1

theorem next_contents {n : ℕ} (p : Nat.Partition n) (x : ↥(addNodes p)) :
    (contents t2 t1 0 (rows (nextShape p x))).Perm
      (x.val::contents t2 t1 0 (rows p)) := by
  obtain ⟨i,j,xv,_,edge⟩ := edge_spec (n:=n) ⟨p,x⟩
  change x.val=cellValue i j at xv
  rw [xv]
  simpa [nextShape,cellValue] using edge.cell_list t2 t1 0

private theorem edge_mass {n : ℕ} (a : Outgoing n) :
    let b := edgeEquiv n a
    shapeMass a.1 * residue (addNodes a.1) (remNodes a.1) a.2 =
    shapeMass b.1 * (residue (remNodes b.1) (addNodes b.1) b.2 / ((n+1:ℕ)*t2*t1)) := by
  obtain ⟨p,x⟩ := a
  let b := edgeEquiv n ⟨p,x⟩
  obtain ⟨i,j,xv,yv,_⟩ := edge_spec (n:=n) ⟨p,x⟩
  change b.2.val=x.val+t2+t1 at yv
  change _=shapeMass b.1 * (residue (remNodes b.1) (addNodes b.1) b.2.val / _)
  rw [yv]
  exact site_mass_balance p _ _ (next_contents p x) x.property (yv ▸ b.2.property)

private theorem down_one {n : ℕ} (q : Nat.Partition (n+1)) :
    ∑ y : ↥(remNodes q), residue (remNodes q) (addNodes q) y / ((n+1:ℕ)*t2*t1) = 1 := by
  have hv : t1≠0 := by intro h; have := coordinate_zero 1 0 (by simpa using h); omega
  have hu : t2≠0 := by intro h; have := coordinate_zero 0 1 (by simpa using h); omega
  rw [← sum_div, sum_coe_sort (remNodes q) (residue (remNodes q) (addNodes q)), site_down_total (by omega),div_self]
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) hu) hv

/-- For every observable on the next level, a single growth step reproduces its
expectation under the hook masses in the registered partition sums. -/
theorem growth_sum {n : ℕ} (f : Nat.Partition (n+1) → Coeff) :
    ∑ q, shapeMass q*f q = ∑ p : Nat.Partition n, shapeMass p *
      ∑ x : ↥(addNodes p), residue (addNodes p) (remNodes p) x * f (nextShape p x) := by
  classical
  let g := fun b : Incoming n => shapeMass b.1 *
      (residue (remNodes b.1) (addNodes b.1) b.2 / ((n+1:ℕ)*t2*t1)) * f b.1
  have incoming : ∑ b, g b=∑ q,shapeMass q*f q := by
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro q _
    simp only [g,←sum_mul,←mul_sum,down_one,mul_one]
  rw [←incoming,←(edgeEquiv n).sum_comp g,Fintype.sum_sigma]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  dsimp only [g]
  rw [←edge_mass (n:=n) ⟨p,x⟩]
  exact mul_assoc .. 

end CornerResidues
end

section
open PowerSeries
namespace GrowthFactors

variable {R : Type*} [CommRing R]

/-- Factor of the corner generating series; constant term one gives an inverse over any ring. -/
noncomputable def linear (c : R) : (PowerSeries R)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (show IsUnit (PowerSeries.constantCoeff (1 - C c * X)) by simp)).unit

@[simp] theorem linear_val (c : R) :
    (linear c : PowerSeries R) = 1 - C c * X := IsUnit.unit_spec _

noncomputable def cell (c u v : R) : (PowerSeries R)ˣ :=
  linear c * linear (c+u+v) / (linear (c+u) * linear (c+v))

/-- The difference of the cell factor from one is a multiple of u*v. -/
theorem cell_eq (c u v : R) :
    (cell c u v : PowerSeries R) =
    1 - (C (u*v) * X^2) * (((linear (c+u) * linear (c+v))⁻¹ : (PowerSeries R)ˣ) : PowerSeries R) := by
  let D := linear (c+u) * linear (c+v)
  have h : ((linear c * linear (c+u+v) : (PowerSeries R)ˣ) : PowerSeries R) =
      (D : PowerSeries R) - C (u*v) * X^2 := by
    simp [D, linear_val, map_add, map_mul]
    ring
  change ↑(linear c * linear (c+u+v) * D⁻¹) = 1 - _ * (↑D⁻¹ : PowerSeries R)
  rw [Units.val_mul, h, sub_mul]
  exact congrArg (fun x : PowerSeries R => x - C (u*v) * X^2 * (↑D⁻¹ : PowerSeries R)) D.val_inv

noncomputable def logLin (c : R) : Additive (PowerSeries R)ˣ :=
  Additive.ofMul (linear c)⁻¹

noncomputable def cells (u v c : R) : List ℕ → (PowerSeries R)ˣ
  | [] => 1
  | r::rs => (∏ j ∈ Finset.range r, cell (c+j • u) u v) * cells u v (c+v) rs

theorem difference_cell (c u v : R) :
    (PartitionCorners.difference logLin u v c).toMul = cell c u v := by
  simp [PartitionCorners.difference, logLin, cell, div_eq_mul_inv]
  ac_rfl

theorem boxes_product (c u v : R) (rs : List ℕ) :
    (PartitionCorners.boxes logLin u v c rs).toMul = cells u v c rs := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    simp [PartitionCorners.boxes, cells, difference_cell, ih]

/-- The product of the removable-corner factors divided by the addable-corner factors
    equals the product of the cell factors, in the full formal series ring. -/
theorem corner_product (u v : R) (rs : List ℕ) :
    (PartitionCorners.boundary logLin u v none 0 rs).toMul = cells u v 0 rs := by
  rw [PartitionCorners.signed_corners]
  change (linear 0)⁻¹ * _ = _
  rw [show (PartitionCorners.boxes logLin u v 0 rs).toMul = cells u v 0 rs from boxes_product ..]
  have hz : linear (0:R) = 1 := Units.ext (by simp)
  simp [hz]

end GrowthFactors
end

section
namespace CornerResidues
open Finset Polynomial
variable {K : Type*} [Field K] [DecidableEq K]

private theorem reversed_nodes (a : Finset K) :
    reflect a.card (Lagrange.nodal a id) = ∏ z ∈ a, (1 - C z*X) := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert z a hz ih =>
    have nod : Lagrange.nodal (insert z a) id = (X-C z)*Lagrange.nodal a id := by
      simp [Lagrange.nodal,hz]
    rw [card_insert_of_notMem hz,nod,add_comm a.card 1,reflect_mul _ _ (by simp) (by simp),
      reflect_sub,reflect_one_X,reflect_C,ih,prod_insert hz]
    simp

private noncomputable def reflectAdd (d : ℕ) : K[X] →+ K[X] where
  toFun := reflect d
  map_zero' := reflect_zero
  map_add' p q := reflect_add p q d

private theorem reversed_interpolation (a b : Finset K) (num : a.card=b.card+1) :
    ∏ y ∈ b, (1 - C y*X) =
    ∑ x ∈ a, C (residue a b x)*∏ z ∈ a.erase x, (1 - C z*X) := by
  have deg : (Lagrange.nodal b (id : K → K)).degree < a.card := by
    rw [Lagrange.degree_nodal]
    exact_mod_cast (show b.card<a.card by omega)
  have interp := Lagrange.eq_interpolate (s:=a) (v:=id) Function.injective_id.injOn deg
  rw [Lagrange.interpolate_eq_sum] at interp
  have rev := congrArg (reflectAdd b.card) interp
  rw [map_sum] at rev
  change reflect b.card (Lagrange.nodal b id) = _ at rev
  rw [←reversed_nodes,rev]
  apply sum_congr rfl
  intro x hx
  change reflect b.card (C _ * Lagrange.nodal (a.erase x) id)=_
  rw [reflect_C_mul,show b.card=(a.erase x).card by rw [card_erase_of_mem hx,num];omega,
      reversed_nodes]
  simp [residue,Lagrange.eval_nodal]

/-- Expanding the rational corner function at infinity gives all the weighted
moments together, including when zero itself is an addable corner. -/
theorem residue_series (a b : Finset K) (num : a.card=b.card+1) :
    ∑ x ∈ a, PowerSeries.C (residue a b x) *
        (((GrowthFactors.linear x)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) =
    (↑((∏ y ∈ b, GrowthFactors.linear y)/(∏ x ∈ a, GrowthFactors.linear x)) : PowerSeries K) := by
  let U := ∏ x ∈ a, GrowthFactors.linear x
  let V := ∏ y ∈ b, GrowthFactors.linear y
  let L := fun z : K => (GrowthFactors.linear z : PowerSeries K)
  have poly := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=K)) (reversed_interpolation a b num)
  simp only [map_prod,map_sum,map_mul,map_sub,map_one,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X,Polynomial.coe_C,←GrowthFactors.linear_val] at poly
  change (∏ y ∈ b,L y)=∑ x ∈ a, PowerSeries.C (residue a b x)*∏ z ∈ a.erase x,L z at poly
  change _=(↑(V/U) : PowerSeries K)
  apply_fun (fun p : PowerSeries K => p*(U:PowerSeries K)) using (IsUnit.mul_left_injective U.isUnit)
  change (∑ x ∈ a, _)*_ = (↑(V/U) : PowerSeries K)*_
  rw [←Units.val_mul,div_mul_cancel,sum_mul,show (V:PowerSeries K)=∏ y ∈ b, L y from Units.coe_prod ..]
  rw [show (∏ y ∈ b,L y)=_ from poly]
  apply sum_congr rfl
  intro x hx
  rw [mul_assoc]
  congr 1
  have eq : U=(GrowthFactors.linear x)*(∏ z ∈ a.erase x,GrowthFactors.linear z) :=
    (a.mul_prod_erase _ hx).symm
  rw [eq,Units.val_mul,←mul_assoc,←Units.val_mul,inv_mul_cancel,Units.val_one,one_mul,Units.coe_prod]

omit [DecidableEq K] in
theorem linear_coeff (x : K) (d : ℕ) :
    PowerSeries.coeff d (((GrowthFactors.linear x)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) = x^d := by
  let m := PowerSeries.rescale x (PowerSeries.mk (1 : ℕ → K))
  have inv : m*(GrowthFactors.linear x : PowerSeries K)=1 := by
    simpa [m,map_sub,PowerSeries.rescale_X,GrowthFactors.linear_val] using
      congrArg (PowerSeries.rescale x) (PowerSeries.mk_one_mul_one_sub_eq_one (S:=K))
  have eq : m=(((GrowthFactors.linear x)⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) := by
    calc
      m = m*((GrowthFactors.linear x : PowerSeries K)*↑(GrowthFactors.linear x)⁻¹) := by rw [←Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
      _ = _ := by rw [←mul_assoc,inv,one_mul]
  rw [←eq]
  simp [m,PowerSeries.coeff_rescale]

open CompanionPartitionFormula
theorem site_kernel {n : ℕ} (p : Nat.Partition n) :
    (↑((∏ y ∈ remNodes p, GrowthFactors.linear y)/(∏ x ∈ addNodes p, GrowthFactors.linear x)) : PowerSeries Coeff)
      = (GrowthFactors.cells t2 t1 0 (rows p) : PowerSeries Coeff) := by
  obtain ⟨ha,hb,_⟩ := site_valid p
  rw [←GrowthFactors.corner_product,list_boundary]
  have conv (s : List Coeff) :
      ((s.map GrowthFactors.logLin).sum).toMul = ((s.map GrowthFactors.linear).prod)⁻¹ := by
    induction s with
    | nil => simp
    | cons x s ih =>
      simp [GrowthFactors.logLin,List.map_cons,ih,mul_comm] at *
  change _ = (↑(((outer t2 t1 none 0 (rows p)).map GrowthFactors.logLin).sum.toMul /
                ((inner t2 t1 0 (rows p)).map GrowthFactors.logLin).sum.toMul) : PowerSeries Coeff)
  rw [conv,conv,←List.prod_toFinset _ ha,←List.prod_toFinset _ hb]
  congr 1
  simp only [addNodes,remNodes,div_eq_mul_inv,inv_inv]
  apply mul_comm

/-- Conditional moments of the added content in the original hook sum. -/
theorem site_moment {n : ℕ} (p : Nat.Partition n) (d : ℕ) :
    (∑ x ∈ addNodes p, residue (addNodes p) (remNodes p) x * x^d) =
    PowerSeries.coeff d (GrowthFactors.cells t2 t1 0 (rows p) : PowerSeries Coeff) := by
  obtain ⟨a,b,_⟩ := site_valid p
  have e := congrArg (PowerSeries.coeff d)
    ((residue_series (addNodes p) (remNodes p) (corner_count t2 t1 _ a b)).trans (site_kernel p))
  simpa only [map_sum,PowerSeries.coeff_C_mul,linear_coeff] using e
end CornerResidues
end

section
namespace CornerResidues
open Finset CompanionPartitionFormula
abbrev Axes := MvPolynomial (Fin 2) ℚ
abbrev HistoryPoly := MvPolynomial ℕ Axes

noncomputable def historyEval (cs : List Coeff) : HistoryPoly →+* Coeff :=
  MvPolynomial.eval₂Hom (algebraMap Axes Coeff) (fun j => cs[j]?.getD 0)
noncomputable def headPolynomial : HistoryPoly →+* Polynomial HistoryPoly :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun i =>
    match i with
    | 0 => Polynomial.X
    | j+1 => Polynomial.C (MvPolynomial.X j))

private theorem head_eval (x : Coeff) (cs : List Coeff) (P : HistoryPoly) :
    historyEval (x::cs) P = (headPolynomial P).eval₂ (historyEval cs) x := by
  have eq : historyEval (x::cs) =
      (Polynomial.eval₂RingHom (historyEval cs) x).comp headPolynomial := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [historyEval,headPolynomial]
    · intro j; cases j <;> simp [historyEval,headPolynomial]
  exact DFunLike.congr_fun eq P

theorem series_cell_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c u v : R) :
    PowerSeries.map f (GrowthFactors.cell c u v : PowerSeries R) =
      (GrowthFactors.cell (f c) (f u) (f v) : PowerSeries S) := by
  let m := Units.map (PowerSeries.map f).toMonoidHom
  have line (z : R) : m (GrowthFactors.linear z) = GrowthFactors.linear (f z) := by
    apply Units.ext
    change PowerSeries.map f (GrowthFactors.linear z : PowerSeries R)=_
    simp [GrowthFactors.linear_val]
  have h : m (GrowthFactors.cell c u v)=GrowthFactors.cell (f c) (f u) (f v) := by
    simp only [GrowthFactors.cell,map_mul,map_div,line,map_add]
  exact congrArg (fun w : (PowerSeries S)ˣ => (w : PowerSeries S)) h

private theorem cell_list_product {R : Type*} [Field R] (u v c : R) (rs : List ℕ)
    :
    ((contents u v c rs).map (fun x => (GrowthFactors.cell x u v : PowerSeries R))).prod =
       (GrowthFactors.cells u v c rs : PowerSeries R) := by
  induction rs generalizing c with
  | nil => simp [contents,GrowthFactors.cells]
  | cons a rs ih =>
    simp only [contents,GrowthFactors.cells,List.map_append,List.prod_append,List.map_map,
      ih,Units.val_mul,Units.coe_prod]
    congr 1

theorem contents_length {n : ℕ} (p : Nat.Partition n) : (contents t2 t1 0 (rows p)).length=n := by
  have length (rs : List ℕ) (c : Coeff) : (contents t2 t1 c rs).length=rs.sum := by
    induction rs generalizing c <;> simp [contents, *]
  rw [length,←Multiset.sum_coe,rows,Multiset.sort_eq,p.parts_sum]

noncomputable def historyMoment (n d : ℕ) : HistoryPoly :=
  PowerSeries.coeff d (∏ j : Fin n,
    (GrowthFactors.cell (MvPolynomial.X j.val : HistoryPoly)
      (MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.C (MvPolynomial.X 0)) : PowerSeries HistoryPoly))

theorem eval_moment {n : ℕ} (p : Nat.Partition n) {cs : List Coeff}
    (perm : cs.Perm (contents t2 t1 0 (rows p))) (d : ℕ) :
    historyEval cs (historyMoment n d) = ∑ x ∈ addNodes p, residue (addNodes p) (remNodes p) x * x^d := by
  have len := perm.length_eq.trans (contents_length p)
  rw [historyMoment,←PowerSeries.coeff_map,map_prod, site_moment,←cell_list_product]
  congr 1
  simp_rw [series_cell_map]
  let g := fun x : Coeff => (GrowthFactors.cell x t2 t1 : PowerSeries Coeff)
  simp only [historyEval,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_C]
  change (∏ j : Fin n, g (cs[j.val]?.getD 0)) = (List.map g _).prod
  rw [←(perm.map g).prod_eq,←List.prod_ofFn]
  congr 1
  change List.ofFn (g ∘ (fun j : Fin n => cs[j.val]?.getD 0)) = _
  rw [←List.map_ofFn,show List.ofFn (fun j : Fin n => cs[j.val]?.getD 0)=cs by
    subst n
    calc
      _ = List.ofFn cs.get := by congr 1; funext j; simp
      _ = cs := List.ofFn_get cs]

/-- Eliminate the most recent content variable, using an ordinary polynomial
in the two axes and the previous content variables for each of its moments. -/
noncomputable def eliminateHead (n : ℕ) (P : HistoryPoly) : HistoryPoly :=
  (headPolynomial P).sum (fun d a => a*historyMoment n d)

theorem eliminate_head_correct {n : ℕ} (p : Nat.Partition n) (P : HistoryPoly) {cs : List Coeff}
    (perm : cs.Perm (contents t2 t1 0 (rows p))) :
    historyEval cs (eliminateHead n P) = ∑ x : ↥(addNodes p),
      residue (addNodes p) (remNodes p) x * historyEval (x.val::cs) P := by
  let w := residue (addNodes p) (remNodes p)
  rw [eliminateHead,Polynomial.sum_def,map_sum]
  simp_rw [map_mul,eval_moment p perm,head_eval,Polynomial.eval₂_eq_sum,Polynomial.sum_def,mul_sum]
  rw [sum_comm]
  let q := headPolynomial P
  trans ∑ y ∈ addNodes p, ∑ d ∈ q.support, w y * (historyEval cs (q.coeff d) * y^d)
  · apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro d _
    dsimp [q,w]; ring
  · exact (sum_coe_sort (addNodes p) (fun y => ∑ d ∈ q.support,
      w y * (historyEval cs (q.coeff d)*y^d))).symm
end CornerResidues
end

section
namespace CornerResidues
open Finset CompanionPartitionFormula

/-- Expectation along the true one-box transitions. The last content is stored first. -/
noncomputable def pathSum : (n : ℕ) → (Nat.Partition n → List Coeff → Coeff) → Coeff
  | 0,f => f default []
  | n+1,f => pathSum n (fun p cs => ∑ x : ↥(addNodes p),
        residue (addNodes p) (remNodes p) x * f (nextShape p x) (x.val::cs))

theorem path_congr (n : ℕ) (f g : Nat.Partition n → List Coeff → Coeff)
    (eq : ∀ p cs, cs.Perm (contents t2 t1 0 (rows p)) → f p cs = g p cs) :
    pathSum n f=pathSum n g := by
  induction n with
  | zero =>
    apply eq
    simp [rows,contents]
  | succ n ih =>
    apply ih
    intro p cs h
    apply sum_congr rfl
    intro x _
    rw [eq _ _ ((h.cons x.val).trans (next_contents p x).symm)]

theorem path_forget (n : ℕ) (f : Nat.Partition n → Coeff) :
    pathSum n (fun p _ => f p) = ∑ p, shapeMass p*f p := by
  induction n with
  | zero => simp [pathSum,shapeMass,siteDen,rows,cells]
  | succ n ih =>
    rw [growth_sum]
    exact ih _

/-- A polynomial calculator over the two coordinate variables alone. -/
noncomputable def integrateHistory : ℕ → HistoryPoly → Axes
  | 0,P => MvPolynomial.eval (fun _ => 0) P
  | n+1,P => integrateHistory n (eliminateHead n P)

private theorem empty_eval (P : HistoryPoly) :
    historyEval [] P = algebraMap Axes Coeff (MvPolynomial.eval (fun _ : ℕ => (0:Axes)) P) := by
  have e : historyEval [] = (algebraMap Axes Coeff).comp (MvPolynomial.eval (fun _ : ℕ => (0:Axes))) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [historyEval]
    · intro j; simp [historyEval]
  exact DFunLike.congr_fun e P

/-- Polynomiality includes all order-dependent polynomial observables of the history. -/
theorem history_polynomial (n : ℕ) (P : HistoryPoly) :
    pathSum n (fun _ cs => historyEval cs P) = algebraMap Axes Coeff (integrateHistory n P) := by
  induction n generalizing P with
  | zero => exact empty_eval P
  | succ n ih =>
    rw [integrateHistory,←ih (eliminateHead n P),pathSum]
    apply path_congr
    intro p cs perm
    exact (eliminate_head_correct p P perm).symm

end CornerResidues
end

section
namespace CornerResidues
open Finset CompanionPartitionFormula

/-- Apply a rational series to the product of a coordinate and the series parameter. -/
noncomputable def scaledRat {R : Type*} [CommRing R] [Algebra ℚ R] (z : R) :
    PowerSeries ℚ →+* PowerSeries R :=
  (PowerSeries.rescale z).comp (PowerSeries.map (algebraMap ℚ R))

noncomputable def scaledUnit {R : Type*} [CommRing R] [Algebra ℚ R]
    (h : (PowerSeries ℚ)ˣ) (z : R) : (PowerSeries R)ˣ :=
  Units.map (scaledRat z).toMonoidHom h

private theorem map_scaled {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (z : R) (h : PowerSeries ℚ) :
    PowerSeries.map f (scaledRat z h) = scaledRat (f z) h := by
  have scalar : f.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim .. 
  ext d
  simp only [scaledRat,RingHom.comp_apply,PowerSeries.coeff_map,PowerSeries.coeff_rescale,map_mul,map_pow]
  rw [←RingHom.comp_apply,scalar]

private theorem map_unit {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (z : R) (h : (PowerSeries ℚ)ˣ) :
    Units.map (PowerSeries.map f).toMonoidHom (scaledUnit h z) = scaledUnit h (f z) := by
  apply Units.ext
  exact map_scaled f z (h : PowerSeries ℚ)

theorem map_tangent {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (u v : R) (h : (PowerSeries ℚ)ˣ) (cs : List R) :
    PowerSeries.map f (tangentWeight (M:=(PowerSeries R)ˣ) (scaledUnit h) u v cs : PowerSeries R) =
    (tangentWeight (M:=(PowerSeries S)ˣ) (scaledUnit h) (f u) (f v) (cs.map f) : PowerSeries S) := by
  let m := Units.map (PowerSeries.map f).toMonoidHom
  change (↑(m (tangentWeight (M:=(PowerSeries R)ˣ) (scaledUnit h) u v cs)) : PowerSeries S) = _
  congr 1
  simp only [tangentWeight,pairWeight,map_mul,map_div,map_list_prod,List.map_map,Function.comp_def,
    m,map_unit,map_neg,map_add,map_sub]

noncomputable def marks {R : Type*} [CommRing R] [Algebra ℚ R] (φ ψ : PowerSeries ℚ)
    (k : ℕ) (shift : R) (cs : List R) : PowerSeries R :=
  ((cs.map (fun c => scaledRat (c+shift) φ)).sum)^k *
    (cs.map (fun c => scaledRat (c+shift) ψ)).prod

theorem map_marks {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (φ ψ : PowerSeries ℚ) (k : ℕ) (shift : R) (cs : List R) :
    PowerSeries.map f (marks φ ψ k shift cs)=marks φ ψ k (f shift) (cs.map f) := by
  simp only [marks,map_mul,map_pow,map_list_sum,map_list_prod,List.map_map,Function.comp_def,
    map_scaled,map_add]

private theorem marks_perm (φ ψ : PowerSeries ℚ) (k : ℕ) (shift : Coeff) {a b : List Coeff}
    (p : a.Perm b) : marks φ ψ k shift a = marks φ ψ k shift b := by
  unfold marks
  rw [(p.map _).sum_eq,(p.map _).prod_eq]

noncomputable def markedHistory (n : ℕ) (φ ψ : PowerSeries ℚ) (k : ℕ) (shift : Axes)
    (h : (PowerSeries ℚ)ˣ) : PowerSeries HistoryPoly :=
  let coords := List.ofFn (fun i : Fin n => (MvPolynomial.X i.val : HistoryPoly))
  marks φ ψ k (MvPolynomial.C shift) coords *
  (tangentWeight (M:=(PowerSeries HistoryPoly)ˣ) (scaledUnit h) (MvPolynomial.C (MvPolynomial.X 1))
    (MvPolynomial.C (MvPolynomial.X 0)) coords : PowerSeries HistoryPoly)

noncomputable def markedDiagram {n : ℕ} (p : Nat.Partition n) (φ ψ : PowerSeries ℚ) (k : ℕ)
    (shift : Axes) (h : (PowerSeries ℚ)ˣ) : PowerSeries Coeff :=
  marks φ ψ k (algebraMap Axes Coeff shift) (contents t2 t1 0 (rows p)) *
    ∏ b ∈ cells p, scaledRat (weight1 p b) h.val * scaledRat (weight2 p b) h.val

private theorem eval_marked {n : ℕ} (p : Nat.Partition n) {cs : List Coeff}
    (perm : cs.Perm (contents t2 t1 0 (rows p))) (φ ψ : PowerSeries ℚ) (k : ℕ)
    (shift : Axes) (h : (PowerSeries ℚ)ˣ) :
    PowerSeries.map (historyEval cs) (markedHistory n φ ψ k shift h) = markedDiagram p φ ψ k shift h := by
  have len := perm.length_eq.trans (contents_length p)
  have coords : (List.ofFn (fun i : Fin n => (MvPolynomial.X i.val : HistoryPoly))).map (historyEval cs) = cs := by
    rw [List.map_ofFn]
    simp only [Function.comp_def,historyEval,MvPolynomial.eval₂Hom_X']
    subst n
    calc
      _ = List.ofFn cs.get := by congr 1; funext j; simp
      _ = _ := List.ofFn_get cs
  rw [markedHistory,map_mul,map_marks,map_tangent,coords,marks_perm _ _ _ _ perm,tangentWeight_perm _ _ _ perm]
  simp only [historyEval,MvPolynomial.eval₂Hom_C]
  unfold markedDiagram
  congr 1
  change (↑(tangentWeight (scaledUnit h : Coeff → (PowerSeries Coeff)ˣ) t2 t1 (contents t2 t1 0 (rows p))) : PowerSeries Coeff) = _
  rw [←site_hooks (scaledUnit h : Coeff → (PowerSeries Coeff)ˣ) p,Units.coe_prod]
  rfl

/-- Clearing all n hook factors suffices for every genus and both arbitrary
content markings. The resulting coefficients are polynomials in the axes. -/
theorem marked_expectation (n : ℕ) (φ ψ : PowerSeries ℚ) (k : ℕ) (shift : Axes)
    (h : (PowerSeries ℚ)ˣ) (d : ℕ) :
    (∑ p : Nat.Partition n, shapeMass p * PowerSeries.coeff d (markedDiagram p φ ψ k shift h)) =
    algebraMap Axes Coeff (integrateHistory n (PowerSeries.coeff d (markedHistory n φ ψ k shift h))) := by
  rw [←path_forget n (fun p => PowerSeries.coeff d (markedDiagram p φ ψ k shift h)),←history_polynomial]
  apply path_congr
  intro p cs perm
  rw [←PowerSeries.coeff_map,eval_marked p perm]

end CornerResidues
end

section
/-! Exact finite-degree reductions for the two partition denominator questions. -/

section
open scoped BigOperators PowerSeries
open HahnSeries OMA.S_mo_375271

namespace DrewPartition

noncomputable def atWeight (w : Coeff) : PowerSeries ℚ →+* PowerSeries Coeff :=
  (PowerSeries.rescale w).comp (PowerSeries.map (algebraMap ℚ Coeff))

noncomputable def liftSeries : PowerSeries Coeff →+* Series := ofPowerSeries ℤ Coeff

noncomputable def shiftDown (g : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun j => PowerSeries.coeff (j+1) g)

noncomputable def normalized (g : PowerSeries ℚ) (w : Coeff) : PowerSeries Coeff :=
  PowerSeries.C w⁻¹ * atWeight w (shiftDown g)⁻¹

theorem inverse_weight (g : PowerSeries ℚ) (g0 : PowerSeries.coeff 0 g=0)
    (g1 : PowerSeries.coeff 1 g≠0) (w : Coeff) :
    (scaled g w)⁻¹ = single (-1 : ℤ) 1 * liftSeries (normalized g w) := by
  let e := liftSeries.comp (atWeight w)
  have splitg : g=PowerSeries.X * shiftDown g := by
    simpa only [← PowerSeries.coeff_zero_eq_constantCoeff_apply,g0,map_zero,add_zero,shiftDown] using
      PowerSeries.eq_X_mul_shift_add_const g
  have unit : PowerSeries.constantCoeff (shiftDown g)≠0 := by
    simpa [← PowerSeries.coeff_zero_eq_constantCoeff_apply,shiftDown] using g1
  have prod : e (shiftDown g) * e (shiftDown g)⁻¹=1 :=
    (map_mul e _ _).symm.trans ((congrArg e (PowerSeries.mul_inv_cancel _ unit)).trans (map_one e))
  have invEq : (e (shiftDown g))⁻¹=e (shiftDown g)⁻¹ := by
    exact inv_eq_of_mul_eq_one_right prod
  have x : e PowerSeries.X = single (1 : ℤ) w := by
    simp [e,atWeight,liftSeries,PowerSeries.rescale_X,ofPowerSeries_X,ofPowerSeries_C,C_apply,single_mul_single]
  change (e g)⁻¹=_
  calc
    _ = (e PowerSeries.X * e (shiftDown g))⁻¹ := by rw [← map_mul,← splitg]
    _ = single (-1 : ℤ) w⁻¹ * e (shiftDown g)⁻¹ := by rw [mul_inv_rev,x,inv_single,invEq,mul_comm]
    _ = _ := by
      simp only [normalized,liftSeries,e,RingHom.comp_apply,map_mul,ofPowerSeries_C,C_apply,← mul_assoc,single_mul_single,add_zero,one_mul]

noncomputable def localFactor (psi g : PowerSeries ℚ) (c w v : Coeff) : PowerSeries Coeff :=
  atWeight c psi * normalized g w * normalized g v

set_option maxHeartbeats 900000 in
theorem factor_regular (psi g : PowerSeries ℚ) (g0 : PowerSeries.coeff 0 g=0)
    (g1 : PowerSeries.coeff 1 g≠0) (c w v : Coeff) :
    scaled psi c / (scaled g w * scaled g v) =
      single (-2 : ℤ) 1 * liftSeries (localFactor psi g c w v) := by
  change liftSeries (atWeight c psi) / _ = _
  rw [div_eq_mul_inv,mul_inv_rev,inverse_weight g g0 g1 w,inverse_weight g g0 g1 v]
  simp only [localFactor,map_mul]
  have h : (single (-1 : ℤ) (1 : Coeff))*single (-1 : ℤ) 1 = single (-2 : ℤ) 1 := by
    rw [single_mul_single]; norm_num
  rw [← h]
  ring

theorem sum_rows {n : ℕ} (p : Nat.Partition n) :
    ∑ i : Fin (rows p).length, (rows p).get i = n := by
  have h := List.sum_ofFn (f := fun i : Fin (rows p).length => (rows p).get i)
  rw [List.ofFn_get] at h
  rw [← h]
  simpa [rows, ← Multiset.sum_coe] using p.parts_sum

theorem card_cells {n : ℕ} (p : Nat.Partition n) : (cells p).card = n := by
  classical
  rw [cells, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product,
    ← Fin.sum_univ_eq_sum_range]
  trans ∑ i : Fin (rows p).length, (rows p).get i
  · apply Finset.sum_congr rfl
    intro i _
    have hi : (rows p).get i ≤ n := by
      apply Nat.Partition.le_of_mem_parts (p := p)
      simpa [rows] using List.get_mem (rows p) i
    have heq : (rows p)[i.val]? = some ((rows p).get i) := by simp
    simp only [heq, Option.getD_some]
    rw [← Finset.sum_filter]
    have hr : (Finset.range n).filter (fun j => j < (rows p).get i) =
        Finset.range ((rows p).get i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hr]
    simp
  · exact sum_rows p

theorem prod_shifts {ι : Type*} (s : Finset ι) (d : ι → ℤ) (v : ι → Series) :
    (∏ i ∈ s, single (d i) (1 : Coeff) * v i) = single (∑ i ∈ s,d i) 1 * ∏ i ∈ s,v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi,ih]
    rw [← one_mul (1 : Coeff),← single_mul_single]
    simp only [one_mul]
    ring

noncomputable def regularTerm {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (k : ℕ) (phi psi g : PowerSeries ℚ) : PowerSeries Coeff :=
  algebraMap ℚ (PowerSeries Coeff) (((-1 : ℚ) ^ (rows p).length *
    (Nat.factorial ((rows p).length - 1) : ℚ)) / (aut p : ℚ)) *
    (∑ i, ∑ b ∈ cells (q i), atWeight (location b) phi)^k *
    ∏ i, ∏ b ∈ cells (q i),localFactor psi g (location b) (weight1 (q i) b) (weight2 (q i) b)

theorem summand_regular {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (k : ℕ) (phi psi g : PowerSeries ℚ) (g0 : PowerSeries.coeff 0 g=0)
    (g1 : PowerSeries.coeff 1 g≠0) :
    summand p q k phi psi g = single (-2*(n : ℤ)) 1 * liftSeries (regularTerm p q k phi psi g) := by
  unfold summand regularTerm
  simp_rw [factor_regular psi g g0 g1]
  simp only [prod_shifts, Finset.sum_const,card_cells,nsmul_eq_mul]
  rw [← Finset.sum_mul,← Nat.cast_sum,sum_rows]
  simp only [map_mul,map_pow,map_sum,map_prod,RingHom.map_rat_algebraMap]
  simp only [mul_comm (n : ℤ) (-2)]
  dsimp only [scaled,liftSeries,atWeight,RingHom.comp_apply]
  ring

theorem constant_regular (n k : ℕ) (phi psi g : PowerSeries ℚ) (g0 : PowerSeries.coeff 0 g=0)
    (g1 : PowerSeries.coeff 1 g≠0) :
    constantTerm n k phi psi g = PowerSeries.coeff (2*n)
      (∑ p : Nat.Partition n, ∑ q : InnerPartitions p, regularTerm p q k phi psi g) := by
  unfold constantTerm
  simp_rw [summand_regular _ _ _ _ _ _ g0 g1]
  simp only [← Finset.mul_sum,← map_sum,coeff_single_mul,zero_sub,one_mul]
  rw [show -(-2*(n : ℤ))=((2*n : ℕ) : ℤ) by push_cast; ring]
  exact HahnSeries.ofPowerSeries_apply_coeff _ _

end DrewPartition

end

section
open scoped BigOperators PowerSeries
open OMA.S_mo_375271
namespace DrewPartition

def Agree {R : Type*} [CommRing R] (N : ℕ) (f g : PowerSeries R) :=
  ∀ i<N,PowerSeries.coeff i f=PowerSeries.coeff i g

private theorem agree_trunc {R : Type*} [CommRing R] {N : ℕ} {f g : PowerSeries R} :
    Agree N f g ↔ PowerSeries.trunc N f=PowerSeries.trunc N g := by
  constructor
  · intro h
    ext i
    simp only [PowerSeries.coeff_trunc]
    split <;> simp_all [Agree]
  · intro h i hi
    simpa [PowerSeries.coeff_trunc,hi] using congrArg (fun t => Polynomial.coeff t i) h

theorem agree_mul {R : Type*} [CommRing R] {N : ℕ} {a b c d : PowerSeries R}
    (h : Agree N a b) (k : Agree N c d) : Agree N (a*c) (b*d) := by
  apply agree_trunc.mpr
  rw [← PowerSeries.trunc_trunc_mul_trunc (n:=N) a c,← PowerSeries.trunc_trunc_mul_trunc (n:=N) b d,
      agree_trunc.mp h,agree_trunc.mp k]

private theorem agree_pow {R : Type*} [CommRing R] {N : ℕ} {a b : PowerSeries R}
    (h : Agree N a b) (k : ℕ) : Agree N (a^k) (b^k) := by
  apply agree_trunc.mpr
  rw [← PowerSeries.trunc_trunc_pow a N k,← PowerSeries.trunc_trunc_pow b N k,agree_trunc.mp h]

theorem agree_sum {R ι : Type*} [CommRing R] {N : ℕ} (s : Finset ι) {a b : ι → PowerSeries R}
    (h : ∀ j∈s,Agree N (a j) (b j)) : Agree N (∑ j ∈ s,a j) (∑ j ∈ s,b j) := by
  intro i hi
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun j hj => h j hj i hi)

theorem agree_prod {R ι : Type*} [CommRing R] {N : ℕ} (s : Finset ι) {a b : ι → PowerSeries R}
    (h : ∀ j∈s,Agree N (a j) (b j)) : Agree N (∏ j ∈ s,a j) (∏ j ∈ s,b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i hi; rfl
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx,Finset.prod_insert hx]
    exact agree_mul (h x (Finset.mem_insert_self ..)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem agree_inverse {N : ℕ} {a b : PowerSeries ℚ}
    (h : Agree N a b) : Agree N a⁻¹ b⁻¹ := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have z := h 0 (Nat.zero_lt_of_lt hi)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_zero_eq_constantCoeff_apply] at z
    rw [PowerSeries.coeff_inv,PowerSeries.coeff_inv,z]
    split
    · rfl
    · congr 1
      apply Finset.sum_congr rfl
      intro x hx
      split
      · have forward : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rw [h x.1 (by omega), ih x.2 (by assumption) (by omega)]
      · rfl

private theorem agree_atWeight {N : ℕ} {a b : PowerSeries ℚ} (h : Agree N a b) (w : Coeff) :
    Agree N (atWeight w a) (atWeight w b) := by
  intro i hi
  simp only [atWeight,RingHom.comp_apply,PowerSeries.coeff_rescale,PowerSeries.coeff_map,h i hi]

theorem agree_normalized {N : ℕ} {g γ : PowerSeries ℚ} (h : Agree (N+1) g γ) (w : Coeff) :
    Agree N (normalized g w) (normalized γ w) := by
  apply agree_mul (fun _ _ => rfl)
  apply agree_atWeight
  apply agree_inverse
  intro i hi
  simpa only [shiftDown,PowerSeries.coeff_mk] using h (i+1) (by omega)

private theorem agree_term {N n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (k : ℕ) {phi phi' psi psi' g g' : PowerSeries ℚ}
    (a : Agree N phi phi') (b : Agree N psi psi') (c : Agree (N+1) g g') :
    Agree N (regularTerm p q k phi psi g) (regularTerm p q k phi' psi' g') := by
  unfold regularTerm
  apply agree_mul
  · apply agree_mul (fun _ _ => rfl)
    exact agree_pow (agree_sum _ (fun i _ => agree_sum _ (fun j _ => agree_atWeight a _))) k
  · apply agree_prod _ (fun i _ => agree_prod _ (fun j _ => ?_))
    exact agree_mul (agree_mul (agree_atWeight b _) (agree_normalized c _)) (agree_normalized c _)

theorem constant_depends_on_finite_inputs (n k : ℕ) (phi phi' psi psi' g g' : PowerSeries ℚ)
    (g0 : PowerSeries.coeff 0 g=0) (g1 : PowerSeries.coeff 1 g≠0)
    (a : ∀ i≤2*n, PowerSeries.coeff i phi=PowerSeries.coeff i phi')
    (b : ∀ i≤2*n, PowerSeries.coeff i psi=PowerSeries.coeff i psi')
    (c : ∀ i≤2*n+1, PowerSeries.coeff i g=PowerSeries.coeff i g') :
    constantTerm n k phi psi g=constantTerm n k phi' psi' g' := by
  have z : PowerSeries.coeff 0 g'=0 := (c 0 (by omega)).symm.trans g0
  have o : PowerSeries.coeff 1 g'≠0 := by rwa [← c 1 (by omega)]
  rw [constant_regular _ _ _ _ _ g0 g1,constant_regular _ _ _ _ _ z o]
  apply agree_sum (N:=2*n+1) _ (fun p _ => agree_sum _ (fun q _ =>
    agree_term p q k (fun i hi => a i (by omega)) (fun i hi => b i (by omega))
       (fun i hi => c i (by omega)))) _ (by omega)

end DrewPartition

end

section
open scoped BigOperators PowerSeries
open OMA.S_mo_375271
namespace DrewPartition
theorem constant_polynomial_input (n k : ℕ) (phi psi gamma : PowerSeries ℚ)
    (g0 : PowerSeries.coeff 0 gamma=0) (g1 : PowerSeries.coeff 1 gamma≠0) :
    constantTerm n k phi psi gamma =
    constantTerm n k (PowerSeries.trunc (2*n+1) phi) (PowerSeries.trunc (2*n+1) psi)
      (PowerSeries.trunc (2*n+2) gamma) := by
  apply constant_depends_on_finite_inputs _ _ _ _ _ _ _ _ g0 g1 <;>
    intro i hi <;> rw [Polynomial.coeff_coe,PowerSeries.coeff_trunc,if_pos (by omega)]

def hasRequiredForm (v : Coeff) : Prop :=
  ∃ a b : ℚ, v = ((a : Coeff)*t1^2+(b : Coeff)*t1*t2+(a : Coeff)*t2^2)/(t1*t2)

theorem sufficient_bounded_polynomials
    (hp : ∀ (n k : ℕ), 0<n → ∀ phi psi gamma : Polynomial ℚ,
      phi.natDegree≤2*n → psi.natDegree≤2*n → gamma.natDegree≤2*n+1 →
      gamma.coeff 0=0 → gamma.coeff 1≠0 →
      hasRequiredForm (constantTerm n k phi psi gamma)) :
    type_of% @OMA.S_mo_375271.main := by
  intro n k hn phi psi g hg0 hg1
  rw [constant_polynomial_input n k phi psi g hg0 hg1]
  apply hp n k hn
  · exact Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
  · exact Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
  · exact Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
  · simp [PowerSeries.coeff_trunc,hg0]
  · simpa [PowerSeries.coeff_trunc] using hg1

end DrewPartition

end

section
open scoped BigOperators PowerSeries
open OMA.S_mo_375271
namespace DrewPartition

end DrewPartition

namespace DrewPartition

end DrewPartition

end

section
open scoped BigOperators PowerSeries
open HahnSeries CompanionPartitionFormula
namespace DrewPartition
namespace General

noncomputable def regularInsertion {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (f : MvPolynomial (Fin n) ℚ) : PowerSeries Coeff :=
  MvPolynomial.eval₂ (algebraMap ℚ (PowerSeries Coeff))
    (fun j => atWeight ((alphabet p q)[j.val]?.getD 0) PowerSeries.X) f

theorem lift_insertion {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (f : MvPolynomial (Fin n) ℚ) : liftSeries (regularInsertion p q f)=insertion p q f := by
  unfold regularInsertion insertion
  rw [MvPolynomial.hom_eval₂]
  congr 1

noncomputable def regular {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (f : MvPolynomial (Fin n) ℚ) (g : PowerSeries ℚ) : PowerSeries Coeff :=
  algebraMap ℚ (PowerSeries Coeff) (((-1 : ℚ) ^ (rows p).length *
    (Nat.factorial ((rows p).length - 1) : ℚ)) / (aut p : ℚ)) * regularInsertion p q f *
    ∏ i, ∏ b ∈ cells (q i),normalized g (weight1 (q i) b)*normalized g (weight2 (q i) b)

private theorem unmark (g : PowerSeries ℚ) (g0 : PowerSeries.coeff 0 g=0)
    (g1 : PowerSeries.coeff 1 g≠0) (u v : Coeff) : 1/(scaled g u*scaled g v) =
    single (-2 : ℤ) 1 * liftSeries (normalized g u*normalized g v) := by
  simpa only [scaled,OMA.S_mo_375271.scaled,map_one,localFactor,one_mul] using
    factor_regular 1 g g0 g1 0 u v

theorem summand_regular {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (f : MvPolynomial (Fin n) ℚ) (g : PowerSeries ℚ) (g0 : PowerSeries.coeff 0 g=0)
    (g1 : PowerSeries.coeff 1 g≠0) :
    summand p q f g = single (-2*(n : ℤ)) 1 * liftSeries (regular p q f g) := by
  unfold summand regular
  simp_rw [unmark g g0 g1]
  have hc {a : ℕ} (j : Nat.Partition a) : (cells j).card = a := DrewPartition.card_cells j
  have hs : ∑ i : Fin (rows p).length,(rows p).get i = n := DrewPartition.sum_rows p
  simp only [prod_shifts, Finset.sum_const,hc,nsmul_eq_mul]
  rw [← Finset.sum_mul,← Nat.cast_sum,hs]
  simp only [map_mul,map_prod,RingHom.map_rat_algebraMap,lift_insertion,mul_comm (n : ℤ) (-2)]
  ring

theorem coefficient_regular (n : ℕ) (f : MvPolynomial (Fin n) ℚ) (g : PowerSeries ℚ)
    (g0 : PowerSeries.coeff 0 g=0) (g1 : PowerSeries.coeff 1 g≠0) (k : ℤ) :
    coefficient n f g k = if k+2*(n : ℤ)<0 then 0 else PowerSeries.coeff (k+2*(n : ℤ)).natAbs
      (∑ p : Nat.Partition n, ∑ q : InnerPartitions p, regular p q f g) := by
  unfold coefficient
  simp_rw [summand_regular _ _ _ _ g0 g1]
  simp only [← Finset.mul_sum,← map_sum,coeff_single_mul,one_mul]
  change ((↑(∑ p : Nat.Partition n, ∑ q : InnerPartitions p, regular p q f g) : Series)).coeff _=_
  rw [PowerSeries.coeff_coe,show k-(-2*(n : ℤ))=k+2*n by ring]

end General
end DrewPartition

end
end

section
namespace CornerResidues
open Finset
open OMA.S_mo_375271 DrewPartition

private theorem list_coordinates {G : Type*} [AddCommMonoid G] (f : Coeff → G)
    (c : Coeff) (rs : List ℕ) :
    ((contents t2 t1 c rs).map f).sum = ∑ i ∈ range rs.length, ∑ j ∈ range (rs[i]?.getD 0),
      f (c+i*t1+j*t2) := by
  induction rs generalizing c with
  | nil => simp [contents]
  | cons a rs ih =>
    rw [contents,List.map_append,List.sum_append,List.map_map,ih,List.length_cons,sum_range_succ']
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,Nat.cast_zero,
      zero_mul,add_zero,Nat.cast_add,Nat.cast_one]
    simp_rw [show ∀ i : ℕ,c+((i:Coeff)+1)*t1=c+t1+i*t1 by intro; ring]
    rw [add_comm]
    congr 1
    simpa only [List.toFinset_range,Function.comp_def,nsmul_eq_mul] using
      (List.sum_toFinset (fun j : ℕ => f (c+j*t2)) (List.nodup_range (n:=a))).symm

private theorem location_sum {G : Type*} [AddCommMonoid G] (f : Coeff → G)
    {n : ℕ} (p : Nat.Partition n) :
    ((contents t2 t1 0 (rows p)).map f).sum = ∑ b ∈ cells p, f (location b) := by
  rw [list_coordinates,show cells p=CompanionPartitionFormula.cells p from rfl,cell_sum (p:=p)]
  simp [location,show CompanionPartitionFormula.rows p=rows p from rfl]
theorem location_prod {G : Type*} [CommMonoid G] (f : Coeff → G)
    {n : ℕ} (p : Nat.Partition n) :
    ((contents t2 t1 0 (rows p)).map f).prod = ∏ b ∈ cells p, f (location b) := by
  have h := congrArg Additive.toMul (location_sum (fun c => Additive.ofMul (f c)) p)
  simpa [Function.comp_def] using h

noncomputable def unitGenus (g : PowerSeries ℚ) (h1 : PowerSeries.coeff 1 g≠0) :
    (PowerSeries ℚ)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (show IsUnit (PowerSeries.constantCoeff (shiftDown g)⁻¹) by
     rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
     simpa [shiftDown] using h1)).unit

noncomputable def shapeMark {n : ℕ} (p : Nat.Partition n) (φ : PowerSeries ℚ) :=
  ∑ b ∈ cells p, atWeight (location b) φ
noncomputable def shapeFactor {n : ℕ} (p : Nat.Partition n) (ψ g : PowerSeries ℚ) :=
  ∏ b ∈ cells p, localFactor ψ g (location b) (weight1 p b) (weight2 p b)

private theorem mark_factor {n : ℕ} (p : Nat.Partition n) (φ ψ g : PowerSeries ℚ)
    (g1 : PowerSeries.coeff 1 g≠0) (k : ℕ) :
    shapeMark p φ ^ k * shapeFactor p ψ g =
      PowerSeries.C (siteDen p)⁻¹ * markedDiagram p φ ψ k 0 (unitGenus g g1) := by
  have hu : ((unitGenus g g1 : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = (shiftDown g)⁻¹ := IsUnit.unit_spec _
  unfold markedDiagram marks shapeMark shapeFactor siteDen
  simp only [show CompanionPartitionFormula.t1=t1 from rfl,show CompanionPartitionFormula.t2=t2 from rfl,
    show CompanionPartitionFormula.rows p=rows p from rfl,show CompanionPartitionFormula.cells p=cells p from rfl,
    show CompanionPartitionFormula.weight1 p=weight1 p from rfl,show CompanionPartitionFormula.weight2 p=weight2 p from rfl,
    map_zero,add_zero,location_sum,location_prod,hu]
  simp only [localFactor,normalized,scaledRat,atWeight,prod_mul_distrib,map_prod,
    mul_inv_rev,←Finset.prod_inv_distrib,map_mul]
  ring

noncomputable def shiftedLift (n : ℕ) (φ ψ : PowerSeries ℚ) (k : ℕ) (shift : Axes)
    (h : (PowerSeries ℚ)ˣ) : PowerSeries Axes :=
  PowerSeries.mk (fun d => (algebraMap ℚ Axes (n.factorial : ℚ)⁻¹) *
    integrateHistory n (PowerSeries.coeff d (markedHistory n φ ψ k shift h)))

theorem shiftedLift_eq (n : ℕ) (φ ψ : PowerSeries ℚ) (k : ℕ) (shift : Axes) (h : (PowerSeries ℚ)ˣ) :
    PowerSeries.map (algebraMap Axes Coeff) (shiftedLift n φ ψ k shift h) =
      PowerSeries.C ((t1*t2)^n) * ∑ p : Nat.Partition n,
        PowerSeries.C (siteDen p)⁻¹ * markedDiagram p φ ψ k shift h := by
  ext d
  simp only [PowerSeries.coeff_map,PowerSeries.coeff_mk,shiftedLift,map_mul,RingHom.map_rat_algebraMap,
    PowerSeries.coeff_C_mul,map_sum]
  rw [←marked_expectation,mul_sum,mul_sum]
  apply sum_congr rfl
  intro p _
  unfold shapeMass
  push_cast
  have hn : (n.factorial : Coeff)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : siteDen p≠0 := by rw [site_den_eq]; exact Units.ne_zero _
  change _=(CompanionPartitionFormula.t1 * CompanionPartitionFormula.t2)^n * _
  field_simp [hn,hp]

noncomputable def singleLift (n : ℕ) (φ ψ g : PowerSeries ℚ) (g1 : PowerSeries.coeff 1 g≠0)
    (k : ℕ) : PowerSeries Axes := shiftedLift n φ ψ k 0 (unitGenus g g1)

theorem singleLift_eq {n : ℕ} (φ ψ g : PowerSeries ℚ) (g1 : PowerSeries.coeff 1 g≠0) (k : ℕ) :
    PowerSeries.map (algebraMap Axes Coeff) (singleLift n φ ψ g g1 k) =
      PowerSeries.C ((t1*t2)^n) * (∑ p : Nat.Partition n, shapeMark p φ ^ k * shapeFactor p ψ g) := by
  simp_rw [mark_factor _ _ _ _ g1]
  exact shiftedLift_eq n φ ψ k 0 (unitGenus g g1)

end CornerResidues
end

section
namespace CornerResidues
open Finset OMA.S_mo_375271 DrewPartition

/-- Distribute k distinguishable marks among independently chosen shapes. -/
theorem allocate_marks {R I : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]
    {J : I → Type*} [∀ i, Fintype (J i)] (m w : ∀ i, J i → R) (k : ℕ) :
    (∑ q : ∀ i, J i, (∑ i, m i (q i))^k * ∏ i, w i (q i)) =
    ∑ e : Fin k → I, ∏ i, ∑ s : J i, (m i s) ^ ((univ : Finset (Fin k)).filter (fun j => e j=i)).card * w i s := by
  classical
  have formula (f : I → R) :
      (∑ i, f i)^k=∑ e : Fin k → I, ∏ i, f i ^ ((univ : Finset (Fin k)).filter (fun j => e j=i)).card := by
    rw [show (∑ i,f i)^k=∏ _ : Fin k, ∑ i,f i by simp,Fintype.prod_sum]
    apply sum_congr rfl
    intro e _
    simpa only [prod_const] using (prod_fiberwise' (univ : Finset (Fin k)) e f).symm
  simp_rw [formula,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [Fintype.prod_sum]
  simp only [prod_mul_distrib]

theorem outer_lift_with {n : ℕ} (p : Nat.Partition n) (k : ℕ) (φ ψ g : PowerSeries ℚ)
    (B : Subring (PowerSeries Coeff)) (rat : ∀ r : ℚ, algebraMap ℚ (PowerSeries Coeff) r ∈ B)
    (singles : ∀ (m j : ℕ), PowerSeries.C ((t1*t2)^m) *
      (∑ s : Nat.Partition m, shapeMark s φ ^ j * shapeFactor s ψ g) ∈ B) :
    PowerSeries.C ((t1*t2)^n) * ∑ q : InnerPartitions p, regularTerm p q k φ ψ g ∈ B := by
  classical
  let R : ℚ := (-1)^((rows p).length) * ((rows p).length-1).factorial / (aut p : ℚ)
  let Cn := fun m : ℕ => (PowerSeries.C ((t1*t2)^m) : PowerSeries Coeff)
  let A := fun (i : Fin (rows p).length) (s : Nat.Partition ((rows p).get i)) => shapeMark s φ
  let W := fun (i : Fin (rows p).length) (s : Nat.Partition ((rows p).get i)) => shapeFactor s ψ g
  have factor : Cn n = ∏ i : Fin (rows p).length, Cn ((rows p).get i) := by
    simp only [Cn,←map_prod,prod_pow_eq_pow_sum,sum_rows]
  have single (i : Fin (rows p).length) (k : ℕ) :
      Cn ((rows p).get i) * ∑ s, A i s^k * W i s ∈ B := singles _ k
  have coeff : algebraMap ℚ (PowerSeries Coeff) R ∈ B := rat R
  change Cn n * ∑ q : ∀ i, Nat.Partition ((rows p).get i),
    (algebraMap ℚ (PowerSeries Coeff) R * (∑ i,A i (q i))^k * ∏ i,W i (q i)) ∈ B
  simp_rw [mul_assoc (algebraMap ℚ (PowerSeries Coeff) R)]
  rw [←mul_sum,mul_left_comm,allocate_marks,mul_sum]
  apply B.mul_mem coeff
  apply B.sum_mem
  intro e _
  rw [factor,←prod_mul_distrib]
  exact B.prod_mem fun i _ => single i _

end CornerResidues
end

section
namespace PartitionDilation
open Finset OMA.S_mo_375271 DrewPartition CornerResidues

noncomputable def dilation (r : ℚ) : Axes →+* Axes :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j => MvPolynomial.C r * MvPolynomial.X j)

private theorem dilation_comp (r s : ℚ) : (dilation r).comp (dilation s) = dilation (r*s) := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [dilation]
  · intro j; simp [dilation]; ring
private theorem dilation_one : dilation 1 = RingHom.id Axes := by
  apply MvPolynomial.ringHom_ext <;> intro a <;> simp [dilation]
noncomputable def dilateEquiv (r : ℚ) (hr : r ≠ 0) : Axes ≃+* Axes :=
  RingEquiv.ofRingHom (dilation r) (dilation r⁻¹)
    (by rw [dilation_comp,mul_inv_cancel₀ hr,dilation_one])
    (by rw [dilation_comp,inv_mul_cancel₀ hr,dilation_one])

noncomputable def fieldScale (r : ℚ) (hr : r ≠ 0) : Coeff ≃+* Coeff :=
  IsFractionRing.ringEquivOfRingEquiv (dilateEquiv r hr)

theorem scale_axes (r : ℚ) (hr : r≠0) (p : Axes) :
    fieldScale r hr (algebraMap Axes Coeff p) = algebraMap Axes Coeff (dilation r p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

theorem axis_scale (r : ℚ) (hr : r≠0) :
    fieldScale r hr t1 = (r : Coeff)*t1 ∧ fieldScale r hr t2 = (r : Coeff)*t2 := by
  constructor <;> simp [t1,t2,scale_axes,dilation] <;> exact RingHom.map_rat_algebraMap _ _

private theorem weighted (r : ℚ) (hr : r ≠ 0) (w : Coeff) (f : PowerSeries ℚ) :
    PowerSeries.map (fieldScale r hr).toRingHom (atWeight w f) =
      atWeight (fieldScale r hr w) f := by
  ext d
  simp [atWeight,PowerSeries.coeff_rescale]

private theorem weighted_mul (a w : Coeff) (f : PowerSeries ℚ) :
    atWeight (a*w) f = PowerSeries.rescale a (atWeight w f) := by
  ext d; simp [atWeight,PowerSeries.coeff_rescale,mul_pow,mul_assoc]

private theorem locals (r : ℚ) (hr : r ≠ 0) (ψ g : PowerSeries ℚ) (b : ℕ × ℕ)
    {n : ℕ} (p : Nat.Partition n) :
    PowerSeries.map (fieldScale r hr).toRingHom
      (localFactor ψ g (location b) (weight1 p b) (weight2 p b)) =
    PowerSeries.C (((r : Coeff)⁻¹)^2) * PowerSeries.rescale (r : Coeff)
      (localFactor ψ g (location b) (weight1 p b) (weight2 p b)) := by
  obtain ⟨h1,h2⟩ := axis_scale r hr
  have hl : fieldScale r hr (location b) = (r:Coeff)*location b := by
    simp [location,h1,h2]; ring
  have hw : fieldScale r hr (weight1 p b) = (r:Coeff)*weight1 p b := by
    simp [weight1,h1,h2]; ring
  have hv : fieldScale r hr (weight2 p b) = (r:Coeff)*weight2 p b := by
    simp [weight2,h1,h2]; ring
  have cr (a : Coeff) : PowerSeries.rescale (r:Coeff) (PowerSeries.C a)=PowerSeries.C a := by
    ext d; cases d <;> simp [PowerSeries.coeff_rescale]
  have fw (a : Coeff) : (fieldScale r hr).toRingHom a = fieldScale r hr a := rfl
  simp only [localFactor,normalized,map_mul,PowerSeries.map_C,fw,
    map_inv₀,weighted,hl,hw,hv,weighted_mul,mul_inv_rev,map_pow,cr]
  ring

theorem scale_term (r : ℚ) (hr : r≠0) {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (k : ℕ) (φ ψ g : PowerSeries ℚ) :
    PowerSeries.map (fieldScale r hr).toRingHom (regularTerm p q k φ ψ g) =
      PowerSeries.C (((r : Coeff)⁻¹)^(2*n)) * PowerSeries.rescale (r : Coeff) (regularTerm p q k φ ψ g) := by
  obtain ⟨h1,h2⟩ := axis_scale r hr
  have hl (b : ℕ × ℕ) : fieldScale r hr (location b)=(r:Coeff)*location b := by
    simp [location,h1,h2]; ring
  unfold regularTerm
  simp only [map_mul,map_pow,map_prod,map_sum,RingHom.map_rat_algebraMap,weighted,hl,weighted_mul,
    locals,prod_mul_distrib,prod_const,card_cells]
  have factor : (∏ i : Fin (rows p).length,
      PowerSeries.C (((r:Coeff)⁻¹)^2) ^ ((rows p).get i)) = PowerSeries.C (((r:Coeff)⁻¹)^(2*n)) := by
    rw [prod_pow_eq_pow_sum,sum_rows,←map_pow,←pow_mul]
  simp only [map_pow] at factor
  rw [factor]
  ring

theorem constant_scale (r : ℚ) (hr : r ≠ 0) (n k : ℕ) (φ ψ g : PowerSeries ℚ)
    (g0 : PowerSeries.coeff 0 g=0) (g1 : PowerSeries.coeff 1 g≠0) :
    fieldScale r hr (constantTerm n k φ ψ g)=constantTerm n k φ ψ g := by
  rw [constant_regular n k φ ψ g g0 g1]
  change (fieldScale r hr).toRingHom _=_
  rw [←PowerSeries.coeff_map]
  have eq := fun (p : Nat.Partition n) (q : InnerPartitions p) => scale_term r hr p q k φ ψ g
  simp only [map_sum,eq,←mul_sum]
  simp_rw [←map_sum]
  rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_rescale]
  have pos : (r:Coeff)≠0 := by exact_mod_cast hr
  rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ pos,one_pow,one_mul]
end PartitionDilation
end

section
namespace PartitionSymmetry
open Finset CornerResidues OMA.S_mo_375271 DrewPartition

noncomputable def swapAxes : Axes ≃+* Axes := (MvPolynomial.renameEquiv ℚ (Equiv.swap (0:Fin 2) 1)).toRingEquiv
private noncomputable abbrev S := swapAxes.toRingHom
noncomputable abbrev H : HistoryPoly →+* HistoryPoly := MvPolynomial.map S
private theorem swap0 : S (MvPolynomial.X 0)=MvPolynomial.X 1 := by simp [swapAxes,S]
private theorem swap1 : S (MvPolynomial.X 1)=MvPolynomial.X 0 := by simp [swapAxes,S]

private theorem cell_swap {R : Type*} [CommRing R] (z u v : R) :
    GrowthFactors.cell z u v = GrowthFactors.cell z v u := by
  simp only [GrowthFactors.cell,add_right_comm z u v,
    mul_comm (GrowthFactors.linear (z+u)) (GrowthFactors.linear (z+v))]
private theorem moment_symm (n d : ℕ) : H (historyMoment n d) = historyMoment n d := by
  unfold historyMoment
  rw [←PowerSeries.coeff_map,map_prod]
  apply congrArg (PowerSeries.coeff d)
  apply prod_congr rfl
  intro i _
  rw [series_cell_map]
  simp only [H,MvPolynomial.map_X,MvPolynomial.map_C,swap0,swap1]
  rw [cell_swap]
private theorem head_map (P : HistoryPoly) : headPolynomial (H P) = (headPolynomial P).map H := by
  have wr : headPolynomial.comp H = (Polynomial.mapRingHom H).comp headPolynomial := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [H,headPolynomial]
    · intro j; cases j <;> simp [H,headPolynomial]
  exact DFunLike.congr_fun wr P

private theorem eliminate_map (n : ℕ) (P : HistoryPoly) :
    eliminateHead n (H P) = H (eliminateHead n P) := by
  simp only [eliminateHead,head_map,Polynomial.sum_def,Polynomial.coeff_map,map_sum,map_mul,moment_symm]
  rw [Polynomial.support_map_of_injective _ (show Function.Injective H from MvPolynomial.map_injective _ swapAxes.injective)]

theorem integrate_symm (n : ℕ) (P : HistoryPoly) : integrateHistory n (H P)=S (integrateHistory n P) := by
  induction n generalizing P with
  | zero =>
    have wr : (MvPolynomial.eval (fun _ : ℕ => (0:Axes))).comp H =
        S.comp (MvPolynomial.eval (fun _ : ℕ => (0:Axes))) := by
      apply MvPolynomial.ringHom_ext <;> intro a <;> simp [H]
    exact DFunLike.congr_fun wr P
  | succ n ih => rw [integrateHistory,eliminate_map,ih,integrateHistory]

private theorem tangent_swap {R M : Type*} [AddCommGroup R] [CommGroup M] (l : R → M)
    (u v : R) (cs : List R) : tangentWeight l u v cs=tangentWeight l v u cs := by
  have pair (z : R) : pairWeight l u v z = pairWeight l v u z := by
    simp only [pairWeight,add_right_comm z u v,mul_comm (l (z+u)) (l (z+v))]
  simp only [tangentWeight,pair,add_right_comm _ u v]

private theorem marked_swap (n k : ℕ) (φ ψ : PowerSeries ℚ) (h : (PowerSeries ℚ)ˣ) :
    PowerSeries.map H (markedHistory n φ ψ k 0 h)=markedHistory n φ ψ k 0 h := by
  simp only [markedHistory,map_mul,map_marks,map_tangent,map_zero,List.map_ofFn,Function.comp_def,
    H,MvPolynomial.map_X,MvPolynomial.map_C,swap0,swap1]
  rw [tangent_swap]

theorem single_swap (n k : ℕ) (φ ψ g : PowerSeries ℚ) (hg : PowerSeries.coeff 1 g ≠ 0) :
    PowerSeries.map S (singleLift n φ ψ g hg k)=singleLift n φ ψ g hg k := by
  apply PowerSeries.ext; intro d
  simp only [PowerSeries.coeff_map,singleLift,shiftedLift,PowerSeries.coeff_mk,map_mul,RingHom.map_rat_algebraMap]
  rw [←integrate_symm,←PowerSeries.coeff_map,marked_swap]

noncomputable def fixedLift : Subring (PowerSeries Coeff) :=
  ((PowerSeries.map S).eqLocus (RingHom.id (PowerSeries Axes))).map (PowerSeries.map (algebraMap Axes Coeff))

theorem constant_symmetric (n k : ℕ) (φ ψ g : PowerSeries ℚ) (g0 : PowerSeries.coeff 0 g=0)
    (g1 : PowerSeries.coeff 1 g≠0) :
    ∃ P : Axes, S P=P ∧ (t1*t2)^n * constantTerm n k φ ψ g = algebraMap Axes Coeff P := by
  classical
  have lift : PowerSeries.C ((t1*t2)^n) *
      (∑ p : Nat.Partition n, ∑ q : InnerPartitions p, regularTerm p q k φ ψ g) ∈ fixedLift := by
    rw [mul_sum]
    apply fixedLift.sum_mem; intro p _
    apply outer_lift_with
    · intro r
      exact ⟨algebraMap ℚ (PowerSeries Axes) r,RingHom.map_rat_algebraMap _ _,RingHom.map_rat_algebraMap _ _⟩
    · intro m j
      exact ⟨singleLift m φ ψ g g1 j,single_swap m j φ ψ g g1,singleLift_eq φ ψ g g1 j⟩
  obtain ⟨s,hs,eq⟩ := lift
  change PowerSeries.map S s=s at hs
  refine ⟨PowerSeries.coeff (2*n) s,?_,?_⟩
  · rw [←PowerSeries.coeff_map,hs]
  · rw [constant_regular n k φ ψ g g0 g1,←PowerSeries.coeff_C_mul,←eq,PowerSeries.coeff_map]
end PartitionSymmetry
end

section
namespace PartitionCriterion
open Finset CornerResidues OMA.S_mo_375271 PartitionDilation PartitionSymmetry
open MvPolynomial

private theorem axis_product_ne : t1*t2 ≠ 0 := by
  apply mul_ne_zero
  · intro h
    change CompanionPartitionFormula.t1=0 at h
    have e := coordinate_zero 1 0 (by simpa using h)
    omega
  · intro h
    change CompanionPartitionFormula.t2=0 at h
    have e := coordinate_zero 0 1 (by simpa using h)
    omega

private theorem swap_product : swapAxes (X 0 * X 1) = X 0 * X 1 := by simp [swapAxes,mul_comm]

private theorem numerator_symmetric (n k e : ℕ) (φ ψ g : PowerSeries ℚ)
    (g0 : PowerSeries.coeff 0 g=0) (g1 : PowerSeries.coeff 1 g≠0)
    (P : Axes) (hp : (t1*t2)^e * constantTerm n k φ ψ g=algebraMap Axes Coeff P) :
    swapAxes P=P := by
  obtain ⟨Q,hq,eq⟩ := constant_symmetric n k φ ψ g g0 g1
  let w : Axes := X 0 * X 1
  have incl : algebraMap Axes Coeff w=t1*t2 := by simp [w,t1,t2]
  have eq' : w^n*P=w^e*Q := by
    apply IsFractionRing.injective Axes Coeff
    simp only [map_mul,map_pow,incl,←hp,←eq]; ring
  have shifted := congrArg swapAxes eq'
  change swapAxes Q = Q at hq
  have sw : swapAxes w=w := swap_product
  simp only [map_mul,map_pow,sw,hq] at shifted
  have hne : w≠0 := mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  exact mul_left_cancel₀ (pow_ne_zero n hne) (shifted.trans eq'.symm)

private theorem two_monomial (d : Fin 2 →₀ ℕ) (a : ℚ) :
    monomial d a = C a * (X 0 : Axes)^(d 0) * (X 1)^(d 1) := by
  rw [monomial_eq,Finsupp.prod_pow,Fin.prod_univ_two,mul_assoc]

private theorem dilate_monomial (r a : ℚ) (d : Fin 2 →₀ ℕ) :
    dilation r (monomial d a) = monomial d (r^(d 0+d 1)*a) := by
  simp only [two_monomial,map_mul,map_pow,dilation,eval₂Hom_C,eval₂Hom_X',mul_pow,pow_add]
  ring

private theorem dilate_coeff (r : ℚ) (P : Axes) (d : Fin 2 →₀ ℕ) :
    coeff d (dilation r P) = r^(d 0+d 1)*coeff d P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum,coeff_sum]
  simp only [dilate_monomial,coeff_monomial]
  by_cases hd : d ∈ P.support
  · simp [hd]
  · simp [hd,notMem_support_iff.mp hd]

theorem numerator_degree (n k e : ℕ) (φ ψ g : PowerSeries ℚ)
    (g0 : PowerSeries.coeff 0 g=0) (g1 : PowerSeries.coeff 1 g≠0)
    (P : Axes) (hp : (t1*t2)^e * constantTerm n k φ ψ g=algebraMap Axes Coeff P) :
    ∀ d ∈ P.support, d 0+d 1=2*e := by
  let r : ℚ := 2
  have nz : r ≠ 0 := by norm_num [r]
  have he := congrArg (fieldScale r nz) hp
  obtain ⟨l,v⟩ := axis_scale r nz
  simp only [map_mul,map_pow,l,v,constant_scale r nz n k φ ψ g g0 g1,scale_axes] at he
  have eq : dilation r P = C (r^(2*e)) * P := by
    apply IsFractionRing.injective Axes Coeff
    have c : algebraMap Axes Coeff (C r)=(r:Coeff) := RingHom.map_rat_algebraMap _ _
    rw [←he,map_mul,map_pow,←hp]
    simp only [map_pow,c,pow_mul,mul_pow]
    ring
  intro d hd
  have coeffEq := congrArg (coeff d) eq
  rw [dilate_coeff,coeff_C_mul] at coeffEq
  exact pow_right_injective₀ (by norm_num [r] : 0<r) (by norm_num [r] : r≠1)
    (mul_right_cancel₀ (mem_support_iff.mp hd) coeffEq)

private noncomputable def expPair (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b]
@[simp] private theorem exp_left (a b : ℕ) : expPair a b 0=a := rfl
@[simp] private theorem exp_right (a b : ℕ) : expPair a b 1=b := rfl

private theorem quadratic (P : Axes) (deg : ∀ d ∈ P.support, d 0+d 1=2)
    (sym : swapAxes P=P) :
    ∃ a b : ℚ, P=C a*X 0^2+C b*X 0*X 1+C a*X 1^2 := by
  classical
  let U : Finset (Fin 2 →₀ ℕ) := {expPair 2 0,expPair 1 1,expPair 0 2}
  have sub : P.support ⊆ U := by
    intro d hd
    have eq := deg d hd
    have expand : d = expPair (d 0) (d 1) := by ext j; fin_cases j <;> rfl
    have cases : (d 0=2 ∧ d 1=0) ∨ (d 0=1 ∧ d 1=1) ∨ (d 0=0 ∧ d 1=2) := by omega
    rcases cases with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] at expand <;> simp [U,expand]
  have expand : P=∑ d ∈ U, monomial d (coeff d P) :=
    P.as_sum.trans (sum_subset sub (fun d _ hd => by simp [notMem_support_iff.mp hd]))
  let a := coeff (expPair 2 0) P
  let b := coeff (expPair 1 1) P
  let c := coeff (expPair 0 2) P
  have neat : P=C a*X 0^2+C b*X 0*X 1+C c*X 1^2 := by
    have ne (i j k l : ℕ) (h : i≠k) : expPair i j ≠ expPair k l :=
      fun e => h (congrArg (fun d : Fin 2 →₀ ℕ => d 0) e)
    simpa [U,two_monomial,ne 2 0 1 1 (by decide),ne 2 0 0 2 (by decide),
      ne 1 1 0 2 (by decide),add_assoc,a,b,c] using expand
  have ac : a=c := by
    rw [neat] at sym
    have test := congrArg (eval ![(1:ℚ),0]) sym
    simpa [swapAxes] using test.symm
  exact ⟨a,b,by simpa only [←ac] using neat⟩

/-- On the exact site's inputs, a single polynomial denominator bound suffices
for the two-parameter quadratic form required by the original conjecture. -/
theorem sharp_iff (n k : ℕ) (φ ψ g : PowerSeries ℚ) (g0 : PowerSeries.coeff 0 g=0)
    (g1 : PowerSeries.coeff 1 g≠0) :
    (∃ P : Axes, t1*t2 * constantTerm n k φ ψ g=algebraMap Axes Coeff P) ↔
    ∃ a b : ℚ, constantTerm n k φ ψ g=
      ((a:Coeff)*t1^2+(b:Coeff)*t1*t2+(a:Coeff)*t2^2)/(t1*t2) := by
  constructor
  · rintro ⟨P,hp⟩
    have eq : (t1*t2)^1 * constantTerm n k φ ψ g=algebraMap Axes Coeff P := by simpa using hp
    obtain ⟨a,b,h⟩ := quadratic P (by simpa using numerator_degree n k 1 φ ψ g g0 g1 P eq)
      (numerator_symmetric n k 1 φ ψ g g0 g1 P eq)
    have rational (r : ℚ) : algebraMap Axes Coeff (C r)=(r:Coeff) := RingHom.map_rat_algebraMap _ _
    refine ⟨a,b,(eq_div_iff axis_product_ne).mpr ?_⟩
    rw [mul_comm,hp,h]
    simp only [map_add,map_mul,map_pow,rational,t1,t2]
  · rintro ⟨a,b,h⟩
    refine ⟨C a*X 0^2+C b*X 0*X 1+C a*X 1^2,?_⟩
    have rational (r : ℚ) : algebraMap Axes Coeff (C r)=(r:Coeff) := RingHom.map_rat_algebraMap _ _
    rw [mul_comm,(eq_div_iff axis_product_ne).mp h]
    simp only [map_add,map_mul,map_pow,rational,t1,t2]
end PartitionCriterion
end

section
namespace PartitionBridge
open Finset CompanionPartitionFormula
open scoped Polynomial
abbrev LabelRing (n : ℕ) := MvPolynomial (Fin n) ℚ
noncomputable def shiftedLabel {n : ℕ} (i : Fin n) : Polynomial (LabelRing n) :=
  Polynomial.C (MvPolynomial.X i)-Polynomial.X
noncomputable def encode {n : ℕ} (i : Fin n) : Polynomial ℚ →+* Polynomial (LabelRing n) :=
  Polynomial.eval₂RingHom (algebraMap ℚ _) (shiftedLabel i)
noncomputable def markPolynomial (n k : ℕ) (φ ψ : Polynomial ℚ) : Polynomial (LabelRing n) :=
  (∑ i, encode i φ)^k * ∏ i, encode i ψ

private theorem rename_mark {n : ℕ} (s : Equiv.Perm (Fin n)) (i : Fin n) (φ : Polynomial ℚ) :
    Polynomial.map (MvPolynomial.rename (R:=ℚ) s).toRingHom (encode i φ) = encode (s i) φ := by
  let f := Polynomial.mapRingHom (MvPolynomial.rename (R:=ℚ) s).toRingHom
  have eq : f.comp (encode i) = encode (s i) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [f,encode]
    · simp [f,encode,shiftedLabel]
  exact DFunLike.congr_fun eq φ

theorem symmetric_mark (n k : ℕ) (φ ψ : Polynomial ℚ) (d : ℕ) :
    ((markPolynomial n k φ ψ).coeff d).IsSymmetric := by
  intro s
  let f := Polynomial.mapRingHom (MvPolynomial.rename (R:=ℚ) s).toRingHom
  have e : f (markPolynomial n k φ ψ) = markPolynomial n k φ ψ := by
    unfold markPolynomial
    simp only [map_mul,map_pow,map_sum,map_prod]
    have rename (i : Fin n) (p : Polynomial ℚ) : f (encode i p)=encode (s i) p := rename_mark s i p
    simp only [rename,Equiv.sum_comp s (fun i => encode i φ),Equiv.prod_comp s (fun i => encode i ψ)]
  exact (Polynomial.coeff_map _ _).symm.trans (congrArg (fun q => Polynomial.coeff q d) e)

noncomputable def substLabels {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (y : Fin n → R) : LabelRing n →+* R := MvPolynomial.eval₂Hom (algebraMap ℚ R) y

theorem eval_mark {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (y : Fin n → R) (s : R) (k : ℕ) (φ ψ : Polynomial ℚ) :
    (markPolynomial n k φ ψ).eval₂ (substLabels y) s =
      (∑ i, φ.eval₂ (algebraMap ℚ R) (y i-s))^k *
        ∏ i, ψ.eval₂ (algebraMap ℚ R) (y i-s) := by
  let f := Polynomial.eval₂RingHom (substLabels y) s
  have h (i : Fin n) : f.comp (encode i) = Polynomial.eval₂RingHom (algebraMap ℚ R) (y i-s) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [encode,f,substLabels]
    · simp [encode,f,shiftedLabel,substLabels]
  have on (i : Fin n) (p : Polynomial ℚ) : f (encode i p)=p.eval₂ (algebraMap ℚ R) (y i-s) :=
    DFunLike.congr_fun (h i) p
  change f ((∑ i, encode i φ)^k * ∏ i, encode i ψ)=_
  simp only [map_mul,map_pow,map_sum,map_prod,on]

theorem alphabet_length {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p) :
    (alphabet p q).length = n := by
  simp only [alphabet,List.length_flatMap,List.length_map,Finset.length_toList]
  have card (i : Fin (rows p).length) : (cells (q i)).card=(rows p).get i :=
    DrewPartition.card_cells (q i)
  simp only [card]
  rw [←List.ofFn_eq_map,List.ofFn_get,rows,←Multiset.sum_coe,Multiset.sort_eq,p.parts_sum]

private theorem list_alphabet {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p) :
    List.ofFn (fun i : Fin n => (alphabet p q)[i.val]?.getD 0) = alphabet p q := by
  let l := alphabet p q
  have h (a : List Coeff) (m : ℕ) (e : a.length=m) :
      List.ofFn (fun i : Fin m => a[i.val]?.getD 0)=a := by
    subst m
    calc
      _ = List.ofFn a.get := by congr 1; funext i; simp
      _ = a := List.ofFn_get a
  exact h l n (alphabet_length p q)

theorem alpha_sum {G : Type*} [AddCommMonoid G] {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (w : Coeff → G) : (∑ i : Fin n, w ((alphabet p q)[i.val]?.getD 0)) =
      ∑ i, ∑ b ∈ cells (q i), w (location b) := by
  rw [←List.sum_ofFn]
  change (List.ofFn (w ∘ _)).sum=_
  rw [←List.map_ofFn,list_alphabet]
  have flatten (l : List (Fin (rows p).length)) (h : Fin (rows p).length → List G) :
      (l.flatMap h).sum = (l.map (fun x => (h x).sum)).sum := by
    induction l <;> simp [*]
  simp only [alphabet,List.map_flatMap,List.map_map,flatten,Function.comp_def,←List.ofFn_eq_map,List.sum_ofFn]
  apply sum_congr rfl
  intro i _
  exact Multiset.sum_map_toList (cells (q i)).val _

theorem alpha_prod {G : Type*} [CommMonoid G] {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p)
    (w : Coeff → G) : (∏ i : Fin n, w ((alphabet p q)[i.val]?.getD 0)) =
      ∏ i, ∏ b ∈ cells (q i), w (location b) := by
  simpa using congrArg Additive.toMul (alpha_sum p q (fun a => Additive.ofMul (w a)))
end PartitionBridge
end

section
namespace PartitionBridge
open Finset MvPolynomial
open scoped Polynomial
noncomputable def oneLabel {n : ℕ} (i : Fin n) : Polynomial ℚ →+* LabelRing n :=
  Polynomial.eval₂RingHom (algebraMap ℚ _) (X i)
noncomputable def diagonal (n : ℕ) : Polynomial ℚ →* LabelRing n where
  toFun ψ := ∏ i : Fin n, oneLabel i ψ
  map_one' := by simp
  map_mul' := by intro _ _; simp [prod_mul_distrib]

theorem basis_coeff_moment (n j k : ℕ) (hk : k≤n) :
    ∑ i ∈ range (n+1), ((Lagrange.basis (range (n+1)) (fun i : ℕ => (i:ℚ)) i).coeff j) * (i:ℚ)^k =
      if k=j then 1 else 0 := by
  let s := range (n+1)
  let v := fun i : ℕ => (i:ℚ)
  have vi : Set.InjOn v s := fun i _ j _ hij => by change (i:ℚ)=(j:ℚ) at hij; exact_mod_cast hij
  have degree : ((Polynomial.X : Polynomial ℚ)^k).degree < s.card := by
    simp [s]; exact_mod_cast Nat.lt_succ_of_le hk
  have id := Lagrange.eq_interpolate (f:=(Polynomial.X : Polynomial ℚ)^k) vi degree
  have e := congrArg (fun p : Polynomial ℚ => p.coeff j) id
  simp only [Lagrange.interpolate_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.coeff_X_pow] at e
  simpa only [s,v,mul_comm,eq_comm] using e.symm

private theorem eval_elementary (n : ℕ) (r : ℚ) :
    diagonal n (Polynomial.C r+Polynomial.X) =
      ∑ i ∈ range (n+1), C (r^(n-i))*esymm (Fin n) ℚ i := by
  have eq := MvPolynomial.prod_C_add_X_eq_sum_esymm ℚ (Fin n)
  have e := congrArg (Polynomial.eval (C r)) eq
  simp only [Fintype.card_fin,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow] at e
  simpa [diagonal,oneLabel,map_pow,mul_comm] using e

private theorem in_adjoin (n k : ℕ) (hk : k≤n) :
    esymm (Fin n) ℚ k ∈ Algebra.adjoin ℚ (MonoidHom.mrange (diagonal n)) := by
  classical
  let B := Algebra.adjoin ℚ ((MonoidHom.mrange (diagonal n)) : Set (LabelRing n))
  let c := fun i : ℕ => (Lagrange.basis (range (n+1)) (fun i : ℕ => (i:ℚ)) i).coeff (n-k)
  have comb : ∑ i ∈ range (n+1), C (c i)*diagonal n (Polynomial.C (i:ℚ)+Polynomial.X) =
      esymm (Fin n) ℚ k := by
    simp_rw [eval_elementary,mul_sum]
    rw [sum_comm]
    have col (j : ℕ) (hj : j ∈ range (n+1)) : ∑ i ∈ range (n+1),
        C (c i)*(C ((i:ℚ)^(n-j))*esymm (Fin n) ℚ j) =
        if j=k then esymm (Fin n) ℚ j else 0 := by
      simp only [←mul_assoc,←map_mul,←sum_mul,←map_sum]
      rw [show ∑ i ∈ range (n+1), c i*(i:ℚ)^(n-j)=_ from basis_coeff_moment n (n-k) (n-j) (by omega)]
      have hj' := mem_range.mp hj
      by_cases eq : j=k
      · simp [eq]
      · have dif : n-j≠n-k := by omega
        simp [eq,dif]
    rw [sum_congr rfl col]
    simp [hk]
  rw [←comb]
  apply B.sum_mem
  intro i _
  exact B.mul_mem (B.algebraMap_mem _) (Algebra.subset_adjoin ⟨_,rfl⟩)

/-- Every rational symmetric polynomial is a finite linear combination of products
of the same single-variable polynomial over all its variables. -/
theorem diagonal_span (n : ℕ) (f : LabelRing n) (sym : f.IsSymmetric) :
    f ∈ Submodule.span ℚ (Set.range (diagonal n)) := by
  let M := (MonoidHom.mrange (diagonal n))
  let B := Algebra.adjoin ℚ (M : Set (LabelRing n))
  have span : B.toSubmodule=Submodule.span ℚ (Set.range (diagonal n)) := by
    rw [Algebra.adjoin_eq_span,M.closure_eq]
    rfl
  rw [←span]
  obtain ⟨p,hp⟩ := (esymmAlgHom_fin_bijective ℚ n).surjective ⟨f,sym⟩
  have h := congrArg Subtype.val hp
  rw [esymmAlgHom_apply] at h
  change (aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val+1))) p=f at h
  rw [←h]
  let y := fun i : Fin n => esymm (Fin n) ℚ (i.val+1)
  let z := fun i : Fin n => (⟨y i,in_adjoin n (i.val+1) i.isLt⟩ : B)
  have eq := Subalgebra.mvPolynomial_aeval_coe B z p
  exact eq ▸ (aeval z p).property
end PartitionBridge
end

section
namespace PartitionBridge
open Finset HahnSeries DrewPartition
open CompanionPartitionFormula
open scoped Polynomial

private theorem scaled_x (c : Coeff) :
    scaled PowerSeries.X c=single (1:ℤ) c := by
  change liftSeries (atWeight c PowerSeries.X)=_
  simp [atWeight,liftSeries,PowerSeries.rescale_X,ofPowerSeries_X,ofPowerSeries_C,
    C_apply,single_mul_single]

private theorem at_poly (f : Polynomial ℚ) (c : Coeff) :
    f.eval₂ (algebraMap ℚ Series) (single (1:ℤ) c)=scaled f c := by
  let h := (liftSeries.comp (atWeight c)).comp Polynomial.coeToPowerSeries.ringHom
  have eq : Polynomial.eval₂RingHom (algebraMap ℚ Series) (single (1:ℤ) c)=h := by
    apply Polynomial.ringHom_ext
    · intro a
      change Polynomial.eval₂ _ _ (Polynomial.C a) = _
      rw [Polynomial.eval₂_C]
      exact (RingHom.map_rat_algebraMap h a).symm
    · change Polynomial.eval₂ _ _ Polynomial.X = _
      rw [Polynomial.eval₂_X]
      change _=scaled (Polynomial.X : Polynomial ℚ) c
      simp [scaled_x]
  exact DFunLike.congr_fun eq f

private theorem poly_marks {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p) (k : ℕ)
    (φ ψ : Polynomial ℚ) :
    (∑ i, ∑ b ∈ cells (q i), scaled φ (OMA.S_mo_375271.location b))^k *
      (∏ i, ∏ b ∈ cells (q i), scaled ψ (OMA.S_mo_375271.location b)) =
    ∑ d ∈ (markPolynomial n k φ ψ).support,
      (single (1:ℤ) (t1+t2))^d * insertion p q ((markPolynomial n k φ ψ).coeff d) := by
  let Y := fun i : Fin n => scaled PowerSeries.X ((alphabet p q)[i.val]?.getD 0)
  let Z := single (1:ℤ) (t1+t2)
  have sh (c : Coeff) : scaled PowerSeries.X c - Z = single (1:ℤ) (c-(t1+t2)) := by
    rw [scaled_x,single_sub]
  have sl (b : ℕ × ℕ) : location b-(t1+t2)=OMA.S_mo_375271.location b := by
    simp [location,OMA.S_mo_375271.location,show OMA.S_mo_375271.t1=t1 from rfl,show OMA.S_mo_375271.t2=t2 from rfl]; ring
  have sum (f : Polynomial ℚ) : (∑ i : Fin n, f.eval₂ (algebraMap ℚ Series) (Y i-Z)) =
      ∑ i, ∑ b ∈ cells (q i), scaled f (OMA.S_mo_375271.location b) := by
    simp only [Y,sh,at_poly,alpha_sum p q (fun c => scaled f (c-(t1+t2))),sl]
  have prod (f : Polynomial ℚ) : (∏ i : Fin n, f.eval₂ (algebraMap ℚ Series) (Y i-Z)) =
      ∏ i, ∏ b ∈ cells (q i), scaled f (OMA.S_mo_375271.location b) := by
    simp only [Y,sh,at_poly,alpha_prod p q (fun c => scaled f (c-(t1+t2))),sl]
  rw [←sum φ,←prod ψ,←eval_mark,Polynomial.eval₂_eq_sum,Polynomial.sum_def]
  apply sum_congr rfl
  intro d _
  exact mul_comm .. 

private theorem summand_expand {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p) (k : ℕ)
    (φ ψ : Polynomial ℚ) (g : PowerSeries ℚ) :
    OMA.S_mo_375271.summand p q k φ ψ g = ∑ d ∈ (markPolynomial n k φ ψ).support,
      (single (1:ℤ) (t1+t2))^d * summand p q ((markPolynomial n k φ ψ).coeff d) g := by
  let R := algebraMap ℚ Series (((-1 : ℚ) ^ (rows p).length * (Nat.factorial ((rows p).length-1):ℚ))/(aut p:ℚ))
  let D := fun i (b : ℕ × ℕ) => scaled g (weight1 (q i) b)*scaled g (weight2 (q i) b)
  let S := (∑ i,∑ b ∈ cells (q i), scaled φ (OMA.S_mo_375271.location b))^k
  let T := ∏ i, ∏ b ∈ cells (q i), scaled ψ (OMA.S_mo_375271.location b)
  let W := ∏ i, ∏ b ∈ cells (q i), (D i b)⁻¹
  change R*S*(∏ i, ∏ b ∈ cells (q i), scaled ψ (OMA.S_mo_375271.location b)/D i b)=
    ∑ d ∈ _, _^d * (R*insertion p q _ * (∏ i, ∏ b ∈ cells (q i), 1/D i b))
  simp only [div_eq_mul_inv,one_mul,prod_mul_distrib]
  change R*S*(T*W)=∑ d ∈ _, _^d * (R*insertion p q _*W)
  rw [show R*S*(T*W)=R*(S*T)*W by ring,show S*T=_ from poly_marks p q k φ ψ,mul_sum,sum_mul]
  apply sum_congr rfl
  intro d _
  ring

theorem coefficient_translation (n k : ℕ) (φ ψ : Polynomial ℚ) (g : PowerSeries ℚ) :
    OMA.S_mo_375271.constantTerm n k φ ψ g = ∑ d ∈ (markPolynomial n k φ ψ).support,
      (t1+t2)^d * coefficient n ((markPolynomial n k φ ψ).coeff d) g (-(d:ℤ)) := by
  have ex : (∑ p : Nat.Partition n, ∑ q : InnerPartitions p, OMA.S_mo_375271.summand p q k φ ψ g) =
      ∑ d ∈ (markPolynomial n k φ ψ).support, (single (1:ℤ) (t1+t2))^d *
        ∑ p : Nat.Partition n, ∑ q : InnerPartitions p, summand p q ((markPolynomial n k φ ψ).coeff d) g := by
    simp_rw [summand_expand]
    trans ∑ p : Nat.Partition n, ∑ d ∈ (markPolynomial n k φ ψ).support,
      ∑ q : InnerPartitions p, (single (1:ℤ) (t1+t2))^d * summand p q ((markPolynomial n k φ ψ).coeff d) g
    · apply sum_congr rfl; intro p _; exact sum_comm
    · rw [sum_comm]
      simp only [mul_sum]
  trans (∑ d ∈ (markPolynomial n k φ ψ).support, (single (1:ℤ) (t1+t2))^d *
        ∑ p : Nat.Partition n, ∑ q : InnerPartitions p, summand p q ((markPolynomial n k φ ψ).coeff d) g).coeff 0
  · exact congrArg (fun a : Series => a.coeff 0) ex
  rw [coeff_sum]
  simp only [single_pow,nsmul_eq_mul,mul_one,coeff_single_mul,zero_sub,coefficient]

/-- The full higher-coefficient problem implies the full marked constant-term
problem with the source's different choice of cell origin. -/
theorem general_implies_constant
    (general : CompanionPartitionFormula.Claim) : type_of% @OMA.S_mo_375271.main := by
  apply sufficient_bounded_polynomials
  intro n k hn φ ψ g _ _ _ gz go
  have hz : PowerSeries.coeff 0 (g : PowerSeries ℚ)=0 := by simpa using gz
  have ho : PowerSeries.coeff 1 (g : PowerSeries ℚ)≠0 := by simpa using go
  apply (PartitionCriterion.sharp_iff n k _ _ _ hz ho).mp
  rw [coefficient_translation,mul_sum]
  let m := markPolynomial n k φ ψ
  choose F hF using fun d : ℕ =>
    general n hn (m.coeff d) (symmetric_mark n k φ ψ d) g hz ho (-(d:ℤ))
  refine ⟨∑ d ∈ m.support, (MvPolynomial.X 0+MvPolynomial.X 1)^d * F d,?_⟩
  rw [map_sum]
  apply sum_congr rfl
  intro d _
  change t1*t2 * ((t1+t2)^d * coefficient n (m.coeff d) g (-(d:ℤ))) = _
  rw [mul_left_comm,hF d]
  simp only [map_mul,map_add,map_pow,t1,t2]
end PartitionBridge
end

section
namespace PartitionBridge
open Finset HahnSeries CompanionPartitionFormula

private theorem coeff_add (n : ℕ) (f h : LabelRing n) (g : PowerSeries ℚ) (d : ℤ) :
    coefficient n (f+h) g d=coefficient n f g d+coefficient n h g d := by
  unfold coefficient summand insertion
  simp only [MvPolynomial.eval₂_add,mul_add,add_mul,sum_add_distrib,HahnSeries.coeff_add]

private theorem coeff_rat (n : ℕ) (r : ℚ) (f : LabelRing n) (g : PowerSeries ℚ) (d : ℤ) :
    coefficient n (r • f) g d=(r:Coeff)*coefficient n f g d := by
  have sc {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p) (f : LabelRing n) :
      summand p q (r • f) g=(algebraMap ℚ Series r)*summand p q f g := by
    unfold summand insertion
    simp only [MvPolynomial.smul_eq_C_mul,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_C]; ring
  unfold coefficient
  simp_rw [sc,←mul_sum]
  have h : single (0:ℤ) (r:Coeff) = algebraMap ℚ Series r :=
    RingHom.map_rat_algebraMap (HahnSeries.C : Coeff →+* Series) r
  rw [←h,coeff_single_mul,sub_zero]

private theorem coeff_zero (n : ℕ) (g : PowerSeries ℚ) (d : ℤ) :
    coefficient n 0 g d=0 := by simp [coefficient,summand,insertion]

/-- At every coefficient and for any proposed denominator, testing products of one
univariate polynomial over the cells suffices for all rational symmetric observables. -/
theorem diagonal_suffices (n : ℕ) (g : PowerSeries ℚ) (d : ℤ) (den : Coeff)
    (diag : ∀ ψ : Polynomial ℚ, ∃ P : CornerResidues.Axes,
      den*coefficient n (diagonal n ψ) g d = algebraMap CornerResidues.Axes Coeff P)
    (f : LabelRing n) (hs : f.IsSymmetric) :
    ∃ P : CornerResidues.Axes, den*coefficient n f g d = algebraMap CornerResidues.Axes Coeff P := by
  refine Submodule.span_induction (p:=fun f _ => ∃ P : CornerResidues.Axes, den*coefficient n f g d = algebraMap CornerResidues.Axes Coeff P)
    ?_ ?_ ?_ ?_ (diagonal_span n f hs)
  · rintro _ ⟨ψ,rfl⟩; exact diag ψ
  · exact ⟨0,by rw [coeff_zero,mul_zero,map_zero]⟩
  · intro f h _ _ ⟨P,hp⟩ ⟨Q,hq⟩
    exact ⟨P+Q,by rw [coeff_add,mul_add,hp,hq,map_add]⟩
  · intro r f _ ⟨P,hp⟩
    refine ⟨MvPolynomial.C r*P,?_⟩
    rw [coeff_rat,mul_left_comm,hp,map_mul]
    congr 1
    exact (RingHom.map_rat_algebraMap _ _).symm

theorem both_of_diagonal
    (hyp : ∀ (n : ℕ), 0<n → ∀ (ψ : Polynomial ℚ) (g : PowerSeries ℚ),
      PowerSeries.coeff 0 g=0 → PowerSeries.coeff 1 g≠0 → ∀ d : ℤ, ∃ P : CornerResidues.Axes,
        t1*t2*coefficient n (diagonal n ψ) g d=algebraMap CornerResidues.Axes Coeff P) :
    (CompanionPartitionFormula.Claim) ∧ (type_of% @OMA.S_mo_375271.main) := by
  have first : CompanionPartitionFormula.Claim := by
    intro n hn f sym g h0 h1 d
    exact diagonal_suffices n g d (t1*t2) (fun ψ => hyp n hn ψ g h0 h1 d) f sym
  exact ⟨first,general_implies_constant first⟩
end PartitionBridge
end

section
namespace PartitionBridge
open Finset CornerResidues DrewPartition CompanionPartitionFormula
open scoped PowerSeries

noncomputable def oneBasedShape {n : ℕ} (p : Nat.Partition n) (ψ g : PowerSeries ℚ) :=
  ∏ b ∈ cells p, localFactor ψ g (location b) (weight1 p b) (weight2 p b)

private theorem normalize_shape {n : ℕ} (p : Nat.Partition n) (ψ g : PowerSeries ℚ)
    (g1 : PowerSeries.coeff 1 g ≠ 0) :
    oneBasedShape p ψ g = PowerSeries.C (siteDen p)⁻¹ *
      markedDiagram p 0 ψ 0 (MvPolynomial.X 0+MvPolynomial.X 1) (unitGenus g g1) := by
  have hu : ((unitGenus g g1 : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)=(shiftDown g)⁻¹ := IsUnit.unit_spec _
  have loc (b : ℕ × ℕ) : OMA.S_mo_375271.location b+(t1+t2)=location b := by
    simp [location,OMA.S_mo_375271.location,show OMA.S_mo_375271.t1=t1 from rfl,show OMA.S_mo_375271.t2=t2 from rfl]; ring
  simp only [markedDiagram,marks,pow_zero,one_mul,map_add,
    show (algebraMap Axes Coeff) (MvPolynomial.X 0)=t1 from rfl,
    show (algebraMap Axes Coeff) (MvPolynomial.X 1)=t2 from rfl]
  have locProd := location_prod (fun c => scaledRat (c+(t1+t2)) ψ) p
  change _=(∏ b ∈ cells p, scaledRat (OMA.S_mo_375271.location b+(t1+t2)) ψ) at locProd
  simp_rw [loc] at locProd
  change ((contents t2 t1 0 (rows p)).map (fun c => scaledRat (c+(t1+t2)) ψ)).prod = ∏ b ∈ cells p, scaledRat (location b) ψ at locProd
  rw [locProd]
  simp only [oneBasedShape,localFactor,normalized,siteDen,scaledRat,atWeight,hu,prod_mul_distrib,
    map_prod,mul_inv_rev,←Finset.prod_inv_distrib,map_mul]
  ring

private theorem eval_one_at (ψ : Polynomial ℚ) (c : Coeff) :
    ψ.eval₂ (algebraMap ℚ (PowerSeries Coeff)) (atWeight c PowerSeries.X) = atWeight c ψ := by
  let h := (atWeight c).comp Polynomial.coeToPowerSeries.ringHom
  have eq : Polynomial.eval₂RingHom (algebraMap ℚ (PowerSeries Coeff)) (atWeight c PowerSeries.X)=h := by
    apply Polynomial.ringHom_ext
    · intro a; change Polynomial.eval₂ _ _ (Polynomial.C a)=_
      rw [Polynomial.eval₂_C]
      exact (RingHom.map_rat_algebraMap h a).symm
    · change Polynomial.eval₂ _ _ Polynomial.X=_
      rw [Polynomial.eval₂_X]; exact congrArg (atWeight c) Polynomial.coe_X.symm
  exact DFunLike.congr_fun eq ψ

private theorem diag_insertion {n : ℕ} (p : Nat.Partition n) (q : InnerPartitions p) (ψ : Polynomial ℚ) :
    General.regularInsertion p q (diagonal n ψ)=∏ i, ∏ b ∈ cells (q i), atWeight (location b) ψ := by
  let sub := substLabels (fun i : Fin n => atWeight ((alphabet p q)[i.val]?.getD 0) PowerSeries.X)
  have on (i : Fin n) : sub.comp (oneLabel i) =
      Polynomial.eval₂RingHom (algebraMap ℚ _) (atWeight ((alphabet p q)[i.val]?.getD 0) PowerSeries.X) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [sub,substLabels,oneLabel]
    · simp [sub,substLabels,oneLabel]
  change sub (∏ i, oneLabel i ψ) = _
  rw [map_prod]
  have es (i : Fin n) : sub (oneLabel i ψ) = atWeight ((alphabet p q)[i.val]?.getD 0) ψ :=
    (DFunLike.congr_fun (on i) ψ).trans (eval_one_at ..)
  simpa only [es] using (show _ from alpha_prod p q (fun c => atWeight c ψ))

noncomputable def shapeSeries (n : ℕ) (ψ : Polynomial ℚ) (g : PowerSeries ℚ)
    (g1 : PowerSeries.coeff 1 g≠0) : PowerSeries Axes :=
  shiftedLift n 0 ψ 0 (MvPolynomial.X 0+MvPolynomial.X 1) (unitGenus g g1)

noncomputable def outerSeries {n : ℕ} (p : Nat.Partition n) (ψ : Polynomial ℚ) (g : PowerSeries ℚ)
    (g1 : PowerSeries.coeff 1 g≠0) : PowerSeries Axes :=
  algebraMap ℚ (PowerSeries Axes) (((-1:ℚ)^(rows p).length * ((rows p).length-1).factorial)/(aut p:ℚ)) *
    ∏ i : Fin (rows p).length, shapeSeries ((rows p).get i) ψ g g1

theorem outer_series_eq {n : ℕ} (p : Nat.Partition n) (ψ : Polynomial ℚ) (g : PowerSeries ℚ)
    (g1 : PowerSeries.coeff 1 g≠0) : PowerSeries.map (algebraMap Axes Coeff) (outerSeries p ψ g g1) =
      PowerSeries.C ((t1*t2)^n) * (∑ q : InnerPartitions p, General.regular p q (diagonal n ψ) g) := by
  let R := algebraMap ℚ (PowerSeries Coeff) (((-1:ℚ)^(rows p).length * ((rows p).length-1).factorial)/(aut p:ℚ))
  let Cn := fun j : ℕ => (PowerSeries.C ((t1*t2)^j) : PowerSeries Coeff)
  have h (q : InnerPartitions p) : General.regular p q (diagonal n ψ) g =
      R * ∏ i, oneBasedShape (q i) ψ g := by
    simp only [General.regular,diag_insertion,oneBasedShape,localFactor,prod_mul_distrib,R]
    ring
  have fac : Cn n = ∏ i : Fin (rows p).length, Cn ((rows p).get i) := by
    have sr : ∑ i : Fin (rows p).length, (rows p).get i=n := sum_rows p
    simp only [Cn,←map_prod,prod_pow_eq_pow_sum,sr]
  have single (m : ℕ) : PowerSeries.map (algebraMap Axes Coeff) (shapeSeries m ψ g g1) =
      Cn m * ∑ q : Nat.Partition m, oneBasedShape q ψ g := by
    simp_rw [normalize_shape _ _ _ g1]
    exact shiftedLift_eq m 0 ψ 0 _ (unitGenus g g1)
  simp only [outerSeries,map_mul,map_prod,RingHom.map_rat_algebraMap,single,h,←mul_sum]
  change R * (∏ i : Fin (rows p).length, Cn ((rows p).get i) * ∑ q, oneBasedShape q ψ g) =
    Cn n * (R * ∑ q : (i : Fin (rows p).length) → Nat.Partition ((rows p).get i),
      ∏ i, oneBasedShape (q i) ψ g)
  rw [prod_mul_distrib,←fac,Fintype.prod_sum,mul_left_comm]

noncomputable def connectedSeries (n : ℕ) (ψ : Polynomial ℚ) (g : PowerSeries ℚ)
    (g1 : PowerSeries.coeff 1 g≠0) : PowerSeries Axes := ∑ p : Nat.Partition n, outerSeries p ψ g g1

theorem connected_series_eq (n : ℕ) (ψ : Polynomial ℚ) (g : PowerSeries ℚ) (g1 : PowerSeries.coeff 1 g≠0) :
    PowerSeries.map (algebraMap Axes Coeff) (connectedSeries n ψ g g1) =
      PowerSeries.C ((t1*t2)^n) * ∑ p : Nat.Partition n, ∑ q : InnerPartitions p,
        General.regular p q (diagonal n ψ) g := by
  simp only [connectedSeries,map_sum,outer_series_eq,←mul_sum]

end PartitionBridge
end

section
namespace PartitionBridge
open Finset CornerResidues DrewPartition CompanionPartitionFormula

noncomputable def axisProduct : Axes := MvPolynomial.X 0 * MvPolynomial.X 1

private theorem axis_map : algebraMap Axes Coeff axisProduct=t1*t2 := by simp [axisProduct,t1,t2]
private theorem axes_ne : t1*t2≠0 := by
  rw [←axis_map]
  exact (map_ne_zero_iff _ (IsFractionRing.injective Axes Coeff)).mpr
    (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))

theorem diagonal_symmetric (n : ℕ) (ψ : Polynomial ℚ) : (diagonal n ψ).IsSymmetric := by
  intro e
  have changeVar (i : Fin n) :
      (MvPolynomial.rename (R:=ℚ) e).toRingHom.comp (oneLabel i) = oneLabel (e i) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [oneLabel]
    · simp [oneLabel]
  have h (i : Fin n) : MvPolynomial.rename e (oneLabel i ψ)=oneLabel (e i) ψ :=
    DFunLike.congr_fun (changeVar i) ψ
  change (MvPolynomial.rename e) (∏ i, oneLabel i ψ)=_
  rw [map_prod]; simp only [h]
  exact Equiv.prod_comp e (fun i => oneLabel i ψ)

theorem signed_coeff (n : ℕ) (ψ : Polynomial ℚ) (g : PowerSeries ℚ)
    (g0 : PowerSeries.coeff 0 g=0) (g1 : PowerSeries.coeff 1 g≠0) (d : ℕ) :
    algebraMap Axes Coeff (PowerSeries.coeff d (connectedSeries n ψ g g1)) =
      (t1*t2)^n * coefficient n (diagonal n ψ) g (d-2*(n:ℤ)) := by
  rw [←PowerSeries.coeff_map,connected_series_eq,PowerSeries.coeff_C_mul,General.coefficient_regular _ _ _ g0 g1]
  simp

/-- One polynomial divisibility statement at each size, with just one polynomial
mark per box and arbitrary unit genus. -/
def SharedBound : Prop := ∀ (m : ℕ) (ψ : Polynomial ℚ) (g : PowerSeries ℚ),
  PowerSeries.coeff 0 g=0 → ∀ (g1 : PowerSeries.coeff 1 g≠0),
  PowerSeries.C (axisProduct^m) ∣ connectedSeries (m+1) ψ g g1

theorem shared_iff :
    SharedBound ↔ (CompanionPartitionFormula.Claim) ∧ (type_of% @OMA.S_mo_375271.main) := by
  constructor
  · intro bound
    apply both_of_diagonal
    intro n hn ψ g h0 h1 j
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨z,hz⟩ := bound m ψ g h0 h1
    by_cases small : j+2*((m+1:ℕ):ℤ)<0
    · exact ⟨0,by rw [General.coefficient_regular _ _ _ h0 h1,if_pos small,mul_zero,map_zero]⟩
    let d := (j+2*((m+1:ℕ):ℤ)).toNat
    have index : (d:ℤ)-2*((m+1:ℕ):ℤ)=j := by dsimp [d]; omega
    have eq := signed_coeff (m+1) ψ g h0 h1 d
    rw [index,hz,PowerSeries.coeff_C_mul,map_mul,map_pow,axis_map,pow_succ,mul_assoc] at eq
    exact ⟨PowerSeries.coeff d z, mul_left_cancel₀ (pow_ne_zero m axes_ne) eq.symm⟩
  · rintro ⟨general,_⟩ m ψ g h0 h1
    choose P hp using fun d : ℕ => general (m+1) (by omega) (diagonal (m+1) ψ)
      (diagonal_symmetric _ _) g h0 h1 (d-2*((m+1:ℕ):ℤ))
    refine ⟨PowerSeries.mk P,?_⟩
    apply PowerSeries.ext; intro d
    rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]
    apply IsFractionRing.injective Axes Coeff
    rw [signed_coeff _ _ _ h0 h1,map_mul,map_pow,axis_map,pow_succ,mul_assoc,hp]

end PartitionBridge
end

section
namespace PartitionRows
open Polynomial
variable {R : Type*} [CommRing R]

/-- Successive changes in the marks of distinct other rows. -/
noncomputable def change (p : R[X]) (t h : R) := p.comp (X+C (t*h))-p

theorem one_factor (p : R[X]) (t h : R) : C t ∣ change p t h := by
  have diff := Polynomial.sub_dvd_eval_sub (X+C (t*h) : R[X]) X (p.map (C : R →+* R[X]))
  rw [add_sub_cancel_left] at diff
  have eq (v : R[X]) : (p.map (C : R →+* R[X])).eval v=p.comp v := by
    rw [eval_map]; rfl
  rw [eq,eq,comp_X] at diff
  exact (show C t ∣ C (t*h) by rw [map_mul]; exact dvd_mul_right ..).trans diff

end PartitionRows
end

section
open Polynomial
namespace PartitionTangent
variable {R : Type*} [CommRing R]

noncomputable def evaluate (p : ℕ → R[X]) (c : R) : PowerSeries R :=
  PowerSeries.mk (fun n => (p n).eval c)

private theorem change_eval (P : R[X]) (c u : R) :
    (PartitionRows.change P u 1).eval c = P.eval (c+u) - P.eval c := by
  simp [PartitionRows.change,Polynomial.eval_comp]

private theorem change_family (p : ℕ → R[X]) (u : R) :
    ∃ q : ℕ → R[X], ∀ c : R, evaluate p (c+u) - evaluate p c = PowerSeries.C u * evaluate q c := by
  classical
  choose q hq using fun n => PartitionRows.one_factor (p n) u 1
  refine ⟨q, fun c => ?_⟩
  ext n
  simp only [map_sub,PowerSeries.coeff_C_mul,evaluate,PowerSeries.coeff_mk]
  rw [←change_eval, hq, Polynomial.eval_mul,Polynomial.eval_C]

/-- Every pair interaction of the tangent numerator is one modulo the product
of the two coordinate parameters, before taking any coefficients. -/
theorem numerator_difference (p : ℕ → R[X]) (c u v : R) :
    PowerSeries.C (u*v) ∣ evaluate p (c+u) * evaluate p (c+v) -
      evaluate p c * evaluate p (c+u+v) := by
  obtain ⟨q, hq⟩ := change_family p u
  obtain ⟨r, hr⟩ := change_family p v
  obtain ⟨s, hs⟩ := change_family q v
  have hu := hq c
  have hv := hr c
  have huv := hq (c+v)
  rw [show c+v+u=c+u+v by ring] at huv
  rw [sub_eq_iff_eq_add] at hu hv huv
  have hs' := sub_eq_iff_eq_add.mp (hs c)
  refine ⟨evaluate q c * evaluate r c - evaluate p c * evaluate s c,?_⟩
  rw [hu,huv,hs',hv,map_mul]
  ring

noncomputable def genusAt (h : PowerSeries R) (c : R) : PowerSeries R :=
  PowerSeries.rescale c h

private theorem genus_eval (h : PowerSeries R) (c : R) :
    genusAt h c = evaluate (fun n => C (PowerSeries.coeff n h) * X^n) c := by
  ext n
  simp only [genusAt,evaluate,PowerSeries.coeff_rescale,PowerSeries.coeff_mk,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  exact mul_comm ..

/-- The signed pair in the tangent character contributes a factor 1 + uv times
a series, for every unit genus and every pair of contents. -/
theorem genus_pair (h : PowerSeries R) (h0 : IsUnit (PowerSeries.constantCoeff h)) (c u v : R) :
    ∃ w : PowerSeries R,
      genusAt h (c+u) * genusAt h (c+v) =
      genusAt h c * genusAt h (c+u+v) * (1 + PowerSeries.C (u*v)*w) := by
  have unit (z : R) : IsUnit (genusAt h z) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,genusAt,PowerSeries.coeff_rescale,pow_zero,one_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact h0
  obtain ⟨q,hq⟩ := numerator_difference (fun n => C (PowerSeries.coeff n h)*X^n) c u v
  simp_rw [←genus_eval] at hq
  let D := (unit c).unit * (unit (c+u+v)).unit
  have hd : (D : PowerSeries R) = genusAt h c * genusAt h (c+u+v) := by simp [D]
  refine ⟨(↑D⁻¹ : PowerSeries R)*q,?_⟩
  rw [←hd] at hq ⊢
  rw [sub_eq_iff_eq_add.mp hq]
  calc
    _ = (D : PowerSeries R) + ((D : PowerSeries R)*↑D⁻¹)*(PowerSeries.C (u*v)*q) := by simp [add_comm]
    _ = _ := by ring
end PartitionTangent
end

section
namespace PartitionBridge
open Finset CornerResidues

variable {R : Type*} [CommRing R] [Algebra ℚ R]

end PartitionBridge
end

section
namespace PartitionLog
open Finset PowerSeries
open CompanionPartitionFormula (aut)
variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def cut (n : ℕ) (a : ℕ → R) : PowerSeries R :=
  ∑ j ∈ Icc 1 n, C (a j)*X^j

noncomputable def signedSum (n : ℕ) (a : ℕ → R) : R :=
  ∑ p : Nat.Partition n, algebraMap ℚ R (((-1:ℚ)^p.parts.card * (p.parts.card-1).factorial)/(aut p:ℚ)) *
    (p.parts.map a).prod

omit [Algebra ℚ R] in
private theorem prod_terms (a : ℕ → R) (s : Multiset ℕ) :
    (s.map (fun j => C (a j)*X^j)).prod = C ((s.map a).prod)*X^s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons j s ih => simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,ih,map_mul,pow_add]; ring

private theorem count_aut {n : ℕ} (p : Nat.Partition n) :
    p.parts.countPerms * aut p = p.parts.card.factorial := by
  unfold Multiset.countPerms aut
  rw [Finsupp.multinomial_eq,Nat.multinomial]
  simp only [Multiset.toFinsupp_support,Multiset.toFinsupp_apply,Multiset.toFinset_sum_count_eq]
  apply Nat.div_mul_cancel
  simpa only [Multiset.toFinset_sum_count_eq] using Nat.prod_factorial_dvd_factorial_sum p.parts.toFinset (fun j => p.parts.count j)

private theorem card_bounds {n : ℕ} (hn : 0<n) (p : Nat.Partition n) :
    0<p.parts.card ∧ p.parts.card≤n := by
  have card_le (s : Multiset ℕ) (pos : ∀ a∈s,0<a) : s.card ≤ s.sum := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      have ha := pos a (by simp)
      have hs := ih (fun b hb => pos b (by simp [hb]))
      simp only [Multiset.card_cons,Multiset.sum_cons]; omega
  refine ⟨?_,(card_le _ (fun _ h => p.parts_pos h)).trans_eq p.parts_sum⟩
  by_contra! h
  have zero := Multiset.card_eq_zero.mp (by omega : p.parts.card=0)
  have eq := p.parts_sum; rw [zero,Multiset.sum_zero] at eq; omega

omit [Algebra ℚ R] in
theorem power_cut (n l : ℕ) (a : ℕ → R) :
    coeff n ((cut n a)^l) = ∑ p : Nat.Partition n with p.parts.card=l,
        (p.parts.countPerms:R)*(p.parts.map a).prod := by
  classical
  rw [cut,Finset.sum_pow, map_sum]
  let S := (Icc 1 n).sym l
  let weight := fun t : Sym ℕ l => (t.val.countPerms:R)*(t.val.map a).prod
  trans ∑ s ∈ S with s.val.sum=n, weight s
  · rw [sum_filter]; apply sum_congr rfl
    intro s _
    rw [prod_terms]
    have natc : ((s.val.countPerms : ℕ):PowerSeries R)=C (s.val.countPerms:R) := (map_natCast _ _).symm
    rw [natc,coeff_C_mul,coeff_C_mul,coeff_X_pow]
    unfold weight
    split_ifs <;> simp_all
  · let f := fun (s : Sym ℕ l) (hs : s ∈ S.filter (fun t => t.val.sum=n)) =>
        (⟨s.val,fun {j} hj => (mem_Icc.mp ((mem_sym_iff.mp (mem_filter.mp hs).1) j hj)).1,
          (mem_filter.mp hs).2⟩ : Nat.Partition n)
    let g := fun (p : Nat.Partition n) (hp : p ∈ univ.filter (fun t : Nat.Partition n => t.parts.card=l)) =>
      Sym.mk p.parts (mem_filter.mp hp).2
    refine sum_bij' f g ?_ ?_ ?_ ?_ ?_
    · intro s hs; exact mem_filter.mpr ⟨mem_univ _,s.property⟩
    · intro p hp
      exact mem_filter.mpr ⟨mem_sym_iff.mpr (fun j hj => mem_Icc.mpr ⟨p.parts_pos hj,p.le_of_mem_parts hj⟩),p.parts_sum⟩
    · intro s hs; exact Subtype.ext rfl
    · intro p hp; rfl
    · intro s hs; rfl

theorem signed_expansion (n : ℕ) (hn : 0<n) (a : ℕ → R) :
    signedSum n a = ∑ l ∈ range (n+1), algebraMap ℚ R (((-1:ℚ)^l)/(l:ℚ)) *
      coeff n ((cut n a)^l) := by
  classical
  let F := fun p : Nat.Partition n => algebraMap ℚ R (((-1:ℚ)^p.parts.card *
      (p.parts.card-1).factorial)/(aut p:ℚ)) * (p.parts.map a).prod
  have across (p : Nat.Partition n) (_ : p∈univ) : p.parts.card ∈ range (n+1) :=
    mem_range.mpr (by have h := (card_bounds hn p).2; omega)
  change (∑ p, F p)=_
  rw [← sum_fiberwise_of_maps_to across F]
  apply sum_congr rfl
  intro l hl
  rw [power_cut,mul_sum]
  apply sum_congr rfl
  intro p hp
  have card : p.parts.card=l := (mem_filter.mp hp).2
  have pos := (card_bounds hn p).1
  have hAut : aut p≠0 := prod_ne_zero_iff.mpr (fun _ _ => Nat.factorial_ne_zero _)
  have nat : p.parts.countPerms * aut p=l*(l-1).factorial := by
    rw [count_aut,card]
    cases l with
    | zero => omega
    | succ l => simp [Nat.factorial_succ]
  have rat : ((-1:ℚ)^l*(l-1).factorial)/(aut p:ℚ) = ((-1:ℚ)^l/l)*p.parts.countPerms := by
    have nz : (l:ℚ)≠0 := by exact_mod_cast (by omega : l≠0)
    have na : (aut p:ℚ)≠0 := by exact_mod_cast hAut
    have h : (p.parts.countPerms:ℚ) * aut p = (l:ℚ)*(l-1).factorial := by exact_mod_cast nat
    field_simp
    linear_combination -h
  simp only [F,card,rat,map_mul,map_natCast,mul_assoc]
end PartitionLog
end

section
namespace PartitionLog
open Finset PowerSeries

private noncomputable def E : PowerSeries ℚ := exp ℚ - 1

end PartitionLog
end

section
namespace PartitionBridge
open Finset CornerResidues CompanionPartitionFormula DrewPartition

/-- The literal signed sum over outer partitions is the finite formal logarithm
of the single-shape series at its size coefficient (with the sign used by the site). -/
theorem connected_partition_sum (n : ℕ) (ψ : Polynomial ℚ) (g : PowerSeries ℚ)
    (g1 : PowerSeries.coeff 1 g≠0) :
    connectedSeries n ψ g g1=PartitionLog.signedSum n (fun j => shapeSeries j ψ g g1) := by
  unfold connectedSeries PartitionLog.signedSum
  apply sum_congr rfl
  intro p _
  unfold outerSeries
  have length : (rows p).length=p.parts.card := by simp [rows]
  congr 1
  · rw [length]
  change ∏ i : Fin (rows p).length, (fun j => shapeSeries j ψ g g1) ((rows p).get i)=_
  rw [←List.prod_ofFn]
  change (List.ofFn ((fun j => shapeSeries j ψ g g1) ∘ (rows p).get)).prod=_
  rw [←List.map_ofFn,List.ofFn_get]
  rw [←Multiset.prod_coe,←Multiset.map_coe,rows,Multiset.sort_eq]

end PartitionBridge
end

section
namespace PartitionLog
open Finset
variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def binomialPoly (l : ℕ) : Polynomial ℚ :=
  Polynomial.C (l.factorial : ℚ)⁻¹ * descPochhammer ℚ l

private theorem falling_linear (k : ℕ) :
    (descPochhammer ℚ (k+1)).coeff 1 = (-1:ℚ)^k * k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      ← Polynomial.C_eq_natCast,Polynomial.coeff_mul_C,ih]
    have z : (descPochhammer ℚ (k+1)).coeff 0=0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]; exact descPochhammer_ne_zero_eval_zero ℚ (Nat.succ_ne_zero k)
    rw [z,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    push_cast
    ring

theorem binomial_linear (l : ℕ) :
    (binomialPoly l).coeff 1 = -((-1:ℚ)^l/(l:ℚ)) := by
  cases l with
  | zero => simp [binomialPoly,Polynomial.coeff_one]
  | succ k =>
    rw [binomialPoly,Polynomial.coeff_C_mul,falling_linear,Nat.factorial_succ,Nat.cast_mul,pow_succ]
    push_cast
    field_simp

noncomputable def colorPolynomial (n : ℕ) (a : ℕ → R) : Polynomial R :=
  ∑ l ∈ range (n+1), Polynomial.C (PowerSeries.coeff n ((cut n a)^l)) *
      (binomialPoly l).map (algebraMap ℚ R)

theorem color_linear (n : ℕ) (hn : 0<n) (a : ℕ → R) :
    (colorPolynomial n a).coeff 1 = -signedSum n a := by
  rw [colorPolynomial,Polynomial.finsetSum_coeff,signed_expansion n hn,←Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro l _
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_map,binomial_linear,map_neg]
  ring

theorem color_eval (n q : ℕ) (a : ℕ → R) :
    (colorPolynomial n a).eval (q:R) = PowerSeries.coeff n ((1+cut n a)^q) := by
  classical
  have ev (l : ℕ) : ((binomialPoly l).map (algebraMap ℚ R)).eval (q:R) = (q.choose l:R) := by
    rw [←map_natCast (algebraMap ℚ R) q, Polynomial.eval_map_apply]
    rw [←map_natCast (algebraMap ℚ R) (q.choose l)]
    congr 1
    rw [binomialPoly,Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_choose_eq_descPochhammer_div ℚ]
    ring
  rw [colorPolynomial,Polynomial.eval_finsetSum,add_comm (1:PowerSeries R),add_pow,map_sum]
  simp only [Polynomial.eval_mul,Polynomial.eval_C,ev,one_pow,mul_one]
  let term := fun l => PowerSeries.coeff n ((cut n a)^l) * (q.choose l:R)
  have scalar (l : ℕ) : PowerSeries.coeff n ((cut n a)^l * (q.choose l:PowerSeries R))=term l := by
    rw [←map_natCast PowerSeries.C (q.choose l),PowerSeries.coeff_mul_C]
  simp_rw [scalar]
  change (∑ l ∈ range (n+1), term l)=∑ l ∈ range (q+1), term l
  rcases le_total n q with h|h
  · apply sum_subset_zero_on_sdiff (range_mono (by omega)) _ (fun _ _ => rfl)
    intro l hl
    have lt : n<l := by have := (mem_sdiff.mp hl).2; simp at this; omega
    have hd : PowerSeries.X ∣ cut n a := by
      apply PowerSeries.X_dvd_iff.mpr
      unfold cut
      simp only [map_sum,map_mul,map_pow,PowerSeries.constantCoeff_X]
      exact sum_eq_zero (fun j hj => by rw [zero_pow (by have := mem_Icc.mp hj; omega),mul_zero])
    have hz := (PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hd l)) n lt
    simp [term,hz]
  · symm
    apply sum_subset_zero_on_sdiff (range_mono (by omega)) _ (fun _ _ => rfl)
    intro l hl
    have lt : q<l := by have := (mem_sdiff.mp hl).2; simp at this; omega
    simp [term,Nat.choose_eq_zero_of_lt lt]

theorem color_degree (n : ℕ) (a : ℕ → R) : (colorPolynomial n a).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro l hl
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply Polynomial.natDegree_map_le.trans
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  exact Nat.le_of_lt_succ (mem_range.mp hl)

end PartitionLog
end

section
namespace PartitionLog
open Finset

/-- A vertex assignment with equal colors across each selected edge. -/
def ConstantOnEdges {V : Type*} (G : SimpleGraph V) (q : ℕ) :=
  {f : V → Fin q // ∀ v w, G.Adj v w → f v = f w}

private def componentColors {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    (G.ConnectedComponent → Fin q) ≃ ConstantOnEdges G q where
  toFun f := ⟨fun v => f (G.connectedComponentMk v),
    fun _ _ h => congrArg f (SimpleGraph.ConnectedComponent.sound h.reachable)⟩
  invFun f := Quot.lift f.val (by
    intro v w hvw
    obtain ⟨path⟩ := hvw
    induction path with
    | nil => rfl
    | cons edge _ ih => exact (f.property _ _ edge).trans ih)
  left_inv f := by funext c; induction c using Quot.ind with | _ x => rfl
  right_inv f := by apply Subtype.ext; rfl

theorem count_component_colors {V : Type*} [Finite V] (G : SimpleGraph V) (q : ℕ) :
    Nat.card (ConstantOnEdges G q) = q ^ Nat.card G.ConnectedComponent := by
  rw [←Nat.card_congr (componentColors G q),Nat.card_fun,Nat.card_fin]

variable {R : Type*} [CommRing R] [Algebra ℚ R]
variable {ι : Type*}

/-- A graph expansion with one factor of d for each edge. The other weights
may include an arbitrary linear coefficient extraction or a size normalization. -/
noncomputable def graphPolynomial {n : ℕ} (s : Finset ι) (G : ι → SimpleGraph (Fin n))
    (d : R) (weight : ι → R) : Polynomial R :=
  ∑ i ∈ s, Polynomial.C (d^(Nat.card (G i).edgeSet) * weight i) *
    Polynomial.X^(Nat.card (G i).ConnectedComponent)

omit [Algebra ℚ R] in
theorem graph_degree {n : ℕ} (s : Finset ι) (G : ι → SimpleGraph (Fin n)) (d : R) (w : ι → R) :
    (graphPolynomial s G d w).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_X_pow_le _).trans
  simpa using Nat.card_le_card_of_surjective (G i).connectedComponentMk Quot.mk_surjective

omit [Algebra ℚ R] in
theorem graph_linear {m : ℕ} (s : Finset ι) (G : ι → SimpleGraph (Fin (m+1)))
    (d : R) (w : ι → R) : d^m ∣ (graphPolynomial s G d w).coeff 1 := by
  rw [graphPolynomial,Polynomial.finsetSum_coeff]
  apply Finset.dvd_sum
  intro i _
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [mul_one]
    let _ := (Nat.card_eq_one_iff_unique.mp h.symm).1
    have hc : (G i).Connected := ⟨fun v z =>
      SimpleGraph.ConnectedComponent.exact (Subsingleton.elim _ _)⟩
    have bound := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_fin] at bound
    exact dvd_mul_of_dvd_left (pow_dvd_pow d (by omega)) _
  · simp

/-- It suffices to match the genuine colored moments at the n+1 integers 0,...,n.
In each term a selected edge costs one d and forces its endpoints to agree. -/
theorem signed_dvd_of_color_counts [IsDomain R] [CharZero R] (m : ℕ) (a : ℕ → R) (s : Finset ι)
    (G : ι → SimpleGraph (Fin (m+1))) (d : R) (w : ι → R)
    (h : ∀ q : Fin (m+2), PowerSeries.coeff (m+1) ((1+cut (m+1) a)^q.val) =
      ∑ i ∈ s, (d^(Nat.card (G i).edgeSet) * w i) * (Nat.card (ConstantOnEdges (G i) q):R)) :
    d^m ∣ signedSum (m+1) a := by
  have eq : colorPolynomial (m+1) a = graphPolynomial s G d w := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (f:=fun q : Fin (m+2) => (q.val:R))
    · intro x y he
      exact Fin.ext (Nat.cast_injective he)
    · intro q
      rw [color_eval,h,graphPolynomial,Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
        count_component_colors,Nat.cast_pow]
    · rw [Fintype.card_fin]
      have := color_degree (m+1) a
      have := graph_degree s G d w
      omega
  have hd := graph_linear s G d w
  rw [←eq,color_linear _ (by omega),dvd_neg] at hd
  exact hd

end PartitionLog
end

section
namespace PartitionLog
open Finset
/-- The size of each color class of an assignment of colors to n labelled boxes. -/
noncomputable def occupancy {n q : ℕ} (f : Fin n → Fin q) : Fin q →₀ ℕ :=
  ∑ i, Finsupp.single (f i) 1

theorem occupancy_apply {n q : ℕ} (f : Fin n → Fin q) (j : Fin q) :
    occupancy f j = (univ.filter (fun i => f i=j)).card := by
  classical
  simp only [occupancy,Finsupp.finsetSum_apply,Finsupp.single_apply,Finset.card_filter]

theorem occupancy_mem {n q : ℕ} (f : Fin n → Fin q) :
    occupancy f ∈ finsuppAntidiag univ n := by
  classical
  rw [mem_finsuppAntidiag]
  refine ⟨?_,subset_univ _⟩
  simp only [occupancy_apply]
  simpa using sum_card_fiberwise_eq_card_filter (s:=univ) (t:=univ) f

private theorem occupancy_count {n q : ℕ} (k : Fin q →₀ ℕ)
    (hk : k ∈ finsuppAntidiag univ n) :
    (univ.filter fun f : Fin n → Fin q => occupancy f=k).card = k.multinomial := by
  classical
  have deg : k.sum (fun _ m => m)=n := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact (mem_finsuppAntidiag.mp hk).1
  have e := MvPolynomial.coeff_sum_X_pow_of_fintype (R:=ℕ) k n
  rw [if_pos deg,Fintype.sum_pow,MvPolynomial.coeff_sum] at e
  have mon (f : Fin n → Fin q) : (∏ i, MvPolynomial.X (f i) : MvPolynomial (Fin q) ℕ)=
      MvPolynomial.monomial (occupancy f) 1 := (MvPolynomial.monomial_sum_one _ _).symm
  simpa only [mon,MvPolynomial.coeff_monomial,Finset.card_filter,Nat.cast_id,eq_comm] using e

/-- The usual exponential generating function color formula, with every label
retained. The factors k! undo the normalization within the separate colors. -/
theorem colored_moment {R : Type*} [CommSemiring R] (F : PowerSeries R) (n q : ℕ) :
    (n.factorial:R)*PowerSeries.coeff n (F^q) =
      ∑ f : Fin n → Fin q, ∏ j, (((occupancy f j).factorial:R)*PowerSeries.coeff (occupancy f j) F) := by
  classical
  let weight := fun k : Fin q →₀ ℕ => ∏ j, ((k j).factorial:R)*PowerSeries.coeff (k j) F
  change _=∑ f : Fin n → Fin q, weight (occupancy f)
  rw [←sum_fiberwise_of_maps_to (fun f (_ : f∈univ) => occupancy_mem f) (fun f => weight (occupancy f))]
  have prod : (∏ _ : Fin q, F)=F^q := by simp
  rw [←prod,PowerSeries.coeff_prod,mul_sum]
  apply sum_congr rfl
  intro k hk
  have heq : ∑ f ∈ univ.filter (fun f : Fin n → Fin q => occupancy f=k), weight (occupancy f) =
      (k.multinomial:R)*weight k := by
    calc
      _ = ∑ _ ∈ univ.filter (fun f : Fin n → Fin q => occupancy f=k), weight k := by
        apply sum_congr rfl; intro f hf; rw [(mem_filter.mp hf).2]
      _ = _ := by rw [sum_const,occupancy_count k hk,nsmul_eq_mul]
  rw [heq]
  unfold weight
  rw [prod_mul_distrib,←mul_assoc]
  congr 1
  rw [←Nat.cast_prod,←Nat.cast_mul,mul_comm,←Finsupp.multinomial_of_support_subset (subset_univ _),
    Nat.multinomial_spec,(mem_finsuppAntidiag.mp hk).1]

end PartitionLog
end

section
open scoped Classical
namespace PartitionLog
open Finset PowerSeries
variable {R : Type*} [CommRing R] [Algebra ℚ R] [IsDomain R] [CharZero R]

/-- The unnormalized moment for one color class, including the empty class. -/
def classMoment (a : ℕ → R) (k : ℕ) : R :=
  if k=0 then 1 else (k.factorial:R)*a k

omit [IsDomain R] [CharZero R] [Algebra ℚ R] in
theorem moment_of_cut (a : ℕ → R) {k n : ℕ} (h : k≤n) :
    (k.factorial:R)*coeff k (1+cut n a) = classMoment a k := by
  simp only [classMoment,cut,map_add,map_sum,coeff_C_mul,coeff_X_pow,coeff_one]
  by_cases zero : k=0
  · subst k; simp
  · have hk : k∈Icc 1 n := mem_Icc.mpr (by omega)
    simp [zero,hk]

omit [IsDomain R] [CharZero R] [Algebra ℚ R] in
theorem colored_classes (a : ℕ → R) (n q : ℕ) :
    (n.factorial:R)*coeff n ((1+cut n a)^q)=
      ∑ f : Fin n → Fin q, ∏ j, classMoment a (occupancy f j) := by
  rw [colored_moment]
  apply sum_congr rfl; intro f _
  apply prod_congr rfl; intro j _
  apply moment_of_cut
  rw [occupancy_apply]
  exact (card_filter_le _ _).trans (by simp)

theorem signed_dvd_of_class_expansion {ι : Type*} (m : ℕ) (a : ℕ → R) (s : Finset ι)
    (G : ι → SimpleGraph (Fin (m+1))) (d : R) (w : ι → R)
    (h : ∀ (q : Fin (m+2)) (f : Fin (m+1) → Fin q),
      ∏ j, classMoment a (occupancy f j) =
        ∑ i ∈ s, if (∀ v z, (G i).Adj v z → f v=f z) then d^(Nat.card (G i).edgeSet)*w i else 0) :
    d^m ∣ signedSum (m+1) a := by
  classical
  let r := algebraMap ℚ R ((m+1).factorial:ℚ)⁻¹
  have cancel : r*((m+1).factorial:R) = 1 := by
    change algebraMap ℚ R _ * _=1
    rw [←map_natCast (algebraMap ℚ R),←map_mul,inv_mul_cancel₀ (by positivity),map_one]
  apply signed_dvd_of_color_counts m a s G d (fun i => r*w i)
  intro q
  calc
    _ = r * ((m+1).factorial:R) * coeff (m+1) ((1+cut (m+1) a)^q.val) := by rw [cancel,one_mul]
    _ = _ := by
      rw [mul_assoc,colored_classes]
      simp_rw [h q]
      rw [sum_comm,mul_sum]
      apply sum_congr rfl
      intro i _
      let p := fun f : Fin (m+1) → Fin q => ∀ v z, (G i).Adj v z → f v=f z
      change r * (∑ f, if p f then _ else _) = _
      rw [←Finset.sum_filter,sum_const,nsmul_eq_mul]
      have count : (univ.filter p).card = Nat.card (ConstantOnEdges (G i) q) := by
        change _=Nat.card {f // p f}
        rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      rw [count]
      ring

end PartitionLog

namespace PartitionBridge
open Finset CornerResidues PartitionLog

end PartitionBridge
end

section
open scoped Classical
namespace PartitionLog
open Finset SimpleGraph

variable {V R A : Type*} [Fintype V] [DecidableEq V] [CommRing R] [CommRing A] [Algebra R A]

noncomputable def allPairs (V : Type*) [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  (⊤ : SimpleGraph V).edgeFinset

end PartitionLog

namespace PartitionBridge
open Finset CornerResidues PartitionLog

end PartitionBridge
end

section
namespace PartitionQuadrature
open Finset
noncomputable def basisCoeff (D k i : ℕ) : ℚ :=
  (Lagrange.basis (range (D+1)) (fun i : ℕ => (i:ℚ)) i).coeff k

variable {R : Type*} [CommRing R] [Algebra ℚ R]
/-- A rational grid recovers coefficients even when the coefficients themselves
belong to a ring with zero divisors. -/
theorem read_coeff (D k : ℕ) (p : Polynomial R) (hp : p.natDegree≤D) :
    p.coeff k=∑ i ∈ range (D+1), algebraMap ℚ R (basisCoeff D k i)*p.eval (i:R) := by
  classical
  have one (l : ℕ) (hl : l∈range (D+1)) :
      ∑ i ∈ range (D+1), algebraMap ℚ R (basisCoeff D k i)*(i:R)^l = if l=k then 1 else 0 := by
    have h := congrArg (algebraMap ℚ R) (PartitionBridge.basis_coeff_moment D k l (by have := mem_range.mp hl; omega))
    rw [map_sum] at h
    simpa [basisCoeff,map_mul,apply_ite] using h
  simp_rw [Polynomial.eval_eq_sum, p.sum_over_range' (f:=fun l c => c * _ ^ l)
    (fun _ => zero_mul _) (D+1) (by omega),mul_sum]
  rw [sum_comm]
  have col (l : ℕ) (hl : l ∈ range (D+1)) :
      (∑ i ∈ range (D+1), algebraMap ℚ R (basisCoeff D k i) * (p.coeff l * (i:R)^l)) =
      if l=k then p.coeff l else 0 := by
    simp_rw [mul_left_comm _ (p.coeff l),←mul_sum,one l hl]
    split_ifs <;> simp
  rw [sum_congr rfl col]
  by_cases hk : k≤D
  · simp [mem_range.mpr (by omega : k < D+1)]
  · simp [show k∉range (D+1) by simpa using hk,Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree<k)]

noncomputable def gridWeight (D E i j : ℕ) : ℚ :=
  ∑ k ∈ range (D+1), basisCoeff D k i * basisCoeff E k j

theorem double_grid (D E : ℕ) (p q : Polynomial R) (hp : p.natDegree≤D) (hq : q.natDegree≤E) :
    (∑ k ∈ range (D+1), p.coeff k*q.coeff k) =
      ∑ i ∈ range (D+1), ∑ j ∈ range (E+1),
        algebraMap ℚ R (gridWeight D E i j)*p.eval (i:R)*q.eval (j:R) := by
  simp only [gridWeight,map_sum,map_mul,sum_mul]
  calc
    _ = ∑ i ∈ range (D+1), ∑ k ∈ range (D+1), ∑ j ∈ range (E+1),
        (algebraMap ℚ R (basisCoeff D k i) * p.eval (i:R)) *
        (algebraMap ℚ R (basisCoeff E k j) * q.eval (j:R)) := by
      rw [sum_comm]
      apply sum_congr rfl; intro k _
      rw [read_coeff D k p hp,read_coeff E k q hq,sum_mul]
      simp_rw [mul_sum]
    _ = _ := by
      apply sum_congr rfl; intro i _
      rw [sum_comm]
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro k _
      ring

/-- The finite moment rule for any set of predecessor kernels. Its nodes and
weights depend only on the degree budget and the number of potential predecessors. -/
theorem finite_kernel_grid_budget {ι : Type*} (s : Finset ι) (D E : ℕ) (capacity : s.card*D≤E) (p : Polynomial R)
    (hp : p.natDegree≤D) (K : ι → PowerSeries R) :
    p.sum (fun k c => c * PowerSeries.coeff k (∏ t ∈ s, K t)) =
      ∑ i ∈ range (D+1), ∑ j ∈ range (E+1),
        algebraMap ℚ R (gridWeight D E i j) * p.eval (i:R) *
          ∏ t ∈ s, (PowerSeries.trunc (D+1) (K t)).eval (j:R) := by
  classical
  let q := ∏ t ∈ s, PowerSeries.trunc (D+1) (K t)
  have hq : q.natDegree ≤ s.card*D := by
    apply (Polynomial.natDegree_prod_le _ _).trans
    have h := sum_le_sum (s:=s) (fun t (_ : t∈s) => Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt (K t) D))
    simpa using h
  have agree : DrewPartition.Agree (D+1) (q : PowerSeries R) (∏ t ∈ s, K t) := by
    dsimp [q]
    rw [←Polynomial.coeToPowerSeries.ringHom_apply,map_prod]
    apply DrewPartition.agree_prod
    intro t _ k hk
    simp [Polynomial.coeff_coe,PowerSeries.coeff_trunc,hk]
  rw [p.sum_over_range' (f:=fun k c => c * PowerSeries.coeff k (∏ t ∈ s, K t)) (fun _ => zero_mul _) (D+1) (by omega)]
  calc
    _ = ∑ k ∈ range (D+1), p.coeff k*q.coeff k := by
      apply sum_congr rfl; intro k hk
      rw [←agree k (mem_range.mp hk),Polynomial.coeff_coe]
    _ = _ := by simpa [q,Polynomial.eval_prod] using double_grid D E p q hp (hq.trans capacity)

end PartitionQuadrature
end

section
namespace PartitionQuadrature
open Finset CornerResidues

variable {R : Type*} [CommRing R]
/-- The normalized difference of one truncated growth kernel from one. -/
noncomputable def growthInteraction (D : ℕ) (x u v t : R) : R :=
  -((PowerSeries.trunc (D+1) (PowerSeries.X^2 *
    (((GrowthFactors.linear (x+u) * GrowthFactors.linear (x+v))⁻¹ : (PowerSeries R)ˣ) : PowerSeries R))).eval t)

theorem local_kernel (D : ℕ) (x u v t : R) :
    (PowerSeries.trunc (D+1) (GrowthFactors.cell x u v : PowerSeries R)).eval t =
    1+u*v*growthInteraction D x u v t := by
  rw [GrowthFactors.cell_eq,mul_assoc,PowerSeries.trunc_sub,PowerSeries.trunc_one,PowerSeries.trunc_C_mul,
      Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_mul,Polynomial.eval_C]
  unfold growthInteraction
  ring

end PartitionQuadrature

namespace PartitionBridge
open CornerResidues PartitionQuadrature

end PartitionBridge
end

section
namespace PartitionQuadrature
open Finset CornerResidues

noncomputable def sampled {R : Type*} [CommRing R] (D : ℕ) (c u v t : R) : R :=
  ((PowerSeries.trunc (D+1) (GrowthFactors.cell c u v : PowerSeries R))).eval t

theorem map_sampled {R S : Type*} [CommRing R] [CommRing S] (μ : R →+* S) (D : ℕ) (c u v t : R) :
    μ (sampled D c u v t) = sampled D (μ c) (μ u) (μ v) (μ t) := by
  rw [sampled,sampled,←Polynomial.eval_map_apply,←PowerSeries.trunc_map,series_cell_map]

noncomputable def evalList (cs : List Axes) : HistoryPoly →+* Axes :=
  MvPolynomial.eval (fun j => cs[j]?.getD 0)

theorem eval_head (x : Axes) (cs : List Axes) (P : HistoryPoly) :
    evalList cs ((headPolynomial P).eval (MvPolynomial.C x)) = evalList (x::cs) P := by
  let f := (evalList cs).comp ((Polynomial.evalRingHom (MvPolynomial.C x)).comp headPolynomial)
  have h : f=evalList (x::cs) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [f,evalList,headPolynomial]
    · intro j; cases j <;> simp [f,evalList,headPolynomial]
  exact DFunLike.congr_fun h P

end PartitionQuadrature

namespace PartitionBridge
open PartitionQuadrature CornerResidues

end PartitionBridge
end

section
namespace PartitionQuadrature
open Finset CornerResidues
/-- Number of marked positions among the first n chronological labels. -/
def kept (use : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if use n then kept use n + 1 else kept use n

theorem kept_le (use : ℕ → Bool) (n : ℕ) : kept use n≤n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [kept]; split <;> omega

/-- Summing one vertex uses the global position for the grid size, and uses
only the earlier vertices of this color in its conditional growth law. -/
noncomputable def subRow (n prior D : ℕ) (cs : List Axes) (F : List Axes → Axes) : Axes :=
  ∑ i ∈ range (D+1), ∑ t ∈ range (n*D+1),
    algebraMap ℚ Axes (gridWeight D (n*D) i t)*F ((i:Axes)::cs) *
      ∏ j : Fin prior, sampled D (cs[j.val]?.getD 0)
        (MvPolynomial.X 1) (MvPolynomial.X 0) (t:Axes)

theorem sub_row (n prior D : ℕ) (small : prior≤n) (P : HistoryPoly)
    (hp : (headPolynomial P).natDegree≤D) (cs : List Axes) :
    evalList cs (eliminateHead prior P)=subRow n prior D cs (fun xs => evalList xs P) := by
  let K := fun j : Fin prior => (GrowthFactors.cell (MvPolynomial.X j.val : HistoryPoly)
    (MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.C (MvPolynomial.X 0)) : PowerSeries HistoryPoly)
  have cap : (univ : Finset (Fin prior)).card*D ≤ n*D := by simpa using Nat.mul_le_mul_right D small
  change evalList cs ((headPolynomial P).sum (fun d c => c*PowerSeries.coeff d (∏ j,K j)))=_
  rw [finite_kernel_grid_budget univ D (n*D) cap _ hp,subRow]
  simp only [map_sum,map_mul,map_prod,RingHom.map_rat_algebraMap]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro t _
  congr 1
  · congr 1
    rw [←eval_head]
    congr 2
  · apply prod_congr rfl; intro j _
    change evalList cs (sampled D _ _ _ _)=_
    rw [map_sampled]; simp [evalList]

noncomputable def subGrid (use : ℕ → Bool) : List ℕ → (List Axes → Axes) → Axes
  | [],F => F []
  | D::ds,F => if use ds.length then
      subGrid use ds (fun cs => subRow ds.length (kept use ds.length) D cs F)
    else subGrid use ds F

/-- A single choice of numerical grids simultaneously computes genuine
one-color expectations on arbitrary, even interlaced, subsequences of labels. -/
theorem subsequence_grid {ι : Type*} [Fintype ι] (n : ℕ) (use : ι → ℕ → Bool) (P : ι → HistoryPoly) :
    ∃ ds : List ℕ, ds.length=n ∧ ∀ b, integrateHistory (kept (use b) n) (P b) =
      subGrid (use b) ds (fun cs => evalList cs (P b)) := by
  classical
  induction n generalizing P with
  | zero => exact ⟨[],rfl,fun _ => rfl⟩
  | succ n ih =>
    let D := univ.sup (fun b => (headPolynomial (P b)).natDegree)
    have bound (b : ι) : (headPolynomial (P b)).natDegree≤D :=
      le_sup (f:=fun b => (headPolynomial (P b)).natDegree) (mem_univ b)
    let prev := fun b => if use b n then eliminateHead (kept (use b) n) (P b) else P b
    obtain ⟨ds,len,old⟩ := ih prev
    refine ⟨D::ds,by simp [len],?_⟩
    intro b
    rw [subGrid,len,kept]
    cases used : use b n with
    | false => simpa [prev,used] using old b
    | true =>
      simp only [if_true,integrateHistory]
      have step := old b
      simp only [prev,used,if_true] at step
      rw [step]
      congr 1; funext cs
      exact sub_row n (kept (use b) n) D (kept_le _ _) (P b) (bound b) cs

end PartitionQuadrature
namespace PartitionBridge
open PartitionQuadrature CornerResidues
theorem shape_subsequences {ι : Type*} [Fintype ι] (n : ℕ) (use : ι → ℕ → Bool) (k : ι → ℕ)
    (ψ : ι → Polynomial ℚ) (g : ι → PowerSeries ℚ) (g1 : ∀ b, PowerSeries.coeff 1 (g b)≠0) :
    ∃ ds : List ℕ, ds.length=n ∧ ∀ b, let j := kept (use b) n
      PowerSeries.coeff (k b) (shapeSeries j (ψ b) (g b) (g1 b)) =
      algebraMap ℚ Axes (j.factorial:ℚ)⁻¹ * subGrid (use b) ds
        (fun cs => evalList cs (PowerSeries.coeff (k b) (markedHistory j 0 (ψ b) 0
          (MvPolynomial.X 0+MvPolynomial.X 1) (unitGenus (g b) (g1 b))))) := by
  let P := fun b => PowerSeries.coeff (k b) (markedHistory (kept (use b) n) 0 (ψ b) 0
    (MvPolynomial.X 0+MvPolynomial.X 1) (unitGenus (g b) (g1 b)))
  obtain ⟨ds,len,h⟩ := subsequence_grid n use P
  exact ⟨ds,len,fun b => by dsimp only; simp only [shapeSeries,shiftedLift,PowerSeries.coeff_mk]; rw [h b]⟩
end PartitionBridge
end

section
namespace PartitionQuadrature
open Finset CornerResidues
variable {C : Type*} [Fintype C] [DecidableEq C]

def colorMask (paint : ℕ → C) (c : C) (j : ℕ) : Bool := decide (paint j=c)

noncomputable def jointRow (paint : ℕ → C) (n D : ℕ) (hist : C → List Axes)
    (F : (C → List Axes) → Axes) : Axes :=
  let c := paint n
  subRow n (kept (colorMask paint c) n) D (hist c) (fun xs => F (Function.update hist c xs))

noncomputable def jointGrid (paint : ℕ → C) : List ℕ → ((C → List Axes) → Axes) → Axes
  | [],F => F (fun _ => [])
  | D::ds,F => jointGrid paint ds (fun hist => jointRow paint ds.length D hist F)

private theorem subRow_product (paint : ℕ → C) (n D : ℕ) (hist : C → List Axes) (F : C → List Axes → Axes) :
    (∏ c, if colorMask paint c n then subRow n (kept (colorMask paint c) n) D (hist c) (F c) else F c (hist c)) =
      jointRow paint n D hist (fun x => ∏ c, F c (x c)) := by
  classical
  let z := paint n
  let K := ∏ c ∈ univ.erase z, F c (hist c)
  have pr (x : List Axes) : (∏ c, F c ((Function.update hist z x) c)) = F z x * K := by
    rw [←mul_prod_erase univ _ (mem_univ z),Function.update_self]
    congr 1
    apply prod_congr rfl; intro c hc
    rw [Function.update_of_ne (ne_of_mem_erase hc)]
  have first : colorMask paint z n=true := by simp [colorMask,z]
  rw [←mul_prod_erase univ _ (mem_univ z),if_pos first]
  have rest : (∏ c ∈ univ.erase z, if colorMask paint c n then
      subRow n (kept (colorMask paint c) n) D (hist c) (F c) else F c (hist c))=K := by
    apply prod_congr rfl; intro c hc
    have diff : paint n ≠ c := (ne_of_mem_erase hc).symm
    simp [colorMask,diff]
  rw [rest]
  change subRow n _ D (hist z) (F z) *K=subRow n _ D (hist z) (fun xs => ∏ c, F c ((Function.update hist z xs) c))
  simp_rw [pr,subRow,sum_mul]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro t _
  ring

/-- Independent one-color integrals multiply to a single ordered growth
calculation where every predecessor test uses equality of colors. -/
theorem joint_product (paint : ℕ → C) (ds : List ℕ) (F : C → List Axes → Axes) :
    (∏ c, subGrid (colorMask paint c) ds (F c)) =
      jointGrid paint ds (fun hist => ∏ c, F c (hist c)) := by
  induction ds generalizing F with
  | nil => rfl
  | cons D ds ih =>
    let M := fun c => colorMask paint c
    let F' := fun c xs => if M c ds.length then subRow ds.length (kept (M c) ds.length) D xs (F c) else F c xs
    have step (c : C) : subGrid (M c) (D::ds) (F c)=subGrid (M c) ds (F' c) := by
      cases yes : M c ds.length <;> simp [subGrid,F',yes]
    change (∏ c, subGrid (M c) (D::ds) (F c))=_
    simp_rw [step]
    rw [ih,jointGrid]
    congr 1; funext hist
    exact subRow_product paint ds.length D hist F

noncomputable def selectedValues (use : ℕ → Bool) : List (ℕ×ℕ) → List Axes
  | [] => []
  | (i,_)::xs => if use xs.length then (i:Axes)::selectedValues use xs else selectedValues use xs

/-- The grid weight is independent of colors. The only color test in this
version of the ordered growth calculation occurs on individual pairs. -/
noncomputable def sampleSum : List ℕ → (List (ℕ×ℕ) → Axes) → Axes
  | [],F => F []
  | D::ds,F => sampleSum ds (fun xs => ∑ i ∈ range (D+1), ∑ t ∈ range (ds.length*D+1),
    algebraMap ℚ Axes (gridWeight D (ds.length*D) i t)*F ((i,t)::xs))

theorem sample_congr (ds : List ℕ) (F H : List (ℕ×ℕ) → Axes)
    (eq : ∀ xs, xs.length=ds.length → F xs=H xs) : sampleSum ds F=sampleSum ds H := by
  induction ds generalizing F H with
  | nil => exact eq [] rfl
  | cons D ds ih =>
    simp only [sampleSum]
    apply ih
    intro xs len
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro t _
    rw [eq _ (by simpa)]

noncomputable def growthOnGrid (paint : ℕ → C) : List ℕ → List (ℕ×ℕ) → Axes
  | D::ds,(_,t)::xs =>
    let mask := colorMask paint (paint ds.length)
    growthOnGrid paint ds xs * ∏ j : Fin (kept mask ds.length),
      sampled D ((selectedValues mask xs)[j.val]?.getD 0) (MvPolynomial.X 1) (MvPolynomial.X 0) (t:Axes)
  | _,_ => 1

omit [Fintype C] in
theorem joint_on_samples (paint : ℕ → C) (ds : List ℕ) (F : (C → List Axes) → Axes) :
    jointGrid paint ds F = sampleSum ds (fun xs =>
      F (fun c => selectedValues (colorMask paint c) xs) * growthOnGrid paint ds xs) := by
  classical
  induction ds generalizing F with
  | nil => simp [jointGrid,sampleSum,selectedValues,growthOnGrid]
  | cons D ds ih =>
    rw [jointGrid,ih,sampleSum]
    apply sample_congr
    intro xs len
    simp only [jointRow,subRow,sum_mul,growthOnGrid]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro t _
    have upd : Function.update (fun c => selectedValues (colorMask paint c) xs) (paint ds.length)
        ((i:Axes)::selectedValues (colorMask paint (paint ds.length)) xs) =
        fun c => selectedValues (colorMask paint c) ((i,t)::xs) := by
      funext c
      by_cases e : c=paint ds.length
      · subst c; simp [selectedValues,colorMask,len]
      · simp [selectedValues,colorMask,len,Function.update_of_ne e,Ne.symm e]
    rw [upd]
    ring

end PartitionQuadrature
end

section
namespace PartitionQuadrature
open Finset CornerResidues
variable {C : Type*} [Fintype C] [DecidableEq C]

noncomputable def sampleFunctional (ds : List ℕ) : (List (ℕ×ℕ) → Axes) →ₗ[Axes] Axes where
  toFun := sampleSum ds
  map_add' F H := by
    induction ds generalizing F H with
    | nil => rfl
    | cons D ds ih =>
      simp only [sampleSum]
      rw [←ih]
      congr 1; funext xs
      simp [mul_add,sum_add_distrib]
  map_smul' a F := by
    induction ds generalizing F with
    | nil => rfl
    | cons D ds ih =>
      simp only [sampleSum]
      rw [←ih]
      congr 1; funext xs
      simp [mul_left_comm,mul_sum]

/-- Recombine every distribution of a fixed coefficient between the independent
colors. The growth weights are scalars, so one common sampling rule suffices. -/
theorem product_on_samples (paint : ℕ → C) (ds : List ℕ) (k : ℕ)
    (S : C → PowerSeries Axes) (F : C → List Axes → PowerSeries Axes)
    (h : ∀ c j, j≤k → PowerSeries.coeff j (S c) =
      subGrid (colorMask paint c) ds (fun xs => PowerSeries.coeff j (F c xs))) :
    PowerSeries.coeff k (∏ c, S c)= sampleSum ds (fun xs =>
      PowerSeries.coeff k (∏ c, F c (selectedValues (colorMask paint c) xs)) * growthOnGrid paint ds xs) := by
  classical
  let T := finsuppAntidiag (univ : Finset C) k
  let part := fun (p : C →₀ ℕ) (xs : List (ℕ×ℕ)) =>
    (∏ c, PowerSeries.coeff (p c) (F c (selectedValues (colorMask paint c) xs))) * growthOnGrid paint ds xs
  have single (p : C →₀ ℕ) (hp : p∈T) :
      (∏ c, PowerSeries.coeff (p c) (S c)) = sampleFunctional ds (part p) := by
    have le (c : C) : p c≤k := (single_le_sum (f:=fun c => p c)
      (fun i (_ : i∈univ) => Nat.zero_le _) (mem_univ c)).trans_eq (mem_finsuppAntidiag.mp hp).1
    calc
      _ = ∏ c, subGrid (colorMask paint c) ds (fun xs => PowerSeries.coeff (p c) (F c xs)) :=
        prod_congr rfl (fun c _ => h c _ (le c))
      _ = _ := (joint_product paint ds _).trans (joint_on_samples paint ds _)
  rw [PowerSeries.coeff_prod]
  change (∑ p ∈ T, _)=_
  rw [sum_congr rfl single,←map_sum]
  change sampleSum ds _=_
  congr 1; funext xs
  rw [PowerSeries.coeff_prod]
  simp [part,T,sum_mul]

end PartitionQuadrature

namespace PartitionBridge
open Finset CornerResidues PartitionQuadrature
noncomputable def observable (ψ : Polynomial ℚ) (h : (PowerSeries ℚ)ˣ) (cs : List Axes) : PowerSeries Axes :=
  marks 0 ψ 0 (MvPolynomial.X 0 + MvPolynomial.X 1) cs *
    (tangentWeight (scaledUnit h) (MvPolynomial.X 1) (MvPolynomial.X 0) cs : (PowerSeries Axes)ˣ)

theorem eval_observable {cs : List Axes} {n : ℕ} (len : cs.length=n) (k : ℕ)
    (ψ : Polynomial ℚ) (h : (PowerSeries ℚ)ˣ) :
    evalList cs (PowerSeries.coeff k (markedHistory n 0 ψ 0 (MvPolynomial.X 0+MvPolynomial.X 1) h)) =
      PowerSeries.coeff k (observable ψ h cs) := by
  rw [←PowerSeries.coeff_map,markedHistory,map_mul,map_marks,map_tangent]
  have get : (List.ofFn (fun j : Fin n => (MvPolynomial.X j.val : HistoryPoly))).map (evalList cs)=cs := by
    subst n
    rw [List.map_ofFn]
    trans List.ofFn cs.get
    · congr 1; funext j
      simp [evalList]
    · exact List.ofFn_get cs
  rw [get]
  simp [observable,evalList]

private theorem sub_congr (use : ℕ → Bool) (ds : List ℕ) (F H : List Axes → Axes)
    (h : ∀ xs, xs.length=kept use ds.length → F xs=H xs) :
    subGrid use ds F=subGrid use ds H := by
  induction ds generalizing F H with
  | nil => exact h [] rfl
  | cons D ds ih =>
    simp only [subGrid]; split_ifs with yes
    · apply ih
      intro xs len
      unfold subRow
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro t _
      rw [h _ (by simp [kept,yes,len])]
    · apply ih; intro xs len; exact h xs (by simpa [kept,yes] using len)

theorem subsequence_moments {ι : Type*} [Fintype ι] (n : ℕ) (use : ι → ℕ → Bool) (k : ι → ℕ)
    (ψ : Polynomial ℚ) (g : PowerSeries ℚ) (g1 : PowerSeries.coeff 1 g≠0) :
    ∃ ds : List ℕ, ds.length=n ∧ ∀ b, let j:=kept (use b) n
      PowerSeries.coeff (k b) (PartitionLog.classMoment (fun s => shapeSeries s ψ g g1) j) =
        subGrid (use b) ds (fun cs => PowerSeries.coeff (k b) (observable ψ (unitGenus g g1) cs)) := by
  obtain ⟨ds,len,checked⟩ := shape_subsequences n use k (fun _ => ψ) (fun _ => g) (fun _ => g1)
  refine ⟨ds,len,?_⟩
  intro b
  let j := kept (use b) n
  have id : PartitionLog.classMoment (fun s => shapeSeries s ψ g g1) j =
      PowerSeries.C (j.factorial:Axes) * shapeSeries j ψ g g1 := by
    by_cases h : j=0
    · rw [h]
      simp [PartitionLog.classMoment,shapeSeries,shiftedLift,integrateHistory,markedHistory,marks,tangentWeight,
        PowerSeries.ext_iff,PowerSeries.coeff_mk]
    · simp [PartitionLog.classMoment,h, map_natCast]
  change PowerSeries.coeff _ (PartitionLog.classMoment _ j)=_
  rw [id,PowerSeries.coeff_C_mul]
  have checked' := checked b
  change PowerSeries.coeff (k b) (shapeSeries j ψ g g1)=_ at checked'
  rw [checked',←mul_assoc,←map_natCast (algebraMap ℚ Axes) j.factorial,←map_mul,mul_inv_cancel₀ (by positivity),map_one,one_mul]
  apply sub_congr
  intro xs hx
  apply eval_observable
  simpa [len] using hx

end PartitionBridge
end

section
namespace PartitionQuadrature
open Finset
theorem kept_count (use : ℕ→Bool) (n : ℕ) :
    kept use n = ∑ i ∈ range n, if use i then 1 else 0 := by
  induction n with
  | zero => simp [kept]
  | succ n ih => rw [kept,sum_range_succ,ih]; cases use n <;> simp

def extendColor {m q : ℕ} (f : Fin (m+1) → Fin q) (i : ℕ) : Fin q :=
  f ⟨i%(m+1),Nat.mod_lt _ (by omega)⟩

theorem class_size {m q : ℕ} (f : Fin (m+1) → Fin q) (c : Fin q) :
    kept (colorMask (extendColor f) c) (m+1)=PartitionLog.occupancy f c := by
  rw [kept_count,PartitionLog.occupancy_apply,card_filter]
  trans ∑ i : Fin (m+1), (if colorMask (extendColor f) c i.val then 1 else 0)
  · exact (Fin.sum_univ_eq_sum_range _ _).symm
  · apply sum_congr rfl; intro i _
    simp [colorMask,extendColor,Nat.mod_eq_of_lt i.isLt]

end PartitionQuadrature
namespace PartitionBridge
open Finset CornerResidues PartitionQuadrature PartitionLog
/-- The actual product of independent partition moments for every coloring is
one integral. All colorings use the same grid at a fixed coefficient and size. -/
theorem site_colored_product (m k : ℕ) (ψ : Polynomial ℚ) (g : PowerSeries ℚ)
    (g1 : PowerSeries.coeff 1 g≠0) :
    ∃ ds : List ℕ, ds.length=m+1 ∧ ∀ (q : Fin (m+2)) (f : Fin (m+1) → Fin q),
      PowerSeries.coeff k (∏ c, classMoment (fun s => shapeSeries s ψ g g1) (occupancy f c))=
      sampleFunctional ds (fun xs =>
        PowerSeries.coeff k (∏ c, observable ψ (unitGenus g g1) (selectedValues (colorMask (extendColor f) c) xs))
        * growthOnGrid (extendColor f) ds xs) := by
  let I := Σ q : Fin (m+2), (Fin (m+1) → Fin q) × Fin q × Fin (k+1)
  let use := fun b : I => colorMask (extendColor b.2.1) b.2.2.1
  obtain ⟨ds,len,h⟩ := subsequence_moments (m+1) use (fun b => b.2.2.2.val) ψ g g1
  refine ⟨ds,len,?_⟩
  intro q f
  apply product_on_samples
  intro c j hj
  have e := h (⟨q,f,c,⟨j,by omega⟩⟩ : I)
  simpa only [use,class_size] using e

end PartitionBridge
end

section
namespace PartitionBridge
open Finset CornerResidues PartitionQuadrature
noncomputable abbrev uAxis : Axes := MvPolynomial.X 1
noncomputable abbrev vAxis : Axes := MvPolynomial.X 0
noncomputable def pointFactor (ψ : Polynomial ℚ) (h : (PowerSeries ℚ)ˣ) (x : Axes) : PowerSeries Axes :=
  scaledRat (x+(vAxis+uAxis)) ψ *
    ((scaledUnit h (-x) * scaledUnit h (x+uAxis+vAxis) * pairWeight (scaledUnit h) uAxis vAxis 0 :
      (PowerSeries Axes)ˣ) : PowerSeries Axes)
noncomputable def genusEdge (h : (PowerSeries ℚ)ˣ) (x y : Axes) : PowerSeries Axes :=
  ((pairWeight (scaledUnit h) uAxis vAxis (y-x) * pairWeight (scaledUnit h) uAxis vAxis (x-y) :
    (PowerSeries Axes)ˣ) : PowerSeries Axes)

theorem observable_cons (ψ : Polynomial ℚ) (h : (PowerSeries ℚ)ˣ) (x : Axes) (xs : List Axes) :
    observable ψ h (x::xs)=pointFactor ψ h x * observable ψ h xs * (xs.map (genusEdge h x)).prod := by
  have edges : (xs.map (genusEdge h x)).prod =
      (((xs.map (fun c => pairWeight (scaledUnit h) uAxis vAxis (c-x))).prod *
        (xs.map (fun c => pairWeight (scaledUnit h) uAxis vAxis (x-c))).prod : (PowerSeries Axes)ˣ) : PowerSeries Axes) := by
    induction xs with
    | nil => simp
    | cons c xs ih =>
      simp only [List.map_cons,List.prod_cons,ih,genusEdge,Units.val_mul]
      ring
  rw [edges]
  simp only [observable,pointFactor,weight_cons,marks,List.map_cons,List.prod_cons,pow_zero,one_mul,Units.val_mul,uAxis,vAxis]
  ring

private theorem quotient_genus (h : (PowerSeries ℚ)ˣ) (z : Axes) :
    ∃ w : PowerSeries Axes, ((pairWeight (scaledUnit h) uAxis vAxis z : (PowerSeries Axes)ˣ) : PowerSeries Axes) =
      1 + PowerSeries.C axisProduct * w := by
  let h' := Units.map (PowerSeries.map (algebraMap ℚ Axes)).toMonoidHom h
  obtain ⟨w,eq⟩ := PartitionTangent.genus_pair (h' : PowerSeries Axes) (h'.isUnit.map _) z uAxis vAxis
  refine ⟨w,?_⟩
  change ((scaledUnit h (z+uAxis) * scaledUnit h (z+vAxis) /
    (scaledUnit h z * scaledUnit h (z+uAxis+vAxis)) : (PowerSeries Axes)ˣ) : PowerSeries Axes) = _
  apply (Units.mul_left_inj (scaledUnit h z * scaledUnit h (z+uAxis+vAxis))).mp
  simp only [←Units.val_mul,div_mul_cancel]
  simpa [axisProduct,mul_comm (uAxis) (vAxis),h',PartitionTangent.genusAt,scaledUnit,scaledRat,mul_comm] using eq

noncomputable def pairFactor (h : (PowerSeries ℚ)ˣ) (D t : ℕ) (x y : Axes) : PowerSeries Axes :=
  genusEdge h x y * PowerSeries.C (sampled D y uAxis vAxis (t:Axes))

theorem pair_residual (h : (PowerSeries ℚ)ˣ) (D t : ℕ) (x y : Axes) :
    ∃ w : PowerSeries Axes, pairFactor h D t x y = 1 + PowerSeries.C axisProduct * w := by
  obtain ⟨a,ha⟩ := quotient_genus h (y-x)
  obtain ⟨b,hb⟩ := quotient_genus h (x-y)
  let c : PowerSeries Axes := PowerSeries.C (growthInteraction D y uAxis vAxis (t:Axes))
  let d : PowerSeries Axes := PowerSeries.C axisProduct
  refine ⟨a+b+c+d*(a*b+a*c+b*c)+d^2*a*b*c,?_⟩
  have uv : uAxis*vAxis=axisProduct := mul_comm _ _
  simp only [pairFactor,genusEdge,Units.val_mul,ha,hb,sampled,local_kernel,uv,map_add,map_one,map_mul]
  dsimp only [d,c]
  ring

def chronological {α : Type*} [Inhabited α] (xs : List α) (i : ℕ) : α :=
  xs.reverse[i]?.getD default

theorem chronological_old {α : Type*} [Inhabited α] (x : α) (xs : List α) {i : ℕ} (hi : i<xs.length) :
    chronological (x::xs) i=chronological xs i := by
  simp [chronological,List.getElem?_append_left,hi]
theorem chronological_new {α : Type*} [Inhabited α] (x : α) (xs : List α) :
    chronological (x::xs) xs.length=x := by
  simp [chronological]

theorem selected_len (mask : ℕ → Bool) (xs : List (ℕ×ℕ)) :
    (selectedValues mask xs).length=kept mask xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x; simp only [selectedValues,List.length_cons,kept]; split <;> simp [ih]

theorem selected_product {M : Type*} [CommMonoid M] (mask : ℕ → Bool) (xs : List (ℕ×ℕ)) (v : Axes → M) :
    ((selectedValues mask xs).map v).prod =
      ∏ i ∈ range xs.length, if mask i then v ((chronological xs i).1:Axes) else 1 := by
  induction xs with
  | nil => simp [selectedValues]
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    rw [List.length_cons,prod_range_succ,chronological_new]
    have same : (∏ i ∈ range xs.length, if mask i then v ((chronological ((a,b)::xs) i).1:Axes) else 1) =
      (selectedValues mask xs |>.map v).prod := by
      rw [ih]
      apply prod_congr rfl; intro i hi; rw [chronological_old _ _ (mem_range.mp hi)]
    rw [same,selectedValues]
    cases mask xs.length <;> simp [mul_comm]

end PartitionBridge
end

section
namespace PartitionBridge
open Finset CornerResidues PartitionQuadrature
def orderedPairs : ℕ → Finset (ℕ×ℕ)
  | 0 => ∅
  | n+1 => orderedPairs n ∪ (range n).image (fun i => (i,n))

theorem mem_ordered {a b n : ℕ} : (a,b)∈orderedPairs n ↔ a<b ∧ b<n := by
  induction n with
  | zero => simp [orderedPairs]
  | succ n ih =>
    simp only [orderedPairs,mem_union,ih,mem_image,mem_range,Prod.mk.injEq]
    grind

noncomputable def atPair (h : (PowerSeries ℚ)ˣ) (ds : List ℕ) (xs : List (ℕ×ℕ)) (e : ℕ×ℕ) :
    PowerSeries Axes := pairFactor h (chronological ds e.2) (chronological xs e.2).2
      ((chronological xs e.2).1:Axes) ((chronological xs e.1).1:Axes)

noncomputable def allVertices (ψ : Polynomial ℚ) (h : (PowerSeries ℚ)ˣ) (xs : List (ℕ×ℕ)) :=
  (xs.map (fun a => pointFactor ψ h (a.1:Axes))).prod

private theorem prod_extra {C M : Type*} [Fintype C] [DecidableEq C] [CommMonoid M]
    (z : C) (v : C → M) (extra : M) :
    (∏ c, if c=z then extra*v c else v c)=extra*∏ c,v c := by
  rw [←mul_prod_erase univ _ (mem_univ z),if_pos rfl,←mul_prod_erase univ v (mem_univ z),mul_assoc]
  congr 1
  congr 1
  exact prod_congr rfl (fun c hc => if_neg (ne_of_mem_erase hc))

private theorem observe_append {C : Type*} [Fintype C] [DecidableEq C] (paint : ℕ → C)
    (ψ : Polynomial ℚ) (h : (PowerSeries ℚ)ˣ) (x : ℕ×ℕ) (xs : List (ℕ×ℕ)) :
    (∏ c, observable ψ h (selectedValues (colorMask paint c) (x::xs))) =
      pointFactor ψ h (x.1:Axes) * (∏ c, observable ψ h (selectedValues (colorMask paint c) xs)) *
        ((selectedValues (colorMask paint (paint xs.length)) xs).map (genusEdge h (x.1:Axes))).prod := by
  let base := fun c => observable ψ h (selectedValues (colorMask paint c) xs)
  let extra := pointFactor ψ h (x.1:Axes) *
    ((selectedValues (colorMask paint (paint xs.length)) xs).map (genusEdge h (x.1:Axes))).prod
  trans ∏ c, if c=paint xs.length then extra*base c else base c
  · apply prod_congr rfl; intro c _
    by_cases e : c=paint xs.length
    · subst c; simp [selectedValues,colorMask,observable_cons,base,extra,mul_right_comm]
    · simp [selectedValues,colorMask,e,Ne.symm e,base]
  · rw [prod_extra]; dsimp [base,extra]; ring

private theorem prod_selected_list {M : Type*} [CommMonoid M] {r : ℕ} (zs : List Axes)
    (len : zs.length=r) (v : Axes → M) :
    (∏ j : Fin r, v (zs[j.val]?.getD 0)) = (zs.map v).prod := by
  subst r
  rw [←List.prod_ofFn]
  have e : List.ofFn (fun j : Fin zs.length => v (zs[j.val]?.getD 0)) = (zs.map v) := by
    calc
      _ = List.ofFn (v ∘ zs.get) := by congr 1; funext j; simp
      _ = _ := by rw [←List.map_ofFn,List.ofFn_get]
  rw [e]

theorem sample_integrand {C : Type*} [Fintype C] [DecidableEq C] (paint : ℕ → C)
    (ψ : Polynomial ℚ) (h : (PowerSeries ℚ)ˣ) (ds : List ℕ) (xs : List (ℕ×ℕ))
    (len : xs.length=ds.length) :
    (∏ c, observable ψ h (selectedValues (colorMask paint c) xs)) * PowerSeries.C (growthOnGrid paint ds xs) =
      allVertices ψ h xs * ∏ e ∈ orderedPairs ds.length,
        if paint e.1=paint e.2 then atPair h ds xs e else 1 := by
  classical
  induction ds generalizing xs with
  | nil => simp_all [selectedValues,observable,marks,tangentWeight,growthOnGrid,allVertices,orderedPairs]
  | cons D ds ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have eql : xs.length=ds.length := by simpa using len
      rw [observe_append,growthOnGrid,map_mul, List.length_cons,orderedPairs]
      let g := fun e : ℕ×ℕ => if paint e.1=paint e.2 then atPair h (D::ds) (x::xs) e else 1
      have dis : Disjoint (orderedPairs ds.length) ((range ds.length).image (fun i => (i,ds.length))) := by
        apply disjoint_left.mpr; rintro ⟨i,j⟩ old new
        obtain ⟨_,_,e⟩ := mem_image.mp new
        have := (mem_ordered.mp old).2
        simp_all
      rw [prod_union dis]
      have old : (∏ e ∈ orderedPairs ds.length, g e)=
          ∏ e ∈ orderedPairs ds.length, if paint e.1=paint e.2 then atPair h ds xs e else 1 := by
        apply prod_congr rfl; rintro ⟨i,j⟩ he
        obtain ⟨ij,jd⟩ := mem_ordered.mp he
        simp only [g,atPair,chronological_old D ds jd,chronological_old x xs (eql ▸ jd),
          chronological_old x xs (eql ▸ ij.trans jd)]
      let mask := colorMask paint (paint ds.length)
      let weight := fun y : Axes => sampled D y uAxis vAxis (x.2:Axes)
      have lenC : (selectedValues mask xs).length=kept mask ds.length := by rw [selected_len,eql]
      have recent : (∏ e ∈ (range ds.length).image (fun i => (i,ds.length)), g e) =
          ((selectedValues mask xs).map (genusEdge h (x.1:Axes))).prod *
            PowerSeries.C ((selectedValues mask xs |>.map weight).prod) := by
        rw [prod_image (fun i _ j _ eq => (Prod.mk.inj eq).1),selected_product,selected_product,map_prod,
          ←prod_mul_distrib]
        rw [eql]
        apply prod_congr rfl; intro i hi
        have hxs : i<xs.length := by rw [eql]; exact mem_range.mp hi
        have newx : chronological (x::xs) ds.length=x := eql ▸ chronological_new x xs
        simp only [g,atPair,chronological_new,newx,chronological_old x xs hxs,mask,colorMask,decide_eq_true_eq,
          pairFactor,weight]
        split_ifs <;> simp_all
      change _=allVertices ψ h (x::xs) * ((∏ e ∈ orderedPairs ds.length,g e) *
        ∏ e ∈ (range ds.length).image (fun i => (i,ds.length)),g e)
      rw [old,recent,show allVertices ψ h (x::xs)=pointFactor ψ h (x.1:Axes)*allVertices ψ h xs from rfl,eql]
      have prodeq := prod_selected_list _ lenC weight
      change (∏ j : Fin (kept mask ds.length), weight ((selectedValues mask xs)[j.val]?.getD 0))=_ at prodeq
      rw [prodeq]
      change _ * _ = (pointFactor ψ h (x.1:Axes)*allVertices ψ h xs) *
        ((∏ e ∈ orderedPairs ds.length, if paint e.1=paint e.2 then atPair h ds xs e else 1) *
           (((selectedValues mask xs).map (genusEdge h (x.1:Axes))).prod * PowerSeries.C ((selectedValues mask xs).map weight).prod))
      let A := allVertices ψ h xs
      let B := ∏ e ∈ orderedPairs ds.length, if paint e.1=paint e.2 then atPair h ds xs e else 1
      let V := pointFactor ψ h (x.1:Axes)
      let Z := ((selectedValues mask xs).map (genusEdge h (x.1:Axes))).prod
      let K := PowerSeries.C ((selectedValues mask xs).map weight).prod
      change _ = (V*A)*(B*(Z*K))
      rw [show (V*A)*(B*(Z*K))=V*(A*B)*Z*K by ring,show A*B=_ from (ih xs eql).symm]
      change ((V*_) * Z)*(_*K) = _
      ring

end PartitionBridge
end

section
open scoped Classical
namespace PartitionLog
open Finset SimpleGraph
variable {B V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C]
noncomputable def supportGraph (t : Finset B) (a b : B → V) : SimpleGraph V :=
  fromEdgeSet ↑(t.image (fun e => s(a e,b e)))

theorem support_count (t : Finset B) (a b : B → V) :
    Nat.card (supportGraph t a b).edgeSet ≤ t.card := by
  classical
  let T := t.image (fun e => s(a e,b e))
  have sub : (supportGraph t a b).edgeSet ⊆ (T:Set (Sym2 V)) := by
    rw [supportGraph,edgeSet_fromEdgeSet]; exact Set.sdiff_subset
  calc
    _ ≤ Nat.card (T:Set (Sym2 V)) := Nat.card_le_card_of_injective _ (Set.inclusion_injective sub)
    _ = T.card := by simp
    _ ≤ t.card := card_image_le

omit [Fintype V] [DecidableEq C] in
theorem support_compatible (t : Finset B) (a b : B → V) (f : V → C) :
    (∀ e∈t, f (a e)=f (b e)) ↔ ∀ x y, (supportGraph t a b).Adj x y → f x=f y := by
  classical
  constructor
  · intro H x y adj
    obtain ⟨e,he,ep⟩ := mem_image.mp adj.1
    have mapped := congrArg (Sym2.map f) ep
    have diag : (s(f (a e), f (b e))).IsDiag := Sym2.mk_isDiag_iff.mpr (H e he)
    rw [show s(f (a e),f (b e))=s(f x,f y) from mapped] at diag
    exact Sym2.mk_isDiag_iff.mp diag
  · intro H e he
    by_cases same : a e=b e
    · rw [same]
    · exact H _ _ ⟨mem_image.mpr ⟨e,he,rfl⟩,same⟩

/-- Parallel indexed interactions and repeated endpoint pairs are allowed.
After the edge subset is chosen, its stripped weight stays independent of colors. -/
theorem signed_dvd_of_indexed_edges {R : Type*} [CommRing R] [Algebra ℚ R] [IsDomain R] [CharZero R]
    (m : ℕ) (S : ℕ → R) (E : Finset B) (a b : B → Fin (m+1)) (d : R) (w : Finset B → R)
    (hyp : ∀ (q : Fin (m+2)) (f : Fin (m+1) → Fin q),
      (∏ c, classMoment S (occupancy f c)) =
        ∑ t ∈ E.powerset, if (∀ e∈t,f (a e)=f (b e)) then d^t.card*w t else 0) :
    d^m ∣ signedSum (m+1) S := by
  classical
  let G := fun t : Finset B => supportGraph t a b
  apply signed_dvd_of_class_expansion m S E.powerset G d (fun t => d^(t.card-Nat.card (G t).edgeSet)*w t)
  intro q f
  rw [hyp q f]
  apply sum_congr rfl; intro t _
  by_cases yes : ∀ e∈t,f (a e)=f (b e)
  · rw [if_pos yes,if_pos ((support_compatible t a b f).mp yes),←mul_assoc,←pow_add]
    rw [Nat.add_sub_of_le (support_count t a b)]
  · rw [if_neg yes,if_neg (fun h => yes ((support_compatible t a b f).mpr h))]

/-- Algebraic subset expansion evaluated at one fixed assignment of grid samples. -/
theorem index_product {R : Type*} [CommRing R] (E : Finset B) (active : B → Prop) [DecidablePred active]
    (d v : R) (r : B → R) :
    v*(∏ e ∈ E, if active e then 1+d*r e else 1) =
    ∑ t ∈ E.powerset, if (∀ e∈t, active e) then d^t.card*(v*∏ e ∈ t, r e) else 0 := by
  classical
  have rewrite_one (e : B) : (if active e then 1+d*r e else 1)=
      (if active e then d*r e else 0)+1 := by split_ifs <;> simp [add_comm]
  simp_rw [rewrite_one]
  rw [prod_add,mul_sum]
  apply sum_congr rfl; intro t _
  simp only [prod_const_one,mul_one]
  by_cases h : ∀ e∈t, active e
  · rw [if_pos h]
    have eq : (∏ e ∈ t, if active e then d*r e else 0)=∏ e∈t,d*r e :=
      prod_congr rfl (fun e he => if_pos (h e he))
    rw [eq,prod_mul_distrib,prod_const]
    ring
  · rw [if_neg h]
    push Not at h; obtain ⟨e,he,hn⟩ := h
    rw [prod_eq_zero he (if_neg hn),mul_zero]

end PartitionLog
end

section
open scoped Classical
namespace PartitionBridge
open Finset PartitionQuadrature PartitionLog CornerResidues
private theorem sampled_sum {B : Type*} (E : Finset B) (ds : List ℕ) (d : Axes)
    (cond : Finset B → Prop) [DecidablePred cond] (F : Finset B → List (ℕ×ℕ) → Axes) :
    sampleFunctional ds (fun xs => ∑ t∈E.powerset, if cond t then d^t.card * F t xs else 0) =
      ∑ t∈E.powerset, if cond t then d^t.card * sampleFunctional ds (F t) else 0 := by
  classical
  let A := fun t : Finset B => if cond t then (d^t.card) • F t else 0
  have h : (fun xs => ∑ t∈E.powerset, if cond t then d^t.card * F t xs else 0)=
      ∑ t∈E.powerset, A t := by
    funext xs
    rw [Finset.sum_apply]
    apply sum_congr rfl; intro t _
    by_cases ok : cond t <;> simp [A,ok]
  rw [h,map_sum]
  apply sum_congr rfl; intro t _
  by_cases ok : cond t <;> simp [A,ok]

set_option maxHeartbeats 1000000 in
/-- The logarithmic partition sum at every positive size has all its required
joint-axis factors. Each unnormalized graph weight contributes one factor per edge. -/
theorem all_connected_factors : SharedBound := by
  classical
  let _ : CharZero (PowerSeries Axes) := charZero_of_injective_algebraMap (algebraMap ℚ (PowerSeries Axes)).injective
  intro m ψ g g0 g1
  let h := unitGenus g g1
  let E := orderedPairs (m+1)
  let index := fun j : ℕ => (⟨j%(m+1),Nat.mod_lt _ (by omega)⟩ : Fin (m+1))
  let a := fun e : ℕ×ℕ => index e.1
  let b := fun e : ℕ×ℕ => index e.2
  choose ds len model using fun k => site_colored_product m k ψ g g1
  have strip (k : ℕ) (xs : List (ℕ×ℕ)) (e : ℕ×ℕ) : ∃ w : PowerSeries Axes,
      atPair h (ds k) xs e=1+PowerSeries.C axisProduct*w := pair_residual _ _ _ _ _
  choose r hr using strip
  let w := fun t : Finset (ℕ×ℕ) => PowerSeries.mk fun k =>
    sampleFunctional (ds k) (fun xs => PowerSeries.coeff k (allVertices ψ h xs * ∏ e∈t,r k xs e))
  rw [connected_partition_sum,map_pow]
  apply signed_dvd_of_indexed_edges m _ E a b (PowerSeries.C axisProduct) w
  intro q f
  apply PowerSeries.ext
  intro k
  rw [model k q f]
  let cond := fun t : Finset (ℕ×ℕ) => ∀ e∈t, f (a e)=f (b e)
  let F := fun t : Finset (ℕ×ℕ) => fun xs : List (ℕ×ℕ) =>
    PowerSeries.coeff k (allVertices ψ h xs * ∏ e∈t,r k xs e)
  trans sampleFunctional (ds k) (fun xs => ∑ t∈E.powerset, if cond t then axisProduct^t.card * F t xs else 0)
  · apply sample_congr
    intro xs same
    rw [←PowerSeries.coeff_mul_C]
    change PowerSeries.coeff k ((∏ c, observable ψ h (selectedValues (colorMask (extendColor f) c) xs)) *
        PowerSeries.C (growthOnGrid (extendColor f) (ds k) xs))=_
    rw [sample_integrand _ _ _ _ _ same,len k]
    change PowerSeries.coeff k (allVertices ψ h xs *
      ∏ e∈E, if f (a e)=f (b e) then atPair h (ds k) xs e else 1)=_
    simp_rw [hr k xs]
    refine (congrArg (PowerSeries.coeff k) (index_product E (fun e => f (a e)=f (b e)) (PowerSeries.C axisProduct) (allVertices ψ h xs) (r k xs))).trans ?_
    rw [map_sum]
    apply sum_congr rfl; intro t _
    by_cases ht : cond t
    · rw [if_pos ht,if_pos ht,←map_pow,PowerSeries.coeff_C_mul]
    · rw [if_neg ht,if_neg ht,map_zero]
  · refine (sampled_sum E (ds k) axisProduct cond F).trans ?_
    rw [map_sum]
    apply sum_congr rfl; intro t _
    by_cases ht : cond t
    · rw [if_pos ht,if_pos ht,←map_pow,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]
    · rw [if_neg ht,if_neg ht,map_zero]

theorem both_originals :
    (CompanionPartitionFormula.Claim) ∧ (type_of% @OMA.S_mo_375271.main) :=
  shared_iff.mp all_connected_factors

end PartitionBridge
end

theorem OMA.solution : type_of% @OMA.S_mo_375271.main := PartitionBridge.both_originals.2
