import OMAStatements.S_mo_163235
import Mathlib

/-!
# A staircase formula for the power series of MO 163235

Source: https://mathoverflow.net/questions/163235
Statistic: https://mathoverflow.net/questions/132338
Credit: @grp06

For every N, the exponential coefficient C_N is the generating polynomial
of diagrams inside the N-staircase, with the given partition statistic as
weight and the number of missing boxes as degree. Differentiating the
reciprocal gives a binary recurrence. For the diagram recurrence, cut at
the first row touching the outer diagonal. The rectangle at the cut leaves
two strictly smaller staircase diagrams. The first diagonal contact also
selects the first maximizer in the definition of the partition statistic.
The coefficient at the specified degree selects exactly the partitions of n.
-/

namespace StaircaseSum
open Finset PowerSeries
abbrev R := Polynomial ℚ
abbrev PS := PowerSeries R
noncomputable def eg (g : PS) (n : ℕ) : R := (n.factorial : R) * coeff n g

theorem binary_rec (g : PS) (h0 : constantCoeff g = 1)
    (hg : derivative R g = g^2 * rescale Polynomial.X g) (n : ℕ) :
    eg g (n+1) = ∑ a : Fin (n+1), ((n+1).choose (a.val+1) : R) * Polynomial.X^a.val * eg g a.val * eg g (n-a.val) := by
  let v := invOfUnit g 1
  let q := rescale Polynomial.X g
  let J : PS := 1-v
  have hv : g*v = 1 := mul_invOfUnit g 1 (by simpa using h0)
  have hd := congrArg (fun y => derivative R y) hv
  simp only [Derivation.leibniz,smul_eq_mul,derivative_one,hg] at hd
  change g * derivative R v + v * (g ^ 2 * q) = 0 at hd
  have hvd : derivative R v = -q := by
    calc derivative R v = (g*v) * derivative R v := by rw [hv,one_mul]
         _ = v*(g * derivative R v + v * (g^2*q)) - (g*v)^2 * q := by ring
         _ = -q := by rw [hd,hv]; ring
  have jd : derivative R J = q := by simp [J,derivative_one,hvd]
  have j0 : coeff 0 J = 0 := by simp [J,v,coeff_zero_eq_constantCoeff_apply,constantCoeff_invOfUnit]
  have jc (i : ℕ) : coeff (i+1) J * ((i : R)+1) = Polynomial.X^i * coeff i g := by
    have e := congrArg (coeff i) jd
    simpa [q, coeff_derivative] using e
  have jg : J*g = g-1 := by dsimp [J]; rw [sub_mul,one_mul,mul_comm v g,hv]
  have convolution := congrArg (coeff (n+1)) jg
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ'] at convolution
  simp only [j0,zero_mul,add_zero,map_sub,coeff_one,Nat.succ_ne_zero,if_false,sub_zero,Nat.add_sub_add_right] at convolution
  unfold eg
  rw [← convolution,Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl; intro i _
  let a := i.val
  have ha := i.isLt
  change ((n+1).factorial : R) * (coeff (a+1) J * coeff (n-a) g) = ((n+1).choose (a+1) : R) * Polynomial.X^a * ((a.factorial : R) * coeff a g) * (((n-a).factorial : R) * coeff (n-a) g)
  have le : a ≤ n := Nat.le_of_lt_succ ha
  have hn : ((n+1).choose (a+1) : R) * ((a+1).factorial : R) * ((n-a).factorial : R) = ((n+1).factorial : R) := by
    exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ le))
  rw [←hn,Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  linear_combination ((n+1).choose (a+1) : R) * (a.factorial : R) * ((n-a).factorial : R) * (coeff (n-a) g) * jc a

end StaircaseSum

namespace StaircaseSum

/-- Rows are padded by zero, with the last compulsory zero on the diagonal. -/
structure Shape (N : ℕ) where
  row : ℕ → ℕ
  down : Antitone row
  bound : ∀ i, row i ≤ N - (i+1)

namespace Shape

theorem extRows {N} {d e : Shape N} (h : ∀ i, d.row i = e.row i) : d = e := by
  cases d; cases e; congr; exact funext h
variable {n : ℕ}

theorem outside (d : Shape n) {i} (hi : n ≤ i) : d.row i = 0 := by have := d.bound i; omega

instance (n : ℕ) : Finite (Shape n) := by
  let f (d : Shape n) (i : Fin n) : Fin (n+1) := ⟨d.row i,by have := d.bound i; omega⟩
  apply Finite.of_injective f
  intro d e h; apply Shape.extRows; intro i
  by_cases hi : i < n
  · exact congrArg Fin.val (congrFun h ⟨i,hi⟩)
  · rw [d.outside (by omega),e.outside (by omega)]

noncomputable instance (n : ℕ) : Fintype (Shape n) := Fintype.ofFinite _

/-- The first outer-diagonal contact, including the final zero row. -/
theorem touch_exists (d : Shape (n+1)) : ∃ i, i ≤ n ∧ d.row i + i = n := by
  refine ⟨n,le_rfl,?_⟩; have := d.bound n; omega

noncomputable def touch (d : Shape (n+1)) : ℕ := Nat.find d.touch_exists

theorem touch_spec (d : Shape (n+1)) : d.touch ≤ n ∧ d.row d.touch + d.touch = n := Nat.find_spec d.touch_exists

theorem before_touch (d : Shape (n+1)) {i} (hi : i < d.touch) : d.row i + i < n := by
  have not := Nat.find_min d.touch_exists hi; have hb := d.bound i; have := d.touch_spec; omega

abbrev Choice (n : ℕ) := (a : Fin (n+1)) × (Shape a.val × Shape (n-a.val))

def stitch (a b : ℕ) (A B : ℕ → ℕ) (i : ℕ) := if i < a then A i + b else if i = a then b else B (i-a-1)

def join (s : Choice n) : Shape (n+1) :=
  let a := s.1.val; let b := n - a; let A := s.2.1; let B := s.2.2
  { row := stitch a b A.row B.row
    down := by
      intro i j hij
      have ha := s.1.isLt; have hb := B.bound (j-a-1); have hi := A.down hij
      have hr := B.down (show i-a-1 ≤ j-a-1 by omega)
      dsimp only [stitch]; split_ifs <;> omega
    bound := by
      intro i; have ha := s.1.isLt; have hl := A.bound i; have hr := B.bound (i-a-1)
      dsimp only [stitch]; split_ifs <;> dsimp [a,b,A,B] at * <;> omega }

theorem touch_join (s : Choice n) : (join s).touch = s.1.val := by
  obtain ⟨le,eq⟩ := (join s).touch_spec
  have atp : (join s).row s.1.val + s.1.val = n := by
    simp [join,stitch]; omega
  have upper : (join s).touch ≤ s.1.val := Nat.find_min' (join s).touch_exists ⟨by omega, atp⟩
  by_contra! ne
  have hl := s.2.1.bound (join s).touch
  change stitch _ _ _ _ _ + _ = _ at eq
  rw [stitch,if_pos (show (join s).touch < s.1.val by omega)] at eq
  omega

private theorem join_injective (n : ℕ) : Function.Injective (@join n) := by
  rintro ⟨a,A,B⟩ ⟨a',A',B'⟩ h
  have e := congrArg touch h; simp only [touch_join] at e
  have ea : a = a' := Fin.ext e; subst a'
  have vals (i) := congrArg (fun d : Shape (n+1) => d.row i) h
  have hA : A = A' := by
    apply Shape.extRows; intro i; by_cases hi : i < a.val
    · simpa [join,stitch,hi] using vals i
    · rw [A.outside (by omega),A'.outside (by omega)]
  have hB : B = B' := by
    apply Shape.extRows; intro i; simpa [join,stitch, show ¬ a.val + 1 + i < a.val by omega, show a.val + 1 + i ≠ a.val by omega,show a.val+1+i-a.val-1=i by omega] using vals (a.val+1+i)
  subst A'; subst B'; rfl

private theorem join_surjective (n : ℕ) : Function.Surjective (@join n) := by
  intro d
  let a : Fin (n+1) := ⟨d.touch,by have := d.touch_spec; omega⟩
  let b := n - a.val
  have pivot : d.row a.val = b := by have := d.touch_spec; dsimp [a,b]; omega
  let A : Shape a.val := {
    row := fun i => if i < a.val then d.row i - b else 0
    down := by intro i j ij; have := d.down ij; dsimp only; split_ifs <;> omega
    bound := by
      intro i; split_ifs with hi
      · have hh := d.before_touch hi; have ha := a.isLt; dsimp [a,b] at *; omega
      · omega }
  let B : Shape b := {
    row := fun i => d.row (a.val+1+i)
    down := fun i j ij => d.down (by omega)
    bound := by intro i; have := d.bound (a.val+1+i); dsimp [b]; omega }
  refine ⟨⟨a,A,B⟩,?_⟩; apply Shape.extRows; intro i
  change stitch a.val b A.row B.row i = d.row i
  by_cases hi : i < a.val
  · have ge := d.down (Nat.le_of_lt hi); simp [stitch, A, hi, Nat.sub_add_cancel (show b ≤ d.row i by omega)]
  · by_cases eq : i = a.val
    · simpa [stitch,hi,eq] using pivot.symm
    · simp [stitch,hi,eq,B,show a.val+1+(i-a.val-1)=i by omega]

noncomputable def decomposition (n : ℕ) : Choice n ≃ Shape (n+1) := Equiv.ofBijective join ⟨join_injective n,join_surjective n⟩

def rows (d : Shape n) : List ℕ := (List.range n).map d.row
@[simp] theorem rows_length (d : Shape n) : d.rows.length = n := by simp [rows]
@[simp] theorem rows_get (d : Shape n) (i) (hi : i < d.rows.length) : d.rows[i] = d.row i := by simp [rows]

theorem rows_sorted (d : Shape n) : d.rows.Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simpa using d.down hij.le

private theorem get_cons_pos (x : ℕ) (l : List ℕ) (i : ℕ) (hp : 0 < i) (hi : i < (x::l).length) :
    (x::l)[i] = l[i-1]'(by simp at hi; omega) := by cases i with | zero => omega | succ i => rfl

theorem rows_join (a : Fin (n+1)) (A : Shape a.val) (B : Shape (n-a.val)) :
    (join ⟨a,A,B⟩).rows = A.rows.map (·+(n-a.val)) ++ (n-a.val) :: B.rows := by
  apply List.ext_getElem
  · simp; omega
  intro i hi hj; rw [rows_get]
  change stitch a.val (n-a.val) A.row B.row i = _
  by_cases h : i < a.val
  · rw [List.getElem_append_left (by simpa using h)]; simp [stitch,h]
  · rw [List.getElem_append_right (by simp; omega)]; by_cases eq : i = a.val
    · simp [stitch,h,eq]
    · simp only [stitch,if_neg h,if_neg eq,List.length_map, rows_length]
      rw [get_cons_pos _ _ _ (by omega), rows_get]


end Shape
end StaircaseSum

namespace StaircaseSum
open OMA.S_mo_163235

def clean (l : List ℕ) := l.filter (· ≠ 0)

@[simp] theorem clean_nil : clean [] = [] := rfl
@[simp] theorem clean_append (l r : List ℕ) : clean (l++r) = clean l ++ clean r := List.filter_append ..
@[simp] theorem clean_sum (l : List ℕ) : (clean l).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases eq : x=0 <;> simp [clean,eq] at * <;> omega

theorem clean_pos (l : List ℕ) : ∀ x ∈ clean l, 0 < x := by simp [clean]; omega

theorem clean_padding (l : List ℕ) (s : l.Pairwise (· ≥ ·)) :
    l = clean l ++ List.replicate (l.length - (clean l).length) 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp s
    by_cases he : x=0
    · subst x
      have allzero : ∀ y ∈ l, y = 0 := by intro y hy; have := hx y hy; omega
      have hl : clean l = [] := List.filter_eq_nil_iff.mpr (by simpa using allzero)
      have c : clean (0::l) = clean l := by simp [clean]
      rw [c,hl]; simp only [List.length_nil,Nat.sub_zero,List.nil_append,List.length_cons,List.replicate_succ]
      exact congrArg (List.cons 0) ((List.eq_replicate_iff.mpr ⟨rfl,allzero⟩))
    · have c : clean (x::l) = x::clean l := by simp [clean,he]
      rw [c]; simpa using congrArg (List.cons x) (ih hs)

@[simp] theorem stat_nil (k : ℕ) : partitionStatistic k [] = 1 := by cases k <;> rfl

theorem sub_sum_le (w : ℕ) (l : List ℕ) : (l.map (·-w)).sum ≤ l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.sum_cons]; omega

/-- Once there is at least one unit of fuel per box the statistic is independent of the fuel. -/
theorem stat_stable (k t : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, 0 < x) (hk : l.sum ≤ k) (ht : l.sum ≤ t) :
    partitionStatistic k l = partitionStatistic t l := by
  induction k generalizing t l with
  | zero => rcases l with _|⟨x,l⟩ <;> simp_all [List.sum_cons]
  | succ k ih =>
    cases t with
    | zero => rcases l with _|⟨x,l⟩ <;> simp_all [List.sum_cons]
    | succ t =>
      rcases l with _|⟨x,l⟩
      · simp
      have px := hl x (by simp)
      cases e : (x::l).zipIdx.argmax (fun (w,i) => w+i) with
      | none => simp only [partitionStatistic,e]
      | some p =>
        obtain ⟨w,i⟩ := p
        have pm := List.argmax_mem (show (w,i) ∈ (x::l).zipIdx.argmax (fun (w,i) => w+i) from e)
        have wm : w ∈ x::l := by
          obtain ⟨j,hj,hq⟩ := List.getElem_of_mem pm
          rw [List.getElem_zipIdx] at hq
          have hjl : j < (x::l).length := by simpa only [List.length_zipIdx] using hj
          have eq : (x::l)[j] = w := congrArg Prod.fst hq
          rw [←eq]; exact List.getElem_mem _
        have pw := hl w wm
        have ld : (l.drop i).sum ≤ l.sum := (List.drop_sublist ..).sum_le_sum (by simp)
        have sd : (clean ((x::l).map (·-w))).sum < (x::l).sum := by
          rw [clean_sum]; simp only [List.map_cons,List.sum_cons]; have := sub_sum_le w l; omega
        have dl : ∀ z ∈ l.drop i, 0 < z := fun z hz => hl z (List.mem_cons_of_mem _ (List.mem_of_mem_drop hz))
        have e1 := ih t (l.drop i) dl (by simp at hk; omega) (by simp at ht; omega)
        have e2 := ih t _ (clean_pos ((x::l).map (·-w))) (by omega) (by omega)
        simp only [partitionStatistic,e,List.drop_succ_cons,clean] at e1 e2 ⊢
        rw [e1,e2]

/-- A singled-out first occurrence of a maximum is the list argmax. -/
theorem argmax_at {α : Type*} (f : α → ℕ) (l r : List α) (p : α)
    (hl : ∀ x ∈ l, f x < f p) (hr : ∀ x ∈ r, f x ≤ f p) : (l ++ p::r).argmax f = some p := by
  induction l with
  | nil =>
    simp only [List.nil_append,List.argmax_cons]
    cases h : r.argmax f with
    | none => rfl
    | some x => simp [not_lt_of_ge (hr x (List.argmax_mem h))]
  | cons a l ih =>
    rw [List.cons_append,List.argmax_cons,ih (fun x hx => hl x (by simp [hx]))]
    simp [hl a (by simp)]

end StaircaseSum

namespace StaircaseSum.Shape
open OMA.S_mo_163235
variable {n : ℕ}

def parts (d : Shape n) := clean d.rows
def mass (d : Shape n) := d.parts.sum
def weight (d : Shape n) := partitionStatistic d.mass d.parts

theorem parts_length (d : Shape n) : d.parts.length ≤ n := by
  simpa only [parts,clean,rows_length] using (List.filter_sublist (p := fun x : ℕ => decide (x ≠ 0)) (l := d.rows)).length_le

theorem parts_get (d : Shape n) (i : ℕ) (hi : i < d.parts.length) : d.parts[i] = d.row i := by
  have he := congrArg (fun l : List ℕ => l[i]?) (clean_padding _ d.rows_sorted)
  have le := d.parts_length
  change d.rows[i]? = (d.parts ++ _)[i]? at he
  rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (by simp; omega),rows_get] at he
  exact Option.some.inj he.symm

theorem parts_bound (d : Shape n) {x} (hx : x ∈ d.parts) : x ≤ n := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx; rw [parts_get]; have := d.bound i; omega

@[simp] theorem mass_rows (d : Shape n) : d.mass = d.rows.sum := clean_sum _

theorem sum_add_body (l : List ℕ) (b : ℕ) : (l.map (·+b)).sum = l.sum + l.length*b := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,Nat.add_mul]; omega

theorem mass_join (a : Fin (n+1)) (A : Shape a.val) (B : Shape (n-a.val)) :
    (join ⟨a,A,B⟩).mass = A.mass + B.mass + (a.val+1)*(n-a.val) := by
  simp only [mass_rows,rows_join,List.sum_append,List.sum_cons,sum_add_body,rows_length]; ring

theorem zero_parts (d : Shape 0) : d.parts = [] := List.length_eq_zero_iff.mp (by have := d.parts_length; omega)
theorem zero_weight (d : Shape 0) : d.weight = 1 := by simp [weight,zero_parts]

theorem parts_join_pos (a : Fin (n+1)) (A : Shape a.val) (B : Shape (n-a.val)) (hb : 0<n-a.val) :
    (join ⟨a,A,B⟩).parts = A.rows.map (·+(n-a.val)) ++ (n-a.val)::B.parts := by
  rw [parts,rows_join,clean_append]
  have he : clean (A.rows.map (·+(n-a.val))) = A.rows.map (·+(n-a.val)) := by
    apply List.filter_eq_self.mpr; simp; omega
  rw [he]; simp [clean,parts, Nat.ne_of_gt hb]

theorem parts_join_zero (a : Fin (n+1)) (A : Shape a.val) (B : Shape (n-a.val)) (hb : n-a.val=0) :
    (join ⟨a,A,B⟩).parts = A.parts := by
  have bz : B.rows = [] := List.length_eq_zero_iff.mp (by rw [rows_length,hb])
  simp [parts,rows_join,bz,hb,clean]

private theorem after_sub (xs : List ℕ) (b) (h : ∀ x ∈ xs, x ≤ b) : clean (xs.map (·-b)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx; obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  simp [Nat.sub_eq_zero_of_le (h y hy)]

private theorem contact_arg (a : Fin (n+1)) (A : Shape a.val) (B : Shape (n-a.val)) (hb : 0<n-a.val) :
    ((join ⟨a,A,B⟩).parts.zipIdx).argmax (fun p => p.1+p.2) = some (n-a.val,a.val) := by
  rw [parts_join_pos _ _ _ hb, List.zipIdx_append,List.zipIdx_cons]
  simp only [List.length_map,rows_length,Nat.zero_add]
  apply argmax_at
  · intro p hp; obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zipIdx]; simp only [List.getElem_map,rows_get,Nat.zero_add]
    have hn : j < a.val := by simpa using hj
    have hh := A.bound j; omega
  · intro p hp; obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
    rw [List.getElem_zipIdx]; simp only [parts_get]
    have hj' : j < B.parts.length := by simpa using hj
    have bound := B.bound j; have := B.parts_length; omega

theorem weight_join (a : Fin (n+1)) (A : Shape a.val) (B : Shape (n-a.val)) :
    (join ⟨a,A,B⟩).weight = (n+1).choose (a.val+1) * A.weight * B.weight := by
  by_cases z : n-a.val=0
  · have pp := parts_join_zero a A B z
    have vz {j} (D : Shape j) (zj : j=0) : D.weight=1 := by subst j; exact zero_weight _
    have wz := vz B z
    have e : a.val=n := by omega
    rw [wz,mul_one]; rw [show (n+1).choose (a.val+1)=1 by simp [e], one_mul]
    simp only [weight,mass,pp]
  · have hb : 0<n-a.val := by omega
    let d := join ⟨a,A,B⟩
    have pp := parts_join_pos a A B hb
    have ar := contact_arg a A B hb
    have mm := mass_join a A B
    have hmul : 0 < (a.val+1)*(n-a.val) := Nat.mul_pos (by omega) hb
    have low : ∀ x ∈ B.parts, x ≤ n-a.val := fun x hx => B.parts_bound hx
    have dl : d.parts.drop (a.val+1) = B.parts := by
      change (join _).parts.drop _ = _; rw [pp, List.drop_append, List.drop_eq_nil_of_le (by simp)]
      simp
    have dr : clean (d.parts.map (·-(n-a.val))) = A.parts := by
      change clean ((join _).parts.map _) = _; rw [pp,List.map_append,clean_append]
      have tail : clean (((n-a.val)::B.parts).map (·-(n-a.val))) = [] := after_sub _ _ (by simpa using low)
      rw [tail,List.append_nil]; simp [parts,List.map_map,Function.comp_def]
    change partitionStatistic d.mass d.parts = _
    generalize kEq : d.mass = k; cases k with
    | zero => change (join _).mass = 0 at kEq; omega
    | succ k =>
      have ak : A.mass ≤ k := by change (join _).mass = k+1 at kEq; omega
      have bk : B.mass ≤ k := by change (join _).mass = k+1 at kEq; omega
      have bw := stat_stable k B.mass B.parts (clean_pos _) bk le_rfl
      have aw := stat_stable k A.mass A.parts (clean_pos _) ak le_rfl
      change (d.parts.zipIdx.argmax (fun p => p.1+p.2)) = some _ at ar
      simp only [partitionStatistic, ar]
      change (a.val+1+(n-a.val)).choose (a.val+1) * partitionStatistic k (d.parts.drop _) * partitionStatistic k (clean _) = _
      rw [dl,dr,bw,aw,show a.val+1+(n-a.val)=n+1 by omega]; simp only [weight]; ring

end StaircaseSum.Shape

namespace StaircaseSum
open Finset PowerSeries OMA.S_mo_163235 Shape

theorem triangle_join (a b : ℕ) : (a+1+b).choose 2 = a.choose 2 + b.choose 2 + (a+1)*b + a := by
  induction b with
  | zero => simp [Nat.choose_succ_succ,Nat.add_comm]
  | succ b ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_succ_succ b,ih]; simp; ring

theorem tri_split {n} (a : Fin (n+1)) :
    (n+1).choose 2 = a.val.choose 2 + (n-a.val).choose 2 + (a.val+1)*(n-a.val) + a.val := by
  convert triangle_join a.val (n-a.val) using 2 <;> omega

theorem mass_le (n : ℕ) (d : Shape n) : d.mass ≤ n.choose 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [Shape.mass,zero_parts]
    | succ n =>
      obtain ⟨⟨a,A,B⟩,rfl⟩ := (decomposition n).surjective d
      change (join ⟨a,A,B⟩).mass ≤ _
      rw [mass_join,tri_split a]
      have := ih _ a.isLt A; have := ih (n-a.val) (by omega) B; omega

noncomputable def term {n : ℕ} (d : Shape n) : R := (d.weight : R) * Polynomial.X^(n.choose 2-d.mass)
noncomputable def table (n : ℕ) : R := ∑ d : Shape n, term d

theorem term_join {n} (a : Fin (n+1)) (A : Shape a.val) (B : Shape (n-a.val)) :
    term (join ⟨a,A,B⟩) = ((n+1).choose (a.val+1) : R) * Polynomial.X^a.val * term A * term B := by
  unfold term; rw [weight_join,mass_join]; push_cast
  have deg : (n+1).choose 2 - (A.mass+B.mass+(a.val+1)*(n-a.val)) = a.val + (a.val.choose 2-A.mass) + ((n-a.val).choose 2-B.mass) := by
    have := mass_le _ A; have := mass_le _ B; rw [tri_split a]; omega
  rw [deg,pow_add,pow_add]; ring

theorem table_rec (n : ℕ) :
    table (n+1) = ∑ a : Fin (n+1), ((n+1).choose (a.val+1) : R) * Polynomial.X^a.val * table a.val * table (n-a.val) := by
  unfold table; rw [← (decomposition n).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]
  change (∑ A : Shape a.val, ∑ B : Shape (n-a.val), term (join ⟨a,A,B⟩)) = _
  simp_rw [term_join, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

theorem table_zero : table 0 = 1 := by
  let z : Shape 0 := ⟨fun _ => 0, fun _ _ _ => le_rfl,fun _ => Nat.zero_le _⟩
  have unique (y : Shape 0) : y=z := by apply Shape.extRows; intro i; exact y.outside (Nat.zero_le _)
  unfold table; rw [Finset.sum_eq_single z]
  · simp [term,zero_weight]
  · intro b _ ne; exact False.elim (ne (unique b))
  · simp

theorem eg_table (g : PS) (h0 : constantCoeff g = 1)
    (hg : derivative R g = g^2 * rescale Polynomial.X g) (n : ℕ) : eg g n = table n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [eg,table_zero,coeff_zero_eq_constantCoeff_apply,h0]
    | succ n =>
      rw [binary_rec g h0 hg, table_rec]; apply Finset.sum_congr rfl; intro a _
      rw [ih a.val a.isLt,ih (n-a.val) (by omega)]

end StaircaseSum

namespace StaircaseSum
open Shape

variable {n : ℕ}

def partRows (p : Nat.Partition n) := p.parts.sort (· ≥ ·)

@[simp] theorem partRows_sum (p : Nat.Partition n) : (partRows p).sum = n := by
  change (p.parts.sort (· ≥ ·)).sum = _
  rw [← Multiset.sum_coe,Multiset.sort_eq,p.parts_sum]

theorem partRows_pos (p : Nat.Partition n) : ∀ x ∈ partRows p, 0<x := by
  intro x hx; exact p.parts_pos ((Multiset.mem_sort ..).mp hx)

theorem partRows_order (p : Nat.Partition n) : (partRows p).Pairwise (· ≥ ·) := Multiset.pairwise_sort ..

theorem positive_length (l : List ℕ) (h : ∀ x ∈ l, 0<x) : l.length ≤ l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have := ih (fun x hx => h _ (by simp [hx])); have := h a (by simp); simp; omega

private theorem zeros_down (l : List ℕ) (h : l.Pairwise (· ≥ ·)) : Antitone (fun i => l.getD i 0) := by
  intro i j ij
  by_cases hj : j<l.length
  · have hi : i<l.length := by omega
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some,List.get_eq_getElem] using
      (h.rel_get_of_le (a := ⟨i,hi⟩) (b := ⟨j,hj⟩) ij)
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show l.length ≤ j by omega)]

private theorem bound_part (l : List ℕ) (h : ∀ x ∈ l, 0<x) (i : ℕ) : l.getD i 0 ≤ l.sum-i := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      have := ih (fun x hx => h _ (by simp [hx])) i; have := h a (by simp); simpa only [List.getD_cons_succ,List.sum_cons] using
        (show l.getD i 0 ≤ a + l.sum - (i+1) by omega)

def partitionShape (p : Nat.Partition n) : Shape (n+1) where
  row i := (partRows p).getD i 0
  down := zeros_down _ (partRows_order _)
  bound i := by simpa only [partRows_sum,Nat.add_sub_add_right] using bound_part _ (partRows_pos p) i

theorem partitionShape_parts (p : Nat.Partition n) : (partitionShape p).parts = partRows p := by
  let l := partRows p
  have hl : l.length ≤ n+1 := by have h := positive_length l (partRows_pos p); rw [show l.sum = n from partRows_sum p] at h; omega
  have rowsEq : (partitionShape p).rows = l ++ List.replicate (n+1-l.length) 0 := by
    apply List.ext_getElem
    · simp; omega
    intro i hi hj; rw [rows_get]; change l.getD i 0 = _
    by_cases h : i < l.length
    · simp [List.getElem_append_left h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    · rw [List.getElem_append_right (show l.length ≤ i by omega),List.getElem_replicate]
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (show l.length ≤ i by omega)]
  have cleanL : clean l = l := List.filter_eq_self.mpr (by intro x hx; exact decide_eq_true (Nat.ne_of_gt (partRows_pos p x hx)))
  rw [parts, rowsEq,clean_append,cleanL]; simp [clean,l]

def ofShape (d : Shape (n+1)) (h : d.mass=n) : Nat.Partition n :=
  ⟨(d.parts : Multiset ℕ),fun {x} hx => clean_pos _ x hx,by simpa only [mass,Multiset.sum_coe] using h⟩

@[simp] theorem ofShape_rows (d : Shape (n+1)) (h : d.mass=n) : partRows (ofShape d h) = d.parts := by
  have hs : d.parts.Pairwise (· ≥ ·) := d.rows_sorted.sublist (List.filter_sublist ..)
  change (d.parts : Multiset ℕ).sort (· ≥ ·) = _
  rw [Multiset.coe_sort,List.mergeSort_eq_self _ hs]

theorem parts_injective (N : ℕ) : Function.Injective (@Shape.parts N) := by
  intro d e h
  have r : d.rows = e.rows := by
    calc d.rows = d.parts ++ List.replicate (N-d.parts.length) 0 := by simpa only [Shape.parts,rows_length] using clean_padding _ d.rows_sorted
         _ = e.parts ++ List.replicate (N-e.parts.length) 0 := by rw [h]
         _ = e.rows := by simpa only [Shape.parts,rows_length] using (clean_padding _ e.rows_sorted).symm
  apply Shape.extRows; intro i; by_cases hi : i<N
  · have eq := congrArg (fun l : List ℕ => l[i]?) r
    simpa only [List.getElem?_eq_getElem (show i<d.rows.length by simpa using hi),
      List.getElem?_eq_getElem (show i<e.rows.length by simpa using hi),rows_get,Option.some.injEq] using eq
  · rw [d.outside (by omega),e.outside (by omega)]

noncomputable def partitionEquiv (n : ℕ) : Nat.Partition n ≃ {d : Shape (n+1) // d.mass=n} where
  toFun p := ⟨partitionShape p,by simp [mass,partitionShape_parts]⟩
  invFun d := ofShape d.1 d.2
  left_inv p := by
    apply Nat.Partition.ext; dsimp only [ofShape]; rw [partitionShape_parts]; exact Multiset.sort_eq ..
  right_inv d := by
    apply Subtype.ext; apply parts_injective; rw [partitionShape_parts,ofShape_rows]

end StaircaseSum

namespace StaircaseSum
open Shape PowerSeries OMA.S_mo_163235

theorem table_coeff (n : ℕ) : (table (n+1)).coeff ((n-1)*n/2) =
    ∑ p : Nat.Partition n, (partitionStatistic n (partRows p) : ℚ) := by
  classical
  let k := (n-1)*n/2
  have split : (n+1).choose 2 = k+n := by
    rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_two_right]
    dsimp [k]; rw [Nat.mul_comm n (n-1)]; omega
  have each (d : Shape (n+1)) : (term d).coeff k = if d.mass=n then (d.weight : ℚ) else 0 := by
    have le := mass_le _ d
    have iff : k = (n+1).choose 2-d.mass ↔ d.mass=n := by omega
    simp only [term,Polynomial.coeff_natCast_mul,Polynomial.coeff_X_pow,iff]
    split_ifs <;> simp
  change (table (n+1)).coeff k = _
  rw [table,Polynomial.finsetSum_coeff]
  simp_rw [each]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun d : Shape (n+1) => d.mass=n) _ (by simp) (fun d : Shape (n+1) => (d.weight : ℚ)),
    ← (partitionEquiv n).sum_comp]
  apply Finset.sum_congr rfl
  intro p _
  change (partitionStatistic (partitionShape p).mass (partitionShape p).parts : ℚ) = _
  simp only [mass,partitionShape_parts,partRows_sum]

end StaircaseSum

theorem OMA.solution : type_of% @OMA.S_mo_163235.main := by
  intro g h0 hg n _
  have e := congrArg (fun P : Polynomial ℚ => P.coeff ((n-1)*n/2)) (StaircaseSum.eg_table g h0 hg (n+1))
  rw [StaircaseSum.table_coeff] at e
  simpa [StaircaseSum.eg,Polynomial.coeff_natCast_mul,StaircaseSum.partRows,mul_comm] using e
